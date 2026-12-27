import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2522864 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3424627) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 14430036103) (lf 16577798371)) (node (node (lf 25840603766799) (lf 10469531676) (lf 25840603766799) (lf 25840603766799)) (lf 4094009387) (lf 123709085556881) (lf 1108019114164240562)) (node (node (lf 47830836387863) (lf 12214452278) (lf 47830836387863) (lf 47830836387863)) (lf 7852171285) (lf 9076798002144061571222) (lf 139104060407996)) (node (node (lf 103914654638235) (lf 16242221170) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 68725718556701) (lf 3506491))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (lf 1482925) (lf 15638077641) (lf 1621353596925313064)) (node (node (lf 783705509597364358) (lf 10603839518) (lf 783705509597364358) (lf 783705509597364358)) (lf 3288719403) (lf 102158438020455122562727954) (lf 139104933028053)) (node (node (lf 118209782210711) (lf 15369453626) (lf 118209782210711) (lf 118209782210711)) (lf 1396146124410372118) (lf 66526963769369) (lf 3178765)) (node (lf 1288046537603203086) (lf 139100906021045) (lf 123709890863261) (lf 3162439))) (node (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (lf 12282290311) (lf 6241787981) (lf 129757540335786)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681343016) (lf 7852433491) (lf 2023639)) (node (node (lf 32437673615379) (lf 14630469699) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136281) (lf 51133398278171) (lf 3359007)) (node (lf 53328528793629) (lf 9298023808193998979228) (lf 1843297) (lf 3359067))) (node (node (node (lf 11476885643) (lf 548888) (lf 11476885643) (lf 11476885643)) (lf 15637749897) (lf 5436465227) (lf 15839592656)) (node (node (lf 12013756563) (lf 100067235512366) (lf 12013756563) (lf 12013756563)) (lf 133602810945683) (lf 1761367) (lf 1121531563521802424)) (node (node (lf 102815008776339) (lf 15369683030) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764072) (lf 999920078253867162) (lf 3326251)) (node (lf 53330676293649) (lf 630857) (lf 1013431976714764496) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 7047028807) (lf 16577798311)) (node (node (lf 43432789794827) (lf 123155772080156) (lf 43432789794827) (lf 43432789794827)) (lf 3288702989) (lf 14027399313) (lf 66528306159669)) (node (node (lf 47830836371475) (lf 12214640694) (lf 47830836371475) (lf 47830836371475)) (lf 16443154611) (lf 1777753) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 16913309820) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064504349) (lf 123709890978005) (lf 3408193))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (lf 1368103) (lf 15638012041) (lf 16712016073)) (node (node (lf 44533509398537) (lf 10604027934) (lf 44533509398537) (lf 44533509398537)) (lf 3154468879) (lf 120410819158163) (lf 9298276040563618513108)) (node (node (lf 31338296188951) (lf 12885450816) (lf 31338296188951) (lf 31338296188951)) (lf 135801968418967) (lf 123709622509769) (lf 3178773)) (node (lf 122606218076311) (lf 106115557138589) (lf 9298167940976811344076) (lf 3342667))) (node (node (node (lf 2885804043) (lf 15369109520) (lf 2885804043) (lf 2885804043)) (lf 3825541159) (lf 7315496973) (lf 1639370194458083372)) (node (node (lf 1812127763) (lf 14362001443) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 6241820693) (lf 66528305946681)) (node (node (lf 50031738707987) (lf 16912449603) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023593) (lf 1558296054712582170) (lf 3490079)) (node (lf 35736342749201) (lf 1441187618913452080) (lf 1585320401323032608) (lf 3539291))) (node (node (node (lf 15944059559947) (lf 15033171992) (lf 15944059559947) (lf 15944059559947)) (lf 102816082665643) (lf 5302214727) (lf 15839592656)) (node (node (lf 29139004497941) (lf 11677581358) (lf 29139004497941) (lf 29139004497941)) (lf 133603213598867) (lf 1540279456911376406) (lf 68727329235005)) (node (node (lf 120409073901723) (lf 123159932829786) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272303001642) (lf 1810525) (lf 3162419)) (node (lf 106113677910161) (lf 1876169) (lf 1013430876934635680) (lf 3228009)))) (node (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (lf 434221) (lf 7047159881) (lf 16577519783)) (node (node (lf 87420906365067) (lf 138548935098396) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 50033618231379) (lf 112434676543674628493180980)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 16443220149) (lf 66526963769431) (lf 3326211)) (node (lf 8117414155484147122316) (lf 68723839311925) (lf 139103053766869) (lf 3522881))) (node (node (node (lf 13355901063) (lf 9663963152) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 12175202411205714526218) (lf 15638012073)) (node (node (lf 114909770817679) (lf 138549069316126) (lf 114909770817679) (lf 114909770817679)) (lf 11745444006) (lf 133605361344659) (lf 9298276040562678857908)) (node (node (lf 84628054252200188107210760) (lf 123158187999296) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1107986125593821334) (lf 136904298930377) (lf 3424537)) (node (lf 999887088878043286) (lf 139101174472861) (lf 9298154428528259072156) (lf 3162451))) (node (node (node (lf 5033517067) (lf 10469212184) (lf 5033517067) (lf 5033517067)) (lf 7046832169) (lf 13758980237) (lf 16980484301)) (node (node (lf 5570256915) (lf 15033172003) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 16443416787) (lf 1693419987324829752)) (node (node (lf 87421711769739) (lf 827470) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297269) (lf 122610379350171) (lf 3227941)) (node (lf 35736342732825) (lf 12953551032) (lf 123710025212113) (lf 3375457))) (node (node (node (lf 9887797121271134789642) (lf 16643981336) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12550774955) (lf 12322785372643846045710) (lf 1666395641519816754)) (node (node (lf 117110136348821) (lf 11677769774) (lf 117110136348821) (lf 117110136348821)) (lf 8929061900174174208146) (lf 135804250415315) (lf 1711436585126035516)) (node (node (lf 8043618172539944263826) (lf 136354072559706) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 103916399648939) (lf 53332555816989) (lf 3408183)) (node (lf 123705863938193) (lf 125358554317000) (lf 827491) (lf 3309933)))) (node (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (lf 1482915) (lf 14564270279) (lf 135255501095078)) (node (node (lf 96217938927759) (lf 100066161770526) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 63227757748243) (lf 136905641320629)) (node (node (lf 118208171532435) (lf 117660227125306) (lf 118208171532435) (lf 118208171532435)) (lf 11437233557518980268054) (lf 66526963769429) (lf 3514795)) (node (lf 17044242358287) (lf 106115557187757) (lf 139103053766813) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 102264245534736) (lf 40133852274697) (lf 40133852274697)) (lf 11342766215) (lf 119860459298954) (lf 15235375275)) (node (node (lf 936836693155233932) (lf 12215148598) (lf 936836693155233932) (lf 936836693155233932)) (lf 96218677297294) (lf 1089990970954113170) (lf 16712130743)) (node (node (lf 32437539397651) (lf 136352327729216) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558569) (lf 1117012018962530504) (lf 3375389)) (node (lf 1318945) (lf 9298023808194401697964) (lf 14967070935) (lf 3408215))) (node (node (node (lf 13624254603) (lf 11677319192) (lf 13624254603) (lf 13624254603)) (lf 11342766217) (lf 15906611405) (lf 15906480301)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 100617462112403) (lf 16443482325) (lf 136905641238713)) (node (node (lf 120407060603027) (lf 16912449614) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 122610245066955) (lf 3211559)) (node (lf 53330676293661) (lf 581699) (lf 123710025113761) (lf 3514795))) (node (node (node (lf 918828892453707914) (lf 95667980976156) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745452171) (lf 53331750412361) (lf 134706483716275)) (node (node (lf 17044108140563) (lf 138550143057966) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 122609976631495) (lf 139104127525053)) (node (node (lf 1286173) (lf 133055940280416) (lf 1286173) (lf 1286173)) (lf 103366643826842) (lf 53332555767837) (lf 3359035)) (node (lf 1008911880453062800) (lf 47834057990151) (lf 1876195) (lf 3309935))))) (node (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (lf 811043) (lf 117661167575174) (lf 15638225095)) (node (node (lf 43432789811215) (lf 10469621788) (lf 43432789811215) (lf 43432789811215)) (lf 3020251149) (lf 14027432081) (lf 2007157)) (node (node (lf 30238247673863) (lf 117659958689846) (lf 30238247673863) (lf 30238247673863)) (lf 12416622771) (lf 9076770979996205891734) (lf 2023647)) (node (node (lf 103914386186381) (lf 16643981413) (lf 103914386186381) (lf 103914386186381)) (lf 35738222026797) (lf 68725718491165) (lf 3522875))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (lf 1876141) (lf 14027399305) (lf 2040041)) (node (node (lf 783713206245908618) (lf 117658348077086) (lf 783713206245908618) (lf 783713206245908618)) (lf 3288719399) (lf 120410953392339) (lf 139104933028021)) (node (node (lf 118209782145159) (lf 133053390143546) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957927) (lf 66526426767385) (lf 3244301)) (node (lf 88521357615247) (lf 103916399599773) (lf 139103322218653) (lf 3342663))) (node (node (node (lf 1006739467) (lf 119856431841296) (lf 1006739467) (lf 1006739467)) (lf 6715398561535624495238) (lf 5436448781) (lf 15168258218)) (node (node (lf 1812111379) (lf 1335363) (lf 1812111379) (lf 1812111379)) (lf 11215841098488869093392) (lf 6241853525) (lf 2023607)) (node (node (lf 32437673615371) (lf 15033172035) (lf 32437673615371) (lf 32437673615371)) (lf 35737953542169) (lf 51133398212635) (lf 3408159)) (node (lf 18144022437905) (lf 1581121) (lf 53332555735073) (lf 3391835))) (node (node (node (lf 13624369291) (lf 639000) (lf 13624369291) (lf 13624369291)) (lf 1044936279962468488) (lf 5436465223) (lf 1933544)) (node (node (lf 14161240211) (lf 102266258800686) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 48934106587159) (lf 1121531562716496056)) (node (node (lf 120407194820755) (lf 133055269191766) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 999920078253801626) (lf 3359023)) (node (lf 88521357631633) (lf 11953940565911115726914) (lf 1013431976714764448) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 5973352521) (lf 15637995687)) (node (node (lf 25840603750407) (lf 15369207836) (lf 25840603750407) (lf 25840603750407)) (lf 7315267629) (lf 15101206673) (lf 68727597867093)) (node (node (lf 47832446984211) (lf 15369420854) (lf 47832446984211) (lf 47832446984211)) (lf 12685090997) (lf 53332287348821) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 136355683172466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064438813) (lf 123709890977997) (lf 3440961))) (node (node (node (lf 11208351879) (lf 9663873040) (lf 11208351879) (lf 11208351879)) (lf 30239724199943) (lf 1663051) (lf 16712016041)) (node (node (lf 82209907429036952849072140) (lf 15369224222) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3154436111) (lf 133605361377491) (lf 9298276040563618513076)) (node (node (lf 48932092846103) (lf 12885540928) (lf 48932092846103) (lf 48932092846103)) (lf 1107986675685277862) (lf 136904298930391) (lf 3277077)) (node (lf 122606218076303) (lf 139101174472885) (lf 8265136760400524181660) (lf 3359055))) (node (node (node (lf 5033287691) (lf 133050571571216) (lf 5033287691) (lf 5033287691)) (lf 7046766631) (lf 14027432139) (lf 2072813)) (node (node (lf 3422740499) (lf 14362632278) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 7852433429) (lf 1693419988130267224)) (node (node (lf 50031738707979) (lf 14362001486) (lf 50031738707979) (lf 50031738707979)) (lf 66524816023577) (lf 1558295504352788506) (lf 3522847)) (node (lf 53328528793617) (lf 1441187618913452064) (lf 1585320401054597152) (lf 3178845))) (node (node (node (lf 24740957921293) (lf 827416) (lf 24740957921293) (lf 24740957921293)) (lf 96218878664843) (lf 43435743043599) (lf 1990771)) (node (node (lf 46731190542357) (lf 117659421818926) (lf 46731190542357) (lf 46731190542357)) (lf 6863008549520194945170) (lf 1540278906820018198) (lf 1711436585663037532)) (node (node (lf 120409073868947) (lf 14630559834) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272303001626) (lf 53332555817045) (lf 3309875)) (node (lf 123705863954577) (lf 1745101) (lf 1859683) (lf 3309929)))) (node (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (lf 10773348927599370633250) (lf 7047028745) (lf 135255501324486)) (node (node (lf 96216999387275) (lf 10603487262) (lf 96216999387275) (lf 96216999387275)) (lf 11611234445) (lf 63227757764691) (lf 112434676557187076642734132)) (node (node (lf 47832446984199) (lf 105565599039546) (lf 47832446984199) (lf 47832446984199)) (lf 16443154581) (lf 53332287348761) (lf 3350935)) (node (lf 8117414157133615890572) (lf 68723839311917) (lf 121510733455517) (lf 3547567))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 11745435815) (lf 14698520779) (lf 15906660555)) (node (node (lf 720655664502898824) (lf 11677319203) (lf 720655664502898824) (lf 720655664502898824)) (lf 96218677297294) (lf 981902380739747986) (lf 16712130803)) (node (node (lf 1269787) (lf 12885729344) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 9150593986187843240136) (lf 3490073)) (node (lf 999887088878043278) (lf 139100905971869) (lf 15101321435) (lf 3277139))) (node (node (node (lf 9597722763) (lf 10603446296) (lf 9597722763) (lf 9597722763)) (lf 7046897705) (lf 14832771277) (lf 16980484269)) (node (node (lf 5570453523) (lf 15033720928) (lf 5570453523) (lf 5570453523)) (lf 92487031301390908245950482) (lf 14832836821) (lf 136905775456473)) (node (node (lf 102815008792731) (lf 1876046) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 121510733439179) (lf 3309861)) (node (lf 53328528777241) (lf 106115490054304) (lf 123710025212065) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 16912449560) (lf 95118293082253) (lf 95118293082253)) (lf 11611234443) (lf 1712209) (lf 1666395641519685682)) (node (node (lf 98966516703378) (lf 15369355310) (lf 98966516703378) (lf 98966516703378)) (lf 1482805) (lf 119311441748119) (lf 139104664527069)) (node (node (lf 8043618172539944263818) (lf 138553095848026) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 103916399583387) (lf 68725718605901) (lf 3424567)) (node (lf 123708011454621) (lf 1630279) (lf 860261) (lf 3342701)))) (node (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (lf 1417385) (lf 15638012103) (lf 135255098441894)) (node (node (lf 96217938911371) (lf 102265185058846) (lf 96217938911371) (lf 96217938911371)) (lf 15906218125) (lf 63228026183699) (lf 139104664576213)) (node (node (lf 118209782145171) (lf 119859250413626) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501828646) (lf 53332287332377) (lf 3547567)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 139103322218709) (lf 3260741))) (node (node (node (lf 9740205152083120300038) (lf 105562780467216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 100617059360903) (lf 5436448843) (lf 15839543498)) (node (node (lf 936836693155233928) (lf 12482723875) (lf 936836693155233928) (lf 936836693155233928)) (lf 35737416622097) (lf 1744981) (lf 2023667)) (node (node (lf 50029725442067) (lf 138551351017536) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558553) (lf 1117015867454570696) (lf 3391773)) (node (lf 18144022470681) (lf 9298023808194401697948) (lf 14967070879) (lf 3424599))) (node (node (node (lf 10403045515) (lf 12214255640) (lf 10403045515) (lf 10403045515)) (lf 15637749927) (lf 14832738445) (lf 647215)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 14832803989) (lf 136905641107641)) (node (node (lf 102814874558603) (lf 119861129461846) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184553) (lf 122610245066907) (lf 3309863)) (node (lf 35736342700049) (lf 614467) (lf 123709890961617) (lf 3539297))) (node (node (node (lf 1171471) (lf 100066027552796) (lf 1171471) (lf 1171471)) (lf 12550758539) (lf 44535523123217) (lf 1108019665061036242)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 4094107701) (lf 122609976533143) (lf 139104597410012)) (node (node (lf 51129237069845) (lf 136354475212896) (lf 51129237069845) (lf 51129237069845)) (lf 103366643761306) (lf 68725987057741) (lf 3391803)) (node (lf 1335331) (lf 12027628456416746422278) (lf 1908965) (lf 3482023))))) (node (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 1646665) (lf 15638225063)) (node (node (lf 43433863553039) (lf 117658213859356) (lf 43433863553039) (lf 43433863553039)) (lf 7315234859) (lf 15101206729) (lf 68727597867123)) (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (lf 12685058227) (lf 9076798002144061472918) (lf 2015454)) (node (node (lf 121506840682637) (lf 16644874360) (lf 121506840682637) (lf 121506840682637)) (lf 35738222026781) (lf 105180088500219139439820828) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (lf 1876149) (lf 15638143177) (lf 1908937)) (node (node (lf 783713206245908614) (lf 119857371365406) (lf 783713206245908614) (lf 783713206245908614)) (lf 3288719375) (lf 133605092925651) (lf 136905641074869)) (node (node (lf 963857191810515078) (lf 136351925076026) (lf 963857191810515078) (lf 963857191810515078)) (lf 101717107957911) (lf 123709622509781) (lf 3326221)) (node (lf 122606352326807) (lf 139100906021037) (lf 139103053717661) (lf 3457353))) (node (node (node (lf 2885787659) (lf 123154966773776) (lf 2885787659) (lf 2885787659)) (lf 1384489) (lf 7315628109) (lf 1941613)) (node (node (lf 3422724115) (lf 639011) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 7852466261) (lf 16577650871)) (node (node (lf 50029859659787) (lf 16241279043) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023605) (lf 1558296054712647754) (lf 3440927)) (node (lf 35736342749209) (lf 35738222010417) (lf 1585320401323098192) (lf 3440987))) (node (node (node (lf 13624500363) (lf 14362001432) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 44535523106831) (lf 1933520)) (node (node (lf 14161436819) (lf 105564793733166) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 1540279456911474758) (lf 1121530463204868280)) (node (node (lf 102815008776331) (lf 136353804124246) (lf 102815008776331) (lf 102815008776331)) (lf 33539064487979) (lf 990912328639266970) (lf 3211569)) (node (lf 106113677910173) (lf 1679561) (lf 1013431976714698912) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 368675) (lf 7047094345) (lf 16577749159)) (node (node (lf 43432789794823) (lf 133051376877596) (lf 43432789794823) (lf 43432789794823)) (lf 7315365933) (lf 1008921229187940496) (lf 68727597867061)) (node (node (lf 30238650327047) (lf 133053121708086) (lf 30238650327047) (lf 30238650327047)) (lf 12416622741) (lf 66526426882133) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 138554706460786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 139103322218715) (lf 3473729))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 10846892702916925472774) (lf 50033081294923) (lf 16712016073)) (node (node (lf 82209907429036952849072136) (lf 133051511095326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11142049619144025096206) (lf 120410953375891) (lf 9150688575524852891828)) (node (node (lf 48932092911641) (lf 117660629778496) (lf 48932092911641) (lf 48932092911641)) (lf 1107986675685277846) (lf 136903762043081) (lf 3211543)) (node (lf 720663361889681550) (lf 106115557073053) (lf 9298167940976811344028) (lf 3440975))) (node (node (node (lf 2885902347) (lf 136349106503696) (lf 2885902347) (lf 2885902347)) (lf 3825606697) (lf 14832738507) (lf 1941709)) (node (node (lf 5570224147) (lf 14630469667) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 14564368595) (lf 1693419988130267192)) (node (node (lf 85232590957988797898440714) (lf 14630469710) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279021593) (lf 122610379350227) (lf 3178789)) (node (lf 53330676293663) (lf 1441187618913386528) (lf 12986944727638820388896) (lf 3244381))) (node (node (node (lf 42333143965709) (lf 1875992) (lf 42333143965709) (lf 42333143965709)) (lf 11745468587) (lf 5302214671) (lf 64329148424243)) (node (node (lf 10182981059645553156114) (lf 119858445107246) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8929061901273753084066) (lf 122610110882003) (lf 1711436585663037500)) (node (node (lf 120409073868939) (lf 15369715802) (lf 120409073868939) (lf 120409073868939)) (lf 1414163272302936090) (lf 53332555817037) (lf 3326259)) (node (lf 123708011454623) (lf 1876173) (lf 1594329250314862626) (lf 3342697)))) (node (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (lf 1384611) (lf 99135754527527676485877768) (lf 135255501324454)) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 63228026200147) (lf 139104933028083)) (node (node (lf 84023517546404981246148614) (lf 12482797626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1499191) (lf 66526426882121) (lf 3416479)) (node (lf 1302559) (lf 68723839311901) (lf 139103053766861) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 95667175669776) (lf 13745036271623) (lf 13745036271623)) (lf 100616656707719) (lf 13758980235) (lf 15906660523)) (node (node (lf 7674566190327676371080) (lf 11678277678) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745443982) (lf 1089988771796639890) (lf 2040055)) (node (node (lf 32437673631771) (lf 15369502784) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558581) (lf 1008925627905638600) (lf 3522841)) (node (lf 999887088878010510) (lf 139100905906333) (lf 15101321431) (lf 3342675))) (node (node (node (lf 10403029131) (lf 286744) (lf 10403029131) (lf 10403029131)) (lf 7046766601) (lf 15906513101) (lf 16980484301)) (node (node (lf 10134659219) (lf 16241279011) (lf 10134659219) (lf 10134659219)) (lf 92487031319405306755432466) (lf 16443449557) (lf 136905775456441)) (node (node (lf 120407194837147) (lf 16241279054) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 121510733439131) (lf 3326245)) (node (lf 35736342732817) (lf 12953551008) (lf 123710025179345) (lf 3440993))) (node (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649227) (lf 53331750412365) (lf 1666395090623021106)) (node (node (lf 116560313360530) (lf 133052584837166) (lf 116560313360530) (lf 116560313360530)) (lf 3825639475) (lf 122610110881991) (lf 139104664527037)) (node (node (lf 8043618171440365453450) (lf 15033213024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 102816351084699) (lf 68725718605853) (lf 3506487)) (node (lf 123708011454609) (lf 47834058006599) (lf 893029) (lf 3211631)))) (node (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (lf 1482921) (lf 13490512009) (lf 1908841)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 102157552558725185994768402) (lf 139104664576181)) (node (node (lf 100615985488007) (lf 123157785346106) (lf 100615985488007) (lf 100615985488007)) (lf 1396146674501828630) (lf 66526963769417) (lf 3383707)) (node (lf 1288047087694594062) (lf 139101174472891) (lf 123709890928797) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 9664225296) (lf 110512261177481) (lf 110512261177481)) (lf 12282355879) (lf 7315497035) (lf 15839543466)) (node (node (lf 936836693155217544) (lf 12483584058) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737416605713) (lf 5973385299) (lf 16577880279)) (node (node (lf 32437539397643) (lf 639043) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023607) (lf 1117015867454554312) (lf 3490077)) (node (lf 18144022470673) (lf 9298023808194401632412) (lf 14967038111) (lf 3490135))) (node (node (node (lf 11476787339) (lf 12482723864) (lf 11476787339) (lf 11476787339)) (lf 12416524425) (lf 15906480269) (lf 24562483246)) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (lf 102816485367955) (lf 16443416725) (lf 1121531563521933528)) (node (node (lf 120407060603019) (lf 123159664394326) (lf 120407060603019) (lf 120407060603019)) (lf 864792845495992488) (lf 122610245001371) (lf 3244331)) (node (lf 53328528744465) (lf 680003) (lf 123709890896033) (lf 3162467))) (node (node (node (lf 17043571204103) (lf 102265050841116) (lf 17043571204103) (lf 17043571204103)) (lf 6862972516324592599178) (lf 53331750412305) (lf 1108019665061036210)) (node (node (lf 17044108140551) (lf 105565330604086) (lf 17044108140551) (lf 17044108140551)) (lf 7852204085) (lf 9076798002144061571270) (lf 139104597409980)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 102816283967642) (lf 53332555702301) (lf 3440955)) (node (lf 319523) (lf 14430052551) (lf 1941733) (lf 3359091))))) (node (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 5436416071) (lf 16577798343)) (node (node (lf 25840603750411) (lf 119857237147676) (lf 25840603750411) (lf 25840603750411)) (lf 4094042157) (lf 123709085524113) (lf 66528306159701)) (node (node (lf 30238650327059) (lf 123157516910646) (lf 30238650327059) (lf 30238650327059)) (lf 12148170901) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 121508719763613) (lf 16912449637) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311931) (lf 105181121531399715324264476) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 1026919682631073954) (lf 14564270217) (lf 1908905)) (node (node (lf 1187857) (lf 123155906297886) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 133605361361107) (lf 139104664330421)) (node (node (lf 963870385950048390) (lf 138550948364346) (lf 963870385950048390) (lf 963870385950048390)) (lf 100617327796375) (lf 136903762043093) (lf 3457297)) (node (lf 122606352326799) (lf 139100906021021) (lf 139103053652125) (lf 3162443))) (node (node (node (lf 1812062219) (lf 9664503824) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 6241755149) (lf 68726792233005)) (node (node (lf 5570207763) (lf 1335374) (lf 5570207763) (lf 5570207763)) (lf 63225610018867) (lf 5973385237) (lf 2039929)) (node (node (lf 50031738740763) (lf 16643981379) (lf 50031738740763) (lf 50031738740763)) (lf 35737953443865) (lf 1558296054712647706) (lf 3473695)) (node (lf 53328528793625) (lf 35738222010401) (lf 1585320401323098144) (lf 3490139))) (node (node (node (lf 7453250302387237781643) (lf 14630469656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10994466657705893576714) (lf 5436465167) (lf 1900752)) (node (node (lf 15944596496403) (lf 11677491246) (lf 15944596496403) (lf 15944596496403)) (lf 133602945163411) (lf 1540279456911474710) (lf 2072701)) (node (node (lf 120407194820747) (lf 138552827412566) (lf 120407194820747) (lf 120407194820747)) (lf 32439015923739) (lf 999919527894007962) (lf 3244337)) (node (lf 123705863954589) (lf 1745097) (lf 1013431976446263456) (lf 3211625)))) (node (node (node (node (lf 89070240874630) (lf 3408249) (lf 89070240874630) (lf 89070240874630)) (lf 368681) (lf 5436416009) (lf 15235342503)) (node (node (lf 43433863667727) (lf 136349911810076) (lf 43433863667727) (lf 43433863667727)) (lf 7315234829) (lf 1728595) (lf 112434528969722038816768052)) (node (node (lf 47830836371463) (lf 136351656640566) (lf 47830836371463) (lf 47830836371463)) (lf 16443187381) (lf 53332287348809) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 138555109113976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860061) (lf 123709890977949) (lf 3506497))) (node (node (node (lf 11208417415) (lf 86871082516496) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 50033081278475) (lf 16712016041)) (node (node (lf 82209907429036952849055752) (lf 136350046027806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96218744414351) (lf 133605092909203) (lf 9298262528114529304756)) (node (node (lf 84628054252200188107210772) (lf 119859653066816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1107986675685179542) (lf 136904298930389) (lf 3375385)) (node (lf 8191075032088930599054) (lf 139101174472877) (lf 9298167940976811278492) (lf 3457359))) (node (node (node (lf 5033385995) (lf 138548129792016) (lf 5033385995) (lf 5033385995)) (lf 3288670217) (lf 15906480331) (lf 1941677)) (node (node (lf 3422773267) (lf 14631067738) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 14832804051) (lf 1693419988130136120)) (node (node (lf 87421711769747) (lf 15033172046) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 122610379350219) (lf 3195173)) (node (lf 18143888220177) (lf 1441187618644951072) (lf 123710025212121) (lf 3318163))) (node (node (node (lf 9887797121270329483274) (lf 16241279000) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102815948431499) (lf 5302181903) (lf 1666395641519816786)) (node (node (lf 117110136283283) (lf 123156980039726) (lf 117110136283283) (lf 117110136283283)) (lf 8929043885775664726162) (lf 119311441748167) (lf 1711436585662906428)) (node (node (lf 8043492070650799079562) (lf 133055537627226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1414162721943142426) (lf 68725987057755) (lf 3359031)) (node (lf 106113677893777) (lf 1876181) (lf 1990883) (lf 3244397)))) (node (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 14027399367) (lf 127558517047462)) (node (node (lf 96216999387271) (lf 95668115193886) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 63228026216531) (lf 136905641320661)) (node (node (lf 100615985488019) (lf 12482887738) (lf 100615985488019) (lf 100615985488019)) (lf 31339772796951) (lf 66526426882073) (lf 3449251)) (node (lf 18144022421519) (lf 106115557187765) (lf 121510733389981) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 100065222246416) (lf 22541666230281) (lf 22541666230281)) (lf 12282306727) (lf 14698504331) (lf 15906463915)) (node (node (lf 936828446616682632) (lf 12214255651) (lf 936828446616682632) (lf 936828446616682632)) (lf 11745411214) (lf 1089990970819895442) (lf 16712130775)) (node (node (lf 50029859676187) (lf 133053792796736) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136309) (lf 1117015867454570708) (lf 3244315)) (node (lf 999886538786652302) (lf 7084401006900703232156) (lf 15101321375) (lf 3359063))) (node (node (node (lf 11476770955) (lf 1335320) (lf 11476770955) (lf 11476770955)) (lf 12416524455) (lf 14027432077) (lf 16980484269)) (node (node (lf 12013707411) (lf 16241680498) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 14564368533) (lf 136905641238745)) (node (node (lf 102814874558611) (lf 16643981390) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 121510733373595) (lf 3162407)) (node (lf 53328528777233) (lf 12953518240) (lf 123710025179297) (lf 3490145))) (node (node (node (lf 918828891648401546) (lf 10940022812) (lf 918828891648401546) (lf 918828891648401546)) (lf 12550791339) (lf 44535523155985) (lf 134706483716307)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 135804250415303) (lf 139104664395965)) (node (node (lf 8043618172539877081226) (lf 15369764960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 103366643826858) (lf 68725987057749) (lf 3522871)) (node (lf 864779649745649808) (lf 43435608825863) (lf 958565) (lf 3285391)))) (node (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (lf 1876137) (lf 14564335817) (lf 66527500509225)) (node (node (lf 711647915559436422) (lf 10603749406) (lf 711647915559436422) (lf 711647915559436422)) (lf 26941189349415) (lf 102158438002440724053245970) (lf 134706483601589)) (node (node (lf 118208171532423) (lf 12483076154) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501730326) (lf 53332287234073) (lf 3260681)) (node (lf 1288047087694561294) (lf 103916399665309) (lf 139103322218701) (lf 3342661))) (node (node (node (lf 109962438189190) (lf 9664315408) (lf 109962438189190) (lf 109962438189190)) (lf 11745419399) (lf 5167996941) (lf 15839346858)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 6241820755) (lf 16577880247)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 1794139) (lf 3522845)) (node (lf 35736342749213) (lf 9298010295745849426076) (lf 1008928926708973726) (lf 3539287))) (node (node (node (lf 13624270987) (lf 12885426200) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 8707854109071898132620) (lf 15906709713)) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (lf 133603213615283) (lf 9003002018649834406036) (lf 1121531563521933496)) (node (node (lf 120409073885339) (lf 14362124374) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628740264) (lf 999920078253867210) (lf 3309867)) (node (lf 53330676293657) (lf 811075) (lf 123709622460577) (lf 3195235))) (node (node (node (lf 43431850270727) (lf 105563585773596) (lf 43431850270727) (lf 43431850270727)) (lf 3288703019) (lf 15101206733) (lf 1108019665060905138)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (lf 4094074901) (lf 8191327264458147414166) (lf 139104597278908)) (node (node (lf 85837127663781805736280076) (lf 16241279077) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1548349) (lf 68725987057693) (lf 3473723)) (node (lf 352291) (lf 13490512007) (lf 2007269) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d024c8c41f07e1 0x264e3c387419052 0x20a43c349958336 0x26660a3819a932f) (w 0xf3c3c8c71b0f21 0xf3c38c878e9337 0x4cc1bc499d8e92 0x26864098810933f)) (q (w 0x269636689a38f16 0x14f24d3c1471239 0x17bc30949a9883e 0x1d8e41487629357) (w 0x20444d6c8130fa9 0x26c636785cb135f 0x1f424d9c1cd0b95 0x26de0cf89b58e82))) (q (q (w 0x1b3a4dcc8291019 0x20a43e849bb8696 0x1de64148778937b 0x26fe36789a3079d) (w 0x270619882570659 0x21924dcc9b90edd 0xccc19649c38a42 0x271e2258990938b)) (q (w 0x1d2a4e4c7191029 0x9dc15c474b8e36 0x273628b88689397 0x221a4e7c1111331) (w 0x226a4e8c3cb070a 0xcb24e9c89704ee 0x51c0ce49d581ee 0x824174800e93af)))) (q (q (q (w 0x276e0f581b493b3 0x1d343b4c8190ed1 0xc6a4eec21305a6 0xe1c1e449df867a) (w 0x278618786b08793 0x18fa4f1c027007d 0x193c4f2c2b500be 0xdfc4cf49e784da)) (q (w 0x71c07f819e933f 0x27ae18182ea93d3 0xda44f6c7790f0d 0x27be0e683870796) (w 0x27c62db81ed0369 0x24ea4f9c745033d 0x27d649789310b1a 0x271a4fbc64b0cc1))) (q (q (w 0x15842f185e5099a 0x1e624e3c5b30ac6 0x16141f187cd1016 0x1f3611e86148b0b) (w 0x1a5433f49f98c46 0x27f6325863a93f7 0x27fe1e68993033d 0x280640f88210fa5)) (q (w 0x3a501c6c10e09 0x26c0074a059196 0x282647088b9140f 0x281e46f8a0711f1) (w 0x282e44e83b11161 0x1e3c506c7d90fad 0x1eba508c5c9141f 0x12142f347af8ff6))))) (q (q (q (q (w 0x285638b87729427 0x1e2250bc9b50b91 0xf3450cc81f1042 0x5640ae800e9437) (w 0x287e41487c0943b 0x1c643c04a218fa2 0x2896410877a9447 0x288c3e34a278e86)) (q (w 0x22f450e891a9447 0x233e467800e943b 0x28740af815702b6 0x28a650f881c943b) (w 0x3a515ca110799 0x23040074a2d91be 0x234e469800e9183 0x1e7a45ec8bd001d))) (q (q (w 0x28be3aa83e30e26 0x28c62cf859b07e1 0xac2519c3af07a9 0x283c1e64a35847a) (w 0x5cc0048170946f 0x5ce414876e82e3 0x1b3a51cc9b9063d 0x268c36749c99392)) (q (w 0x28f60b987869477 0x1c643ba4a3f863e 0x290e3a4831f1483 0x29162fe85ff0df5) (w 0x1d14523c8130f75 0x1eda525c4e91493 0x293e4068a4d9052 0xc82528ca150e89)))) (q (q (q (w 0xb34529c7491482 0x22e645c800e94ab 0x25924e4c9c90f79 0x295e4968903067a) (w 0xfc252cc23d0661 0x14444874a5b8b2a 0x1f4252ec9071206 0x208440f4a5f949a)) (q (w 0x1d2638c874894c3 0x1eda531c25b044d 0xcf44bd47b7932e 0x17224cbc9071262) (w 0x89a38cc7190fae 0xf8a465c9611196 0x17fc37e4a658f2a 0x237c1134a678bfa))) (q (q (w 0x1c4c3aa48df9312 0x1afc38247138426 0x262606f85608eab 0x1b82534c09b0365) (w 0x16d43824a6b8d2a 0x29be1cc83d094db 0x1b8c2ff869914c5 0x19f2531c2050dc2)) (q (w 0x1841bb4a718bfe 0x5a40db4a7386f2 0x5940b088ce94eb 0x9dc1584a7782d2) (w 0x29ee04d81b694f3 0x9dc31f4a7d82ca 0x2a06512877094ff 0x17bc31e4a8386d6)))))) (q (q (q (q (q (w 0x2a1e0b181b0950b 0x28c23d5c8290f55 0x20843e14a89890a 0x151c546c7b91517) (w 0x2a462f78680951f 0x2a4e4558a891161 0x2a264858a891221 0x2a5635986950db9)) (q (w 0x186254bc7af0e8d 0x27ca54cc2330c4e 0x67a3b9c7731026 0x8f430c49f39496) (w 0x2a7611e82b89537 0x2a7e1c383851121 0x2a8644683851245 0x2a8e43c839511f1))) (q (q (w 0x2394552c65b1255 0x2aa64ce819e954f 0x3a555c8b5001d 0x96c33348c7918e) (w 0x2abe11782b6955b 0x2ac61cb82d706ed 0x2ace2fd85ff0dbd 0x2ad620f84250ccd)) (q (w 0x2ade475851111ed 0x22244be857512d1 0xa4414c863e9573 0x86c110835e9577) (w 0x2afe15d83ce957b 0x2002560c77b06d1 0x2b0e3be88019026 0xf2a562c8290ff9)))) (q (q (q (w 0x2b263778ac79432 0x1dc2565ca190ddd 0x2b3e3ff8acd9042 0xefa2e6c9af0b99) (w 0x1c5c4114ad18616 0x258a38bc8110dde 0xde2569c6c10d76 0x203a56ac3030616)) (q (w 0x7940d84ad794c2 0xf2c4f6836a95b3 0x2b760ef886495b7 0x1d3456fc8190e0d) (w 0x1b32570c2130002 0x1a1c3674ae38c3a 0x2b9629086ce8d0f 0x1ffa573c685115d))) (q (q (w 0x1ad44b247ff9042 0x2ba656989670d0a 0x2bae38e87fd0ce1 0x2bb64bd834110d1) (w 0x2bbe35a86c112c9 0x2192573cae71161 0x1adc4b14af18676 0x1af44b24af38d66)) (q (w 0x2579caf31316 0x2bca383c7090e0e 0xc7c1908341059a 0x2bd634186ec8e13) (w 0x1c0c0b18989036d 0x2be6342867295ef 0x2bee1b48a810641 0x2bf618f89b90da1))))) (q (q (q (q (w 0x21c257fc34b10c9 0xdb2580c33b067a 0xefc1e84b0393da 0x238419e88e4960b) (w 0x2c260b48560960f 0x1bba38dc71b0f05 0xd0457247838d0a 0x173629085cd15cb)) (q (w 0x190a585c7791039 0x18f2586c06100c6 0x10842464b0f8c8a 0x190a588c6630cca) (w 0xf3a589c05d00be 0x192c31e4b15867a 0x2c6613b82b4962f 0x1bfa58dc34110c5))) (q (q (w 0x1bea58ec68306fe 0xd044324b1f8c96 0x2c8e19e889c9643 0x2c9635c86b71205) (w 0x296a593c2cd0ce9 0x28f418e4a5b8b22 0x1582594c3cb147b 0x2a041b44b2b82d6)) (q (w 0xc4437d4b2d8e12 0xa4415a4b2f8e02 0x2cce166836a9663 0x198259ac35307a1) (w 0x19143304b378c4a 0x2cee26c87009673 0x1e543d8c8190f61 0x2cfe34186ce967b)))) (q (q (q (w 0x6c23d3c8190f4d 0x2d0e3818b4183da 0x1b425a2c68512b1 0x109c05e4b478c3a) (w 0x2d261a08938884f 0xfc25a5c4ab0acd 0xe3c43f4b4d8b16 0x28e651c86cc969f)) (q (w 0x1dc413287151581 0x2b0626a83f08e2b 0x14a6292852907e1 0x1f0a298c53107e1) (w 0x86c1b04acd959a 0x1c743fe866e96a3 0x1b8c18786ae8e3b 0x16245a647fd8dba))) (q (q (w 0x2d4e28b86ce969b 0xb141be4b558d0a 0x2d6613c82b896af 0xf5242bc857001d) (w 0x1e525adc3d70616 0x1e561f1800115be 0xda210ac215001d 0xfc256fc6ef1616)) (q (w 0x17fc3fe4b5d890a 0x2440d94b5f8dba 0x179c22985e296c3 0xf941f5853916c7) (w 0x6cc06d89f096cb 0x2da6172837c96cf 0x178a517ca2f0425 0x1c025b5c5e5083e))))))) (q (q (q (q (q (q (w 0x135437d4b6d86fe 0x256c09f888496df 0x87c01e83f096e3 0x2dce20c8402807b) (w 0x16ba51bca370b8d 0x89a2d6c5ad07d6 0xcc4185827104ae 0x1afc1bc837d065a)) (q (w 0x10cc2b145af85ca 0x136433d4b758b2a 0x2de6253856116ef 0x1b82535c6b314d5) (w 0x171a5bdc6dd04be 0x2dfe0cd8b7d936a 0x2e062b3844d0ac1 0x1a025c1c1010335))) (q (q (w 0xb641964b8585ca 0x2e1e410874285b3 0x7241b58a270339 0x12042f24b89870e) (w 0xd340984b8b83ea 0x2b3418e4b8d806e 0x2b3624b82cd0a8e 0x2e3e216842f0f29)) (q (w 0x2e4621084170c31 0x2e0c5c9ca2706d9 0xa6437d4b95826a 0x1dce3b9831c972f) (w 0xf2a5ccc3950795 0x122c41b4b9b9476 0x2e760ef81db120e 0x16f448284971205)))) (q (q (q (w 0x188c3334b9f8b76 0x13a452f85ca9743 0x2e1e5c387c29747 0x2e960a385491332) (w 0x199a5d3c6b50dbd 0xd2c3688ba98c3a 0x14c629785309757 0x89a5aec47f16b9)) (q (w 0x8fc119800f04d6 0xc24188837684d7 0x2ebe4da85ca975b 0x20c23e8bb1833a) (w 0x2ed609a819a9767 0x2e0c08085131495 0xfc42518438976f 0x20ac0de88509773))) (q (q (w 0x2e4011803e9777 0x15bc2a44bbd817a 0x151c51085c6977f 0x2f0e5c188589783) (w 0x10c438887850f51 0xb9433e47a98002 0x2f1e0aa81b2978b 0x199a5e4cb130141)) (q (w 0x100c20d8bcb882e 0x2f3e3278226979b 0xb6c5e74bd18d3e 0x1c0c1f88bd10cfa) (w 0x96c121862504b6 0x23cc45a86130c36 0xf2a5e7c5ef0e06 0xdfc4728b070372))))) (q (q (q (q (w 0x16bc1bd839b0316 0x51c09b88e310f2 0x20a43c487c1177e 0x1bac40f881d1042) (w 0x136447b88f90ade 0x1a0c34b869b09ba 0x225c33d88ef07e2 0x13e42da83fd09f6)) (q (w 0x23b45e78bcd0b7a 0x10d402c80630c8a 0x190c31e842b086e 0x17bc38188f3116a) (w 0x9ec34f82ea8b5f 0x17bc2d7867b0d02 0x207e0048703116a 0x1ef25e6c1c710b1))) (q (q (w 0x2f3e18e8a419482 0xc725e9c37911c5 0x2f560cd8a5194a2 0x1eee3dd89ad0b8d) (w 0x26b62738a49033d 0x66a5ebcbaf0335 0x2f660888a4b9496 0x18525edc27b16d1)) (q (w 0x2f7e11b8bdd8c4e 0x19ec139869f044e 0x23cc45a85ef0b5e 0x11e42e545af8e06) (w 0x16be2d7881e97c3 0x190c4ec829504f9 0x16bc2f787030d02 0x96c5e8481f916a)))) (q (q (q (w 0x16e420186130c36 0x207c319867b0872 0xfac47988b50b5e 0xe9c43c45af8e06) (w 0x15bc2b888f9103f 0x2f96080885897c7 0x21625f3cbcd112d 0x1e7c1f14be98a42)) (q (w 0x2fae09488588f3f 0x10e25f6c51710b1 0x8e45ee4bef87d6 0x86c5e84239844e) (w 0x17bc33d869f0472 0x23cc45a87030b5e 0x2f4635e87048b5f 0x1bc23b7c9bd0edd))) (q (q (w 0x11cc2e449bd9432 0x2fc632f86dc9433 0x17145f9ca010dd5 0x23841a0885897eb) (w 0x2fe6289885897ef 0x27623dec7d90f79 0x49c0db4bfb84f6 0x1f6c3c88b9897fb)) (q (w 0x1dde3c9877697ff 0x300627e80310a01 0xdaa601c38711c9 0x20943784c05871e) (w 0x1c123ebc7d70fb2 0xc822d7c6bb0b5e 0x26d40ce4c078eee 0xd5c37149b58b92)))))) (q (q (q (q (q (w 0x302e29585e09813 0x16bc606c64d07e1 0x28842e445af91e6 0x30460c68878981f) (w 0x2392609c1110335 0x30560dc81cd07aa 0x1a443ce87cf100d 0x291c2734c1787c6)) (q (w 0xcaa60dc7d51833 0x37c1964c1d86a6 0x186c0188330983f 0x185412b86e29843) (w 0x9f43214c238c56 0x309e11b8614984b 0xb6c33e4c298c56 0xc2014c2b8d32))) (q (q (w 0x1e641f14c2d8872 0x185401984028f33 0x1712618c613185f 0x18746184c338fa2) (w 0x30de31186dc986b 0x186a612c4391849 0x309400184030486 0x189c11382db05be)) (q (w 0x134433e85ef1862 0x19341f884a7094a 0x16bc47988b50c9e 0x4cc60845af8bde) (w 0x1aec2d74c1186fe 0x309634a86fa8b5f 0x30e6219858b0abd 0x30ee34c82db0cfd)))) (q (q (q (w 0x171261ec1470a91 0x1e741f14c3f94be 0x1a0418486b08f3b 0x7b45b14c418cf6) (w 0x310e4d786ca96c7 0x238a622c4830cc9 0x207e0a38137103e 0x1f1a59ecb3d07c5)) (q (w 0x44418e47c78fb2 0x31262c886fa988f 0x10e25ffcbff0b8d 0x312e31e863b00ca) (w 0x1bea4d1c9a30795 0x23e2626c69b0b36 0x313e2b4856f0df6 0x179a628c37f07a1))) (q (q (w 0x1c0c629c5e509a6 0x315e1cd837898ab 0x18743314c5982a6 0x317651886fa98b7) (w 0x317e1b8829104f9 0x10e4630c5b30e09 0x318e35d83eb00ca 0x302c2f086d71861)) (q (w 0x20843a18bc298cb 0x238c0a3836f0ef6 0x89c2f482710372 0x30c444b862b0dae) (w 0x31942da85b711d6 0x112c47687011882 0x318c1f88433089a 0xc24162826511e6))))) (q (q (q (q (w 0x18ec0328c5f0cf6 0x2a1435d85ef0d02 0x1b2a3bdc8b50b5e 0x23dc6188ab70c3a) (w 0x318e35d87049787 0x1994632c4730b95 0x204440987d5182a 0x16ec55b8bc3112e)) (q (w 0x317c21c8c630b72 0xfac34b88b500ca 0x1a0433d868311de 0x17bc31d8a850d76) (w 0x2b7a408c77b0b5e 0xf4447188e5070e 0x18ac36c822704e2 0x1a0c13288f3116a))) (q (q (w 0x90a56fc309058a 0x13d40078c2305ce 0x184c30a8c310066 0x23e4620856f15be) (w 0x19462f867b0e02 0x22d454286bb0d02 0x23b4226877b11de 0x23cc40883f10866)) (q (w 0x318c2d785ef0c76 0x204631186608ef7 0x20d245ac34b1735 0x2a8c04188e503ea) (w 0x20743a186ef033a 0x1f043e188291042 0x23e443c81370a8e 0x20c0ce47c18372)))) (q (q (q (w 0xcb4017832a8f87 0x2b7e03184389053 0x1b8260ac0831069 0x9644f14c5f86aa) (w 0xbc610482f084b3 0x1aa2121c2050485 0x17fc35646a98bfe 0x1abe2ff86ae8d5b)) (q (w 0x9f2177c20905dd 0x17fc355427d840e 0xbb610482ec8d57 0x2782175c20905d5) (w 0x17fc35849e18bfe 0x278e10489ea8d63 0x2d2a4f5c6c31535 0x1afc5c24a9b8b72))) (q (q (w 0x2e1635a8c369697 0x302a5b1c5b716c5 0x7fc1334c0b8b6a 0x18862f9862084cf) (w 0x10c2348c5f70d21 0x17dc349443187b6 0x1a3e2fb868e8d27 0xb4a16ac20105a9)) (q (w 0x80416842d38402 0x19262fa864885a3 0x1272250c3dd0941 0xf7424f449d87ba) (w 0x8b60fe822c893f 0x17b21fdc3d907f5 0x26c5ac45ed8406 0x30a635c8c2896b3)))))))) (q (q (q (q (q (q (q (w 0x2592531c6b314c5 0x1ad46114c679642 0x277610089dc9847 0x1ea2135c20704d5) (w 0xf6c5c747a987b6 0x8e60038238971f 0x2387c70f0001 0x1c2c00047118e22)) (q (w 0x638680008e17 0x84a386c74d0425 0x1d44109474d8e9e 0x84e3a982128e9f) (w 0xf8a3a8c79707c5 0x1e9420a43e38f36 0x1d4e3fa865c882b 0x1cea32ec7f90cb9))) (q (q (w 0x204c398473b9042 0x1c9e3fd87268e63 0x1cca20ac7fb0829 0x1f6439e47338fb2) (w 0x1cd63c987348e7b 0x1f7239fc7930e7d 0x20643d047939032 0x1d5e40c87568f2f)) (q (w 0x1c2a3cdc81b0fbd 0x206c3a6470b9036 0x1d4640d87508e9b 0x23d0c80b0fd1) (w 0x202c3a740019016 0x1e6640587988e9f 0xf8a38fc7f70e3d 0x1f3c38743e38fee)))) (q (q (q (w 0x1e763e7879c8e1f 0x1d82392c7850e49 0x1e143b647618f0a 0x1c463c287108edb) (w 0x3a102c205001d 0x82c00742198432 0x7ee0fd800e8417 0x3a103c207001d)) (q (w 0x85c00742098412 0x1e16461800e842f 0x3a3d2c895001d 0x21dc00747cf91ae) (w 0x1f7646d800e8fb3 0x89a007c833001d 0x2c1134007800e 0x3600682268017))) (q (q (w 0x89e2f883df0bd9 0x2eca2f6c1bb1729 0x71c5db47df8396 0x8e62fe82388fd3) (w 0x145628a850d0f39 0x12ca3fac24105d5 0x1fde07282090802 0xc3c38082910019)) (q (w 0x90c19686d913c2 0x100c33e861b04b6 0x12cc00280df01ca 0x30c421c83eb089a) (w 0x19463185b50b66 0x17bc54286bb0c76 0x1fe647985af0ef6 0x30123fdca2506d5))))) (q (q (q (q (w 0x1c104480b827e 0xe141e548138016 0x206e22c86649033 0x2392410c40b145d) (w 0x2e1c0ce483387a6 0x2256387876a90ef 0x230e3678a4f09cd 0x235e4708bf70222)) (q (w 0x304a3fdc7fb0e85 0x195433248db826e 0x2dde2678b76972b 0x2ece33e84d10d01) (w 0xde25dbc19d112d 0x4243884c0582a6 0x1c4a634c19f021e 0x28a42a44c6b8726))) (q (q (w 0xe3c2ba813f0de2 0x31be34b8b8498db 0x5440d980530315 0x47408b820a98e3) (w 0x31d61d683d498e7 0x31de1c3834b0795 0x12ca61ac5eb1869 0x3942594c7981be)) (q (w 0x31f61f5853898f7 0x179263fc7110fc5 0x32062d0848103e2 0x2c00680071555) (w 0x3216247867e9907 0x5d2643c2290c31 0x4dc5c14c89800a 0x7cc42c88791917)))) (q (q (q (w 0x45c1964c8d8372 0xb144e24c8f85ce 0x1d1428b8c18938b 0x31461998c509833) (w 0x21e41c3815f11c5 0x225a648cb990796 0x7440e2887902aa 0x19ea649c34b1922)) (q (w 0x14bc6374c958d06 0x326632286ea992f 0x151a64dc7910795 0x2a342734c9d9452) (w 0x125c28b81010a8e 0x216428b88d6993f 0x2e6246bc1ed112e 0x23945518acb9596))) (q (q (w 0x2fdc0dc849711ae 0x1b043618c5511d6 0x23b42ce88790ad2 0x166c47c86850b12) (w 0x17ac3228c4a91af 0x200440e866f0dd6 0x4dc2a387c5143e 0x16dc4758897092e)) (q (w 0x235e46b87050b6a 0x145c461c1051185 0x32861e9833310b2 0x2d0c0d980291791) (w 0x4cc09b85eb112e 0x287c56285470cde 0x32841bf86ef103a 0x2b2a5a1c4970d0a)))))) (q (q (q (q (q (w 0x23945838aa303aa 0x1b0c47588e11686 0x122c41a87050d82 0x21e42b485d10bba) (w 0x235c47c868511da 0x23e42b488f70d0a 0x23b42ce88790b36 0x23d447983f10b12)) (q (w 0x1ad438248d78ff2 0x13642698b849597 0x235e46b88f307e2 0x23cc1ac835b1905) (w 0x2f265c385469687 0x1bc4650c6450cc9 0x327664e86ee9947 0x151a652c38f027e))) (q (q (w 0x329e377880b0cda 0x18ea654c64f0cc9 0x1bfa655c5eb0c8a 0xb345ea4cad89a2) (w 0xe5450d86ee995f 0x286e0ea86850aea 0x323460cc1011831 0x21640f68897092e)) (q (w 0x32c608284e6991b 0x230a659c02b0409 0x1c5c36748c38682 0x32d61fa8b8e8e2f) (w 0x32de625865f1861 0x145c08081c31359 0x32ee04188591973 0x122c41a849711d2)))) (q (q (q (w 0x23ac2db88970bd2 0x23d446b85e30b6a 0x19ba65ec8f70ff2 0x30d43654cbf8ffe) (w 0x2c7c47c4c358cde 0x203461a86851983 0x139c3dc8a4d0ffe 0x1c142db88970202)) (q (w 0x23d447584970a12 0x1b0c4704c358ff2 0x3304661c6851186 0x23ac42c8497186a) (w 0x32f4284852509aa 0x23dc46b88f307e2 0x312a61ac7f911ea 0x4042734cbd8c96))) (q (q (w 0x16dc5268897198b 0x330c3678705101a 0x1b3a661c34b0d0a 0x1e4440683cb163a) (w 0x1c12663c7bf149a 0x332e2db8cc98d86 0x404082889711c2 0x330c47c8cc709ce)) (q (w 0x23945f688590696 0x33360dc8497191a 0x333e324879d0fe1 0x23ac668c6c114d9) (w 0x1fe447a88d7199a 0x334e3f38620999b 0x31fc1134cd58e9a 0x33066618cc098ff))))) (q (q (q (q (w 0x30d647b8ccd1869 0x2aaa666c0950369 0x157c2b080db00c6 0x335e25185011802) (w 0x336618e866d0d9d 0x268466488e117ee 0x2e0c65c8745142a 0x225c28b81010106)) (q (w 0x336e0dc81ed10b2 0x2fda66ec18103ed 0x1d043c38c910d86 0x145c45a4cdf8372) (w 0x79c55188b590b2 0x1a1466f87c3112e 0x2a8e09981b90dce 0x1bec1bf86831169))) (q (q (w 0x2a8c47c864b0e02 0x4cc66d88e518c2 0x23a43fc88f50ac2 0x122c41a85e30372) (w 0x22d62d988d70bc2 0x216444b80831971 0x145c6604aa383da 0x134455188e510b2)) (q (w 0x23cc1f888b5091e 0x178c47487f911ea 0x235c2f0848b106a 0x1b0466b48b58b66) (w 0x23cc1f888b511d6 0x23b42d988f711ae 0x332447048b5986a 0x337e0e18b8299af)))) (q (q (q (w 0x225c166816911c5 0x1d2c3bb8cdf063a 0xd0408286cf102e 0x122c41a8cc911c2) (w 0x20d2670c1330b66 0x33842f281f519b6 0x324a66dc1330b66 0x336c472834b1476)) (q (w 0x23a458f88f90d0a 0x2eaa51dc5b30ac2 0x2162649c7451342 0x13544758a3b9476) (w 0x22d42848525099a 0x23cc1f88c3511da 0x1fe447a88f711ae 0x30d62ba8ca4916b))) (q (q (w 0xf5a652c39907a9 0x337a66dcca51686 0x19bc40288590e96 0x2e1465b86830bd6) (w 0x20d447588ed092e 0x336c47181470916 0x16cc47688970bd2 0x16dc3fc88f50b6a)) (q (w 0x14bc46b85e30e06 0x336e47983f1116a 0x2e641e58c110f85 0x19bc40287910e96) (w 0x137437185eb0666 0x2e143118cb70d06 0x239424588350392 0x225c47485e919b6))))))) (q (q (q (q (q (q (w 0x23ac2d988ed092e 0x16dc3fc88f50b6a 0x14bc46b85e30e06 0x137647983f1116a) (w 0x137447c86a1163d 0x23cc1f888b511ae 0x1c142ec8ba089bb 0x22d435a84dd116a)) (q (w 0x22d6099856089bb 0x198a46bc6231861 0x4fc6534c118c9e 0x15d42a34ca78aea) (w 0x11fc26e4cb7826e 0x7c465d883499b7 0x1a142ba87c09977 0x1ab23e0c8790dce))) (q (q (w 0x33863808b1f0622 0xb141bc4ce38caa 0x339e40087c499cb 0x1982674c02d0a0d) (w 0x1f144d086cb0c3a 0x33b6326866499d7 0x33b2677cceb0a89 0x18ea678c4dd08fe)) (q (w 0x9f431e4cf3889a 0x21e433b8be3076a 0x15a42b88c4f0e02 0x10ac2258cee8cef) (w 0x312c31d84350cee 0x16bc3bd848f0bde 0x19de47a88ed11ee 0x17bc58f8cf31895)))) (q (q (q (w 0x23e433b86830b5e 0x23cc641467791ea 0x320e313866297c7 0x1a74677c3b517c6) (w 0x15a432a8c4f0e02 0x28da679c57110f2 0x2cf424f4cf583b2 0x33be3538cee893f)) (q (w 0x313c670870110f2 0x192c33585690ae2 0x118c2e24c4f91de 0x291c3e984e519ef) (w 0x139267cc7c51516 0x118423485c514be 0x313c67cccf90a8a 0x23a447788eb092e))) (q (q (w 0x225c2de870499f7 0x33fe129862099fb 0x1714680c4730cc9 0x341654587d31a07) (w 0x1a0c37e881f19f9 0x1f44562866f1a0f 0x118431d85c50bd6 0x34262a285470856)) (q (w 0x23dc685cc5b0d95 0x26846838d0d8c96 0x2eda683c64b0faa 0x21e447285bd03b2) (w 0x238c1d3839d0e0a 0x18fc37e826506de 0x10ac23686830cda 0x1c6c4d085491a1a))))) (q (q (q (q (w 0x1f6c3ea8d070e96 0x192c6828d091a06 0x23a44778cfb189e 0x125c67c4bb791f2) (w 0x313c36088eb19f7 0x23a44778677176e 0xfc233bc8f911da 0x1c045dbc5a50b4e)) (q (w 0x4dc40f8879189f 0x11b40ce481f91e6 0x1d2c325881f0a92 0x207e3e88a1f0fb6) (w 0x123c31d842b0a89 0x19da682c77b0bde 0x19de47b88ef17d2 0x33845b7c4d316dd))) (q (q (w 0x34360ef83ca9a0f 0x141427e80df096d 0x1bbc14686489a1f 0x1fbc3244d118dd6) (w 0x345631286129a27 0x23da68bc3fd0d82 0x187459c4d1997d2 0xf5259cc6cb0dd6)) (q (w 0x239443c8d1b8762 0x34760dc81df03a6 0x122444b8c15033d 0x140c33085bd01ee) (w 0xf9c1fe86251a1e 0x207c67e4c158d82 0x23e4325853f182a 0x207e3ed874b0d82)))) (q (q (q (w 0x2dbc29e89a9166d 0x123c42c8d1d103e 0x17043e88a1f1a12 0x23e43258d190cd6) (w 0x189433b481f8d82 0x17042e284730cc2 0x14fc47c881f0c96 0x19de68c8cfb11d6)) (q (w 0x1254129875119a5 0x26842a286cb0d9e 0x207e40e8823143e 0x33ac3cc84950a89) (w 0x1bac68886450fde 0x118423c8475103e 0x344240fc68508e6 0x1fb43f9862107c2))) (q (q (w 0xa3412982fb0e26 0x1bac37786cb0d9e 0x1f4c3ea8a611342 0x1a1440f89a98b8a) (w 0x22cc47388f10cee 0x19c233bcd1911ee 0x33bc380481f844e 0x21e43258ce10df6)) (q (w 0x15a42b7857111f2 0x184a33bc66b0cee 0x17bc68b4c1587fa 0x106c20b866099a7) (w 0x1994210866299d7 0x23d466985ae8843 0x33f668e885899df 0x20d401580270169)))))) (q (q (q (q (q (w 0x100423e81b90c36 0x1f4c55585c50b8e 0x2a2c21a84510896 0xfc42f78d050c76) (w 0x23cc3bd84a5095e 0x23d468c8cef0d7a 0x19dc47a8cd30cee 0x1aec2f78c40804f)) (q (w 0x192c2d783e719df 0x123c33b88f511e6 0x346401388eb19f2 0xf942f78c4a9a0b) (w 0x123c47a853f0ef6 0x9c4758d0519f2 0x18ea013cd190cee 0xbf43484d058bde))) (q (q (w 0x129433d46918da2 0x1b2a684c6bd0d36 0x17bc65e46918d22 0x19dc47a853f19e6) (w 0x9e013856f11f2 0x186233bccfd0b95 0x1a7433e4cf387fa 0x2164080889699fb)) (q (w 0x342a68bc3d303ca 0x346647b86fb0d06 0x139427480cd0941 0x16ec0aa81ae9a3b) (w 0x26aa0cbc197112e 0x6be35d85af0c4a 0x65a1e3c3c71065 0x65e07b81b900f6)))) (q (q (q (w 0xfc43138ceb1355 0xc4434d843317c6 0x1bec5428d050522 0x1aec479864b0e02) (w 0x172c2338c689067 0x158c2dd8897179a 0x57421b874b0faa 0x2aac3df8a470082)) (q (w 0x1e7c24784b109ca 0x10141f983ff1882 0x23cc2d781af07ce 0x23ac45988e711e2) (w 0x20cc2f786bb156e 0x11e459e8d1c9a3f 0x129c3bd4b3d88c6 0x2aaa690c8f307e2))) (q (q (w 0x31044d584b107fe 0x10cc69083e70c4a 0x347c5428d0500ca 0x23e42bf857b10f2) (w 0x23cc35d85ef1066 0x340433b4d1f8ad2 0x346440a8a0d11f2 0x2adc2b488f90c96)) (q (w 0x1b2c67f86ce8cef 0x345c60182d099ff 0xbdc1bf8333062e 0xe1c6488bd285a3) (w 0x7bc1ea42f786fe 0xb4417b88e5062f 0x13a424c837f058a 0x11f42e1883509ca))))) (q (q (q (q (w 0xb462bf887908c6 0x335a17bc5bb17cd 0x15840af88e3059a 0x19bc2e5848f05ee) (w 0x19c437682d10b87 0x29345628a61141a 0x203440788150f22 0x1dac1138cff102e)) (q (w 0x1d443ce87e70fc2 0x15ec2b488e711e2 0x19142bf88790d0a 0x1dae319856485a3) (w 0x1b0c4718bc302be 0x345c4728b07070e 0x1bb4367837f0666 0x1f4c3ea8a611342))) (q (q (w 0x191455b88eb11ee 0x15840aa8be6960f 0x2adc58385cb05ee 0x23ac27284e9091e) (w 0xccc1e34b07956e 0x172c367837f0372 0x29843ea880d0dda 0x2c1c3dc8a47149a)) (q (w 0xb44202847907ea 0x2adc47585690c8a 0x21e447b88f50d0a 0x23b468f86770afe) (w 0x65c23842d1804e 0x170c338419789d2 0x203440a8ac5141a 0x1f9c3f08cff044e)))) (q (q (q (w 0x239c47887510f3a 0x342a1e3c8790d0a 0x2adc2e587d51342 0x157a2e1c8f70d0a) (w 0x2fac3674b0785ee 0x10ac0cb87ad1342 0x13a424785c3160e 0x34041e383f509ca)) (q (w 0x15ec55b88eb0ad2 0x21e447b88f50d0a 0x23b468f86770afe 0x33fa0cbc2d1004e) (w 0x342a1e3c7510fce 0xb440cb8a4d101a 0x347c47a86770d0a 0x9c4768ab711ee))) (q (q (w 0x192c4198ce0832f 0x65c25d857711f2 0x65e2b4802711da 0x1272168c6c30659) (w 0x34e338866f01a6 0x170e2558cd30ef5 0x19de32684330c75 0x1b043d6c5b90e09)) (q (w 0x9c55bc8ed10f3 0x7bc1eb4197832e 0x203c5308d10960f 0x1a143cc83c70fde) (w 0x33fc3d087ee8f33 0x2934530880d1a22 0x1e6424984e50f72 0x1a14231847908ea))))))))) (q (q (q (q (q (q (q (q (w 0x340a3ccc6851352 0x192c68c8815141a 0x239c478879911f2 0x65c47588f71166) (w 0x1fbe2108a5a8f43 0x23cc3cc88f90c96 0x23dc45988e711e2 0x65c475802711da)) (q (w 0x293c59e47998f42 0xf1e23a8479078e 0xbec12987130fd9 0x1b2c3678cff051a) (w 0x298440686eb0dde 0x123c27287b9149a 0x118c1e384bb19de 0xbdc38243c788f2))) (q (q (w 0x171c35d802711da 0x1a2c59e8a470faa 0x23c44798475078e 0x23ac47b88b311ce) (w 0x23d40cb883311f2 0xbde01388ed0f32 0xbec129840519a9 0x1b2c3678bc3051a)) (q (w 0x22cc47886eb0dde 0x10cc690425391ee 0x26ac0d786251a0a 0x123c64a41af8d76) (w 0x29844d084e504a6 0x1f443e987d5149a 0x20cc17b88f90b8a 0xfcc2f786bb11d6)))) (q (q (q (w 0x65c3cc88f5035e 0x20d2129c02711da 0x6e402b805d016a 0x17142e38aab08fa) (w 0x1f5420e841707fe 0x34143218a470b5e 0x123c258855309ca 0x33aa05ac3f30bde)) (q (w 0x2d4677877b0c96 0x17bc0d7825316ee 0x65c47588f30d76 0x9c476879911ea) (w 0x19bc65586ea816b 0x20344078ac514c2 0x9c55b80b4832f 0x2d650085c6804f))) (q (q (w 0x283c2e341af8dde 0x326c3ed42538796 0x23dc5f4802685ef 0xf1e31a8612804f) (w 0x185220ec75b0459 0x171a2a9c61b0836 0xe1467a45af9836 0x34142268c4a8f33)) (q (w 0x100428247a18bde 0xc1417747ed8d82 0xdf44d4c37b1067 0x285e50b819a956f) (w 0x107e20f842513ed 0x12d259ec15b06f5 0x30e45e1c56301c6 0x16cc1f5858b0866))))) (q (q (q (q (w 0x17842848a3a97a7 0xf9c2d988f316ba 0x7d455188349477 0x142442c8cc311ca) (w 0x23cc5ae89c70bc2 0x23bc2d988eb11ee 0x23ba41ac3e7004e 0x225a551c02719e2)) (q (w 0x17925f3c1e71976 0x38c41a4be996ba 0x199a41ac48f096a 0x242594beb8c4a) (w 0x20d451d4c038872 0x23ac01388ef11ee 0x1b3a41ac3e711ea 0x26846648bf717da))) (q (q (w 0x198432286eb1046 0x20d42b484850c4a 0x1a1401388ef11d6 0xf9c35488f711ea) (w 0x216241ac8f91546 0x323428488e51982 0x23dc4798be90bc2 0x9c477848507ce)) (q (w 0x230c66b4a3b892e 0x2f9c2f3850910b2 0x23b424b8a3b0b62 0x23d434288eb106a) (w 0x23bc24283e511ee 0x2a8c1f386a9004e 0x17ac30946a991f2 0x139c3dc87ff0cde)))) (q (q (q (w 0x106421288590202 0x2f9c3e048358a12 0x125c01388ef11ee 0x43c5c747c191d6) (w 0x1394275850d0196 0x2b142a2867308d2 0x1bac40e8a4d143e 0x15a431286610c8a)) (q (w 0x121441a87c10bd2 0x23b424b8cf1080a 0x1c0c2db85b3112e 0x23c447a86850d52) (w 0x23ac47c88f71166 0x2faa286c02711de 0x23bc28687f9090a 0x1aec4d5450d804e))) (q (q (w 0xe64138837a8d53 0x2fa429285e28f83 0x121466d45258b6a 0xff468748358bc2) (w 0x2ce2459c3e70d82 0x1432478ca611342 0x143601388ef19a2 0x23de3a18a8b196d)) (q (w 0x177451dc62513ed 0x121451d4aa39462 0x9c477850d19e2 0x1afc172832a804f) (w 0x225c2dd8aca8a1b 0x16ec3824b39804e 0x165c2c983f097cf 0xccc3418ba68b27)))))) (q (q (q (q (q (w 0x1e4453083cb0dde 0x11cc2e487db0fa6 0x1d7413345979742 0x47c3f64beb8e9e) (w 0x165e311859697db 0xf4259ccb3911d9 0x1f5c2e44bf786aa 0x306e2bf838f0faf)) (q (w 0x185430980330485 0xcbc18182f09873 0x4741208c8d8662 0x325628486e09923) (w 0xfc264dc62d07e1 0x3052293c52d0a4e 0x9a296c6b50c52 0xfcc3f44c159596))) (q (q (w 0x95c09988590c32 0x193c3198be30aca 0xf9c2688c310cc6 0x2e143fe86e30d4a) (w 0x1ad447788f30c46 0x142c2e24cab91d6 0xb344714cbb8aee 0xd545a188e10f82)) (q (w 0x9c6558b389687 0x32ae4768c150b72 0x330630984191861 0x2e82661c6330cc5) (w 0x2f345eb4cd788e6 0x1b7a5e6c5650266 0x26cc34188e51686 0x1ffc3ea866f0cea)))) (q (q (q (w 0x156c27387b9148e 0x1ad45f28bcd091e 0x142447a85b911d6 0x17ac6618cd70c46) (w 0x1ad447786231982 0x305465585b9004e 0x304a59ccb3911da 0x1ff245ac48f116a)) (q (w 0x188c35a8b8509b2 0x134c22989909687 0x188c5a186671323 0x1ff25e6c02711e6) (w 0x30561f38be58c5a 0x2ce2655c64d0cc1 0x188c3314b39979a 0x157a661c64b179b))) (q (q (w 0x2aec3804bc39786 0x330c0134cdb8ca6 0x33d632883f099e3 0x108259cccf11671) (w 0xf2a681c6dd0de6 0xe1c1e64d0b870e 0x194c1d287009a1f 0x1a8c1d086fe9a23)) (q (w 0x71c0808ba29a2f 0x2ce42d988349a33 0x1ad45f24d1f91da 0x347c2c4858b09ba) (w 0x23cc0138b3911da 0x2f942c6883497cb 0x20d64768b390b66 0x2f4a5f2c61d0c25))))) (q (q (q (q (w 0x2ce441a85310a56 0x20d601388f311da 0x15bc47a8bf919f5 0x2ce6477883511f2) (w 0x198a5fcc6b70e09 0x188c5c286831932 0x2fe44754d1f91f2 0xcc25fcc0271672)) (q (w 0x335c2e44d2185c6 0x71c68f8825141a 0x1b8266bc8ef10b2 0xb5c1bc4d1f86a2) (w 0xc443574d23873e 0x16f466b88969a4b 0x9c5fc8b3911d6 0x23bc41a88f90ade))) (q (q (w 0x194c1da87009673 0x2ce66788b3897f3 0x302635a862b1811 0x335e325862f0cc5) (w 0x1ff2693c61d13ed 0x305426e83eb0c46 0x1ff60138b3911e6 0x13761f383eb09b9)) (q (w 0x1ff601386b50ff9 0x27da694c623004d 0x13743fe8d2916ba 0x198a3fec8f31672) (w 0x34ae3118b398c9a 0x33ec47588f30a4e 0x23d441a856f0a12 0x23e241ac7fd004e)))) (q (q (q (w 0x2dca41ac83519e2 0x192c3314cf18062 0x20d641a88ee9a5b 0x1374697cb5d1955) (w 0x9c41a88f30a62 0x1dea3fecd290ffa 0x17bc20c8cc109de 0x1a6468f477b9356)) (q (w 0x9c41bb48358d66 0xe1c47182e51a3f 0x21640ef8ac906fe 0xd541ab88e517c6) (w 0x308c61c48e38666 0x2aac13986429a63 0x2f8c34084b10ab2 0x1b8c38288350646))) (q (q (w 0x12c434048358d66 0x34d61c385969a67 0x14d269bc0ff0335 0x172a69cc3e507d6) (w 0xb941bc4d3b941a 0x1ff4359877a9a7b 0x19fa3bdcd29004e 0x238a69fc69905be)) (q (w 0x1b8c69886830d32 0x15bc69485ef170a 0x23bc01387fd0d66 0x20d2471c8f90ef6) (w 0x308c30a8c3907fe 0x26ac2f785c31862 0x238c47686b30c46 0x170e01387fd0ef6))))))) (q (q (q (q (q (q (w 0x1acc3bd8695186d 0x170e01385c30ffa 0x19f23bdc6570df9 0x14b241ac67b18f6) (w 0x18b4333452d8bde 0x1fe426e88f316ba 0x9e01385c30ffa 0xfea26ec38f194d)) (q (w 0x1c443d487a307c2 0x151c00f804f0192 0x7e27384e50a8a 0x28ba1f0c29504f9) (w 0x1d343b245c3848e 0x1e9c21847a38586 0x144c658443194ca 0x1ea62c985628f4f))) (q (q (w 0x1f5200fc497003d 0x1fe62e387d311e2 0x171a38ec5eb0e39 0xf9c2d547fd935e) (w 0x23b6336831c91c7 0x1a3a478c111033d 0x2f6a47cc79d100e 0x1a5c33d49ab82da)) (q (w 0x107c5b783f0986f 0x266c3ed4c7b8c96 0xf941f585329337 0x32c60f283d4994f) (w 0x1f445268a1f003d 0x1e74403401f8b8e 0x34a628885ca900f 0x2ca26a0c4a90ac1)))) (q (q (q (w 0x12da594c387059a 0x310c2e54d43899a 0x35163de88029887 0x139a671c3eb19c5) (w 0x125c2724d47892e 0x352e3428b9a9a93 0x353608084971359 0x13aa6a7c1170361)) (q (w 0xdb26a8c545151a 0x4040cf4d539446 0x9e01388e89aab 0x1dca474c6a30dc1) (w 0x11643304d5781fe 0x4145664d5987e2 0x356e07284b4959b 0x19826aec35b0dc5))) (q (q (w 0x357e32a86fb0dae 0x1b7c357c4d50d5d 0x358e35c87049ac3 0x1b8a6b2c13f0a8d) (w 0x37c1024d678d72 0x78c41b4d69805e 0x196c4804d6b90f6 0x172a6b7ca091adb)) (q (w 0x53c45c499b9336 0x35ce0ed885a9ae3 0x216a5ffc57f17fd 0x6c26bac90f0a2e) (w 0x77442d4d7783ce 0x35ee1a5890e9af3 0x216a6bec27706f9 0x17bc3214d7f83a6))))) (q (q (q (q (w 0x360e0e8885a9b03 0x35c26c2c38f0de1 0x26f46874d7182a2 0x361e13d837c937b) (w 0x20dc2b881e310f5 0x14841a582529b13 0x5040a1871084a7 0xd141c883ca9b17)) (q (w 0xf2c17e86ee9b1b 0x2c0c6874d8f8722 0x16741f84d91870e 0x15c43cc4d938b42) (w 0xe041a183ca8f33 0x365e0b485669b2b 0xdf253ac70314e9 0x22e26ccc37b060a))) (q (q (w 0x366e485800d0016 0x1fe26cec6850cdd 0x2f023fcc6850ade 0x1c6cd4d9f8ae2) (w 0x368e0e3885a9b43 0x2e7c4808cf91205 0x1fe46d188990b7a 0x17ac5f247f98ade)) (q (w 0x1ffc406866f0d96 0x40427387b9149a 0x240c44c849710b6 0x1fe448385b50b6e) (w 0x1c0c284890f0d0a 0x14c43118d2e8ff3 0x149a5f2c90b0a5e 0x33ec48186231956)))) (q (q (q (w 0x15bc48085091216 0x24343fc8be5120e 0x23ec31b8b568ff3 0x50c2b286650ce2) (w 0x1e4c6348133044e 0x119c532879f033a 0x171c2e5857b08f2 0x20543a58ac5141a)) (q (w 0x18743658817101a 0x12ec26984cd0cce 0x2e8448785330d0a 0x241c48188991b46) (w 0x16cc2dc85bb1202 0x22dc47f87f9120a 0x243455a85091212 0x1e4e32586648977))) (q (q (w 0x27da25dc4bb1222 0x1b4c38247f98c46 0x33ec48046d38cc2 0x241c4818b578ade) (w 0x1b4c32685310a4e 0x142448587f91222 0x1b2a369c4bb121a 0x1bac41189a11752)) (q (w 0x1fe634285090ade 0x35242a284691201 0x1bac40e8a4d143e 0x20c4804be5892e) (w 0x20dc44c8d4d1957 0x15d443d81f103ce 0x216c48181b917ca 0x1fe448385290bca)))))) (q (q (q (q (q (w 0xfc448884d30d0a 0x242c322864d0c96 0x12ec4868ab50a12 0x1b4e369890f0cca) (w 0x1c143fcc6090561 0x13342af863717cb 0x193437583f10ad2 0x203c53086650c8a)) (q (w 0x142448586850d96 0x187432d88e1156a 0x31ec52d8ce29b47 0x24346d186669b4b) (w 0x1b1c6d289110976 0x242c55a86d3120a 0x12ec4808acb121e 0x1354266867a8977))) (q (q (w 0x17bc33b83f10da7 0x33b41f84da38d76 0x12ec35d85ef0da6 0xada25dcab51216) (w 0x13c43824ced812e 0x242c6d1855f1786 0x280c48144f1956a 0x241c2b7848f19f2)) (q (w 0x51c3ef4cf98a12 0x22e413c80669b4b 0x47c08c8d711ade 0x240c43d86c10a0e) (w 0x298467c8cfb09ba 0x1f443e9871b143e 0x11cc2b785c50fb6 0x2264631890d08ae)))) (q (q (q (w 0xfac27889051b4a 0x29fc47d890b1322 0x11fc48384550896 0x142425d8483106e) (w 0x338a278c65b11c2 0x318c27889111596 0x13c625d890b1322 0x16f44828da51131)) (q (w 0x198c31185330b72 0x241c53f88fb09e2 0x1154225847f106e 0x2ad428483eb0906) (w 0x13c632d88e10976 0x23f443d83a907a9 0x28342e289b30afe 0x2c440a88991b36))) (q (q (w 0xadc3658099012e 0x187431386050d0a 0x18ec6828663121a 0x33e632d88e108e6) (w 0x9b467c865f078d 0x15921e3c65b11c2 0x15fc482887b02b2 0x1a145fa8cf98ade)) (q (w 0x24c04b890d1172 0x190c15a86450bde 0x238423983c70c7e 0x33e469a43c78cb6) (w 0x22e444c81cd11f6 0x24c04c88fd06ee 0xad41ac830b0606 0x8fc32786351b36))))) (q (q (q (q (w 0x184c30c86630466 0xf1c4878623174e 0x2c7c483848d1222 0x264428487030baa) (w 0x135432d88e10976 0x2ad427883f1099a 0x33ec48143c79216 0x318c382890d0d82)) (q (w 0x2c7c48885090ade 0x2ad427883f109aa 0x2fd648584bb1322 0xccc1a583d711f9) (w 0x125c0cb8cf98d9e 0x65e35d890d0d0a 0x4cc0a987c31131 0x205c0c688fb0e96))) (q (q (w 0x2e6c367837f070e 0x185a5cecb9d0696 0x8cc33182b10c6a 0xea41af8cfb8c4e) (w 0x2e7447e83d507ae 0x65c342857510f6 0x20dc6318705121a 0x122c487890310b6)) (q (w 0x241c29785290bbe 0x157c488890517ea 0x12ec4c88509163e 0x135426b865b11c2) (w 0x2ad427883f1099a 0x306a0cbc3c71216 0x5ac43d88fb0382 0x26445c889902b2)))) (q (q (q (w 0x18dc30b82b5047e 0x10dc33186450c66 0x5640e0887a878f 0x1d2c44c88b9033a) (w 0x205c03d8099012e 0x187430486cb056e 0x2b2c4878685078e 0x158409984370e0a)) (q (w 0x216a0acc65b11c2 0x6645d143c79706 0x40442d4b9d88de 0xf1c5ce819f17eb) (w 0x240c2e587db0e96 0x5642dd88990b72 0x2c7c4888907091a 0x65c6d1890d09aa))) (q (q (w 0x2ad427883f1099a 0x12ec239890b1322 0xeb46d043c78a12 0x21ec47e818d0752) (w 0xf1c0dc81c1039a 0x15742dd8a991132 0x241c24681590e06 0x196c47084730a12)) (q (w 0x24340cb84cd09ae 0x135458f89111b46 0x264455a84f107e2 0xada0acc90b0976) (w 0x2a6611f83c7813a 0x33e25cec1631172 0x226466f87451342 0x20dc0998685173a)))))))) (q (q (q (q (q (q (q (w 0x1584487890310b6 0x14bc29485df0916 0x243448881590b66 0x14246d18437163e) (w 0x196c47084bb1322 0x13c41f884cd09aa 0x5660cb890b156a 0x238425dc2790569)) (q (w 0x56421c805f0cb6 0xdea0acc19709e2 0x564480419784ee 0x13c62f786d282b3) (w 0x12ca2efc605056d 0xc1437f4b9d899a 0x13c635d84f099bf 0x30fe2b78c3f1a91))) (q (q (w 0x243c42d8c7711f9 0x352424b8a8e98ef 0x33e64dd885a951f 0x14c24f9c10113e5) (w 0xada697c52f1a5e 0x35be201802d0066 0x2ad44858d2b0a4e 0x240432d88e102b2)) (q (w 0x24343428cf89b37 0x366c487850909e2 0x26bc4858ab507e2 0x2c7c48885091366) (w 0x242c1f884d309aa 0xf524d7cab508e6 0x172c1bf8cf98372 0x20545308a0d0dda)))) (q (q (q (w 0x28043764da3901e 0xf440dc837f0b96 0x368c367833307ae 0x26bc47e86630c8a) (w 0x1424278890d0d0a 0x2c7c4888d9b121e 0x242c1f884d309aa 0x26be55a866708e6)) (q (w 0x30c26d1c2330c29 0x1844307870509ea 0x26bc44c8099056e 0x56455a8667091a) (w 0x1704480865b11c2 0x26be27a87048c23 0x182c15b802d16e6 0x23840ac86110c0e))) (q (q (w 0x26ba308c9010cb6 0x5642e08ca709ee 0x198a27bcd9b0c22 0x181e0ac87050c0e) (w 0x19843018c7d1895 0x181c27a85d50b66 0x241c6cd8159156a 0x14a46b744f589ee)) (q (w 0x13dc48384f50c9a 0x564480865b11c2 0x6ca0acc90b156a 0x13d62db815303ce) (w 0x1512266c4cd18f1 0x181e2e384f79442 0x18462a58a8d09c9 0x26be0b281611171))))) (q (q (q (q (w 0x190c31e844f0871 0x14dc1f3853a9443 0x14ee40386908a6f 0xf4a348c90b1b41) (w 0x2c9448748078752 0x1a42592c5210a26 0x2ef25b9c3ad0752 0x31e605e82610852)) (q (w 0x31f645c89d91a65 0x329e16f86990cf9 0xac26b7c1e907ad 0xe5c3484d9b8466) (w 0x3841bb4da18732 0x240934da586f6 0x63414b8076824f 0x4dc0ce4da78316))) (q (q (w 0x36ae52d85609b53 0x2bf26d6c2cd0ce1 0x184c30d861d0452 0x37401482089b5f) (w 0x36ce225848c9b63 0x36d61f884d30ac1 0xf02581cb030799 0x28fc1e74db7860a)) (q (w 0x36e66a18504947f 0x1a026ddc0dd0411 0x9d455b4dbd8956 0x36d65c08db49b7f) (w 0xae26e0c23d065d 0x28fa6e1c207040a 0x4644674a3f8676 0x96c1214dc5823e)))) (q (q (q (w 0x219a121c6130c36 0x7541e64dc783be 0xf8431d4dc9870a 0x4640d843e18c86) (w 0x37360b381b29b97 0x19ca561cac30ce5 0x2acc4c24dcf859a 0x374e166831a9ba3)) (q (w 0x1412033c18500cd 0x1ba0c2c4250836 0x3492391c0010e46 0xb430d46f78dee) (w 0xff46da4d258056 0x6da6dac5070a02 0x28126eac16301be 0x49a6ebc11d022e))) (q (q (w 0x145c4dd41278006 0xcac08e8dba9377 0x2b5c3764dd9865e 0x12d626784b49bb7) (w 0xf9c2c88cad1b55 0x32b631186148b23 0x1c5e34285210e2d 0x6ca6eecab51819)) (q (w 0x1ac5704ddf82a2 0x39c0be4de180d2 0xdc417540e78276 0x1bf422683050c82) (w 0x1c1209dc6510df6 0x153437f46418ab2 0x190432183710e0a 0x109441a86df13c6)))))) (q (q (q (q (q (w 0x39409d83f10a4e 0x1b4c34a867d0cf6 0xe741ae413b8d66 0x17f46e882eb0dfa) (w 0x1b1c09d8225043e 0x1acc33e867b01ca 0xe9437e413b8d2a 0xc0c2fd88130ca6)) (q (w 0x1b845bd86dd13c6 0x19f433d80e50276 0x190a09dc6b30d2a 0x20ba2a6c63d089e) (w 0x20fa042c085011e 0x21604288a10102 0x6c26f1c11109cd 0x4d44414de582a6))) (q (q (w 0x171a6f3c9171142 0x2ad41f84de98afe 0x19dc2ac863b0bfa 0x1b4c38284ed106a) (w 0x18f2276c6b30cf6 0x2b7c1bd4deb8c9e 0x18f414c864315bf 0x9c42a683f1094e)) (q (w 0x278c5bd83031026 0x17ec33e80e50dc2 0x1acc33d84ed0dba 0xc20182429bdb) (w 0x4443b94def8872 0x19ec32088349be3 0x19042558ade8c83 0x18f414c8ded07ce)))) (q (q (q (w 0x278c138854d0c86 0x2dec37083031026 0x39427686dd0bf6 0x13b6359867d0cf6) (w 0x1906495808f1139 0x1f3a56fc70f0ebd 0x37b64c0800b000e 0x248400580071179)) (q (w 0x37d60b4837c9be7 0xac26fbc09d0369 0x2c0038207040a 0x37ee50688029bf3) (w 0xad4158805b1965 0x37f624b8bc09967 0xdea6f9c00d1be5 0x36946594dff82ca))) (q (q (w 0x37e60068df89c03 0x9a4700ce0106f5 0x38164558df91c07 0x12de2aa84cf096d) (w 0x22ac003800b0f49 0x1b322aac8ab001a 0x344604ddb9bb6 0x381e49a80070016)) (q (w 0x382633e8bb313c1 0x382e04d809d0431 0x1b3a706c6851869 0x154c2014e0f8ffa) (w 0x384e38c88149c23 0x185270ac5ef0c35 0x125c61a4e178bde 0x38661858376986b))))) (q (q (q (q (w 0x186a70dc2570561 0x133c2594e1d87e6 0x1ab659d86ac9c3f 0x18f259dc26d0571) (w 0x3862710c26d0ca6 0x1ab43554e198606 0x15bc2b888908d5b 0x5940b088d29c47)) (q (w 0x14844284e25923a 0x14844334e27911e 0x2d743334e2992e2 0x24742b8887c9c57) (w 0x38be0a78dca9c5b 0x372e2de81611b95 0x27404c809b001d 0x38ce04e81b69c63))) (q (q (w 0x173271ac5bd023e 0xcc271bc47d0afe 0x6da71cc6c50476 0x15fc4b94e3b8142) (w 0x255271ece23110e 0x1a144254b45968a 0x1741bd4e3f909e 0xde2720c1650366)) (q (w 0x1bf26d8c1b31b62 0x1eec6a34e438d2a 0x39163ab87e48f77 0x2cc05d845700f1) (w 0x36c67208db09c8f 0xf4a720c1cf106d 0x9dc5104e49872e 0x39363418c849c97)))) (q (q (q (w 0xe641cb8e1b1bf1 0xfa42fd8c309c9f 0xf9c2d84e518bf2 0x38f455c4e5387ca) (w 0x394e7298b6a9573 0x369272ac35b07ad 0x16d42594e5784ee 0x8fc15b4e598b66)) (q (w 0x33b272ecd251cb7 0x24c3d242318462 0x121c1f84e5f812e 0xbc15b4e618902) (w 0xa542aa4e638052 0x399e7318dba9ccb 0x39a6381832f0656 0x114c5188a5b0b55))) (q (q (w 0x3812735c4d9176e 0x381614c821b0442 0x158a736c26d1bd5 0x214a0aec43702ba) (w 0xfac2464e6f8a42 0x2eb403083789ce3 0x2cba739c3090622 0x39ac3804e758c96)) (q (w 0x196c44b4e6b8dfa 0x39e632b84209cef 0xac273dc65b1141 0xa446f58e7d8c0a) (w 0x39e47358e7f8cc6 0x22ac32b8e7b112e 0x15242158aba9d03 0x1a8c1d086fc9d07))))))) (q (q (q (q (q (q (w 0x18bc3334e858c96 0x214a744c9911d0f 0x2d742f04e8b83be 0x3a1466b85549d1b) (w 0x3a3e1ab8d669d0b 0xc2c748c64b0df9 0x1bfa749c6a30dca 0x144c24f4e959462)) (q (w 0xb3422180eb0816 0x5fc0be85c90b8e 0x28341b58d6501ce 0x1e3c3bc8a1f0e76) (w 0x4fc1e587870f12 0x2edc4528875070a 0x77c58f856914b6 0x214c44c8e95114e))) (q (q (w 0xc2c1ac8351113a 0x22a444f88ab0666 0x3a42454c62d0d46 0x1c6c1b58e9586fe) (w 0x125c09f8d650f92 0x296c5db88a510ea 0x2c7c45688ab0ad2 0x226445188ad059a)) (q (w 0x1b8435c86b70d66 0x1a8c749862d1152 0x3a1444d8cd70aaa 0x3a1636b8b1e9153) (w 0x26442698b9507e1 0x22a4455862d1d0a 0x12241f848a99a5a 0x3a160af8560972b)))) (q (q (q (w 0x2e72749c3b30dfd 0x15bc4524b9d8a4e 0x21d40e988529d2f 0x109420c86a89d33) (w 0xbac00483e09d37 0x155474ec2370466 0x19ec340869917f6 0x155274fc5ef0d76)) (q (w 0x18ac30a4ea19846 0x189c74e86149d47 0x190c14a8bfb0aaa 0x3a762f786bb1a0a) (w 0x2f726dac5b91b69 0x155413e8bdd8466 0x3a9603285ef0d76 0x10e438083eb1881))) (q (q (w 0x106c2018db50f42 0x86c148826d1872 0xb9c07080dd1d4a 0x22ac00280e505c2) (w 0x19431b85ef0d76 0x3a9e12f832e9d4b 0x18dc21c844b0cc9 0x9b473b4ea980ca)) (q (w 0x1a7c1758ea70aaa 0x10cc1f884a70cf6 0xcc0188c311d52 0x3a943d2840107fe) (w 0x22842f786bb1156 0x189c6184ea580ca 0x9c420083ff0aaa 0x1aec75282df13b2))))) (q (q (q (q (w 0x12ca752c0650bde 0x1e92753c403000a 0x3a9a754c401095e 0x1e92755c3f10866) (w 0xf941ff8c4b0962 0x1a045d98ea91d56 0x22ac31b80651d4a 0x1e92752c5ef0d76)) (q (w 0x300e60184b1086e 0xffc601864b1881 0x1aec45583e707fa 0x17bc752854d0c7a) (w 0x3746da84029d5b 0x8e2757c00501c2 0x1a7c75787a51bd6 0x18f421b84a70cf6))) (q (q (w 0x153475683f11766 0x1aec2f788ab1d4a 0x17bc6f585549d5f 0x18541198e769d63) (w 0x19ec34f8eb10c4e 0x10e40018403094a 0x153475683f11d5e 0x17bc35d88ab1d4a)) (q (w 0x1a7c74e4ea59142 0x1aec5d984a50cf6 0x100c6068e9d8bde 0x3a9468288ab0006) (w 0x3a7467a8c40981b 0x1aec45584011d52 0x33d67528d050bde 0xfc475386511881)))) (q (q (q (w 0x9f2328c5ef0d76 0xa5411c82df056e 0x2ecc69286431a0a 0x182c32886bb0bde) (w 0x303467a8c310806 0x34142f786bb1156 0x1a7c11c46519d4a 0x303635d84a70cf6)) (q (w 0x100c606867707e1 0x190c68282951156 0x303632885ef1d4a 0x303454d806119e9) (w 0x17bc75286430ca2 0x228413c8e768ca3 0x2a6e2f78ea50c86 0x310407086f30ac9))) (q (q (w 0x3036258867b0d02 0x214c67ac5171185 0xba4340848f1cef 0x8dc119889907c2) (w 0xa5435d869d0aaa 0x1a0c2f786431a0a 0x230c196889885d3 0x3946b488530a2e)) (q (w 0xba462089e1091e 0x1e9460688350d06 0xffc2a988a31536 0x341432883e707fa) (w 0x1aec45588af1d4a 0xa5475042e98bde 0xffc6018d050c86 0x1a5c2f783e50832)))))) (q (q (q (q (w 0x3992328c2e90d32 0x30c42a68d050c56 0x3aa432883f11d56 0x1a5c2f786bb1156) (w 0x3a7a328c2e90d32 0x155431586150066 0x17bc35d8d05052a 0xb9c3d248c385d2)) (q (w 0x1aec30a8c390066 0x2a6e19782ea93c3 0x230c225844f1021 0x1a5c45583f10a9a) (w 0x113e2f782e90d32 0x17bc10d8e6d13c1 0x113c20c86291d42 0x1aec34c86510d02))) (q (q (w 0x13b2227c2e90bde 0x1aec2f7867d05b6 0x3aac2ac8bee8ca3 0x19ec59d8acb07c2) (w 0x13b2461c5ef0d76 0x19442aa88c305ca 0x34940198c310c56 0x3aa407287a507fe)) (q (w 0x22ac227867b0cfa 0x113e17485ef0d76 0x1b7427c86290805 0x22ac33d8b9d1596) (w 0x153400480030d76 0x113c1398643086e 0x1b8a328c5ef05d2 0x230e31485530646)))) (q (q (q (w 0x194434b83f10832 0x30a42aa82730a9a 0x113c35d88ab05b6 0x1552328c5ef05d2) (w 0x18a46118d311c0a 0x18f42a683f10832 0x1a5c34c82eb17f6 0xc2f786bb1156)) (q (w 0x1944174844f0012 0xba42f7865109da 0xfc41fe8c028833 0xc45586430a9a) (w 0x10645d98681089e 0x308a328c6bb0bde 0x155432683f1156a 0x194403282731a0a))) (q (q (w 0x106433e8bb30d32 0x1aec45582e9089e 0x18941f842e98bde 0xb6c5d984198c9a) (w 0x9cc68282430aaa 0x22ac001806504f2 0x17bc35d861b04b6 0x1e92139c2e90d52)) (q (w 0x19f413e80e5047e 0x1aec34c8ca70cf6 0x1e9411f827c889f 0x19ec33e80e505be) (w 0x6518d76 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,19109620060948193422948365795913383968),(19,1425454),(30,954875282531164297),(51,547230554390646771201988477067),(66,86871082655759),(90,1715924790516842528),(105,916177787583101432530488442964),(115,703177750965524787600633831443),(147,117659959222411),(157,1139547611231699126),(172,14564114486),(174,999920078253432971),(184,981886983952629915),(185,3383607),(194,9076847545038497456278),(203,103366643802266),(215,37783211944482009621430304),(253,80273610948643),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(265,14905419600110310195234),(266,92918531571846),(267,95117554827398),(268,99515601338502),(275,2900067),(278,1324083581899038726),(280,96218610016391),(284,9076865561633681145991),(289,9076816006644751515782),(297,36573585126059736060657689),(300,13423141001),(307,1342097980676988938),(309,8412526041763226640530),(313,1094468728299544606),(318,837765199746654346),(360,101167352135830),(361,11289920813158069854226),(362,11289920815357093109778),(364,9076626847213997441171),(372,133604018733086),(373,837769598330101906),(374,1089973376620331187),(375,1089971177462849682),(376,1089973376486105234),(379,1589806406616678432),(395,106115489833105),(483,96218408804487),(484,11806479192865622130736),(496,1017924578943811722),(497,14794739153262386675778),(509,1468216364308684806),(522,128452205653182433972502536),(524,130307766124756),(526,1819479540909793286),(527,16980320457),(528,1933513),(531,8006823787224095662220),(536,247613398177322352499382304778),(551,41377150553942801896823628870039191582),(590,12470404365078758055954),(591,2312442308819152052944432278290450),(592,12470512453668838203410),(602,1089992620221554834),(603,1089992620019769490),(605,11745214603),(614,981904030141407383),(622,940939013525403965817992208413),(630,1121530463943147702),(632,16309231829),(634,1013412731167154318),(635,1589821252104241226),(646,1094477526137757862),(650,122408203798455938494070850),(658,1026944424864309408),(659,1121521666105204940),(660,1026944424662982860),(662,136905506873545),(664,1121521666642092236),(667,136354476007638),(669,511805285337479959051515661745160391819330),(678,15168282794),(681,135255098466470),(682,810742502202261534),(706,2028478672963555933725056765018140),(712,76472970805842434950922394),(713,1026942225773822109),(715,75260244393928839265746976),(726,1135030266232520860),(727,29319845722928921511723030),(737,16617053857906804222948496783695994914),(742,299616551934913576221182001177),(751,128108339781774),(758,26296350451642499535708185),(771,29319845736440270149992480),(776,27506309415048039130251290),(784,197919140020264),(800,864777994169081871),(804,200118431744044),(808,40546383056577229476258749457363976222),(814,27112620078),(827,15168397517),(835,13872496542212319518776),(839,13724918087124272185396),(840,819754099772031030),(841,13724936103172250435636),(852,16309354694),(853,1135043461982863540),(854,9150688575525389566132),(855,1135041812513890484),(856,1135043461982617780),(873,1108019114164297941),(891,1103514964445528253),(899,14351864145614343323654),(900,767597478699402697084172967958),(901,14499438098204019736582),(902,14315123789751604543522),(903,14942159955973048975366),(904,15089733908562725388294),(905,15089887040847405711394),(906,1400713496383414322),(907,309521584070576447955929595929),(908,1932097572630560800),(909,3547451),(910,1860111448459337810),(911,3285257),(913,1541626551262151097847801211600902),(914,3350797),(915,3481873),(920,3449113),(921,3514649),(922,3547417),(925,3416349),(926,3514653),(927,3547421),(928,3383583),(932,3514655),(933,3547423),(934,14499591230488700059682),(935,14647165183078376472610),(936,14499591248083033849922),(937,26307313710),(938,16309272759),(939,3186983),(944,3350827),(945,3383599),(948,3186995),(949,8744779129014718185626),(950,3350835),(951,2892087),(953,16926990841650492131688462),(955,3547447),(956,3383611),(957,139104597016749),(961,14020088512500852293692),(962,80273610948675),(968,3547457),(969,2072784),(970,2028448957264014187361744988487686),(971,3187015),(972,29319808829428677921341469),(973,3219811),(974,14942313105852063088706),(975,15052993570294320398402),(976,133606502277338),(977,247603725700719154157431570448),(978,711649014735487006),(979,12618009843415447429145),(980,68916963058801972490772634),(981,3383631),(982,16510574807),(983,3481935),(984,3187027),(987,2810177),(989,284755528881373903497283764246),(990,3514711),(992,106115422855322),(993,10551893412126692425745),(995,3514715),(998,1108013066850066607),(999,1089951383434608754),(1003,37782916796576829731733536),(1004,702641815480746012),(1006,1116972981198831736),(1007,3579064710499651502097),(1012,3579060201952221806617),(1014,999917878961684615),(1015,1139540463399444699),(1018,6862999541770378952839),(1019,8043735295270199910538),(1020,135805323829418),(1021,1292566082363998234),(1022,1697910392007360544),(1023,3416435),(1024,3449203),(1027,869295895300276381),(1029,11585118278274758623261),(1032,16712040656),(1033,8412526043962317013138),(1036,11806208973589243494429),(1037,14832763085),(1039,1666526483470770226),(1040,16617155289764583561958767352223170594),(1044,1107986675685277831),(1049,1089975025887764626),(1050,74357941011906633402073300),(1067,80273610948632),(1083,1562766664964194318),(1084,1794263),(1098,11326598117525976858630),(1108,1139547606466412574),(1113,8929224050653963935945),(1114,5801318858520820594658659476439071),(1116,819735405792378934),(1118,837749804301860922),(1120,864771402066083904),(1121,75264709087027207756767411),(1123,80273610948686),(1125,963869287847886934),(1127,981864992377716826),(1129,1008886590141939808),(1131,1121531562313826504),(1133,86441553801710807428620317),(1135,1135006073687965820),(1137,8265136760399987286172),(1140,9335174032858675609781),(1142,93696068076206599713513494),(1144,10551929453568162258958),(1147,10588994098295986184221),(1148,2434178864865468816033824912195636),(1220,8191345281051921670291),(1224,125359158403281),(1225,2629919),(1226,1445673074652561430),(1227,9150593972441799458873),(1228,10551947470165694996502),(1229,29319698112935438443741216),(1230,1292568830941724704),(1231,102816283074587),(1232,3449209),(1233,1697892797673570336),(1234,1445722008624889912),(1235,8264979067335235330075),(1236,73146911988722182323912850),(1237,1094495118525128843),(1238,26599578134303431016497166),(1239,6899902026121131114550),(1240,36574286124865180886564896),(1241,12986944725439260139551),(1242,29319845686869884500393998),(1243,1589788262728384526),(1244,3088695),(1245,13872496542762008059929),(1246,309517654212968340240143351840),(1247,36574286084320138245832736),(1248,1107986125593845910),(1249,963836847221055574),(1250,1107986123713880115),(1251,8412728728488691105946),(1252,1544801200426909752),(1253,102816082608270),(1254,1008872843427651671),(1255,86441553801713007995387935),(1256,792347517355601883927392223264),(1257,770202401591640094),(1258,1107986675685277719),(1259,10551947470165694996494),(1260,1094477525801844870),(1261,8302034719707816403086),(1262,282280554095039643588122443794),(1263,11437526296992653131814),(1265,837771247731761298),(1266,129754117521547),(1267,11745468555),(1268,10551974489564368805902),(1269,127556637876399),(1270,2629947),(1271,309514328670813196232205615135),(1272,1013416029701980302),(1273,26599578080260235488075790),(1274,8154325639884241059904),(1275,16980443344),(1276,1121531562313572527),(1277,9335174032860487762098),(1278,16980394186),(1279,19647258394216945615552526),(1280,3121505),(1281,1818839),(1282,963850593868234838),(1283,76168193357941247314985006),(1284,55011991514685236757053486),(1285,6973580914923319853086),(1286,3514721),(1287,2892097),(1288,1445708812874547232),(1289,1013431976446206112),(1290,3449143),(1291,29319845686869884500394006),(1292,1585381974309830688),(1293,309521584070549411513952870417),(1294,707150362641645626),(1295,3383643),(1296,124259445063818),(1297,2842939),(1298,3416379),(1299,2580767),(1300,3121499),(1301,29319845686888028388589600),(1302,1134987379708313724),(1303,2028448957264014187371642338213922),(1304,1139536065151606984),(1305,139101174341792),(1306,12282355882),(1307,29319845722916825407553568),(1308,36574286156372784414244886),(1309,16980246729),(1310,1445686270402904086),(1311,19647073926779507122053142),(1312,2810167),(1313,1292563883072208918),(1314,16980418780),(1315,3449175),(1316,2810143),(1317,26599578080260235488083990),(1318,3383639),(1319,3088727),(1320,1292563883072307222),(1321,1292563332980850710),(1322,10588949044705714552854),(1323,9150548936445525671993),(1324,1107986125593895062),(1325,1139536064883155144),(1326,9150593984536427307062),(1327,2892119),(1328,3416445),(1329,9187573042176412975271),(1330,14315123807345938333762),(1331,16980418748),(1332,8191142586633432547467),(1333,1139547611231617208),(1334,16510623959),(1335,106115422945453),(1336,1108019114365698226),(1337,103366643826827),(1338,9113677963545921372302),(1339,842260551895662682),(1340,12550791334),(1341,8191142586083341156491),(1342,8191196638075298168971),(1343,129755929600175),(1344,2580791),(1345,1400652473420890138),(1346,16309387434),(1347,8191340745017036816531),(1348,8302030243598127038518),(1349,3416411),(1350,2842967),(1351,34760011924706101771681818),(1352,135256239390898),(1353,8302030243596516425758),(1354,1139547611231748312),(1355,2744607),(1356,11745353863),(1357,609122721168231740982466625682),(1358,100617059385486),(1359,1134992872366907451),(1360,8929061886975671803965),(1361,1139536065151606945),(1362,12885426223),(1363,12886327360),(1364,19647110820264355939139598),(1365,783706608773414958),(1366,13960028327),(1367,100617059377294),(1368,869297544702107818),(1369,136905708314808),(1370,1777865),(1371,8929066404872709161106),(1372,1135030266030686301),(1373,13557538989),(1374,136351858475181),(1375,11806208971939372072977),(1376,1103507267595632840),(1377,1418697662014308402),(1378,3383667),(1379,1715907196183052320),(1380,37783211921949166198521888),(1381,2040030),(1382,2332704912893443004169322554933273),(1383,3039543),(1384,9298010295746184970396),(1385,16576823382),(1386,102816753819802),(1387,3121529),(1388,8191223650876835184790),(1389,19647258443769736931311642),(1390,963823652343128097),(1391,11031450212346624032774),(1392,2028404384168011861222355525255174),(1393,1693481561117065272),(1394,13872496542762679066649),(1395,9298275992726473170974),(1396,1135042910145650774),(1397,1860050425496748082),(1398,1117015859333111863),(1399,16576872534),(1400,963817603619823671),(1401,135797740027990),(1402,1711502556964683836),(1403,9113682484737734762638),(1404,13651153631026661179442),(1405,18136064257745605462638614),(1406,36573843362457421347078166),(1407,963836846482661433),(1408,136343804387383),(1409,19647258443765338347929626),(1410,76169447916704787735085212),(1411,106115221397649),(1412,8191345281055680061599),(1413,3121467),(1414,15167873163),(1415,15167996013),(1416,129757406134416),(1417,15167774859),(1418,11806461178466844147744),(1419,16980394154),(1420,12550791310),(1421,66525688438839),(1422,139102985822269),(1423,16980541660),(1424,963836846482595895),(1425,7084261359569871495198),(1426,9113511280876987007001),(1427,13651108582383788974135),(1428,309519768837001462063827255318),(1429,8191345281055680061587),(1430,41041658805655830019013502399701786646),(1431,139104060407989),(1432,103915594293390),(1433,11585073225236054728730),(1434,106115490046121),(1435,15839396041),(1436,1900749),(1438,846779545692643467),(1439,1693488158186602552),(1440,8302034738400118128790),(1441,9298280542513038860504),(1442,1135040155125456974),(1443,1693481561116835896),(1444,9150449786876590481433),(1445,1094498968359362743),(1446,1026944424931451080),(1447,7084252354570109820987),(1448,1116998273120764077),(1449,13872496542762007986201),(1450,113643639274792352479641625),(1451,450647957474929413375727951926),(1452,96218408804491),(1453,12953493664),(1454,125359426797777),(1455,76171514222288910174322900),(1456,8191075032088930558091),(1457,1013428677173059743),(1458,9150598492536249622688),(1459,68010268576974317802381454),(1460,1094477526070542490),(1461,1013431976714641568),(1462,139104060407869),(1463,139104060383445),(1464,8043744272225300602907),(1465,7121294492848293650486),(1466,1139532766213939354),(1467,1108019114164330709),(1468,74357904041855093361516698),(1469,1121531563521802409),(1470,1292586425544015904),(1471,29319845722898681519357974),(1472,999919527894032538),(1473,10551929440923711389721),(1474,16712106200),(1475,2842911),(1476,309504657042854804172140847118),(1477,8302034753246612430993),(1478,693282995252667918627511648273),(1479,2028466290842674116885172300431366),(1480,135253957615782),(1481,1292566082363932698),(1482,1026937277300441233),(1483,1139544860908822701),(1484,11806479192865420607517),(1485,36574286084320138514333728),(1487,8228067599425534058550),(1488,2040016),(1489,29319698144468883111936022),(1490,27808651491856696322809878),(1491,136905574121656),(1492,1704041),(1493,13872888358678435471385),(1494,134702725243050),(1495,1292586425275514912),(1496,29319698112917294823981070),(1497,1108019114164265138),(1498,10551803340134145040406),(1499,1139536064882999453),(1500,68916704768357243251392650),(1501,702640708921843736),(1502,7674746346958362910860),(1503,12765709902292852490266),(1504,29319845736440270149648410),(1505,73148203431966121018425546),(1506,9076897096180008706231),(1507,8191340745017036873870),(1508,1292583676697788442),(1509,15570903239),(1510,2040044),(1511,1544765462205054998),(1512,16309272791),(1513,1089994819580379341),(1514,16926990841650492131721238),(1515,29319698112917294823981078),(1516,26599578080272879938953242),(1517,1094477526070411403),(1518,135255098253481),(1519,135255098319017),(1520,12986944725439193096224),(1521,810743601982406702),(1522,128108004237482),(1523,16510574751),(1524,8412728729588270268576),(1525,247603725590029681966163705866),(1526,999917878961758343),(1528,9187586568372015005905),(1529,1589839395724034140),(1530,819702964561371159),(1531,136902151209143),(1532,139102986281117),(1534,549710061689389224559281029254),(1535,37782510927659966457446429),(1536,9076798002144061571207),(1538,846779546229530781),(1539,1950088878576943126),(1540,136903694672041),(1541,1121520017039089872),(1543,1562802403186180128),(1544,1900717),(1545,10551929453568162258970),(1546,76171514222288909905887433),(1547,2515308503280075497729613917339700),(1548,10588976081698453446681),(1549,37782916796570231252451357),(1550,9076667379610442604710),(1551,9076748444953826705555),(1552,9076815998398145806471),(1553,136904366031017),(1554,1139547611231781084),(1555,1108013066850066601),(1557,9187586567821520724149),(1558,8043744298621432561863),(1559,9076843043637826224327),(1560,1108013066850320584),(1561,1855536378965327952),(1562,37783212025546253091168285),(1563,9187586567821520969938),(1564,9076843043635678527656),(1565,9187586567820446982325),(1566,12765561280205473407007),(1567,309519770017737215563648335942),(1568,623996742277540349892034724050),(1569,36574286156395326617550880),(1570,15839371409),(1571,11437373169657520209951),(1572,1139544861982810325),(1573,129757540466892),(1574,1139544312227045589),(1575,9335115476166841434269),(1576,12952510521),(1577,1013431976244936864),(1578,1112512817314529440),(1579,869297544366366874),(1580,869297544366383261),(1581,1933417),(1582,9335151509363786260680),(1583,9187586568370605531319),(1584,16510623963),(1585,1990878),(1586,1585381974309797920),(1587,1117010361103884343),(1588,8296213655892576140887563882840074),(1589,1012672734756945604285477224482),(1590,4612172457219889520669),(1591,136905506881749),(1592,67103500276667713489895563),(1593,1022417731398590602),(1594,106114483224733),(1595,792356585627828931104357138464),(1596,1049453073125220492),(1597,139103523512524),(1598,4990074469669792943508653083770934),(1599,3652752582862803386374),(1600,1013431975707648145),(1601,1933481),(1602,1108019665060642899),(1603,135255501094951),(1604,8043618171440365387911),(1605,86441553801698162977775641),(1606,74357866968201516813566098),(1607,9076892560141902405779),(1608,74357866968201516343771271),(1609,10589367913558135283737),(1610,1121531563521540185),(1611,136905506955477),(1612,1711498158918238300),(1613,1121524415622447308),(1614,37783211921963461326110746),(1615,299616249518986732073845473305),(1616,1704045),(1617,1711482215999438908),(1618,106115422855328),(1620,1704109),(1621,819684821075894287),(1622,136905708290214),(1623,284744042757759830836367278102),(1624,106115489849501),(1625,96218677207186),(1626,16617195862012337906097615151594356742),(1627,12765709898993713274909),(1628,36573216146123571549315086),(1629,12987070831177098764368),(1630,139103389302988),(1631,1878064824006230098),(1632,1108013066850345174),(1633,2072825),(1634,12617969311018800898073),(1635,849303339624973870246088081440),(1636,1818807),(1637,15100993695),(1638,8191075032088662122631),(1639,32946918311657541894422572),(1640,1843415),(1641,16309215433),(1642,31737992437986521172475938),(1643,16980582569),(1644,7626953570371634206016490371997718),(1645,139102986518701),(1646,7084400993155331350672),(1647,1139544860908757171),(1648,9335169527061367455956),(1649,1139547061408727245),(1650,103366643630131),(1651,3039579),(1652,74357129229057799958421639),(1653,15839338695),(1654,96218408689799),(1655,9298276039463167230162),(1656,119311374540951),(1657,1108013066112016550),(1658,4464634531228745654297),(1659,12986944727638820380743),(1660,12953550881),(1661,13288988841),(1662,9335160520411197120690),(1663,13873572905823675023432),(1664,1933393),(1665,76473745677187069171663049),(1666,16309387466),(1667,9335169527061367455961),(1668,1139544311555875029),(1669,11806479192865622130720),(1670,11806353092076122865689),(1671,11806479192865622065184),(1672,139102986395821),(1673,217710617788460),(1674,135255098466502),(1675,1139547609687875765),(1676,29319698144468883111927833),(1677,139101174235293),(1678,846853145309220565352855535686),(1679,103366643826861),(1680,9076640358011872919699),(1681,842273747780214938),(1682,135255097991303),(1683,16980246633),(1684,12987052816778589241376),(1685,2040013),(1686,2072808),(1687,1121523865866739929),(1689,9076892583234062663827),(1690,75260244393928839265738784),(1691,10551785325735635533849),(1692,123159866687693),(1693,1932097572362125344),(1694,1094478076094898330),(1695,9187586567820447015093),(1696,8191345281055881117843),(1697,1089990971155439762),(1698,3039575),(1699,12618090910408166268950),(1700,12618090910408166268998),(1701,309521584070535900715876286496),(1702,284753715345052483775252078606),(1703,8191178615430451511443),(1704,27808651550416138681237526),(1705,1562782060006162458),(1706,10551929440923711381518),(1707,16926990841650492131713038),(1708,8560316192426536075464),(1709,1089988771796639923),(1710,9187586561773535764649),(1711,9335174018565091754189),(1712,623997044508990752148120076468),(1713,16711925943),(1714,12765561280206010277917),(1715,1121523865061097655),(1716,116009685147786),(1717,6715340009785081954320),(1718,12214255663),(1719,106115221414033),(1720,6715331001493094449206),(1721,819690869933482001),(1722,1116992769119412278),(1723,8302034719708286238870),(1724,819708462119526417),(1725,9150404751430072582169),(1726,102816284008602),(1727,819708462119526429),(1728,16309108906),(1729,819690869933482013),(1730,14020088505352482938909),(1731,102816283836555),(1732,450658839430619424624453533712),(1733,123615100291544634567647238),(1734,11806479223652350337056),(1735,114859759342597481028821024),(1736,37781330205425513064038426),(1737,1026944424931295389),(1738,11806208973589042167833),(1739,8191340772507713495199),(1740,102816485294234),(1741,11745444009),(1742,13651153631026661310546),(1743,29319808829438021958082586),(1744,7121294495598012334134),(1745,1108013066850001065),(1746,103366643761299),(1747,544755278406032920444406988938),(1748,10551947455322220896270),(1749,76472970805842434749694106),(1750,13651113095330338922551),(1751,609134810942670958924904456214),(1752,67102319806644735907676311),(1753,1008921229120831632),(1754,74357350608003835788214422),(1755,9298023808193931870364),(1756,4990071992580751785762063203352722),(1757,98416425255046),(1758,9076892583234062966962),(1759,73146911988719982226849931),(1760,1107986675685253270),(1761,788210208669253766),(1762,8043748777478558138458),(1763,981838051121045537),(1764,11806208973588706598929),(1765,968376734960574611),(1766,8191340745017036750987),(1767,13651113095329265180727),(1768,135255299653752),(1769,11437499272096421175334),(1770,8191340773054583300238),(1771,7896030709700805869654),(1772,9076626847212990881930),(1773,37783396497499936803749944),(1774,130307430490324),(1775,8191075032089131860107),(1776,16616688715103144019930474951534026758),(1777,12617969311018801094687),(1778,8191196629828961018006),(1779,837756402579128347),(1780,12987070831177165439005),(1781,15168020650),(1782,8929034874177625145458),(1783,4990032377290421210482053767151790),(1784,26296202859679909463449614),(1785,8412553066109837049914),(1786,986391134678106271),(1787,8191142586633432514695),(1788,1026919682832433320),(1789,3039585),(1790,284755528881373903497283764250),(1791,846779545692659851),(1792,103366643802282),(1793,103366643802285),(1795,864790096045736000),(1796,76171477328801312108126386),(1797,815247750492995727),(1798,37783396492986989851140125),(1799,36574286124867380446691360),(1800,9076816015441985323142),(1801,1697910392007295008),(1802,135256239292582),(1803,135256239571110),(1804,102816753819818),(1805,101716571013289),(1806,135255098179655),(1807,995415378779332754),(1808,139103388950701),(1809,1134992874514653275),(1810,8264857502583775559738),(1811,1116978476005138460),(1812,1117012560865607769),(1813,127558651486420),(1814,8264979100320718872634),(1815,8191322730618527391891),(1816,788217355763310608),(1817,8191142586083341156487),(1818,968370137823658119),(1819,20771641892932760846410440688116375569),(1820,7932924208295196147847),(1821,549697971582620330679600234630),(1822,1135026963334570077),(1823,9298248963432396005392),(1824,6715263390865646919705),(1825,1139547611231781052),(1826,2957607),(1827,51989713904173907562283144),(1828,869297544769216672),(1829,1017933375103950986),(1830,1108019110942253139),(1831,68915893012529461171970218),(1832,16510656726),(1833,76170628670473784838586524),(1834,136902151053472),(1835,103366643802259),(1836,1013432525933666450),(1837,11745214599),(1838,135255098253447),(1839,6457072074813548388382),(1840,1026944424327389329),(1841,11745288327),(1843,98418035974282),(1844,8228076619822955544714),(1845,9335115476167445512380),(1846,15168037037),(1847,711635268088307742),(1848,1008923428546740368),(1849,134702725243019),(1850,16980345013),(1851,47757034509309081146548254),(1852,16980189357),(1853,10603585566),(1854,128108339781802),(1855,129755057086637),(1856,1139525616300965918),(1857,12765998174450513305626),(1858,8191345281055680061597),(1859,16711811241),(1860,1121521666373656745),(1861,711622071800832030),(1862,8412728729588270301396),(1863,1121523865061089449),(1864,16980541628),(1865,1139544860908757149),(1866,16980541501),(1867,8043492053604476100638),(1868,711654509541335070),(1869,16309231817),(1873,1121531562313457830),(1875,8043744303020015943879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522864,get4 s2522864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1554328869f0831 0x186c12d88ab052a 0xba435485ef0d76 0x39ec44b49e184e6) (w 0x12bc73b88a29677 0x226459d823f0f4a 0x31042478d69065a 0x1a7c184830f0d3a)) (q (w 0x113c32888af0d06 0x1aec30d88ab0442 0x113e13982e90bde 0x394328c7f50f49) (w 0x2ecc31186b08feb 0x9c413987f50cfa 0x96c22785550dce 0x1aa42f786bb0c36))) (q (q (w 0xb9c12147f585d2 0x1aec30d8651000a 0x2e7674086648ca3 0x194434087f51162) (w 0x113c2aa826d04e2 0x186c12d827313c2 0xba435485ef0d76 0x113e2f78b1704e7)) (q (w 0x1e9402c80630321 0x31b443a8def047e 0x226c25284a7114a 0xb7c18283070cf6) (w 0x2ddc5d9869f05b6 0x18946f584190aaa 0x96c455844f1162 0xba435486bb0c36)))) (q (q (q (w 0x1914321842b0a9a 0x1662f782730c7a 0x10642aa82e11765 0x186c12d88ab1bd6) (w 0x18f417486a90d76 0x16602c85ef04e6 0x9ce01c8037145d 0xba61dd82210779)) (q (w 0xcaa183c35514dd 0x145c42e43bb86aa 0xd546b343bd924a 0x194628889cc889f) (w 0x1944438851312f5 0x1e964e1895c8ca3 0x8123fac35307ad 0x25924e1c16302ce))) (q (q (w 0x252a3d2c6510f4a 0xcaa4e6c8630a26 0x144c4bc49e18612 0xebc1e84a2f90de) (w 0x17602e82b097df 0xcbc19580dd05e1 0xeb41d4855485e3 0x279613c89e497f7)) (q (w 0x21202ec05d056d 0xd642aa4c038916 0x1644564c0d86b6 0x1b7c26a8ddc9853) (w 0x4144294c418dc6 0x351c6a2867498db 0x96c15b4ca7892e 0x351635986809a63))))) (q (q (q (q (w 0x34da6dec6bd1b79 0x1b8c3d24d378376 0x14d436e4ddd8a12 0xfa42ff83ef0bf6) (w 0x38162c789c69bdf 0x240a732c5290bcd 0x1a9c1f84bf597ea 0xe140ec8a2a8d4f)) (q (w 0x39de1db87009457 0x1bda266c4f30999 0x38c25b44f389b2 0x4860908dd6896f) (w 0x312237bc6b91875 0x16ec5e34c3b8d36 0x204e0068812978f 0x317a624c5bb1ba9))) (q (q (w 0x9b415a4c5f8d72 0x375e0918e389bab 0x322a60ac3e91829 0x17f420c4c8b8376) (w 0x127e1ee849e8833 0x23e2648c0051921 0x144c68c48f98bee 0x10c61ed84309a33)) (q (w 0x38da2c8c3ef0b21 0xc0524e37839e 0x1afc64740a38146 0x323e3618c90814b) (w 0x94a648c0091b7d 0x24846f9425383be 0x2ecc358867c9243 0x33a60148ce88d63)))) (q (q (q (w 0x2b226dfc0ff10b9 0x1a144e44df3872a 0x16dc5b349c99a92 0x1aec2f78c2e96cf) (w 0xc6444c2f8d52 0xd3c1d583d09913 0x256423e884e9c73 0x20b423e88829d03)) (q (w 0x3a7e1a783d09d3b 0xf9412c4ea19bf2 0xb6608b82d89d4b 0x312a754c44b0871) (w 0x3ab61f68eab8bfa 0xd3c5f14eaf8bf2 0x17f43314eb186a6 0xc141684eb38bf6))) (q (q (w 0x3ade0a78d4e9d6b 0x3ae608b82e70661 0x32ca75dc1d310fd 0x16dc5a04ebd80c2) (w 0xb6616c800c9683 0x6b26efc09b1bbd 0x3afe04d82b500c2 0x9f2760ca290f05)) (q (w 0x3b0e31e863b00ca 0x201a03fc07f0159 0x8ec1024ec583ca 0x4746e14ec79bb2) (w 0xc4436f4ec9822e 0x276e04c89da9d97 0xcb2766c1dd10a5 0x3b3e35c86df0612)))))) (q (q (q (q (q (w 0xf4a6e0c6c31b81 0xe3c3c14ed197f6 0x370e0068dc29da7 0x1c005800d0fb9) (w 0x384430d4ed5930a 0x25a46a3895c9c23 0x7b44bc4ed792f2 0x258c34289669db3)) (q (w 0x3b7613b8e009db7 0x2e723fec7fd0da1 0x9b41584b9d8cae 0x32dc51486ee9dbf) (w 0x10a6214803e9453 0x37e2770c4a90ac9 0xde2771c399072e 0x18d43314ee581b6))) (q (q (w 0x2ab62ec8aac9dcf 0x214a774c6c50f59 0x1ab43bd4eeb8a2e 0x16842944eed8cae) (w 0x4dc2ba8c9e9ddf 0x2c006820a9de3 0x204a779c5f9000e 0x341024ef585ae)) (q (w 0x223c2ba89709def 0x22342ba896e9df3 0x3bf61cb83d09df7 0x243477fc685121d) (w 0xdec031816e9e03 0x4046a340639b4a 0x3c166ba89029e07 0x13e027806902fd)))) (q (q (q (w 0xae2034c6bf0cfd 0xb941bb4f07812e 0x1434017832c9e13 0x3bd41964f0b85ca) (w 0x1bf211ac02f046a 0x145c6a346ad8d5a 0xac014832e9e1b 0xdf402d8b309e1f)) (q (w 0x36c1964f1186ee 0x3c5658989ca9e27 0x1b0c78bc23d0655 0xcbc11b8ef49e33) (w 0x1bba78dc6c3065a 0x1e0a726c5471c9a 0x113a500c5c71402 0x3a62227c62f1ac2))) (q (q (w 0x11cc3eb4f1d8736 0x189c33186670c8a 0xe5c2aa837f1e3a 0x22c4453857f0732) (w 0x1f5e1cd8875073a 0x1eb278ec16b1965 0x1abc37147ad8d7a 0xd6c35a862b174e)) (q (w 0x3c8613b8d9a9e3f 0xd0428b810515f9 0x3c8e166831c95fb 0x3c961a883571de5) (w 0x215a793c3a106f1 0x1c436800b001a 0x2e5c37f4f2990da 0x123c561836e972f))))) (q (q (q (q (w 0x2b0e2b1855f0266 0x81a72ec7031cb9 0x1ac2795c00d000e 0x16e44a64f2d9de6) (w 0x2c00388c69e5f 0x221a798c953001a 0x6744eb8f33826a 0x3cde3118c389e6b)) (q (w 0x1c79cc207162d 0x3cee779800d0016 0x3cea79ccef31e71 0xeac1d786c71ba2) (w 0xebc79c4f3b87a2 0x176c29a4f398756 0x17f452286e50cc2 0xfa42ff83ef0bf6))) (q (q (w 0x3cec35b800707d3 0x19861e883af0756 0x1adc79c83e90015 0xf441d783ab1e76) (w 0xfa400646618cc2 0xebc79d86b70cc2 0x1d121f4c3d10756 0x1a5436f46619002)) (q (w 0x335c1f446e58d66 0x3cce0a38f3287d3 0x1b561f486d51a59 0x1bf279cc39d06ed) (w 0xa7479b4f3b873a 0xd6c77986d506aa 0x37e236ac3e906b2 0x1b545f18f379d66)))) (q (q (q (w 0x1b561f4835b06b2 0x8a45f1c2650561 0x198c36c877a9e7b 0x192c36a83af07d2) (w 0x21946ab890287d3 0x44407f88648dab 0x234c2b888ce9e7f 0x1c4694f418fb2)) (q (w 0x21a27a1c00b001a 0x3d164228889039e 0x75e0eb81d31055 0x64c0c6805500ed) (w 0x4fc0a3887480ef 0x3d2609b887c9e8f 0x217444d81011231 0x2fd679f8bf49e97))) (q (q (w 0x3d360e181c71089 0x3d0a007c00b001d 0xeac1e94f4392ee 0x37b60068dec9e9f) (w 0x30727a8c111063d 0x4d469b4c1d8d7e 0x3d560f483d49ea7 0x6c2529c11114a5)) (q (w 0x7144344f578052 0xcec0e283ca9eb3 0xdac02682669eb7 0xbf41094f5d86d2) (w 0x35727afc5f70492 0x1c0c78b4d5d8c56 0x3d8632d894e9e2f 0x3b9410248ef91de))))))) (q (q (q (q (q (q (w 0xcb401783111ce6 0xc24381830f0656 0x3d8e20886209ce7 0x3d9615d80811551) (w 0x1bba6e7c4971b9d 0x29841b586730a82 0x20222a0ca250ffe 0xbe4169868f0eda)) (q (w 0x171c3418c9485a7 0x17ec36e468f8dde 0xc8c158476d8bfe 0x15d45144c9586ee) (w 0xb940344a29872a 0x3d9e02e8dd880d3 0x2d427b4c0990569 0x354c2a44b518442))) (q (q (w 0x240c5fa8cae9aa7 0x51c040819c995f 0x16dc0f681b28103 0x1fc63f886489ed7) (w 0x34327b6c5770f39 0xe446354f6f8696 0x36c66d881b098d7 0x1e7a17ec2fd11f1)) (q (w 0x190a7b8c57b0aee 0x14745f04f73886e 0x3db62bd8f6c97c3 0x747ae820f0459) (w 0x5cc79182cd1ba6 0x741164f758ef2 0x3de65fa88a29eef 0xcde19f83370e25)))) (q (q (q (w 0x36c219fc2751e21 0x2192389c15303ce 0x3b6c6d64f11838a 0x2640d94dad92c6) (w 0x3df63ab822c9ef7 0x19c27bfcb130975 0x34947084dfb9bf6 0x3e0e2bf88849f03)) (q (w 0x6727c2c25310c9 0x5445b04f87811e 0x3e262f7867c96c3 0x3e2e3c38f5b10c9) (w 0x1aec7c44f8d8ef2 0x3e460a187069f1f 0x3e3a7c9c623174d 0xa4437383b90622))) (q (q (w 0x3e367c683688773 0x3e3e481892d070e 0x3e364b182cd1f19 0x24b41c389030772) (w 0xee613288a31232 0x43418f8019033d 0x5cc3bc836d1b16 0x14743c38f710e82)) (q (w 0x295c5cd83cb1592 0x23244af893f12ca 0x24b40e683871206 0x17bc1198ea29f2b) (w 0x3e5434c88cb1d47 0x9b41328f890d06 0x344e3a78d129f2b 0x3e3e4b182cd1f1d))))) (q (q (q (q (w 0x3e5613289031f2a 0xf2c2b481b90319 0x1de43e387870a8e 0x28a41b688850f02) (w 0x39644ad80e3028e 0x396624783870b66 0x2d747cbc4190cc9 0x33bc72c8c629f33)) (q (w 0x295c13286e712c2 0x24b434c869f0626 0x1ac272cc6831146 0x232c7cdc5ef1d46) (w 0x3e2413686e71cb2 0x3e344518f9512ba 0x228c49683871206 0x221272cc6bb04ca))) (q (q (w 0x39647c74f89826a 0x396613288a31206 0x39627c6c48b0cc9 0x1aa21dcc9190772) (w 0x2ecc1f884191796 0x2f2e54285ef0c9a 0x19d272cc6bb12c2 0x1d7c7ba449d893a)) (q (w 0x3dd6026870f0eb6 0xda41b5801d020e 0x5cc3bc831b1e46 0x232449f8f8b059a) (w 0x24b45788963070e 0xa7472c88a31206 0x178c2ce8e609cb3 0x2fd40cd4f8b8bce)))) (q (q (q (w 0x24641dc8e589f1f 0x6e415781ac8773 0x15bc7088ac91796 0x38c4ae800501be) (w 0x16dc4ad86830966 0x2f9c33e8bb30d02 0x258435d85ef18c6 0x330437142af870e)) (q (w 0x1acc2f786231797 0x24b4157833314ae 0x32400e8f74855f 0x3c8c6e9836b06d2) (w 0xf2c3c381730ef2 0x15bc2cb4e59859a 0x16ec2db895b12ba 0x24fc72c8a571596))) (q (q (w 0x24b41c389031192 0x8b472286209eeb 0x91c208801d1c8b 0x1b343678f231ba6) (w 0x1e2440787710792 0x9942f58b0e901f 0x29841b48dad0dda 0x2ba44078a250ffe)) (q (w 0x1b9c14e870515de 0x203e4b182cd070e 0x8a43be8a151ba5 0x26413282b706d2) (w 0x25740f088411ed2 0xb341c3880f0b6e 0x3dd4578880f92c6 0xa7448182af12c6)))))) (q (q (q (q (q (w 0x378405542af925a 0x2c3e0ed886495e3 0x28126d6c0991082 0x7444324de180c2) (w 0x1a045d984b29eeb 0xee415789189f2b 0xad47318de0855f 0x24fc72c43b981b6)) (q (w 0x26626f0c29d1192 0x1e043a48f9d97ea 0x123c3418c9c9f3f 0x17bc64ec6810cfa) (w 0x38aa7d0c1470ade 0x25742f78bb31f32 0x228c4b0895b1f42 0x9e43214f998e06))) (q (q (w 0x39742588559140a 0x1c0c7cc85ef0d02 0xf527ccc91918c6 0x318c2df8fa183e6) (w 0x384413586429f47 0x39742588559061e 0x17bc1e886810cfa 0x221463187031f46)) (q (w 0x25847cc837f071e 0x2d72135c2af1232 0x2a2c72644b1992e 0xeb44654e4d94c2) (w 0x3e8e03d82b69f33 0x22142c781f3138d 0x3e964b08133026a 0xeb47d3c2571195)))) (q (q (q (w 0x7bc1ea83d716b6 0x1ec04182b71082 0x3eae11482b09f53 0x28541b68f3d063d) (w 0x3eb63a18745144a 0x10c27d7cf6d0425 0x118421d84950816 0x151c2e385c900a2)) (q (w 0x2a2c3e8836f177e 0x3e743a18741144a 0x240c166895f0ade 0x3e7c1b54051828e) (w 0x24640a38903059a 0xf4c1998cae8863 0xdfc1c7888503e6 0x51c028895d0862))) (q (q (w 0x3cf438440519232 0x1d145128a1506d2 0x8a459644318e86 0x1ec15a82b704ca) (w 0x21945fa843113d2 0x3ea444244319206 0xc8224acbb513d2 0x289450a83691e7a)) (q (w 0x252c24a87430e8a 0x240c166886517ea 0x1e043a48f8e892b 0x12544ae8fa506d6) (w 0x256c48c8903059a 0x252a028c96300a2 0xccc42086d50106 0xb341ea83d103de))))) (q (q (q (q (w 0x221448c890312c6 0x2464028837f071e 0x12563b0826680a3 0x2bea028c0511145) (w 0xad415b82650452 0x1c261d48f988dab 0x2b4418d82911f55 0x2bee1ea83d70666)) (q (w 0x9ae157826b00a1 0x682596c1c710c9 0x1aec7cd4f8f944e 0x21940dd88850e12) (w 0x3e660dc83d516b6 0x2a0a7cdc1c310c9 0x1b9c4428afb026a 0x2a0e1ea837f1232))) (q (q (w 0x2fd470d87151e45 0x258c1668a830e12 0x246437389031f32 0xf5c19983d506fe) (w 0xabc13581b91146 0x51c7d2895a84d7 0x2a0e1ac8ec48e2b 0x318a57dc57512b5)) (q (w 0x2dc464e4f99834e 0x1aec5f385ef12b6 0x2574442857f071e 0x24645ad81ed03ca) (w 0x232a64ec2af04d6 0x95c5824f9d84da 0xad415b8f9d0436 0x2f32582c1e51f32)))) (q (q (q (w 0x232c1af8f998532 0x18d435d86b09f3b 0xd6c70d825f0cc6 0x2c141ea83d71f3a) (w 0x9ac15786e7193a 0x2bbc57485cc993b 0x69c4a5870508fa 0x171c0958dd28b9b)) (q (w 0x1e043be8a0d142a 0x1b54132822906d2 0xe3c2e682b5056e 0x210444288650afe) (w 0x7b40f481e512ba 0x100a095c2cd0dce 0x18d430b85cd882e 0x386c12f8c830cce))) (q (q (w 0x2ba604e8f9d04ae 0x2ba415b8b311f4d 0x3e761ea83d716b6 0x246464e89630256) (w 0x4ae13582af1206 0x6e41358f9d055d 0x28f47ad412b8256 0x240c4328bf50676)) (q (w 0xe1c09582c504d7 0xabe4518919125a 0xaca64ec10d0e0d 0x16ec6314f9d84ca) (w 0x94c2cb89649f3f 0x24b41c3856f10ca 0x2dc27d2cf9f12b6 0xdac07b81331aee)))))))) (q (q (q (q (q (q (q (w 0x1e1c0b98779063a 0x16dc432833b0796 0xb144818fa512ba 0x35de7cf892d070e) (w 0xabc6bb8add1259 0x6d27cfc9190256 0x36b47d2c1b30772 0x3e7c4ae85b71b5b)) (q (w 0x4ac48c8d770372 0x39626bbc2af125a 0xc0c7c98a57101e 0x35dc4b182ed0612) (w 0xa7448188c9127e 0x246449683870256 0x102c3ca42af855e 0x10c26580c1002e))) (q (q (w 0x171c2e486ef0886 0x5fc0be819d0336 0x1cf43a48a0d103a 0x15fc1b587810ef2) (w 0x1c22021c38f026a 0xd041e889651d46 0x1b5403d87730666 0x2fd443289030862)) (q (w 0x23245968043110a 0x1dca060c93f12be 0xf444a583331f52 0x2fd448180c106fe) (w 0x23245968043110a 0x306451893f12be 0x102e0a3856f142d 0x246409582c50181)))) (q (q (q (w 0xabc5968051055e 0x1fec0cd40519146 0xf541bf80c18e2a 0xb1448c81f317ea) (w 0x257445182af0256 0x2fd4060443180a2 0x228c028895d055e 0x24642188885071e)) (q (w 0xc72060c12b058a 0x1df450a890317ea 0xdfc199871506d6 0x3040dc83d507ae) (w 0x2464451805112ba 0x146157812b058a 0x3061eb8ae90359 0x10c6182830307a1))) (q (q (w 0x37407080c107a9 0x1b9c21882eb160a 0x14602882af0256 0x4ac028843105d9) (w 0x7744324051855e 0xed446540c19082 0x189c696412b8766 0x1c042108bb6855f)) (q (w 0x1b564b082ed8cae 0x199238ac68315c5 0x1cf634d86f516ba 0x4aa407c6951909) (w 0x1444b3812b855e 0xb2c28d849e960b 0x1f442a3831d0b8e 0x1d0421d8a8b142a))))) (q (q (q (q (w 0x2e9450b87430e8a 0x256c20281471332 0x1bfc2b48599176e 0xabc36a88cb0d3a) (w 0x19ac48c896112be 0x1444b3895d160a 0x24b4432833b17ea 0x1b54465451b9206)) (q (w 0x1b5637f869d055e 0x259c28d85a3160a 0x3d6a28dc0511146 0x4d469b87410f0e) (w 0x219428d8885070a 0x228c49689031232 0x2c1603d8f9c8a37 0x127a596c5711ac9))) (q (q (w 0x39c6b2843f01d6 0x1cec545817f02fa 0x3ae260869281cf 0x258a21fc7570e19) (w 0x240c48c82cd0a36 0x9ae13588a28d27 0x4cc2b286370569 0x256c3b98caf00f6)) (q (w 0x123c3ba87491332 0x1dc43ff86830ce6 0x24644818bf51e46 0x32162d985608eaf) (w 0x258c37f87570e01 0xcec135837f0a36 0x1444b3890310ca 0x9ae34988a3125a)))) (q (q (q (w 0x12425e843b0f29 0x171c2e48107021a 0x6741b78c3d0a8e 0x1de450f8a0d0336) (w 0x51c3c3878f0e82 0xe0c25e85c28093 0x10ec2a383190b8e 0x1f447ad8d95079e)) (q (w 0x12450b8a8b142a 0x2e943a187450e82 0x10144ae81471332 0x16645db85a312b6) (w 0x23244b0895f127e 0x3d4a024c33b0ad2 0x22141c281350ff6 0x9ac4328bf50092))) (q (q (w 0x259c48189190d26 0x126451892d00a2 0x1c02095c12b0da9 0x3c44024426b8c96) (w 0x258a024c92d1146 0x4ac4b343199bc2 0x219419d831900a2 0x4ae49689031232)) (q (w 0xc665f4852f0bc5 0x16dc4ed83b90365 0x6e443281df12ba 0x4ac58788410132) (w 0x2c7a095c92d0092 0x9ac4b343b98d06 0x4ae095837f00a2 0x295a21dc42d093d)))))) (q (q (q (q (q (w 0x22141c28de11596 0x258c481892d0256 0x3cf41b4449f9232 0x14be166851b9ba6) (w 0x146a24fcc63093d 0x170e16681730ef2 0x127a349c6950dfd 0x4ac442892d1eea)) (q (w 0xb2c25e843a893f 0x2cb42a485c717c2 0x287c2e18a0d06d6 0xf2c3c3878f0ef2) (w 0x240c4af896514ae 0x24b40ec8571070a 0x1444b38cc30597 0x4ac5b8894b110a))) (q (q (w 0x257448c85bb12b6 0x4ae024849f0b6e 0x5d606d812702e9 0xf2c599833d15e5) (w 0x17243ed87910e36 0x296c4ae8b7103b2 0x1c1421084731462 0x22142b489610cca)) (q (w 0x127e32584208877 0x4ac2e1c961176e 0x10ea36ac05112ce 0x1444b389030c96) (w 0x24b448c83850256 0x2cca21dc6d5110a 0xb2a36ac7870ef2 0x259c2e1888516e2)))) (q (q (q (w 0x25744a5812b00a2 0x10ec2dd895b0b6e 0x340a165c9190092 0x25845db862d156a) (w 0x258c162880e8b87 0x287c599836b165a 0xa24410462d8ef2 0xce419a84c70886)) (q (w 0x5f40bf85c90b8e 0x1ce43e883cb079a 0xe140ec862d0f0e 0xb2c2e1888516e2) (w 0x16ec2db895b12ba 0x4ac2b4843b0e06 0x257c49f892d0092 0x259c48189191192))) (q (q (w 0xc3c37f404980a2 0x5f612f8d2c8257 0x4ac1e842cb9196 0x2864332412b8756) (w 0x110e70986cc8877 0x131e0288b1f12cd 0x1a0c37a8d011361 0x6e463387a5098e)) (q (w 0x25944ae817d07ae 0x12409583af1196 0x131e481805112ce 0x1f6c2e1c71b1665) (w 0xf5c5748fa48c5b 0x1d5e0be835e8e73 0x259c09584c707a2 0x2c7a263c04900a2))))) (q (q (q (q (w 0x258465789630e7a 0x22140dd8919026a 0x259c43283410762 0x259402484c700a2) (w 0x1d5a39ec8a31206 0xf4402889670256 0xb2a095c0490e7a 0x2d6c1eb83d5075e)) (q (w 0x259c263812b03da 0x1b42095c04900a2 0x1f544d082cb98b6 0x1e941a081d30b8e) (w 0xec437c888510ca 0x131e4b2895d0ad2 0x2684368861d1a59 0x319c3d285c70faa))) (q (q (w 0x257426383d50372 0x12402889671206 0x131e095856912ca 0x1d0c5d28caf01cd) (w 0x228c69b8bf50376 0x21942b4890312be 0x39c0f6873881cf 0xdfc1d588650682)) (q (w 0x22144b280491206 0x256c4b08a31080a 0x168c48c858d16e2 0x4ac0288967098e) (w 0x32bc631896281cf 0x2c840dc81ed1146 0x16345b880e707aa 0x246409584c70b46)))) (q (q (q (w 0x12402889671206 0x3eb47a940e792ca 0x22144328bf50682 0xf54481837f0762) (w 0x168c2e988a316e2 0x4ac26385b70b66 0x259c48c896501ce 0x259c1f4804900a2)) (q (w 0x252a024c04900a2 0x14245c240518cb6 0x11cc37689b30d06 0x188c5e686670c8a) (w 0x4ae6208bcc81cf 0x1b1c57789610c46 0x131e02888ea880b 0x11641f840498092))) (q (q (w 0x2b8a39cc665156a 0x5047c8473d9342 0x203e0838c9c8ff7 0x3c8a2e2c51d0b89) (w 0xd0457288219372 0x257e1ac83d29193 0x2b4250bc56f0ddd 0x14c45094a19957a)) (q (w 0x2b8e29885e695a3 0x89c33880eb0ce9 0x17bc09d40eb9012 0x19f438a86148277) (w 0x19c238ac6bb0bde 0x1f8410982270d12 0x3ae3f180ea9013 0x1792574c48b0f25))))))) (q (q (q (q (q (q (w 0x1ce2590c1eb0916 0x28c42f1473989a6 0x12411e871496e3 0x17bc7c08a9c8e2b) (w 0xb144f78265047a 0x1e2c4d086bf0e2a 0x25741c381cd0796 0x1c564b280491232)) (q (w 0x25744ad856f1f09 0x1afc5f38919070e 0x1c5445189650092 0x352a38ac967098e) (w 0x257443287a503be 0xe1c38a896312ca 0x384238ac91912ce 0x2bfc38a4ba58bde))) (q (q (w 0xd5c465471592ca 0x1ae46154aff86a2 0x199c32c8c9a9857 0x120c5ca46598cca) (w 0x39a32cc6590907 0x1e243c78a61141a 0x1012073c38712ba 0xe1c07383cb0666)) (q (w 0x39e38a891912ce 0x18fa202cf6d0fd5 0x3da433284211b66 0x3b1a5cac26d0c9e) (w 0x232c16c8e0b0976 0x2e5457f8f67045e 0x12438a86b912c2 0x39e47580e71146)))) (q (q (q (w 0x1c5603d82651539 0x3704195805d1ccd 0x1440734a9d847a 0x25744968add125a) (w 0x275c38a836c81cf 0x1fbc37d4715828e 0x8f44f28e6895bb 0x2e5602487050c96)) (q (w 0x28d261ec30b0df9 0xc3c61e4c4184da 0x192c62088cb187b 0x319e02e8e6898b7) (w 0x316e024817d18b5 0x326e33284211cd5 0x1225cacc5b1729 0x23ac0738b950d86))) (q (q (w 0x1b0c12f8c2681cf 0x309e16d8cfc972b 0x309a62dc489166d 0x12243334c278d7e) (w 0x1b0c5ef44898c4a 0x39e02880e697bf 0xcaa627cc5b189d 0x3c5a64ec3050616)) (q (w 0x39b446582db1c12 0x1b0c2f7875517be 0xcc45ac8120995f 0x150438a82c51146) (w 0x12411e86c31232 0x1e1c3bc87410f12 0x15062d98cc88243 0xe1c1e583331539))))) (q (q (q (q (w 0x4844ad47158d86 0x32bc2a089631db6 0x1c54024896512ce 0x24644b3838701ce) (w 0x198a090c049125a 0x484475454184be 0x23c4eb412180a2 0x359c6088afe8e2b)) (q (w 0x39c4b086231a5e 0x122090c0490242 0x18c41f84aff9992 0x33f611e82b6995f) (w 0x275c03d808f11d6 0x256c4a580490e82 0x2a740244d039232 0x1e1c1e58333098e))) (q (q (w 0x16dc451892d1a06 0x2bfc38180e70b66 0x22142d1826a95ff 0x39c4968919070a) (w 0x48657f837f0242 0x3c4445181b91b59 0x340e32d88ea95ff 0x252c496812115fe)) (q (w 0x16dc78888a295ff 0x24b409080e715fe 0x486587892c81cf 0x1124022828f0e45) (w 0xdb437880f901fa 0x1c6c5308bb502fe 0x1f6c3e9874b0e7e 0xf5207ec135071e)))) (q (q (q (w 0x12407383530e12 0x2242384c0e707ae 0x2bfe44687238d0a 0xb52587c33d10f5) (w 0x15bc4b84895912a 0x1ba43674d77931e 0x2c526d6c80d0796 0x9d459e4b158576)) (q (w 0x1ba637485c6967b 0x1724288847d12ad 0xa441e04de18b8e 0x532705c37906fa) (w 0xdea000c0010e6e 0x1a3a0a6c299052a 0x1f443a18a610e06 0xf74275468f8e82))) (q (q (w 0xadc013473787b2 0x80406788949c27 0x225615f83ce8403 0x29460888a511825) (w 0x4aa72cc3951105 0x9dc7834e678c5e 0x21d42dd88869cd3 0x272a763ce230afe)) (q (w 0x11e45d14f078452 0x23c2788c3f50a1e 0x14444264f3d80f6 0x34a26f0cde10b8e) (w 0x34a27b3c88f1d3a 0x3d9c2bf898f1d02 0x125c65b4de19bc2 0xcac5ed82049ecf)))))) (q (q (q (q (q (w 0x4dc5bf4bdb8e06 0x3dd6289885e96ff 0x25327c2c65b12b1 0x171c2e5856f08fa) (w 0x3e7632d89cc9f23 0x1b7c26984250a69 0x35ec42d4f9f8dc2 0x2d2442f4d7b9602)) (q (w 0x15bc3fe4b499602 0x13845fa8c6c8ffb 0x3e9632d886298db 0x25344aa856f003d) (w 0x210a7d3c93d118a 0x196c7d34fa988fa 0x3eb6047819e9f57 0x3e9c4ac4fb18202))) (q (q (w 0x20a27d3c0270cb6 0x2c79548298e06 0x1db6381876c9e57 0x2df646d857116f9) (w 0x3ece006800b02dd 0x23c25bfc57116fd 0x26046f64fb59492 0x3bcc795863c9f6f)) (q (w 0x3eee23987929f73 0x2c7dec2050655 0x16ac5224fbf800e 0x3cc21f6c3ed07de) (w 0x3f0632d83ef855e 0x3f0e427856f1085 0x5ba74bce971161 0xdf205bc0b700b6)))) (q (q (q (w 0x1c027d9cf2b1f66 0x15e43cf4fc58fde 0xa9c1b745798afa 0xa841e6457d8642) (w 0x1d04512878706da 0x27545da42a18e86 0xbc2347c68f058a 0xaa46c849d5846e)) (q (w 0x51c15089d7054a 0x17cc36542a1870e 0x10846d945f78bee 0x1b2e325863f0f26) (w 0x82a7e3c6230dc5 0xb947858f9514e6 0x4444824fc98e06 0x301c3df4fcb92b6))) (q (q (w 0x3c2c1058f94980f 0x63a7e6c70305ca 0x140b74fcf80e6 0x204c7d9416f8006) (w 0x189c11b82629f67 0x31ae6358f7084c7 0x3e003800d001d 0x27ea7e8c74111e1)) (q (w 0xc2440949fb8e06 0x10846d986649fa7 0xc00281769b67 0x3f5e0a388fa9fab) (w 0x3efa7e7c3b51f9d 0x3ef27dfc7031026 0x15a473a4fbd8412 0x19940a68ef49fb3))))) (q (q (q (q (w 0x45639681149fb7 0xddc5398829040d 0x97c12b86148e5b 0x1e8438046158e06) (w 0x22842dd894c9fbb 0x3e063818f809fbf 0x3f8644c85bb1209 0x1bf27eec64b1fb9)) (q (w 0x17127f1c6ad0612 0x193462245c588f2 0xcf428886d0988b 0xe8c1cf85549fcb) (w 0x3fa67798a209fcf 0x3fa27f5c39f1195 0x3fa62dd8f2b0016 0x255a587cb0f111d))) (q (q (w 0x1f627f6c901067a 0x1f660058007001a 0x3fbe1da83b31241 0x399e3818ab31ccd) (w 0x19d27f8c1d91105 0x3b0a7f9c2cd092e 0x278a7fac63d0522 0x1c0c33d867d01ca)) (q (w 0x52e0a5870e93c7 0x52a7fbc2990c79 0x8a470e41498292 0x38760e0887e8297) (w 0x198a7fcc6551021 0xebc7764ffb8532 0x3ffe09a819c9ffb 0x40064508081107d)))) (q (q (q (w 0x221c04781c11e69 0x400e48d894d114a 0x40161d783ab1de5 0x19f2803c8131f29) (w 0x402638183050622 0x3cb2805cda92005 0x3efa796c7031026 0x23c44d4fbf801a)) (q (w 0x17f47fa500d922e 0x2ed2807cfe91de6 0x402c43e50118382 0x404e0ce8e7aa017) (w 0x3bcc5108ead1e55 0x3e267c489189d5b 0x1d145128a150af9 0x7045be457d8e86))) (q (q (w 0x10c1c7868e96fb 0x25cc4b588cd1282 0x1a3e381891b110e 0x217a80acf9f0dfd) (w 0x3a2a80bc1cd038e 0x1c544294e8b839a 0x1c56431886710ba 0x401e0068ef3200d)) (q (w 0x340058007119d 0x25c45bf888ea033 0x71c0e08850a037 0x3e247c34e999d32) (w 0x218c29089569f0f 0x3bb47e28fdc9f13 0xfa44a98f31075e 0x38e4325865b1906))))))))) (q (q (q (q (q (q (q (q (w 0x25c40a389249f8b 0x25b64b690189fbb 0x20aa80cc5211249 0x3e2423e884d0a42) (w 0x2a9a80ec5c70b92 0x3ce27e2c29d1f8a 0x21240074f399e56 0x21440ee882c801f)) (q (w 0x74c3ec41d783ae 0x2947e4501f9e52 0x34127e4c5bd0b76 0x2562810cd81052a) (w 0x1f442e390238ade 0xc5c48b90010e82 0x14844c750258cb6 0x196c7c4502790e6))) (q (q (w 0x40961aa90252053 0x402e44d900d2015 0x2564462808101f9 0x196c1ee88831142) (w 0x1c548058f471782 0x2ae42e387db0e96 0x2172040c53f0b82 0x40a404040fda032)) (q (w 0x1c561aa90250103 0x196c797cf2f1295 0x21cc7d888b0a033 0xc5c042819ea04b) (w 0x196c7ef88630202 0x3cc2815c7db0e96 0x172c239865b1952 0x1c541a790192056)))) (q (q (q (w 0x1e942dc8e289953 0x3e1c451502b8b82 0x3e1e79790030b72 0x2ae42dc8f8312cd) (w 0x1d2c7c34f838b82 0x400e7c185c70fb6 0x40b64318de71705 0x1d2c817c65b1fbe)) (q (w 0x400e81590030fb6 0x15fc7638fb110a1 0x15fc4ac5031a04a 0x40d632d90339106) (w 0x32a480190378b8e 0x33e41aa87152056 0x196c80089168e2b 0x3a02654c7db0e96))) (q (q (w 0x40062e585c70ade 0x15bc80e50399952 0x32a681c90271952 0x218a81cc65b122d) (w 0x406432d8fdf1aaa 0x35563ed874b010a 0x11f442185b91081 0x1c541e850199e5e)) (q (w 0x1a3e55c868e8e2b 0x409a38acb350e29 0x3f6a81dd01d0ade 0x16fc0af83791d66) (w 0x170480c84e11bc2 0x3f6e2e5847306aa 0x171c7ed83172069 0xf441aa87152056))))) (q (q (q (q (w 0x400681d90009fb7 0x5bc6d28429016d 0x3ecc0a682950536 0x11cc3338eb30cca) (w 0x400418b8e230b92 0xd3c38a8fdb0a7e 0x3cc205bc3d106aa 0x3ec4465416f8cb6)) (q (w 0x15547948f310b72 0x4cc809442992da 0xd3c3a5816f0f82 0x1c5405b87db07a2) (w 0x3cba6d2c317010a 0x66c04788630202 0x1f040998e7b033a 0xf441a7874b0852))) (q (q (w 0x10a638a80b70fb6 0x3f6e6d4865b1105 0x9c4809c64f0c7d 0x220c09b85490856) (w 0x39ec7118fdb011e 0x1d2c6d2842902de 0xf441a787d1143e 0x2cd438a80b70fb6)) (q (w 0xc447c940b799f2 0x273481985c68853 0x36962dc87158cb6 0x1a3e6d285c10d1d) (w 0x1a3c4588ec70875 0x1d2c8178f868d1f 0xa641d6868f0fb6 0x388c21d468f816e)))) (q (q (q (w 0x402c7a38e829b4b 0x1f6c3e8874b143e 0x1a3c29f8e231b4a 0x10a47df83ad0532) (w 0x10a605b87031566 0x171a347d02b206d 0x36963478e232052 0x14fc80589991cf5)) (q (w 0x36943ed90030e96 0xea4182832d01ee 0x1a3a6d2c0b70e06 0x5bc1d680812006) (w 0x2dc2148da50103 0x148450089808853 0x222c6e88bc50afe 0x237c7948ef30bfe))) (q (q (w 0xe5c1cd83991f7e 0x2dc1bf87030852 0x2041cc816e8853 0x2dc214834f06aa) (w 0xeb40e38f288103 0x20474c83a917f6 0x7bc72a4081816e 0x10a61a98e6682df)) (q (w 0x2bd433d468f8102 0x139c24785650c66 0x1d0c3a28a61148e 0x406474080f7033e) (w 0x7bc19782f1010a 0xf5c322825b0302 0xdfc38186650cce 0xe6c0408353043a)))))) (q (q (q (q (q (w 0x15a42e58473016e 0x3554347902b0b8e 0x39ec0408353160e 0x18ce32d894c85e3) (w 0xe6c3478ca905e2 0x2041a98b07016e 0x3e0c818903285e3 0x259c812895895eb)) (q (w 0x32a60478da8978b 0x1c526aac89112b2 0x98a38ac5b905e2 0x1bc4322866304c2) (w 0x1f4c530837f06a6 0x1d2c2dc8bc515ea 0x20417887150fb6 0x11cc6514261816e))) (q (q (w 0x1f442e385c9204e 0x98e3a1874114c2 0x3dc80d8b7f15fd 0x198c12d832f0a1a) (w 0xd4c37786f10c8a 0x2ae42e387d314c2 0x1c0c3198d550b82 0x86c10e83bf0fae)) (q (w 0x98455c808104c6 0x2dc1bf868f05e2 0x32a4713450d8b82 0x98c286902b1f12) (w 0x8741df87d706fe 0x1a3c05b80810436 0xbc42e082611572 0x72e0e58ecc816f)))) (q (q (q (w 0x72c41781c71055 0x2dc74c8b070397 0x3efa040c08106a6 0x2acc1e98ec5075a) (w 0x2de0f2870306aa 0xe6c130c3ad201d 0x98e0f283d31d8a 0xa740f2826107a9)) (q (w 0x232c7d588de84c3 0x98462c8ca505ca 0x2dc3d28263069e 0x16f42dd85c1053a) (w 0x7943fa808103ca 0x7a424640b78102 0x14d41f583d70cca 0x191462f86df084a))) (q (q (w 0xd5437786f10d06 0x36044c6426186fe 0x152424b82650856 0x224409f8d6506da) (w 0xdfc130892712ce 0x287c530863317ee 0x1f6c3e887d30e36 0x2ae42de87030b8e)) (q (w 0x2042dd85c1016e 0x98604085bd1f3a 0xcb41cb81a507a5 0x9841838ef51f7e) (w 0x20438183551566 0xa747d3805084c3 0xbc62f7900884c7 0x109614c82911509))))) (q (q (q (q (w 0x98c1e882f1077e 0x2dc2de82610f4a 0xbc604085bb0b82 0x3e541cb85f90015) (w 0xb947e48fcd14de 0x16f42dd8703014a 0x9843d2826305e2 0x2042dd85bd0b82)) (q (w 0x1c0c7288f2c85e3 0x193c6d990208a1b 0x17043d282631eaa 0x109404085bb0b7a) (w 0x98c178834f0a1a 0x16f413085c10f4a 0x2f6a130c0810b76 0xb947858fcd02ca))) (q (q (w 0x10a43d28263014a 0x86c1a98b35077e 0x1c0c05b8261043a 0x2042de85bb0b82) (w 0x218c0e98882814b 0x9860dc83d6816f 0x3cb46f64263814a 0x109614e900e85e3)) (q (w 0x10941d6865b016d 0x204131834f19f2 0x74c4454081814a 0xe64131d01f1e52) (w 0x20467c839b072e 0x2940dc87f5014a 0x20614e8fc5154e 0x3d2052c1531a45)))) (q (q (q (w 0x3d60c4818f09b6 0x6261e180811991 0x3b0a0c7c2211ff9 0x29244cc44258c96) (w 0x1b0c4ea44299a8e 0x16446ad44db843a 0x57c2cc8e8506f2 0x66c0478de68a1b)) (q (w 0x7bc3844591833e 0x25cc7148f908d1f 0x1c2680e90011f86 0x1c56493814712e5) (w 0x319246fc1ef18e9 0x11f442549d58a12 0x8742274af592aa 0x1c77b444f86a6))) (q (q (w 0x51c4a64aff8016 0x67c0cd808f201a 0x2f16716891a96ff 0x3ca25edc1371235) (w 0x26644434bf78756 0x222c3ec4c59976a 0x222e0488dcc8fb3 0xfa62fcffb07a9)) (q (w 0xfe05980b90846 0xeea05cc4dd12e1 0x1ad46ae43bb8d72 0x13760fe8f5e8847) (w 0x3fba632c31518d9 0x1a3c0734c6d874e 0x2c862db8b208d1f 0x63a651c6b51d45))))))) (q (q (q (q (q (q (w 0x78c5b04ca987d2 0x222e2dd888a96c3 0x3b926aac3511d9d 0x87478f4d5b81ba) (w 0x113e1f4844e9abb 0x3bb26d2c30b1d69 0x17d46674db38442 0x344e2fa8d12999f)) (q (w 0x36d26e6c1c91ec9 0x7040214db58d82 0x196611186588087 0xbb2286c3a70a19) (w 0x3acc09542ed8446 0x14ee2fb853a8257 0x37b62f786bb0cf5 0x276a5b3c1ed16cd))) (q (q (w 0x1b0c3e649db8b6e 0x34fe3598d3e8f9b 0x113a54ec6c31539 0xd3c77e444f8d72) (w 0x1ce675987389c47 0xbb25ffc1d917fd 0xf9c73842ed876a 0x116422986689c4f)) (q (w 0x47408b82069c53 0x33a40168db89c5b 0x39c614a8f2a9b73 0x367a741c8131e71) (w 0x77442e4e85827e 0xd3c7a74ea39072 0x3b0e14283689d6b 0x315a762c65b12a9)))) (q (q (q (w 0x145c4154c5782be 0x3b360c48f609d8f 0x234a767c38f0bd9 0x314c29c4ee596c2) (w 0xef448c4eed8bce 0x3bf61cc8f549def 0x3c2e48d857510f9 0x214a78fc1c31059)) (q (w 0xe5c76a4bbb9776 0xe5c7db4f2d8732 0x6ec5da4f398732 0x2eec0dd8f1e9e9f) (w 0x3d7e39b893e9e3f 0x109e2f384271779 0x2c00682051c21 0x16342f24f65800e))) (q (q (w 0x3e1e17182089f07 0x246648c85111239 0x259a7c8ca611b09 0x171a7cec97d0a22) (w 0x6ec4444fa78ade 0x3f0e0e1884c9f57 0x157a7e2c3ad07a1 0x4d41b5455f8956)) (q (w 0x22327e6c38f1f93 0x201a7edc86f0376 0x3b340134807869e 0x3b4e2ba8ed29d9b) (w 0x2eec43a81cf105d 0x9941b44bbb9e3e 0x24644924f1f86fe 0x3d1c79988a49fdf))))) (q (q (q (q (w 0x3ff61f98d189ff7 0xfa049c0930975 0x2272149c2b50526 0x20ea25dd0171d16) (w 0x78c6a7500183ba 0x15bc05a8a16a007 0x285e2b887ba816b 0x81a805c09903f1)) (q (w 0x40361bd837905c6 0x158c24785690b5d 0x400442f45af8ace 0x387670e889ca003) (w 0xdf27b9c2791ee5 0xd82807c27705c6 0x8567de82150432 0x38740ec81cd10e9))) (q (q (w 0x1afc1738d329c3b 0x5840b287dc9a67 0x40666f58db68fbb 0x402e0d8900b036d) (w 0x225280dc2870795 0xa446d943498692 0x10e244ac425162e 0x8bc158501f889a)) (q (w 0x2c5c1488424a043 0x1fbe37c87ee884b 0x307a812c47d1071 0xc2466f4c1f81ca) (w 0x24ec2bf887e99bf 0x40be1c78a00a053 0x38607080e30d01 0x40c60f081df1055)))) (q (q (q (w 0xdaa81acb770b51 0x1e3c3c083cb138a 0x40de0e28862938b 0x35026dcc0051b71) (w 0xca41be4d4182c6 0x40ee36182148653 0x22844418fcd122d 0x2b1e56386eca07b)) (q (w 0x190a7bccc651ef1 0xe43ca406380c6 0x7560ea882a8073 0x218a666c11f1999) (w 0x76c416503f8a2e 0x754428504183a2 0xe543428ac883ab 0x4c40748272a087))) (q (q (w 0x28641ea40e9825e 0x2a04599427387ae 0x41040ea4a199e46 0x21740e8887c83ab) (w 0x41065ad835e9503 0x151a822cb4911f9 0x20c4275047828e 0x412e1c38252a093)) (q (w 0x72c4348f4d114d 0x257e1d4895e9e9b 0x413645281bf110d 0x21fc42f81bb1139) (w 0x41460e28850a09f 0x354e09f838f1aa5 0x27a26e3cdc7125d 0xd046d750538106)))))) (q (q (q (q (q (w 0x364c0f38a12a0ab 0x416635e8a6ca0af 0x416e7ad80ff1329 0x16a2755c5f91d55) (w 0x2e122d4c3e507ce 0x76c422505d8d32 0x40d2818d03110d2 0x40d63d085ef08b2)) (q (w 0x40d240dc4531035 0x20da81ad0590d7a 0x3d0a82ccb73062e 0x417e72a8c7512be) (w 0x724830c1c51055 0x419624385e6a0c7 0x31e25f6c5bd17d9 0x4142229c45308b6))) (q (q (w 0x264439c445b837e 0x22840e4883e98f3 0x17ec61c50519256 0x229a2fdc5f9043e) (w 0x38744988889037e 0x24c47ac88a69873 0x290c0cd44bb8976 0x116468485aa9487)) (q (w 0x16ae81a87a10bde 0x1c32471c3e511c5 0x127c1f84e1d868a 0x16962d38eab0b4a) (w 0x3aae81890011261 0x16aa7acc1f520c9 0x40d42d28bd10b6a 0x16ae73586648b4b)))) (q (q (q (w 0x24aa5e8cf4706d5 0x35ec1e74ff19fe2 0x214c0e88874a003 0x256222dd04f08b6) (w 0x6ec4314e599cb2 0x4dc69b50359106 0x220c65b88a0a09f 0x419e32d8026a0cb)) (q (w 0xde416f82691025 0x8fc676506986f6 0x55c1038cb299db 0x55c105506b82b6) (w 0x100411f861a82af 0x55e0ad8156a0db 0x56e1e5837f1c01 0x179a837c1c710b9))) (q (q (w 0x1e2a838c48703d6 0x3fc44a750738e62 0x29fe3258a7e9fe3 0x16ae533864b0b55) (w 0x202a5a2cb4512ad 0x22ca83aced31616 0x1e0a459cd931dde 0x26d2585c36b1616)) (q (w 0x1722236c46d08c2 0x1d2c3e8819d08ce 0x11b42a487c9143e 0x375c08d820688db) (w 0x2b6a4dac6c50662 0x37041988333058a 0x4044374adb847a 0x357e6af85309ddf))))) (q (q (q (q (w 0x395463a895f1f6d 0x41e615a8026a0ef 0x3de65fa8f791131 0x354a2fcc5f916b9) (w 0x29242754d538aea 0x41ee0f98c749493 0x22844318ecf122d 0x312a767c9591106)) (q (w 0x1b8283ec47f0cbe 0x37e283fc7030bae 0x4192840c35b06b2 0x252c4ac894d092e) (w 0x66c4cc8f48a0cb 0x420e041819e9e93 0x18a65fccbf0e85 0xa46dc406384ee))) (q (q (w 0x22ce2c788b29b73 0x172a842c30f06b9 0x1a847155087941e 0x3fe623f8ff8a113) (w 0x422e4eb89931a15 0x672846c1c510dd 0x372609a8dc91326 0x258a847c7390bcd)) (q (w 0x15b42e45091945e 0xa6c0c8509388ea 0xd444f08f928537 0xc004812493c3) (w 0x425e0ef886ea12b 0x34625f80d10f29 0x132626480c30f29 0x2e123cac6570cc9)))) (q (q (q (w 0x421c55f46a18d42 0x165e2cb898aa10f 0x66a84cc64f1799 0x30e07c812f0186) (w 0x3e604a80910f9d 0x212c84dc1dd10dd 0x60c059509d96c2 0x1f3c0d9802507aa)) (q (w 0x425c49b81b901f2 0x427443781dd1096 0x26432d88f4804b 0x9406d81b312aa) (w 0x6e443781dd1096 0x22340e9886e804b 0x71c4374025804a 0x9601288ad0167))) (q (q (w 0x6c40a780f90369 0x74c456884b111a 0x9443781c703ba 0x3d646c940258372) (w 0x1ce42f240f98bc6 0x25e44c080f90916 0x9a07cc1b9004a 0xf5c12b865b078e)) (q (w 0xea40a78fb70f9e 0x31c403b89551b4e 0x14945f48b6509ae 0x25e483b8c751302) (w 0x212c0e188ad004a 0x60e0dc886f01f2 0x3eda1e3cec511e9 0x176c39c48f596b6)))))))) (q (q (q (q (q (q (q (w 0x60e01289790306 0x22b40c190570bc5 0x260407c884b0386 0x21bc01289790372) (w 0x60e8478b2081f3 0x73c456884b0916 0x21bc07c888d1fb6 0x3e601289790372)) (q (w 0x18fa2edc1651b0d 0xcf44864c7188aa 0x3af60048ebc9b0f 0x122c590873920ad) (w 0x25e40e288ad1302 0x22340ed884b004a 0x3e449b886f03a2 0x3e645a8de2804b))) (q (q (w 0x379239cd08d126d 0x15bc2a248b583ce 0x3b166a3892e9bcb 0xdf2034c48f00d1) (w 0x217a83bc2e301b6 0x41dc196508d8386 0xcfa171c70305c6 0x1b0c30d43238646)) (q (w 0x9d419382b0867f 0x1a145278b528c37 0x2a2c2a250779e1a 0x1a0c03450978f72) (w 0x427611e833e80d3 0x16fa84fc0811261 0x18a850c16102d6 0x16cc2db8e4b167a)))) (q (q (q (w 0x1c0c1208c2080c7 0x308652481a0967b 0x291c190814b09d5 0x18620a5c703142a) (w 0x2942851c70307e6 0x13a2852c2cd026a 0x422436e50a79482 0x17546af50898c5e)) (q (w 0x1c0c84485cf1abf 0x422624b854a8b9f 0x1b84854c30b0dfd 0x2f2370c7030d46) (w 0x22a445750ab852e 0x39c68b88caa15b 0x2e1e5c3854aa15f 0x42c63118d2f1709))) (q (q (w 0x42ce31186b51981 0x370e00580071b85 0x2e1c46d4dd59baa 0x3de40cf48db826e) (w 0x42de0048da6a16b 0x42e642f810511f9 0x42ee146828506d9 0x338a822cd7b2089)) (q (w 0x19422f50bd8b3e 0x7147d8405780ae 0x168c0f885e288bf 0x43061668320a17f) (w 0x430e0f5907116e1 0x43162d181e70bc5 0x2d725b8ca1316e1 0x28c2863c8110bfe))))) (q (q (q (q (w 0x43262f086f3166e 0x431a865c6b511ad 0x2f32863cb850d42 0x1a8c66b8f310cae) (w 0x125c2a350cd970a 0xfc452d8d40a19f 0x247440c88889a83 0x3d2448d50d19262)) (q (w 0x192c7354c5998b2 0x75c81889309e93 0x18ec2258c4aa1a7 0x430e2db90c2a1ab) (w 0x319a82dc1c520b5 0x9dc0ad50d7845e 0x30c420b8612a1b3 0x436e0fa83d68c27))) (q (q (w 0x24aa86ec10110c5 0x145c66250df9fda 0x4024119800a998b 0x18c02f8f151662) (w 0x16cc2f78d811442 0xd94726406384ee 0x51c512903d058a 0x220c2ba88a1122e)) (q (w 0x3c560e28b8286cb 0x1e443a583cb133e 0x2c34510499f838a 0x230e38188c2a07b) (w 0x201a7fbc26d1fed 0x307c092480783e6 0xcbc67886e2983f 0x380472783d699e3)))) (q (q (q (w 0x43640134e4f84ee 0x17244ae50e1957e 0x181460888caa1c7 0x439613b82b11b36) (w 0x228a873c1cf10c9 0x74c0dd895d1996 0x124347888510ca 0x122c2db81828d1f)) (q (w 0x6ec0c1c95d1146 0xe6c442886503a6 0x1a3e34781b907aa 0x6e40ef81c50305) (w 0x60e432868f125a 0x3060c180c112b9 0x2212347cf9b1145 0x12467c839b21ce))) (q (q (w 0x332e0c188411992 0x210466585b70d1d 0x210409080c10306 0xe8c7f540c18306) (w 0x60e31386668243 0x193c13490e50c79 0x252c110865b004e 0x332e1858eca8d1f)) (q (w 0x3a1a389c5b70e25 0x34448578a9513aa 0xb420149d58182 0x2fce5f98fa699f3) (w 0x3b2e1cb83991195 0x3e6e36e90850dc5 0xf427f5cf991c05 0x156c259508586b2)))))) (q (q (q (q (q (w 0xde43408bb301c6 0x3b7216fc2df2012 0x394177455b8532 0x42be2b8854885df) (w 0x1bf61d08bad0df9 0x1ab2873c277162d 0x189471550e9987a 0x43b6518859b21d7)) (q (w 0x33e266ac25119a9 0x60c15b8617082e 0x12230bc6270466 0x33045c250e7a1ce) (w 0x43be4b2862315de 0x259436d8c1511ad 0x439c8778bcb15de 0x1b6e4b2862315de))) (q (q (w 0xdfc7658a571bb5 0x1b1c024861d1c02 0x184c33348d78c8a 0x38c2ab8b2a9797) (w 0xc1450284391afa 0x29e4700802b1626 0x9dc2a686431632 0x232c46b8bcb0e06)) (q (w 0x39b413b863d1b36 0x2e6246bc9670092 0x3044968a57134a 0x3b6c46b49a58d8e) (w 0x2bea36dd0e70db6 0x22146be8ac91e3a 0x484182892d14ae 0x3b6c700837f1d96)))) (q (q (q (w 0x259410e80c112ce 0x439470c8bad1f26 0x235e02486db04ee 0x9dc46b864b0df9) (w 0x1b6e02486db21ca 0x8743258cd70d59 0x1b6e36d84c68dfb 0x3f1a46bc3411c1d)) (q (w 0x1e2a357cf930d5e 0x192c61e473d8e7a 0x232c0be83d095f7 0x2fba595c049073a) (w 0x3cea5f7c3e9157a 0x2fbc595869d0c96 0x26c2595c0490db6 0x199c4ae84730f4a))) (q (q (w 0x19541f886311c56 0x1a0c4b289610182 0x1a744658c9b0d36 0x1b6c4b08a571d22) (w 0x3a245bd46319656 0x34fc2a88e1e96f7 0x395c5bd88cb20d2 0x1acc34a86930e0a)) (q (w 0x12436d89610c62 0x257417b89d48c63 0x1b942e78b7b0666 0x304359862f0e0a) (w 0x438a17bc92d12c2 0x1994210847318ba 0x283458f85690df2 0xbdc52b83cb0f1e))))) (q (q (q (q (w 0x24b436d89610182 0xbde024837f1656 0x295c331873d0795 0x1a0c34a86f512ca) (w 0xdfc1d088cb05ee 0x1b6c06080490c62 0x2c5217bcb2b125a 0x2d74420895d1422)) (q (w 0x19942b484730906 0x173e4b080c10e02 0x259217bc2f7098d 0x390c34d88eb0b9e) (w 0xe9432b877b1c06 0x12436d890305ee 0x406217bcb2b125a 0x2b4c2f7867d06e2))) (q (q (w 0x1b6c31381210cd6 0x3b2a263c04905ee 0x131e02484c70c4e 0x3b2c09089a51109) (w 0x124311862712ca 0x1a0c30e82f712ce 0x3b740134121898e 0x126090804900a2)) (q (w 0x27a090c5ef0c25 0xad475e8cb302c2 0x199c35d812085ef 0x2802024c6db0092) (w 0x243c4838a5d0afe 0x48643d890d1222 0x131e1d1839f1bf1 0x378c79186c91b9d)))) (q (q (q (w 0x291c3e487770222 0x173e24b87c51002 0x1e7a318c9d1125d 0x2eaa34ac50b0a1e) (w 0x192c56e46db901a 0x1ad448746e59216 0x35f40178dba8df3 0x351c482473d9396)) (q (w 0x1e1c4888a4d0b1a 0x21ec1c288191a96 0x7b40f388fd208a 0x33523bdc1b9121e) (w 0x365436887c9850e 0x23f482282532002 0x243c42d88b71212 0x1f544d087db0f22))) (q (q (w 0x18dc58848858b8e 0x22140f482b51197 0x2934274890107ea 0x1dec48385c70fa2) (w 0x243478280490372 0x1aec35a86c10366 0x113622685690e06 0x172a3bdc6c10091)) (q (w 0x297c6a348858a26 0x42ba481c5130b96 0x411440c4961827e 0x3b4c48849a58372) (w 0x26945b8890d121e 0x1e1c40e86bb0d6a 0x9941b6877902b2 0x23ec1c2813f056a))))))) (q (q (q (q (q (q (w 0x2d9c47e87031216 0x1cf40db49a5920a 0x2438189a5135e 0x1cf422688fa934b) (w 0x31242b381b701ee 0x244d2816315ee 0x1c0c5fe444d8e06 0xae43068b0c934b)) (q (w 0x22e436089a500c2 0x39d473b4061889a 0x396c030444d8c96 0x30d4024406190f6) (w 0x1ad4360890d1e02 0x178c2f38a890d76 0x68c43d870302b2 0x5840b1890511f6))) (q (q (w 0x18404e809b1172 0x178c3258d068bcf 0x125c3818d650ad2 0x3c324d2c905121a) (w 0x243c48689a5151a 0x383448849a58a7e 0x1aec48689a5092e 0x56450949a5921e)) (q (w 0x269448289c7169a 0x1c0c0d880f71216 0x26946be88fa934b 0x12442d8dbb10f6) (w 0x179c38181b10232 0x18404e809b1172 0x2a8c58f49a58d6a 0x2e6c6a586831222)))) (q (q (q (w 0x24344878f05208a 0x6e448586bb0d6a 0x1b040f688fd070a 0x392c3068a7893a3) (w 0x183415849d58a7e 0x15842c683c11bd6 0xb7407289d5120a 0x1c0c13b81971afa)) (q (w 0x26944e888fb03da 0x27445c85e710f6 0x415a030c0610136 0x184381890b02b2) (w 0x179422b818a85bb 0x24320c5c7031b4e 0xb740c545e78d76 0x6c404e88b901aa))) (q (q (w 0x1c0c0d98a691ef6 0x1be206ac06103ce 0x5642f1418b9e1a 0x2a2c2a3856905bb) (w 0x243424b818b0f72 0x3dc08f80490d76 0x27448281b510b6 0x3540998d7102aa)) (q (w 0x18603081e70e06 0x23f4822903121b1 0x1ad413b8e4f1ed2 0x244206ac0611216) (w 0xf5c1d8833316aa 0x3c443e446f99962 0x3dbc3688d95079e 0x1be447e904503be))))) (q (q (q (q (w 0x1ad4596890f10f6 0x22dc48480d511f6 0x125c0308907164a 0x1ee454587bf0f22) (w 0x216c0c58a4d101a 0x11f46b540d59202 0x297c0dc85cb142e 0x11a4303418b9a8e)) (q (w 0x6e40f2887b0ae2 0xdfc68646f9892e 0x1a0c2a285690dfe 0x1a1c5a98911171e) (w 0x216c82280fb16aa 0x243c24b88b71212 0xfe435a86f911fa 0x287c4d08d4907ea))) (q (q (w 0x1f443ea8791149a 0x362207dc18b0fb6 0x3ec2e585c708fa 0x2c9442d40fb8372) (w 0x241c48080fb0317 0x62c48340fb80c2 0x1b9409046f980c2 0x3942b0818709e6)) (q (w 0x65c6be837f1066 0x6e4030870302d2 0xccc1e888fc81cb 0x1e0c4d8837f070e) (w 0x61e487866b1e02 0x61c488849f1b55 0x1c0c48585610ad2 0x13ce2e587d314c2)))) (q (q (q (w 0x24445ba849f1a81 0x1c0c4858569030e 0x241c2e587d314c2 0xa7404e8a0900c2) (w 0x20ce3258ce08f93 0x3c040c3840519fd 0x12a43e488331222 0xfd40db809d1412)) (q (w 0x123c27384e501ee 0x1c0c47f890909e6 0x1f4c5308a4d053a 0x23ec48787d51342) (w 0x172c3e886b501ca 0x184483847d0372 0x3ec48286f91202 0x22e2072c66b09c2))) (q (q (w 0x59c0d181631cb6 0x39607d890501ca 0x4845cd86830dc9 0x243c43d866b070a) (w 0x29d4648873c8243 0x4114090418782d2 0x23ec35a812191fa 0x7a404c81e3030e)) (q (w 0x241437c80e5106e 0x19ac03081b901f6 0x398c45c40e589c2 0x3dec44581b501b6) (w 0x1a4207dc7030132 0x9cc5ad82af031e 0xd8c270866b0242 0x48607280610d6a)))))) (q (q (q (q (w 0x13cc04e80df1411 0x4840aa8bc70362 0x11f414e87030d6a 0x240407280fb106e) (w 0x241a090c061120e 0x4821fac0611af2 0x3ec41b83f50316 0x3ee0728061120e)) (q (w 0x2a3c50f84631865 0x35c443d8571165a 0x6c404e84970266 0x1be406a80f7036a) (w 0x240438180fb120a 0x1860728061120e 0x29a40d88dbb1af9 0x23ec0728703135e))) (q (q (w 0x35448240fb80c2 0x2740da818701ee 0x394335870301f6 0x179c3bd806111f6) (w 0xa1c17f8ae080c3 0x30c097824f0022 0x3560cf8131079e 0xf2c15e82bf1c39)) (q (w 0x17bc51040e5879a 0x4863618a5881f7 0xf2a0c3c1bf1031 0x26541e540d581aa) (w 0xa1e6b08d668317 0x24ba17fc4971831 0x125c84b43f5a09a 0xcf448944059a92)))) (q (q (q (w 0x2f6448644f3924a 0xfd431845e7915a 0x6fc44743f59236 0x9447846319272) (w 0x24c2372c90d115a 0x111468946f9a02e 0x1f2635a8fc68e7b 0x222e2ed827b1351)) (q (w 0x413a4cac35507ad 0x289c7e648f791ee 0x26a61668f53134b 0x3a8201dc24f0075) (w 0xe6464a424f9dc6 0x385a4d7ca6f04d2 0x290479149d18d76 0x414504c4e913ab))) (q (q (w 0x3e3a52bc5171423 0x433252ccfcd026a 0x4144814a7598f6 0x247442e89231513) (w 0x12f42504a8f9236 0x21ba25ec4e909d6 0x11bc2744add8676 0x2bde08884ea95c3)) (w 0x1e258acf5310dd 0x14e05d80bd00a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(15,19109620060948193422948365795913383968),(18,133055806062625),(19,1425454),(28,136126905203957675241519840365291285585926),(29,9740205157030922625030),(30,954875282531164297),(31,6198826664430912241798),(33,2535548817783202240660741470543901),(36,14362787926),(39,703177750375228977241928114187),(40,14362001455),(41,62871669666249897889898632),(43,8707854109071897878667),(44,16308748318),(46,11745411211),(48,1112489175263993910),(49,8966144564247907492015),(51,547230554390646771201988477067),(52,1094477526070108243),(59,544755279439118145865691332752),(63,673463562802440916150167601159),(64,1004403328727646255),(66,86871082655759),(73,11745239179),(81,95668115996815),(82,842273747780231325),(89,1089933788496273439),(90,37783211944481459865616416),(91,85768417165345),(92,63145348291007673556275872826944610333),(96,14362001441),(97,708186330525489717430808944659),(104,16617236416925606785221221818539524102),(105,916177787583101432530488442964),(106,239478555724302879372056982676053456799775627191435274),(112,1108019114163789971),(114,7870367244415686452791706793541649),(115,117660630597718),(116,209530010094338696736556621852831749666599765115322385),(117,123324084749819053097779250),(122,56826155070416369027793036),(124,56830298138663674387236916285111795743),(125,133605293899914),(126,1116994968679555130),(138,118477903405421912725274630),(144,100617260753046),(147,117659959222411),(149,136905708339384),(157,139104933011638),(164,122407096840672632358789126),(165,1042413825614738133139142885398),(166,130304678666394),(171,1022419930287661190),(172,14564114486),(173,96720965439677298989531168),(174,999920078253432971),(183,1121502421430018193),(184,981886983952629915),(185,3383607),(186,65894353213230434428870807),(190,16980058281),(193,1704105),(194,9076847545038497456278),(195,11806208973589243486237),(196,106115153797167),(197,19647258430245742634549270),(199,1139547061408506029),(203,103366643802266),(215,37783211944482009621430304),(229,86871083065377),(234,85771571175457),(235,85771571437601),(253,80273610948643),(256,282270278373146871828672757766),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(265,14905419600110310195234),(266,74962477478983017499279494),(267,95117554827398),(268,99515601338502),(275,2900067),(278,1324083581899038726),(280,96218610016391),(282,609135415000036175628993880199),(284,9076865561633681145991),(289,9076816006644751515782),(295,68915893003520062222860456),(297,4464548965583463874585),(300,13423141001),(304,12953518113),(305,6641602578040792817697),(307,1342097980676988938),(309,16980345020),(313,76171477090079192823103644),(318,837765199746654346),(323,623997044508990752145905475764),(329,52896887938282237958668422),(333,71636972226331059042861204),(336,37782289463144991374442527),(343,2072745),(357,1693483210384277560),(360,101167352135830),(361,36272091640008663909163026),(362,11289920815357093109778),(364,609135414889351201539526746259),(366,8302034753245068656694),(367,74357904041855642781573301),(369,8228090131172130373779),(372,1135012671898730652),(373,837769598330101906),(374,16979959965),(375,1089987120515678387),(376,623996741613367464854040150130),(379,6899870506971053555846),(382,297140974714950986839901093945),(383,86744892187379471762055193),(387,1121502422638190765),(395,106115489833105),(396,9187505493132355272864),(401,56524108186546137139044491),(404,9113533846159560491159),(411,123617129618052973334986786),(415,124258102993062),(420,11806461178465904492561),(434,69290999354746318159215885458199920683),(476,16980344949),(477,1121502422369714342),(478,1116994968142667834),(483,16241770610),(484,11806479192865622130736),(496,1017924578943811722),(497,14794739153262386675778),(500,16980582593),(502,1139536614840287388),(503,139100301918286),(506,792347518684199853932508037176),(509,1468216364308684806),(514,34760011924706101771714630),(517,309514329630138465305336471574),(522,128452205653182433972502536),(524,15906709716),(526,1819479540909793286),(527,16980320457),(528,1933513),(529,136903694753961),(530,1139534963223773358),(531,68010268644532710326542476),(532,284753715345052498618726211606),(536,12953493683),(541,1585396817716805664),(543,10884029392041627942946),(545,299616552193190517850000261152),(550,9335043398780654551196),(551,1121529361075724457),(553,1049460222970822801),(557,105563720744993),(559,86441406191734919298015257),(566,29319845736435318991872026),(577,125358554357905),(580,1646737),(586,1841997539315113994),(590,7505328435577908255056601729613842),(591,2072777),(592,12470512453668838203410),(600,1121529913180692689),(602,1089992620221554834),(603,133055739748507),(605,123158188507169),(606,846853145309220564801958363154),(611,8412566580757211185309),(612,16617236399593237087901235419493253126),(614,119861331779735),(621,1089973376754573481),(622,1819518574713471015),(630,1121530463943147702),(632,16309231829),(633,9150449853946866901047),(634,1013412731167154318),(635,1589821252104241226),(646,76473487314676498885468317),(650,122408203798455938494070850),(653,6369444191265729078415270944890930),(658,1026944424864309408),(659,1121521666105204940),(660,1026944424662982860),(662,136905506873545),(663,777520042879117319142489129015),(664,1121521666642092236),(667,136354476007638),(669,62476231120297846563851675032787419202),(672,15839207593),(678,15168282794),(681,135255098466470),(682,810742502202261534),(685,130304678682797),(687,8966117539901095993546),(700,123314123386407213708361757),(702,86742604520875811462660118),(706,2028478672963555933725056765018140),(712,708157923351723312173681991702),(713,1026942225773822109),(715,4908652645365506470651386363609120),(722,133605495619799),(724,1135030266232520905),(725,16980181180),(726,1135030266232520860),(727,4503237210804313755287719671758870),(737,15975398314778928013338),(738,12987052816778924777545),(742,117661771554950),(743,859166961513258265664530341919),(749,102816283877515),(751,128108339781774),(755,4908793782014780249806556933390362),(758,26296350451642499535708185),(763,206716307021912),(764,124809670983889),(765,135255299637422),(771,29319845736440270149992480),(776,27506309415048039130251290),(777,1108013066850320593),(778,124259780731049),(779,124259176669353),(781,6899906540717217079435),(784,197919140020264),(790,13023919262985399754778),(792,9150449837458353037343),(793,14630469679),(800,864777994169081871),(804,200118431744044),(808,136354474958935),(812,136903426154641),(814,27112620078),(816,3039519),(827,15168397517),(835,13872496542212319518776),(839,117660294946902),(840,819754099772031030),(841,1139547611231649980),(842,123314123386405015691821122),(848,139104932790485),(851,9335156008563756302517),(852,16309354694),(853,1135043461982863540),(854,9335169527061367193780),(855,9298280544713001337012),(856,76171477328801312108085426),(869,139103254691984),(873,1108019114164297941),(874,11843327642267988451354),(877,15201053931985523187737),(880,9335174020214560587957),(882,708174850674498313035660845070),(884,106390084339080283384422432),(891,1121529911972389045),(892,1008911873942495263),(894,139104462799017),(899,14351864145614343323654),(900,106394770402113081007939616),(901,14499438098204019736582),(902,14315123789751604543522),(903,14942159955973048975366),(904,15089733908562725388294),(905,1013413282802032797),(906,9298140900131283918875),(907,309521584070576447955929595929),(908,1932097572630560800),(909,3547451),(910,1860111448459337810),(911,3285257),(913,9297861641219789971484),(914,3350797),(915,3481873),(918,67404551261561588951695506),(920,3449113),(921,3514649),(922,3547417),(923,188022327369750),(924,1089976670590607391),(925,3416349),(926,4021809071424283148322),(927,3547421),(928,3383583),(932,3514655),(933,3547423),(934,14499591230488700059682),(935,14647165183078376472610),(936,14499591248083033849922),(937,26307313710),(938,16309272759),(939,1139547057583210676),(944,3350827),(945,3383599),(948,3186995),(949,8744779129014718185626),(950,136904567415000),(951,2892087),(953,16926990841650492131688462),(955,3547447),(956,3383611),(957,16577380438),(961,14020088512500852293692),(962,80273610948675),(968,3547457),(969,2072784),(970,16980246701),(971,3187015),(972,29319808829428677921341469),(973,3219811),(974,14942313105852063088706),(975,15052993570294320398402),(976,133606502277338),(977,247603725700719154157431570448),(978,136354475982937),(979,12618009843415447429145),(980,68916963058801972490772634),(981,3383631),(982,16309248215),(983,3481935),(984,3187027),(987,2810177),(989,284755528881373903497283764246),(990,3514711),(992,106115422855322),(993,10551893412126692425745),(995,3514715),(996,16711876792),(998,127558516924591),(999,1089951383434608754),(1003,8265010643666361106462),(1004,810742502202245148),(1006,9150427321111833264248),(1007,3579064710499651502097),(1012,3579060201952221806617),(1014,999917878961684615),(1015,1139536064883155133),(1016,222108664299564),(1018,106115154387104),(1019,8043735295270199910538),(1020,135805323829418),(1021,117570471193471488694116358),(1022,309521583664748077786442694688),(1023,3416435),(1024,3449203),(1027,1013416031312847005),(1028,8195009592078595277545054084071458),(1029,11585118278274758623261),(1031,117570471175457090184601610),(1032,16712040656),(1033,1026919683100868776),(1036,11806208973589243494429),(1037,1810637),(1039,1666526483470770226),(1040,13909362977973501091862),(1044,1004403884255756423),(1049,1139547061408727252),(1050,74357941011906633402073300),(1067,80273610948632),(1083,1562766664964194318),(1084,1794263),(1090,12986944724889504055321),(1093,73146911988711186133827723),(1098,9335169527060696088750),(1108,1139547606466412574),(1113,73148424815414653407125661),(1114,8302034735101583270038),(1116,819735405792378934),(1118,837749804301860922),(1120,864771402066083904),(1121,75263971203753460492591283),(1123,80273610948686),(1124,299616552599018869327990562838),(1125,1008918480341524624),(1127,981864992377716826),(1129,1008886590141939808),(1131,299616551934913580619228512281),(1133,225331384312115152915699851293),(1135,106114483200145),(1137,1008927827197239452),(1140,9335174032858675609781),(1142,93696068076206599713513494),(1143,15033811040),(1144,10551929453568162258958),(1146,8929093420972781076594),(1147,37782289539703984942719001),(1148,297140974714950986839901093940),(1153,284755528844462396549617623062),(1164,8265105217604838694970),(1168,837768498281513018),(1199,1121502422235349149),(1200,12765583798203610259485),(1206,981883686357368922),(1220,8191345281051921670291),(1224,125359158403281),(1225,2629919),(1226,136902151168160),(1227,9150593972441799458873),(1228,10551947470165694996502),(1229,29319698112935438443741216),(1230,1292568830941724704),(1231,1072112597870639041122626953241),(1232,3449209),(1233,1697892797673570336),(1234,10588994080701652656157),(1235,8264979067335235330075),(1236,37783174879836731571675161),(1237,1094495118525128843),(1238,26599578134303431016497166),(1239,869297544702058669),(1240,36574286124865180886564896),(1241,12986944725439260139551),(1242,64986515114354248252702858),(1243,1589788262728384526),(1244,3088695),(1245,13872496542762008059929),(1246,309517654212968340240143351840),(1247,36574286084320138245832736),(1248,1107986125593845910),(1249,986380138286637190),(1250,8681480432176133911903036615426074),(1251,8412728728488691105946),(1252,309521584070549424160954171448),(1253,102816082608270),(1254,117654254461006),(1255,86441553801713007995387935),(1256,16309354662),(1257,770202401591640094),(1258,12654984380961251581974),(1259,10551947470165694996494),(1260,1094477525801844870),(1261,1013406134097330321),(1262,282280554095039643588122443794),(1263,11437526296992653131814),(1264,1121531559427874982),(1265,73753441132048326315155638),(1266,15839125643),(1267,11745468555),(1268,10551974489564368805902),(1269,127556637876399),(1270,2629947),(1271,309514328670813196232205615135),(1272,1013416029701980302),(1273,26599578080260235488075790),(1274,8154325639884241059904),(1275,16980443344),(1276,1121531562313572527),(1277,9335174031209878143154),(1278,16980394186),(1279,19647258394216945615552526),(1280,309521584070576447957808676896),(1281,1818839),(1282,963850593868234838),(1283,76168193357941247314985006),(1284,284752808613717738307371589654),(1285,6973580914923319853086),(1286,3514721),(1287,2892097),(1288,284752808613717738307371589657),(1289,1013431976446206112),(1290,3449143),(1291,284755528844466903997535723542),(1292,34758831188952601950634006),(1293,309521584070549411513952870417),(1294,707150362641645626),(1295,3383643),(1296,124259445063818),(1297,2842939),(1298,3416379),(1299,2580767),(1300,37783211917454912755327005),(1301,29319845686888028321480733),(1302,1134987379708313724),(1303,1089994262777110615),(1304,1139536065151606984),(1305,139101174341792),(1306,12282355882),(1307,29319845722916825407553568),(1308,36574286156372784414244886),(1309,16980246729),(1310,1445686270402904086),(1311,19647073926779507122053142),(1312,2810167),(1313,16926990787607296603275286),(1314,16980418780),(1315,3449175),(1316,1292580927314640918),(1317,26599578080260235488083990),(1318,3383639),(1319,3088727),(1320,26296202859679909463449626),(1321,10588822941716789379103),(1322,10588949044705714552854),(1323,299616249334424700353090347033),(1324,37781108803954885181751310),(1325,1139536064883155144),(1326,9150593984536427307062),(1327,2892119),(1328,3416445),(1329,9187573042176412975271),(1330,14315123807345938333762),(1331,16980418748),(1332,8191142586633432547467),(1333,1139547611231617208),(1334,16510623959),(1335,106115422945453),(1336,1108019114365698226),(1337,103366643826827),(1338,1139547610224885838),(1339,842260551895662682),(1340,12550791334),(1341,8191142586083341156491),(1342,8191196638075298168971),(1343,139101778436271),(1344,837755296960430113),(1345,1121502422235340957),(1346,16309387434),(1347,8191340745017036816531),(1348,284755528844462396551161184281),(1349,3416411),(1350,2842967),(1351,4908897787114623842608251532664864),(1352,135256239390898),(1353,8302030243596516425758),(1354,1139547611231748312),(1355,2744607),(1356,11745353863),(1357,609122721168231740982466625682),(1358,12349530287),(1359,1134992872366907451),(1360,8929061886975671803965),(1361,1139536065151606945),(1362,12885426223),(1363,12886327360),(1364,19647110820264355939139598),(1365,783706608773414958),(1366,1013432523047624865),(1367,100617059377294),(1368,869297544702107818),(1369,136905708314808),(1370,1777865),(1371,8929066404872709161106),(1372,1135030266030686301),(1373,13557538989),(1374,136351858475181),(1375,11806208971939372072977),(1376,1103507267595632840),(1377,4503239691824098032424754027577386),(1378,3383667),(1379,37783211994006760236449824),(1380,37783211921949166198521888),(1381,2040030),(1382,2332704912893443004169322554933273),(1383,3039543),(1384,75264044999740253321896096),(1385,16576823382),(1386,102816753819802),(1387,3121529),(1388,8191223650876835184790),(1389,4989925901448728297600741242306586),(1390,1089933786348986423),(1391,11031450212346624032774),(1392,12617969311018599497743),(1393,75264044999740253590356128),(1394,13872496542762679066649),(1395,9298275992726473170974),(1396,16980385937),(1397,1860050425496748082),(1398,1117015859333111863),(1399,16576872534),(1400,203543699298603833271004418297796624095009789440016390),(1401,135797740027990),(1402,1089950282312065105),(1403,12617964804669589348383),(1404,13651153631026661179442),(1405,16980058293),(1406,4464580488031405129753),(1407,1026919682631073959),(1408,136343804387383),(1409,19647258443765338347929626),(1410,96218407854095),(1411,106115221397649),(1412,8191345281055680061599),(1413,309521584070553912365539541018),(1414,15167873163),(1415,9150404801458388541468),(1416,129757406134416),(1417,15167774859),(1418,86447124840020458218971165),(1419,16980394154),(1420,12550791310),(1421,66525688438839),(1422,139102985822269),(1423,16980541660),(1424,123709823377553),(1425,7084261359569871495198),(1427,13651108582383788974135),(1428,309519768837001462063827255318),(1431,139104060407989),(1432,103915594293390),(1433,11585073225236054728730),(1434,106115490046121),(1435,15839396041),(1436,1900749),(1437,11678236702),(1438,1017936123614609543),(1439,1693488158186602552),(1440,1013416029702013078),(1441,9298280542513038860504),(1442,1135043461780512846),(1443,1693481561116835896),(1444,136352327213111),(1445,1094498968359362743),(1446,1026944424931451080),(1447,7084252354570109820987),(1448,136352328261805),(1449,13872496542762007986201),(1450,113643639274792352479641625),(1451,450647957474929413375727951926),(1452,96218408804491),(1453,12953493664),(1454,125359426797777),(1455,76171514222288910174322900),(1456,999886538987937931),(1457,1013428677173059743),(1458,9150598492536249622688),(1460,1094477526070542490),(1461,1013431976714641568),(1462,139104060407869),(1463,139104060383445),(1464,9335079445722031653024),(1465,7121294492848293650486),(1467,1108019114164330709),(1468,74357904041855093361516698),(1470,29319808829440772280672285),(1471,708167595791306904534069272598),(1472,999919527894032538),(1473,10551929440923711389721),(1474,16712106200),(1475,1292583126337929242),(1476,309504657042854804172140847118),(1477,8302034753246612430993),(1478,693282995252667918627511648273),(1480,135253957615782),(1481,1292566082363932698),(1482,124257230577833),(1483,139104597278893),(1484,11806479192865420607517),(1485,36574286084320138514333728),(1486,139099832041502),(1487,8228067599425534058550),(1488,2040016),(1489,29319698144468883111936022),(1490,1108019113358573702),(1491,136905574121656),(1492,1704041),(1494,134702725243050),(1495,1292586425275514912),(1496,29319698112917294823981070),(1497,1108019114164265138),(1498,10551803340134145040406),(1499,1139536064882999453),(1500,68916704768357243251392650),(1501,86871888756769),(1502,7674746346958362910860),(1503,12765709902292852490266),(1504,29319845736440270149648410),(1505,73148203431966121018425546),(1506,8265123232005697019962),(1507,986376289995956366),(1508,1292583676697788442),(1509,135255501324502),(1510,2040044),(1511,1544765462205054998),(1512,94906506713487256108621874),(1513,1089994819580379341),(1514,16926990841650492131721238),(1515,29319698112917294823981078),(1516,26599578080272879938953242),(1517,8043618117555973234715),(1518,135255098253481),(1519,15168102569),(1520,12987052816778052313120),(1521,11745411115),(1522,128108004237482),(1523,16510574751),(1524,8412728729588270268576),(1525,247603725590029681966163705866),(1526,118761685508231),(1527,139101174415533),(1528,9187586568372015005905),(1529,309520072655047512639608127520),(1530,117659958239255),(1531,9334921799940508549144),(1532,139102986281117),(1533,7121294485151041167390),(1535,4612122915974116999197),(1536,9076798002144061571207),(1537,1013424825727049743),(1538,846779546229530781),(1539,1544764912113598486),(1540,136903694672041),(1541,1121520017039089872),(1542,9187347845151808798750),(1543,1562802403186180128),(1544,1900717),(1545,10551929453568162258970),(1546,9298280544713001599177),(1547,2515308503280075497729613917339700),(1549,37782916796570231252451357),(1550,8965986915168185295014),(1551,609131184645111239964001230982),(1552,26297162157915291007500302),(1553,136904366031017),(1554,1139547611231781084),(1555,1139544311555612853),(1556,10604134430),(1557,1121529913046130869),(1558,8043744298621432561863),(1559,133606233784520),(1560,1108013066850320584),(1563,9187586567821520969938),(1564,1008911880251736097),(1565,1139544312226996437),(1566,139104060121269),(1567,309519770017737215563648335942),(1568,12282355885),(1569,36574286156395326617550880),(1570,1679505),(1571,11437373169657520209951),(1572,986404327542382734),(1573,129757540466892),(1574,1139544312227045589),(1575,9335115476166035873937),(1576,12952510521),(1577,1013431976244936864),(1578,1112512817314529440),(1579,986394433817034909),(1580,86446239720617418101612566),(1581,15839338641),(1583,127556302250144),(1584,16510623963),(1585,1990878),(1586,86867257516055),(1587,1004403884255731878),(1588,8296213655892576140887563882840074),(1589,20771215915288153484462613428554760226),(1590,1139514620849135674),(1591,136905506881749),(1592,114912724074666),(1593,1022417731398590602),(1594,106114483224733),(1595,792356585627828931104357138464),(1596,15302631641),(1597,139103523512524),(1598,4990074469669792943508653083770934),(1599,3652752582862803386374),(1600,1013431975707648145),(1601,1933481),(1602,1013430877135978650),(1603,135255501094951),(1604,981886983818403975),(1605,10551947485558790660121),(1606,74357866968201516813566098),(1607,1089973376687267975),(1608,8929066404873044705419),(1609,10589367913558135283737),(1611,136905506955477),(1612,1711498158918238300),(1614,1107989424464371878),(1615,299616249518986732073845473305),(1616,1704045),(1617,136905506545833),(1618,106115422855328),(1619,34760233285634986286137366),(1620,139104462839981),(1621,819684821075894287),(1622,136905708290214),(1623,1049464071731642537),(1624,106115489849501),(1625,96218677207186),(1626,16617195862012337906097615151594356742),(1627,12765709898993713274909),(1628,36573216146123571549315086),(1629,12987070831177098764368),(1630,139103389302988),(1631,1292596872448065618),(1632,1108013066850345174),(1633,2072825),(1634,12618117929806504124441),(1635,849303339624973870246088081440),(1636,1818807),(1637,1121531562716274869),(1638,8191322730618527293575),(1639,4021768552223655608364),(1640,1843415),(1641,16309215433),(1642,31737992437986521508053026),(1643,16980582569),(1644,7626953570371634206016490371997718),(1645,139102986518701),(1646,7084400993155331350672),(1647,139102986346675),(1648,9335169527061367455956),(1649,1139547061408727245),(1650,103366643630131),(1651,3039579),(1652,9076798001593969664135),(1653,15839338695),(1654,11745239175),(1655,9298276039463167230162),(1656,616568497062278806529254023334),(1657,1108013066112016550),(1658,4464634531228745654297),(1659,12986944727638820380743),(1660,117661167575183),(1661,13288988841),(1662,12282355854),(1663,13873572905823675023432),(1664,1933393),(1665,117659421818959),(1666,16309387466),(1668,1139544311555875029),(1669,11806479192865622130720),(1670,11806353092076122865689),(1671,11806479192865622065184),(1672,139102986395821),(1673,4021732510230617849890),(1674,135255098466502),(1675,1139547609687875765),(1676,3579060207452397232153),(1677,139101174235293),(1678,846853145309220565352855535686),(1679,103366643826861),(1680,9076640358011872919699),(1681,842273747780214938),(1682,135255097991303),(1683,16980246633),(1684,12987052816778589241376),(1685,2040013),(1686,2072808),(1687,1121523865866739929),(1688,128104850071694),(1689,1094498968963309715),(1690,75260244393928839265738784),(1691,10551785325185745502233),(1692,123159866687693),(1693,1932097572362125344),(1694,1094478076094898330),(1697,1089990971155439762),(1698,1121529913046352050),(1699,12618090910408166268950),(1700,12618090910408166268998),(1701,309521584070535900715876286496),(1702,284753715345052483775252078606),(1703,8191178615430451511443),(1704,27808651550416138681237526),(1705,4612095886679368613917),(1706,1121523862846480534),(1707,16926990841650492131713038),(1708,8560316192426536075464),(1709,103366643605651),(1710,1135044011536949417),(1711,76473745596118427722547417),(1713,16711925943),(1714,12765561280206010277917),(1716,116009685147786),(1718,12214255663),(1719,106115221414033),(1720,6715331001493094449206),(1721,819690869933482001),(1722,1116992769119412278),(1723,9298276025712023183453),(1725,136351656190009),(1726,102816284008602),(1727,819708462119526429),(1728,16309108906),(1729,819690869933482013),(1730,14020088505352482938909),(1731,8929043853335708835897),(1733,123615100291544634567647238),(1734,11806479223652350337056),(1735,114859759342597481028821024),(1736,37781330205425513064038426),(1737,1026944424931295389),(1738,11806208973589042167833),(1739,8191340772507713495199),(1740,102816485294234),(1741,11745444009),(1742,13651153631026661310546),(1743,29319808829438021958082586),(1744,7121294495598012334134),(1745,1108013066850001065),(1746,103916131229846),(1747,544755278406032920444406988938),(1748,10551947455322220896270),(1750,8357145076113027251948350610014240),(1751,609134810942670958924904456214),(1752,8191201148272062488730),(1753,1139547061408465069),(1754,8412701704141543784598),(1755,9298023808193931870364),(1756,74357867130350348140667015),(1757,98416425255046),(1758,1094498968963571890),(1759,837701420219359255),(1760,101167352111254),(1761,8412526041763293757582),(1762,8043748777478558138458),(1763,981890278393331745),(1764,160950038533970314825782403086),(1765,968376734960574611),(1766,2398328957001978265617),(1767,111829918476942290041921591),(1768,135255299653752),(1769,11437499272096421175334),(1770,1026919682832400526),(1771,968374537145409671),(1772,9076626847212990881930),(1774,9076843042538314465369),(1775,8191142586633432572043),(1776,871585959133831136440144814112),(1777,12617969311018801094687),(1778,12765709902292852555850),(1779,837756402579128347),(1780,12987070831177165439005),(1781,15168020650),(1782,16376553682),(1783,1121531562515235030),(1784,26296202859679909463449614),(1785,37783211921949165929889821),(1786,986391134678106271),(1787,8191142586633432514695),(1788,1026919682832433320),(1789,1589834447854518322),(1790,284755528881373903497283764250),(1791,846779545692659851),(1793,103366643802285),(1794,8412728727934975844506),(1795,864790096045736000),(1796,76171477328801312108126386),(1797,76169411027718040785748122),(1798,37783396492986989851140125),(1799,36574286124867380446691360),(1800,1108009767509737606),(1801,11141234734),(1802,135256239292582),(1804,102816753819818),(1805,101716571013289),(1808,139103388950701),(1809,106115422937269),(1810,8264857502583775559738),(1811,123159598211216),(1812,15571067085),(1813,127558651486420),(1814,824252750724522122),(1815,8191322730618527391891),(1816,788217355763310608),(1817,8191142586083341156487),(1818,968370137823658119),(1819,2535600817008393658009086796701713),(1820,139101174423733),(1821,549697971582620330679600234630),(1822,1135026963334570077),(1823,9298248963432396005392),(1824,6715263390865646919705),(1826,3874140539943628627974),(1827,51989713904173907562283144),(1828,869297544769216672),(1829,1017933375103950986),(1830,8458373944670886119360754182750234),(1831,1026926830463344800),(1832,16510656726),(1833,76170628670473784838586524),(1834,136902151053472),(1836,1134992873239355453),(1838,124259780649095),(1839,6457072074813548388382),(1840,1026944424327389329),(1841,11745288327),(1842,68917073752784360993030304),(1843,136904164442281),(1844,842269348726972551),(1845,9335115476167445512380),(1846,15168037037),(1847,711635268088307742),(1848,1067478468093370536),(1849,1103504516803125429),(1850,16980345013),(1852,16980189357),(1853,10603585566),(1854,128108339781802),(1855,129755057086637),(1856,1134986279256858705),(1857,76472970675220451356410024),(1858,29319808829438023770046493),(1859,16711811241),(1861,86867928686625),(1862,8412728729588270301396),(1863,1121523865061089449),(1864,16980541628),(1865,1139544860908757149),(1866,16980541501),(1867,9298140884736309698590),(1868,86871888371745),(1869,16309231817),(1870,702640713217220636),(1871,106115490046133),(1873,837748702038147105),(1874,13758685321),(1875,8043744303020015943879),(1876,119860794843274),(1877,123158188392481),(1878,981883686357368970),(1879,1876186),(1880,7121276478999942758446),(1881,229),(1882,1139516820879220896),(1883,8191178615430451536019),(1884,9076892559591005741203),(1885,7084252339176946802713),(1886,11745321099),(1887,788217906391597195),(1888,12802603403636021887036),(1889,11585046203638290464813),(1890,846816880412436791966988501014),(1891,648584872768233488),(1892,6752296548333794738314),(1894,123158255820974),(1895,76169189536171566830305322),(1896,58337459954917691727519774),(1897,114852565094406981922807837),(1898,1116991675178483832),(1899,846824135148410040490903928854),(1900,8929093414924862767200),(1902,12617998511),(1903,11745468582),(1904,8117553797862142460051),(1905,8412584596256037658792),(1906,554664238849610735929219137632),(1907,15571116203),(1908,14698602679),(1909,711635267551420446),(1910,74961702850856957110714528),(1911,1089933787825168407),(1912,309521584070549423607439925273),(1913,124806650757288),(1914,8412557571359201657000),(1915,1117010367815032890),(1916,9150566931049000927325),(1917,8929206002164486258781),(1918,869297544030838929),(1919,9150404784419448447030),(1921,103367400738063698075312153),(1922,1117010367546597430),(1923,102816082411559),(1924,1094478076094898346),(1925,8043618171438351753274),(1926,103367622207080622914215958),(1927,1107986675684991111),(1928,3579060206902842753046),(1929,9076626847213796155539),(1930,10551929459065653248025),(1931,1004403884255756463),(1932,101167352135855),(1933,8412557571909225906326),(1934,986391134476779675),(1935,1414234198319259698),(1936,12550791337),(1937,11437499272096421175318),(1938,1121521114201645228),(1939,1139513522210095258),(1940,98967590600728),(1941,1026919682631098536),(1942,9150454359204419666040),(1943,122601586999374),(1944,98967590600782),(1945,981870484633411611),(1946,86446239585456102966550542),(1947,98967791960232),(1948,8929093430319905046642),(1950,10552181672741024563231),(1951,117651435413527),(1952,67707889381477186628796509),(1953,1008905284121591904),(1954,1008892088102420513),(1955,711654509138894875),(1956,1139536064077693116),(1957,963872585442344983),(1958,123155906691105),(1959,10551803339584254976022),(1960,11437373169657520111647),(1962,106115489849489),(1963,8191075032088930541703),(1964,8302034751047320739985),(1965,11806208974138932191257),(1966,94911671369464737698267180),(1967,188030850195478),(1968,15033172015),(1969,197919140159528),(1970,74357350639528481410875560),(1971,104576695600647841765384221),(1972,96218677239953),(1973,1013416029702013070),(1974,122408351372412926619615298),(1975,11806461196059701379097),(1976,123315045737123898500644930),(1977,124259512213643),(1978,864744460742484032),(1979,1324083581899038743),(1980,117659959279639),(1981,8191142586633432547473),(1982,1751925546499235846),(1983,15168037003),(1984,1017936125694886031),(1985,9335065933273680707744),(1986,16912449583),(1987,842273747645841542),(1988,136345952133198),(1989,68917073752784907527233681),(1990,15839535249),(1991,1418650926796947470),(1992,15385147566806989758493),(1993,16712106168),(1994,74357904041852894002430098),(1995,15638102224),(1996,16711655597),(1997,75264709114048804917002408),(1998,9298167937122211668057),(1999,75264709168096400438378680),(2000,123708011675805),(2001,11745411087),(2002,385048),(2003,12987070831177367224352),(2004,8043428987816060264527),(2005,8264843959342521901081),(2006,10551893420373096783894),(2007,20771215915288153484462606280588328994),(2008,86441406191725022686732313),(2009,564566551271195428713596698780),(2010,12654858277971051143182),(2011,1089970077414260850),(2012,1062974868466008232),(2013,2072657),(2014,9076626847211648532614),(2015,68916999794653686249390248),(2016,139100301918255),(2017,9150233644879191466009),(2018,106115221528733),(2020,11584825526706189361181),(2021,8043744286519219970071),(2022,11585118260681968443421),(2023,76472675437228434505547921),(2024,15237402448290388369422),(2025,1103507265045233832),(2026,981886983952621703),(2027,6863008500583537827867),(2028,16980025437),(2029,1089956879381307423),(2030,9150566947541339070491),(2031,122601586933790),(2032,1004402778501988382),(2033,9335169527061367193779),(2034,113643491624268673533354039),(2035,6973711525362110013470),(2036,8412719699296049758367),(2037,136901748449453),(2038,1116992768381034553),(2039,9150593984536695742522),(2040,1008911880116879393),(2041,111829881506892948957519927),(2042,1062973769558474926),(2043,124257498947757),(2044,139104932864205),(2045,981871590654828571),(2046,7342241038334381252633),(2047,10551803340134145040398),(2049,67102135213101559642742929),(2050,1139535513248047272),(2051,609139949984645883962880000168),(2052,1094498969231794357),(2053,554664240067176916734906155158),(2054,6936818045460759527558),(2055,842273747377537171),(2056,10551974491763392094230),(2057,13557407914),(2058,626472924587570515498925260984),(2061,11806208971939506397216),(2062,12987624799770459734048),(2063,121510666264714),(2064,100617059385513),(2065,1134960438653182030),(2066,6862837367098044964922),(2067,1135043453861503065),(2068,9298023790046486437952),(2069,1117015309644677209),(2070,708157923351723334167001563167),(2071,2535600816706162261670368614023197),(2072,123154966519841),(2073,1134992874514653262),(2074,85767141728287),(2075,42885315829791),(2076,12482723887),(2077,9150449852303505703046),(2078,124259445063835),(2079,66526426882126),(2080,9150454357005060866208),(2081,309521584070553915114117136413),(2082,136352328237113),(2083,12765561280206010277919),(2084,9297807599670978142223),(2085,37783396411922745173434393),(2088,864777999538044961),(2089,86441775126610894857117713),(2090,609134810942670958924837101590),(2092,7121262959953581621264),(2093,2398346975798534291481),(2094,136905506881717),(2095,9187487461137498480736),(2096,648554082684100624),(2097,79169199546399),(2098,856730677555863145197710762062),(2099,1425487),(2101,842269348123074694),(2102,1108009767576920199),(2103,837722860897443871),(2104,8302034751047320461457),(2105,2629913),(2106,37783396492986988307562525),(2107,309521584070549423609117614102),(2108,11409670190),(2109,123708011552925),(2110,1049462973092544721),(2111,9187577550726460014753),(2112,9187505475537685831852),(2113,10551893412126692392977),(2114,136902151209141),(2115,240186966941167111731060932625),(2116,12765664862997775466522),(2117,309512515282083774287235506190),(2118,864726315042070545),(2119,1013431976781807776),(2120,1089994269488201817),(2121,12986944727088460570656),(2122,117658348609675),(2124,2039981),(2125,1089933788496273425),(2126,124258102993071),(2127,8265145753304180457519),(2128,8265145765399077544083),(2129,127558315458631),(2130,284752505349182113926925770781),(2131,1400667868462891030),(2132,1139544860908789941),(2133,7674696810111240904840),(2134,1139505274328907806),(2136,136905574088929),(2137,136904366039254),(2138,86446092128651529427345422),(2139,544755278406032920444407013520),(2140,864791189852258327),(2141,1414190210337841178),(2142,1139547061408768205),(2143,9335065933273478963345),(2144,11437499272096353927190),(2145,9335079445721628532881),(2146,9335065933273478979741),(2147,1139547610761928920),(2148,76473598022165837978992848),(2149,136904366014664),(2150,139104932790350),(2151,12765664863547799822362),(2152,792349332072929274772731658272),(2153,1008911880117420065),(2154,129757540466897),(2155,1004403884255731881),(2156,11806758476516061282336),(2157,123708011643025),(2158,47833990553623),(2159,1116998272918601785),(2160,11806758416042317578257),(2164,9335169527061367193785),(2165,125359426797769),(2166,139103523578077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x355a592c1e716d5 0x3aa2595c33b038a 0xe9c6024b2d80be 0x2dd613d8dfe96cf) (w 0x23c25bdc277004d 0xa1a5c7c1111492 0x200433842878d72 0x1be60e286f89757)) (q (w 0xc9c35c86230c31 0x24b25fecf870062 0x31c2602c9371d8a 0x31ec3e44c198896) (w 0x9ec325863f086a 0xc9435c8ab317fa 0x1ae417282d70d5e 0x16ec5844325864a))) (q (q (w 0x384427d833e8d5f 0x13ee2dc8124867f 0x229a21ac4350c7d 0x18bc1434b099d2e) (w 0x1b64608428786ae 0xb94143881297fb 0x26bc766428785ae 0x30d67598ee29867)) (q (w 0xf441b88ecd2042 0x317613b863c86e3 0x3d0c2fe81891d62 0xdc41a988131de6) (w 0x3efa16bcc3305ae 0x8621b8ce23045e 0x2ac41cb827b1ab6 0x1c0c3638dd11f7e)))) (q (q (q (w 0x6245554ab186aa 0xcb45398d5b11a6 0x29ce16b88290e06 0x29cc1cb82371f7d) (w 0x1c0c1958a6f06e2 0x36c807437185ae 0x9d475e837c94df 0xcb41958a6f040a)) (q (w 0x62447988290e06 0xdc616b837112ee 0x93e1a989af049d 0xd3c7a181891d61) (w 0xe6468f418986a6 0xb5c759824f0312 0xd4c633418986e2 0xb5e79b824f845e))) (q (q (w 0x3c5a1b8c5bd1295 0x9c16b834f0862 0x354a16bc0271882 0x18f431d82650856) (w 0x26be2888de891e7 0xb5e766829d05ad 0x2e82537c1b916b5 0x3caa539c2230962)) (q (w 0x3e4a555c25715aa 0x14d2619c3510d32 0x2e8426a8ab516ba 0x13567598f930f92) (w 0xb063a687650581 0x144c29ac10509d1 0x31c611b8d208ecb 0x2ed264ac7031991))))) (q (q (q (q (w 0x39344aa49a5934a 0x218c8168c9f0e86 0x41fc1bf857512ae 0xc444ac88830372) (w 0x201c5ad8e9f060a 0x252c381834f1c72 0x16cc4a681470b6a 0x33242db88a1122e)) (q (w 0x1d0c1b28954900f 0x218c767902d193e 0x20fc4ca81bd12ae 0x252c381848b0bb2) (w 0x228448b81470b6a 0x220c4ac85750b6e 0x332416b85b3129a 0x326e7c8874286cb))) (q (q (w 0xa641ea81b9205a 0x15d41b286650c8a 0x245c2db88a112b2 0x16d44a585b3129a) (w 0x332416b907b1106 0x195c876870086cb 0xb5c4a98365075e 0x1e4c1df43659992)) (q (w 0x2cd43fa85d903e6 0xb5c40383651e62 0x174c73a43659992 0xcba2e9c2d71d6a) (w 0xd5435c83bb064a 0x1d542eb8188864b 0xc944ca835514c6 0x1c12197c365060e)))) (q (q (q (w 0xcb4197844f1562 0xc941838287046a 0x1ae41aa8ab307d2 0x174c798423586ca) (w 0xd941ce8ca9166a 0x356c39642879992 0x3bd41a78397065a 0xd944a987031e62)) (q (w 0x220c7788862860f 0x1c0c536894b20f6 0x228411a895712aa 0x25642d9894d0b6e) (w 0x33241b28189050e 0x20fc0428cb8850f 0xd4c86d802710c6 0x125c1438307049e))) (q (q (w 0x25544ab88a1129a 0x16dc53685b31296 0xd9466487030312 0x2ab460e4235846a) (w 0xa5433242878fea 0x32941cc85d91e12 0xb940c48287060e 0x8d43aa8365046a)) (q (w 0x8d681b88a08313 0xa445558ef314e1 0x95c17286bf16d2 0x2d4c42f42878616) (w 0x26843c383cb1272 0x34f214ac7450e82 0x1afc1968331050e 0x32bc715428785ca)))))) (q (q (q (q (q (w 0x5b60b687ce860f 0x5b2192c23f0aa5 0xe947db416b82d6 0xcbe28885c682db) (w 0x13ea1a9cd5b036d 0x17f473843558b76 0x1efc3a581a086cb 0x113e2dc855e8777)) (q (w 0x37aa27dc6c120d9 0x1654671455384e2 0x16560a790028abf 0x41c22e9c5bd1405) (w 0x16cc7c145d78b6e 0x1cb62db8b248bfb 0x27823fac5bb1b2d 0x1c0c16f48078d72))) (q (q (w 0x156e2ad8c5c85bf 0x39aa4caceb318f1 0xd6c73349e194ce 0x16460ca859094c7) (w 0x2faa538c19516fd 0x16d47324aab83fe 0x6fe0df8dc8955b 0x295a558c5f319a9)) (q (w 0x1c0c19f4a578682 0x3461ee80d0867f 0xa4a445c0091115 0x17fc86442938436) (w 0x2c9635c8cf09567 0x4312074c1cf01d1 0x1b0c56d4b358b6e 0x402388f095b7)))) (q (q (q (w 0x2dfe311812a96d3 0x383a5f5ccc709cd 0xe847794c1d8a22 0x2c8c44c4c79874a) (w 0x327e507832e9647 0x2222657c1f30bc5 0xb5c6644cd5827e 0x291423f8c7a85af)) (q (w 0x32741e8447f8bfa 0x8f41278df9069e 0x9c2da8c951ca2 0xb5c66481890cb6) (w 0x62432d80271882 0x93e59883d48313 0x1c40981250661 0x3a0a16bc00d15fe))) (q (q (w 0x2a1a7c39d14ce 0x2f6a2fecead1d5e 0x41244584a679e66 0x158c50e887c97b7) (w 0x287629f85690afe 0x325674c8fab10d1 0x1532678c13708d9 0x328c1f885fd04da)) (q (w 0x16e4757852d0bde 0x2c62296c6970d32 0x204a589ce4b1626 0x10645424cdf99be) (w 0x1aa41048d0784f2 0x13e4252867d09f6 0x1af46f685ef095e 0x348632d80271a3f))))) (q (q (q (q (w 0x13e410c8d070d51 0x1a7c34e8cef095e 0x17bc27d85b91d5e 0x39b45ee85fc89f7) (w 0x2f72683c5ef17bb 0x1af469085ef09f6 0x13ee32d80270b72 0x18fa296c52d1a3d)) (q (w 0x9b44f386651d52 0x14b427d49e78c9e 0x33c227dc65b004e 0x21dc2a3452d8ae2) (w 0x21de11982b68a8f 0x106468fd0d50cc9 0x16e427c84a50d52 0x193468f44f98bde))) (q (q (w 0x15bc7c48bf29a3f 0xfc432289590d2e 0x1a0c68f8c4b197a 0x17bc66984f90cf6) (w 0x253c4a98863038e 0x1af402c84fb129a 0x13e62da85bd0b72 0x13ee43380ff1209)) (q (w 0x2fce5108b0d06f5 0x5dc0b880550325 0x21741a5892480ab 0x25340a3891682e3) (w 0x2e4c79a41779142 0x9b407d4cd39e66 0x1174228863a81f7 0x14004809e88a3)))) (q (q (q (w 0x13ce27988fa88bb 0x1232690cd1f1979 0x237c7a64d3d882e 0x1a4c14c8c249a7f) (w 0x350619e8d0a984b 0x24ac431838720b5 0x354e4808177122e 0x1502205c0ff0815)) (q (w 0x8bc8108c670c6a 0x319e3c390d88a83 0x2a7c43e8395124d 0x356e34e8e92953f) (w 0x6326a9cd5312b1 0x408c4a6405580aa 0x158c25a85669ac3 0x26f61c389bc896b))) (q (q (w 0x1f923cdc79b0fcd 0xd9432147978f2e 0x288c1b743658c76 0x18ee24b82cd0a96) (w 0x1f961908a4109d5 0x17ac33a82c50241 0xe1c166898c9483 0x198a6b3c36d06de)) (q (w 0x3bec4c64d6b8c6e 0x134c4c88d589af3 0x39c0c480489323 0x17bc611836481cf) (w 0x1a6461584ec9ab3 0x36c10586808d33 0x10dc28085611b76 0x13e422784ab1802))))))) (q (q (q (q (q (q (w 0x172c23c8f709803 0x9fc5554c2b8b8e 0x36261b58369009a 0x365e429834b115d) (w 0x229c25d839b1d31 0x15544e98e1a9b57 0xa741cb839921b6 0x274c6cd4dc986c6)) (q (w 0x16124e9c363053a 0x274c7f34585888a 0x3b746d58dc908b6 0x42fc5b58ac093a7) (w 0x122c5564ac18b46 0x116c5cc4b6b9902 0x15526d5c89d10ea 0x188c53989911d1e))) (q (q (w 0x2d0a6e4c8ab1866 0x37244c8c6231322 0x36aa6e4c8ab1462 0x1e4444e88530696) (w 0x22741ca8783104e 0x22bc45888750312 0x28c42b48dc91852 0x2cca6d5c8ab1b26)) (q (w 0x41d2511cd651446 0x125c67a4dc9859a 0x374466880489ba3 0x26444578ae710a6) (w 0x36ac44c8059115a 0x22ac5188b4d114a 0x22741c3889a9157 0x17e62fc87929323)))) (q (q (q (w 0x16342cf859b197a 0x4dc7a3887c8b37 0x20c24b85469b57 0x151e48b88391246) (w 0x36ae7998dab1235 0x66a01ec03d00a5 0x2fc7de40539792 0x425416289dd1052)) (q (w 0x27141e68bd104fe 0x25c444783850bda 0x1c0c82281711306 0x1e1c3a18a250e92) (w 0x36ac0738b830e82 0xd0c19d833308b6 0x27725e4c34b068e 0x35a405f89fb12fe))) (q (q (w 0xb14414832b024a 0xf345e8827f212a 0x1c0c1c285ed138a 0x1e1c3a18a250e92) (w 0x4960738b830e82 0x248c2f6cd5f14d5 0x22324fdc59b148a 0x29144fd81250bda)) (q (w 0xcec22d8dab0b36 0x16cc5e483470686 0x49619985b70b6a 0x166c52285ed1219) (w 0xedc26686f68687 0x30943498a6b138a 0x494443896f070a 0xcec5e4834313f6))))) (q (q (q (q (w 0x1d242cd87030666 0x36ac2da80e71706 0x4962db845b0b66 0x2d4c44781871249) (w 0x2a8437f86930d06 0x166c09283cb06fe 0x1d043c387451342 0x36ac2da80e71706)) (q (w 0x4962db845b0b66 0x142423490cd12ad 0x351c786854b09d6 0x2a744824187892e) (w 0x196c199833b004e 0x4940c3894d07ea 0x291c3a18a8b0202 0x2e0c3a087870e8a))) (q (q (w 0x16cc6d585b501ce 0x61a092c5b708b6 0x291c3a18a8b0202 0x16d40738b830e8a) (w 0x24dc2f78d208687 0x36ac092892f0686 0x4962db845b0b66 0x9c1a3c9e70899)) (q (w 0x166c09288630cb6 0x23c83c41258b66 0x16cc1a343f580f6 0x145c36d43478b36) (w 0x196c1a38896889b 0x4962db81251142 0x192c73a8c830bf9 0x16cc2cd80591952)))) (q (q (q (w 0x1e4a1a3c1250b6e 0x29143258c4d16ba 0x97c33345ed8b36 0x42941a089568d27) (w 0x240481a886307d2 0x39c441891712aa 0xd1c09281890b6a 0x314459946db8bda)) (q (w 0x28543a18a251e46 0x3c3448746f78e8a 0x291c0c486f7120a 0x189c64349c58e8a) (w 0xd042f38f5107e6 0x2714486898b0a2e 0x6ec7a78745142a 0x11ac0d045e78312))) (q (q (w 0x27142e78a570a96 0x2234447887b092e 0x179e0c485e7110e 0x1bdc62c8ae91775) (w 0x1c0c2f3885b10de 0x17b41a38dab01ce 0x16dc0c48f790b66 0x4941f486db0b6a)) (q (w 0x2f6423588da8bcf 0x23ec24b81bb1a9a 0x246c491887d077a 0x39c1f485e710ba) (w 0xd1c6d581890b6a 0x1b6c2d985ed0b6e 0x6ec1a1446b824a 0x217448d892310fa)))))) (q (q (q (q (q (w 0x17b42d983471b56 0x1b842fe45e78b6e 0x10ac2848d7519b6 0x2a2c523854b09ce) (w 0x322c24b87430e8a 0x216c486890510f6 0x2ccc58e8dce938b 0x3eda4fdc7ff144a)) (q (w 0x27ec13583ab075e 0x23c70943af8e86 0x29ae6d581a100f6 0x25c432986a30bf9) (w 0xdfc1a087010dfe 0x219c4b78b331e46 0x39c2cd89c5075e 0x289423585ed1b56))) (q (q (w 0x29ac3a28a150e86 0x16d40c48f790db6 0x16dc2d98125068e 0x10ac66d8920875f) (w 0x249428488db0dc2 0x6ec7868d47092e 0x246c491887d11f6 0x1d1452383af10ba)) (q (w 0xd1c073859b14d6 0x3de423585b30bda 0x16d42db81250312 0x1dc419043af8db6) (w 0x262a329c2cd13f6 0x3f6c521834107d2 0x36ac2cd865310de 0x39c2f685b3068e)))) (q (q (q (w 0x16dc09281891ef2 0x179c1d782290b6a 0x25bc52a8f4e8ca7 0x16cc329888710ce) (w 0x6247bc85ed068e 0x8a42da85b7024a 0x3de44e285e7075e 0xd1c6d585ed08d6)) (q (w 0x166c2d981250312 0x4962db85b501ce 0x39d469085411f6d 0xd1e4aa865b004e) (w 0x39d4690854112d9 0x253432d83af804e 0x39c2d98347030e 0x291c3a18a8b0b6a))) (q (q (w 0x4942cd8bf90e8a 0x24140c3890c868f 0x16d407385b3068e 0x1d1452387431516) (w 0x196c5fc83ae830f 0x61c0bb8147120a 0x16cc09285b70b36 0x1bfc189818c830f)) (q (w 0x2abc7e7896d0766 0x9c421807b03e2 0x71422f9083033e 0x51c4828189125e) (w 0x166c2d9813302ee 0x4942db85b501ce 0x63478988fc868f 0xc3c18983d300aa))))) (q (q (q (q (w 0x1a421d7c3b30dfe 0x337c1d78e070312 0x2abc01343af948a 0x346c03d88fd0c82) (w 0x6840dc8bf9075e 0x61c1a38f150336 0x39c2cd85b30e06 0x61e09285b70b6a)) (q (w 0xcb402a80db0319 0xecc37f830f0626 0x1565228f2919be 0x1547e78fd50525) (w 0x23c4158027155e 0x6840dc81c900f6 0x217c43381471332 0x11a427540558312))) (q (q (w 0x2a2c523854b031b 0x125c02a87430e8a 0x219c42d886f028e 0x166c381818710c6) (w 0x39c2d981250b6e 0x290469040558b6a 0x218c401865b004e 0xc4e2348d48830f)) (q (w 0x1c1c3e585870986 0x152c823842d085e 0x125c0c387bd0f8e 0x2154430886f028e) (w 0x404084886310ce 0x15407b8f79021e 0x5e42db85c10dce 0x16d407385b3024a)))) (q (q (q (w 0x225c2a085fc80ab 0x196c73a8d2117f2 0x16cc02a88991142 0x15609285b70b36) (w 0x3482084c7031381 0x16cc58f869b0bf2 0x15602a81878b36 0x7140e18ae91075)) (q (w 0x3c8c4fd8770868f 0xebe433886f028e 0x51c2378a5712e1 0x10b61668a511aae) (w 0x51c3258b6d20b5 0xd1c216896f126e 0xd0a1a3c59b0b66 0x24ac0bb8955038a))) (q (q (w 0x166c1d78347129a 0x39c63281871692 0x16dc2d980550b6a 0x22bc1dc8dd08687) (w 0xd0c4528853115a 0x39c02a859b0b66 0x1560c385b70b6a 0x1540c3c3b11f41)) (q (w 0xcec4974055824a 0x166c135434390ce 0xd1e29890c684d7 0x291413586f51ff2) (w 0x166c58f80550b36 0x3fe4325834680ab 0x9a135c59b148a 0x16cc381865b1a0e)))))))) (q (q (q (q (q (q (q (w 0x166c0928d5b122e 0x5c46638d471246 0x71413583bd124a 0x2174073859b1226) (w 0x3d2c2d9891b1136 0x61c2db85b500aa 0x7244214055824a 0x3f5c4824125925e)) (q (w 0x3cac636837682e3 0xd8c5228fb319be 0x16dc3258b2f055e 0x9ae02a859b0b66) (w 0x24bc4b889bb10cd 0x23c443d434792b6 0x19e45f943af9b52 0x3444135442d86ee))) (q (q (w 0x22ba02ac59b00aa 0x62443f426b9dd6 0x117e1a0834b10f6 0x42a211ac2351255) (w 0x118c4d9446b861e 0x1f443a28a4709d2 0x39f431e45878e82 0x4d456d459b8cc6)) (q (w 0x24940c48939070a 0x4d40cd80f7111e 0x21c22f3c88f124a 0x4d42f3890f1a6e) (w 0x255a2f3c88f124a 0x3ffc2f38027011e 0x35922f3c88f124a 0x17b624b8d47151a)))) (q (q (q (w 0x305222fc45f10a1 0xd6472445f98cd6 0x5cc47684e68c83 0x19dc68f4653949a) (w 0x21a40ec885e8cf3 0x744444469b90a2 0x1b6e2af8c7a83a3 0x1b8603d8f071225)) (q (w 0x1ddc4f48999063e 0x349c49d46f58e96 0x3e9c36884730f97 0x1bd43ed88170b96) (w 0x1be482289390a42 0x217c47e80ff0b82 0x6402380008deb 0x66c061831f1e46))) (q (q (w 0x1d2c39a877713d2 0x1a146f486cf102e 0x172c23989f71276 0x1be429088bf1252) (w 0x1b8244bc0ff0b82 0x1ddc4f4831f1e46 0x225a370c0ff0e96 0x1f6c40b86d10c3a)) (q (w 0x24e429086f50dc2 0x1b8642f904511fa 0x2b9436886850f95 0x1bd62398521102e) (w 0x21c3e5c40f0991 0x4c4097831f0032 0x1cd43bb89e90336 0x171c22086f50e96))))) (q (q (q (q (w 0x22fc49489330b96 0x3fc2e086f90a42 0x27a4155831e810f 0x21c3ed874b0eee) (w 0x217c07f86e1004e 0x21e82288fd1272 0x1c12370c6bb1c29 0x20ea37ac6bd09f2)) (q (w 0x411a37cd063211a 0x373a44bc4970b9e 0x3a6c1f848db8d0a 0x3d244fb48ed89e2) (w 0x16ec7ab8bc692b7 0x51c2a549b382aa 0x43824e0c4971377 0x2f5c4bc49c58f22))) (q (q (w 0x3c0c45749f7915a 0x25944c5897110e2 0x21c40e288ae93f7 0x342c4c98998948b) (w 0x22c438a8b8294ab 0x15047dc4a6b90e6 0x37c143427d84fa 0x1afc5a58f9501c6)) (q (w 0x1b0c638428785ca 0x8ec13482b08a83 0x35f46db81968477 0x2a863418c1c951b) (w 0x1efc52687911b59 0x138c5628af8955f 0x2142271cb290f0e 0x342a22fc45f16aa)))) (q (q (q (w 0x3bcc6564ae9941e 0xeb40064b1d95fe 0x16dc0d94b4b8752 0x144c3034b6d83ce) (w 0x2f260f58f7a978f 0x38ba5e8c2db1f29 0x7946444bf38b7a 0x16f408f81b5036e)) (q (w 0x30960f28bf2982b 0x1ff203fc03500fd 0x1f43fd47fd8a42 0x35da03ec19f0336) (w 0x2daa626c5691cea 0x291449c4b6b83e2 0x2d845f987ce948b 0x1b444c54c65999a))) (q (q (w 0x2e6483980e898e3 0x24348228517020a 0x2b4c5658cc91316 0xf0c4bf894511aa) (w 0x26342c085830e0a 0x8b2074c88d0b6e 0x1d6418f84e90042 0x1e1c3a68173149a)) (q (w 0x2e6c0828b990d1a 0x262c48690450a2e 0x1c145658cc915a6 0x21bc012897f11aa) (w 0x263414e8937072a 0x32260b087ce8b07 0x26e04e809b0f9d 0x262a645ca0d1f4d)))))) (q (q (q (q (q (w 0x2e2c2984cad8682 0x18dc64145318bc6 0x336e51785ca998f 0x1d9418f83f3190d) (w 0x1882643c1050682 0x8ac20483fb0f2e 0x2e343b2831f0ffa 0x1cd428881050682)) (q (w 0x1f4452687db0eee 0x2d321fdc56f065e 0x16cc18c858b15a2 0x1026288898a8633) (w 0x34744b1458b95a6 0xd2c29090868f2f 0x423c2f24ad183be 0x34467f2890c99bf))) (q (q (w 0x246be861b156d 0x272a30dc3c704ea 0x35f2017c02f0052 0xbc3e78dbb01b6) (w 0x186e30d802f878e 0x272c68ec60d0e09 0xbc30d805b161a 0x2b74486402f878e)) (q (w 0x347e1a0831e8c37 0x5cc55887872035 0xc7c51f8afd05e6 0x8f4119890d1baa) (w 0xf1c4c088d50452 0x322c3ba4a3f8696 0x77c63d831f131a 0x21bc5178f9b020a)))) (q (q (q (w 0x8cc4868d2b15ba 0xf1c4c08623047a 0x8a449b89790e06 0x4146aa890c9917) (w 0x2eb436f4d2781ee 0x34de38182771c32 0x39b26afc87912c5 0x289c7ff4d1d9a3a)) (q (w 0x1d2458a4a279f9a 0x8f41b6890d0f02 0xf1c15a82b704ca 0x22344568135071e) (w 0x1fca58ac923131a 0x1b413386490ec2 0x5fc3788283008a 0x1c143068f728ec3))) (q (q (w 0x25e40fa85b3013e 0x26341e38d790afe 0x1fca6b2c02b111a 0x112403786490e4a) (w 0x1bc43b08283008a 0x1cec14e8d6502fe 0xdb413282b114c2 0xe3c09a8743144a)) (q (w 0x6e403d8fff131a 0x1161e3888d115a 0x99c0538041013d 0x9fc1e3829d0586) (w 0x9343a7875d0ece 0xf341e5827f05ea 0xac40158045126e 0x28943c3836d04ca))))) (q (q (q (q (w 0x3ffc51387430e82 0x22b409a8b1500f6 0x6e41e3897f11aa 0x2634491888d071e) (w 0x2f34656831e808b 0x306c3ed86450eee 0x24da037c98d0b92 0x1f4c1e685c91db2)) (q (w 0x23e2161c1b90f12 0x13142908ccf0422 0x1bbc378847908ea 0x1f4440e85c91bd2) (w 0x94c49b42118afe 0x2bd440881e91316 0x1484165425388e6 0x2f344c542cb8682))) (q (q (w 0x17243ea89a10596 0x6e4378864504a6 0x94e44689790afe 0x11cc2908ba11315) (w 0x209450685c91bd2 0xadc11e890d04a6 0x25e42bf81b9078e 0x22341c7886f111a)) (q (w 0x187c29184148597 0x2bc237806d199e 0x160c15f8037015a 0x1e3439383c7128a) (w 0x24dc437834b1732 0xe40574037931a 0x191c03f813d0272 0xdc15e90bb00d6)))) (q (q (q (w 0x1de453087270de2 0x1e1c3c4878d0d16 0x23541a58b991592 0x248c1c7897f128a) (w 0xde49b886f131a 0x298437786832161 0x160a01cc9810586 0x24dc1e382bd057e)) (q (w 0xdc01c898a80db 0x7ac425806d0372 0xe3c02285b703da 0x22344aa898d1246) (w 0xe628b8534806f 0x2ac4b1890d08de 0x1ac2e98cc91316 0x21bc01b80e91596))) (q (q (w 0x1e343938787149a 0x7ac425806d079a 0x7b449b81b90b6e 0x248c446838f008a) (w 0x1e5a01bc955131a 0x299428487b10ba6 0x15a42c085750bc2 0x22344c6897f128a)) (q (w 0x32844de406b8b6e 0x11ec23b846300d6 0x1e1c526803708e6 0x24dc425806d079a) (w 0x6e42db81ed03d6 0x248c1c7804512aa 0x21ba01bc88d131a 0x1ae0c4890d04a6))))))) (q (q (q (q (q (q (w 0xd2419e89dd1b11 0xf1c14e897f0d1a 0x28ac1e58597057a 0x2984377806b126e) (w 0x1f6c3e987910e36 0x212c57a80bf0b92 0xb2c2bf80990136 0xe3c022803712f2)) (q (w 0x6e449183c7111a 0x420c4aa4037931a 0x32c56f404581fe 0xdb41b590bb04ce) (w 0x86c79083b680d7 0x1b60c083c7043a 0x7da056c3a102d9 0x6040b5823f1cd2))) (q (q (w 0xce468940af878e 0xf346c782890892 0x1e1c0bf86f121b2 0x1d0c3a0873b14c2) (w 0x1ec11e819d121a 0x2bc6bc8b190562 0x4cc0dc88d5115a 0x24dc0c0888d06fe)) (q (w 0x2b44c683c704ee 0x8fc3e7406d80da 0x68c0b081650572 0x1b61e3827700da) (w 0x1ba2057c7ef163d 0x7cc4bc8ae50a42 0x42041ea898b10de 0x22340c483d1121a)))) (q (q (q (w 0xdfc1c3838f126e 0x28944d087d106da 0x26043a187450e82 0x147c7d740bf878e) (w 0x1e1c2e585c91b2a 0xdb43c08779141a 0xe1c57a82bd057e 0x24dc43789791b22)) (q (w 0x235401b81e503ce 0x1b9c1b1897f128a 0x15ec17e40e99096 0xf2c37685110a1e) (w 0x20742e585c91976 0x1e043bc8a0d0f0e 0x5ae4a2838706da 0xdb43d28d3b0f01))) (q (q (w 0x32c41eb837f2102 0x2fcc4b1816b126e 0x25e457a8c1b111a 0x264074809b1302) (w 0x2fc0ce88ad078e 0x33e415b40bf80f6 0x95c67d872d0a4a 0x1bc47db83bf0ad2)) (q (w 0x1b9c4c086450c9e 0x7b41eb83d516b6 0x187463840e9878e 0xccc0748663179a) (w 0x29b2074c1ed07ae 0x22b4609896315a6 0x624486836301d2 0x1df44d087810e92))))) (q (q (q (q (w 0x3a61b68779103a 0xd7a0b5c1f3006d 0x2d0c37886451906 0x62437389810ad2) (w 0x22b20b6c3d716b6 0x14942db89631826 0x3a4284816d0bc6 0x1e043bc8749103a)) (q (w 0x624486898106da 0x3a61b186e702d6 0x5ac074837f07a9 0x186a074c6e706c6) (w 0x1e1c1e58333153a 0x5b61c3836d0ef2 0x3a61e380e9126e 0x212a0b6c16d078d))) (q (q (w 0x7940f788ad0f86 0x174c3d24181806e 0x15bc4b785bb1596 0x1f0c2e585c9115a) (w 0x25544bc884b15ea 0xadc32280be83ef 0x31d45a582571906 0xf5c1ea80e91302)) (q (w 0xa6421d40bf878e 0x2fc44683bf0afe 0x7dc0498ced0f9e 0x28340c083d516b6) (w 0xf1c1b687810e92 0x3a44bc86e706c6 0x2fe4aa816d126e 0x144c0c0cd5f12dd)))) (q (q (q (w 0x22b4437840b0fbe 0x62448689551962 0x223418b8af51096 0x24dc05f837f071e) (w 0x2fe074897902da 0x2f3454e8d871315 0x5b619983c70c96 0xf2a0fbcfd90b91)) (q (w 0xabc7db416d82da 0x63c4f083ab04a7 0xfa43258793093e 0x1de43c3816d126e) (w 0x5b605f898d06da 0xa263c9849f1e91 0x26340b6837f1302 0x3c6448640bf817e))) (q (q (w 0x5b619983c715ba 0x65a161ceef13ed 0x248a165cd7d060a 0x4dc0a3888d098e) (w 0x166a17ac3c71302 0xf1c17ec26d0c9e 0x9dc6cd82f48673 0xf1c0a38923032e)) (q (w 0xc147db42f58266 0xf1c13b8d7d1b36 0x24dc20485868817 0xea408888f116fe) (w 0x8f47db890d0616 0xf1c1588d9b07ea 0x34ea204c0b30e06 0xf2c0cf878f08ce)))))) (q (q (q (q (q (w 0x444288833d0b0e 0x2dfc49b890d1316 0xf1c18583a9153a 0x189c773441586fe) (w 0x3edc224c6170877 0x4d44468409082a 0x1c0c1e3840b1246 0x16e44b183390266)) (q (w 0x25542d989790166 0x366a204c2f512de 0x24da205c6170876 0xccc1e88a9d1a22) (w 0x172c3ea89a10da2 0x11cc30e898b0a22 0xf1c3328663179a 0x10642c98ee0882b))) (q (q (w 0x39743e78bcb0c4a 0x260413c86370c6a 0x10ee2dc8703078e 0xccc56e83d1126d) (w 0x23c43a28a15063e 0x8a411e890d0222 0x105421d82b107ea 0x3b744918135111a)) (q (w 0x25e44b180b30812 0x25bc2d985b912aa 0xbd609983c705ea 0x28ba0cbc39f032d) (w 0x118c5eb43f58b82 0x3bbc1fa8a4b0813 0xfd6059895505ea 0x192c1578e751f71)))) (q (q (q (w 0x11b42b4856f131a 0xfd44b185b912de 0xce417a89810166 0x3a449140b392aa) (w 0x3a61e3826504ee 0xf441eb8ee302d5 0xb14199816d126e 0x8f448683211486)) (q (w 0x285407482b10452 0xbd44c0819b0e8a 0xf1c2058055131a 0x25e42da89631dde) (w 0x2d6c39c416b8166 0x102c2fe816b0372 0x2cc4bc85b30b6a 0xb0a059c3c70672))) (q (q (w 0x188c309416b832a 0x16f4848416d9742 0xb0e05988ad0b6e 0xc7c5418add126d) (w 0x2584114890d111a 0xfcc234861913d6 0x248c4378d271746 0x25bc38186231a6e)) (q (w 0x287c3ed877712c6 0x102c7db85cb0fa2 0x255423e85bb0586 0x22b42de85b712f2) (w 0xbd619c83c70166 0x31cc1fac3030241 0x8f43e68b591bb2 0x1c0c1e38c87121a))))) (q (q (q (q (w 0x16dc4bc85bd12c6 0x24da20ac0b3115a 0xd041a5890d0312 0x21bc20a861d0da2) (w 0x102c7db82f51316 0x1f543bb8a4d1342 0xb0c2e587db0fa2 0x255423e85bd078e)) (q (w 0x2cc45685b712f2 0x16dc4bc909b0672 0x3eda161c0b3115a 0x93c5ad8d6f04ae) (w 0x22b404c82b703d2 0xf1c161884b0166 0x4147888a3e85eb 0x8f4645890d1316))) (q (q (w 0xadc17a893703be 0x16ec4b7895510de 0x16dc4bc85bd12c6 0x22b4161884b0132) (w 0x258a059c3c70166 0x2cc0f18a2f18ca 0x148457987048587 0x1704059886f145e)) (q (w 0xce635a858a85eb 0xf1c86c8d0b1245 0x1c1220ac0b3004a 0xcf420a443b8166) (w 0x11ee66d896288ef 0x143e38286091a59 0xd0457e87fd0301 0x9430e86231316)))) (q (q (q (w 0x6064c682290166 0xc7c49b80f715b1 0x943c887771a16 0xb0c57a451f8166) (w 0x2cc01285c70b92 0x1e9c4b142c38b82 0x15843e7848f095a 0x15a42b7896f02ba)) (q (w 0x2cc3df87db0586 0x1ad45bf42c390de 0xccc1a0898b0a6b 0x143c4c682c30a3e) (w 0xb0e43780b30452 0x97c33186350c2d 0x32c45f983d71696 0xbd42e5451f83ca))) (q (q (w 0x2cc012878f141a 0x16061bf828885eb 0xbd420a83cb131a 0x2bd428f89370676) (w 0x17415b87cf0132 0xf1c4c082c30562 0xb0e43780b3004a 0x11ea17ac0b31991)) (q (w 0x1f3c04c811915ea 0xc7c114805d056e 0x1e3c07b8173141a 0xcec40c900b0f0e) (w 0x2cc01283c70786 0xb0c446886f0b82 0x232a20ac2f5121a 0x2b4c08285af0866))))))))) (q (q (q (q (q (q (q (q (w 0x2b2c3828a030f4a 0x26405f813f12de 0xf1c15882b704ca 0x21bc2e080b3004a) (w 0xbd448682c3111a 0x60462f88f488f7 0x11ec119850f006e 0xf1c1618415126e)) (q (w 0x24341b1886f0166 0x398c719418185ea 0x60605983c70302 0x2efc035873f009d) (w 0x1de450f81030fb6 0x84460d806f0b92 0x22344b78d79071e 0x2bd40a78163131a))) (q (q (w 0x32cc114850f1096 0x2fc13282b11ed2 0xbd448681810266 0xf1c14e894511aa) (w 0x255443780b3004a 0x3b8c263900a809f 0x26404e8d9b05ee 0xbc76e8b1904ee)) (q (w 0xf1c4c0804f1246 0x1d4a027c5c10166 0x118c22084bf0ea2 0x139c2e5832f080e) (w 0x1d0452387d109d2 0xa744bf89450e8a 0x2b4c0598025078e 0x1be6b585ae80d7)))) (q (q (q (w 0x1824491814712de 0x1ec15b82b51632 0x4440358c13033e 0xce4569898b121a) (w 0x941e386b50d86 0x10ec02788ad0166 0x5ac2318bd880d7 0x1b0c19c8ad3121a)) (q (w 0x22b42e080b3004a 0x25540358133009e 0x2cc501404f8876 0x8fc734406b92c6) (w 0x60676e83c682d7 0x29f40da809d1911 0x4cc0368c13115a 0x2cc0178025078e))) (q (q (w 0x1b668e82b0805f 0x1d040178d991f6e 0x263449b84770f0e 0x24340c080ad1e72) (w 0x2b2c6648d9b1316 0x1ac1e380b304ee 0x2cb40f38e04805f 0x199c37282e90c86)) (q (w 0x1fe403d850f0c1a 0x1ac4c082b50562 0x1e1c3a08705005e 0x2b2c4c5833d0796) (w 0x24340278979078e 0x24dc1bf80b3004a 0xdc5518e74815b 0x13c4bc898103ce))))) (q (q (q (q (w 0xd42098e448303 0x145c5c681310da2 0x6c407b831f10de 0x42f463d8b70806b) (w 0x68c04d814f05d2 0x25e405983c71302 0x270c81e41a3809e 0x68c15c823f0c1a)) (q (w 0x2b40998c13115a 0x1d04382802f00d6 0x262c19e83cb0f0e 0x9448683c71596) (w 0x2b649b837f0166 0x6cc0c0c181076d 0x9b4027897916da 0x99405f8133078e))) (q (q (w 0x68e49180b3004a 0x20c70281f11095 0x4d44b78955111a 0x68c45686e5028e) (w 0x1e1c3a0806b1302 0x2b2c4c5833d0796 0xdfc486804f12f2 0x99405f8133126e)) (q (w 0x248c0598025015a 0x79c0c041a3805e 0x212c01a804f12f2 0x68c03d86e50132) (w 0x99413680bf0266 0x5cc4d08731015a 0xf2c3c3878b0e82 0xa74565898b067a)))) (q (q (q (w 0x1ac0598025078e 0x24dc1bf802f1246 0xd60598cc9121a 0xf5c056c4491c35) (w 0x41ec0f983a91f6e 0x13c4bc806b09c2 0xefa05fc3c7006a 0x60605f802f04a6)) (q (w 0x68e1d5803716b5 0x604036c26d00d9 0x2cc01a80bf0346 0x18f201ac02f078e) (w 0x35e205fc6630c0a 0x1bc404d80f7150e 0x5cc53086e5063e 0xf2c3c387890e82))) (q (q (w 0x243405f864515ba 0xad4114823d00f6 0x1ac05980250562 0x2234491898d071e) (w 0xa2401b83d5126e 0xf1c01a802f1302 0x2d344ca8a1280d7 0x4cc09f896f138e)) (q (w 0x263401b806b01d2 0x2cc01289810512 0xbc491804f12f2 0x364a01bc88d006a) (w 0x26e4ca806b9426 0x135c24582fd00ed 0x2fa42f285e307d6 0xf1c05989810136)))))) (q (q (q (q (q (w 0xdc01a804f12f2 0xf2c4c9804481d3 0x262c664834b121a 0xa244c683871596) (w 0x7cc456884b126e 0x21bc07481e703e2 0xbc4918035006e 0x25e405980251302)) (q (w 0x1ed425e4025809e 0xd613b8a34805f 0x24bc60281470775 0x12ec4db832e806f) (w 0x159c2b485b31262 0x3c9431c89390aca 0x3dc78c86c31c22 0x8f44da892d04da))) (q (q (w 0x227446080db01be 0x48451a82791c5a 0x3c947c040458312 0x8f428b89391596) (w 0xda027c189125a 0x1b0c022804f1522 0x3dc78c80351226 0x37c11e89b504da)) (q (w 0x230442f8e2d113a 0x6240908a3504f2 0x398c11e82b700f6 0x9f466440378242) (w 0x9b44098b950c6a 0x2a74158805d0606 0x8f449a8035006e 0x21fa01bc18911ca)))) (q (q (q (w 0x2da40cd4045827e 0x21440f983d6809f 0x3a60f988508167 0x14e20c0c65b10b1) (w 0x68e325841f16de 0xb343bb871b0a35 0x94e7d288588423 0x6d406d8e6310ad)) (q (w 0x94c6ef8f7b0132 0x197c2ef8c4a836b 0x9f47738c3084fb 0x2ee12c80bb04fb) (w 0x12247b482b7188a 0x218c32d80270132 0x6d438185bb0b7a 0x14247cd8650836b))) (q (q (w 0xb0e370802484b3 0xba60a8814f040d 0x299217ac14f10ad 0x1a6a17bc56b0ada) (w 0x21a474583c3036a 0x36c20dac1b92062 0xda219cc153074e 0xa7e1668dd3053e)) (q (w 0x3ca21ddcdbd0049 0xf1e0b788df12be 0x255a20accab106d 0x2fba21dc84d0106) (w 0x192c87444498312 0xf4412b825f13a2 0x2bec1e84477873a 0x11241ce8477069e))))) (q (q (q (q (w 0x145c4b8434f87d2 0x13a4275849710ce 0x21a40828ed6873b 0x15423f8b708893) (w 0xa405044778b1a 0x6245a08f6b024e 0x11fe631802488f7 0x109a25ec5ff1fa5)) (q (w 0x62413944279cc2 0x143e340802489af 0x278228dc6f70335 0x9228fc6650842) (w 0x122c33345399a8a 0x4fc1c78a228acb 0xe24164836a8acf 0xe263d080248593))) (q (q (w 0x6822c1c48b19bd 0x4440a38ff30cc2 0x140c38184fe8b17 0x140e6688f3e89ff) (w 0x19a22cbc16714d1 0x279462e8ea90c0a 0xdec14c82b11576 0x1e4a2d7ced50b37)) (q (w 0x1e8a2efca7f1d52 0x15d417986f10516 0x9342ef898f0782 0x29843c3815b079a) (w 0x279c1bf87430e82 0x3c7476e819d12e2 0x24e431882b500f6 0x29c14e88d91306)))) (q (q (q (w 0x4cc457888f04ee 0x3b747908f2c8bbf 0x366c2d745df8bbe 0x27a2d7c2771b32) (w 0xac4015860d17ce 0x36641bd8ed51662 0x16be79082770b5e 0x18c44b28a5311e1)) (q (w 0x243c17788af1b6a 0xac11e80991b76 0xac454285af0452 0xe8c2cd855b00be) (w 0x3b547968abb0532 0xb146cc837b130a 0x2c6403d827706fa 0x1f72177c2771b36))) (q (q (w 0x41ac2ef437b813a 0xbbc1bd805b012e 0x16c22e8cb280b7 0x16e177837b04ee) (w 0x36645d680e309bd 0x18c553409781de 0x273c3228c9a80c7 0xdc4898c4b11fa)) (q (w 0x24d432d80630bde 0x15d449584f9125a 0x15449d85b3125e 0x2b8447840ef913a) (w 0x1f6c3e8874b149a 0x3eec814437b8222 0x24ac1bd85c70b96 0x24c449688fd1eea))))))) (q (q (q (q (q (q (w 0x427c01b455b89f2 0x3bc2adc55b0b37 0x3be43f889d08b6 0x156e22d855b1139) (w 0x17bc617841911e5 0x24d427c80631226 0x15449d85b3125e 0x3bc1f283eb0ab6)) (q (w 0x35f4013406390fe 0x2534150891681df 0x39722adc65b12b2 0x3dfc10c45af8bde) (w 0x1c0c2f78d0705c2 0x16cc7578e2a8bbf 0x17fc83e8f968bff 0x9c2d785df1766))) (q (q (w 0x16cc02a87030ab6 0x189c80345ff8bde 0x13e416f87030aa6 0x184c0c1461b8bde) (w 0x154c30d90070c27 0x13e438185ff05be 0x1642f785b31d5e 0x217a2ffc06308b6)) (q (w 0x395457f461f836a 0x3d32318c2b7049e 0x3034768463993a6 0x34fc0b783c7038e) (w 0x17040dc8e991e9a 0x17543b684b0878f 0xe8c1cc85fe8963 0x16cc138842d0b6e)))) (q (q (q (w 0x1c0c5f88bcc8733 0xd72216cbfd0baa 0x16d42db870305ae 0x196c6a988a085af) (w 0x97c747840b004e 0x16dc2da842d05ae 0x1542d985d50eda 0x22846e6883e885b)) (q (w 0x9c321caa70cb6 0x95c7478f7914f2 0x17542db85b504be 0x27a323c42d0666) (w 0x8ec15a82b10646 0x228204fc2690b6e 0x196c347864321ba 0xd7416b809f004e))) (q (q (w 0x16dc2da842d0c8e 0x27e19985d50eda 0x220a11dc29107a9 0x218c48089171352) (w 0x18fa16bc8a112b2 0x196c0138631165a 0xf5414c83ad05ae 0x943b68ca50476)) (q (w 0x17542ec80550b66 0x12c404f81890b6e 0x16cc04f8e550bfa 0x16cc2fe409f8bb2) (w 0x27e245809e8477 0x175404f830f1709 0x1b8c32f8bcc813f 0x27e04f87030baa))))) (q (q (q (q (w 0xc2c0c9845700ed 0x41844174193861a 0x76c0e4885285af 0x88c11d41c985ae) (w 0x76e5ae8225043e 0x226210fc4691841 0x214c1828dd11e32 0x21d4078819300ee)) (q (w 0x2b9c24b8e0d0aaa 0x94013840b13ce 0x229444d80590cb6 0x16cc45788b11142) (w 0x17642e885b700aa 0xfac2da80e7013e 0x38c85b405983b6 0x1dc18884df0972))) (q (q (w 0x1de1f5822101e2 0x196c01385b50815 0xb5e4f3823a81e3 0x196c01385b301e2) (w 0xc1620585fc81e3 0x17442d9807701e1 0x16d40ed85d90baa 0x20c10f908881e3)) (q (w 0x21ec41685cf0222 0x87e24b81471c1a 0x10ec08882cd14b1 0x3c410f890f111e) (w 0x16d4073809f004a 0x16cc4f340f180b2 0x17bc83e8c2e843f 0x16d42d980f1061b)))) (q (q (q (w 0xc32078c1db07ce 0x76c1f385b50b66 0xc8e6e888628623 0x24041888025168a) (w 0x27c02a80f112ae 0x221a078c5b501ce 0x9403b82cd14b2 0x279c205830d12da)) (q (w 0x3f2c32d8083004e 0x3c44a68843120a 0x17542e885b50b66 0x1640ed83e70bb2) (w 0x162c2f5814a81e3 0x943a28497059a 0xc3408880830342 0x256442789730e2a))) (q (q (w 0x1542d980f11222 0x76c1f385b501ce 0x6f42a340f180b2 0x1dc6d5887d1e16) (w 0x279c205830d1242 0x246c41c865b004e 0x17442db8927122e 0x16d407385d90baa)) (q (w 0x76c1f385b300aa 0x634844414b80b2 0x1d0c3a28a8b148e 0x116c56d80f718b2) (w 0x102c1c385fd00ee 0x17642ea85d1006e 0x1640a380f10312 0x39c01284970296)))))) (q (q (q (q (q (w 0x16cc0ed89e70b6a 0xc342db865b004e 0x76c1f385b50b66 0x1dc5f18cd2831b) (w 0x8f4205830d12da 0x49404189e7070e 0x9c0c68843125e 0x17542e885b50cb6)) (q (w 0x76c1f385b30bb2 0x52c078818900b2 0xccc03d908a824b 0x63686b822f056e) (w 0x220c03b89e71e61 0x174401284971c1a 0x16d407385d90baa 0x9c0c6809f12ae))) (q (q (w 0x624828892b0542 0x16cc092894d0b6e 0x76c02c814b01e2 0x20a460f832c845f) (w 0x1a7c16d81930cfe 0x8bc2ff821f0bfa 0x24ac1508027031a 0x1c0c092894d20a2)) (q (w 0x17442db85b50b66 0x62402c81db0bb2 0x21ca078c14b01e2 0xc3401284971972) (w 0x256442789730106 0x1542d980f1131e 0xf9c2da80e7013e 0x20b202cc05903b6)))) (q (q (q (w 0x3c24b80771452 0x279c41d80251c7e 0x2d74727830d0816 0x20bc32d8027090a) (w 0x20fc424884f1086 0x16dc02a85b3109a 0x27c2ec85d50ba2 0x1de2da804900b2)) (q (w 0x174404b8cb31b31 0x279c18282770baa 0x1c0c72885b316ba 0x196c01380590b6a) (w 0x1e1c03d8fd0812f 0x437c495815b1632 0x176413b8e4f20a2 0x16d40248059013e))) (q (q (w 0x254c48085b71142 0x3c3443140f1812e 0x1d141868a47004a 0x253404f895711e2) (w 0x240408884850b66 0x300c45085b50092 0x16dc04b80f1004e 0x3c40e1886281e3)) (q (w 0x16dc03b80971142 0x33140348b5280ef 0xb944cf87bf102e 0xd2c83b8069804a) (w 0x24ac43180f18202 0x25644a6894b12ae 0x1542d985b71142 0x62402c809f0b6a))))) (q (q (q (q (w 0x196c01b405980ee 0x122c04b8058813f 0x33bc34f8dec80b3 0xb3419a8d88812f) (w 0x119c5d14125849a 0x144c2c3819f08de 0x2a14012414b8202 0xdc4082886282b7)) (q (w 0x64e2f78698831b 0x76e5a28d611c1d 0x2d1410fd0331c1d 0xa8673788ae845f) (w 0x92186c4ab0049 0x1af401243118d7e 0xdc63598024865b 0x9216dc2db0049))) (q (q (w 0x1a7401242e185c2 0x115e33e8024885b 0x92255c67b0049 0x276401244b18bde) (w 0x129625280248a8f 0x12e2253c4a70049 0x12bc01244b98cd6 0x162e35d8024895f)) (q (w 0x1aaa172c2e50049 0x1a5c01245cf8cd6 0xb9e17380248ba3 0x922eac66b16bd) (w 0x1d5401245d996f2 0x18c667780248bdf 0x92321c66b19c1 0x325c012464798de)))) (q (q (q (w 0x19a668480248cbf 0x9233dc6a90049 0x2ecc012467d96ee 0x1a0661d80248cff) (w 0x92345c66b1685 0x19ac647468d9a0a 0x1a6e3358bc28d2f 0x2f4a34ec8350049)) (q (w 0x19ac671469f8cd6 0x1aae36980248d53 0x3232278c4f10049 0x13b401246b38cd6) (w 0x1aee3358c9089db 0x12da35ecc7d0049 0x382401244b78cd6 0x1ac635880248d7f))) (q (q (w 0x36ca369cc2f0049 0x19ac35646e18cd6 0x1b963358d5c8d5b 0x92374c7ad0049) (w 0x3e5401246f7984e 0x4ee09d80248e4b 0x92396cd810049 0x278c01247399946)) (q (w 0x1d3e80480248e7f 0x63a3a8c66b1fc5 0x37b4012418f8cd6 0x1d563358ca88ea7) (w 0x143226dc66b09b5 0x34cc012450d8cd6 0x1d8633588948ebb 0x36e22afc66b0abd)))))))) (q (q (q (q (q (q (w 0x38401247678cd6 0x16962d2802481c3 0x92227c44f0049 0x19ac5a24797a0ba) (w 0x1eb633590bc8f43 0x923e6d0070049 0xb7c01247cf952a 0x1f76335883285bf)) (q (w 0x923f7c66b151d 0x19ac44547f993a2 0x1bf633586fc8ffb 0x92414cc330049) (w 0x19ac55b482d94e6 0x20d63358d429067 0x12d2424cc370049 0x3ec01244b58cd6))) (q (q (w 0x212e600802481f7 0x9242ccd590049 0x1a64012486f9ab6 0x222e68380248d33) (w 0x92446c66b1acd 0x2f4401244f989f2 0x22b64768024912b 0x27ea37ac6f50049)) (q (w 0x26ac01248d58cd6 0xa1e143802491bf 0x9236dc66b0db5 0x19ac45948e59d72) (w 0x23b65d280249167 0x92224c66b0891 0x16bc012406380c6 0x177e2ef80248b5f)))) (q (q (q (w 0x9230dc61b0049 0xe6401245ff8bfe 0x25e04b80248733 0x76a012c1930049) (w 0x19ac11741938cd6 0x178c03b85e883b7 0xda46f0891c80ef 0x1e1c3c78779141a)) (q (w 0x16a46d38a9f0796 0x39c201903107ca 0x11742e985b7034e 0x16f4282422f84ca) (w 0x16a60f28dde88bb 0x3e6a335c33d2085 0x12b46da48f38c46 0x19c2b148f582c6))) (q (q (w 0x54453d4067886e 0x1e1c0b98f2282a3 0x1bfc32a86a691f3 0x2d52112c2250e02) (w 0x297c6a446559342 0x1a9e2b88511065e 0x3b92486c1df0369 0xbfc5c14923999a)) (q (w 0x24b6720885a85ff 0x411249acd8311f9 0x1614376493783da 0x3d522c2c6850f06) (w 0x226447e816f16e6 0xada4a2c1c703be 0x255611989538132 0x257e7d88513175d))))) (q (q (q (q (w 0x113c2258c7b1095 0x74c483432d865a 0x242c5db8a3110f6 0x23f468d887a8897) (w 0x113e0dc81df03a6 0x20dc44c81590bad 0x168c43d81cf0376 0x216c225844f120e)) (q (w 0x241c0ac90c28897 0x21ec0dd81d31132 0x3d52227c85b1216 0x56485f45d78762) (w 0x23f40ef890700aa 0x175e227885b0bae 0x32041d88ac10dfd 0x71448388fd00aa))) (q (q (w 0x113c2eb8899038e 0x112c0dc890b10b6 0x113e0dc8d1a8897 0x20dc2278d7311f9) (w 0x73c42d444f8896 0x112c41b844f10f6 0x22640dd885a8897 0x175e6bf8906889f)) (q (w 0x241c0dc85b705b9 0x113c43d885b03a6 0x175c43d42dd90f6 0x175c0ac8b628baf) (w 0x242c2458ae28dff 0x6e437f85d70b6e 0x16c42458c529097 0x175c2db82dd0896)))) (q (q (q (w 0xf24b1c1b90dfe 0x258c5a68589090e 0x2d6c4258abd06be 0xb740dc890b07ae) (w 0x21ec49686ff0bae 0x21ec49a887b089e 0x16dc03585e2807b 0x416216ec89900d7)) (q (w 0x17a42d0859d060e 0x70c47e88370916 0xf40dc890b038a 0x6e448582dd10b6) (w 0x1fe216ec159007a 0x2dcc1eb825f04ae 0x23f401e81b907aa 0x216c16e890703be))) (q (q (w 0x9c0308704860f 0x1c5c2b7865b1fc2 0xdfc1998901060e 0x25141ea83d7121e) (w 0x71c47e88371132 0xb7448381df03ba 0xf422589110372 0x242c03542dd90b6)) (q (w 0x17a42448d9280d7 0x1640f8890b02b2 0x5640f88f8a860f 0x31da183c90b060e) (w 0x79c035444b85ba 0xc1c41b406b82b2 0xccc6858910889f 0x168616e87c90d42)))))) (q (q (q (q (w 0x112c1e585811221 0xb7448585a1208a 0x2b2c82245a191fa 0x23f42d088fb21c2) (w 0x56416e8caf1d1a 0x175e4858307106e 0x1a2c4828f051a99 0x1e1c2eb85a30b1e)) (q (w 0x1247bc90830e82 0xb74485885b1406 0xc1c20a883702b2 0x175e03588991202) (w 0x1a2c59b8eff1931 0x56448585691b26 0x175c02a891100b2 0x1134479890e8d43))) (q (q (w 0x1dc0f988fd10b6 0xc1c0ac881d0d42 0x238420580590e06 0x16d402489010cb6) (w 0xb2c47d46a18bae 0x1d043e189d70266 0x279c48285fd0d42 0x175c2d985b50816)) (q (w 0x23841838837082a 0x226416e89010cb6 0x163c2d242cb80d6 0x1e5c39c86908b4b) (w 0x56432d88e1105a 0x1a8616585d79202 0x275c37fc3070829 0x23ec035889905ba)))) (q (q (w 0x4cc3e1844e8e73 0xb74024830d0ac2 0x16cc2c7806b1132 0x1bfc44c430d8596) (w 0xc3427090b500d6 0x226416e8739120a 0x112a186c90100d6 0x1a8418687410f0e)) (q (w 0x564657430d91f6 0x112e16585b50b4a 0x1dc247859d0c61 0x12442d81591972) (w 0xc1c41b84150896 0x242c373830d03e6 0x243c165806b1132 0x30d8d42)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(15,19109620060948193422948365795913383968),(18,16711590002),(19,1425454),(23,1010262439420710375717817466898),(26,12550856879),(27,12281446446),(28,12618117929805699014681),(29,9740205157030922625030),(30,100066027552801),(31,6198826664430912241798),(33,2535548817783202240660741470543901),(34,7084252335878412132379),(36,14362787926),(39,26125345419253054536899987026500122338348176130054),(40,14362001455),(41,27808651527870649867649046),(42,16980386015),(43,8707854109071897878667),(44,15101321425),(45,1116995523670302840),(46,11745411211),(48,1112489175263993910),(49,8228112634874803667008),(51,549711572403950893925779226763),(52,3793263718511453111298992850067481),(53,1013409982388084790),(54,14899601581),(55,38552115114963995452863679091697778710),(59,8302025743846790660240),(62,7890565457472423925014783756255249),(63,673463562802440916150704545799),(64,1004403328727646255),(66,86871082655759),(67,74960485185549673909714975),(73,11745239179),(75,9298276031215621808242),(77,8412728729588336951453),(79,12281569344),(81,95668115996815),(82,842273747780231325),(86,117660160745641),(87,1139544861445939389),(89,1013416031378702360),(90,37783211944481459865616416),(91,85768417165345),(92,63145348291007673556275872826944610333),(93,334874074854029382175731259696736495607950),(95,15839084711),(96,14362001441),(97,708186330525489717430808944659),(104,2028471242300489109506482273075206),(105,916177787583101432530488442964),(106,239478555724302879372056982676053456799775627191435274),(112,1108009763550158962),(114,7870367244415686452791706793541649),(115,14362820694),(116,1013416029835198488),(117,123324084749819053097779250),(119,102816283836462),(120,3793263719720637203357147699863577),(122,56826155070416369027793036),(124,56830298138663674387236916285111795743),(125,981880937645162610),(126,1116994968679555130),(132,1004403334164324502),(138,118477903405421912725274630),(144,100617260753046),(146,52174531559270023069093006316749070382),(147,117659959222411),(149,136905708339384),(157,139104932511858),(164,122407096840672632358789126),(165,29319661214943689786515481),(166,130304678666394),(168,8191142586083542483083),(171,1022419930287661190),(172,14564114486),(173,15839084658),(174,999920078253432971),(181,102816082436231),(182,136905708290262),(183,1121502421430018193),(184,8043618185727237677083),(185,3383607),(186,65894353213230434428870807),(187,981886983951990811),(190,16980058281),(192,11677589528),(193,1704105),(194,9076847545038497456278),(195,139103321989277),(196,1581239),(197,19647258430245742634549270),(198,1004390133312970775),(199,1139547058120007795),(201,41875712444584986988392238206501191712),(203,842272647865933978),(209,139104865689814),(215,37783211944482009621430304),(218,123149664657432),(223,19647221500728248306376718),(228,86871082803233),(229,86871083065377),(232,8264843959344669401113),(234,85771571175457),(235,85771571437601),(237,41875712291080422117005084119009787936),(251,12987647338109561602080),(253,80273610948643),(256,282270278373146871828672757766),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(264,130872676851656352961331255),(265,14905419600110310195234),(266,74962477478983017499279494),(267,95117554827398),(268,99515601338502),(271,5111553493986764110345656603181088),(274,1139531665427103925),(275,2900067),(278,1324083581899038726),(279,103679242248228155429024512808390504640326965854331732585469116466),(280,96218610016391),(282,105563720106017),(284,9076865561633681145991),(285,1013432523785863336),(289,9076816006644751515782),(295,869290946961080462),(297,1425432),(300,609136625290950879959669481559),(304,12953518113),(305,6641602578040792817697),(307,1342097980676988938),(309,1116979574979878942),(313,76171477090079192823103644),(318,4990012569040682357340638165688462),(323,8338910223695779127410),(324,16980410556),(329,6457139636504540332166),(330,710652543034696574494954684448),(333,71636972226331059042861204),(335,6369444173129812637842476311650351),(336,1116979575516766238),(343,2072745),(352,247607352588871974385875222562),(353,13288915058),(356,11585073224685896048666),(357,1013409982253522998),(360,101167352135830),(361,36272091640008663909163026),(362,11289920815357093109778),(363,8302039255745050304680),(364,609135414889351201539526746259),(365,100617462112370),(366,12214255649),(367,8338932741693915963506),(368,99517816004722),(369,8228090131172130373779),(370,102816619585650),(371,100617327632498),(372,770202957992124550),(373,837769598330101906),(374,16979959965),(375,1116995523670392952),(376,623996741613367464854040150130),(378,5866771765802547855384),(379,117269494288334069109948482),(382,1433773),(383,299616249482075199291347124249),(386,981902378591969452),(387,1013409982253768758),(390,8301872602766084382774),(392,16577388658),(393,103367400738063698075705419),(395,106115489833105),(396,1121521666642108576),(401,36574286205931623916617783),(402,1108009766637396103),(404,9113533846159560491159),(406,76472970796835235830571122),(407,12987052816778924843040),(411,123617129618052973334986786),(412,9335052403229385285789),(415,8338932724650076201094),(417,981890277923299383),(419,113648177610738081756774490),(420,11806461178465904492561),(423,16980123835),(425,67102319806644185816260750),(426,1004423123561496710),(434,124258371403944),(440,16712130674),(445,106690950599804599530684447),(452,129757204922482),(460,9039918028641935925362),(462,103372308143959300899389462),(471,708156714351824009264122552334),(476,16980344949),(477,1017933926738837618),(478,1116994968142667834),(483,1121502420691329057),(484,11806479192865622130736),(496,1017924578943811722),(497,14794739153262386675778),(500,16980582593),(502,1139536614840287388),(503,139100301918286),(506,833266548525621398),(509,170161290001524541522641460548089277521937),(514,34760011924706101771714630),(516,240186966904300631986192728086),(517,14362730665),(522,819734300642762767),(524,15906709716),(526,1819479540909793286),(527,16980320457),(528,1933513),(529,136903694753961),(530,1139534963223773358),(531,564568668182795952462836670604),(532,284753715345052498618726211606),(534,139104664068210),(536,12953493683),(538,129756130787467),(541,1116971880478400527),(543,10884029392041627942946),(545,299616552193190517850000261152),(548,6937138747480824028780692069081143),(550,15201053931985456078873),(552,15168282765),(553,1049460222970822801),(555,1108019663919792242),(557,105563720744993),(558,9076770979995400265878),(559,113644782990942621395509276),(565,139102986379445),(566,29319845736435318991872026),(571,1139536065151590560),(573,68009973429076835031007376),(575,1818738),(577,125358554357905),(580,1646737),(586,1841997539315113994),(590,7505328435577908255056601729613842),(591,2072777),(592,12470512453668838203410),(594,118211795902578),(595,120410819158130),(597,1108019663920054386),(599,118211661160562),(600,1859698),(602,67103463626397585247453299),(603,121510196109427),(604,981902380672106611),(605,123158188507169),(606,134702188298408),(611,8412566580757211185309),(612,16617236399593237087901235419493253126),(614,119861331779735),(618,16711860408),(619,9298276011972557537436),(621,837770698042974323),(622,1819518574713471015),(625,3579439765654531617179110517549393493321203744),(630,1121530462801936498),(632,14564368498),(633,9150449853955188408377),(634,1013412731167154318),(635,1589821252104241226),(636,14967038066),(637,981884780364947479),(639,972895731106496662),(641,123698749366295),(646,76472749431400001030037619),(647,1108009767241400434),(650,122408203798455938494070850),(653,477879613958434222971333853206),(655,16980476092),(658,1026944424864309408),(659,1121521666105204940),(660,1026944424662982860),(662,3579078221298600763421),(663,777520042879117319142489129015),(664,616563056637872164008528969873),(666,2039992),(667,136354476007638),(668,1121520566123511922),(669,62476231120297846563851675032787419202),(672,842273746974851219),(675,842271545871089778),(678,15168282794),(681,15168135341),(682,810742502202261534),(685,76170370253843043344187423),(687,1139547059865100403),(690,15571099793),(691,309519769833269771526138683421),(700,123314123386407213708361757),(702,86742604520875811462660118),(704,16980410429),(705,123709957603473),(706,4237311749011185027091816076414821594164592668),(707,710606902247952746125117874198),(709,2023538),(712,86445058993828788485480470),(713,1026942225773822109),(714,8191178614880561422481),(715,8191340753263441207435),(717,1008928924963889216),(720,96722035521982462463270966),(722,1013431426622922866),(724,8191223659673062449291),(725,16980181180),(726,1135030266232520860),(727,122607291654258),(737,15975398314778928013338),(738,12987052816778924777545),(742,117661771554950),(743,1135043461982355571),(744,136905641074802),(745,1761439),(746,76171514222283411542409331),(747,1121520014488125494),(748,74357276834540539056701554),(749,102816283877515),(751,8228229740011262623858),(755,86447346525261846580297759),(758,284754017687192385712879280150),(759,14899667058),(763,206716307021912),(764,9298280544711256645747),(765,135255299637422),(766,119858848432296),(767,8302039241449922592882),(771,29319845736440270149992480),(776,27506309415048039130251290),(777,1108013066850320553),(778,124259780731049),(779,124259176669353),(781,8597209681673869287538),(783,123158187483160),(784,197919140020264),(790,13023919262985399754778),(792,9298276031215756263538),(793,14630469679),(796,8264983614370068307998),(797,284753715308100463677694885914),(800,1121502422638174368),(801,9335169523761758765171),(803,136903694917746),(804,200118431744044),(808,136354474958935),(809,1022573837773095336522956595222),(810,127244054745456930695086105),(812,136903426154641),(814,27112620078),(815,136904298897522),(816,3039519),(820,1139534964968824946),(821,309521584070553915114050027549),(827,15168397517),(828,1851597),(829,15570878578),(830,1108009767979884658),(831,1108009767442727026),(832,1139540462795399282),(835,13872496542212319518776),(837,9298280534815987662963),(838,15839346802),(839,117660294946902),(840,819754099772031030),(841,13960159401),(842,123314123386405015691821122),(843,837770146676269171),(844,136904365744242),(845,67103500542410331765948531),(846,74357940935341041421811826),(847,1013430327044579443),(848,1121520014488477750),(851,299616249703454172813558284317),(852,1139547059932209267),(853,1108009767711449202),(854,9335169523759611019379),(855,990912328639144095),(856,76171477328791963172225138),(857,74355800919345115539062899),(861,6899902034917157068915),(862,4990032377591656442090800385245238),(863,76171477328791963507769458),(869,139103254691984),(873,127557711757426),(874,11843327642267988451354),(877,9335169519363645186163),(880,1139547057784463475),(882,1135044008248418419),(884,14698602610),(890,1761394),(891,1139534962821079154),(892,105562780213279),(894,139100838764659),(899,14351864145614343323654),(900,106394770402113081007939616),(901,14499438098204019736582),(902,14315123789751604543522),(903,14942159955973048975366),(904,15089733908562725388294),(905,1013413282802032797),(906,9298140900131283918875),(907,309521584070576447955929595929),(908,1932097572630560800),(909,3547451),(910,1860111448459337810),(911,3285257),(913,9297861641219789971484),(914,74357276816523389419274354),(915,3481873),(918,13557383282),(920,3449113),(921,3514649),(922,3547417),(923,188022327369750),(925,3416349),(926,4021809071424283148322),(927,73752813929218680276041842),(928,3383583),(932,3514655),(933,3547423),(934,14499591230488700059682),(935,1017936124017287282),(936,9335169523759611011187),(937,16376283250),(938,139101174341747),(939,1139547057583210676),(942,1017933924591100018),(944,9335169518261918613619),(945,3383599),(946,12618009843414642122777),(947,74357129242571347149774963),(948,3186995),(949,8744779129014718185626),(950,136904567415000),(951,2892087),(953,16926990841650492131688462),(955,3547447),(956,3383611),(957,16577380438),(961,14020088512500852293692),(962,80273610948675),(968,3547457),(969,2072784),(970,16980246701),(972,29319808829428677921341469),(973,2957667),(974,14942313105852063088706),(975,15052993570294320398402),(976,1135043453391888462),(977,247603725700719154157431570448),(978,136354475982937),(979,12618009843415447429145),(980,68916963058801972490772634),(981,3383631),(982,1139547060267753587),(983,3481935),(984,3187027),(987,2810177),(989,284755528881373903497283764246),(990,3514711),(992,106115422855322),(995,3514715),(996,16711876792),(997,136128400686889749762659555718424179056646),(998,609135416143869414538539761778),(999,1139547610493419634),(1003,8265010643666361106462),(1004,810742502202245148),(1006,1139547059932266611),(1007,3579064710499651502097),(1010,26297162157928486757777430),(1012,3579060201952221806617),(1014,999917878961684615),(1015,4543799549294396355838402066047008),(1016,222108664299564),(1018,986403780672577695),(1019,8043735295270199910538),(1020,15570616434),(1021,117570471193471488694116358),(1022,6899902026121064046707),(1023,3416435),(1024,3449203),(1027,136901480063142),(1028,8195009592078595277545054084071458),(1029,11585118278274758623261),(1031,117570471175457090184601610),(1032,16712040656),(1033,1026919683100868776),(1036,11806208973589243494429),(1037,1810637),(1039,1666526483470770226),(1040,13909362977973501091862),(1044,136901480063090),(1046,136904298569842),(1049,6899902032168378056819),(1050,981904029939548275),(1060,9187586558474799693938),(1067,80273610948632),(1068,1121515068028518514),(1079,1139531664151781490),(1083,11745435790),(1084,1794263),(1090,12986944724889504055321),(1093,1108005367181598834),(1094,777502511240898437642916806682),(1098,609134811680959608873823649906),(1099,299616249518986732075724759071),(1108,1139547606466412574),(1109,1013431425616298014),(1110,125358889861234),(1113,68917073752787659997290611),(1114,8302034735101583270038),(1116,819735405792378934),(1118,837749804301860922),(1120,864771402066083904),(1121,75263971203753460492591283),(1123,80273610948686),(1124,299616552599018869327990562838),(1125,1008918480341524624),(1127,981864992377716826),(1129,1008886590141939808),(1130,846825948315760488366927143000),(1131,299616551934913580619228512281),(1133,916113412467674390415538610231),(1135,986391135013396594),(1137,1008927827197239452),(1138,9076622334267044814962),(1140,9335174032858675609781),(1142,1108003167218483314),(1143,15033811040),(1144,10551929453568162258958),(1145,9187586552975832039592),(1146,8412701704138121199763),(1147,37782289539703984942719001),(1148,11843327641718031310870),(1153,284755528844462396549617623062),(1158,123151812403233),(1164,8265105217604838694970),(1168,837768498281513018),(1169,4543809461581083362354806909968480),(1179,9150598470542459920441),(1193,96218408804497),(1194,96218610131089),(1197,1139538264376017084),(1199,240186664709775253519741476889),(1200,12765583798203610259485),(1220,8191345281051921670291),(1224,7084387480704966434846),(1227,9150593972441799458873),(1228,10551947470165694996502),(1229,29319698112935438443741216),(1230,1292568830941724704),(1232,3449209),(1233,1697892797673570336),(1234,37781108803955435071840278),(1235,8264979067335235330075),(1238,26599578134303431016497166),(1239,106390084357094681826557981),(1240,36574286124865180886564896),(1241,986376289995956359),(1242,64986515114354248252702858),(1244,3088695),(1245,12765556771658043711519),(1246,37782916774043986778521632),(1247,36574286084320138245832736),(1248,104576326557677776622018591),(1250,15975722576700676243473),(1252,309521584070549424160954171448),(1253,102816082608270),(1254,117654254461006),(1255,86441553801713007995387935),(1257,6899870500373311791134),(1258,12654984380961251581974),(1259,10551947470165694996494),(1261,1013406134097330321),(1263,11437526296992653131814),(1264,1139540462124204220),(1267,14631166125),(1268,10551974489564368805902),(1269,127556637876399),(1270,2629947),(1271,309514328670813196232205615135),(1272,1013416029701980302),(1273,26599578080260235488075790),(1274,8154325639884241059904),(1276,1121531562313572527),(1278,16980394186),(1279,19647258394216945615552526),(1280,309521584070576447957808676896),(1281,1818839),(1282,963850593868234838),(1283,76168193357941247314985006),(1284,284752808613717738307371589654),(1285,6973580914923319853086),(1286,3514721),(1287,2892097),(1288,284752808613717738307371589657),(1289,1013431976446206112),(1290,3449143),(1291,284755528844466903997535723542),(1292,34758831188952601950634006),(1293,309521584070549411513952870417),(1294,4503237210805494513561964932472890),(1295,3383643),(1296,124259445063818),(1298,3416379),(1299,37781108803955435071840270),(1302,1134987379708313724),(1304,1139536065151606984),(1305,139101174341792),(1306,12282355882),(1307,29319845722916825407553568),(1308,36574286156372784414244886),(1309,16980246729),(1310,1445686270402904086),(1312,111834013960417611940257874),(1314,1116998271308333089),(1315,3449175),(1316,1292580927314640918),(1317,26599578080260235488083990),(1318,3383639),(1319,3088727),(1320,26296202859679909463449626),(1322,309512515282083774287235506198),(1323,36574249186331140179812377),(1325,1139536064883155144),(1326,9150593984536427307062),(1328,3416445),(1329,136904164516009),(1330,14315123807345938333762),(1331,8043618171432042995739),(1333,708177872841491411418101768224),(1335,12953493537),(1336,86446239720557494717898774),(1338,1139547610224885838),(1339,842260551895662682),(1340,12550791334),(1344,837755296960430113),(1345,1121502422235340957),(1348,284755528844462396551161184281),(1349,3416411),(1350,76169411027715291604025498),(1353,8302030243596516425758),(1355,2744607),(1356,11745353863),(1357,609122721168231740982466625682),(1358,12349530287),(1359,1135009371148263485),(1360,74051171000361621890990112),(1361,1139536065151606945),(1362,12885426223),(1363,12886327360),(1364,19647110820264355939139598),(1365,30225064158939170161885194),(1366,8412728725739174199456),(1367,849264650346164774728439889952),(1368,3874140543242767532066),(1369,9335156006915696951504),(1370,1777865),(1372,1135030266030686301),(1373,13557538989),(1374,136351858475181),(1375,11806208971939372072977),(1377,4503239691824098032424754027577386),(1378,3383667),(1379,37783211994006760236449824),(1380,37783211921949166198521888),(1381,2040030),(1382,2332704912893443004169322554933273),(1383,3039543),(1384,36573585072016539659739153),(1386,102816753819802),(1387,3121529),(1389,453138950417373309717425946650),(1394,13872496542762679066649),(1395,9298275992726473170974),(1396,13023964301730452537376),(1397,1860050425496748082),(1398,1117015859333111863),(1399,16576872534),(1400,203543699298603833271004418297796624095009789440016390),(1403,12617964804669589348383),(1404,13651153631026661179442),(1405,16980058293),(1406,4464580488031405129753),(1407,1026919682631073959),(1408,136343804387383),(1409,19647258443765338347929626),(1410,96218407854095),(1411,106115221397649),(1412,9298167939323516395550),(1413,309521584070553912365539541018),(1414,15167873163),(1415,9150404801458388541468),(1416,129757406134416),(1417,124259445203119),(1419,16980394154),(1420,12550791310),(1421,66525688438839),(1422,9187586559572096417960),(1423,16980541660),(1424,123709823377553),(1425,7084369466306188484638),(1426,75264192524140601371189414),(1427,13651108582383788974135),(1428,309519768837001462063827255318),(1429,2398324455051618361358),(1431,139104060407989),(1433,11585073225236054728730),(1434,1139534415279677597),(1435,15839396041),(1436,1900749),(1437,11678236702),(1438,1017936123614609543),(1439,1693488158186602552),(1440,1013416029702013078),(1443,1693481561116835896),(1444,136352327213111),(1445,8412584596254762442899),(1446,1026944424931451080),(1447,7084252354570109820987),(1448,136352328261805),(1449,13872496542762007986201),(1450,113643639274792352479641625),(1451,450647957474929413375727951926),(1453,12953493664),(1454,125359426797777),(1456,999886538987937931),(1458,9150598492536249622688),(1459,1139513522008613021),(1461,8412728729587934273681),(1464,9335079445722031653024),(1465,7121294492848293650486),(1466,103366643671179),(1469,12550758446),(1470,29319808829440772280672285),(1471,16712122552),(1472,999919527894032538),(1473,10551929440923711389721),(1474,16712106200),(1475,1292583126337929242),(1476,309504657042854804172140847118),(1477,8302034753246612430993),(1478,693282995252667918627511648273),(1479,26297162157928485549760526),(1480,135253957615782),(1481,1292566082363932698),(1483,139104597278893),(1485,36574286084320138514333728),(1486,139099832041502),(1487,8228067599425534058550),(1488,2040016),(1489,29319698144468883111936022),(1491,136905574121656),(1492,1704041),(1493,1896079222515712050),(1495,1292586425275514912),(1496,29319698112917294823981070),(1498,10551803340134145040406),(1499,1139536064882999453),(1500,68916704768357243251392650),(1501,86871888756769),(1502,7674746346958362910860),(1504,29319845736440270149648410),(1506,8265123232005697019962),(1507,240188176272914189469111025689),(1508,8302034728504513478801),(1510,2040044),(1511,1544765462205054998),(1514,16926990841650492131721238),(1515,29319698112917294823981078),(1516,26599578080272879938953242),(1517,9297870661063897899023),(1518,1108009767778287791),(1519,15168102569),(1520,12987052816778052313120),(1522,128108004237482),(1523,16510574751),(1525,42041297796418856933272514776873041942),(1526,118761685508231),(1527,139101174415533),(1529,968361891486474387),(1530,117659958239255),(1531,9334921799940508549144),(1532,139102986281117),(1533,7121294485151041167390),(1535,4612122915974116999197),(1539,1544764912113598486),(1540,136903694672041),(1541,1121520017039089872),(1543,1562802403186180128),(1544,1900717),(1545,10551929453568162258970),(1546,65894390138245978464043143),(1547,2515308503280075497729613917339700),(1548,14027432106),(1550,36574286124867380379582496),(1553,136904366031017),(1554,968380033428332691),(1556,10604134430),(1557,8276094665860160089353458796740640),(1558,8043744298621432561863),(1562,869298644482121896),(1564,1008911880251736097),(1566,139104060121269),(1567,309519770017737215563648335942),(1568,12282355885),(1569,36574286156395326617550880),(1571,11437373169657520209951),(1572,986404327542382734),(1573,129757540466892),(1574,9150566944792560541789),(1575,9335115476166035873937),(1576,12952510521),(1578,1112512817314529440),(1579,986394433817034909),(1580,86446239720617418101612566),(1581,15839338641),(1583,127556302250144),(1584,16510623963),(1587,15200959386078618779680),(1588,8296213655892576140887563882840074),(1589,20771215915288153484462613428554760226),(1590,1139514620849135674),(1593,1022417731398590602),(1594,106114483224733),(1596,1139535512979595432),(1597,139103523512524),(1599,3652752582862803386374),(1601,1933481),(1602,1013430877135978650),(1609,10589367913558135283737),(1610,1008893188418838559),(1614,1107989424464371878),(1615,11843354684208932642848),(1618,106115422855328),(1619,34760233285634986286137366),(1626,16617195862012337906097615151594356742),(1627,12765709898993713274909),(1630,139103389302988),(1631,1292596872448065618),(1632,1108013066850345174),(1633,2072825),(1634,12618117929806504124441),(1635,13624500393),(1636,1818807),(1637,1121531562716274869),(1638,8191322730618527293575),(1639,4021768552223655608364),(1640,1843415),(1642,8264843959346414444571),(1643,16980582569),(1644,7626953570371634206016490371997718),(1646,7084400993155331350672),(1647,123709957996704),(1650,103366643630131),(1651,3039579),(1652,9076798001593969664135),(1653,15839338695),(1654,11745239175),(1656,29319845736435318991872029),(1657,1108013066112016550),(1658,4464634531228745654297),(1659,12986944727638820380743),(1661,13288988841),(1662,12282355854),(1663,13873572905823675023432),(1664,1933393),(1665,117659421818959),(1669,11806479192865622130720),(1670,11806353092076122865689),(1671,11806479192865622065184),(1674,135255098466502),(1675,1139547609687875765),(1676,3579060207452397232153),(1677,139101174235293),(1679,11437526291493953937430),(1680,16980394202),(1681,842273747780214938),(1682,135255097991303),(1684,12987052816778589241376),(1685,2040013),(1686,2072808),(1687,1121523865866739929),(1688,128104850071694),(1690,75260244393928839265738784),(1691,9187523506429003997359),(1692,123159866687693),(1694,1008921229187932304),(1695,8265010634868321919009),(1696,96718677800160054364004384),(1699,12618090910408166268950),(1700,12618090910408166268998),(1701,309521584070535900715876286496),(1703,8191178615430451511443),(1704,27808651550416138681237526),(1706,1121523862846480534),(1707,16926990841650492131713038),(1712,1135026959375114318),(1713,16711925943),(1716,116009685147786),(1718,12214255663),(1719,106115221414033),(1720,6715331001493094449206),(1722,1116992769119412278),(1723,9298276025712023183453),(1725,136351656190009),(1730,14020088505352482938909),(1733,123615100291544634567647238),(1734,11806479223652350337056),(1737,1026944424931295389),(1739,1116979573369020446),(1740,102816485294234),(1741,11745444009),(1742,13651153631026661310546),(1743,29319808829438021958082586),(1744,7121294495598012334134),(1745,1108013066850001065),(1746,103916131229846),(1749,8043618172539943247899),(1751,609134810942670958924904456214),(1752,8191201148272062488730),(1757,98416425255046),(1759,837701420219359255),(1760,101167352111254),(1761,8412526041763293757582),(1762,8043748777478558138458),(1763,981890278393331745),(1764,37783396492986988307603485),(1765,968376734960574611),(1766,2398328957001978265617),(1767,111829918476942290041921591),(1768,36574286205931623916429337),(1769,11437499272096421175334),(1770,1026919682832400526),(1771,968374537145409671),(1772,9076626847212990881930),(1774,9076843042538314465369),(1775,8191142586633432572043),(1776,871585959133831136440144814112),(1777,12617969311018801094687),(1778,12765709902292852555850),(1779,837756402579128347),(1780,12987070831177165439005),(1781,15168020650),(1783,1121531562515235030),(1784,26296202859679909463449614),(1785,37783211921949165929889821),(1786,986391134678106271),(1787,8191142586633432514695),(1788,1026919682832433320),(1789,1589834447854518322),(1790,284755528881373903497283764250),(1793,103366643802285),(1794,8412728727934975844506),(1795,864790096045736000),(1797,76169411027718040785748122),(1798,37783396492986989851140125),(1799,36574286124867380446691360),(1801,11141234734),(1808,139103388950701),(1810,8264857502583775559738),(1811,123159598211216),(1812,15571067085),(1813,127558651486420),(1814,824252750724522122),(1816,788217355763310608),(1818,968370137823658119),(1819,2535600817008393658009086796701713),(1821,549697971582620330679600234630),(1822,1135026963334570077),(1827,51989713904173907562283144),(1829,1017933375103950986),(1831,1026926830463344800),(1832,16510656726),(1833,76170628670473784838586524),(1834,136902151053472),(1836,1134992873239355453),(1839,6457072074813548388382),(1840,1026944424327389329),(1841,11745288327),(1843,136904164442281),(1846,15168037037),(1849,1103504516803125429),(1850,16980345013),(1852,16980189357),(1853,10603585566),(1855,129755057086637),(1856,1134986279256858705),(1858,29319808829438023770046493),(1859,16711811241),(1862,8412728729588270301396),(1864,16980541628),(1866,16980541501),(1867,9298140884736309698590),(1868,86871888371745),(1870,702640713217220636),(1873,837748702038147105),(1874,13758685321),(1875,8043744303020015943879),(1876,119860794843274),(1877,123158188392481),(1881,229),(1883,8191178615430451536019),(1885,7084252339176946802713),(1887,788217906391597195),(1888,12802603403636021887036),(1889,11585046203638290464813),(1891,648584872768233488),(1892,6752296548333794738314),(1897,114852565094406981922807837),(1898,1116991675178483832),(1902,12617998511),(1903,11745468582),(1907,15571116203),(1908,14698602679),(1910,74961702850856957110714528),(1912,309521584070549423607439925273),(1913,124806650757288),(1914,8412557571359201657000),(1915,1117010367815032890),(1916,9150566931049000927325),(1918,869297544030838929),(1919,9150404784419448447030),(1922,1117010367546597430),(1925,8043618171438351753274),(1926,103367622207080622914215958),(1927,1107986675684991111),(1928,3579060206902842753046),(1932,101167352135855),(1933,8412557571909225906326),(1934,986391134476779675),(1935,1414234198319259698),(1936,12550791337),(1937,11437499272096421175318),(1938,1121521114201645228),(1939,1139513522210095258),(1940,98967590600728),(1941,1026919682631098536),(1943,122601586999374),(1944,98967590600782),(1947,98967791960232),(1950,10552181672741024563231),(1951,117651435413527),(1952,67707889381477186628796509),(1953,1008905284121591904),(1954,1008892088102420513),(1958,123155906691105),(1960,11437373169657520111647),(1962,106115489849489),(1964,8302034751047320739985),(1965,11806208974138932191257),(1966,94911671369464737698267180),(1967,188030850195478),(1968,15033172015),(1969,197919140159528),(1970,74357350639528481410875560),(1971,104576695600647841765384221),(1972,96218677239953),(1973,1013416029702013070),(1974,122408351372412926619615298),(1975,11806461196059701379097),(1976,123315045737123898500644930),(1977,124259512213643),(1979,1324083581899038743),(1980,117659959279639),(1981,8191142586633432547473),(1982,1751925546499235846),(1984,1017936125694886031),(1986,16912449583),(1987,842273747645841542),(1988,136345952133198),(1990,15839535249),(1991,1418650926796947470),(1995,15638102224),(1996,16711655597),(1997,75264709114048804917002408),(1998,9298167937122211668057),(1999,75264709168096400438378680),(2001,11745411087),(2002,385048),(2003,12987070831177367224352),(2004,8043428987816060264527),(2006,10551893420373096783894),(2008,86441406191725022686732313),(2010,12654858277971051143182),(2012,1062974868466008232),(2013,2072657),(2014,9076626847211648532614),(2016,139100301918255),(2017,9150233644879191466009),(2018,106115221528733),(2020,11584825526706189361181),(2021,8043744286519219970071),(2026,981886983952621703),(2030,9150566947541339070491),(2031,122601586933790),(2032,1004402778501988382),(2036,8412719699296049758367),(2037,136901748449453),(2038,1116992768381034553),(2039,9150593984536695742522),(2040,1008911880116879393),(2041,111829881506892948957519927),(2042,1062973769558474926),(2043,124257498947757),(2045,981871590654828571),(2046,7342241038334381252633),(2047,10551803340134145040398),(2050,1139535513248047272),(2054,6936818045460759527558),(2056,10551974491763392094230),(2057,13557407914),(2058,626472924587570515498925260984),(2062,12987624799770459734048),(2063,121510666264714),(2066,6862837367098044964922),(2067,1135043453861503065),(2068,9298023790046486437952),(2069,1117015309644677209),(2071,2535600816706162261670368614023197),(2076,12482723887),(2077,9150449852303505703046),(2079,66526426882126),(2080,9150454357005060866208),(2082,136352328237113),(2085,37783396411922745173434393),(2089,86441775126610894857117713),(2090,609134810942670958924837101590),(2092,7121262959953581621264),(2093,2398346975798534291481),(2095,9187487461137498480736),(2098,856730677555863145197710762062),(2099,1425487),(2103,837722860897443871),(2107,309521584070549423609117614102),(2112,9187505475537685831852),(2113,10551893412126692392977),(2114,136902151209141),(2117,309512515282083774287235506190),(2121,12986944727088460570656),(2122,117658348609675),(2124,2039981),(2126,124258102993071),(2128,8265145765399077544083),(2129,127558315458631),(2130,284752505349182113926925770781),(2131,1400667868462891030),(2133,7674696810111240904840),(2134,1139505274328907806),(2137,136904366039254),(2138,86446092128651529427345422),(2140,864791189852258327),(2141,1414190210337841178),(2144,11437499272096353927190),(2149,136904366014664),(2151,12765664863547799822362),(2152,792349332072929274772731658272),(2153,1008911880117420065),(2154,129757540466897),(2156,11806758476516061282336),(2157,123708011643025),(2159,1116998272918601785),(2165,125359426797769),(2166,139103523578077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522864 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d043c385a11d19 0x13840ac8f792106 0x15448088fb05ba 0x1ac44c8307106e) (w 0xc3448885a3030e 0x16041e5444b9216 0x275c3a08787089f 0x41142f0832d120a)) (q (w 0x15447d82dd02b2 0x1ac44c8307082a 0xb2c2d1818711fa 0x242c350830d1222) (w 0x43aa0c3c44b0092 0x1dc6c9859d1216 0x1de183890b02b2 0x37343a08c6711c1))) (q (q (w 0x226416e8f792106 0x1ac822890119a2 0x23f41838837030e 0xb2c2eb807703e6) (w 0x88c73c8a5a80d7 0x61e148815a80ef 0xc1e32b80770e02 0x195c03b8f990e01)) (q (w 0x1b8432b8e7e80ef 0x1642186c30700ee 0xdfc5ce8111052a 0x2bc34183b5074a) (w 0x9c03b86e10446 0x2f9c1838755061a 0x18f430083150092 0x1b8432b86630522)))) (q (q (q (w 0x13f214ac30700ee 0x196c7f8432d8b72 0x2d2414a81b908ee 0x13441868027065a) (w 0x180430180af07e2 0x1084331863d0db6 0x157c37083b50522 0x88c183875500ee)) (q (w 0xe9435640778cae 0x180438240af8442 0x1b841488d2d0c7a 0x419c7f842958cae) (w 0xa448698c391ed2 0xa5402a86e1076a 0x61a14ac1b91466 0x195c28f41878cae))) (q (q (w 0xa5614a8187830e 0x244c43e81d91239 0xa566618294860f 0x226a186cceb1a29) (w 0x246c48e891916fa 0x108618a804910fa 0x24ba2c0c31517dd 0x12144714045808a)) (q (w 0x20447cc895b0e02 0x164632b82230c46 0x15a487685c91239 0x283436686830df6) (w 0xf2c3c5878f1342 0x187449284f31226 0x33544b4459d8cc6 0x283459985c90b43))))) (q (q (q (q (w 0x175e3c3878f0ef2 0x21fc2e4813f0c59 0x175c1e590d1125e 0xcf409f89708c5b) (w 0x1c6c5998045161e 0x18b44cb85c90fb6 0x16742b490ed062a 0x1b841bf879508e6)) (q (w 0x1dc1768591015e 0x88c32b82950b02 0x268c3664045862a 0x437c4ab892b0c5b) (w 0x196c5f280268d43 0x187414880550d42 0x1644370837f0cc6 0xa542c0807705da))) (q (q (w 0x2e5c34183150cae 0x17ac5d546ff808a 0x3fec5998cbd0efa 0x196c71380271ed2) (w 0x11cc2ce82cd0522 0x2bc370837f0f2a 0x190c11182950b02 0xbb42c886a90cae)) (q (w 0x2e5c341831500ee 0x1a0c35086ff008a 0x198c30e8045172e 0xc542c886e106fe) (w 0xbb414a80770cae 0xcf431640458b02 0x61e02281868447 0xa5618e8f770635)))) (q (q (q (w 0x229a176c3ab07a9 0x24722c0cc951d32 0x333446045919d46 0x16762de8bf316c2) (w 0x24c20e8c1df03a1 0x74630f81d11d76 0x414566812d0bd9 0x75c7a2412d827e)) (q (w 0x36606c850e8bdb 0x192c340830d07e1 0xc3625886770b16 0x33fa316c6e917e9) (w 0x24247b68eff0fd6 0x3332321c90f11fe 0x5ac0ab46578b7a 0x1a066988dc282d7))) (q (q (w 0x14d2350c93d003d 0xabc2fe453586b2 0x1b862dd87550d53 0x7942dd83ed0511) (w 0xfb637083ab0b6e 0x20e442e86851c6d 0x249c43e8917123a 0x378422446e1924a)) (q (w 0xda237fc7bd141a 0x1dd43c08dd318a2 0x12437082cd0dfe 0x3a1443d46ff8312) (w 0x1ce67f08b9f120e 0x8a413286ff11f6 0x16ec0ca82b7056a 0x6e42de81890b6e)))))) (q (q (q (q (q (w 0x1bfe0d381e903ca 0x216c5e384690d4d 0x2404483890f10f6 0x1240ca8fe1173e) (w 0x16ec2db8ab90b7a 0x69c58c86fe8f2b 0x1b946ea46ff87da 0x1c0c37f85351bde)) (q (w 0xfb40d385b70b7a 0x108c29a8dd48dff 0x1bfc28487a50eda 0x108e2db81a70b7a) (w 0x1bfe37290991639 0x108c38185fb0a6a 0x255a29ac18907da 0x218c4ac883f07f6))) (q (q (w 0xfee32d894d129e 0x108c01385350f2a 0x6e40f281e907da 0x62402485b70b76) (w 0x3c841af43ed8b7a 0x6241eb8b5b04e6 0x1e541fd802704e7 0xfb42de81890092)) (q (w 0xf521fdc5bb0b6e 0x188c37f84239996 0x16f41fd87031bde 0x16dc2f685b707da) (w 0x1b943208fe887f7 0x1a1467a453587da 0x3bf429a897b0bdb 0x21a424b812d123a)))) (q (q (q (w 0x25dc4b4888912fa 0x16dc55c85bd0092 0x62401e83fb0b76 0x2dc1399066807b) (w 0x98c7cc8f54825b 0xf409686e516b6 0x3fa201ec3fb07da 0x1c0c6f786e51f32)) (q (w 0xfb45ad85b70b7a 0x76e0ed8956825b 0x1e9401383330cb6 0xf5409682731ade) (w 0xfec2db83ed0b7a 0x3bf429a403d807a 0x4b42b3891c825b 0x21a424b85ed12f6))) (q (q (w 0x25a4483888912fa 0x1241fd803d12ee 0x16dc55c85bd0312 0x295c493403d8b76) (w 0x4b64888873131e 0x17f2131c5bd0815 0xf463a826316b6 0x3742131c5bb07da)) (q (w 0x196c4a689570f42 0x1247d28d6d04e7 0x2a0c63a85fc87f7 0x98c01383fb0dca) (w 0x16f40c485bb007a 0x2bec1e9403d87da 0x6241f4875684c7 0xf5c1f6803d05da))))) (q (q (q (q (w 0x414791403d87da 0x3522176c907123a 0x287c52387d119ee 0x11a461f43ed8f8a) (w 0x125c1f6854508c2 0x279c2058f4287db 0xfb469a87a48a6b 0x21a443188670ade)) (q (w 0x16dc30f885f10e6 0x16f4073803d0b76 0x30f42fe456790ba 0x9c4f3864b02fa) (w 0x3e6458e45fb8cb6 0x17ea320ceb30512 0x37e22b3c5670b76 0x7a2fdc23d1dbe))) (q (q (w 0x159c43146e58a22 0x15a42358ab88acf 0x14245c287a488d7 0x4cc0a9846b1782) (w 0x16dc2de830f15aa 0x3c840c0446b8b76 0x9c475490128dff 0x16ec5d08f9916ea)) (q (w 0x1bfc79483610eaf 0x219c432849708d6 0x159c431861f10d2 0xf42dd85b70b7a) (w 0x21cc71e8a0088d7 0xe961bf83a50746 0x21c41d28e030301 0xf430f87570f4a)))) (q (q (q (w 0x16ec43185b710d2 0x15bc1f641818b7a 0x14243e487a4874b 0x219c4348873074a) (w 0x18ac79443ed90ca 0x14246ee856791d2 0x1c0c2b386e28dff 0x1a8c37e8f288acf)) (q (w 0x214237ec703202a 0xde45b381331b3e 0xde4325875086f3 0x125c43486fd0f4a) (w 0xfb40c0886510ce 0x11ac01e861f10c6 0xde62dd85bd0b6e 0x268465a90450d0d))) (q (q (w 0x3243ea83f91e36 0x171c30386a701ee 0x1e944388a171782 0x21ac42a886d0c3e) (w 0x21a42b88865092e 0x1f44341871c8dfb 0x18ac2e386df1982 0x15c437e86ff0ace)) (q (w 0xe9c1d088511e52 0x125c0c083ed06f2 0x21a4431886710ca 0x16dc2de87030c3e) (w 0x606235803d0b76 0x181c3e88a4d0625 0x272a189c4970b8e 0x42c63f4379847e))))))) (q (q (q (q (q (q (w 0x20042758ff30226 0x1df421784690f7a 0x125c1b7863b0f02 0x1c6440143a7859a) (w 0xc164f3830487db 0x3a143038469122d 0x15c424b86a70a22 0x351c1668c0688d7)) (q (w 0xe9a275c50902b2 0x22f446381fb0f0a 0xc1c5e2831283f7 0xfc2183c917123a) (w 0x3432189c5331a56 0xb340828385147a 0x24bc4338343110e 0x3a7454443a7920a))) (q (q (w 0x125c742885110f6 0x170c3df43a7874e 0x112444485a1070a 0x3aac1d38931120e) (w 0x335c2ea43a78092 0x188c5d082591c4e 0x1fba12cc0490f4a 0x247447d883908fa)) (q (w 0x1c0c12c83a7122e 0x3f7a1d3c0491d56 0x14ce74e8a171f52 0x24bc1a189c51085) (w 0x14cc2e589030fb6 0x9dc3654343820a 0xe9432d8911004e 0x3aac1a18fe11202)))) (q (q (q (w 0xcec4e287be8687 0x24c44838449108a 0xd0c299c0491d56 0xe9c0c082590092) (w 0x16ec2de8703032a 0x17520c0c5b7007a 0x2e841a88e270c82 0xd0e60487c90c46)) (q (w 0x1e921d3c9cd129d 0x17ea2b3c7030686 0xcc22d0c7031ca2 0x28d402e83031c5a) (w 0x170e381823d153a 0x27ac1db86ad045d 0x97c79082c501ae 0x37e408482150c6a))) (q (q (w 0x2740d58f810b86 0xadc76f83331c5a 0x8f454e8a3500ba 0x1c0c2de8e510b76) (w 0x6ae2db803d0b36 0x18642018b910305 0x1c0c26d869704be 0x60a117c2370b7a)) (q (w 0xfc40d683751832 0x82426f802d07fe 0x4242a080f30972 0x16b42e78b7518e6) (w 0xf42db85bb0782 0x86c10e85bd1ca2 0x97c30c8d2d0e06 0x8dc0fc87030c2a))))) (q (q (q (q (w 0x6042db803d045e 0x42632d8fde81e7 0xcfc16285eb194e 0x3c6c19580f7023a) (w 0x86c11b822f01e6 0x159c3818e51032a 0x6ac01385bd0b6e 0x10d458840f38302)) (q (w 0x59477a814d04de 0x16f47288dd90656 0x2aea08ec5b70e06 0x2dd419381ad00be) (w 0xb8c7de85db02ca 0x3ef20a6c70304e2 0x53477a82d90bb6 0x3d046fe414d8e06))) (q (q (w 0x4cc0b28a771c4a 0x8be1b185bb0b6e 0x394408e82410299 0xf40fc87030b7a) (w 0x904117411d8b6e 0x2b540d490a10662 0x4745a883611dea 0x3aac38185bd1ca2)) (q (w 0x255a08ec5b7007a 0x196c4a6888308d6 0x9c079811d1ec2 0x6042b38eab0356) (w 0x16f42db85bb007a 0x16dc0c087030686 0x476381834281e7 0x6ac4b28ad111d5)))) (q (q (q (w 0x21044a5847d023a 0x166c079895d10ca 0x16dc01e85bd0302 0x340c79085a081e7) (w 0x16f4073894b014a 0x3eec6b040a581e6 0x20fc4ab801f15a2 0x2534462893d10c6)) (q (w 0x3d842cd8eab0cb6 0x4762b387030686 0x102c2de85c30b41 0x29408e85bd004e) (w 0x16dc01e85bb0b7a 0x1c0c11988f2814b 0x3e0431a8bcc823b 0x47608e82b1056e))) (q (q (w 0x4720a6c76f0b95 0x47601e80a50b7a 0x11479483b30511 0x216c1d2840b10e6) (w 0x1243818e5110ce 0x244422790b88303 0x125c1d289030f4e 0x1f4452687db0f22)) (q (w 0x194a0d4c47d0b96 0x1244828347020a 0x1f544d087d1208a 0x411423e85cb0352) (w 0x15a45f541a98092 0x41442787bb0357 0x20dc41d8497074a 0x6040d48843109a)))))) (q (q (q (q (q (w 0x411402487031ca2 0x1b940d581928303 0x24044ab8497020a 0x231449e892b10c6) (w 0x4748228181129a 0x3aac2dd870304b2 0x16f402480f30b6e 0xbb2079c03d014a)) (q (w 0x11243df85330eee 0x12448389310676 0x1c0c079825910d2 0x2942db803d0b76) (w 0x1edc55f40f38b7a 0x20fc0c6833b1a8e 0x253449588631202 0x3cc01382590cb6))) (q (q (w 0x16f438180a50092 0x16dc01e8eab0b76 0x2e847138312814b 0x1c0c72880f3956a) (w 0x16dc2de80a50a6e 0x35c40fd88ce814b 0x3afc0998153029e 0x1242dd81e3035a)) (q (w 0x26415a82650b7a 0x28342e38448823b 0xc1c48d41818f7a 0x172c7dd8ab8831b) (w 0x1ef450681810892 0x41140c68dd30eea 0x6a60e880490f4a 0x1c0c695827d1741)))) (q (q (q (w 0x6320d5c489056a 0x6543d281a90e72 0xadc11480490b76 0x4742db81d10132) (w 0xf42de80a519da 0x16f42dd81ab1632 0x1e208ec0a50132 0xa4c01f8e471d4a)) (q (w 0x2640c6cced056e 0x49c0d280a512aa 0x2ea093c5bd023a 0x1d415b82b50912) (w 0x6940938ced007e 0x16ec04c8955023a 0xfe05287030b7a 0x2a9c0ef8d610f75))) (q (q (w 0x196c4a789cd1986 0x9c02481050212 0x16ec2db81951f4a 0xf401f80270b7a) (w 0x1d601f80271ada 0x2cbc0ef85690f75 0x192c7e0894d129e 0x1140828aa70cb6)) (q (w 0x1e9401380491ada 0x11401f8252808b 0xfc013807507f6 0xf42dd85b70b7a) (w 0x220c1da8fc0808b 0x15a42b889e1165e 0x316c0ef801f0cca 0x2534462893d129e))))) (q (q (q (q (w 0x7e3d2865b0c96 0x307203acd7712f5 0x1e840ef8d610696 0x7c32d894f12ae) (w 0x29484c801f80a2 0xf4022859b0b7a 0x432a05dc5bb0b6e 0x42626a84891e4a)) (q (w 0xd5c1a88f251ec9 0x2ec084411d9ca2 0x2942dd85bd003e 0x16dc01e80450b36) (w 0x376476483f4803f 0x3b7c15c8dc304f2 0x394411e809912aa 0x11405287030b7a))) (q (q (w 0x9c00f8fa4807b 0xf6664801f807a 0x17e2022c33d0795 0x29635a90cb2166) (w 0x24c15a82e90319 0x2ee04c895519da 0x4260b181671179 0x49e54f8b4f1275)) (q (w 0x22d20c6cc9f0089 0xe6c1ea41a58b6e 0x139c52786d08353 0x7ee27b85c88357) (w 0x8be4cc8147170d 0x244a129cf9d131d 0x2ca2093c127153e 0x21c44e42598676)))) (q (q (q (w 0x9be837889a810f 0x9f6482822f11f5 0x183c3f282c508ad 0x2daa149c22907e6) (w 0x1a1412942b99d66 0x2ce216cc6cd0da2 0x2d5c48242e384be 0x3e9413989071222)) (q (w 0xfac219869a860f 0xc9e75983f08627 0x296a19fceb31461 0x3acc29443439d66) (w 0xdd67598bb886a3 0x18c21daceb316b9 0x3acc00643b79d66 0x2e759800a801b))) (q (q (w 0x1a2a003ceb3000d 0x3acc29343f19d66 0x10d67598c7a87ff 0x164a224ceb30a49) (w 0x3acc697444f9d66 0x11ae7598bb688af 0x398225cceb31025 0x3acc71544d59d66)) (q (w 0x137e7598ef489b7 0x3ee227bceb3189d 0x3acc79545259d66 0xbc675982f08a4f) (w 0x1ea2294ceb31fd1 0x3acc5a645339d66 0x15067598d928a6f 0x120a2b3ceb31ba9)))))))) (q (q (q (q (q (q (q (w 0x3acc3e644839d66 0x16b675990808b27 0x2a8a2e1ceb316e1 0x3acc26345cf9d66) (w 0x176e7598aac898f 0x393a2fcceb31c09 0x3acc53a45fb9d66 0x183e7598afe8c0f)) (q (w 0x256a318ceb31159 0x3acc58e463b9d66 0x1a2e7598b4a8c83 0x1b6a18cceb30631) (w 0x3acc29846979d66 0x186e759861a8a63 0x11da34dceb31165 0x3acc04d44779d66))) (q (q (w 0x109e75984268137 0xa2204bceb3012d 0x3acc47a42899d66 0xc36759830c8d4f) (w 0x3ca340ceb30d01 0x41468f40f39d66 0x4bc3e581308d97 0xf7c6ce46db8882)) (q (w 0x144c43046df87ba 0x1cdc08288608a27 0xb3433a88030f7a 0x2182372c3dd07be) (w 0x2af47e246fd838e 0x2a5c23846ffa132 0xf64041847d20a6 0x18d430a471987b6)))) (q (q (q (w 0x3cdc31386631b36 0x20f418b8b070752 0xc5443086ff0e32 0x3b9c6d143a9927a) (w 0x1c0c31386359b36 0x131e2638edc8dff 0x250452685b91ebd 0x416c7ad81470f0e)) (q (w 0xa244a4471981fe 0x245438c837f070e 0xea449486ff098e 0x24521d4c94310c2) (w 0x1efc3a58bb51632 0x4445c7873700f6 0x250238cc3dd07b2 0x1c6449f85b90a5a))) (q (q (w 0x24f41d488810382 0x196c47343a99286 0xea649e83a90a5b 0x51c2fe81971229) (w 0x152c20589e70266 0x15d454588e71102 0x1cdc6a887b90cb6 0x252449f89410222)) (q (w 0x1542da85b3127a 0xf741ed83d90752 0x122c0f88cde832f 0x2e3c501893e8753) (w 0x20f404181c30a97 0xf741ec88610752 0x6f42a543a9832e 0x6f61ee83d90106))))) (q (q (q (q (w 0x4cc29b84a31909 0x1c6482d8941127e 0x24a4430839511ee 0x6e40fa84191292) (w 0x337c7c686670f26 0x6f441e848b0912 0x65c1ee83a91102 0x43646858914837b)) (q (w 0x2dfc84c85ac872b 0x10660cb8a028753 0x152e022837f0511 0xdfc23583b90445) (w 0x198c144849f0c3a 0xf7c59343b98c96 0x2c6423f891507ba 0x2e3c3dc807b0ffe))) (q (q (w 0x106449f81110e6e 0xf640de89430dfa 0x65e49e819707ba 0x26ea0dec65b1279) (w 0x239a20cc3dd07b6 0x65e0cb85ad837a 0xb7c30d86130a51 0x65c44f847f0b76)) (q (w 0x174c25885530b16 0x227a37ec197113e 0x252238cc1970ba6 0x15142b4856f10de) (w 0x1ee409f8a8b1102 0x251c28884e50c22 0xf741ed83d90d32 0x4fc5ee852c827f)))) (q (q (q (w 0x16ec49e89431282 0x1c6449f847f0b6e 0x162c25886fd122a 0x1b9409fc197113e) (w 0x14b42e9893e8a5b 0x250a296c197113e 0x16342a5888103b2 0x1efc4a087910a1a)) (q (w 0xf6c1ec84e5080a 0x24fc565894707ba 0x7c501834f1252 0x24540cb889f027e) (w 0x21820ecc5690a5a 0x203459f44058a2e 0x13940ec8a4d163e 0xd3c494833d080a))) (q (q (w 0x2b2c4a383dd07b2 0x4fc00f8a03127e 0x14b448a8197113e 0x25242f6886083b3) (w 0x280c4a3893f03b2 0x4fc00f83dd1596 0x379209fc197113e 0x2ea20cbc3dd07b6)) (q (w 0x20342e586d108e6 0x14442728a4d0fa2 0x11320ecc3dd07b2 0x15423f4405949a) (w 0x23fc1888c608a1b 0x144c272452d827e 0x23fc1888be689cb 0x12c44fc4513827e)))))) (q (q (q (q (q (w 0x4fc47f85ad0622 0x7641998a9c8a8b 0x227c374893f039a 0x24a429689430a26) (w 0x16b409f88ff0312 0x7642a2894683b3 0x65c2b78c0e83b3 0x196423989431d56)) (q (w 0x25243208ba1105a 0x20a432387cf1812 0x23fc18881890c46 0x65e0ec8941027e) (w 0x7ee1ee83db03f5 0x34003800b0f09 0x2524440886f17f2 0x7ec2b4856f0ae2))) (q (q (w 0x120c4a1883d03c2 0x23fc0c48929076a 0x11cc0ec8941027e 0x164c7798668800f) (w 0x2524440886f17f2 0xc442b4856f0ae2 0x7644a0813f11fe 0x2c48681fa8017)) (q (w 0x23fc0c489290b82 0x2e0ec8941027e 0x16409f85ef11fd 0x11cc003800b1286) (w 0x2c2588bde8017 0x1afa005c13f11fe 0x2f7454e82db0dee 0xc4432d88e70962)))) (q (q (q (w 0x24f40ec813f11fe 0x1afc1684197832e 0xb0a0fdc31105b6 0xb9c3fb87850482) (w 0xedc26681fb0d62 0x1c1c480571022 0x13c45ef864d0a9a 0x23fc18884b10c62)) (q (w 0x1e0cb81d9027e 0x1e4a02bc0590e09 0xf4003c0070016 0x24fa005c13f11fe) (w 0xf61ee83d909ca 0x15820cbc3851f91 0x5720ecc43306ea 0x48c6dd85b9089e))) (q (q (w 0x65c6e089411102 0x12e448a83030832 0x24a4312862709be 0xb14005889f0312) (w 0x6f4473823d1dbe 0x23fa091c13f11fe 0x25220fdc13f153a 0x7ec19983951a5a)) (q (w 0x2c44f81cd0246 0x4fc47f81891252 0xf40de88e71286 0x1e4438d87bd0f8e) (w 0xb1433a88051006 0x250c00383dd07be 0x1d2c7d1819e8247 0x46c02e878483f7))))) (q (q (q (q (w 0x7ec3df803d1bae 0x734091812101ee 0x624494800b113e 0x4fc47f823d1286) (w 0x23fa005c1bd11ce 0x16b201ec13f1992 0x17609f88ff006a 0x252420c8ce70dbd)) (q (w 0x16cc02a889f1282 0x1c14003800b003e 0x251c361805d122a 0x2e82003c13f11fe) (w 0x2c01e805d80b2 0xd3c4984007800e 0xe64175400b92fa 0xf8201ec309097a))) (q (q (w 0x1a741f584390c36 0x1c1427c8725007a 0x19ec12d84b10b16 0x14161823f0482) (w 0x177c392403d8006 0x3e5a08dc58b0962 0x3ec2fe82e10cfe 0x11fc02c811b0012)) (q (w 0x12c42c582430dea 0xf4161867b04b6 0x38406c819081f7 0x81c2288ff505ce) (w 0x288421c901f0c6e 0x36627c828707c2 0xd9430780651bd5 0x17fc06c8009112a)))) (q (q (q (w 0x12c42c584f90b6e 0x62401e867b04b6 0x11fc16180fb047a 0x15437985e0807b) (w 0x3645d083b681b3 0x10e434e80090966 0x162c193841707fa 0x1534318872d02b6)) (q (w 0x197c06cc03d0962 0x1cb42528c2c81c3 0x3641f3803d0a9a 0x1bd420140fb8962) (w 0xf40ad8deb0472 0x12c42c580d907ce 0x36607080fb012e 0x162c06c80550e09))) (q (q (w 0x3862778ea681b3 0xedc60586d70da5 0x12c42c580e10956 0x2a6a070c50d007a) (w 0x1401980310db2 0x100c36983990a1e 0x17842c9869d1d4e 0x162c34c8c231816)) (q (w 0xc6070803d0962 0x1ac420084af0431 0xc41db87f71d4e 0x4354625838907ca) (w 0x143401e84b10b16 0x19606c868d00ca 0x12c403283eb1895 0x186c15b83e080cb))))))) (q (q (q (q (q (q (w 0x1b4c0018d250066 0xf42f084f90806 0x364032863707ce 0x162c25886ab0cfa) (w 0x1782019c58b00ae 0xc41db8ea709f2 0xc9c22c845501c2 0xcc032850d007a)) (q (w 0xf420d84da8063 0xba018c0310066 0x2340fe80cf0e22 0x4446f3846f0112) (w 0x304c4788f51188e 0xb4a017c0071852 0x37cc5da80cb0a16 0x21ec0218de90afe))) (q (q (w 0x22dc48888fb120e 0x1c614802f1212 0x1d040b98a4d141a 0x116c1e587870f1e) (w 0xbe073812700c6 0x39b435f84bd0e7d 0xc341d4840b0962 0x672019c1890e06)) (q (w 0xae201ec089028a 0x13e42df40438b6a 0x18e4ce819c80af 0x2f3405783a10a49) (w 0x19632582af0512 0x1b4436786891561 0x47c08c8a2c815f 0x33e2ab87008197)))) (q (q (q (w 0x308a06ccb930335 0x13e438184b11982 0x16dc45240e18c5e 0x219c6e381c512d2) (w 0x70c44e40fb925e 0x46e0e4885f1076 0xd5c11b8b250c31 0x305a090c62b0e06)) (q (w 0x48e003856d0ad6 0x2400285951c75 0xd4209fc117029e 0x5542fc414f9716) (w 0x1cfc216852882b7 0x1d4a0c8c4b10c2a 0x2f7204bc097085a 0x16ec38184b1004a))) (q (q (w 0x18f414d802e837b 0x9b47fb833301ae 0x12f43718547042e 0xc9c29c8629064a) (w 0x153c2ac855d0ba2 0x21642768f730866 0x13e4381813b0962 0x35e2bf902e805f)) (q (w 0x1d1452384630ec9 0x392c58686ba8277 0xeec3ae8a04846f 0x2c6211cc5470d7a) (w 0x33ca11fc8f100f6 0x1fc20c2c6c1030a 0x10f4025828f0e1e 0x5fc37880cd002e))))) (q (q (q (q (w 0x29840cd8cb70a92 0x1e243a08a1f0e76 0x5e00385750f0e 0x2ca2066c9b90d9d) (w 0xcec0bfc0ff038a 0xcac199818a8487 0xc4c254832684b7 0x13a2136c44f0ac2)) (q (w 0xa3e23184671f6a 0x1fe003807f15e1 0x172214dc8f91031 0x1f1c506896108c2) (w 0x239215ccb330f02 0x78c7bd42c3847a 0xb4e3ff8dce85a3 0x1542ed859f0bc9))) (q (q (w 0xbe4206812285c3 0x1b3c36885c71f4e 0x1d143a089a10fa2 0xb9e0cd8bd717aa) (w 0x1c3a175c0070a29 0x1c3884309800e 0xc960038c688627 0x1e72195c00707c5)) (q (w 0x1c5324357800e 0xe26003879e86eb 0x1c2a1cac0070e0d 0x1c6c54399800e) (w 0xeee003853a876b 0x3db21ecc007199d 0x1c7b843db800e 0xf7e003880e87bb)))) (q (q (q (w 0x15e21f0c0070ff5 0x1c00043e3800e 0x80600382008003 0x13220a4c0070291) (w 0x1c06a43e5800e 0xfae003869481ab 0x1f220cc0071855 0x1c027407d800e)) (q (w 0x106e0038c6a809f 0x161217bc00705ed 0x1c36d442d800e 0x11460c48b72800f) (w 0xb7a22ac1891b41 0x1a3c07342df89f2 0x11860ca8c9488b3 0x36aa252c17914cd))) (q (q (w 0x16dc5e444a9832a 0x12be2db85fe8957 0x2122259c0550b85 0x1ad4320437186e2) (w 0xea635a83a8897b 0x33c2264c18920b1 0x162c47641c18382 0x13962da869a899b)) (q (w 0x257a0a5c1c70295 0x7c0de44ed838e 0xb0e18882c2837b 0x2aca10ac1890429) (w 0xc4444a44ef80aa 0x47635c811c8623 0x2f72278c1892075 0x7c0c844f98e06)))))) (q (q (q (q (q (w 0x142e2c5888a8323 0x304a0c0c4e10301 0x2b22286c1111492 0x119427445138afe) (w 0x324c226819f149a 0x11962398101131e 0x244228ac14b10e5 0x24ea294c96706f6)) (q (w 0x16e44b383a90a2a 0x25f44ac85bb1162 0x14564ac90670b66 0x13b2296cffd0c31) (w 0x259c013887308ca 0x14e64be81cd04a6 0x22143ed823d03f5 0x4040c4893b039a))) (q (q (w 0x25644b3887308ca 0x14e40c4893b039a 0x16ec45881891276 0x1454129897d12b2) (w 0x172a0e6c5b30b72 0x3cf415b44658a52 0x2bf440b82290e96 0x11cc333861d0da2)) (q (w 0x21cc0e3834108ca 0x25642dd88b112ce 0x1454129898f12fa 0x73448885b30b72) (w 0x27a409d84ec84a7 0x25f4013808f10e6 0x2564458896704a6 0x16cc0e689110b72)))) (q (q (q (w 0xd04003413b8b76 0xb3c1ca8374839b 0x201a129c31d0d0e 0xcf466c42cf847a) (w 0x3a040f0899a88cb 0x42ac07a41e1814e 0x28a039c07303e2 0x3f5402c80731882)) (q (w 0xc0c01185b70b66 0x1acc2578f0f0662 0x1c0c00280290056 0x1a4c2c940238312) (w 0xcc435983030046 0x1401580291e1e 0x16d42d980590e06 0x8e32d8e12800b))) (q (q (w 0x156a039c2411c25 0xa7432d8aa7046a 0x16cc02a818900e6 0x2282039c0050b6e) (w 0x142db80730046 0x27c49540058482 0x255a039c1890047 0x228443180f11742)) (q (w 0x16dc02a8f850cb6 0x144039800500b2 0x1462d986330b6a 0x140288a79004d) (w 0x3c44ab40058482 0x25644a5894d10c6 0xa740c48aa71f5a 0xda4026836a80a3))))) (q (q (q (q (w 0x1ce36a83cc809b 0x27e1c690bb0de1 0x30c2748015009d 0x1ccc3a487bd0262) (w 0x13e07f8c470eea 0x4c406180110001 0x15b41f24001808e 0x171c2e5840f0022)) (q (w 0x1ccc5068131025e 0xc745ea80470eea 0x28e07f81c71aae 0x172c0088145000d) (w 0x4c40cd89e90b8e 0x71c3998749141a 0x19b45e0401181fe 0xcac16a81450ada))) (q (q (w 0x1ca43958769072a 0x4c06284cb01da 0x71c098812f0826 0x94c10040c385f2) (w 0x51400c856d081a 0x66c4f485c70b96 0x1cbc39a87410fb6 0x1b4418f82f90186)) (q (w 0x4440a877515ca 0x14840e380ff0146 0x103c054803a8023 0x28e58d89568077) (w 0x2d6c1af825f0c69 0x196c01386c107ae 0x199c12f835e8153 0x1792061c3d716b6)))) (q (q (q (w 0x2740e540c58b66 0x12c435f409d8462 0x31d45ad800e81e3 0x6e475581d70466) (w 0x25a007c1dd0b82 0x6cc06f81bd007e 0x33b417488c1035a 0xa745ad80370126)) (q (w 0x159a01fc099056a 0x6e401f809912aa 0x135a01fc00f03be 0x93c1d481b30322) (w 0x2ec2fd818907ae 0x74c0dc803f10fe 0x3e007809903be 0x38c467d8c250b99))) (q (q (w 0x2d6c15b8f37013a 0x62476f83a90186 0x3c4a98eab03ae 0x3e0ee85c10372) (w 0x15a458486371585 0x1c5c37f8c8315ce 0xec45058333115e 0x2c1c1d4837f0d16)) (q (w 0x99461482cd062e 0x170415b82b11cbe 0xc5c1198bfa807f 0x9bc0c482dd007e) (w 0x12ec31c8f4d0b02 0x71c0ef85c1001e 0x1bb456b8ae4801f 0x19144ac89570f42))))))))) (q (q (q (q (q (q (q (q (w 0x97c12b8c830ff2 0x12f201fc18906be 0xdfc1d8803f06b6 0x31d418b8b0716b6) (w 0xb7405b80270cb6 0x9c32d81b90312 0x3c0ef8aa7001e 0x3c013865b107e)) (q (w 0x2b41af400f83ba 0xea41eb8b5b0152 0x6e4431865b004e 0x187c01fc189001e) (w 0x187a049c00f0b82 0xdba04ec5c1001e 0x14445d740ad9f1e 0x2ee41086ce816f))) (q (q (w 0x9a07ac1190d4d 0x228432d819193ce 0xa241579004835b 0x175a0e5c89d1a42) (w 0x34041bf889b0ad2 0x152c1dc80651cea 0x2e74856864b0512 0x22645ce86a900ae)) (q (w 0x327428f41cb8396 0x9c2928703047a 0x72c32d864b055e 0x22842da85b9173a) (w 0xc0c4da41cb8b7a 0x28d411e8a9d04f2 0x2b9c1508e0e83a7 0xffc5c241d7915e)))) (q (q (q (w 0xc3c0eb81dd9a56 0x72c4538e970666 0x16f42da85b900ae 0x77e15080b483af) (w 0xdfc1e88edd1321 0x22c457381de83e3 0x15540eb81f116fe 0x196c0d680270dfe)) (q (w 0x228445381cb1162 0x16e402b8703114a 0x2dfa0d6c5b50b7a 0xffc3e441cb8e06) (w 0x1bfc83341d79a56 0x34b425e895903bf 0x298437586232132 0x1a0c18785c90fa6))) (q (q (w 0x2f340ee84730c8a 0x2f520f8c1cb1742 0xc3c0ee420181fe 0x1bfc2fe81d783ae) (w 0x34ac30341dd8b72 0x644118c65b1ac2 0x7c4118802703ba 0x1bfc7a141918b72)) (q (w 0x196c01389e703ae 0x16d42dc8191129e 0x75e1a082008323 0x51c0eec2cd10d2) (w 0x2ae4263891d03e3 0x16f402b85691cea 0x25a40c8897b035a 0x1bfc2fe81d3120e))))) (q (q (q (q (w 0x196c01385b913ce 0x15a100c5b5129e 0x25a40d685bd03e2 0x16d40e989070b72) (w 0x2224335893083e3 0x1942638c3512fa 0x8040f8891d1dba 0x1bfc2fe81d3120e)) (q (w 0x6444bd85bd00ae 0x16e432d802713ce 0x37020f8c5b5129e 0x75c431420187ea) (w 0x8c64ab8901059a 0x21427b837f1605 0x192c03188830552 0x5dc2ad834b0f32))) (q (q (w 0x75a119c3630cb6 0x11cc5d841d7859a 0x156c1198793054a 0x5dc0eb89010102) (w 0x218c7c48f2f12ae 0xd8c02b80270cb6 0x94e03d8cfc8467 0x74c5a886ff0a4d)) (q (w 0x7c41198a9d146a 0x16e42da81ad0322 0xa960c484e10b7a 0x355c18e84670299) (w 0x13ec433902b0682 0x2414166890512e2 0xd8c0a38177029b 0x2ccc4f6804485ab)))) (q (q (q (w 0x17f473a887285f3 0xc0e2b489e70dfe 0xf45f083df05ed 0x23744c38749141a) (w 0x75c18143178ade 0xb540a6846d0ade 0x6442708233054a 0x16d42de8057035a)) (q (w 0x1a42181c1f10b72 0x24444f386ff1cea 0x279c37f85fc863b 0x15bc18e8303189a) (w 0xb540a6846d0ad2 0x7c42708233054a 0x16d402b81ad0322 0xc6a0a6c5bd0b72))) (q (q (w 0xf4415883330452 0x2ccc1b7837f04ca 0x8ce16687750f02 0xa9416a814d0461) (w 0x16d42de85b900ae 0x5360f88191035a 0x9a413a84df1369 0x24aa118ca35047a)) (q (w 0xccc1a5837f07a2 0x25643d08193016a 0x245c4318f8900ca 0x15c2708f2f12ae) (w 0x6442da85bd0b72 0x2a32032c14d03e2 0x131c236813313ce 0x196c0138edd186a)))))) (q (q (q (q (q (w 0x24bc3358972816b 0x2ae405a8905110e 0x131c11b8c3518f2 0x1bfc76e8b1900b6) (w 0x6b4118865b004e 0x9c37f81f10322 0x16f402b80650cb6 0x217205ac5b90b6a)) (q (w 0x8c649280fd11ae 0xdd423383df033d 0x1d2450690930b92 0xf3c55886cc84d3) (w 0x9d6134878f102a 0x3a42152c23111f5 0x1a0c342871518da 0x249448d846d054a))) (q (q (w 0x15bc73a8926854b 0xa9425442d58ad2 0x17f40e982d508da 0x2d448d89e70dfe) (w 0x15c032865b004e 0x6b42da85bd0b72 0x1960a681f10322 0x2d61d9846b0449)) (q (w 0x4cc0a38d231249 0x24bc0a38912829b 0x2341cc81148323 0x45601e89d71332) (w 0x247419981471431 0xf540d483d706fe 0x21a40c482dd01fe 0x229c0dc84bb0b02)))) (q (q (q (w 0x16f42dc805712d2 0x218a0d6c0650b6a 0xf1c0dc81c70152 0x16f425d8189035a) (w 0x214a054c5b500ca 0x6b405481d3801e 0x21a2032c5bd00ca 0x19449140a999a2)) (q (w 0x1d9c37a41ad97e6 0xac20f8c0650d82 0x133c36e84fd0c16 0x1adc213853109b2) (w 0x86c14882970a56 0xc2c03283bf09ae 0x86e02190db07aa 0x6ec3ec825714f1))) (q (q (w 0x2a410d89d3194a 0xf5418585d3007e 0x86e02190db0372 0x121c1a8833f0bc5) (w 0x19410d82e10902 0x26c224421b8372 0x86c5dd809b80ca 0x3b7210dc5d30372)) (q (w 0x1e6c31042258736 0x1b3436782270822 0x5cc3ff880d0ce2 0x1a141668f230ee2) (w 0x346c1a0897d0dea 0x2a4122816f12f6 0x2c1a0b7c225123a 0x8960c4905f2082))))) (q (q (q (q (w 0x160445380ff02de 0xb740dc821b1e9a 0x174c01f80a90312 0x9c01f8f608153) (w 0x178a01fc0430152 0x38a2054c065029e 0x2a424585db08a6 0x174c0dc803f0b02)) (q (w 0x2eec27285a4807f 0x2a62e9803f1e9a 0x112207fcfc3115d 0x174c01f8f4d0152) (w 0x1424367403f8372 0x117441a85068153 0x73c43f414f80ca 0x46a0b7c1d51076))) (q (q (w 0xfc25d845b0086 0x86e0078f60839f 0x6b2122c03f03a1 0x16720d6c2450372) (w 0x91401f81b9121a 0x334401f8eab035a 0x6b67b48026807f 0x91646382070cb6)) (q (w 0x91201fc03f039d 0x19432b8bf316c2 0xcdc36641cf83c6 0x101c00d80d083c7) (w 0x4445048de30b96 0x1ef45288df1008e 0xb346238775141a 0x13a420385ca808f)))) (q (q (q (w 0x9162bd83dd07d6 0x221214bc6851839 0xb8623982a5941a 0x2214231846713e5) (w 0x3df417b430386f6 0x1b44207801304aa 0x203409886cb065e 0x293439a87770fa2)) (q (w 0x41401c8ba30f7e 0x15a43b542558682 0xc9c2418d35166e 0x39cc35280db122e) (w 0x42541aa8d691a72 0x35543e48ba70482 0x194040811d100e 0x2062d9894f1822))) (q (q (w 0x220c027815f19c9 0xcec5948bff122e 0x253c0e3853f118a 0x1944a581010b66) (w 0x36c8428aa681b7 0x332c05280811202 0x6544ac8703004a 0x16cc4a781c7074e)) (q (w 0x206032829d10c6 0x3a1c12b84730a59 0x1c0c0408f311cce 0x253c60880651296) (w 0x1752040c8630b66 0x29638186dd0d4a 0x1f2484c830f1e6d 0x196c0138b850816))))))) (q (q (q (q (q (q (w 0x1943d28509074e 0x25c40a685e682bf 0x19407385171706 0x8bc234839c829b) (w 0x25c44ab8a47092e 0x53428b81010e8a 0x39c1358ef70b66 0x5360af85b700ca)) (q (w 0x3dc84a8dbb04b5 0xe1c0138adb047a 0x218c42f81470cb6 0x140a6886710e6) (w 0x16cc02a87030312 0x194073826b1dee 0x1432002c15f0b6e 0x125c0a3822f08d2))) (q (q (w 0x236a0a6c97112ae 0x219c43989cf0cc2 0x3c147bc814d0a2e 0x3bdc073826b000a) (w 0x57c2db80550b66 0xd4013400580ca 0x1944a580358cb6 0x8be01a8956838f)) (q (w 0x8bc28b803510c5 0xde40ab422f838e 0x9c11b82ef00b6 0x125c47b865b111e) (w 0x145c4b8898f12ae 0x32fa02dc0650092 0x9c11b823f0bd6 0x218c24b86850cb6)))) (q (q (q (w 0x16c438886710e6 0x8bc782804904d6 0x16cc2db8055000a 0x9a002c06502be) (w 0x116432d85fd0816 0x55e2d980651296 0x9c620840b0475 0x1944ab82418cb6)) (q (w 0x145c120886284af 0x57c0ab806504ae 0x16c0a68ef68483 0x9ac02a85b30a2e) (w 0x9047bc8f0502ae 0x57c2db8065000a 0x9c20582d680b7 0x1402d88630cb6))) (q (q (w 0x160af85b300ca 0x57a02dc27f01b1 0x292002c00500ba 0x12242a040d98c46) (w 0x9ac07f81bb111e 0x16dc02a83f10a2e 0x6e42f480650182 0x57c2848059000a)) (q (w 0x1504244811a81ff 0x383416e88510312 0x125c4298569112e 0x116c0b5811a82af) (w 0x8dc13b85fb1b32 0x21c40ab8ef7045e 0x279c1f8840b0476 0x21cc431865b004e))))) (q (q (q (q (w 0x3042f480ff10ce 0x142403280050372 0x16dc02a80590b66 0x16cc018400582be) (w 0xbba002c00502be 0x3ec45c180270266 0x21e043893081ff 0x7c08dc0650b7d)) (q (w 0x14fc01a8f2e82af 0xd603280e702ae 0x1e443a5873501a9 0x22145eb87db0286) (w 0x57e1c38d4a81ab 0x22ba0b5cb13004d 0x6ee49c89570296 0x1a0c3c88e951edd))) (q (q (w 0x11cc44289b10fb6 0x16ec0dd834b0f26 0x1c7c395422f8312 0x31c07680150076) (w 0x4bc09884e709d2 0x1cd45268577079e 0x383c4d883910f22 0x352c5ff8817101a)) (q (w 0x8bc09d8b550d0a 0x6242dd81bb0696 0x102c1008554802b 0x3f7c32d80271882) (w 0x19400a80f70202 0xd40ab85bb0a7e 0x6242cd4015800a 0x1b4430e90a28077)))) (q (q (q (w 0x7ec3df881709d2 0xd2c32d8027047a 0x229c4bd894f0202 0x55c2dd803b002a) (w 0x113200ac005006a 0x3c8c06a817308e6 0x24bc0c882fe806b 0x9f445d8010818f)) (q (w 0x6ac2a181470be6 0x125c3dd8a1705fe 0x2214220804681db 0x3c8c3ba8a0d0302) (w 0x23344b589051236 0x27546a3404781da 0x22bc181895681db 0x10243f44181921e))) (q (q (w 0x115443d88fb026a 0x9c20583d108a2 0x411448088990cb6 0x6047bc83330682) (w 0x5402481570b76 0x245a0c8c00500ca 0x25444628901006a 0x3de402480050296)) (q (w 0xc0c48b403580ca 0xeac34841ab91f6 0x13220fdc7550512 0x35c4d8887b08fa) (w 0x102c0fd813b1dfe 0x240447e865b004e 0x1c2e3420180ca 0x1ccc506801b110a)))))) (q (q (q (q (q (w 0x23143ba87730286 0x3c8c16681d712a2 0x6ac10083031422 0x16ec0c08f79006a) (w 0x19400a804902ae 0x1e3a003c191000a 0x192c2a5866505c2 0x105c2028764806b)) (q (w 0xdfc06d41ab87e6 0x240401a813b1a96 0x55c2dd81810296 0x1403280150092) (w 0x30d476e42018322 0x23f432d80270816 0x13a117c0651202 0x76c0bc8c57058a))) (q (q (w 0xc0c462892b069e 0x1c1b18201045e 0x19400a8049000a 0x1e0c881570a7e) (w 0x3c8c23182a50ee9 0x19543c5404f9422 0xd601a90d90276 0xd444e87d71db9)) (q (w 0x196c013804f1136 0x64400388991142 0x3de402480050302 0x5403281570b76) (w 0xb342378772800f 0x436400540359422 0x1d044d0878716aa 0xd448e823f0e8a)))) (q (q (q (w 0x253c1a0865b004e 0x1c453897b120e 0x1240ab85bb1ef2 0x1e0328005002a) (w 0x86c01386ff0449 0x7c25d85811e9a 0x1e00381b9001e 0xc42005cae91f4d)) (q (w 0x12c401384f90586 0x19402b89570cb6 0x15e0038056802b 0x3482034c34b00d1) (w 0xc4428541578962 0x64625880650586 0x245c4ac8d612095 0x8060c8802683b7))) (q (q (w 0x55c0ed82258cb6 0x8de2588286845f 0x5402b803b045e 0x3c200ac00700ca) (w 0x310454e82f105b6 0x15e2588bdf0e06 0x1c0c2588b3d0471 0x39c46f82e5062a)) (q (w 0x6ec4b2422f80ca 0x12fc2608c1c8377 0x6c18987b50942 0x50c0a08cc509d2) (w 0x11345c1819f149a 0x245c06a84731926 0x52c0348951118a 0x6ec1a5822f0202))))) (q (q (q (q (w 0x14fc2dd803b1852 0x1c0028065002a 0x2d1c33d40158312 0x292c3a283f31342) (w 0xee08081471332 0xec453819111dd 0x25ec1a5806512ba 0x24744b481891262)) (q (w 0x8dc00a8007000a 0x15a034c065000e 0x253c32d8027061a 0x56003801500d2) (w 0x12ec2dd821b0401 0x5600380150312 0x263a034c4b11b5d 0x25c4492800b02ae))) (q (q (w 0x546bd8007000a 0x226c0bc801081ab 0x23ec45d891f0842 0x41541f9825482f3) (w 0x41425881918cb6 0x1c0c47d891f122e 0x6420ddc0650092 0x76c2588987020a)) (q (w 0x6ec00581571222 0x19402480050e06 0x41540d584028323 0x41401385af0962) (w 0x6444a689050cb6 0x12400380050e06 0x35400a8d7b00ca 0x1d3c07883d081ab)))) (q (q (q (w 0x348427c80f18862 0x255c32d84b1004e 0x18820c8c7031272 0x15b41ab83bb0fd6) (w 0x139c2e38fa70922 0x268452387d1080e 0x1d143a087e917ae 0x23ec44c8999028e)) (q (w 0xd041a68909120a 0x23ec01d88988357 0x17da01dc1ab120a 0x51c3a282e71342) (w 0x6ac0bc8c291332 0x7320bcc0490076 0x4c418f85c70026 0x50c39a87770fa2))) (q (q (w 0x2f6468c87bf149a 0x1c0c03440138eca 0x4c0ddc3f300d3 0x23344b588a51236) (w 0x3de40d5803b02f2 0xee0328049000a 0xf44258874f0d21 0x196c01389e70816)) (q (w 0xccc1a090451202 0x5e60328015000e 0x12c43488d2101e1 0x196c01389e70816) (w 0x19438188fd1202 0xc0420781228357 0x171c7d385f716a6 0x1f44406812f0262)))))))) (q (q (q (q (q (q (w 0x2e8c3df8a4d0e6a 0xf5a091c1050eca 0x4014340825f034e 0x34841448d2d0756) (w 0x6ec091413193ce 0x19402481050247 0x4c425880f0834f 0x24bc32d8027060a)) (q (w 0x5e40d581a7129a 0x1438181910076 0x3540328015000e 0x196c258816a8077) (w 0x24020b5c95701ab 0x14091417981aa 0x5e4082816b1af6 0x5402480070076))) (q (q (w 0x3544a6417980ca 0x35601d800702f2 0xfcc1628bcf0ec9 0x12c403482df0d62) (w 0x5e61a081050e06 0x6aa0c8c1e50351 0x69e06a8015000e 0x69c08283410245)) (q (w 0x124003800502d6 0x48e01d8065002a 0x124003800502f1 0xd3c00a890512e2) (w 0x354091892f00ca 0x8a4266403b8076 0x1ddc01386cb0b5e 0xe44a787bf0cb6)))) (q (q (q (w 0x124082806907e6 0x25ec483834100ca 0x5400380050076 0x1a4431386128073) (w 0xb7c03287030aa6 0x1d3c1e8403b8962 0xec73680330d22 0x23f4013840b0962)) (q (w 0x124480814b0cb6 0xce2dd8c2900ca 0x171a01dc3410375 0x1f44097800102f6) (w 0x1efc526874b0e6a 0x1d945ec89f30026 0x2544462803b0682 0x30a40c080330606))) (q (q (w 0x14fc0248007000a 0x19401c85bb1ef2 0x12241934001802a 0x20c04b8845094e) (w 0x19dc73689f31e86 0x1a4013861707e6 0x229c1a0865b0962 0x44bd8907129e)) (q (w 0x1401c85bb1ef2 0x19400a8049000e 0x33d2007c00f0003 0x133424782930d06) (w 0x1a429a85af012e 0x14381821b004e 0x1940248105000e 0xb74007897b0682))))) (q (q (q (q (w 0x3cda003c0150002 0x86c0138a6f0816 0x16ec25d85811a7e 0x60008065000e) (w 0x19402481c701cd 0x266407f8924800f 0x255c3df81010e96 0x3e4b888d5115e)) (q (w 0x4112009c0c71139 0x3bc443d40158046 0x1ac48288991222 0x561a580148047) (w 0x205c6a38b5512e5 0x41dc48d40338f7e 0xf2c53583870073 0x14445040138026))) (q (q (w 0x1542d980650cb6 0x436401b403b8b6e 0x1d2c009803b004e 0x15400a80330f22) (w 0x16cc2db8007001e 0x62403280050002 0x1e4486c889a8027 0x196c40b8387004e)) (q (w 0x22746cb8b551a96 0x4c08088b11142 0x19400780230312 0x1c2db80550b66) (w 0x16cc01880050002 0xe453540138002 0x3c8c365822914f2 0xd04019874b0eee)))) (q (q (q (w 0x194139800f004e 0x4142db80550b66 0x1400080070026 0x1e00085b30062) (w 0x16452281890185 0x3e0dc80010b6e 0x4e49d81c51161 0x427200ac01520ed)) (q (w 0xfcc0138ac51482 0x2724011c65b101a 0x5407b812916aa 0x3ec11a84970026) (w 0x16dc02a80050312 0x42d980650182 0x540094033801e 0x30402a85b301f6))) (q (q (w 0x1940198f79001e 0xcc06180010b6e 0xc40dc800100b2 0x600085b3000e) (w 0xb141998f191af5 0x1ffc4068af90d9e 0x196c3dc8a4d004e 0xc424b8d470d0a)) (q (w 0x419a003c86710e2 0x8c367400f9b82 0x1a1400783331392 0x21944388005092e) (w 0xc4000887300ca 0x218c00380f71ef2 0x219c08d805510e6 0x217c0328865000a)))))) (w 0x78002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644825113),(2,1826905),(3,1117015317765685406),(5,309514329630174497402702463008),(6,98967590600851),(7,101167351906383),(8,164713282907300581937537245383196120678425),(11,53337808857393428150824410414122745871),(15,14966579315),(18,16711590002),(19,1425454),(23,186344384249795996759444005417430129130957529137692762),(24,15101280370),(26,156544512056350575145378800630730953269270),(27,12281446446),(30,10551947481160811274251),(31,1761313),(33,123709487816849),(34,11806461178467179749408),(35,167636614816232276568577280202873681534769242656940054),(36,14362787926),(38,1414163272303001611),(39,156546007458148055864755836975851614969878),(41,27808651527870649867649046),(42,16980386015),(43,9298276028465030750322),(44,15101321425),(45,148570638178068547569256185878),(46,16711950559),(48,1112489175263993910),(49,19647110820264355939172366),(50,1827031),(51,549711572403950893925779226763),(53,123707273224246),(54,14899601581),(55,38552115114963995452863679091697778710),(57,284745856294081232413839851546),(58,9298276029017134923869),(59,139102919172151),(62,963203790936997240536834424849),(63,203543699298621527954084307097896719574600089744842766),(64,5111783784385710838085011902947359),(66,86871082655759),(67,74961665822243225328312384),(73,794657),(77,123709487841437),(78,12885696545),(79,114859537981668596111482906),(81,136344676802615),(82,76171514159228068956643443),(84,1693472765024043064),(86,17833500702891379806879758),(87,7626485627222399406598216510439458),(89,1013416031378702360),(90,139101644169373),(91,10588976087196347531296),(92,63145348291007673556275872826944610333),(93,299616552598978336931411582998),(95,15839084711),(96,14362001441),(97,1117007069750673568),(98,1013430877135962272),(101,9298127374490807648380),(102,1400686012351053880),(103,9335115471219240435867),(104,2028471242300489109506482273075206),(105,916177787583101432530488442964),(107,309521584070576445756839034909),(108,9298280532066872762483),(109,303568262723264246737550568512290849808409),(112,136904164319346),(114,7870367244415686452791706793541649),(115,14362820694),(116,1013416029835198488),(117,123324084749819053097779250),(118,284753715345052498620337020950),(119,102816283836462),(120,623996742277463785947375509618),(121,1121519467081941136),(122,120410952949907),(124,56830298138663674387236916285111795743),(126,1116994968679555130),(132,8080511661237051899962),(138,389298149470488493894053819065873750753298),(141,123160269373598),(142,1121513967376064684),(144,1121518917124546729),(146,52174531559270023069093006316749070382),(147,1135012671697158205),(149,136905708339384),(150,623996740063656284287564177478),(152,9335056923873657610399),(157,138553432170620),(159,8191178623127032930451),(164,14942272559708702466054),(166,41210489731766357379974837376227991574),(167,609132393718567844382959091827),(168,8191142586083542483083),(171,16980328562),(172,14564114486),(173,1013430323420323997),(174,999920078253432971),(175,309521584070535900715809177632),(182,136905708290262),(183,864776900026048537),(184,8043618185727237677083),(185,3383607),(186,65894353213230434428870807),(187,981886983951990811),(190,16980058281),(191,309519768837001462063827247129),(193,1704105),(194,999917328266477718),(195,16979959863),(196,1581239),(197,19647258430245742634549270),(198,299610809352780439751368302624),(199,1139547058120007795),(200,106115422740637),(201,41875712444584986988392238206501191712),(203,11584848044704326213661),(209,139104865689814),(210,1013412731167154326),(212,106115422748829),(214,93469159858222),(215,37783211944482009621430304),(218,123149664657432),(222,136904164368543),(223,19647221500728248306376718),(224,3579082731498452017181),(228,86871082803233),(229,16711934136),(231,118208171581585),(232,123158188490785),(233,86867928424478),(234,85771571175457),(235,299616248301339463385859964953),(236,549711876443429936478341513354),(238,4543559367467640591516067615203354),(239,14966661199),(240,623959260079304414858322509841),(241,8296436495377361965758123587502114),(248,119861197004935),(251,12987647338109561602080),(253,9334921796091948982326),(258,91819019944070),(259,94018043199622),(260,98416089710726),(261,124804368777350),(264,130872676851656352961331255),(265,14905419600110310195234),(266,9150693046683383709830),(267,95117554827398),(268,99515601338502),(269,123148456697881),(271,5111553493986764110345656603181088),(273,36574286156377732552253472),(274,8228229742209211973711),(275,2900067),(278,1324083581899038726),(280,614074478816242221452488007712),(281,129362183930170934248792090),(282,105563720106017),(289,37783174906860529969782809),(290,67797768039999964398932169738355474454),(295,869290946961080462),(297,12282355727),(300,309519768837001461512527880214),(304,12953518113),(305,1139516821214765216),(307,1342097980676988938),(308,39187627820239607358676298457290181064915926900746),(310,549711574027440012797687259251),(311,837756398619541537),(314,407816917995091807299648025379150754333373432673884357343122643214346),(324,2072764),(327,217903744039531901117022855190),(330,93702597957880921314410536),(331,309521584070576447957741535264),(333,284745856257174233466464870422),(335,6369444173129812637842476311650351),(336,1116979575516766238),(343,2072745),(348,156546007539287597799713708712786114355226),(352,247607352588871974385875222562),(356,11585073224685896048666),(357,1013409982253522998),(359,136901480063151),(360,8191142586083542515857),(361,126034796857414182844719159),(362,6863004000285063077946),(364,7626810007714493832351594782195768),(366,12214255649),(369,13758832809),(371,1349350269887736214376938461898709597021224982),(372,770202957992124550),(373,14942407690241203429452),(374,6288101630491383426676629151612953),(378,5866771765802547855384),(380,299616248522722925113529073690),(382,1433773),(383,299616249482075199291347124249),(385,240186967199484578607015387161),(387,5111781306087595994004788444061743),(388,1823976541990764550),(390,16980336754),(393,1841990940500246534),(395,583966414772609378673503750622413647503383),(396,136904298946720),(401,36574286205931623916617783),(402,1012721393541430119660534218762),(403,14228750536),(404,9113533846159560491159),(405,1805998431794724936),(406,9076784491345179459782),(407,12987052816778924843040),(411,123617129618052973334986786),(412,9335052403229385285789),(417,139103053766856),(419,113648177610738081756774490),(420,11806461178465904492561),(423,16980123835),(425,67102319806644185816260750),(427,1824012830304206920),(434,124258371403944),(440,1121520566325100658),(442,1747451636638908488),(445,106690950599804599530684447),(452,1837523629186318408),(458,1751918947952836614),(460,1769933346462318598),(462,103372308143959300899389462),(466,37783175050993312446734415),(468,16711688367),(471,708156714351824009264122552334),(474,15089702383366206349318),(475,1135043459768008818),(478,1116994968142667834),(484,11806479192865622130736),(492,490938543972614188),(493,14942425704640249831496),(494,15053106169082507141192),(495,14351814606019314769930),(496,14351832620417824284678),(497,15052993577442286829597),(500,16980582593),(502,1670888794243072032),(503,139100301918286),(509,76171477202684576669786159),(517,14362730665),(522,819734300642762767),(524,1010265462141132823407404638240),(525,2535548817784198423395765091368994),(526,1819479540909793286),(527,16980320457),(528,4543799557759496850596632258363447),(529,9187586561771992162464),(530,1139534963223773358),(532,284753715345052498618726211606),(534,517249969361716922252418954640481151582236),(538,16980320460),(541,1116971880478400527),(543,10884029392041627942946),(545,299616552193190517850000261152),(548,123709823836320),(549,8301872602766084071478),(551,121510733349021),(555,136904768757977),(557,105563720744993),(559,113644782990942621395509276),(560,123155771564063),(562,7626953570371634206016490975977494),(565,139103053611165),(566,29319845736435318991872026),(571,139103322202272),(573,68009973429076835031007376),(575,1818738),(580,1646737),(586,1841997539315113994),(590,7505328435577908255056601729613842),(591,2072777),(594,981886975428763675),(596,981886983817388059),(597,1013406134097363089),(600,1859698),(601,139103322177696),(602,67103463626397585247453299),(603,121510196109427),(604,98968060395688),(605,123158188507169),(606,136901278662824),(612,869287097595772944),(618,123709286916241),(619,9298276011972557537436),(621,15571099860),(622,1819518574713471015),(625,3579439765654531617179110517549393493321203744),(626,1013431426622922867),(629,537320987417808517285672173590),(631,1139545411000402128),(632,1116993322700849286),(633,9150449853955188408377),(634,1013412731167154318),(639,972895731106496662),(641,123698749366295),(647,1108009767241400434),(649,309520072249075010235386822685),(653,477879613958434222971333853206),(663,777520042879117319142489129015),(665,8191340768109532520602),(667,123709890977992),(672,123709890822301),(677,11807055684404653776928),(682,810742502202261534),(687,1139547059865100403),(690,15571099793),(691,98967791927438),(702,86742604520875811462660118),(704,123155906789409),(705,123709957603473),(707,710606902247952746125117874198),(709,2023538),(712,1008908580776525857),(715,8191340753263441207435),(720,8228211727812112277672),(724,8191223659673062449291),(725,16980181180),(738,12987052816778924777545),(743,139103322218657),(745,1761439),(748,74357276834540539056701554),(758,37783396492984790827851801),(759,14899667058),(763,206716307021912),(764,1013430323420307610),(775,98967590600871),(779,124259176669353),(783,123158187483160),(784,197919140020264),(790,986388381602930711),(792,14564294770),(797,139103791808700),(801,62478746290120709115673485226734583862),(804,200118431744044),(808,136354474958935),(809,1022573837773095336522956595222),(811,968361891486376071),(814,27112620078),(821,309521584070553915114050027549),(828,1851597),(840,819754099772031030),(843,1139547059865198707),(847,1013430327044579443),(848,2332717292596215017449751683809312),(854,9335169523759611019379),(855,990912328639144095),(869,11437526309087280939033),(880,5111781306086415285306425451429943),(884,14698602610),(890,1761394),(892,105562780213279),(900,106394770402113081007939616),(902,14315123789751604543522),(905,1013413282802032797),(909,3547451),(913,9297861641219789971484),(915,3481873),(920,3449113),(926,4021809071424283148322),(928,3383583),(932,3514655),(933,3547423),(934,14499591230488700059682),(944,9335169518261918613619),(945,3383599),(946,12618009843414642122777),(947,74357129242571347149774963),(953,16926990841650492131688462),(955,3547447),(956,3383611),(957,16577380438),(961,14020088512500852293692),(968,3547457),(969,2072784),(976,1135043453391888462),(977,247603725700719154157431570448),(978,136354475982937),(979,12618009843415447429145),(981,3383631),(982,1139547060267753587),(983,3481935),(984,3187027),(990,3514711),(992,106115422855322),(995,3514715),(1004,810742502202245148),(1006,1139547059932266611),(1007,3579064710499651502097),(1014,999917878961684615),(1018,986403780672577695),(1022,6899902026121064046707),(1023,3416435),(1024,3449203),(1028,8195009592078595277545054084071458),(1029,11585118278274758623261),(1036,11806208973589243494429),(1037,1810637),(1039,1666526483470770226),(1040,13909362977973501091862),(1049,6899902032168378056819),(1067,80273610948632),(1083,11745435790),(1084,1794263),(1094,777502511240898437642916806682),(1108,1139547606466412574),(1109,1013431425616298014),(1116,819735405792378934),(1118,837749804301860922),(1121,75263971203753460492591283),(1123,80273610948686),(1124,299616552599018869327990562838),(1125,1008918480341524624),(1127,981864992377716826),(1129,1008886590141939808),(1133,916113412467674390415538610231),(1143,15033811040),(1144,10551929453568162258958),(1168,837768498281513018),(1179,9150598470542459920441),(1193,96218408804497),(1194,96218610131089),(1220,8191345281051921670291),(1227,9150593972441799458873),(1232,3449209),(1234,37781108803955435071840278),(1235,8264979067335235330075),(1238,26599578134303431016497166),(1239,106390084357094681826557981),(1240,36574286124865180886564896),(1241,986376289995956359),(1244,3088695),(1246,37782916774043986778521632),(1247,36574286084320138245832736),(1248,104576326557677776622018591),(1255,86441553801713007995387935),(1258,12654984380961251581974),(1261,1013406134097330321),(1263,11437526296992653131814),(1267,14631166125),(1271,309514328670813196232205615135),(1272,1013416029701980302),(1274,8154325639884241059904),(1278,16980394186),(1279,19647258394216945615552526),(1280,309521584070576447957808676896),(1281,1818839),(1283,76168193357941247314985006),(1286,3514721),(1287,2892097),(1289,1013431976446206112),(1290,3449143),(1293,309521584070549411513952870417),(1294,4503237210805494513561964932472890),(1295,3383643),(1296,124259445063818),(1298,3416379),(1299,37781108803955435071840270),(1302,1134987379708313724),(1307,29319845722916825407553568),(1308,36574286156372784414244886),(1309,16980246729),(1315,3449175),(1317,26599578080260235488083990),(1318,3383639),(1320,26296202859679909463449626),(1322,309512515282083774287235506198),(1323,36574249186331140179812377),(1326,9150593984536427307062),(1328,3416445),(1329,136904164516009),(1335,12953493537),(1336,86446239720557494717898774),(1344,837755296960430113),(1349,3416411),(1353,8302030243596516425758),(1356,11745353863),(1360,74051171000361621890990112),(1362,12885426223),(1363,12886327360),(1364,19647110820264355939139598),(1365,30225064158939170161885194),(1367,849264650346164774728439889952),(1368,3874140543242767532066),(1372,1135030266030686301),(1373,13557538989),(1378,3383667),(1379,37783211994006760236449824),(1380,37783211921949166198521888),(1381,2040030),(1383,3039543),(1386,102816753819802),(1395,9298275992726473170974),(1397,1860050425496748082),(1398,1117015859333111863),(1399,16576872534),(1403,12617964804669589348383),(1404,13651153631026661179442),(1408,136343804387383),(1410,96218407854095),(1412,9298167939323516395550),(1413,309521584070553912365539541018),(1414,15167873163),(1415,9150404801458388541468),(1416,129757406134416),(1419,16980394154),(1423,16980541660),(1424,123709823377553),(1425,7084369466306188484638),(1428,309519768837001462063827255318),(1429,2398324455051618361358),(1431,139104060407989),(1433,11585073225236054728730),(1434,1139534415279677597),(1435,15839396041),(1437,11678236702),(1440,1013416029702013078),(1449,13872496542762007986201),(1450,113643639274792352479641625),(1453,12953493664),(1458,9150598492536249622688),(1469,12550758446),(1472,999919527894032538),(1476,309504657042854804172140847118),(1478,693282995252667918627511648273),(1485,36574286084320138514333728),(1501,86871888756769),(1502,7674746346958362910860),(1514,16926990841650492131721238),(1515,29319698112917294823981078),(1516,26599578080272879938953242),(1517,9297870661063897899023),(1520,12987052816778052313120),(1523,16510574751),(1525,42041297796418856933272514776873041942),(1526,118761685508231),(1531,9334921799940508549144),(1532,139102986281117),(1545,10551929453568162258970),(1546,65894390138245978464043143),(1550,36574286124867380379582496),(1554,968380033428332691),(1556,10604134430),(1566,139104060121269),(1569,36574286156395326617550880),(1571,11437373169657520209951),(1572,986404327542382734),(1574,9150566944792560541789),(1576,12952510521),(1578,1112512817314529440),(1580,86446239720617418101612566),(1581,15839338641),(1583,127556302250144),(1602,1013430877135978650),(1619,34760233285634986286137366),(1627,12765709898993713274909),(1630,139103389302988),(1633,2072825),(1635,13624500393),(1636,1818807),(1637,1121531562716274869),(1646,7084400993155331350672),(1647,123709957996704),(1652,9076798001593969664135),(1654,11745239175),(1661,13288988841),(1664,1933393),(1669,11806479192865622130720),(1671,11806479192865622065184),(1675,1139547609687875765),(1680,16980394202),(1684,12987052816778589241376),(1686,2072808),(1691,9187523506429003997359),(1694,1008921229187932304),(1695,8265010634868321919009),(1696,96718677800160054364004384),(1699,12618090910408166268950),(1701,309521584070535900715876286496),(1703,8191178615430451511443),(1706,1121523862846480534),(1712,1135026959375114318),(1713,16711925943),(1719,106115221414033),(1722,1116992769119412278),(1730,14020088505352482938909),(1734,11806479223652350337056),(1740,102816485294234),(1741,11745444009),(1746,103916131229846),(1752,8191201148272062488730),(1757,98416425255046),(1759,837701420219359255),(1762,8043748777478558138458),(1764,37783396492986988307603485),(1765,968376734960574611),(1766,2398328957001978265617),(1768,36574286205931623916429337),(1769,11437499272096421175334),(1775,8191142586633432572043),(1776,871585959133831136440144814112),(1777,12617969311018801094687),(1779,837756402579128347),(1784,26296202859679909463449614),(1786,986391134678106271),(1787,8191142586633432514695),(1789,1589834447854518322),(1795,864790096045736000),(1797,76169411027718040785748122),(1798,37783396492986989851140125),(1799,36574286124867380446691360),(1808,139103388950701),(1814,824252750724522122),(1818,968370137823658119),(1829,1017933375103950986),(1833,76170628670473784838586524),(1834,136902151053472),(1836,1134992873239355453),(1841,11745288327),(1850,16980345013),(1853,10603585566),(1856,1134986279256858705),(1864,16980541628),(1866,16980541501),(1877,123158188392481),(1883,8191178615430451536019),(1888,12802603403636021887036),(1889,11585046203638290464813),(1891,648584872768233488),(1897,114852565094406981922807837),(1898,1116991675178483832),(1903,11745468582),(1908,14698602679),(1910,74961702850856957110714528),(1913,124806650757288),(1915,1117010367815032890),(1916,9150566931049000927325),(1925,8043618171438351753274),(1926,103367622207080622914215958),(1928,3579060206902842753046),(1934,986391134476779675),(1935,1414234198319259698),(1937,11437499272096421175318),(1939,1139513522210095258),(1940,98967590600728),(1944,98967590600782),(1947,98967791960232),(1951,117651435413527),(1953,1008905284121591904),(1964,8302034751047320739985),(1966,94911671369464737698267180),(1969,197919140159528),(1971,104576695600647841765384221),(1973,1013416029702013070),(1980,117659959279639),(1981,8191142586633432547473),(1986,16912449583),(1987,842273747645841542),(1988,136345952133198),(1996,16711655597),(1997,75264709114048804917002408),(1998,9298167937122211668057),(1999,75264709168096400438378680),(2003,12987070831177367224352),(2016,139100301918255),(2021,8043744286519219970071),(2030,9150566947541339070491),(2037,136901748449453),(2038,1116992768381034553),(2039,9150593984536695742522),(2041,111829881506892948957519927),(2047,10551803340134145040398),(2050,1139535513248047272),(2054,6936818045460759527558),(2056,10551974491763392094230),(2062,12987624799770459734048),(2066,6862837367098044964922),(2067,1135043453861503065),(2068,9298023790046486437952),(2076,12482723887),(2079,66526426882126),(2082,136352328237113),(2098,856730677555863145197710762062),(2099,1425487),(2107,309521584070549423609117614102),(2113,10551893412126692392977),(2117,309512515282083774287235506190),(2124,2039981),(2130,284752505349182113926925770781),(2131,1400667868462891030),(2138,86446092128651529427345422),(2140,864791189852258327),(2144,11437499272096353927190),(2151,12765664863547799822362),(2156,11806758476516061282336),(2159,1116998272918601785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522864 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c0138253033d 0x19443280050cb6 0x4e00081b510d2 0xdec0cf84670b95) (w 0x119427340158b0e 0x8e4d08a15148e 0x1400a801310b5 0x218c429806510ca)) (q (w 0x1c2d981b510d2 0x3a009c00110be 0x218c0328f7901ee 0xabc1b040338002) (w 0x4c3258033187a 0x3e199800e8067 0x9c42e879121b1 0x196c1c388170073))) (q (q (w 0x1a140078d4b0d9e 0x40da8871000a 0x3c02b9066801f 0x3dc7bc80330276) (w 0x1c2d988630026 0x1e000885f00ca 0x1c00f85bb02ad 0x16ec1128862801f)) (q (w 0x4e0008007003e 0x2c32d80390fb5 0x411400788731f4e 0x6d443188670026) (w 0x1c2db85bb10d2 0x1e000800510be 0x1c2df813120cd 0xa22005c05500ca)))) (q (q (q (w 0xc340c782af17ee 0x218c00080070016 0x32dc074400b8002 0x351c3dc8a8b0186) (w 0x16fc02c8031092e 0x219400288531ef2 0x21cc003818900ca 0x3e000800b10ce)) (q (w 0x102c25880f11e6d 0x7c32d802713ce 0x1c0328703001e 0x7bc415400f8016) (w 0x11cc23e88510186 0x21c41bd85cb135e 0x4e429818910b6 0x34fc53781df1e51))) (q (q (w 0x16cc43480130b02 0x194432800b10e6 0x3c2dd80050002 0x60008863000e) (w 0x1a8c2a88ad51f3d 0x403287031a2e 0x230c19340078b66 0x3e0e580008017)) (q (w 0x18ea009c1950235 0x123c4d64033883e 0x402e80128073 0xee02e80008027) (w 0x24aa028c2cf0001 0x96448e405581b6 0x4ec02a83031262 0x332c7cd803302b2))))) (q (q (q (q (w 0x400287030c46 0x39c08080130b66 0x144019c21d00ca 0x19409085a080ab) (w 0x102c1ae800e80af 0x194000805500ae 0xcc08e812a801f 0x188c03287030442)) (q (w 0x426400040338002 0x5fc661813a80ab 0x12f409089010676 0x196c48b803300aa) (w 0x1940078027154e 0x34da007c0130002 0x20407940338c46 0xcc013865b0c46))) (q (q (w 0x4032800701b2 0x3fac25e40078b66 0x1c00080650816 0x20202bc013001e) (w 0xcec6e6883f1986 0x15425e81211202 0x196c4a586230202 0x1c02b8027154e)) (q (w 0x4c0008065001e 0x1c0128000800f 0x143c005802e801f 0x10cc2ac863106e2) (w 0x1c0c07084b106ca 0x42d9853f0d8e 0x154798400b832a 0x2c013865b01c2)))) (q (q (q (w 0x1c0098001001e 0x3de419d804e800f 0xb3c453889b1132 0x29401384570066) (w 0x884311865b1152 0x1944518001000a 0x1552005c01f1142 0x196c013840b2132)) (q (w 0x403288a10016 0x1c00f889d003e 0x194381816c800f 0x1c000800b8962) (w 0x6f410d8026800f 0x17400380010976 0xd640e540078002 0x2007c0070002))) (q (q (w 0x426425e401394c6 0x1c000800f0026 0x3dc6aa8f78800f 0x216a007c00100ca) (w 0x196c00a802700a2 0x40028623001e 0x214c032886510be 0x160038863003e)) (q (w 0x9c20590991e51 0x218c00080650cb6 0x187c4348005000e 0x16000800b000e) (w 0x196c005c3a9004d 0x1c002800110c6 0xc243ad40018076 0x25a2003c22d000b)))))) (q (q (q (q (q (w 0xf14092400f934e 0x84c1c180e48027 0x67c0878309072a 0x1f6c3c8874b0692) (w 0x1f7c2e581410286 0x242420a883708fa 0x244a00fc901116e 0x4447f78917002a)) (q (w 0x9609b8052802b 0x4302017ce750aa9 0xe9449340338222 0x39c48d89171fde) (w 0x14608884288077 0x1ac4828f6710f5 0x3be4088802480a7 0x2bda012c90f111e))) (q (q (w 0x1f1c1d7805308de 0x2014401874b0f7a 0x125c01286850cde 0xbac028887a80a7) (w 0x1562b985751e16 0x1f8402a8ec1219d 0x12a409385f1044e 0x9624b802500a6)) (q (w 0x14e088814d1249 0x383417c806b10f5 0x10844924055870e 0x84068405791f6) (w 0x378c18f85cb080e 0x50c0b98a0d09d2 0x1e1c3c78aaf0af6 0xe1c6a0818d0316)))) (q (q (q (w 0x7c4874059867a 0x39c47e88fb14ba 0x22bc5c4884c803f 0x144402c405d924a) (w 0x11f405b908280b3 0x1a6487883700cb 0x260a040c43f0529 0x2cbc77940978bee)) (q (w 0x192c69080a597f2 0x42f740b7855e 0x263c1c38b328187 0x219a063c939121e) (w 0x332206ac92f038a 0x1d423640d98002 0x1464134407592f6 0x28342e385c5007a))) (q (q (w 0x1e1c3c782d50e82 0x61c157854b1242 0x9d201ec8bb123e 0xe4c0a2851d0a32) (w 0x2b242368e0f0722 0xf449386850ade 0x244c49288fb09e6 0xf648e891f1176)) (q (w 0xabc0c38c4d1da9 0x36e4bd890f08da 0x2943ec818710f5 0x11b42b485711cea) (w 0x77448340a58c96 0x51c69082af014a 0x36401e814701b6 0x374c1238080814b))))) (q (q (q (q (w 0xc5c3c78775079e 0xbe45ea83830702 0x261c48882cd067a 0x196c236856f11ba) (w 0xe1c17c40db828e 0x36c4be890701c3 0x15bc23640db828e 0x3a6498893b01cb)) (q (w 0x51c052807501b6 0x65425d80d9007a 0x20e43a09082807b 0x173c25940a58f0e) (w 0x3bcc21a80db9cea 0x348415781870f5a 0x1b3c3f38f6281e3 0xafc4d0874d0d9a))) (q (q (w 0x2aa43a282c7057a 0x20e404190831656 0x140c6e880e70086 0x3ce45d891f10ba) (w 0x3cc43e8f0b0cd5 0x13cc07889270d0a 0xf4489892511f6 0x181415940f381b2)) (q (w 0x2aec696843900be 0x39d438086910522 0x10d407884b30b9e 0x192c69082af0f5a) (w 0x3ee32d805f804e 0x3fe4c7824310e1 0x452080c939121e 0x3b4c24d88270e96)))) (q (q (q (w 0x244443d802500aa 0xd2c19e806b116e 0x5c8454025828e 0xf2c45b891110f6) (w 0x5e0a3812705f2 0x1ac166850317a9 0x4040a38025002e 0x23f40eb885e802f)) (q (w 0x51c07d8101002e 0x5e01e80d901e6 0x5c0dc85830df1 0x39a00bc001007a) (w 0x217200ac91d002a 0x249c2b781c10022 0x249447d84f302ae 0x30c48e891f1176))) (q (q (w 0x5c0ab4011802e 0x241c0728910804b 0xb9c37a8f9c807b 0x39a02ac98712fa) (w 0x396088806b8dea 0x51c0728a5500a9 0x1d401e80e9067a 0x30c0088147004a)) (q (w 0x4600b8031002e 0x5c00880310975 0x61405a4011832a 0x3dc7e58229110e) (w 0x1de47918dd3032e 0x152c779878702e6 0xb346908187055e 0x5e0008905067a))))))) (q (q (q (q (q (q (w 0x12941da83dd0859 0xbe420884c314c2 0x2e6c5648789021a 0x350459483870446) (w 0xcf400b89730d0a 0x25ac46680d9120a 0x1aa00bc9711236 0x30c48280e500b2)) (q (w 0xc40ab896912e6 0x24bc4b880d5002e 0x44466896b1236 0x255c2a589008023) (w 0x35044ac40179256 0x24ac48b89571202 0xc60008704804b 0x294407380558d82))) (q (q (w 0x5dc48090df059a 0x3640088195122e 0x1ae6e8885c80b3 0x166000805908fd) (w 0x8d203ac00108fd 0x4402c80c3832a 0x1d0c36482d28023 0x14602889cf14a2)) (q (w 0x16623a857b0b91 0x66c5f083b507b9 0x28342e48831108e 0x119c04680830e82) (w 0x343c4ff87870f1e 0x7418440d5870e 0xd9c11382ad0fc2 0x158424786730cde)))) (q (q (q (w 0x27fc09981430282 0x2b143b18741033a 0x39600083cd0f0e 0x914069c22701a5) (w 0x6641da87e30f6a 0x39404582a906da 0x283437785690aee 0x1de45268ac514c2)) (q (w 0xf343c387890f1e 0x1cf2045c3870a7e 0x1e1c37686ef1b1a 0x3963a1874114c2) (w 0x1e3c4908a0d03ed 0x3a62a582af00ee 0x1724238842b1439 0x14143d58a0d07e6))) (q (q (w 0x3dc3c3878f0fda 0x43608aa9079e 0x106c558844281e7 0x3ee4d8851d0722) (w 0x40631083db0fd5 0xafc07d82231592 0x142428e80f3057a 0x249c34289b1002a)) (q (w 0x249445d891f0022 0x11f404184f311f6 0x11f4074891d122e 0x249447d891d1072) (w 0x3a606c8011122e 0x2c42079c10d0611 0x3ee008855f0c96 0x164390828300e1))))) (q (q (q (q (w 0x28341ef83690156 0x1e3c0a187790e4e 0x1744ff87870f1a 0x11f40df83871a1e) (w 0x213421d898f059a 0x1c60ca88d9121e 0xe2405584470b91 0x14641da8727141a)) (q (w 0x4343c6878f0a3a 0x18c55483cf03c2 0x261c4278e81067a 0x34a055c91111ba) (w 0x8343d983250fc2 0xf64195838906ae 0x2f840a185770bea 0x6743c186ed00b2))) (q (q (w 0x1d045628a61141a 0x343c3c387890f1e 0x2ae05583870d0a 0x2f6c070819901a9) (w 0x65403880ab082a 0x2ae0a080f280e3 0xe1c32e8779009a 0x1e1c16680e11652)) (q (w 0x9448090df12b2 0x14fc03888c512ae 0xf7c03e40718022 0xcd43c0870d0e92) (w 0x1f615f82bd0026 0x35613383090ebd 0x2ca44f780f3821a 0x1740a1814100fa)))) (q (q (q (w 0x10ec4c782cd057a 0x260c46c890f109a 0x2b3c14a405d832a 0x28b203ec75b1012) (w 0x14243f68501095a 0xc2402081430fbe 0x41c08686c100fa 0x37c43b980e701ee)) (q (w 0xb3419e82bd057e 0x244446e8987109e 0x57445c40418002 0x14041fe84ad089e) (w 0x436085050fda 0x29741a28d4a822b 0x3dc43d8115003e 0xafc07290831ffe))) (q (q (w 0x22dc0ac8837057a 0x3a41c380d90022 0xf6c03e401f8d0a 0x94420881ff04fe) (w 0x27bc6a58ac90be6 0x7c166833d0446 0x4402083870d0a 0x3a407d807100ba)) (q (w 0x664594401f81b2 0x10545ed833d01c2 0x1c402e8195003e 0x7e06c80e901f6) (w 0x2ca432e81430155 0x240486f895901c2 0x1c402e801f118a 0x7e07d80e901b2)))))) (q (q (q (q (q (w 0x130c2088a610859 0x2b2411180418f12 0xb346a08a271a96 0x265c04183870d0a) (w 0x253c422897d120e 0x22a02ec97512f6 0x20fc3d089590576 0x7c32d8951118a)) (q (w 0x14fc07480fb00ba 0x248200fc0d90022 0x316c1a18e75055e 0x34a02ec64b00ee) (w 0xd5c1ba87e10f62 0x1b3c02c8be10a32 0x138456289a1141a 0x543c3878b0f1e))) (q (q (w 0x247c008853f079e 0x2494342891d122e 0x14741288100802b 0x1a146a58ac90446) (w 0x22e1ee85c880e3 0x9441238dbf1471 0x22ec48f80a70f46 0x196c49383930722)) (q (w 0x249c342801500e2 0x23ec279891d00ba 0x4448f8917124a 0x3b5200ac01f01b2) (w 0x243c03b8071855e 0x241c52e8c428157 0x38843018601065a 0x34b434884730c3a)))) (q (q (q (w 0x196c01382af0f26 0x4cc05582f91202 0x1a0c268837f0ac2 0xc9c58f8e750e02) (w 0x192c34b8c5b0686 0x11c2055c0010abe 0xf6c046847907ee 0x19d411387e10612)) (q (w 0x15842b1848f0856 0xf62074c0010ad2 0x1724262828508f2 0x3a451b86ef137a) (w 0x2984506836900b2 0x5043bc87ab158a 0x1e243c781330286 0xb3468780730f0e))) (q (q (w 0x3a43784073870e 0x1ebc400881d0516 0x1dfc3be87790f46 0xb341268013066a) (w 0x5040a18133070e 0x2ca413f80f28027 0x50c0a0801313de 0x1272009c073059a)) (q (w 0x1f8c3da8577044e 0x119c08383130b92 0x66c6098089011a 0x1d245068801033a) (w 0x4c06387810efa 0x263c46c89830a7e 0x255c32d890f059a 0x1f843d980d28027))))) (q (q (q (q (w 0x190c1ed832b0a22 0x1e0c02c8be10aee 0x2b1453089a1141a 0x1e1c3c4878b0f1e) (w 0x22a039c6851212 0x22e0468467076a 0x39c52e8643065d 0x22c0cf80f7022a)) (q (w 0xdb45f0813510f6 0x1d2c38d8a0d1342 0x1bb441388251046 0x9343d1828b04fe) (w 0x1cc6c68d0f1a16 0x56448883870d0a 0x1ce29f8909116e 0x40ae81d90a65))) (q (q (w 0x18c582888c8117 0x614227808b0266 0x8a407b80e71122 0x277c7918c47032e) (w 0xf3c3c381730ef2 0x18e000833d059a 0x20345f09027015d 0x374c3ba8173141a)) (q (w 0xe0c1c087a3048e 0x261c46e833d014e 0x9fc184807c8117 0x3c8c1b4801d048e) (w 0x1e1c0b9877913be 0x50c0a0808b008a 0x261c46e833d059a 0x223404480d480fb)))) (q (q (q (w 0x1dc43a48a25033a 0x1e8c1238dd30eea 0xe0c1c08107021a 0x18c03e82f917aa) (w 0x9c05388dd130e 0xf72031c33d059a 0x43428e85f30626 0x2b240a1814103fe)) (q (w 0x27bc5948d4b0446 0x18c1c3868501c2 0x196c03982cd067a 0x29c00a80ab0026) (w 0x18e00880d9003e 0x2be428e857b01a1 0x352c5648143021a 0xe1c0708b29158a))) (q (q (w 0x1e844ac8787059a 0x2314012890121be 0x29c009806312a2 0x36400f80150156) (w 0x4d402040138022 0x35046a582231592 0x265c1c3868501c2 0x25d44bd897d120e)) (q (w 0x7c00a80ab0026 0x1d4008853f01b2 0x43c01c83b68027 0x162c09983e10bb2) (w 0x2ca200ac0010962 0x444011401f8222 0x2a9401b80868047 0x2f6201cc013032a)))))))) (q (q (q (q (q (q (q (w 0x118c2338375002a 0xcbc69480590aee 0x23f43168f1106f6 0x39c2888aa5006e) (w 0xe418686e91276 0x244c49988bf0022 0x4c49589311272 0x5643c80108027)) (q (w 0x223c4c7843b144d 0x14dc2c7858d0912 0x162431284da8073 0x39d403840418a6e) (w 0xb3401c80ff00ee 0x321201cc925121e 0x1d142478c130266 0xef442e80230bda))) (q (q (w 0x1740524023924e 0x23ec08880230a96 0xe402080e7122e 0x4400980d910f2) (w 0x122c66e8c848047 0x2c7c38085e109a2 0x11dc32586970fba 0x7c448405d8002)) (q (w 0x39200fc87b161e 0x6740df82bd057e 0x1a142458415106e 0x22dc0ac89110bc2) (w 0x49c00f813505f2 0x11bc096401f8002 0xb345948df112b2 0x7c16590451e7e)))) (q (q (q (w 0xe4020802300ba 0x44009887901ce 0x4e03a80d9032a 0x145c01a401f954a) (w 0x44449c885f208a 0xdc00a80e711fa 0x4c4958913003e 0xabc7a1401380ea)) (q (w 0x4a00ace7517f2 0x31200fc1950976 0x163c0dc86f90916 0x4c00f819508b6) (w 0x146420c40118022 0x4e02c8be10712 0xcbc1c5833707c5 0x101c51287d11666))) (q (q (w 0x2f645eb87430e82 0x144409a90a52022 0x4565401f8222 0xd61da83888047) (w 0xa2201bc0011ac5 0x7f40034039884a 0x3d6429b40078492 0x7cc2fc40418bc6)) (q (w 0x40fa804080b3 0x50400383208083 0x42d2003c2cd1e46 0x107202ec1950312) (w 0x101c010844106ae 0x13a42e585c70926 0x2ca031c9ad012e 0xdba038c3330682))))) (q (q (q (q (w 0x8ac2038441006a 0x13a42e5832f054e 0x285452387d10066 0x1d143a08493144a) (w 0x44447889ad0e86 0x3e201ac511059a 0x113c3ba87490f7a 0x21415584890642)) (q (w 0xb342888883006a 0x24044ab801f0222 0x62432d8951118a 0x21ea00fc001032a) (w 0x7ec264891101ae 0x1224676840319f6 0x29747bc806500d2 0x6540c48901121e))) (q (q (w 0x92403140358b82 0x285452387d10066 0x1dcc3a287411342 0x18e166811111e2) (w 0x6400d90a70641 0x4cc304806e8033 0x1c1428d82b7056a 0x18c03d80010222)) (q (w 0xd4328801f004e 0x1704073801f004e 0x44414785ca8037 0x245c47d8fef06f6) (w 0x39c0c485c10036 0xb041c5805a8037 0x2e3424c846300fe 0x4d432d89ad1496)))) (q (q (q (w 0xb247bc885b1aea 0x1d1c51287310e4e 0x17409a87430e8a 0x112c20a883710f6) (w 0x22dc48789070082 0xf0c0ac89011212 0x7e07381950312 0x75c09980591bcd)) (q (w 0x196c4ab894f10c6 0xa043a64035832a 0x50c026836f05f6 0x92411687590732) (w 0xcc27481fd0042 0x268450a8a47012e 0x1d0c3a28499144a 0x44447889ad0ee6))) (q (q (w 0x163c6f34021859a 0x13a4247846f0ac2 0x1c3ba87bd1bc6 0x640ca81330286) (w 0x1e0008111059a 0x292c5ea846f0145 0x841668111000e 0x11bc52b8868800f)) (q (w 0x84003894f12f6 0x40fc4ab4007806a 0xf5c0f9888e8033 0x3b1a010c33300e2) (w 0x846f8843b0106 0x4d432880410032 0xb3400385090a36 0x1e073801f0222)))))) (q (q (q (q (q (w 0x1d1433689a116a5 0x44447889ad0ee6 0x18242b2401f8682 0x1ec04182b71072) (w 0x1c141de885d003e 0x23ec48e865b004e 0x6c0038925122e 0x1e00080e70312)) (q (w 0x1f8c00982271bf5 0xe3476186ec8027 0x1d0c19b8a2514c2 0x207a00dc19f0ee6) (w 0x6c3a187e30ffe 0x1a00dc2cd033e 0x1e00080751406 0x8627281f30891))) (q (q (w 0x19c44b9868512e1 0x219c1a08046806b 0x146c7ee81470a22 0x10608885c10312) (w 0x8c2023c6851191 0x29c202cc6850ade 0x196c0bb89170afa 0xaa41b7405b832a)) (q (w 0x15c405b887a80bb 0x5c4236803d0ad2 0x17040c48901120a 0x18e50180e6807b) (w 0x4003803d0082 0x127c23580b6807b 0x280c2e0803b00ae 0x1c0ca8189007a)))) (q (q (q (w 0x25ea01ec0750002 0x14a007c00f03ba 0x1060a382cd00a2 0x1c0c4800f120d) (w 0xbfc42d400f807a 0x24140b880630312 0x40038189121e 0x2d6c43b856680a3)) (q (w 0x12a400d81f300f6 0x3c44b9851b0d0a 0x16c466896b004e 0x1c08880530082) (w 0x10602882cd001e 0x221c04180431085 0x140c34289a50036 0x25344b880f112e6))) (q (q (w 0x6e16688cd12d6 0x6c0a385030a35 0x3c028804101ce 0x1ac48d400f800e) (w 0x6e342818911f6 0x198c3f9861d03c5 0x10f4322828d0c92 0x26842a486eb0dde)) (q (w 0x1d0c3a28a8b14c2 0x842548f0b18b2 0x1a1400d80e70a06 0x23ec48e80f1124e) (w 0x247c45d89251236 0xf40038189001e 0x1e0008acb00ea 0x2aaa007c26f1239))))) (q (q (q (q (w 0x12c12482fb0502 0x3c8c599836f1382 0x1ddc38d8a8b0342 0x1efc3dc85f10e96) (w 0x14242758d47194e 0xb3401f80c10222 0x217200dc14705ba 0x1740d0403d8386)) (q (w 0x1dd43b88749144a 0x196c10d88628083 0x12e00380270087 0xeb430e82d9111d) (w 0x3cdc0c38c5f1f32 0xda409a82651b36 0x1dc440b8a251666 0xccc1bf8f230422))) (q (q (w 0x12c13083d516b6 0xb7408881b9059a 0x1c01f80c10312 0x3e0038195001e) (w 0x1e8405180190175 0x12e23b831912ae 0xac479b8299017d 0x28941b482651b36)) (q (w 0xdfc1998f230ee2 0x9c1ea8b5b07ae 0x12a028c2cd0cb6 0xb7401f80c10372) (w 0xaac05640538312 0x4440208033054e 0x1f1c8324033859a 0x178c25982330a82)))) (q (q (q (w 0xcc013801b1426 0x144029894d02ee 0xb7408881b9032a 0x1c01f80c10312) (w 0x20e200dc001001e 0x6c01e8cdf0916 0x400381b9001e 0x383a003c00108fe)) (q (w 0x160a007ca0118a2 0x5f479b401b8002 0xfa43b083d716b6 0xf628886a08067) (w 0x13fa019c1870065 0x37dc084402d805a 0x165a020c0010362 0x98c77940518002))) (q (q (w 0x61c1578033200a 0x214c7bc80468067 0x62444d88af1162 0x3c7c1ea4047800e) (w 0x10dc25a40538562 0x26000800902ce 0x398c45e81091311 0x9c00780410ad2)) (q (w 0x24947f7865b0d0a 0x1060008917124e 0x196c02bc2b1004d 0x16e4638207040a) (w 0x8a432d8053004d 0x1c6c79183210146 0x15a42e387db0eee 0x6c407b80df0ac2))))))) (q (q (q (q (q (q (w 0xb343d2805b02c6 0x26cc26b40538002 0x11c004804100a6 0x40198a031596) (w 0x33ec4aa8d3c8083 0x2d6c79b818305c6 0x196c013806d07ae 0x1c02088a7129e)) (q (w 0x1d9c60a40418002 0x3fcc01a40478002 0xa840074035859a 0x22c458488af15ce) (w 0x164492400f800e 0x2c2a029c91b124e 0x4cc55c8887071e 0x371446781b1184a))) (q (q (w 0x166000897112e6 0x22441ea837f0571 0x28b40d88c250266 0x17600089590196) (w 0x10bc009865b0929 0x25c44787231106 0x202c1b78549013e 0x1c6c50f8a611342)) (q (w 0x1f6c3e887d30faa 0x2ae4166805d0b8e 0x4cc07185010a12 0x16c61281190362) (w 0x4e00082cd00b2 0x255c7c480a30325 0x9c2d484d680b3 0x14c00980590cb6)))) (q (q (q (w 0xcc00786c1008e 0xf2007c0010082 0x23144a689571ac2 0x17ac30b835e8027) (w 0xdfc1088805006a 0xf5c5ad83d50666 0xec009865b004e 0x1040c4800f01ce)) (q (w 0x108c25e400f8066 0x1ad472a862318be 0x374461280e68027 0x2a642d4886911a6) (w 0x3724444865b004e 0x253c4be897b0d0a 0x3c453891d12d2 0x1c02080330026))) (q (q (w 0x3e000847f0002 0x2264382806120cd 0x24040008189000e 0x3e007803b8312) (w 0xa2201ec341009d 0x61c15785550756 0x11f44504041800e 0x2b9c15083411362)) (q (w 0x11e4298c29115e 0x11c029c3a91675 0x10400781ef105e 0x21e40734047800e) (w 0x372406b88a50a22 0x11c43a8c29115e 0x1c02088b11136 0x1232020c00700a6))))) (q (q (q (q (w 0x11e3c9849f0cf2 0x8c43e882cd15d5 0x3a442b48683203a 0x3bcc80285eb1cea) (w 0x61c1f482af008e 0x10423f800f03d2 0x41401e40538002 0xf6439898f12b2)) (q (w 0x137202cc45f111d 0x13402784990612 0x1d94142832107f2 0x6bc1b481050f4e) (w 0x361446c887112ae 0x1642bf80d7071e 0x293453089a1007a 0x1f4c3ea87770e36))) (q (q (w 0x1e946f087db0fa2 0x1b841668a0301ce 0x14c00781e503d2 0x2b2c000804108fe) (w 0x42f140418002 0x14e00081b6809f 0x6ca02cc0010361 0x42b0405b8002)) (q (w 0x18e0008b6480bb 0x353a032c0011701 0x46d840698002 0x1b60008e5280d7) (w 0x3ada037c00119d1 0x477640718002 0x1de0008f7a80e7 0x377a03dc00106a5)))) (q (q (q (w 0x466f407d8002 0x20e000833880ff 0x542033c00100cd 0x409f40878002) (w 0x22e00081848113 0xb42046c00104d9 0x46fb40978002 0x11c80282888003)) (q (w 0x26e45aa4047855e 0x2bb402a80e705da 0x23ba04fc07512f6 0x11c4be809f0752) (w 0x10445381e910d2 0x3e0038189001e 0x10649280b9131d 0x282023c279004d))) (q (q (w 0x264013409f853a 0x28672580268133 0x9a052c9db004d 0xa7401c40a79e3a) (w 0x2ae67680268073 0x9a03bc077004d 0x366c013406180c2 0x2be67d8026815b)) (q (w 0x9a059c24f004d 0x1f401340b785fa 0x2e6255802680fb 0x9a05dce35004d) (w 0xa7423d40c58422 0x34e76f80268197 0x9a06ac52f004d 0x21c01340d792aa)))))) (q (q (q (q (q (w 0x22614e8088810f 0x9a04bc097004d 0x254c01340018002 0x39654c802681c7) (w 0x302013c051004d 0x74c4534051807e 0x183a060c00f000e 0x2640718b5b0166)) (q (w 0xcc03a409981ae 0x1b3a059c00f0372 0xdfc3d280c5102e 0xfc1eb83d50666) (w 0x2cc4be86850b22 0x264049897b00ea 0x2c00781b90182 0x2c021800e8017))) (q (q (w 0x17ac7f984b08017 0x2e005803a801f 0x10d454984ef1d21 0x15543d68e750756) (w 0x1c3738187055e 0x2a4027403b8016 0x121406288ab102e 0xf5403f833306fe)) (q (w 0x2c450865b07ae 0x122027c0071136 0x31402a881716a6 0xe3c1a088a10cb6) (w 0x13c0f9887510a6 0x62401d88b115ce 0x1c457889b0016 0x2ba01dc0071852)))) (q (q (q (w 0x135c1af80210806 0xf5c5ad807f090a 0x2c0f6818901ca 0x124082804a809f) (w 0x7b40c4805510c6 0x8419180488097 0x12c4a68dc91106 0x245c4ab87a112b2)) (q (w 0x624019804f0cb6 0x1d4005803b03da 0x18401840218046 0x240432d804e8067) (w 0x7b403a81590966 0x62400580071132 0x22640f680130042 0x2c0c480070042))) (q (q (w 0x2e6808d28800f 0x2cd40f3809b0345 0x26c85c80488027 0x42e4791402183ce) (w 0xf643bc8ec28077 0xcec0828b288097 0x5cc3bc80d4809f 0x3dc02c40618f0e)) (q (w 0x24e0f3815a80ff 0x2e204cc9d51e19 0xfc0ea80a502ea 0x2e507800a814b) (w 0x2c2a540a98092 0x14440af88b10c96 0x2be02a80488017 0xc544578b230016))))) (q (q (q (q (w 0x229c04e88a7113a 0x168c157802e8017 0x1114025402f830e 0x2b243c384c30a46) (w 0x35041c3815f158e 0x214c01788b115ce 0x3d72017c2cd115e 0x1d6c3af8295041e)) (q (w 0x277c00e804b8612 0x4f409c81730ef2 0x206414d82f90f0e 0x22bc0178875070a) (w 0x1ca017c2cd1126 0x6e40e4848b0912 0x2274005802f007e 0xc544578b231136))) (q (q (w 0x2a2005c0070022 0xc54325854b00aa 0x26c423e8916805f 0x24740e7883901fa) (w 0x1c18a84f3124a 0x245c04b90248153 0x26c42b7891b02aa 0x2a40248fef183a)) (q (w 0xc542798925123a 0x144c43e4097800e 0x249c3428097024e 0x249448984f3005e) (w 0x25e0038315123a 0xecc2b48aa11d21 0x15470380491cea 0x2a618a8187055e)))) (q (q (q (w 0x1b3c40b87770075 0x24ec02486850a22 0x411418a80a90ba6 0xa5201dc939062a) (w 0xdfc125804d000a 0x44c0858dd30da2 0x1ddc38d89a11d22 0x1f443ea86830ca6)) (q (w 0x15a42e38c1d0fb6 0x381c0248e750a22 0xc540c382af00aa 0x122002c8bf059a) (w 0x174c49d9029052e 0xec8228315000a 0x1c18a89391262 0x32f2002c00b012e))) (q (q (w 0x169c5628969001e 0x543c380490b32 0xc542a58055005e 0x9c0238066802b) (w 0xee0aa8a2d140e 0x148407b808710ad 0x2ec01d815f1652 0xee19e80f502aa)) (q (w 0xaf415f87770101 0x237438481e10fb6 0x11e813884f130e 0x3a0402386891361) (w 0x1c22023c33d204e 0x11c6a0878f141a 0x2be201dc2cd0076 0x2b14222804d01a2))))))))) (q (q (q (q (q (q (q (w 0x2b2429181030ef2 0x57c5948787158e 0x3504342838701c2 0x21a4468897512fa) (w 0xcf416681cf0076 0x14440af803c8077 0x138c0af403d867a 0x12401e897d1a82)) (q (w 0xb3418a80150076 0x42c0254015867a 0xe1414d804d0226 0x234444481730ef2) (w 0x15401787870092 0xcf416683150a96 0x74064804a8077 0x374c791804d03fa))) (q (q (w 0xbe43c381730ef2 0xec093801d808a 0xb34003833d002a 0x56002800b012e) (w 0x32f423983ed001d 0x16642d38a3b12e2 0x2bbc73a80b50ad2 0x61c15780311daa)) (q (w 0xee0308d0a801f 0x3c580898f070e 0x13418980ea801f 0x44c0858779158a) (w 0xb341e5829b0f0e 0xbcc580803d870a 0xabc0188ed515de 0x223c46c86e7030e)))) (q (q (q (w 0x263c580803a808b 0x3c4478385008a 0x25c002801512f6 0x2ac17440058016) (w 0x6e475581ad00ee 0x2c003800503a2 0x1a146e8891a800b 0x249c42e80930092)) (q (w 0xc540f380130136 0x3e49280050016 0x248200ac5cf1ce9 0x1eb4157843501b6) (w 0x3bda01dc005030e 0x49c4938d4b0ba6 0x244c279800f0076 0x2c18a8007124a))) (q (q (w 0x217c83b892e8077 0x411449c80211276 0x25cc08280988043 0x4cc03f404590e6) (w 0x79c02280e11652 0x263c0278870808f 0x24c0248021008e 0x79c009809b208a)) (q (w 0x3b44fa4047862a 0x42e470385171cea 0x61c373831510be 0x41400a8f288097) (w 0x152c3c381731e46 0x12425989370096 0x1eb41578055086a 0x562e08315030e))))) (q (q (q (q (w 0x217c85c882116a9 0x24ec2e98049208a 0xcf400e404b862a 0xb3400a81270096) (w 0x2c002803b008e 0x24dc01e4015800e 0x3b5402484b305e6 0x1eb41578055086a)) (q (w 0x236418a86e7030e 0x21c40828aee803b 0x287c530804117ce 0xa6c3c387890ef2) (w 0x223c00e83850796 0xec00a8939008e 0x2c04003800b000a 0x5600380151272))) (q (q (w 0x1c489800f1501 0x24c010400f802a 0x11dc02f40138026 0x35c2448bbc803b) (w 0x217c03c816f0916 0x24bc013869f016e 0x4c43f893b1b92 0xfc0dc83151272)) (q (w 0x417a401380a2 0x1f407b810500b2 0x1a1446d83468003 0x8618a9045008a) (w 0x25c43f083f90291 0x31c101822712ae 0x20341ce80350042 0x5cc3de8a250ffe)))) (q (q (q (w 0x479187750ee2 0x618a90450126 0x2c842448589064d 0x6e40ea80a500c6) (w 0x740098001007e 0x6e401f8051001e 0xc540058005002a 0xa7c1e44001800e)) (q (w 0xe1c3c887770e36 0x1c5528000800b 0x1a0c74a83688017 0x2b144ef8671054e) (w 0x152c3c381730ef2 0xe42f58957059a 0x432d89170016 0xda415389de801f))) (q (q (w 0x1e1c1c381730ef2 0xc54003802512b2 0x255c00082cd0cb6 0x196c0058917001e) (w 0x40e4000400b8002 0x196c04e894e801f 0x4e003800b0002 0x563d684350965)) (q (w 0x25645aa8005102d 0x144552833d10c6 0x255c0dc80150cb6 0x2c009800f0cb6) (w 0x8c03a8001000e 0x4406c88988003 0x160118001000e 0x1406c80010065)))))) (q (q (q (q (q (w 0x196c06c8900800b 0xe5c000c001000a 0x1e1d08000800b 0x2005c39f0001) (w 0x9ec000400f84e2 0x4e5bd80008023 0x200ec1690001 0x54c000402182ca)) (q (w 0x9e0b08000804b 0x2019c3770001 0xe8c000403586fa 0xee1b980008073) (w 0x201ec7c10001 0x1ac000404189ea 0x11e0508000808b 0x2025cdcb0001))) (q (q (w 0x3c9c000404d95aa 0x1460538000809f 0x202fd00d0001 0x382c00040618e26) (w 0x1ae0c8800080cf 0x203bc0ef0001 0xca4000407d8d5e 0x2063fe800080ff)) (q (w 0x2043c7f50001 0x20cc000407b80f6 0x25e1a780008127 0x204ccd990001) (w 0x37d400040838106 0x2760d280008137 0x2050c1a90001 0x2c3402340019f0e)))) (q (q (q (w 0x20e04181d0808f 0xc202ec53700b9 0x2fa02bc0570c1a 0x26425c80d30c9e) (w 0x1de00980ad00ee 0x1da036c06d00e5 0x11a028c01300a2 0x1dc009805100ae)) (q (w 0x1402683d28027 0x27f401d80ce808f 0x1366908b170c96 0x5a028ce7b0025) (w 0x67c32d87410f0e 0x5c08880ae802f 0x5e0288013012e 0x316c2d5800707dd))) (q (q (w 0x4c00b808f010a 0x8c325818700a2 0x240432d8012800f 0x7a003c007002f) (w 0x15402488630a2e 0x8c009865b12ae 0x33200fc0131cf6 0x15e36585170682)) (q (w 0xaac02a804910c6 0x23c01187a112ae 0x39ec009801f000e 0x1e06c80170026) (w 0x4a00bc6c50061 0x6c5dd401f954a 0x6e400f80a108c2 0x196c061401f800e))))) (q (q (q (q (w 0x1c009801f0786 0x81c049400780a2 0x164014809e803f 0x10040a7405180b6) (w 0x27c6dd805280e7 0x46402940778026 0x204009809f003e 0x6e40414085800e)) (q (w 0x940e84083800e 0x1c040801e811f 0x1243d28306803f 0x19c05887928127) (w 0x2246d2805303f2 0x402f8069022e 0xde01b801309e2 0x1c01b8ee90011))) (q (q (w 0x743608072806f 0x15a02fc11f004e 0x1e8443189bf0546 0x14444808fed005e) (w 0x8c4ab80551296 0x253c06c80130cb6 0xbe009865b154a 0x21c31b8c5b0119)) (q (w 0x36ec06f809b03a2 0xdc004801f00a2 0x16c014803f0026 0x1c01781b900b2) (w 0x4c0418092806f 0xdc011802f007e 0x8540488eaa806f 0x8c01b86c300d2)))) (q (q (q (w 0x6e402c805b0052 0x1c0478007005e 0x7a4025402f805e 0x62400f8007010a) (w 0x21c6638034806f 0x11c06f80dd001a 0x21a01fc03d00b2 0xd462480651196)) (q (w 0xfc0f48077013e 0x20401180970126 0x4c0038189003e 0x14f201bc02f006e) (w 0x22c0f8806f0946 0x47c01186c117da 0x1c08f80530056 0x25402d402b806e))) (q (q (w 0x1e84051821e806f 0x196c4a7890112ae 0x62404b80230f4a 0xbc009802b00d6) (w 0x82c510402b800e 0x740138021040e 0x11e003802b007f 0x11c003805f0055)) (q (w 0x25c0118092808f 0x4c015801d008e 0xae0178189000e 0xae01580430025) (w 0x7c04281eb0095 0x5e00b802b000e 0xbe04f81eb00b1 0x2cda021cc4901be))))))) (q (q (q (q (q (w 0x1646dd80350c6e 0x1741f381eb09aa 0x2400f8043010e 0x1c009802b002e) (w 0x177431b8664808f 0x11c03b8051006a 0x7c021808700fa 0x5c004802b0026)) (q (w 0xbc0294043800e 0x10c00080351c5a 0x1c00980170012 0x13c7e040098056) (w 0x8c03640178026 0xd400780170916 0xac0f580591b76 0x1c040800900aa))) (q (q (w 0x255c24b8bea801f 0x2a942e7894d0032 0x4c01190450cb6 0x5e07b80490056) (w 0x437c00c8d4b12ad 0x3e1432d8aa50046 0x14c03d837f002e 0x124007809f00a2)) (q (w 0x1c009801f0102 0xd2004c00900aa 0xc2000c001040e 0x364004400f80fe) (w 0x27c24581828013 0x4c00f8081001a 0x18400580390082 0x2e004802b000e)))) (q (q (q (w 0x4007c011001d 0x79c04e800b00e2 0x601580070012 0x42e449790771271) (w 0x26822885f1276 0x2e6a005c1eb006d 0x196c55289570032 0x1c0437d837f0d06)) (q (w 0x154024864b0b9e 0xc0288023208a 0x1c01580010016 0x39645cd40118026) (w 0x2a944ab80190f42 0x1440f380110cb6 0xac00580030026 0x8c82280550092))) (q (q (w 0x606c80070002 0x97403c848b0179 0x20472a8d6f00c6 0x114002800d00d6) (w 0xa400f804b007a 0xac0f68b411ed6 0x12c0658189000e 0x7b40c48013003e)) (q (w 0x1c5a08f6b0052 0x6c01540038056 0x1600180010372 0x4c04f800f0101) (w 0x1402c805b0052 0xc00081b9000e 0x8641e080328003 0x841048217040e))))) (q (q (q (w 0x1c0008027004a 0x9c010820b009a 0x52001c0070002 0x16003802b03d6) (w 0x18c0188c550b61 0x195c0028b210916 0x400e80250006 0x8c003802b03d6)) (q (w 0x8c00a802a8007 0x1ab401d863e800b 0x192c2e78439165e 0x7401080050f5a) (w 0xac01180070002 0x26004877a800b 0x25644a682bb1435 0x196c441883f12ae))) (q (q (w 0x9400e80310012 0xc011800501b2 0xe00380010026 0x26003803f0001) (w 0x16c4269802d13e1 0x112408f84b71036 0x7b40008025003a 0x241fd802b000e)) (q (w 0xc00281890026 0x8c0038001003a 0xea 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h88 h95 h97 h103 h115 h117 h120 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522864 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3837,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),(R u115 Z1792 115),(R u115 Z2622 115)⟩,⟨⟨Z308,Z3947,Z308,Z308⟩,(R u18 Z1081 18),Z2052,(R Z2964 u125 125)⟩,⟨⟨Z519,(R Z4038 u103 103),Z519,Z519⟩,(R u18 Z1308 18),Z2219,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,Z1501,Z2348,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z910 82),(R u98 Z1837 98),(R (R Z2670 u51 51) u56 56)⟩,⟨⟨(R Z349 u103 103),(R Z3969 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u55 Z1133 55),Z2089,Z3003⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3372⟩,⟨(R (R Z750 u31 31) u47 47),Z1533,Z2370,Z3642⟩⟩,⟨⟨⟨Z194,Z3907,Z194,Z194⟩,(R u115 Z963 115),(R u34 Z1916 34),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1204 u56 56),(R u34 Z2125 34),(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨Z630,Z4083,Z630,Z630⟩,Z1404,Z2283,Z3460⟩,⟨Z781,Z1552,Z2435,Z3733⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3926 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1012 82),(R u55 Z1961 55),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4017,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1271,Z2170,(R Z3120 u128 128)⟩,⟨⟨Z656,Z4117,Z656,Z656⟩,(R Z1446 u76 76),(R Z2325 u125 125),Z3525⟩,⟨Z797,(R u34 Z1719 34),(R Z2482 u128 128),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R u115 Z2629 115)⟩,⟨⟨Z315,Z3952,Z315,Z315⟩,(R u18 Z1088 18),(R u120 Z2056 120),Z2969⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,(R u82 Z1323 82),Z2223,Z3318⟩,⟨⟨Z718,Z4152,Z718,Z718⟩,Z1506,Z2356,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,Z917,(R u98 Z1841 98),(R u115 Z2681 115)⟩,⟨⟨Z372,Z3973,Z372,Z372⟩,(R u55 Z1145 55),Z2097,Z3012⟩,⟨⟨Z571,Z4065,Z571,Z571⟩,Z1383,Z2254,Z3412⟩,⟨Z763,Z1538,Z2376,Z3670⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3911,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z972 18),(R u34 Z1924 34),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u1 Z417 1),Z3995,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,(R u34 Z2135 34),Z3087⟩,⟨⟨Z637,Z4101,Z637,Z637⟩,Z1412,(R (R Z2300 u47 47) u61 61),Z3465⟩,⟨Z785,(R (R Z1628 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨Z249,(R Z3931 u76 76),Z249,Z249⟩,Z1051,(R u55 Z1970 55),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨Z471,(R Z4022 u103 103),Z471,Z471⟩,Z1280,(R (R Z2195 u47 47) u59 59),Z3196⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,(R (R Z1469 u31 31) u61 61),Z2329,Z3553⟩,⟨Z811,(R u98 Z1737 98),(R Z2487 u128 128),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z894 18),(R u34 Z1813 34),(R u115 Z2640 115)⟩,⟨⟨Z328,Z3960,Z328,Z328⟩,(R u82 Z1107 82),Z2065,Z2990⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,(R u82 Z1332 82),Z2229,Z3327⟩,⟨Z722,Z1513,Z2361,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3898,(R u65 Z129 65),(R u65 Z129 65)⟩,Z949,(R Z1875 u53 53),(R u120 Z2692 120)⟩,⟨⟨Z388,Z3980,Z388,Z388⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2109,Z3017⟩,⟨⟨Z590,Z4070,Z590,Z590⟩,(R Z1393 u95 95),Z2266,Z3434⟩,⟨(R Z773 u95 95),Z1542,Z2380,Z3697⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3918 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z983 18),(R u98 Z1938 98),(R u117 Z2787 117)⟩,⟨⟨(R u1 Z424 1),Z3999,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z646,(R Z4106 u103 103),Z646,Z646⟩,Z1424,Z2306,Z3491⟩,⟨Z789,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2463,Z3758⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3938 u76 76),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u117 Z1058 117),(R Z1980 u47 47),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z504,Z4026,Z504,Z504⟩,Z1286,Z2199,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z667,Z4131,Z667,Z667⟩,Z1478,Z2333,Z3574⟩,⟨Z818,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2551 18) 34),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z903 82),(R u98 Z1827 98),(R (R u115 Z2645 115) u119 119)⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,(R u82 Z1120 82),Z2080,Z2995⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,(R Z1362 u31 31),Z2235,Z3337⟩,⟨Z735,Z1528,Z2365,Z3635⟩⟩,⟨⟨⟨Z159,Z3902,Z159,Z159⟩,(R u115 Z953 115),(R (R Z1900 u97 97) u103 103),(R u117 Z2745 117)⟩,⟨⟨(R Z403 u88 88),Z3984,(R Z403 u88 88),(R Z403 u88 88)⟩,(R (R Z1181 u95 95) u119 119),(R Z2116 u97 97),(R u127 Z3051 127)⟩,⟨⟨Z624,Z4077,Z624,Z624⟩,Z1399,(R Z2273 u76 76),Z3451⟩,⟨Z777,Z1548,(R u127 Z2420 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3922 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z999 82),(R u98 Z1948 98),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1264,(R u98 Z2160 98),Z3112⟩,⟨⟨Z651,(R Z4113 u103 103),Z651,Z651⟩,Z1433,Z2313,Z3500⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),Z2470,Z3763⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3943,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u117 Z1065 117),Z2016,Z2947⟩,⟨⟨Z513,Z4033,Z513,Z513⟩,(R u18 Z1297 18),Z2207,Z3223⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,(R (R Z1496 u95 95) u125 125),Z2342,Z3589⟩,⟨(R Z829 u76 76),Z1764,(R u98 (R u82 Z2577 82) 98),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1794 u97 97) u103 103),(R u115 Z2623 115)⟩,⟨⟨Z309,(R Z3949 u103 103),Z309,Z309⟩,(R u18 Z1082 18),(R u120 Z2053 120),Z2965⟩,⟨⟨Z520,Z4039,Z520,Z520⟩,(R u82 Z1316 82),Z2220,(R u127 Z3258 127)⟩,⟨⟨Z705,Z4149,Z705,Z705⟩,Z1502,Z2349,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z912 82),(R u98 Z1838 98),(R u120 (R u115 Z2678 115) 120)⟩,⟨⟨(R Z350 u103 103),Z3970,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u55 Z1136 55),Z2091,Z3004⟩,⟨⟨Z558,Z4062,Z558,Z558⟩,Z1369,Z2243,Z3375⟩,⟨Z752,Z1534,Z2371,Z3651⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3908,(R u1 Z195 1),(R u1 Z195 1)⟩,Z964,(R u34 Z1918 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),Z3991,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1205 u56 56),(R u34 Z2128 34),(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨Z632,Z4085,Z632,Z632⟩,Z1406,Z2285,Z3462⟩,⟨Z782,Z1606,Z2450,Z3735⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3928 u76 76) u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1021 u88 88),(R u55 Z1964 55),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4018,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2174,(R Z3122 u128 128)⟩,⟨⟨Z657,Z4121,Z657,Z657⟩,Z1447,(R Z2326 u125 125),Z3536⟩,⟨Z805,(R u34 (R Z1729 u2 2) 34),(R Z2484 u128 128),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),(R u115 Z2630 115)⟩,⟨⟨Z317,Z3954,Z317,Z317⟩,(R u18 Z1089 18),(R u120 Z2057 120),Z2977⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,(R u82 Z1325 82),Z2224,Z3319⟩,⟨⟨Z719,Z4165,Z719,Z719⟩,Z1508,Z2357,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3895 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,Z934,Z1852,(R u115 Z2682 115)⟩,⟨⟨Z377,Z3974,Z377,Z377⟩,(R u55 Z1148 55),Z2102,Z3013⟩,⟨⟨Z575,(R Z4067 u103 103),Z575,Z575⟩,(R Z1389 u95 95),Z2255,Z3417⟩,⟨Z765,Z1539,Z2377,Z3680⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3915,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z974 18),(R u98 Z1932 98),(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u1 Z420 1),Z3996,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R u34 Z2137 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z638,(R Z4103 u103 103),Z638,Z638⟩,Z1413,(R (R Z2302 u47 47) u61 61),Z3467⟩,⟨Z786,(R (R Z1629 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3742⟩⟩,⟨⟨⟨Z261,(R Z3932 u76 76),Z261,Z261⟩,Z1052,Z1971,Z2912⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,Z1282,(R (R Z2196 u47 47) u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z663,Z4125,Z663,Z663⟩,(R (R Z1470 u31 31) u61 61),Z2330,Z3560⟩,⟨Z812,(R u98 Z1739 98),Z2488,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R (R u115 Z2641 115) u119 119)⟩,⟨⟨Z329,Z3961,Z329,Z329⟩,(R u82 Z1108 82),Z2067,Z2991⟩,⟨⟨Z532,Z4050,Z532,Z532⟩,(R u82 Z1334 82),Z2230,Z3328⟩,⟨Z723,Z1515,Z2362,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z950 115),(R u117 Z1886 117),(R u117 Z2732 117)⟩,⟨⟨(R Z400 u88 88),Z3981,(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R Z1178 u88 88) u119 119),(R Z2112 u97 97),(R u127 Z3045 127)⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,Z1394,Z2270,Z3437⟩,⟨(R Z774 u95 95),Z1545,(R u127 Z2411 127),Z3703⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3919 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z985 18),(R u98 Z1942 98),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z426 1),Z4000,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1259,(R u98 Z2154 98),Z3105⟩,⟨⟨Z647,(R Z4107 u103 103),Z647,Z647⟩,Z1425,Z2307,Z3495⟩,⟨Z790,(R (R Z1655 u95 95) u128 128),Z2465,Z3759⟩⟩,⟨⟨⟨Z287,(R Z3939 u76 76),Z287,Z287⟩,(R u117 Z1059 117),Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4027,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1288,Z2200,Z3220⟩,⟨⟨Z668,Z4132,Z668,Z668⟩,Z1481,Z2337,Z3575⟩,⟨Z819,Z1746,(R u34 (R u18 Z2557 18) 34),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z906 82),(R u98 Z1828 98),(R (R u115 Z2646 115) u119 119)⟩,⟨⟨Z340,Z3965,Z340,Z340⟩,(R u82 Z1121 82),Z2083,Z2997⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3339⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,Z2367,Z3637⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3903,(R Z164 u2 2),(R Z164 u2 2)⟩,Z960,(R u34 Z1906 34),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨(R Z404 u88 88),Z3985,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1190,Z2117,(R u127 (R u115 Z3055 115) 127)⟩,⟨⟨Z625,Z4078,Z625,Z625⟩,Z1400,(R Z2274 u76 76),Z3452⟩,⟨Z778,Z1549,(R u127 Z2424 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3923 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1000 82),(R u98 Z1949 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,(R u98 Z2161 98),Z3113⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1438,Z2315,Z3505⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),Z2472,Z3764⟩⟩,⟨⟨⟨Z300,Z3944,Z300,Z300⟩,(R u117 Z1069 117),Z2018,(R Z2959 u125 125)⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,(R u18 Z1299 18),Z2214,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z678,Z4139,Z678,Z678⟩,(R (R Z1497 u95 95) u125 125),Z2343,Z3591⟩,⟨Z830,(R Z1769 u51 51),(R u98 (R u82 Z2583 82) 98),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),Z1799,(R u115 Z2624 115)⟩,⟨⟨Z310,Z3950,Z310,Z310⟩,(R u18 Z1083 18),(R u120 Z2054 120),Z2966⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,(R u82 Z1319 82),Z2221,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z712,Z4150,Z712,Z712⟩,Z1503,Z2351,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z914 82),(R u98 Z1839 98),(R u120 (R u115 Z2679 115) 120)⟩,⟨⟨(R Z351 u103 103),Z3971,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u55 Z1139 55),Z2093,Z3007⟩,⟨⟨(R Z560 u76 76),Z4063,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1370,Z2250,Z3380⟩,⟨Z757,Z1535,Z2374,Z3656⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3909,(R u1 Z200 1),(R u1 Z200 1)⟩,Z970,(R u34 Z1922 34),Z2753⟩,⟨⟨(R u1 Z414 1),(R Z3993 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R u34 Z2131 34),(R u127 Z3063 127)⟩,⟨⟨Z633,Z4097,Z633,Z633⟩,Z1407,(R (R Z2297 u47 47) u61 61),Z3463⟩,⟨Z783,Z1617,(R (R Z2456 u47 47) u64 64),Z3737⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3929 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,Z1965,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4019,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,(R (R Z2191 u47 47) u59 59),(R Z3123 u128 128)⟩,⟨⟨Z658,Z4122,Z658,Z658⟩,Z1452,(R Z2327 u125 125),Z3546⟩,⟨Z806,(R u98 Z1735 98),(R Z2485 u128 128),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z886 18),(R u34 Z1811 34),(R u115 Z2635 115)⟩,⟨⟨Z318,Z3958,Z318,Z318⟩,(R u18 Z1094 18),(R Z2059 u103 103),Z2978⟩,⟨⟨Z529,Z4047,Z529,Z529⟩,(R u82 Z1328 82),Z2226,Z3321⟩,⟨⟨Z720,Z4166,Z720,Z720⟩,Z1509,Z2358,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z940 u51 51),Z1854,(R u120 Z2690 120)⟩,⟨⟨Z378,Z3978,Z378,Z378⟩,(R Z1150 u31 31),Z2103,Z3015⟩,⟨⟨Z584,Z4068,Z584,Z584⟩,(R Z1390 u95 95),Z2257,Z3424⟩,⟨(R Z771 u95 95),Z1540,Z2378,Z3683⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3916,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z981 18),(R u98 Z1936 98),(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u1 Z421 1),Z3997,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,(R u98 Z2145 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z643,(R Z4104 u103 103),Z643,Z643⟩,Z1414,Z2303,Z3488⟩,⟨Z787,(R (R Z1630 u31 31) u64 64),(R Z2461 u64 64),Z3745⟩⟩,⟨⟨⟨Z262,(R Z3933 u76 76),Z262,Z262⟩,(R u117 Z1053 117),(R u55 Z1974 55),Z2922⟩,⟨⟨(R Z484 u2 2),Z4024,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1283,Z2197,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z664,Z4126,Z664,Z664⟩,(R (R Z1471 u31 31) u61 61),Z2331,Z3561⟩,⟨Z813,(R u98 Z1740 98),(R (R Z2511 u51 51) u53 53),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z901 82),Z1824,(R (R u115 Z2642 115) u119 119)⟩,⟨⟨Z331,Z3962,Z331,Z331⟩,(R u82 Z1109 82),Z2070,Z2992⟩,⟨⟨Z536,Z4051,Z536,Z536⟩,Z1341,Z2231,Z3331⟩,⟨Z724,Z1516,Z2363,Z3632⟩⟩,⟨⟨⟨Z146,Z3900,Z146,Z146⟩,Z951,(R u117 Z1888 117),(R u117 Z2733 117)⟩,⟨⟨Z401,Z3982,Z401,Z401⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2114 u97 97),(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨Z621,Z4072,Z621,Z621⟩,Z1395,(R Z2271 u76 76),Z3439⟩,⟨(R Z775 u95 95),Z1546,(R u127 Z2414 127),Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3920 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z986 18),(R u98 Z1943 98),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z434 65),Z4011,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1260,(R u98 Z2157 98),Z3106⟩,⟨⟨Z648,(R Z4111 u103 103),Z648,Z648⟩,Z1427,Z2309,Z3496⟩,⟨Z791,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2466,Z3760⟩⟩,⟨⟨⟨Z288,Z3940,Z288,Z288⟩,Z1063,Z2013,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4031,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u18 Z1290 18),Z2201,Z3221⟩,⟨⟨Z669,Z4133,Z669,Z669⟩,Z1490,Z2339,Z3578⟩,⟨Z823,Z1751,(R u34 (R u18 Z2560 18) 34),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z907 82),(R u98 Z1829 98),Z2647⟩,⟨⟨Z343,Z3966,Z343,Z343⟩,Z1129,Z2086,Z2998⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3341⟩,⟨(R (R Z748 u31 31) u47 47),Z1530,Z2368,Z3639⟩⟩,⟨⟨⟨Z186,Z3904,Z186,Z186⟩,(R u115 Z961 115),(R u34 Z1911 34),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨(R Z405 u88 88),Z3986,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1196,(R u34 Z2119 34),(R u127 Z3056 127)⟩,⟨⟨Z626,(R Z4079 u103 103),Z626,Z626⟩,Z1401,(R Z2275 u76 76),Z3456⟩,⟨Z779,Z1550,(R u127 Z2427 127),Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3924 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1010 82),(R u98 Z1950 98),(R (R u55 (R (R Z2829 u51 51) u53 53) 55) u56 56)⟩,⟨⟨(R u65 Z446 65),Z4015,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1267,(R u98 Z2163 98),(R Z3118 u128 128)⟩,⟨⟨Z653,Z4115,Z653,Z653⟩,(R Z1441 u76 76),Z2317,Z3521⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),Z2476,Z3765⟩⟩,⟨⟨⟨Z305,Z3945,Z305,Z305⟩,Z1070,Z2020,(R Z2960 u125 125)⟩,⟨⟨Z517,Z4035,Z517,Z517⟩,(R u18 Z1303 18),Z2217,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z694,Z4140,Z694,Z694⟩,(R (R Z1499 u95 95) u125 125),Z2344,Z3593⟩,⟨(R u18 (R u1 Z833 1) 18),(R u115 Z1780 115),(R u98 (R u82 Z2586 82) 98),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R u115 Z2628 115)⟩,⟨⟨Z314,Z3951,Z314,Z314⟩,(R u18 Z1087 18),Z2055,Z2968⟩,⟨⟨Z524,Z4041,Z524,Z524⟩,(R u82 Z1322 82),Z2222,Z3317⟩,⟨⟨Z713,Z4151,Z713,Z713⟩,Z1504,Z2355,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),(R u120 (R u115 Z2680 115) 120)⟩,⟨⟨Z353,Z3972,Z353,Z353⟩,(R u55 Z1142 55),Z2096,Z3010⟩,⟨⟨(R Z562 u76 76),Z4064,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1381,Z2252,Z3395⟩,⟨Z759,Z1536,Z2375,Z3661⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3910,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),(R u34 Z1923 34),Z2773⟩,⟨⟨(R u1 Z415 1),(R Z3994 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1239,(R u34 Z2132 34),Z3071⟩,⟨⟨Z634,Z4099,Z634,Z634⟩,Z1411,(R (R Z2299 u47 47) u61 61),Z3464⟩,⟨Z784,Z1618,(R (R Z2458 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨Z244,(R Z3930 u76 76),Z244,Z244⟩,(R Z1046 u53 53),(R u55 Z1968 55),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,Z1277,(R (R Z2193 u47 47) u59 59),Z3177⟩,⟨⟨Z659,Z4123,Z659,Z659⟩,Z1464,(R Z2328 u125 125),Z3547⟩,⟨Z807,(R u98 Z1736 98),(R Z2486 u128 128),Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3859,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z890 18),(R u34 Z1812 34),(R u115 Z2636 115)⟩,⟨⟨Z320,Z3959,Z320,Z320⟩,(R u18 Z1095 18),Z2064,Z2989⟩,⟨⟨Z530,Z4048,Z530,Z530⟩,(R u82 Z1329 82),Z2228,Z3325⟩,⟨⟨Z721,Z4167,Z721,Z721⟩,Z1510,Z2359,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3897,(R u65 Z128 65),(R u65 Z128 65)⟩,Z948,Z1867,(R u120 Z2691 120)⟩,⟨⟨Z379,Z3979,Z379,Z379⟩,Z1167,Z2106,Z3016⟩,⟨⟨Z588,Z4069,Z588,Z588⟩,(R Z1392 u95 95),Z2261,Z3432⟩,⟨Z772,Z1541,Z2379,Z3684⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3917,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z982 18),(R u98 Z1937 98),(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u1 Z423 1),Z3998,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,(R u98 Z2148 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z645,(R Z4105 u103 103),Z645,Z645⟩,Z1421,Z2304,Z3489⟩,⟨Z788,(R (R Z1631 u31 31) u64 64),Z2462,Z3756⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3937 u76 76),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1057,(R u55 Z1977 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,Z1285,Z2198,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z666,Z4130,Z666,Z666⟩,(R (R Z1473 u31 31) u61 61),Z2332,Z3572⟩,⟨Z817,(R u98 Z1742 98),(R u117 (R u115 Z2525 115) 117),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z902 82),(R u98 Z1826 98),(R (R u115 Z2643 115) u119 119)⟩,⟨⟨Z332,Z3963,Z332,Z332⟩,(R u82 Z1119 82),Z2076,Z2994⟩,⟨⟨Z550,(R Z4053 u103 103),Z550,Z550⟩,Z1344,Z2233,Z3333⟩,⟨Z729,Z1527,Z2364,Z3633⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,(R u115 Z952 115),(R u117 Z1898 117),(R u117 Z2736 117)⟩,⟨⟨(R Z402 u88 88),Z3983,(R Z402 u88 88),(R Z402 u88 88)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2115 u97 97),(R u127 Z3050 127)⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,Z1398,(R Z2272 u76 76),Z3445⟩,⟨(R Z776 u95 95),Z1547,(R u127 Z2418 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3921 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z998 82),(R u98 Z1944 98),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,(R u98 Z2158 98),Z3111⟩,⟨⟨Z650,(R Z4112 u103 103),Z650,Z650⟩,Z1429,Z2311,Z3498⟩,⟨Z792,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2468,Z3762⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3942,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u117 Z1064 117),Z2015,Z2946⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R u18 Z1293 18),Z2204,Z3222⟩,⟨⟨Z670,Z4134,Z670,Z670⟩,(R (R Z1495 u95 95) u125 125),Z2341,Z3579⟩,⟨(R Z824 u76 76),Z1753,(R u34 (R u18 Z2561 18) 34),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z909 82),(R u98 Z1836 98),Z2667⟩,⟨⟨(R Z348 u103 103),Z3967,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1130,Z2088,Z3001⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,(R (R Z1366 u31 31) u59 59),Z2241,Z3355⟩,⟨(R (R Z749 u31 31) u47 47),Z1532,Z2369,Z3641⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z3906 u103 103),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u115 Z962 115),(R u34 Z1912 34),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,Z1199,(R u34 Z2122 34),(R u127 Z3057 127)⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,Z1403,Z2276,Z3458⟩,⟨Z780,Z1551,(R Z2430 u103 103),Z3724⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3925 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),Z1955,(R u120 Z2897 120)⟩,⟨⟨(R u65 Z447 65),Z4016,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1268,Z2166,(R Z3119 u128 128)⟩,⟨⟨Z654,Z4116,Z654,Z654⟩,(R Z1444 u76 76),(R Z2323 u125 125),Z3524⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),Z2479,Z3767⟩⟩,⟨⟨⟨Z307,Z3946,Z307,Z307⟩,(R u18 Z1077 18),(R u120 Z2051 120),(R Z2961 u125 125)⟩,⟨⟨Z518,Z4036,Z518,Z518⟩,(R u18 Z1305 18),Z2218,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z695,Z4147,Z695,Z695⟩,Z1500,Z2345,Z3594⟩,⟨(R u18 (R u1 Z836 1) 18),(R u115 Z1782 115),(R u98 (R u82 Z2587 82) 98),Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
