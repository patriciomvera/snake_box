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
private def s2523243 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550758539) (lf 1777753) (lf 3440961)) (node (lf 96217938927759) (lf 12685090997) (lf 8265136760400524181660) (lf 3506553)) (node (lf 50031738740763) (lf 139100905906333) (lf 16980484269) (lf 95668115193886)) (node (lf 35736342700049) (lf 15906480331) (lf 139104664527069) (lf 12482797626))) (node (node (lf 13355835527) (lf 3154468879) (lf 136904298930389) (lf 3359055)) (node (lf 5570256915) (lf 35737953558581) (lf 1859683) (lf 100065222246416)) (node (lf 120407194820747) (lf 581699) (lf 16443662547) (lf 12215148598)) (node (lf 319523) (lf 53331750412361) (lf 3449251) (lf 12885729344))) (node (node (lf 5033385995) (lf 1581229) (lf 990912328639266970) (lf 3318163)) (node (lf 47830433718291) (lf 1414163272303001626) (lf 6913024039) (lf 11677319192)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 139104933028021) (lf 16643981347)) (node (lf 1482921) (lf 102158438020455122562727954) (lf 3440927) (lf 15033172046))) (node (node (lf 1171471) (lf 102816485367955) (lf 105180088500219139439820828) (lf 3309933)) (node (lf 118209782210711) (lf 35738221912093) (lf 15906660555) (lf 95667980976156)) (node (lf 18144022470681) (lf 14564270217) (lf 1117025763931635894) (lf 136351119769646)) (node (lf 7046766631) (lf 14832804051) (lf 3277107) (lf 126458467762266)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 66526963769431) (lf 3547567)) (node (lf 783705509597364358) (lf 16443220149) (lf 1585320401323098192) (lf 3375485)) (node (lf 87421711769747) (lf 9298023808194401632412) (lf 201217473626158) (lf 10603839518)) (node (lf 88521357631633) (lf 15906611405) (lf 139104597409980) (lf 123157785346106))) (node (node (lf 13745036271623) (lf 11745419407) (lf 1117012018962530504) (lf 3342675)) (node (lf 12013723795) (lf 66524816023607) (lf 827491) (lf 117657408552976)) (node (lf 8043492070650799079562) (lf 630857) (lf 16309313715) (lf 12886237248)) (node (lf 1368227) (lf 123709085556881) (lf 3178765) (lf 136352327729216))) (node (node (lf 11476787339) (lf 1384593) (lf 53332555817037) (lf 3490145)) (node (lf 30238650327059) (lf 846779546229620890) (lf 15504007335) (lf 548888)) (node (lf 10551681742394114621454) (lf 117661167575174) (lf 9150688575524852891828) (lf 100067235512366)) (node (lf 1876149) (lf 981902380739747986) (lf 3178789) (lf 16241279054))) (node (node (lf 43431850270727) (lf 133603213598867) (lf 139103322218715) (lf 3482023)) (node (lf 48929945346057) (lf 106115557187741) (lf 15839543498) (lf 10469531676)) (node (lf 18144022437905) (lf 12175202411205714526218) (lf 1693419988130136120) (lf 12214362166)) (node (lf 1384615) (lf 16443449557) (lf 3408183) (lf 15033213024)))) (node (node (node (lf 4764803079) (lf 1417387) (lf 66526963769429) (lf 3260741)) (node (lf 10035389081661512712200) (lf 1396146674501828646) (lf 12986944727638820388896) (lf 3539325)) (node (lf 102814874558611) (lf 1441187618913452064) (lf 15839592656) (lf 15369224222)) (node (lf 123705863954577) (lf 5436465167) (lf 3162371) (lf 133053390143546))) (node (node (lf 109962438189190) (lf 11745468561) (lf 1558296054712582170) (lf 3490135)) (node (lf 14161436819) (lf 66524279021593) (lf 1876195) (lf 15369109520)) (node (lf 103914654638235) (lf 1876169) (lf 66528306159701) (lf 14362632278)) (node (lf 368675) (lf 15101206673) (lf 3195157) (lf 14630469699))) (node (node (lf 13624500363) (lf 32439284441139) (lf 68725718605901) (lf 3309923)) (node (lf 47830836371463) (lf 102816283967642) (lf 66527500509225) (lf 15033171992)) (node (lf 1288046537603203086) (lf 5436416009) (lf 2040023) (lf 11677581358)) (node (lf 30239724199943) (lf 5973385299) (lf 3326245) (lf 123159664394326))) (node (node (lf 25840603750411) (lf 4094074931) (lf 139103053766813) (lf 3506547)) (node (lf 32437673631771) (lf 103916399599773) (lf 1941613) (lf 123155772080156)) (node (lf 53328528793617) (lf 1679437) (lf 136905641238745) (lf 123157516910646)) (node (lf 1400875) (lf 48934106587159) (lf 3359035) (lf 136354475212896)))) (node (node (node (lf 4764917767) (lf 12684992653) (lf 123709622509781) (lf 3342663)) (node (lf 1812111379) (lf 100617327796375) (lf 123709823844560) (lf 86871082516496)) (node (lf 120409073885339) (lf 175926222979104) (lf 1666395641519816754) (lf 138549069316126)) (node (lf 123708011454609) (lf 12322785372643846045710) (lf 3260675) (lf 12885540928))) (node (node (lf 1812062219) (lf 1433769) (lf 121510733373595) (lf 3440987)) (node (lf 99516339626131) (lf 1116998273120780456) (lf 1892455) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 139104933028083) (lf 15435874339)) (node (lf 1384611) (lf 63228026216531) (lf 3244315) (lf 16643981379))) (node (node (lf 9887797121271134789642) (lf 63225610002451) (lf 53332555702301) (lf 3228009)) (node (lf 100615985488019) (lf 35738222026781) (lf 15638257833) (lf 16643981336)) (node (lf 87971601793166) (lf 99135754527527676485877768) (lf 1990839) (lf 11677769774)) (node (lf 6715398561535624495238) (lf 6241853525) (lf 3424553) (lf 133055269191766))) (node (node (lf 43433863667727) (lf 93091568025198314593337364) (lf 123709890863261) (lf 3375481)) (node (lf 50031738724379) (lf 139101174472885) (lf 1941709) (lf 136349911810076)) (node (lf 53328528777241) (lf 7315628109) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 12550774955) (lf 1540278906820018198) (lf 3522875) (lf 16241279077))))) (node (node (node (node (node (lf 1138823) (lf 16913309820) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 53332287348821) (lf 3473729)) (node (lf 96217938911371) (lf 12416622741) (lf 9298154428528259072156) (lf 3539321)) (node (lf 50031738707987) (lf 7084401006900703232156) (lf 843855) (lf 100066161770526)) (node (lf 53328528744465) (lf 14832771277) (lf 139104664395965) (lf 12482887738))) (node (node (lf 11208417415) (lf 3154436111) (lf 136904298930377) (lf 3440975)) (node (lf 5570453523) (lf 31339772813337) (lf 13060754226330580041762) (lf 102264245534736)) (node (lf 120409073901723) (lf 614467) (lf 134706483716275) (lf 12482723875)) (node (lf 352291) (lf 44535523123217) (lf 3514795) (lf 15369502784))) (node (node (lf 9597722763) (lf 1417361) (lf 120410617757850) (lf 3375457)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 15638257891) (lf 12214255640)) (node (lf 1302559) (lf 47834057990151) (lf 139104664330421) (lf 16644333688)) (node (lf 1876137) (lf 120410953392339) (lf 3473695) (lf 827470))) (node (node (lf 17043571204107) (lf 133603213615283) (lf 105181121517887267174711324) (lf 3342701)) (node (lf 118209782145159) (lf 68723839311901) (lf 15906660523) (lf 100066027552796)) (node (lf 18144022470673) (lf 1663051) (lf 2039929) (lf 138550143057966)) (node (lf 3825541129) (lf 16443416787) (lf 3309875) (lf 133055537627226)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 4094009357) (lf 53332287348761) (lf 3178821)) (node (lf 1187857) (lf 9002857885867424759956) (lf 1585320401323098144) (lf 3391869)) (node (lf 87421711769739) (lf 9298023808193998979228) (lf 1941737) (lf 117658348077086)) (node (lf 106113677910173) (lf 14832738445) (lf 139104597278908) (lf 12483076154))) (node (node (lf 22541129293831) (lf 96218744414351) (lf 1794139) (lf 3359063)) (node (lf 14161207443) (lf 66524279136281) (lf 860261) (lf 119856431841296)) (node (lf 8043618171440365453450) (lf 11953940565911115726914) (lf 1099011914909499570) (lf 639011)) (node (lf 1400995) (lf 15101206729) (lf 3457297) (lf 138551351017536))) (node (node (lf 13624270987) (lf 1581201) (lf 68725987057755) (lf 3514795)) (node (lf 47830836371475) (lf 103366643826858) (lf 1044962122311188646) (lf 639000)) (node (lf 1288047087694594070) (lf 1646665) (lf 9298262528114529304756) (lf 102266258800686)) (node (lf 1026919682631073954) (lf 1089988771796639890) (lf 3195173) (lf 16643981390))) (node (node (lf 25840603766799) (lf 8929043885775664726162) (lf 123709890977949) (lf 3359091)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 15839543466) (lf 10469621788)) (node (lf 35736342749209) (lf 14698520779) (lf 1693419987324829752) (lf 12214452278)) (node (lf 1515689) (lf 14564368533) (lf 3424567) (lf 15369764960)))) (node (node (node (lf 1543626759) (lf 12684992683) (lf 66526963769417) (lf 3293509)) (node (lf 114909770817679) (lf 1396146674501828630) (lf 123709890961617) (lf 3383707)) (node (lf 120407060603027) (lf 175926223011896) (lf 1990771) (lf 126454441230366)) (node (lf 123708011454623) (lf 5302214727) (lf 3187075) (lf 136351925076026))) (node (node (lf 109962438246537) (lf 1433773) (lf 1558295504352788506) (lf 3539287)) (node (lf 1220629) (lf 136902151184565) (lf 1908965) (lf 126453501706256)) (node (lf 121506840682651) (lf 1745101) (lf 68727597867093) (lf 14631067738)) (node (lf 368681) (lf 1008921229187940496) (lf 3211543) (lf 15033172035))) (node (node (lf 15944059559947) (lf 63225878454323) (lf 68725718605853) (lf 3342691)) (node (lf 47832447049751) (lf 1548349) (lf 13282128667113555558440) (lf 1875992)) (node (lf 88521357615247) (lf 7047159881) (lf 2039991) (lf 117659421818926)) (node (lf 88859811084653856798556166) (lf 6241820755) (lf 3162407) (lf 14362124374))) (node (node (lf 43432789794827) (lf 3557187605) (lf 139103322218709) (lf 3539315)) (node (lf 50029859676187) (lf 139100906021037) (lf 68726792233005) (lf 15369207836)) (node (lf 53330676293663) (lf 5436448843) (lf 136904835801273) (lf 12214640694)) (node (lf 10994466657705893576714) (lf 1540279456911474758) (lf 3391803) (lf 138553498501216)))) (node (node (node (lf 4765048839) (lf 15906349229) (lf 136903762043093) (lf 3457353)) (node (lf 1812127763) (lf 12282388631) (lf 123709823844512) (lf 9663963152)) (node (lf 102815008776339) (lf 1441187618913452064) (lf 1666395641519685682) (lf 11677319203)) (node (lf 864779649745649808) (lf 1712209) (lf 3293443) (lf 117660629778496))) (node (node (lf 2885804043) (lf 12953444497) (lf 120960977617098) (lf 3490139)) (node (lf 116560313360530) (lf 1531963) (lf 57731273482279) (lf 10469212184)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 139104664576213) (lf 15436374118)) (node (lf 1417379) (lf 63227757748243) (lf 3391773) (lf 16912449603))) (node (node (lf 86321394720907) (lf 92484965266054652776169490) (lf 68725987057693) (lf 3309929)) (node (lf 118208171532435) (lf 68723839311931) (lf 16712016073) (lf 16912449560)) (node (lf 87971601760398) (lf 14564270279) (lf 1892567) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 7852466261) (lf 3244331) (lf 136353804124246))) (node (node (lf 87420906365067) (lf 12416622771) (lf 139103322218653) (lf 3408249)) (node (lf 32437673615379) (lf 139101174472877) (lf 1941677) (lf 138548935098396)) (node (lf 35736342732817) (lf 6241755149) (lf 1711436585663037500) (lf 136351656640566)) (node (lf 102816082649227) (lf 14564384979) (lf 3350935) (lf 16242221170))))) (node (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 66526426882133) (lf 3506497)) (node (lf 96217938911367) (lf 16443187381) (lf 1843297) (lf 3187075)) (node (lf 50031738707979) (lf 9298023808194401697964) (lf 843823) (lf 102265185058846)) (node (lf 53330676293657) (lf 15906513101) (lf 139104127525053) (lf 117660227125306))) (node (node (lf 13355901063) (lf 1360112928808026126) (lf 9150593986187843240136) (lf 3162451)) (node (lf 10134659219) (lf 35737953558569) (lf 16309346531) (lf 105562780467216)) (node (lf 120409073868947) (lf 680003) (lf 134706483585203) (lf 12483584058)) (node (lf 417827) (lf 53331750412305) (lf 3547567) (lf 126456722931776))) (node (node (lf 10403029131) (lf 12953395345) (lf 1810525) (lf 3408225)) (node (lf 47830836387863) (lf 1414162721943142426) (lf 15638257863) (lf 12482723864)) (node (lf 18144022421519) (lf 98531217785703672605851654) (lf 9298276040563618513108) (lf 16912449571)) (node (lf 1482925) (lf 120410819158163) (lf 3490079) (lf 1876046))) (node (node (lf 43431850270731) (lf 102816619585683) (lf 123709890978005) (lf 3285391)) (node (lf 963870385950048390) (lf 106115557187765) (lf 15906463915) (lf 102265050841116)) (node (lf 35736342749213) (lf 50033081294923) (lf 1693419988130267224) (lf 102266795671606)) (node (lf 7046897705) (lf 14295916693) (lf 3391797) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 138554706460786) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 66526426882121) (lf 3195205)) (node (lf 10035389081661512728588) (lf 1499191) (lf 1585320401323032608) (lf 3416479)) (node (lf 102815008792731) (lf 1581121) (lf 1941713) (lf 119857371365406)) (node (lf 123705863954589) (lf 5436465227) (lf 139104060407996) (lf 15369453626))) (node (node (lf 22541666230281) (lf 96218677297294) (lf 1558296054712647754) (lf 3408215)) (node (lf 12013756563) (lf 66524816023593) (lf 893029) (lf 123154966773776)) (node (lf 1286173) (lf 1679561) (lf 2007157) (lf 1335374)) (node (lf 1466531) (lf 123709085524113) (lf 3522833) (lf 639043))) (node (node (lf 11476885643) (lf 864786797510852752) (lf 53332555816989) (lf 3539297)) (node (lf 47832446984211) (lf 103366643826842) (lf 1908841) (lf 14362001432)) (node (lf 1288047087694594062) (lf 5436416071) (lf 2040051) (lf 105564793733166)) (node (lf 1368103) (lf 1089990970819895442) (lf 3227941) (lf 16912449614))) (node (node (lf 43432789811215) (lf 8929061900174174208146) (lf 139103053766869) (lf 3391859)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 15839346858) (lf 117658213859356)) (node (lf 53328528793625) (lf 14698504331) (lf 16712114361) (lf 117659958689846)) (node (lf 1384585) (lf 16443482325) (lf 3506487) (lf 126458870415456)))) (node (node (node (lf 2617368583) (lf 1548461) (lf 66526963769369) (lf 3342661)) (node (lf 14026940557) (lf 1396146674501730326) (lf 123709890896033) (lf 9663873040)) (node (lf 102814874558603) (lf 1441187618913452064) (lf 64329148424243) (lf 133051511095326)) (node (lf 123705863938193) (lf 5302214671) (lf 3195139) (lf 138550948364346))) (node (node (lf 1138699) (lf 12953444521) (lf 121510733439179) (lf 3359067)) (node (lf 29139004497941) (lf 1116998273120780468) (lf 1941733) (lf 133050571571216)) (node (lf 121508719763613) (lf 1876173) (lf 68727597867061) (lf 15033172003)) (node (lf 434221) (lf 1728595) (lf 3424537) (lf 15435874371))) (node (node (lf 24740957921293) (lf 32439284424723) (lf 68725987057749) (lf 3178857)) (node (lf 47832446984199) (lf 35738222026805) (lf 16712016103) (lf 15435874328)) (node (lf 720663361889681550) (lf 5973286921) (lf 1990887) (lf 119858445107246)) (node (lf 100617059360903) (lf 7852433491) (lf 3211559) (lf 15369683030))) (node (node (lf 25840603750407) (lf 4094107701) (lf 123709890928797) (lf 3342709)) (node (lf 32437539397651) (lf 139100906021021) (lf 1639370194458083372) (lf 126454307012636)) (node (lf 18143888220177) (lf 7315497035) (lf 1121530463204868280) (lf 15369420854)) (node (lf 102816082665643) (lf 1540279456911474710) (lf 3440955) (lf 15435874405)))) (node (node (node (lf 10134610055) (lf 1433647) (lf 123709622509769) (lf 3162443)) (node (lf 3422740499) (lf 828762948696850582) (lf 123709823778976) (lf 10939924496)) (node (lf 120407194820755) (lf 12953559225) (lf 1666395090623021106) (lf 11678277678)) (node (lf 1008894837821505680) (lf 53331750412365) (lf 3326211) (lf 119859653066816))) (node (node (lf 5033287691) (lf 1581231) (lf 120960977617050) (lf 3539291)) (node (lf 1237015) (lf 32439015923739) (lf 7047274567) (lf 10603446296)) (node (lf 8117414157133615939724) (lf 43435608825863) (lf 139104664576181) (lf 16241279011)) (node (lf 1482915) (lf 63228026183699) (lf 3359007) (lf 14362001486))) (node (node (lf 112709673787531) (lf 92487031301390908245950482) (lf 68725718556701) (lf 3342697)) (node (lf 100615985488007) (lf 33539064504349) (lf 16712016041) (lf 86871887822876)) (node (lf 87421510402190) (lf 14564335817) (lf 1892535) (lf 126455514972206)) (node (lf 8486322021408760414342) (lf 6241820693) (lf 3309867) (lf 138552827412566))) (node (node (lf 87420906365063) (lf 12685058227) (lf 139103053717661) (lf 3424633)) (node (lf 32437673615371) (lf 139101174472861) (lf 16980484269) (lf 10603487262)) (node (lf 53328528777233) (lf 14027432139) (lf 1711436585662906428) (lf 138550679928886)) (node (lf 12550791339) (lf 14564384967) (lf 3375425) (lf 16643981413))))) (node (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 3020251149) (lf 53332287348809) (lf 3522881)) (node (lf 711647915559436422) (lf 12685058197) (lf 53332555735073) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 9298023808194401697948) (lf 647215) (lf 105563719991326)) (node (lf 53330676293649) (lf 14027432077) (lf 139104597410012) (lf 119859250413626))) (node (node (lf 7305658333200028598407) (lf 11745452175) (lf 1008925627905638600) (lf 3277139)) (node (lf 10403111059) (lf 35737953558553) (lf 1089997568963535010) (lf 9664315408)) (node (lf 120409073868939) (lf 811075) (lf 16309313747) (lf 12885426211)) (node (lf 811043) (lf 15101206733) (lf 3383707) (lf 133053792796736))) (node (node (lf 10403045515) (lf 1581225) (lf 53332555817045) (lf 3440993)) (node (lf 47832447000599) (lf 103916399583387) (lf 15504007367) (lf 12885426200)) (node (lf 17044242358287) (lf 126458200129735) (lf 9298276040563618513076) (lf 16912769148)) (node (lf 1876141) (lf 120410953375891) (lf 3522847) (lf 15435874382))) (node (node (lf 17043571204103) (lf 133603213631667) (lf 123709890977997) (lf 3309935)) (node (lf 31338296188951) (lf 106115557187757) (lf 15235375275) (lf 105563585773596)) (node (lf 53328528793629) (lf 50033081278475) (lf 1693419988130267192) (lf 105565330604086)) (node (lf 10920940896786378440712) (lf 14832836821) (lf 3359031) (lf 138553095848026)))) (node (node (node (node (lf 89070240874630) (lf 138555109113976) (lf 89070240874630) (lf 89070240874630)) (lf 7315234829) (lf 66526426882073) (lf 3227973)) (node (lf 10035389081661512728584) (lf 31339772796951) (lf 1585320401054597152) (lf 3441021)) (node (lf 120407194837147) (lf 35738222010401) (lf 1908945) (lf 123155906297886)) (node (lf 106113677910161) (lf 5436465223) (lf 1139544861982818492) (lf 126456320278586))) (node (node (lf 40133852274697) (lf 12953444525) (lf 1558296054712647706) (lf 3424599)) (node (lf 14161240211) (lf 66524816023577) (lf 958565) (lf 9664503824)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 68727597867123) (lf 14362001443)) (node (lf 1859747) (lf 14027399313) (lf 3178773) (lf 14362001475))) (node (node (lf 13624369291) (lf 1466419) (lf 68725718605909) (lf 3162467)) (node (lf 30238650327047) (lf 103366643761306) (lf 66527500754985) (lf 14630469656)) (node (lf 1288047087694561294) (lf 7047094345) (lf 2040039) (lf 11677491246)) (node (lf 56628540153895) (lf 1744981) (lf 3309861) (lf 119861129461846))) (node (node (lf 43433863553039) (lf 1482805) (lf 139103053766861) (lf 3424627)) (node (lf 1269787) (lf 139100906021045) (lf 15168258218) (lf 119857237147676)) (node (lf 35736342749201) (lf 119860459298954) (lf 16712016089) (lf 119858981978166)) (node (lf 1908905) (lf 1761367) (lf 3522871) (lf 133055940280416)))) (node (node (node (lf 2617434119) (lf 1941677) (lf 66526426767385) (lf 3162439)) (node (lf 7674566190327676371080) (lf 1396146124410372118) (lf 123709622460577) (lf 85771570872336)) (node (lf 120407060603019) (lf 175926223011872) (lf 1666395641519816786) (lf 136350046027806)) (node (lf 123708011454621) (lf 5302181903) (lf 3227907) (lf 12885450816))) (node (node (lf 2885787659) (lf 11745435793) (lf 121510733439131) (lf 3391835)) (node (lf 10182981059645553156114) (lf 1116994424628740264) (lf 2007269) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 1876181) (lf 112434676557187076642734132) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 63227757764691) (lf 3522841) (lf 16241279043))) (node (node (lf 42333143965709) (lf 63225878470707) (lf 68725987057741) (lf 3211625)) (node (lf 84023517546404981246148614) (lf 35738222026797) (lf 15638257865) (lf 16241279000)) (node (lf 87971601793174) (lf 7047028745) (lf 1990871) (lf 123156980039726)) (node (lf 127005338427527) (lf 5704933397) (lf 3309863) (lf 126458199326806))) (node (node (lf 43432789794823) (lf 7852204085) (lf 139103322218701) (lf 3252619)) (node (lf 32437539397643) (lf 106115557138589) (lf 2072813) (lf 133051376877596)) (node (lf 35736342732825) (lf 6241787981) (lf 2072701) (lf 126456051843126)) (node (lf 11745468587) (lf 1540279456911376406) (lf 3506491) (lf 15436914790)))) (node (node (node (lf 11208351879) (lf 3154468903) (lf 136903762043081) (lf 3342667)) (node (lf 5570224147) (lf 1515577) (lf 123709555343520) (lf 95667175669776)) (node (lf 102815008776331) (lf 106115490054304) (lf 16443662563) (lf 12214255651)) (node (lf 1008911880453062800) (lf 44535523155985) (lf 3350935) (lf 123158187999296))) (node (node (lf 2885902347) (lf 1433745) (lf 120960977551514) (lf 3244381)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 7047274535) (lf 1335320)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 139104933028053) (lf 16241680498)) (node (lf 1417385) (lf 102157552558725185994768402) (lf 3408159) (lf 14630469710))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 68725718491165) (lf 3244397)) (node (lf 118208171532423) (lf 68723570860061) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 1318945) (lf 15638143177) (lf 1761463) (lf 133052584837166)) (node (lf 3825541159) (lf 14564368595) (lf 3359023) (lf 123159932829786))) (node (node (lf 96216999387271) (lf 16443154611) (lf 139103053652125) (lf 3449251)) (node (lf 50029859659787) (lf 139100905971869) (lf 16980484301) (lf 10940039198)) (node (lf 53330676293661) (lf 14832738507) (lf 1711436585126035516) (lf 105565599039546)) (node (lf 11745452171) (lf 972895731106496662) (lf 3408193) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f2408c35d0671 0x204e2fe85bd8d26 0x1a4c2fe48158296 0x20664098316902f) (w 0x181a40dc1010295 0x207618c86078b4a 0x171418c85a30c09 0x208633f867c903f)) (q (w 0xc642b388238c02 0x177e34985de904b 0x19f4413c67f0c8d 0x20a62b4848f0cfb) (w 0x190a415c173091d 0x1a4c33c482d8b7a 0x20c61578568905f 0xc622f8c6930be1))) (q (q (w 0x20d62b488339046 0x1b32417c82f0bcd 0xdf44084837882a 0x171e2d285c69073) (w 0x1b4241dc1fd0459 0x4040a6483d881e 0x5cc0b786ac907f 0x6b4134800e9083)) (q (w 0x210e0c8815a84d3 0xa42070c0e102b9 0xb6c18948458552 0x5b4061814e908f) (w 0x212e2f885fc9093 0x64c0ad484d857e 0x21462e0814e909f 0x1e743cf84690f55)))) (q (q (q (w 0x215627b851090a7 0x126c24e83df1071 0x183a42bc43f087a 0x1184195863f0cee) (w 0x216627b84e888c3 0x216e18b8813029d 0x2176345868d0c89 0x3a42fc731001d)) (q (w 0x1d2439088618106 0x1d1c430876290c7 0x2196325864890c3 0x21a624688678c0a) (w 0x17aa435c3ab093d 0x20b424645a18b42 0x1a2c34685fe90db 0x3a438c31710df))) (q (q (w 0x18d208bc113022e 0x21ce32186358d26 0x17ca2fbc5a30bed 0x21d62df85f38d1a) (w 0x1e1a2fbc5f70c75 0x3a08bc725022e 0x44408a87338e66 0x1a2208bc1170232)) (q (w 0x21a418b48778c6a 0x21ee3a3800e90f3 0x3a394c729001d 0x1c9400747378e6e) (w 0xcac2cf86148e4b 0x11cc19c487d8ba2 0x219c18b487f88ee 0x179e34985e69103))))) (q (q (q (q (w 0x17f2441c8230ad1 0x221e14a88858bce 0x161a444c5a30bd9 0x18ba445c4b5096e) (w 0x223e2e0888d8cfe 0x1a4c315489187ee 0x170244ac6791127 0x1c8400748978b42)) (q (w 0x1db415487da8e43 0x11bc19c48998f36 0x1db4204877a9137 0x224c321489d8ee2) (w 0x1a2e346868a913f 0x18aa2e2c5a30b89 0xaa43f8462b902e 0x123240bc7710f3e))) (q (q (w 0x72a2d1c5a30c92 0x1cc43a982e5046a 0x192610a87850faa 0x72a0a4c8910291) (w 0xcaa398c7d50e62 0x12dc2c448a18c16 0x1d1c0e548a3896a 0x167c2e847479006)) (q (w 0x2ac21e459f836e 0x229604181588ba3 0x1cca453c12302b9 0x22a6091811f0236) (w 0x47c455c08302b9 0x22be0fe84ec915b 0x1882458c4a509d5 0xeac43f46218d26)))) (q (q (q (w 0x22d634686369167 0x22e621788b78c5a 0x1df22d8c6870b61 0x214245dc7751166) (w 0x53a2f5c5eb0cfe 0x140c38448519122 0xb6437d48bd8e26 0xb6437a48bf85b6)) (q (w 0xb643c848c18f1e 0xb8c3b148c38dee 0x141c3cc48c58dc2 0x53a464c74d118f) (w 0x1c7400748cb903e 0x233628187a48e3b 0x140c3eb48cf8f32 0x1cb400748d18f7a))) (q (q (w 0x76e0d481da8e5b 0x1e3c38980f10de9 0x1d4c204876091a7 0xae40e082b491ab) (w 0xae633f866e856b 0xc52337c6930cd5 0x235e2be869390de 0x124246cc86f0af9)) (q (w 0x155c40244918cfa 0x15543ec48db8ab6 0xb3246dc8db0fae 0x164246ec27b0502) (w 0x42e488df8d0a 0x14c42b448e1836e 0x238e20a85688a63 0x19b2472c52f0e2d)))))) (q (q (q (q (q (w 0x19bc33c466d8d1a 0x14bc2a787da91cf 0x23a646d87dd0fae 0x169e2d3866b0a31) (w 0x1b42335c5fd049e 0x1f6a475c7f10556 0x1f5a476c8070ab6 0x23b6476854f0aa2)) (q (w 0x1b32472c8e50e31 0x15443ec48ef854e 0x93c14e48f18a9a 0x164c2c8800091e7) (w 0x4742e8815c8b23 0x1746297851a8b27 0x23d60d481ab0459 0x23de15382a90db1))) (q (q (w 0x1d3247cc84b0585 0x17e247dc7490552 0x14bc2be45a58b4a 0x238e15588e28bf3) (w 0x129a248c4150922 0x13ba47ec1af0962 0x13aa47fc04d009e 0x12c277490189e2)) (q (w 0xaa418c49038092 0x241e27b84ea920b 0x162a484c2ab0d95 0x161a485c52d05a6) (w 0xaa4383490d89ee 0x154c2a8876c921f 0x153c2a684a69223 0x15642ae84a69227)))) (q (q (q (w 0x226e236889a922b 0xc54442c8850525 0x2466092843c922f 0x246e2c682890b0d) (w 0x85c48ec2150b19 0x7a401181dc923f 0x95c1604921845a 0x24961f183ca9247)) (q (w 0x1442493c4d70a21 0xfb42c6492989e2 0x189634286249257 0x24b619583bf0c16) (w 0x1872497c52d0ad1 0x64c0ab461d8d0a 0x24ce29787cc9263 0x1ea249ac2eb0b15))) (q (q (w 0x119c19c49378556 0x24ee16f86e69273 0x137a49ec3e70671 0xce226fc51103de) (w 0xc0a49fc419083a 0x63424e4941842a 0x251621183389287 0x15a249cc4651271)) (q (w 0x25262978947881e 0x3a4a5c1ff0459 0x237c30546bf8d7e 0x3a305c32b0002) (w 0x7ac15b41b98372 0xeac19c48df863e 0x253e03d8158929b 0x254624f83830935))))) (q (q (q (q (w 0x254e19683330852 0x25560ac80a7109d 0x6da133c26705a1 0xd7424d487d90fa) (w 0xfa42c34957893a 0x1f3c07c86ec92b3 0x1ec0c8815892b7 0x257e440848a92bb)) (q (w 0x16fa4b0c0c50295 0x21d40a649638d1a 0x259616d816f0582 0xac601682b101d9) (w 0x129e2ab855b094d 0xd961b283670c15 0xc521b3c5eb0525 0x14942a445eb85c6))) (q (q (w 0x220c18a452584fe 0x1dc41d886a092cf 0xb324b4c1850302 0x227c247496b8246) (w 0x258c31b496d87ee 0x251621089448c6f 0xb2a4a6c3a71299 0x123a4b1c27f0512)) (q (w 0x1b41d2814d105a 0x25c6078814a92df 0x58e34a81630d75 0x122a4b9c1e90459) (w 0x187a4bac42f10e6 0x41b4859d0bf6 0x25de08781588c3f 0x1b024bcc9030111)))) (q (q (q (w 0x2224318497b82da 0x225e44b82929113 0x140c3ae497d8296 0x18bc413848a92ff) (w 0x209e4bf87508c5f 0xfd44c0c88f029d 0x2246448814a9307 0x123a4c2c20104cd)) (q (w 0xbf418f49878742 0x262e4bd87009313 0xcaa4c6c4150d81 0x39c36046158c2a) (w 0x263e20786c081cf 0x1b02437c86f0afd 0x18c24c8c7490556 0x3940ae46318c96))) (q (q (w 0x17be30485ee9327 0x5324cac2df0581 0x52a416c48d105a 0x22341fa499781a6) (w 0x183e307832a9333 0x209a4cdc6430911 0x119c21d499d8aaa 0x404218499f86d6)) (q (w 0x184e309832a9343 0x14b4244867d0ac9 0x268e2c68589088a 0x26963a6824b0d3d) (w 0x110a31dc64b0c75 0x34c149464b824e 0x13a4028836e934f 0x208c18a49a989d6))))))) (q (q (q (q (q (q (w 0x14ec23985869357 0x12741f3849e935b 0x26c617482cc935f 0x135428849b3821a) (w 0x26de1578966936b 0x9b24dcc06d0299 0x6a40ec426d835a 0x151625b854483b3)) (q (w 0x152a2a4c4b70a91 0x6b4135454b896e 0x80e0d5820284d7 0x151a0eec1a903b9) (w 0x6bc4894547896e 0x24560d789149227 0x129a292c4b70a49 0x68c0f944a7835e))) (q (q (w 0x134e25584d283e7 0x14da1b4c32306d1 0x69412e4537895e 0x96e0d2825a84bb) (w 0xf0227ac4ad09e9 0xc941df43c1864a 0x74e0d081d2877f 0x128a1a2c3210689)) (q (w 0x20c4a544a3834e 0x23d647a89209377 0xd9230fc3230c3d 0x166c00043658646) (w 0x16762ce80008b37 0x22cac5950001 0x166400045978b2e 0x16662e481b68003)))) (q (q (q (w 0x6da2e4c5cb036d 0x173c0db45cb8b9a 0x79e2ec81e6836f 0xcaa13cc5e504f1) (w 0x184419545cd8c1a 0xd6630d83588657 0x16ea284c6670a11 0x1a3413c45bb8d1a)) (q (w 0x16d633f85b484f3 0x16aa0f3c67f03cd 0x19a41ac45ab8cd2 0x16b630485ac86b3) (w 0x193a2dbc6090b6d 0x1a1430b45cf8d0a 0x174e34285d28bb3 0x17222cac6870b29))) (q (q (w 0x1a1c2e645c98d0e 0x179633b86588b9b 0x172a2cbc6770b2d 0x19dc30745cb8cee) (w 0x633280008c13 0x166a195c6650655 0x1904309459b8c82 0x16762fd859c8c1b)) (q (w 0x3a0d4c1a9001d 0x6bc00741bd837a 0x6ae0d5800e835f 0x3a0d6c1ad001d) (w 0x1bfc00741bb8376 0x183e39d800e8bf7 0x3a308c73f001d 0x1d0c00746138dbe))))) (q (q (q (q (w 0x3e34e800e8c2f 0x72a003c0070395 0x340e5400b8016 0x12a419384a2801b) (w 0x128e1f185248397 0x1832292c17112dd 0xb02202c40d080a 0x3e44ca440d8be6)) (q (w 0x2c00381ac8c37 0x193e16c83148c83 0x39232cc31f0e99 0x22541fa4665803a) (w 0x264406986678ad2 0x10342df46698e92 0x19de27f84de881b 0x53c06880cb0b39))) (q (q (w 0x15fc43b84308cff 0x29414380ba8d0b 0x2ee0ab8139027a 0x11e41d481950939) (w 0xc64411856a827b 0x1c72143c511099a 0x1a1e005800d000e 0x1b0437080f312c1)) (q (w 0x2662346c15f032e 0x163234ec5c1081e 0x4643a546df85d6 0x17ac18a86e105b6) (w 0x1b8408787008dff 0xabc37f817702d6 0x1cee43b842e8e3b 0x1c04360840f0cd1)))) (q (q (q (w 0x23642f546698326 0x19a43a688c50e7f 0x1d4c4c8815f0772 0x11142ad855d135e) (w 0x11943aa84750dc2 0x19a623987630a5e 0x103c333c0c70ccd 0x1d0e18f829f0d82)) (q (w 0x24c40ac801d12f1 0x3bc07984a10e02 0x18d4337842f0a2e 0x1d0c169857d0d12) (w 0x1cfa3a1c3b90a5e 0x1d3447d88c502f6 0x15743a987490e86 0x12541d8869f0ab6))) (q (q (w 0x14bc3aa86e1088a 0x1d8441386690ec6 0xce4232847508e6 0x19a64ce875f0eb6) (w 0x19a439fc54f104d 0x18de31b842e8cd3 0xb7c07c873b0af9 0x18ae31583188e77)) (q (w 0x1d0e25084f109d1 0x15f2411c3e30b15 0x14bc22982e310e2 0x1a72438c17b104f) (w 0x1c041dc868d018a 0xfd2346c6c10326 0xaac333469d818e 0x3140b489828ccf)))))) (q (q (q (q (q (w 0x1b436088d9881e 0x25be334849a9243 0x1d724bcc90d0ec5 0x26663a489958aba) (w 0x14bc4dec6670a06 0x1d444bcc979137f 0xfa43a986c10772 0xce44b784010832)) (q (w 0x1d7c3b086690eb6 0x13dc4d4496f933a 0x270e06283f49383 0x19e418a890b0ad1) (w 0x242e31988930c0e 0xfcc06383411331 0x26fc3b1890b07ea 0x1d344c786c1055e))) (q (q (w 0x1d440af83b90d1a 0x13d430686609333 0x271e2ad897e938b 0x1d444cc89c98ea6) (w 0x25bc4ce875f0cd2 0x1f40ad496f8ec2 0xd0403681489333 0xa4c28a85688293)) (q (w 0x15743a489911397 0x17043ae85a11042 0x1b44b0814911b2 0x1b04380840f018a) (w 0x66a0a4c15f0326 0x26544c849cd8262 0x16f42fe86ff0a06 0x103c4db46ff82be)))) (q (q (q (w 0x63446289958d82 0x14bc37f89b90e02 0x1bfe077815f0aee 0x161c169852d1329) (w 0x1bfc3b184f70b1a 0x10f407781490e9a 0x57c3a8899d0ebe 0x12641d8869f0936)) (q (w 0x103c4bc46ff8cd2 0x1bfc1da83e30d82 0x26743af875b0672 0x1d444e486690ea2) (w 0x1bfe4b787550ec2 0x2582462c55d0e91 0x48c3a5499582d2 0x2654149870104ae))) (q (q (w 0x15a434185c70bde 0x15743a482ab018e 0xec434f85030eba 0x52434f49c981de) (w 0x3bc4e4849d0332 0xabc441871c8293 0x1d8c29781490e9a 0x1b0421e8751121a)) (q (w 0xf7c1f487530293 0x1d5437f84010832 0x19a43ad833912de 0x19a64ce875f0ec2) (w 0x1cea37fc3750c3d 0x153c4bf471d88a6 0x14fe29f85868e77 0x10ba334c73f0cd1))))) (q (q (q (q (w 0x19a239fc0f308a6 0x248434f4883874e 0xa242a44921832a 0x13fc4b7c58d121a) (w 0x1d4c346874c9393 0x137c370855b104e 0xe9c24c838908f2 0x1d844a8815f0eb6)) (q (w 0x1a364ce875f0cd2 0x1d8c23b88830931 0x1a363aa86690d1a 0x20842b284cd0a21) (w 0x113c30649518c72 0xcec0e5842d0ca2 0x19bc1f985170726 0x12e42b286791126))) (q (q (w 0x254428884df099a 0xee4297837109f2 0x113e1bf84e886e3 0x1a1a4a8c99d0ebd) (w 0x5fc4af46878eb6 0x144412483b2939f 0xe3c24449d189b2 0x22d4446864507e6)) (q (w 0x227c1f946398c72 0x10b41c683930912 0x274434346398c72 0x27462a183330602) (w 0x1a1a4e9c1e509a5 0xee431c49d5848e 0x1d742ad87530c73 0x11fc19c49d78a06)))) (q (q (q (w 0xbf42c6847d88fa 0x59c0b986e10e9a 0xf9c4ac41678eb6 0x2766121868692b3) (w 0x25644b749db8492 0x277e0c2831493bb 0x15e42be820d09e9 0x278e2ad84de93c3)) (q (w 0x24a24f2c98d0ec1 0x24a62b28579099a 0x26960c281831349 0x27824ebc9e513ad) (w 0x197433184d30652 0x8340f282750b3e 0x15e42be85650ad2 0x1914323868b1042))) (q (q (w 0xcbc4e842758912 0x13dc4b785870b1a 0x1d8c37085030eba 0x275c222844b089a) (w 0x1b02331c4850a26 0x15544bf49a5934a 0x198e331895093a3 0x1c024a8c9a5091d)) (q (w 0xc7c0c586c1018a 0x14444ed83b2934b 0x13344b7832f0666 0x161c29682890aca) (w 0x6da4ebc7610b1a 0xc6413782e1055a 0x9243a68687062e 0xab638d87590496)))))))) (q (q (q (q (q (q (q (w 0xfcc1fb809f0781 0x1c04087815485c3 0xc3c32c4145828a 0x57c030814482ab) (w 0x90c1564145817a 0x25441d284870d3e 0x1824306863f08c6 0x2542156c74f0eb2)) (q (w 0x43c21e430f8742 0x1b8424781670e02 0xc3c156845906ee 0x1a0c340860710ca) (w 0x25bc4eb832f07c6 0x1d843b184f70b0e 0x1d5446a8445090a 0x15944e9856882cf))) (q (q (w 0xc64147825a855b 0x9c4125874d05b6 0x1d2c12b88c484b7 0x145c1da843d0232) (w 0xab433c866f0a32 0x183432b86510396 0x9c63a787590b9a 0x14bc22b875d088a)) (q (w 0x23ea187c45b0dc2 0x11664d283c18aba 0x15ec2b482d3053e 0x1914323868b1042) (w 0x13c446a87530ec2 0x10f4087898a88c7 0xed446a8463091e 0x23543a983f307ee)))) (q (q (q (w 0x57c14f815488c7 0x15ec247856905a6 0x224c34586470cf2 0xcec231862d111a) (w 0x1114278830f0742 0x1d7c29788d50ea6 0x59c22d86e10ec2 0x140c3ae87550aaa)) (q (w 0x96c28c41558cc6 0x19e4303866f062e 0x15940e5874d0d06 0xeec32885e30496) (w 0xfdc306869f099a 0xe94243851107e6 0x1d641cd838f0742 0x96e29784570e9e))) (q (q (w 0x5161fb81450731 0x1b8429782710eb9 0x1d4c169845884e3 0x14bc46a8569053e) (w 0xbdc343430f8ec2 0x1d341238241134a 0x15a414f830f062e 0x193432386071042)) (q (w 0x14bc46a8753091e 0x39c2b4430f8ec2 0xd8c0a286231042 0xfdc1da830f0876) (w 0x96c138833b07e6 0x115c46a8753088a 0x1b843b0875f0a5e 0x1d542aa816708b6))))) (q (q (q (q (w 0x55433185030eba 0x173432b82ac81cf 0x80c4d983c0828b 0x93c25084eb0422) (w 0xed41b6851b0a2e 0x1c04087843d087e 0x14441cd848f12f6 0x19e42b28569099a)) (q (w 0x2234449866d0c8e 0x1b840aa80e70c5a 0x1d7c0b3845b0a5e 0x235422287610aaa) (w 0x198c3aa85030eba 0x13dc2aa896e81cf 0x39c1e784550ec6 0x39e22285030eba))) (q (q (w 0x55628d828f1189 0x146428b80a3077d 0x13e41b584e882cf 0x39e4e380e684b7) (w 0x197c33d868b13c1 0x5162978609028a 0x278415685e50cbd 0x18b4449868b0cf2)) (q (w 0xe740a283b707e6 0x14bc281838f0742 0x516281852f04ea 0x215434f84d913b1) (w 0x2194244839b074a 0x275c4b785430d02 0x5143b184f7121a 0x1d3c3ac85030eba)))) (q (q (q (w 0x144c24287610e36 0x2752138c0e70ea6 0x8544af874d05f2 0x5541fa427585a6) (w 0x1a4032859c82ab 0x55402a83bb011a 0x9bc0f2865d0b3e 0x14b42a48569055a)) (q (w 0x208413a89a30b12 0x5f42d688930cde 0x1a7c32686430c8e 0x21541cd83af0912) (w 0x11c41a584d70dc2 0x1d8c27b846d1136 0x1d6c28181450eba 0x1d8438d874f0eb2))) (q (q (w 0x39c3a986630eaa 0x1d7a032c2710a26 0x15e2032c06513a2 0x19bc34585170e86) (w 0x192073c6790cf6 0x21742454065938e 0x1920aac57d028b 0x13aa032c761131a)) (q (w 0xb644e741e58a3e 0x9d613e826a84e3 0xc3e168828f859e 0xefe1ae835f10a9) (w 0xf2a1e0c35f0a21 0x267c1e7c43f015e 0xdae199846706d6 0x253424c84010291)))))) (q (q (q (q (q (w 0x1b020a4c32f0eb6 0x253424c8401137e 0x1d5c3a987610eb6 0xdc222cc32f00ca) (w 0x1d6c1d3868d0802 0x1d543b0874f0eb2 0xdc603287570cd2 0x118e0c689210e01)) (q (w 0x1162243c94d0939 0xdac1b84459876a 0x1d5c334875f0ea6 0x11640a4436b80ca) (w 0x1d4c03287570ec2 0x263c2b441498ebe 0x1a3c410855d1322 0x135c28884f10af2))) (q (q (w 0x524222897f0756 0x14bc03287570ea6 0xcbc2a287610ebe 0x1b020a4c76306d6) (w 0x1d8424c840112f2 0xee403287570756 0x10044de86c086e3 0xdc42418463093e)) (q (w 0x1d4c0a487550772 0xcb43b0875f0a5e 0x151403287570756 0x5263b1836b065e) (w 0x5221b5c34107e5 0x7e4167414993a2 0x106424d437185ce 0xeac4414459890e)))) (q (q (q (w 0x208449444638932 0x271c0a444d98d16 0xe14199896e8293 0xe164ab849d0cd2) (w 0x1d5c2d6c3bf10d5 0xe1443f814900ca 0x1943ab81490eb6 0xccc4e48148870b)) (q (w 0x173603287570cd2 0x1d5c0a483bf08c5 0x23f2231c5cd00ca 0x13dc42a89a909ae) (w 0x11dc234849509af 0xe1423185cd90fe 0x1943ab81490eb6 0x7ca032c73b133a))) (q (q (w 0xe162e581498bb6 0x118e1cd84db10a9 0x32e1dd80cb07f1 0x106e20f841b0671) (w 0x107e1f383831021 0x10ea2f1c4f90a21 0xb6c18a43cf879e 0x182616d83168bcb)) (q (w 0xb2c16780ad04d5 0x152e144854a8c47 0x18fe27e83010b19 0x215232cc4cd10a9) (w 0xb6c4af465d929a 0xdae1dc836a8cbf 0x52a2f1c94d0bc5 0x14042c446638186))))) (q (q (q (q (w 0x186419483448cd3 0x10404d859d0c3e 0xfcc216842f0032 0x18741b4404187ea) (w 0x102c34e43299142 0x226c29f833886d3 0x1061dc80408a7f 0x136632284d90c8d)) (q (w 0x256421246198916 0x122a30ec4f7077e 0xcbc240467b8cfa 0x1a0628a82928cfb) (w 0x24f2343c0d3029d 0x256419c468d86fe 0x1932347c4f7077e 0xccc212469d903a))) (q (q (w 0x18d40204425865a 0x10624586431126 0x245a34fc409091d 0x2722370c2db04ae) (w 0x7a40ec471b8666 0x1cee1dc83f483b3 0x259a3a1c3b907e5 0xee44c1474b8a5e)) (q (w 0x3640ab474d818a 0x60415788348e9f 0x19603287508eaf 0x127c24e842310fd) (w 0x1d6e06183668eb3 0xf2a3aec53d0b15 0x116c0aa47618162 0x20460a285788ec7)))) (q (q (q (w 0x1a8240ec0f9085d 0x1daa441c6e30312 0x112c32f48c58a0e 0x1a7634e848e8cbf) (w 0x2356361839b055e 0x257a47dc1090e41 0x1b0a48bc2e308b6 0x1b0a490c77b081e)) (q (w 0xabc3bd49298306 0x25460fe82d0927b 0x15fa4bcc1770d85 0x42c47d497b85be) (w 0x21be437860891f7 0x1b8a4bfc20105a1 0x262e350844d0312 0x263607d80fd0b39))) (q (q (w 0x263e16d88f90c11 0x264623c84750671 0x110a4cec44d04e1 0x9f4168499f8246) (w 0x1c824d2c2cf1347 0x26ce3ba800d0016 0x8fc350818711a9 0x23563b8823d0ece)) (q (w 0xb3c22581170dc5 0x1d9426c82d305c6 0x181c304852f062e 0x123c42a864d0efa) (w 0x61c46a876b074a 0x8fc11e86a10ece 0x156c3bb41178ee2 0x46416744d98a06))))))) (q (q (q (q (q (q (w 0x26f62a7877a91ab 0x26fe281854f0eed 0x1d9c35087570d85 0x1d24200823d047e) (w 0x26fc3bd852f0a0e 0x1de41ae88550efa 0xd7c28187770aaa 0x7c11481d8938f)) (q (w 0x271e4e3876a83b3 0x1866297844b0c31 0x24324d9c0071365 0x13542b888fd089e) (w 0x272642a84f70d1e 0x1daa2b7c56f0a21 0x1db44e7c44b0c72 0x13e44a2841b0ee2))) (q (q (w 0x1dd44e4877d0ade 0x1d9a20dc7790802 0x60c0c286a10496 0x15be20086190d86) (w 0x1d0c21683930ed5 0x15e434488930c6a 0x1b43b545798772 0x1a84381874d0c33)) (q (w 0x114c3718195031a 0x1b0c3b6815f0af2 0x15bc3b8893f093a 0xce43be83e70a5e) (w 0x1dd427884f909ee 0x15be3bc89c70802 0x1dc437189430e05 0x1114225845301fe)))) (q (q (q (w 0xd8c2cd842d0866 0x72c04e84e90ca2 0x145c28d80190942 0x1da41dc874307ea) (w 0x278c3b640198e3e 0x224c31a866f0032 0x100429785650cf2 0x12e428884cd0ef2)) (q (w 0x106c3bd856f09be 0x187200cc9c70eea 0x1a3c38d887f13c6 0x1dec2b780190efa) (w 0x664e387750836 0x106e3bb85030ed5 0xb6c21e80ef0585 0xce43b283e707be))) (q (q (w 0x13ac12d81f103fa 0x1dd411e87670986 0x1d242818777138e 0x1a0c2d2850b0a0e) (w 0x1334200852f0aca 0x1a3c44d871a8987 0x44c0cd89ae8adf 0x75c39081170b26)) (q (w 0x138427284cb03b2 0xf7c21d843d06da 0x8fc27c833907ce 0x1d242618511047a) (w 0x100428185070eee 0x158c2b7877d0ef2 0x1dd44e380190ede 0x140c3bb854f0ef6))))) (q (q (q (q (w 0x89c27640198ed6 0x7662838748822f 0x64261c5550835 0x138622580408033) (w 0x24fc3b6874d0d85 0xf3a2b7c4010eea 0x1ddc2aa843b07f6 0x13643b643fb8a06)) (q (w 0x187608085248af3 0x112c31c855b0ed9 0x1dbc31cc5550ef2 0x1dd420f833307f6) (w 0x641d3877106fa 0xfee28187770802 0xfec3be854f0e35 0x1ddc3ba841f0aaa))) (q (q (w 0xeca1fdc0190a06 0x100431c4943847e 0x24343be85030eee 0x271c1fd833907d2) (w 0x18e63ba8019083e 0xabc4e4c23d0ecd 0xee407389d18ad2 0x1ddc2aa87790a5e)) (q (w 0x39e28387490a06 0x3bc08689b90e05 0x1a0c09d87650b8e 0x259c2b482d305b6) (w 0x1b8c4e48969055e 0x1de4073852f08a6 0x1db436186a10aaa 0x24fc24b83b10ef6)))) (q (q (q (w 0x1dbc31c87710842 0x1004486843b0efa 0x140c3bb8019083e 0xfa41f585070e92) (w 0x271c1fd833907be 0x8fc3a440e78eea 0x31436146398a0e 0xfec31c83b292d3)) (q (w 0x132a31cc019138e 0x21411684e70a1e 0x132e08e872103ae 0x26542e0882113a1) (w 0x3bc29784cb0e06 0x1dec3b686c30d42 0x108449f83b1087a 0x24343bc877d0c72))) (q (q (w 0x107c200855506da 0x1d2428187770032 0xce41ef83e90a0e 0x39c3ba89c707f6) (w 0x15542b787788997 0x1b0c350816900da 0x250c28187770762 0x1d243b78019138e)) (q (w 0x139e1fd84cb0a0e 0x1c0c0ac84971285 0xdbc027804b09ce 0x1d241fd80e70996) (w 0x6600c89c70a0e 0x1daa073c1fd059d 0x77411640198032 0x162a1fdc1ff12e6)))))) (q (q (q (q (q (w 0xee445c44cb84fa 0x31442844e78e86 0x15be4df876a8a1f 0x3bc08685250e05) (w 0x1d9437181fd059e 0xc5c30482d305c6 0x61c247864d0c0e 0x8fc3b386a1074a)) (q (w 0xfa4486877d047a 0x10043ba833907ce 0x1dac2838749138e 0x12141fe84248c73) (w 0xff62b786390032 0x263a212c4c709d1 0x10f4381816f01de 0xf7c0ad86a10ece))) (q (q (w 0xec411e836f0eca 0x7f41be8839092e 0xc012802103e2 0xd2427585110efa) (w 0x156c26384c513ba 0x15bc4e387750aaa 0x1d241fe8771084a 0x1dac28187770a0e)) (q (w 0x1dd4212868d0032 0x140c3bb8019138e 0x1d5c35040198ed6 0x14bc11e823f0ece) (w 0x1df42aa86c30ef2 0x15bc3bd801909ee 0x140c28387770e92 0x56200cc4010ed6)))) (q (q (q (w 0xd260868025831a 0x10b21fec4450915 0xb2a212c48b10e6 0x46c390449784c6) (w 0xe041b744c5823e 0x26ca263c4ef09d6 0x24443bd456f8eea 0xb2a31cc4150816)) (q (w 0x392346c2cf015a 0x86402f47578012 0x53210cc1390276 0xf8c2a4483981e6) (w 0x226c21e45218a42 0x21ce12b851890a3 0x6b2488c27f04d5 0x145a4a1c0a9003a))) (q (q (w 0x23e418b48e791ce 0x26ce13e830a932b 0x221c18c49c7842a 0x274605481ac910f) (w 0xc3a4e9c23d033d 0x6a411649d583f6 0xa9c44349d78356 0xb640bd8316910f)) (q (w 0x276e06d815693b3 0x146a4f0c5f10581 0x95c14849e384ae 0xc9c25488e093cb) (w 0x152e2c1854a93cf 0x160e08e80ab02b9 0x10fa3abc0030ead 0x27a632583cb07c2))))) (q (q (q (q (w 0xf2a418c40f1061 0x208c42849eb87c2 0x1f9a236c32f08da 0x9f413648238a5e) (w 0x27be085815893db 0x14e029805511c1 0xe06275838109dd 0x1be03780790d31)) (q (w 0x1bc384806b0d4d 0xd1e1a3802680df 0x1e7c38381710d49 0x27c6086815691c3) (w 0x1e0c38480f10dd5 0x27d622d848a93e7 0xd9a27dc4fb09d5 0x1e438349f781a6))) (q (q (w 0x1c30849f98f32 0x1a4fdc7fb0016 0x1c924fec235045e 0x1c963c6800b000e) (w 0x56a4ffc12305a1 0xee44ba4a01810a 0x1c9600687249407 0xf32502c11f059d)) (q (w 0x17ea1e6c43707c2 0x3438880070016 0x343944a078e22 0x28263d180070016) (w 0x15a2505c52f0e39 0x47c394467b8cf6 0x2c42214a0d8236 0x1e941a0879a941f)))) (q (q (q (w 0x284e48a84c69423 0xb2a38ec3b90e39 0xbcc3114a158502 0xf261f083c8942f) (w 0x8b21f0c92b0a91 0x13f4275454983ee 0x7d410a82ce9257 0x285613d8a149433)) (q (w 0x1bea1f0c3e10a8d 0x276a2a3c44b089a 0x46c4ed4a1b8212 0x204041800e93b7) (w 0x2140ae4a1d810a 0x116c2484a1f81be 0x112c4ba4491874a 0x288609182ce92eb))) (q (q (w 0x1f9a511c08902b9 0x151e2a386ef08b6 0x1f22512c3a50d6d 0x12416749339266) (w 0xb32024c11f02b2 0x16224a1c1591286 0x18bc39d4a278a72 0x19562e986548c5f)) (q (w 0x1a82024c0491285 0x7f450a494382ea 0x4ec1c5805e9453 0x7f42634137826e) (w 0x28ae0fe84ee8717 0x28b60ad80231075 0x120a517c0b30515 0x255e4ab832d065e))))))))) (q (q (q (q (q (q (q (q (w 0x28a61728a29063d 0x14ac2ab84370791 0xea41d683388793 0x8e41198a068753) (w 0x21fc44d8480886f 0x28c61f6847d0706 0x13ea380c5050e01 0xccc1d94a3383ee)) (q (w 0x90c1248a068767 0x28de17a88d4946b 0x163251cc4f71235 0x1c22518c5891462) (w 0xbbc2c44a3b8a0e 0x1c0251ec4f70a82 0x1c062a78713086e 0x126251fc1850d79))) (q (q (w 0x28f43804a41929a 0x14421b82028e03 0x244c27b84eb09d2 0x10de38081c10e22) (w 0xa0451ec4f70b11 0x28f2521c5410aea 0x16941608a4585a6 0xee407c881d0c7a)) (q (w 0x226c23e870d0dba 0x243438a8711088a 0x1c0c385871504ae 0x136c2a985510a9a) (w 0x10dc50385411486 0x243221bc7010e0a 0x2432521c71110fe 0x67418f4a478ae2)))) (q (q (q (w 0x100413887070496 0x1c1a138c6dd0e1e 0x1b7413882f9133a 0x111444d847d0e1a) (w 0x281c521870f148e 0x137426d85710ae6 0x100438087050e22 0x107c42a4271886e)) (q (w 0x15c613884370e22 0x1c3c0c38881091d 0x28c44ac82d3129a 0xd741cd84010e22) (w 0x91c28686990e0e 0x10dc5038855146a 0x1504486427184e2 0x10f2138c57104e2))) (q (q (w 0x103c333435d8232 0xbc016887c886f 0xc1c0e283088ae3 0x1e4c20786c4860f) (w 0x15ce204883c8613 0x15cc36c840b0fe1 0x1c0641b87d08ccf 0x20de08e81210351)) (q (w 0x199e33387010fb5 0x20f636b840b0fdd 0x198a440c0c70d79 0x984166466382c2) (w 0x267608d81a884c3 0xb3416781fb13a1 0x1a640c3870e946b 0x11ac42b48419082))))) (q (q (q (q (w 0x291e49f849e9487 0x2cc127852d0515 0xa2e4b4876c8167 0x21e24b4c5430671) (w 0x163243cc2d902fe 0x12c44894a498606 0x245625889149227 0x152a253c4b1094d)) (q (w 0x2bc1e6454b87da 0x210642088e0879b 0x19022b9c5730e01 0x69c4f34641801a) (w 0xca619183288e03 0x245a236c33708d9 0x5d424848e182fe 0x245e00489d48923))) (q (q (w 0x23f226bc32d09ad 0x1c924eac4c90a52 0x42409b47258f1a 0x2e600482f70172) (w 0x1ae209bc4450879 0x1baa17bc7cd074a 0x26a24f3c697074a 0x292e2588335096a)) (q (w 0x76e0e0855d03b5 0x7414e855913d9 0x4243a749ed800a 0x293e04189ee949b) (w 0x80a43bc8770bf1 0x14627584e900a2 0x2622034c069011d 0xc742c442038316)))) (q (q (q (w 0x36406e89d6863b 0x210e04088429313 0x17e2528c1830d79 0x344eb4a5385be) (w 0x8d44fe800b14ab 0x3430b49fd845e 0x295e3ff80070016 0x1fbc3ef873b0fa1)) (q (w 0x1f6429787dc94b3 0x2976023808694b7 0x1b7a52fc0a70599 0x103c35e46df89ee) (w 0x14041f0866894c3 0x298e23c893e8cd3 0x1ffc3fd852f1005 0x21ec29789fa9007))) (q (q (w 0x1c005800d0c2e 0x340d748039006 0x299625880070016 0x1f92533c25f0c81) (w 0x1f8a534c6f908a6 0x1dea535c6f708a6 0x1db2536c7790a5e 0x283c1664a6f9242)) (q (w 0xdb43254a0f824a 0xb3c1788a668c97 0x97c1644a7185a2 0x1fc11642c985da) (w 0xf861f0858894e7 0xb2253ac40f0e75 0xed409b42c9822a 0x122c42e85f894ef)))))) (q (q (q (q (q (w 0x29e61a0870890bb 0xb3253dc2570525 0x3435f4a7d85de 0x1b4c00386d30016) (w 0x78e0f1887c94ff 0x21f600680070355 0x3400580070e59 0x3c43774a818f8a)) (q (w 0x2a160d589069507 0x2994006800b000e 0x91c51e84b70a82 0x29945424a878482) (w 0x109a542c2f905f6 0x222c2ba85110926 0x12dc19b84b3096a 0x154400383318662))) (q (q (w 0x109e54382fb05f2 0x154454283310015 0x109c54382fb05f2 0x109c198800c884f) (w 0x2a1c17c82fb0aa2 0x4045414331848e 0x15b427b831c884f 0xbac165431d8662)) (q (w 0x15b617585888663 0x2a0e06980c30d99 0x2c00680070e6d 0x5f40bc8694950b) (w 0x4ec022805e950f 0x40436e40458282 0x2a0c145413b81f2 0x5a40b686ac8517)))) (q (q (q (w 0x2a2e005800e9513 0x183a542c7eb1509 0x1fdc005800d000e 0x27ee00689fa951b) (w 0x198a547c0d30529 0x7e44954a9181e2 0x2a4e00e81569257 0x221a54ac16b0da1)) (q (w 0x5ac18a4887818e 0xfc0f94a97854e 0x6da54cc2bf0582 0x6de25781df04ee) (w 0x15120efc5070f81 0xee44f1427787d2 0x15160c9815887d3 0x183227ac66109e9))) (q (q (w 0x1240ab466188aa 0x278e385810d0093 0x2a6e22b84550c29 0x261a54ec36d09dd) (w 0x115c33049878826 0x2a7e04083488cc3 0x5c54c81b303a5 0x179c53d825713ca)) (q (w 0x5c0e94aa18be2 0x2a96145870a9547 0x122553c11110bd 0x1b32554c10d031a) (w 0x296c4394aab82d6 0x2040ac48738fb2 0x16642e981d2955b 0x42c4a745d3802e))))) (q (q (q (q (w 0x4340c58048955f 0x12944684ab185d2 0x2ad62aa88d09567 0x2ade11c82330e61) (w 0x2a8255cc607108d 0xfc2cd85d70bba 0x3bc012895a9543 0x26c00b8aa09577)) (q (w 0x29ec4f282c1057e 0xc542fe85e70be2 0x19542694aa184ae 0x17fc423465583a6) (w 0x7c42508900957b 0x1a2c15f88730af6 0x23a455e85f30cda 0x95c16d857711da))) (q (q (w 0x234447784b90fb2 0x21ce3cd876d156a 0x1b32029c0530119 0x5dc36648e98302) (w 0x21cc3c24ab58dda 0x1ef42818aa090e7 0x2a8610e872f0f5e 0x542439c23d10e5)) (q (w 0x2043544abd90ea 0xa9c4428a96957f 0x22163b686cd0516 0x1b322c8c0cf0b21) (w 0x1cc254bc6a90306 0x8e4560c2ff0602 0x1f6a562c7dd1587 0x162c296853911c6)))) (q (q (q (w 0x206c3e78471158a 0x17f430085bd1042 0xa9c3ee87d10632 0x2b1611c87308a73) (w 0x16342c582170a7a 0x11ec561cac3158f 0x14e63b687dd0a72 0xc442fe85bd0cc5)) (q (w 0x14e437682d901e2 0xc463b682a70e16 0x1e6c366870b0516 0x1cc229cc78510e6) (w 0x2072331cac10eba 0xf5429b475d889a 0xb4c2c587dc87ab 0x12fc0f085d28a6f))) (q (q (w 0x22642b3884514f6 0x95c39787d30fb6 0xb5416b876d0fb2 0x130447645d38f36) (w 0xec0a644c18ac6 0x33c38080fd058a 0x279414b82a50192 0x14b428c85d30982)) (q (w 0x17c433788210a6e 0x17f430085bd0bce 0xb5c3b687d904ae 0x2b1216ac79b05aa) (w 0x22642c585410c7e 0x1f7410e82d50632 0x1f6216ac79b05a6 0x1db43c282570a72))))))) (q (q (q (q (q (q (w 0x1306442870a85af 0x1c2c145831105a9 0x130416c86ed0d9a 0xb5c43987850f36) (w 0xf441b9860a85ab 0x123406480cf0076 0xb144d0842f0916 0x18d4432814b029a)) (q (w 0x17f430285bd0be2 0xd2c3e883190202 0x11c423e847b0f9e 0x1cbc3ea87d30f5e) (w 0x2a42188c2a7088a 0x1bb416c80f1081a 0xb5c16a86cd0622 0x21cc3ee876d0f0a))) (q (q (w 0x198a16ac70b0f36 0x1632118c231046e 0x2aac16a42d789ee 0x1f6216ac79b0e16) (w 0x1f7456183119542 0x1db436682a710e6 0x126a1b9c7850f36 0x27821e8c4870842)) (q (w 0xc4c3e885fd1576 0x95c36682a7030a 0x2044bb82310fb2 0xdcc0af88e90d52) (w 0x21cc3ee879b05aa 0x1f72118c7850eda 0x8c4169887305ae 0x2541f581408463)))) (q (q (q (w 0x25624d849d0752 0x85418182891219 0x50611888730fba 0x1f740a08ac70621) (w 0x5dc3b682a710e6 0x8c437682d90d9a 0x4aa0a0c79b0f0a 0x210c0ac80a70eae)) (q (w 0x21cc3ee84690322 0x8c616a80810282 0x122c24684630ccd 0x111418c860510ca) (w 0x1f440c287d508fa 0x1b3415386cd08f6 0x1f743cd81410eda 0xe943de428990e6))) (q (q (w 0x111443c823f0d52 0xa2437687d10282 0x79a16ac79b0f0a 0x165c01581cf099e) (w 0x1f6c44c81490b96 0x81c2aa854d0fae 0x1f641288255006e 0x248c16182c1025e)) (q (w 0x17fc30085f10b76 0x1aa40bd89d90bfa 0xb54234823112b6 0x1db439787d30f5e) (w 0x111443987dd043a 0xa2437682d90282 0x248a015c79b0f0a 0x1ef201bc5fd0be2))))) (q (q (q (q (w 0x8f401541419372 0x1d4c28387bc8057 0x1642015c02b0293 0x104c24441cf8192) (w 0x8c64178a7a83cf 0x15f212ac2ab11c6 0x251443542898896 0x127c23c894485ab)) (q (w 0x213418942d7893a 0x14641ea851c8623 0x173c1b9c6750396 0xdca1eac5990b3e) (w 0xec424e43738ca6 0xf22231c191081b 0x1db2057c52b015e 0x126a1e4c79b11de))) (q (q (w 0x7c44c7447990fe 0x84410b84ec8913 0x9241218730842f 0x133e330865a8983) (w 0x14ae015855d11a1 0xa1614282810b11 0x249a29bc25b0a7d 0x251424d43af875e)) (q (w 0x11d44a682d68a73 0x1646474879a8a7f 0x1bea2ccc04b042d 0x1b8a2cfc6f70a5e) (w 0x112c3f245cb8552 0xe943e545cf901e 0x174e245848d0812 0xb3416882130615)))) (q (q (q (w 0x165c2dc81068cc7 0xc8419283f8820f 0x34c44b89968b73 0x1c0617186ea8ceb) (w 0x20ea397c1fd14e5 0x97c1854873839a 0x122c20486b6910b 0x279c34f45d38ba6)) (q (w 0xbdc34f48978df2 0x174c44b845b101e 0x225e1dc873e8ba7 0x141c474c5050f8d) (w 0x1a9a4a2c06511df 0x141c3e6495b8a0e 0x23dc49e86c29343 0x23dc49b86c6927b))) (q (q (w 0xfbc1458880926f 0x278628386ca9103 0x1a1a43ec00b10f9 0x1fec4fd4a73911e) (w 0x128c272844093f7 0x4642c582cd0b1a 0x110651b847105ea 0x2a02251c36d09d9)) (q (w 0x2a462838a378492 0x12ae25784ab0ac9 0x2a863e780d30edd 0x4a208ac115154d) (w 0x2a2a094c003000a 0x1902545c007001a 0xbc43204aa784fe 0x35e2d980d69577)))))) (q (q (q (q (q (w 0x16ce0bf81870d2d 0x15aa0f3c3a103cd 0x1be2560c2a90812 0xaa43e545cb8b96) (w 0xaa452b4ac38ed6 0x34309456f8ade 0x1baa562c00b000e 0xee428e4ac782fe)) (q (w 0x4142cd4ac984ae 0xcfc06541038206 0x111c22483290c3e 0x32e1dc842f0866) (w 0x7bc082c21110f9 0xcfe078814c8653 0xbe617d82f914c9 0x1b1a17dc4b500a1))) (q (q (w 0x28fa219c17302da 0x190c1fe417382e6 0x1b2c20a87ca87fb 0x28fe20a87928c3f) (w 0xe9435b84150d29 0x2b2e245848d0c3e 0x2a2a566c87d0661 0x60c34b4a8b8d62)) (q (w 0x2b12543ca870d76 0x1f32567ca7f02f2 0x28fc3624ad18896 0x2b4e22d86f8947f) (w 0x2b56375845b0f99 0x123c245844b05ed 0x2b66283878295af 0x1baa569cad3101d)))) (q (q (q (w 0x5c45284adb8a0e 0x1a640b6869494a3 0x434167416d94a2 0x29fc0bc86f294a3) (w 0x296c2be4acf959e 0x1f1a56ec7dd0fb6 0x2b7e28385050aba 0x142570c06b0e99)) (q (w 0x223c40d405189ee 0x1384402488f8e76 0x1f8440487390f6a 0xb34236876089c3) (w 0xd7608c847106ba 0x11b63ca81010fcd 0x1d863e483a50d69 0x6da379c6f31589))) (q (q (w 0xa3444041b78342 0x2abe0c48aae9103 0x27b22f1c3350bc5 0x2a452f401f803e) (w 0x2e60e280b893db 0x2712334c1c50cd1 0xbd41ae49c5895a 0x25560c9895486bb)) (q (w 0xeca05cc18b0171 0x3640d543b3865e 0x6b41684a5f81ba 0x2b363208acc958b) (w 0x1204196838309bd 0x7242c6858907da 0x2b9628187c095c7 0x1f22573c209057d))))) (q (q (q (q (w 0x4644d84ae98a0e 0x1c4e53c87129363 0x10a253ccaaf0e6d 0x1e12575c49f135e) (w 0x114c3724aed8612 0x76c14e4aef8f0e 0x11944a641db84fa 0x1aac0b486ce88cb)) (q (w 0x5a434b4af18e1a 0x58e0b186bc95e7 0xb9e17382e513f5 0x2bca46ac2e911a9) (w 0x1f82579c16302c2 0x127257ac6f501f2 0x8d40324af788d2 0x2b9657287ec95f3))) (q (q (w 0x1e2257dc2650359 0x1b523c2c7850812 0x19257ec7d7081e 0x2c0656f8aff847a) (w 0x167a581c5030f99 0x2c162bf857b08b6 0x2c1e03685030d65 0x1f72581cb031011)) (q (w 0x122a584c7f30812 0x112c3f04b0b8896 0xb7c07882c0961b 0x294e2298a52961f) (w 0x58c36e81750d31 0x1024542416395e6 0x1e4a579c73114ae 0xabc35f47858f0a)))) (q (q (q (w 0x5cc3834b118e52 0x60c35241738866 0x2c560c286be9627 0xa2258bc1890e9d) (w 0x18ba0a2c44b028a 0x9940d54289889a 0x184a58cc2cf059a 0x1b1a58dc11b021a)) (q (w 0x57c4a78b139626 0x1b9c0bc86c6963b 0x157c29541798216 0x2a72590c409163f) (w 0x9941684a9d83fe 0x11c421e426583fa 0x2c5658a87289647 0x1aea592c2f51631))) (q (q (w 0x5e4085817f030a 0x38604180e082f3 0x185a593c4710df1 0x1f22594c11b023e) (w 0x14143aa4b2b8682 0xb3c27d88848eab 0x2c04100890705a2 0x2512442c98511fa)) (q (w 0xb2425a800b12e6 0x804275890309f6 0xb264c288fd110a 0x13ee3f085030f7d) (w 0x1bd20edc8dd03b5 0x13840208b25089a 0x1ed43eb88050812 0x157c28285070e72)))))))) (q (q (q (q (q (q (q (w 0x2b12442c2c900ca 0x22144c2c26503fa 0x1f82442c5590592 0xb244c288850eaa) (w 0xfdc59588048593 0x40406547558e76 0x140c3c187c90e56 0x138430e86b28197)) (q (w 0x22f406880cb0f1e 0x12ac3aa80bd1156 0x191c44986351042 0x14ac2048ad70c86) (w 0x241c11f855f006a 0xb2447e894503fe 0x32e33b8338806b 0x19a201ac5590069))) (q (q (w 0x34602889070426 0x14bc0a2c2db0289 0x12f42b244ab9012 0x191c44988210e86) (w 0x14bc225848b0c86 0x10243c787910f2a 0x24cc0a2879889c3 0x10240a2c5030f9a)) (q (w 0xb24580852b09c2 0x159425587a48acb 0x2c0429584e10812 0x140c3e442c98592) (w 0xb242b2c8050957 0x1e3c28187828593 0x13a438d836e8c3b 0xdfc1b7467789ee)))) (q (q (q (w 0x19de27486770eab 0x23f401a82c909ee 0x5160a28808806b 0x13ec2ac855f0069) (w 0x26141b689e8806b 0x14143d242c984ca 0x25142af82c8910b 0x111440842c9806a)) (q (w 0x2046274843f09e2 0x1b2a455c3a50d45 0x239c15649458a06 0x1984328865b0396) (w 0x183c1e283390696 0x25143da87f50fee 0xb6c42e852f076a 0x1d2c15781370c3a))) (q (q (w 0xdb430e82db10ba 0x159412d852f1022 0xb2458188cf11fa 0xb245908b01006a) (w 0xd2e13f84ca826f 0xb2409b88fd01a1 0x243451c85208997 0x148601a8137087a)) (q (w 0x196e52f822702b9 0x27cc37582d90585 0x234c16148118f32 0x204428187a51182) (w 0x2a740f8861d0cb6 0x122c32685a5120e 0x1024290844508e2 0x4dc265855f0a56))))) (q (q (q (q (w 0xd458088fd0592 0x4de5088798806b 0x1b9a01ac5590069 0x25d2164c7ab08b6) (w 0x21ec42f84cb8772 0x1f5a290c7330c22 0x1ed43f088050082 0x10628285070e72)) (q (w 0xb4c2188b050fcd 0x13ac346836309e2 0x10403281fd09de 0x190c32286350d16) (w 0x148408885470916 0x10647e88ff01de 0x1e6c3ec88270dd9 0x2c2420487cf022a))) (q (q (w 0x1214580855f0082 0x102442e4041806a 0x1ca442f82e308b6 0x184c2af861110f6) (w 0x23fc0208119024a 0x10647e80351602 0x132e3d384cb0f55 0x1384265865f0289)) (q (w 0x10427d852b01de 0x2c842af80351602 0x140c39641458082 0xb7c42e44cb8c1e) (w 0x1eac37382c909c3 0x1d8a290c77f0f4e 0x140c375454785c6 0x151e2a3860f8dea)))) (q (q (q (w 0x2c0c2a388e10b3d 0x23fc26581130a42 0x1040a28b2111fa 0x6aa020c0351602) (w 0xf820a2c90711fe 0x13dc48382c715c6 0x23f40a2811111fa 0x14860208035090a)) (q (w 0xd429081250289 0x19da0a2c04111fa 0x23f401a84f711fe 0x44c18145218082) (w 0x10e40d58a390b1a 0x34447f84e90466 0x51429084f7120e 0xd458088fd0082))) (q (q (w 0x61434a40358ab2 0x2c744a78041830e 0x57c3a78b1502be 0x44e01a8b0102e6) (w 0x183a0a2c1790995 0x514084888502fe 0x44c0328b01006a 0x51601a8b0102e6)) (q (w 0x16cc373817d0d49 0x29c084815b0102 0x5cc0af8179162a 0x51401a8b010226) (w 0x1f2c2818806806b 0xa720a2c0350227 0x5ac36541798502 0x12c40e382fa8a43)))))) (q (q (q (q (q (w 0x12cc25a851085f7 0xa6e14d82d08a8f 0x15ea1e3c3c71231 0x2204552459f8d26) (w 0x196e017860a8b67 0x266232fc17b0d29 0x103c365467781be 0x5dc0c086968d27)) (q (w 0x197e32f86ba8d2f 0x1cce171852f11ad 0x3ac07680b50ae1 0x2d412882788ae3) (w 0x94634b865e816b 0x9e636281770dc9 0x1ae232fc9370ecd 0x2a24387469780da))) (q (q (w 0x1a9a0b6c16d0da2 0x1d8e3e08799030e 0x1b9c36381610e0d 0x1f5e0b586ba82c3) (w 0x1f864c8818d10d5 0x1ab2403c2af0d95 0x10602086d10302 0x20461d2886d1371)) (q (w 0x1a820b6c24b02d9 0xe2426f48278496 0xdfc10b43838706 0xe264778afe86ff) (w 0x5bc436c16b0d29 0x22061d6849e90f7 0x25a3ebc1650fad 0x2a5438748c180f6)))) (q (q (q (w 0x19f20b9c1730f3e 0x104589467d865a 0x104589879e91cf 0x22060cc8880929f) (w 0x1e624baca3109bd 0x24f418c4985958e 0x1af40bb86dc9333 0x1f320b0c1610fae)) (q (w 0x141c03247018e02 0x90c12487248faf 0x8cc11c864093d3 0xeb40c8849e9423) (w 0x2a562da86009513 0x22ba4c2c9850f81 0x13dc4ba48af89ee 0x24cc3e549759146))) (q (q (w 0xe541c6882c9267 0x5341c8848c871b 0x18f431a85c70c86 0x1c0a1c6c38d0862) (w 0x25321cac28b0b66 0x17dc40e45b38962 0x18f6036814e8bef 0x20b641f88130bc9)) (q (w 0x3c44ec88130299 0xe74224848c954b 0x29c608c8a70958b 0x1b5a563c23f0d69) (w 0x2843054ad7830a 0x26430540a187a6 0x2640a543d387ba 0x1e9a04cc0bf01d6))))) (q (q (q (q (w 0x60c35a8ad70496 0x2ba43af40bf8dae 0x25fa305c23d07bb 0xbfc04a475f823e) (w 0x23e4423409588f6 0x27ec04a880d05b6 0x8b42a4823703e2 0x18443bc8023054e)) (q (w 0x29c4c4879101de 0x2044218a9f155a 0x57c3fd8ae900ca 0x60435a81770dee) (w 0x1e9c36b816b0e2a 0x25605f87ef0c16 0x23e624d8a891321 0xd8404a805b1181))) (q (q (w 0x1bdc47c89910926 0x1c540c086b502ee 0x182c3d386d702d6 0x1fec0af80bf0fde) (w 0x16c08581388927 0x12741d483eb012a 0x1ad437b88f90926 0x5ac0c081770e2a)) (q (w 0x1fbc30587a70dae 0x16e3fd815f017e 0x19404ac1fd12e5 0xfae0c689f0817f) (w 0x8b2249c1690d8d 0x7ec14c8a670b32 0x14bc44a89468533 0x25cc005459994ea)))) (q (q (q (w 0x10b2305c1fb1432 0x1c5a44ac62d116a 0x8e4032427184e2 0x2c0038a549183) (w 0x188e50a86228017 0x1924bfc395029d 0x31c3b34989845a 0x82416149f18d8e)) (q (w 0x24f432f420d841a 0x24f623b871a8cbf 0x29560c883a90939 0x126a54fc257052d) (w 0x11e256bc47b031a 0x249c43f447990d6 0x14da2c0c4990b02 0xee4217453789ee))) (q (q (w 0x13740f5857495c7 0x28c627b8a3089bb 0x2a1c574c0410f3d 0x13a41be89a8950f) (w 0x23bc519875086fb 0xa1426d8574960b 0x13743aa8a810a6e 0x13dc27487c5121a)) (q (w 0x150411c8a8089bb 0x2c1448381ff09ba 0x153c47787511226 0x13e027875489bb) (w 0x270a29bcac30f31 0x270e3658751881e 0x10ba540c8ff098d 0x132447e4b05888a))))))) (q (q (q (q (q (q (w 0x13c41b186849613 0x114c58484eb09de 0xbbc16887dd01de 0x7a4114800b04fa) (w 0x8540fe82d30faa 0x5ec55f870a83d3 0x9f455b468582ca 0x21442f811b05a2)) (q (w 0x16f441c870b1376 0x18434283170bfa 0x7f416981e9045a 0xaec10e86490f36) (w 0xd4c12c892c83d3 0x146428b845d08be 0x7a456e874b0ace 0x1ebc3e987d914b6))) (q (q (w 0x17f433787dd0fb6 0x180441085ff0d16 0x5ec55982d30626 0xb2c17682ef0dda) (w 0x8f43cd84a103fa 0x5ee55b823f0d52 0x278a0f4c1750d99 0x92c3cd815f1556)) (q (w 0x2ad429584c105da 0x1f4212cc24b0f36 0xd22189c259152e 0xaa260c10d1526) (w 0x5a438584c11602 0x57c0c0879b0626 0x1aa436681750dda 0x7a4376431384b2)))) (q (q (q (w 0x1bb4528870a8983 0x1b34082817502d2 0x96435487d50566 0xc7c0f58b010056) (w 0x2c0446f42b382be 0x392159c2b302be 0x45438581570172 0x7a436686ed02d2)) (q (w 0x964354815f0566 0x2e6580802b0626 0xac05c82e90981 0x164412c86a91602) (w 0x232a05cc2590d52 0x2c413540e5872a 0x7a621c8754822b 0x96617789630b11))) (q (q (w 0xac159c1fd120d 0x130625c88ec8627 0x1bb447f81190715 0x15ec16982e301ce) (w 0x226418c85ff0d16 0x158c05c823d0f36 0xac0fe84eb09e2 0xc4c2608a5b0fba)) (q (w 0x19ac0bd431391a2 0x8f43cd88990632 0xac250876d0172 0x153c3ed87d914b6) (w 0x962189c31311fa 0x2adc0fe831309ee 0x133441243138056 0xc4c0a444c18a22))))) (q (q (q (q (w 0x1646155867a8627 0x15b2142c4f70509 0x14f455b464989ee 0x2ada335c313147a) (w 0x19ae015866b05de 0x522342c8691209 0x141446d41498cd6 0xb2a335c3130a26)) (q (w 0x50438546cd83fa 0x50607780b90246 0x114c2bf817b1201 0x25442a681410f9e) (w 0x16f434583c903fa 0xc5c37685fd0bfe 0x1db405c82d305da 0x2adc13181490fba))) (q (q (w 0x8fc35483130056 0x98c366823d0f36 0xae0158313156e 0xae015866b0ea5) (w 0x1dc444e845b10b9 0x1b8c3bc877d0ef6 0x100c20386148283 0x1d9c0c3895e8293)) (q (w 0x1dc411f823d0d42 0x1624222846905a6 0x141c3a484f7121a 0xc4e4de877682f7) (w 0x20ec4a8802313a1 0x11a439d876e8793 0x1d2c2fe877d1126 0x197c37182d90c9e)))) (q (q (q (w 0x1dec0c9818d0ece 0x26643b3440382be 0x8f4245864d0c0e 0xac0af84030ee2) (w 0x156c0ac877914de 0x101e22285550a9e 0x19ae18f81eb0209 0x23d2354c5030eed)) (q (w 0x1b360fd89170aaa 0x123a18dc6070635 0x132426346ed8816 0x1c2e116897303ba) (w 0x1d260af865f0c9d 0x1de43bd8a530ef9 0x15542a7874908f2 0x140c2fe86890eee))) (q (q (w 0x7c416185f10032 0x1d9416c80f90e16 0x1d9c004876b0eea 0x572344c76f12aa) (w 0x2434484c50792 0x1d9420386a88d13 0x164c0ae80bd0792 0x1dac0048689023a)) (q (w 0x8b426488fe880f 0x106c2ad8993009a 0xf22026c4070e42 0x28e43be44078006) (w 0x197c08289490806 0x8e43bc877b14de 0x140c3bb85550a9e 0xac361876b0eea)))))) (q (q (q (q (q (w 0x1d944ec86011042 0x1d9c350822d080e 0x64405e80df0046 0x1340ac815d0a8a) (w 0x1d9416c89948807 0x5dc41d80ef0dc6 0x7c436184030ece 0x1b8c0268023045a)) (q (w 0x28e45244407847a 0x164e234891f09ee 0x1aa2244c4890459 0x1df4244868983ae) (w 0x1dac3b2812b0b26 0x3bc02680050006 0x56c0af86e30806 0x4ae203884f0ece))) (q (q (w 0x4ac41d86890ed5 0xaa026c6e3009a 0x156c3bc8a6d0e3a 0x1ddc45d85550a9e) (w 0x64281849b093e 0x1d940a986e30ed6 0x1c8408d811d0ede 0x4ae02680850106)) (q (w 0x111424d84f713b9 0x1dbc3bc83b9103a 0x100c45b8a748807 0x100e215877b0ef2) (w 0x100c1dc8a0b0ef9 0x140c3bb85550ef2 0x21aa201c77b0ed6 0x1dbc42b89390032)))) (q (q (q (w 0x55c05e87750806 0x100c4a887648807 0xac36189d10dc6 0x1c84095815701b6) (w 0x26fc02680850106 0x173448644038ed6 0x259c3a5852d0efa 0x1de43bd8a6f0cbe)) (q (w 0x1dd435485550a9e 0x1d9c16c815f0ed6 0x101e3b584d90326 0x19ca244c4d90ed5) (w 0x244c28e865f0636 0x10ac1dc838b0942 0x11a44e3431b849e 0x2c418d876f087a))) (q (q (w 0x57c073895105a6 0x122401581930ece 0x1b8c20184070eca 0x20c04287210256) (w 0x1554354404d809a 0x130c02687788257 0x1dd400c87e0809b 0xe1c09c431b809a)) (q (w 0x1de209cc219093a 0xc6c09c42198256 0x55c0428721014a 0x6340ac88a5155a) (w 0xd0418940a5809a 0x4e61dc83f914ea 0x10bc22280190935 0xee409c862d116a))))) (q (q (q (q (w 0x37c015812b0ef2 0x1dbc0ad86c3017a 0x3bc47d810f010a 0x1340c6876b014a) (w 0x197c0c28318809b 0x1ddc2a7823d0ece 0x181c02687710a06 0x1dac36181390c66)) (q (w 0xa241d28882814b 0x1cec44f815f091e 0x11341c984248257 0xee40af818b0dc6) (w 0x162c16989de8273 0xd94296842d088a 0x252429889470efa 0x1dcc361865f0182))) (q (q (w 0x1d9c3bd83b90e3e 0xcec1a1854f0272 0x20841b587430eee 0x191c30388930c6a) (w 0x306095864d0c86 0x123c24583a51315 0x1b0a060c15f0182 0x1dac060812b8c72)) (q (w 0x1dc2060c04d0ee2 0x50209cc04d0256 0x10f409a854b02f6 0x254416982750162) (w 0x57c026812301ce 0xb6c4e442758ed6 0x1d9a189c77b0bf2 0x2c8c371823d10f2)))) (q (q (q (w 0x10f422283130efa 0xc6e24786450d16 0xc4c3be84f7022d 0x19143458445086a) (w 0x1343b8831b091e 0xd9627b896e822f 0x29b418984cf0559 0xf1408b83650efa)) (q (w 0xcec0ae808510c6 0xed41fa83f3017a 0x8743b487730636 0x2084322868b1126) (w 0x9d43b2877b0c8e 0x190c28187770a9e 0x1dc41d2815f091e 0x1dbc09c876b009a))) (q (w 0x45e28983ef0182 0x1b8c11e89d90ecd 0x9d43b28117021e 0x181c28187770a9e) (w 0x1dac1d2848f0c9a 0xfbc289804d0ee2 0x4e4060876f02be 0x22f)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(12,14564114486),(15,6973707030560253272199),(18,1013397337870123150),(21,14362787926),(26,9150620989088540336225),(27,11843327642267988451354),(32,123154966519841),(34,544755279439118145865691332752),(36,846779545021571226),(38,1013409983461842998),(39,121510666264731),(40,1139534963022348460),(41,24846642980786600741069597676401655965239625236486),(45,16241279009),(50,1425454),(52,82209907568648541297508359),(55,86871082655759),(74,102816082632846),(76,708186330525489717430808944659),(80,16617236416925606785221221818539524102),(82,450663070671069139520077611030),(87,9003105606939358675099),(89,6936804533559882047509),(90,8458052024947925037261734990290969),(92,14362001441),(93,66498742218955219549765772),(95,102815679758382),(96,450663070745054287392928358454),(101,76473708711639128087331016),(104,9335169527060696088750),(107,118477903405421912725274630),(112,7932924206644854997131),(114,529893348768399115340745007118),(115,103366643802266),(129,122407096840672632358789126),(130,125356406562984),(131,1825580289944514897476308764278790),(137,16644882552),(138,1089987120515678387),(139,450663070745054287392659652625),(148,981871590655615111),(149,100062068416566),(155,1035945574924869696),(156,819751350119899190),(157,711654509138894875),(158,123708816728209),(160,41875712504037242366783738047912919072),(162,1117019163707097185),(164,123314123386405015691821122),(170,37783211944482009621430304),(176,105563720744993),(177,86871888756769),(179,916177787583101432530488442964),(182,123158255616033),(185,123158188507169),(188,6973693518111768363158),(189,76473561088121645419847734),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(219,1819518574713471015),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,23757373539),(231,117570471175457090184601610),(233,10847144907794660253702),(236,100067235717174),(237,467997858884264306003884032134),(238,1035927981128999046),(239,15033172015),(241,16617053857906804222971016431100248073),(242,134706483789994),(243,12987052816778924777545),(244,121509659238538),(249,1342097980676988938),(257,1139516820946149533),(262,1414190210337841178),(267,1654957),(268,100063209185334),(280,13909362977973501091862),(296,85771571175457),(298,299616552599018869327990562838),(300,1139540460647653546),(301,15168397517),(302,11289920813158069854226),(304,846779546430816403),(306,842273747377537171),(307,1094477526070542490),(308,1094477525801844870),(309,1089971177462849682),(310,1089973376486105234),(312,1139505274328907806),(315,1135043461982863577),(316,837755296960430113),(322,16980058293),(323,71334297747781722267123744),(324,284755528844466903997535723542),(325,117659958239255),(327,73146911988722182323912850),(332,564557181948514960797456326795),(333,842273747041992855),(344,693282995252667918627511648273),(345,139103389049007),(346,136352328261814),(348,3449203),(356,9298023790046486437952),(362,9187505493131147157664),(363,9187505493131415257245),(368,846853145309220565352855535686),(371,8929093430319905046642),(379,1134986279256858705),(380,1139535513248047272),(381,15369453742),(387,1135012671898730652),(388,1116994968142667834),(391,8929066404872709161106),(392,2398346977999235465258),(397,22655717596095666035686530144935073600636499443744),(398,16980582593),(404,128108406931627),(405,14794739153262386675778),(408,1139516821147631786),(415,10551803340134145040398),(418,12027736546106405347334),(419,569517102982069618609310728327),(420,1013412731167154318),(421,139102986346675),(428,128452205653182433972502536),(430,9335142492817742848157),(434,1139547061408727252),(435,16926990841650492131688462),(436,12618009843415447429145),(440,106115422855322),(441,1010270902270517682980363075634),(446,129757540466897),(447,14832738477),(448,15168282794),(449,9150621013833391120584),(450,247603725590029681966163705866),(452,1884353),(453,1017933375103950986),(454,29319845736435318991872026),(458,117659959279639),(468,1026944424327389329),(471,129757875871889),(473,123159598211216),(479,16980320457),(480,129756936405193),(483,990912328974688403),(484,6899870498174692081802),(486,133055739748507),(487,8929215044004330766538),(488,1121521666642116768),(489,16617236399593237087901235419493253126),(490,503638508511097501600358499547805483597858),(494,16241770610),(496,9335169527061367193780),(500,111829918476942290041921591),(501,1013412731167154326),(509,8486322025255373201542),(510,1855604549021794336),(514,122408203798455938494070850),(518,123709823385745),(525,15436529718),(527,125359158403281),(531,981870484633411611),(537,105559626096671),(539,4464634531228745654297),(544,1139547059864952989),(551,129757540491469),(556,1026944424864309408),(560,2028478672963555933725056765018140),(561,123709823377553),(562,1026944424931451089),(566,9298140900131283918875),(572,1139536065151565984),(574,1139536064882999453),(579,1026944424864284832),(580,14429896758),(584,2535600817008393658009086796701713),(585,864726315042070545),(587,1094478076094881962),(593,129757070311563),(595,1859799),(597,16241279079),(608,71334297747797115429912608),(610,6899902026121131114550),(611,124259445063818),(613,126453636219014),(617,1621353597059530792),(619,1139543761263132873),(622,139104932790350),(623,9150648036531136757960),(624,2535600816706162261670368614023197),(627,34760011924706101771681818),(634,222108664299564),(637,15436824666),(644,222108194553902),(647,26599578080260235488075790),(656,42885315829791),(658,3579064710499651502097),(661,14362820694),(667,1116998272918601785),(668,9187505493132220924064),(671,9187505493132287672477),(674,1013416029702013070),(675,1876176),(676,96218878623886),(690,16242229362),(694,1139544861982597307),(695,74960116241692341310070841),(696,209530010094338696736556621852831749666599765115322385),(697,123159664599129),(700,100061330137142),(704,76473598035678286329872592),(705,986404327542382734),(712,299616551934913580619228512281),(714,14499438098204019736582),(715,14647012050793696149510),(716,309521584070549423609117614102),(717,14942159955973048975366),(718,15089733908562725388294),(719,37783211994006760236449824),(720,3449143),(721,1932097572630560800),(722,3547451),(723,1860050425496748082),(725,3481873),(726,139103322054816),(728,3219733),(729,124809670983889),(730,3449113),(731,3547417),(732,188022327369750),(733,3416349),(734,3383583),(738,3514655),(739,3547423),(740,14499591230488700059682),(741,9150404801458388541468),(742,9335142497766283649185),(743,9298276025712023183453),(744,13651153631026661179442),(745,871585959133831136440144814112),(748,3187015),(751,3383599),(753,127558450053325),(754,11806479192865622130720),(755,3383607),(757,11806479192865420607517),(759,3547447),(760,3383611),(761,3416379),(763,11621863147636018077725),(764,14020088512500852293692),(765,711649014735487006),(771,3547457),(772,1441220604597854240),(773,68915671611061580860604555),(774,14942313105852063088706),(775,15436316700),(776,1089951383434608754),(777,702641815480746012),(778,15052993570294320398402),(779,1116972981198831736),(780,819684821075894287),(781,11585118278274758623261),(782,15436562490),(783,136345952133198),(784,3383631),(785,8929070911222122463402),(786,3187027),(789,188570606698528),(791,284755528881373903497283764246),(792,3514711),(794,3383643),(795,1292583676697788442),(797,3514715),(798,10551893412126692392977),(799,139102986281117),(800,1026919683100868776),(804,139104597057723),(805,120410617634955),(807,11806208973589243494429),(810,31738066224959517207355398),(812,16980246633),(813,136126905203957675241519840365291285585926),(814,1139538264376221908),(815,136352328237113),(816,122408351372412926619615298),(817,76169411027718040785748122),(818,963870385950048399),(819,136354475982937),(820,1139547061408465069),(821,8412584595705812050080),(822,3416435),(823,3383667),(826,26296202859679909463449626),(827,968361891486376071),(829,36574286124867380446691360),(830,1008927827197239452),(831,8296213655892576140887563882840074),(832,93696068076206599713513494),(834,36573585126067982733598752),(835,10551929453568162258958),(837,3416445),(838,103366643761299),(839,139103523512524),(841,66526426882126),(843,9297807599670978142223),(846,3579064711051689263136),(847,12987052816778589241376),(852,126456051654710),(863,80273610948632),(870,56523997470041351514079371),(879,139102986444987),(880,309519768837001462063827255318),(886,12986944724889504055321),(889,810742502202245148),(895,32946106614362808659296262),(896,1134992873239355453),(905,1035914781552861214),(909,1139547061408727245),(912,819735405792378934),(914,837768498281513018),(916,864771402066083904),(918,80273610948686),(919,842269348726972551),(920,963869287847886934),(921,309521584070553915114117136413),(923,1008886590141939808),(925,12618090910408166268950),(927,12765709898993713274909),(929,12618090910408166268998),(931,1135006073687965820),(933,309521584070535900715876286496),(934,284753715345052483775252078606),(935,824246703410593939),(936,12618117929806504124441),(938,121510666264714),(939,117659959222411),(940,9335174022963675136160),(941,16926990841650492131713038),(942,12765583798204147130397),(943,102816283877515),(944,1089950282312065105),(945,1008911879311573025),(962,9150593984536695742522),(1003,1425487),(1025,76171477310752275358351477),(1027,66525688504377),(1032,29319845682366284873023505),(1033,2629919),(1034,1445673074652561430),(1035,9150593972441799458873),(1036,157784281153568),(1037,10551947470165694996502),(1039,157784281120800),(1040,3449209),(1041,9298140864396686942298),(1043,106115086336016),(1044,36574286124865180886564896),(1045,12986944725439260139551),(1046,309512515282083774287235506190),(1047,3088695),(1048,13872496542762008059929),(1049,207262304370720),(1050,4464634531777360625696),(1051,986380138286637190),(1052,10551947455322220896270),(1053,102816082608270),(1054,1089994262777110615),(1055,10551947470165694996494),(1056,1008911880251637793),(1057,1013406134097330321),(1058,11437526296992653131814),(1059,1441220604597854264),(1060,10551974489564368805902),(1061,2629947),(1062,1445688469694595114),(1063,1013416029701980302),(1064,9335079442422691332250),(1065,8154325639884241059904),(1066,16980443344),(1068,16980394186),(1069,2398346963154150539278),(1070,309521584070576447957808676896),(1072,76168193357941247314985006),(1073,55011991514685236757053486),(1074,3514721),(1075,2892097),(1077,123709555286176),(1078,648554082684100624),(1079,37782916774043986845720608),(1080,37783396492986988710043665),(1081,102816082411559),(1082,2580767),(1083,12802603403636021887036),(1084,3579082725450198769693),(1085,79169199546399),(1086,1026919682631098536),(1087,1139536065151606984),(1088,1013428676904624273),(1090,126456722620463),(1091,3210026233040361226265),(1092,2810167),(1093,16980418780),(1094,3449175),(1095,284753715345052498618726211606),(1096,26599578080260235488083990),(1097,3383639),(1098,1544785255830536266),(1099,104576695600647841765384221),(1101,1139536064883155144),(1104,14315123807345938333762),(1105,16980418748),(1106,788217906391629963),(1107,986391133402873998),(1108,842260551895662682),(1109,6862837367098044964922),(1110,842269348257251467),(1111,139101778436271),(1112,133606502359210),(1113,1139536065151606993),(1114,3416411),(1116,1544785255830536218),(1118,15436333086),(1119,1134992872366907451),(1120,1384494),(1121,8929061886975671803965),(1122,12214255663),(1123,12885426223),(1124,12886327360),(1125,2398328948755641057294),(1126,126456722743360),(1127,15436611648),(1128,15436791894),(1129,8486340030308973068315),(1130,986394433816969373),(1131,37783211921949166198521888),(1132,36573216146123571549315086),(1133,7651246166),(1134,102816753819802),(1135,9150454358654328406176),(1136,563003285641371677),(1137,13872496542762679066649),(1138,9298275992726473170974),(1139,1008911879311728673),(1140,15435677743),(1141,1117015859333111863),(1142,8053899350),(1143,1884207),(1144,16711041110),(1145,828762947891413043),(1147,136343804387383),(1148,68917073725732523370324113),(1149,6715331001493094449206),(1150,16242229475),(1151,15167873163),(1153,15167774859),(1154,1441218405574565920),(1155,16980394154),(1156,66525688438839),(1157,849303339624973870246088081440),(1158,16980541660),(1159,7084261359569871495198),(1160,1103514961828012178),(1161,2040035),(1162,1859767),(1163,8929066404873044705419),(1164,990912328639144083),(1165,139104060407989),(1166,139104060407981),(1168,1116992769119412278),(1169,11585073225236054728730),(1170,1103514963975757970),(1171,129757875929289),(1172,819708462119526417),(1173,139103389049005),(1175,1693488158186602552),(1176,1013416029702013078),(1177,1135043461780512846),(1178,1139544860908855483),(1179,136352327213111),(1180,1026944424931451080),(1181,7084252354570109820987),(1182,1139547061408768205),(1183,1026944424662982860),(1184,864795044787683484),(1185,6715263390865646919705),(1186,843800),(1187,13872496542762007986201),(1188,113643639274792352479641625),(1189,96218408665227),(1190,125359426797777),(1191,123158188392481),(1192,102816284008602),(1193,1117016417008984224),(1195,9298172442926029996188),(1196,139104060383445),(1197,9664061456),(1198,1013397337668722827),(1199,3579082729848245288992),(1200,10551929440923711389721),(1201,134702725243050),(1202,309504657042854804172140847118),(1203,36574286084320138514333728),(1204,9335156008563756302517),(1205,986391685037965471),(1206,29319698144468883111936022),(1207,9335169527061367455956),(1208,10551803340134145040406),(1210,1139547060603257020),(1211,986376289995956366),(1212,819690869933482013),(1213,14020088505352482938909),(1214,16926990841650492131721238),(1215,86446092128651529427345422),(1216,1544752266454679566),(1217,26599578134303431016497166),(1218,1008911880116879393),(1219,12987052816778052313120),(1220,93469629595694),(1222,123615100291544634567647238),(1223,4611978784841578840090),(1224,1026944424931295389),(1226,2398346977998295793690),(1227,10551929453568162258970),(1228,1441288232414748704),(1229,1855536378965327952),(1230,6899834472126720589958),(1231,986403780672577695),(1232,16912449583),(1233,851283146058317978),(1234,102816485294234),(1235,11437373169657520209951),(1236,129757540466892),(1237,1697892797673570336),(1238,1139544312227045589),(1239,123709354016928),(1240,986394433817034909),(1241,9298023808193931870364),(1242,136905037242576),(1243,36574286084320138514137113),(1244,10551893412126692425745),(1247,136901412118582),(1248,139103389302988),(1249,12618117929806504509471),(1250,4021768552223655608364),(1253,7626953570371634206016490371997718),(1254,7084400993155331350672),(1255,450647957474929413375727951926),(1256,98416425255046),(1257,1008902534604226704),(1258,15235178663),(1259,788210208669253766),(1261,968376734960574611),(1264,385048),(1266,11437499272096421175334),(1267,702640713217220636),(1268,102266662166586),(1269,1089992620221554834),(1270,103366643605651),(1271,720663362090942603),(1272,864791189852258327),(1273,837756402579128347),(1274,12987070831177165439005),(1275,26296202859679909463449614),(1276,864777994169081871),(1277,1089970077414260850),(1278,1026926829993582734),(1279,986391134678106271),(1280,788217906391597191),(1281,284755528881373903497283764250),(1282,846779545692659851),(1283,810742502202261534),(1284,864790096045736000),(1285,37783396492986989851140125),(1286,7084391984856363483200),(1287,986399381686542483),(1288,125356406628527),(1289,1026940574090215562),(1290,102816753819818),(1291,76473487157030168680571050),(1292,102816082665626),(1293,968361891486474387),(1294,788217355763310608),(1295,968370137823658119),(1296,986391685037899935),(1297,52594139911488624389079174),(1298,9150233644883486842959),(1299,1139547611231781052),(1300,869297544567840928),(1301,124258371461295),(1302,6899870501473763836039),(1303,9002857885867424759829),(1304,1139536064077693116),(1305,15168037037),(1306,6936818041062713122950),(1307,98967590412366),(1308,16980345013),(1309,10603585566),(1310,16980541628),(1311,1116994968679555130),(1312,1026944424864317652),(1313,8412728727934975844506),(1314,16980541501),(1315,8412728725739174199456),(1317,1876186),(1318,824246703410618515),(1319,788217906391654539),(1321,114852565094406981922807837),(1322,8412728728488221335697),(1323,1116991675178483832),(1324,846824135148410040490903928854),(1326,711653962940539014),(1327,824252750724522122),(1328,711635267551420446),(1329,8412728729038313152669),(1330,124806650757288),(1331,8412557571359201657000),(1332,9150566931049000927325),(1333,8929206002164486258781),(1335,1117010367546597430),(1336,68916852234211894783967389),(1337,12654858277971051143182),(1338,103367622207080622914215958),(1339,120406858768467),(1340,67705712670180088998838368),(1341,11437499272096421175318),(1342,1139513522210095258),(1343,98967590600728),(1344,124259445063835),(1345,117651435413527),(1346,1008905284121591904),(1347,1008911880117420065),(1348,1013428676904345745),(1349,810742502202146832),(1350,1035926881885814886),(1351,11437373169657520111647),(1352,98967590412335),(1353,720663361889624199),(1354,2629913),(1356,94911671369464737698267180),(1357,123315045737123898500644930),(1358,124259512213643),(1359,11437499272096353927190),(1360,8043744286519219970071),(1361,10847144907794660253719),(1362,19647221428670654268448782),(1363,1103507265045233832),(1364,1013413282802032797),(1366,788217906391629969),(1367,87421711687819),(1368,106115422740637),(1372,1950127362490720312),(1373,68915745429565823547408541),(1374,1418650926796947470),(1376,113643491624268673533354039),(1377,1116992768381034553),(1378,12986944727088460570656),(1379,133052651946000),(1380,111829881506892948957519927),(1381,12987624799770459734048),(1382,76472970675220451356410024),(1383,6641602578040792817697),(1384,1134960438653182030),(1385,9298275991627162722397),(1386,1134992874514653262),(1387,1139534415279677597),(1388,12482723887),(1389,10469367836),(1391,1499183),(1392,2332702436106670014641409597054993),(1393,12765664863547799822362),(1394,15436873824),(1395,11585046203638290464813),(1396,1008911879311720481),(1397,9150598488137800417440),(1398,1117010367815032890),(1399,8043618171438351753274),(1400,981871589849776161),(1401,74961665921321318558793817),(1402,8486484144393913065499),(1403,1139534415481405600),(1404,12953395246),(1405,842273747645841542),(1406,1035945570160394329),(1407,1581102),(1408,1581239),(1409,16913318012),(1410,1558366973212639258),(1411,1035907084434268175),(1412,16242204839),(1413,12987070831177367224352),(1414,8486484127351483146333),(1415,11585118260681968443421),(1416,7084207325725359808569),(1419,6752224489640446550161),(1420,6936818045460759527558),(1421,6899798441129537486876),(1423,12483747926),(1425,1139531116342124698),(1427,9335169515515353694236),(1428,9150427321111833264248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523243,get4 s2523243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5044b3852d02f5 0x1dec371851305b2 0x229c48b83c88283 0x197c0a0417b8246) (w 0x1d944df81418ece 0x63c040818902f6 0x1dbc09c81170d42 0x1343b5815f0182)) (q (w 0x502060c3ef0a26 0x1ddc2a783ef047a 0x45e3b5804d0a06 0xc6c04280ab10c5) (w 0x45c087897702ae 0x87428187770a9e 0x30411f86a1074a 0x45e02687710ed6))) (q (q (w 0x50602689290ee1 0x1a840a0812b022d 0x45e0268771047e 0x139c31a838f1335) (w 0x23ec371844d0eba 0x55c04283b901de 0x4e405280bd02b6 0x1dc43b581170ede)) (q (w 0x2542026c0c1009a 0x1314452815713a2 0x45e02687650182 0x5ec05e80a50edd) (w 0x144c08b808502b6 0x15e402687650182 0x8643b5404d8ed6 0x197c072404d809a)))) (q (q (q (w 0x30640a8314814b 0x3963a183b91129 0x45e3c982a90efd 0x1de438a805b0d0d) (w 0x4e6219879e8257 0x5063af8201051d 0xfdc0bdc88914f5 0xa3e2078275818e)) (q (w 0x14a42b684e30661 0xa9c36b42ad8a3e 0xc6e1cb83f68627 0xfe2198c0c70dad) (w 0x7bc42a436b81a6 0x80c46e866a83df 0x43417a82cf0316 0xe1e48984ea8407))) (q (q (w 0x19aa1c9c8fd0715 0x1d6a13dc31f04f6 0x28121e2c2a702d6 0x7f403243c98402) (w 0x97e12f8a108807 0x14e209cc16b0271 0x101e4c8813d032a 0x1f2a212c1fd09d5)) (q (w 0x31c1fb442d8a0e 0x1c22219c40b085f 0x251c36344358a42 0x20842fe83150f52) (w 0x285a261c5c10b7a 0x49c30844c5838a 0xbcc4fd44cf824a 0x138e204848a89b3))))) (q (q (q (q (w 0xf0e19783c310a1 0x178a273c9ed02b9 0x47c58d451f8666 0x11be237871a8a43) (w 0xf0a298c109162d 0x151c26f4337866e 0x137e0b888108787 0xe0a05ac2dd0169)) (q (w 0x68c1c24383865a 0xe160b28aa48347 0x282147c2ab051d 0x62447c40a1864a) (w 0x151e08f860a8a73 0x16020a0c0090281 0x5d42b8454b896e 0xd62b180348ae3))) (q (q (w 0xe0a05ac2a30169 0x20c2a342a3866a 0xe0e40c814c866b 0xfd22a3c07900c9) (w 0xab405745639216 0x2be17582cd126a 0x2992156c4090cf5 0x1c0a179c2f305de)) (q (w 0x14b449a4579921e 0x164e0cb849a8b03 0x2bdc44583a70d1d 0x178e11e87d6874f) (w 0x182e17588a31599 0x144231cc6970e31 0xe0427c837d0652 0x1b1415787928653)))) (q (q (q (w 0x1efc080878289f3 0x15e438b466b8e12 0x45e08b87648d13 0x1792194c3291381) (w 0xb8c3ca46978552 0x1efa385c8bf0dca 0x27ac221471b95a2 0xb6c437471d887e)) (q (w 0x1d4e535880c8e93 0x122c24783a11535 0xce427f858c8ebb 0xde4230476d88fa) (w 0xb5c1d6840688c3 0x4f41d88a4685af 0x101e1dc8436827b 0xa1c207894515f9))) (q (q (w 0x16b42ac815f0cbe 0x44c468823d119e 0x16cc43f854d0aae 0x13dc4e08a4b11fa) (w 0x11dc23988ef00ca 0xd8c276447388d2 0x4ec37245b38862 0x4ee213878701e6)) (q (w 0x249a213c6370295 0xb643cc46378a02 0x8ec032479b8dd6 0x8de11b80648fa3) (w 0x1f4e0028129061d 0x1e743f288310d9d 0x1a1c37147cf8f9e 0x298438b47d59072)))))) (q (q (q (q (q (w 0xd142ec85ae8fb7 0xf5c139802f016e 0x28c2da80eb01da 0x103c0a788d90b82) (w 0x442da80ec805f 0x1d6c0a7802f0b82 0x46155840f0186 0x1b9a017c51f127d)) (q (w 0xaac15786e31602 0xd1621a879884e7 0x22341fb838f1055 0xf5e2de86430b82) (w 0xfd2139c2730d75 0x10d644985e70d02 0x1c3c3cf83850f11 0x11bc347451f8de2))) (q (q (w 0x184439877e8b5f 0x212440d82950bb3 0x1eaa340c5c70bde 0x15ac1cd86598cb2) (w 0x1934341848f1616 0x197c3d484150d02 0x1d9c06184850272 0xe408346818d8e)) (q (w 0x26414a8a7b002a 0x16dc2f788490296 0x27d42b486830b8e 0xe6c42a87ab0a5e) (w 0x10543938797091e 0xe606184850272 0x212414a8a7b0bb1 0x26606185c70bde)))) (q (q (q (w 0x1a0c2b584cd0071 0x105434080990c9a 0x1b1c32f87670f52 0x15ac29786588073) (w 0xe6c20a868311c6 0x1c41a883d28133 0x3b40758295002a 0x16dc2f788490296)) (q (w 0x122c1bb80990b8e 0x1c9c3cb87a1091e 0x30c2428139082a 0x21241118294802b) (w 0x5432685c70bde 0x1b1c061803900ca 0x5632f87670f52 0x93201cc22700c9))) (q (q (w 0x1554467407183de 0x41e13489508133 0x4e627b844f1381 0x254411c82ed1575) (w 0x9a63d188c901ce 0x125a1a8c55b1109 0x5dc36a43d385ca 0x21ec24986a4889f)) (q (w 0xfa629783e88927 0x25da24bca3110a9 0x1bd2266c10f1526 0x208a2dbc80905c6) (w 0x176628e85190772 0x19662f288131035 0x1b6c38c846d12c1 0xa742ac826c88db))))) (q (q (q (q (w 0x15ce2b989b684db 0x59639481650c25 0x184e4a889b301cd 0x1742340c52d0559) (w 0x1b842fe83f10cde 0x9cc4a486ba87e3 0x1d6e43385e484e7 0x28d419a81fb1345)) (q (w 0x1a60148068866b 0x1e862228a390b9d 0x15c209ec1950279 0x103c06385eb152a) (w 0x157440587790cbe 0x1cf440288db0a9e 0x12ac18687f90f6e 0x1bdc406845d08be))) (q (q (w 0xfdc00d81d288bf 0x179c44985d5052a 0x17ac29a85fd0b92 0x197c2078967018e) (w 0x157446d880b0ef2 0x16c3fc873d0a9e 0x20143d382e30dae 0x6e406821d0a06)) (q (w 0x18420e9c11b0c21 0x24e2255c0850106 0xb561e8846705aa 0x19a2233c2e10fb1) (w 0x1842038c071042a 0x39c08d84ab145a 0x8fc4e9457187ba 0x1e9c030885a8b93)))) (q (q (q (w 0xb4c14c8b01012a 0x1fec0738951061e 0xf740fd8009017a 0x8c00e883a83f7) (w 0x274405389508047 0x29e1ee80230c22 0x1fec19a81fb0e29 0x7ee05383dd0046)) (q (w 0x11c47f8b091075 0x16c1ee80a703f6 0x7ee1558294814f 0xa665878875067d) (w 0x16f43e489b9158d 0xb7c1ee83170bfa 0x8f43d3433581e2 0x57c1ee83350bab))) (q (q (w 0x1e4437b8715101a 0xf7418b85d4866b 0x1e8e11f87608bab 0xd622e4c5c907b9) (w 0x15c4e284d1082e 0xb40478091072e 0x16ac1ee87b70036 0x1b5c15785eb0c06)) (q (w 0x24200dc80d0f4e 0x1a407b80f50cb6 0x6c106805509e6 0x17c434585ab0afe) (w 0x17f42ff86030a66 0x1cf415785eb11ae 0x1e4416f87f90f6e 0x6e3d386d7101a))))))) (q (q (q (q (q (q (w 0x202c281854f1009 0x64435a815f0036 0x1bdc3e483350326 0xb6207842e8037) (w 0x2343ec8779072e 0x1542ad855d1016 0x1b5c00d845f0a9e 0x17f44498503100a)) (q (w 0x1ad418b86030b56 0x64c3d3815f0322 0x1e4437b82df066a 0x119a00dc7c9101a) (w 0x228420086250ab6 0x111422e84530932 0x1bdc40687f90f6e 0x24e407c87e280ab))) (q (q (w 0x10044e28499041a 0x202c15782870a66 0x15f427889b5124e 0xe7c1c780550e92) (w 0x1a2c00d839b0746 0x17fc40285f11126 0x1ad418b85030bfa 0x64c0c886d70f4e)) (q (w 0x1f240af87fb0f6e 0x20343c882df066a 0x258a00dc5c90dee 0xe0c38a405583fa) (w 0xc0c04a806102a6 0x57c1ee81c1037e 0x1e9c09882d301de 0x24617784d880af)))) (q (q (q (w 0x133c0eb872f0335 0xcd62b283dd0262 0x19c03680c90dfd 0x15fc35a877900c6) (w 0x15740a6814b0862 0x16f431a868b047e 0x1cf418b85fd0bfe 0x1d4c3d382d307ba)) (q (w 0x1c542b283350fc6 0x203409880ef02be 0xe4a02bc0570122 0x47c116861103ae) (w 0x15c0a9811b0246 0x246a02bc3dd03fa 0x263c3d340638872 0x1752033c3dd047a))) (q (q (w 0x32616185f10bfa 0xeac30285a30fdd 0x15743bc83130632 0x28c451c8805088a) (w 0x1fec1cd87c90a06 0x8cc4fd823d0f4e 0x1db2189c3dd0472 0x28f440289270a86)) (q (w 0x1fec3e4850309ee 0x8e411989fb066b 0xc4c19a435987ba 0x8e43d389fb1186) (w 0x324169823d0466 0x19c40682bb07ba 0x254413e80e680cf 0x16c18c40c98f22))))) (q (q (q (q (w 0x1e8c1ee42bb8552 0x116c51c880c866b 0x1e9c4fd8879088a 0xcd411e82390466) (w 0xc4c1ac439387ba 0x8cc4fd805b05fe 0x202a189c3dd0472 0x123c41e841511e2)) (q (w 0x2034304860510ca 0xcd411e87a70626 0xf741c986f70dae 0x39a189c48500b6) (w 0x15c219ac2ed021a 0x29c4568485033e 0x56a1acc3dd066a 0x184c08d80570956))) (q (q (w 0x27ec19a83590122 0x8f411c8233047e 0x1e42048c0a707ba 0x78a048c0910626) (w 0xf641bd820b06aa 0x137c292808d011e 0x1edc39e87c90ec2 0x9bc11f86b50ff2)) (q (w 0x16ac119823913f6 0x17f418c85d50b86 0x24438a814d0b7a 0x16c1ee823d0f4e) (w 0x82e03687c883c7 0x1ad4048871503c6 0x322048c3dd047e 0x8e411989fb0626)))) (q (q (q (w 0x2461ee809101de 0x1cba064c55b0fb1 0xcc414941e383ae 0xaa418c85fd0bce) (w 0xb2c11e824f0f4e 0xc4e1ee81fd00b6 0x22b40ad808503a5 0x3bc02b89970e2a)) (q (w 0x15e053805b07ba 0x15c4a889a51421 0x1e9c15d85fd0b7a 0x202c3bc831305ce) (w 0x7f42a7855d0472 0x15e06483dd0ff6 0x2a3c05e815d0e29 0xf740e68229052a))) (q (q (w 0x6c2e68a38814f 0x2443f787fb031a 0xa41ab865483a7 0x103c15880ed0ad6) (w 0x55c05e82950dae 0x18409581d30053 0x8fc35a80a7045a 0x15c06484b9043a)) (q (w 0x20842fe85e70b7a 0xaa418a86010b6a 0x16c3bc854f1016 0x8cc4fd87a705a6) (w 0x11e2053c3dd0472 0xc1c076c93d0d1e 0x1fec0a984ab0212 0x8a604887ef07ba)))))) (q (q (q (q (q (w 0x75c26488371501 0x265c38a8229045a 0x15c06480a701de 0xaa418a85fd0b7a) (w 0x1de41ee854f1016 0x29e3d382d300b6 0x564114c1d30605 0x7dc04887ef004a)) (q (w 0x7c403380ef07ba 0x1ad2012c79100b6 0x1bdc0368a43032a 0x40407887e30f92) (w 0x1fec01287150256 0xc542fe85bd0192 0x1fbc2a7880b0552 0x1e9c16987790122))) (q (q (w 0x29c0f8806701de 0x9602b879100b6 0x2443f7818d0451 0x4ac04086b50052) (w 0x19c077802500c2 0x16d405381f103ee 0x18042de85e71042 0x202c15483150bfa)) (q (w 0x16c1ee821d0a9e 0x15c3c880c90972 0x15743bc87a705a6 0x562012c3dd047a) (w 0x3bc078871503a6 0xf740f8822700ce 0x152a014c79100b6 0x24f43478a3d092a)))) (q (q (q (w 0x1fec00d854f1472 0x8cc11c89fb00ae 0xf7404887ef004a 0x19e2a780ec8037) (w 0x14343f180f90b65 0x126c24f84451272 0x2443f787fb10d6 0x3ac1278a2e814f)) (q (w 0x1b5c15a80c70526 0xaa4053840104ee 0x15742a787791016 0x18d42f387910192) (w 0xc5c30085b50bfa 0x8f43d388c300b6 0x8cc11c89fb0052 0x6c03386f7004a))) (q (q (w 0x1fec1ee80910fde 0x21ac4c8401b80ae 0x259c05982928053 0x103c2f385b501d6) (w 0x202c2fe8601018e 0x18243bc82b50cbe 0x27ec2ae854f05b6 0x8f411c82330f4e)) (q (w 0x16c1ee8067101a 0x9402b87910192 0x2443f787fb0dae 0x153c10580a4804b) (w 0x3241f7805b0aba 0x65435a818d0e2a 0x6c01281970f4e 0x6e2b280910fde))))) (q (q (q (q (w 0x156c012c9450da9 0x8e011806480af 0x13dc1df89590851 0x8fc4f086c080b7) (w 0x24611f806480cf 0x42435f40a58a0e 0x111c22488a0814f 0x10603380408167)) (q (w 0x19e08682f50091 0x1f2a064c6190d41 0xf4a076c6b700da 0x8d4117860b03fa) (w 0x23fc0f48a2a81f3 0x4ae49a82eb01ce 0x39c02389d51295 0x74e17581fd0596))) (q (q (w 0x54c3e984690339 0x74c0d681d71076 0xb2c346812b11fa 0x24d407381fd0266) (w 0x8ec07c82eb1602 0x15411a860b1452 0x131202ac2350c16 0x2c0407c805503ea)) (q (w 0x14f413180ae80ab 0x1544748064815f 0x1ac008850e81f3 0x1543eb80f88023) (w 0x4ae222858081f3 0x1c72099cb010ed5 0x7620a9c123141e 0x4ce09980551602)))) (q (q (q (w 0x4ae203812b0c5d 0x1af4138870f0e1a 0x101c296864883a7 0x76400886aa83b3) (w 0x1adc57087e48023 0x1ac4c040118022 0x1ae36786950e76 0x74c03585070021)) (q (w 0x674032812d0882 0x2c0412080550056 0x57c09980f90972 0x6c18e86670496) (w 0x1be409586ee8023 0x10d41fe893480ab 0x111436f406b8a5a 0x1f94155806b0cf6))) (q (q (w 0x228c10180550512 0xa24367405585d6 0x228c10180550d76 0x2c1436f405585d6) (w 0xa4c12782cd01de 0x18b41dc85ef116a 0x23ac52c87df0c66 0x2c04175802b00aa)) (q (w 0xc74333815f0266 0x15605780110036 0x54c13f84e50ad9 0x4402a896b1442) (w 0x182a008c2eb015e 0x461208011048e 0x25ac0778a030d9d 0x28f4222827f059a)))))))) (q (q (q (q (q (q (q (w 0x182c057801b0dbe 0xe5406386d1048e 0xbac01586670022 0x4cc580831d0482) (w 0x173436f401182be 0x442aa82eb1146 0x103c3f2401181f2 0xfdc1fc83b90d9e)) (q (w 0x1b440638a5880ab 0x2c0414288de80d7 0xbac008831f063a 0x11a41d384788023) (w 0x1d5c00e8088815f 0x3e658089310a8a 0x2a9a095c5550035 0x30c02b4133896e))) (q (q (w 0x676234843c82a7 0x74e16e82530581 0x161a0a9c1531505 0x153400d41d983ca) (w 0x7a647f80e683cb 0x2694167821514ad 0x97a0fac23903fa 0xf1436c41f78ffe)) (q (w 0x7dc3bd823d0f52 0x185c0428717049e 0x7d40238061015a 0x1ea40b78382808f) (w 0x7de0428b28815b 0x8fc35b823d0159 0xb2c16980ef00c2 0x7dc38b81fd008e)))) (q (q (q (w 0x155c00d404783ea 0x224c18d8686815b 0x34c32686430b8e 0x7de2ae88ce83eb) (w 0x1b1a101c95100c9 0x21b434c420b8082 0x6040b786bc8453 0x8cc03242298452)) (q (w 0x1b2a11dc507046b 0x207c31e4253880e 0x9de419894884e3 0x9fe08082db0581) (w 0x7a41c0811906dd 0x28f447e85b71456 0x8e4508813304c6 0xb4c11982cb01ce))) (q (q (w 0x1aca099c1fd0fee 0x4cc11f831702de 0x1814281850700ca 0xe5c1c8896c8267) (w 0x31420583d7029e 0x140c4688ae50daa 0x5be458801a818b 0x7a6499871b0cf5)) (q (w 0x6a144cad50cf5 0x98c00d42958ab2 0xad6252801a84c7 0x6a15dc5230035) (w 0x14a400d42cd8a4e 0x9ae289826a85bb 0xf2a173c53b0035 0x144c2b042eb8a26))))) (q (q (q (q (w 0xc1e289892485eb 0x6a189c51311f9 0x144c4b7431b935a 0xcd628983ce8663) (w 0x245a1aac51309ad 0x144c1e643578a26 0xe06289866886b3 0x6a1c1c5131005)) (q (w 0x144c1f04393944e 0xd76289835c873f 0x11ba068c51301a1 0x144c49943a38a26) (w 0xf16289893c874f 0x188a133c2670035 0x144c2e643cb8a26 0xf3e2898910879b))) (q (q (w 0x5021b2c51306c9 0x144c18741418a26 0xf7628984c4861f 0x6a1f0c5130e39) (w 0x144c03843d387a6 0x26604c801a80e3 0x452083c1070035 0x144c2d741158a26)) (q (w 0x1ae289806a87f3 0x7a200dc1d90035 0x129c1c541d98a26 0x287c091800303d3) (w 0x6bc091838a87fb 0x102e08f83fd0236 0xff40fe830f020d 0x26ca20ac28d0816)))) (q (q (q (w 0x156c1898a33120e 0x8f40f483c7026a 0x102c168868d13b6 0x7a605681fd082a) (w 0x1c821e3c2a90e65 0x99402644158abe 0x102c1fe81e9082a 0x22b404186cc83d3)) (q (w 0x38620581e901c2 0xfea0f4c5f70c35 0x1afa041c0030106 0x179c53d42658302) (w 0x13fc4b443fb8bfa 0xff60e4858d0b16 0x29e2020c1850081 0x250c361440b8cee))) (q (q (w 0x10a64bc8766882b 0xcd621d83df0669 0x15ea1efc1930cbd 0x10be29785f908c2) (w 0x10a4371824b0829 0xa424d44158dc6 0x1dc400c85388053 0x6040c287030d42)) (q (w 0x1b0c20a877502d6 0xa63ba80288853 0x105600c815f082a 0x10543b88183104d) (w 0x105636184290ece 0xc52214c0a50ed5 0x634014443b85a6 0x153c32f40298032)))))) (q (q (q (q (q (w 0x10542c987670632 0x1d32220c41b0032 0x11ac2a7876f14de 0x18f42de85fd0882) (w 0x1b0c244802b072a 0x324350841b082a 0xa4381876b0852 0x8663b582190053)) (q (w 0x77c54389370559 0x14b4056802b085a 0x8cc10a80650b12 0x140414682430482) (w 0x24742348471088a 0x8541c944418a02 0x1372220c5010882 0x8cc20f80650a0e))) (q (q (w 0x71c44d84db0a22 0x107e280891d0a02 0xe02223c65f0985 0x110420f8449842a) (w 0x8fc3eb8984883f 0x8ec3b14441950e 0xce211dc2410486 0xb9c11d85ad08ee)) (q (w 0x14040e3858d0b12 0x8ee10a844902be 0x57c1e888b30eb1 0xc7412188e685cf) (w 0xc741218ae90476 0x71c11d82e70476 0xe4c18981388477 0x107c2a783010a02)))) (q (q (q (w 0xc041c042438c7e 0x5bc47742438486 0x714119810500ca 0x140412181c7037e) (w 0x6fe495878e82df 0x14140e2ca3300c9 0x6fe18981bf0487 0xa8415282a907a9)) (q (w 0x17c415c85fd0c9e 0x1fd416c89230bea 0x2bd437a87a50e72 0x8ec10285770486) (w 0xc4c20f824102de 0x19f20dfc1bf04ae 0x85424b858d0756 0x14040e384d5136a))) (q (q (w 0x8ee4d58566840b 0x90e29b87cb0f32 0x107c0df82050891 0xaa411d41bf82de) (w 0xfb41bf8480840b 0x8542c6841f0b12 0x11cc0b7c16f0a02 0x71c31b887e842b)) (q (w 0x71c4a6816f042a 0x6fc0b785010636 0xa420b7c501123a 0x1ca20dfc2931546) (w 0x85650d8aaf0cee 0x5f6545817d0de5 0x8ee1dc88b90e75 0x1242145c0ad0515))))) (q (q (q (q (w 0x1e2435186c50a5e 0x1e4c3ca86e50f06 0xa8629784368523 0x1b6c407828f0f29) (w 0xe9c203428f8efa 0xa9628387bf0f96 0xae601589e1118a 0x2a12142c285063d)) (q (w 0x47c1ab42e78472 0xdfe2d186708603 0xe0604281d70459 0x1dc403582a70c55) (w 0x1b44015894f0f3e 0xe3c3a186aa80d7 0x224c432848f074a 0xe4e18c85fd0c0a))) (q (q (w 0x139a1eac5cf0fe1 0x8ae08d868d0456 0x1a3411c82f3120d 0x27fc1c543ed83fa) (w 0xe041f681ad035e 0xc062ae830103fa 0x1921f6c2a90629 0x21c450e43018602)) (q (w 0x2834454852110c2 0xb3c3468047086f 0xc0411380850a9e 0xe4c13442cf847a) (w 0x197c21e806b03b2 0x57c0c681350cce 0xc2c08a80a902ae 0xac4d282d1061e)))) (q (q (q (w 0x1ac08d843680d7 0xc042ae854f008e 0xb3c0408085047a 0xe044ce406b83fa) (w 0x7f441d875f0c26 0xb1c1c089d68103 0x202054c11b023e 0x1b4a040c2ed04fa)) (q (w 0xe0c52b800b0ae6 0xc2c1a480951412 0x2a40ac815f0102 0xe040d4408185a6) (w 0x7f441d83c90456 0xc0411e806b0102 0x1eaa035c0650a9e 0x1f12040c70b1276))) (q (q (w 0x70c0e38a8d0a06 0x11a444540a98392 0x4d62a780a8822b 0x8f40d4c7d70f89) (w 0x9a62ae80a88457 0x95c42382db1099 0x13ac21281f10f1a 0x4ac504824d0ade)) (q (w 0x9a43ba80a90456 0x70c3a381350962 0x14441d881c9038e 0x292a115c4b50966) (w 0x2b3a08ac22b022a 0x1fac0e381c30392 0x12d425b858905fa 0x141457f422b822a))))))) (q (q (q (q (q (q (w 0x7240e181c7151a 0x13aa13ec12b04d3 0x19342d282bf03e2 0x156c3ff873109c6) (w 0x9f412b82690a9e 0x72458087750456 0x1fac0e381c30962 0x12dc2c482d3022a)) (q (w 0x1e344458445096a 0xc0c2388a4a8457 0x16240e381c90456 0x8ae44584b5096e) (w 0x12c411584250351 0x238c36941a9896a 0x4ac2ae83830eea 0x2bcc24786471042))) (q (q (w 0xe6c0e181c70392 0x1ffc25a84b30a22 0x2a42ad81150fd6 0xbea054c1a9026a) (w 0x5f40b887111562 0x724125823d0d62 0x4543f581c70386 0x28240c286d2826b)) (q (w 0x70c08a87eb026a 0x2a605481c9038e 0x1dfa08ac42500c9 0x1c1a040c0810e16) (w 0x2a409e4015802a 0x1df44e7876e826b 0x4f64f082a50ee2 0x226a0b8c0a90671)))) (q (q (q (w 0x2a449f417d8152 0x70e054894c8353 0x1a006c0a90019 0x2a434740078152) (w 0x7260548458838f 0x121a115c0a90cb9 0x2a423e42698152 0xa96054864084fb)) (q (w 0x2902167c0a90751 0x2a450942fb8152 0xc0605489fc85fb 0x21f219cc0a914cd) (w 0x2a406543818152 0xe0e05489388197 0x26421c9c0a914c5 0x2a400543a98152))) (q (q (w 0x10960548a308017 0x11e221bc0a914a9 0x2a453844498152 0xf3605483cc88b3) (w 0x41222ec0a91485 0x2a423241058152 0x97e054825e88bf 0xb5a017c0a9005d)) (q (w 0x2a450842d78152 0xca6054832888c3 0xb5213dc0a904f5 0x2a41fc42d58152) (w 0xf4605483d087f3 0x14fa057c0a9015d 0xea413440a98152 0x7ea134c333065a))))) (q (q (q (q (w 0x205c4d341fb818e 0x11962ad80108667 0x1b22233c1e10ca9 0x19c431885b9018e) (w 0xc9419382570a3a 0x11be2ad87ae864f 0xc9e23783270255 0x2414374817f0f65)) (q (w 0x1ec4303835d08d2 0xc841f980e50c66 0x153c3dc83250646 0x156c00887970f5e) (w 0x111419387810256 0x5fe20786c881cb 0x224c4868679125d 0xaa40bf83f301ca))) (q (q (w 0xc9419080110f2e 0x156c3d7854f0f72 0x1b22072c3270f02 0x1ebc07287bb0542) (w 0xc942a7855b0f72 0x140c3da40e58256 0x1eb2072c7ad01ca 0xbea0bfc7b50a06)) (q (w 0xc861978469077e 0x3943b4855d02fd 0x1cc07f814c81cb 0x5fe176826080e7) (w 0xb2a130c81f0299 0x275c2a3417982f2 0xc8e030872d0bf6 0x77641d809503b9)))) (q (q (q (w 0x2a135c34b04d5 0x7f404a8a19134a 0xc9621c858c812b 0x1b1c35281690e0d) (w 0x23bc46041698452 0x142988a22864f 0x42606c81090012 0x28e21a5c10f08b9)) (q (w 0x116c27041398272 0xefe28186d486bb 0x252194c1390651 0x1a1c4cb806101de) (w 0x83c2cd84f487e7 0x27c0098375007a 0x1cfc218812f0afe 0x18d42dd868b0296))) (q (q (w 0x114c2fe85ff0b7a 0x20bc2b4403d81ca 0x30c0b586e0813f 0x29cc1fb412f854e) (w 0x14a107c38f0722 0x193a029c0e500d2 0x624556406987f6 0x25604a806486eb)) (q (w 0x10121fdc3f300c9 0x3942cb440581ca 0x607280008863 0x1672237c0e50b35) (w 0x39433f447781ca 0xcae072832a88f3 0x228223ec0e50c19 0x39430a448181ca)))))) (q (q (q (q (q (w 0x12260728594890f 0x2712248c0e51319 0x394330449581ca 0x12960728a9a892f) (w 0x40a0e7c0e5039d 0x3940a4410381ca 0x129e072875c8293 0x10ba059c0e50165)) (q (w 0x50c09d40e581ca 0x2a605483d08277 0x272a1e8c45b11ad 0x61c34e442f8552) (w 0xbf2045c08b05ee 0x27ca0c3c003044e 0x23ca17ec8d30a06 0xa7e18a82c1053e))) (q (q (w 0xb4c040832112e9 0x16f42f985fd053e 0x2c0417e814d0b7e 0x2c0a255c61d117a) (w 0x89e16d8227120e 0x16f42f985fd053d 0x7a14fc14d0b7e 0x243409f83050502)) (q (w 0x10f4175830707ca 0x11ac113829f01de 0x22f430e84930956 0xc4c12d823300be) (w 0x157c4678003030e 0x742ae81d50aa6 0x1fc0428295000a 0x1a00fcb0100c2)))) (q (q (q (w 0x8cc11c825f02f2 0x7400f81fd03aa 0x9b40f5800a803f 0x1fe286837c80bf) (w 0x9e1b0835b004d 0x2c0a09fc49f15d6 0x5e6467861d0e92 0x9c58082fb088a)) (q (w 0xcb419789a909e2 0xc4c03f813f02be 0xa542a9855f0aba 0x9e0ea801f1076) (w 0x9c019c033068d 0x8fc2a4805f0382 0x20ec002855f0aba 0x2652013c1d5003e))) (q (q (w 0x9a03fc61d05fa 0xc4c2a4805f0272 0x20ec00282950aba 0x28e2013c1d5003e) (w 0xf041e1413988d2 0x61e24c833509ca 0xca03fc07f119d 0x70411681870756)) (q (w 0x157c2a9855d047e 0x142a4805f004e 0xa540ea801f1076 0x13a427881788067) (w 0x66c0af815d0872 0x111422f846b027e 0x157c01381390066 0xa542ae83130aa6))))) (q (q (q (q (w 0x14580805f047e 0x75400f883b0a92 0x13e413b8792800b 0x14ac36287950aa6) (w 0xce2ae8112804f 0x1bec1da846b0879 0x17e4a4875108da 0x1d2c281855d15f9)) (q (w 0x17c36d82db0d96 0x52c4b880ef0066 0x1c6202fc52b017a 0x17c35e87171292) (w 0x224c41085530a56 0xc642fe86010b7a 0x1406e80e3004e 0x9e0ea801f1076))) (q (q (w 0xcc157855d0049 0x2c040fb80270aa6 0x9c11f8168804f 0x1600280dd1602) (w 0x11cc1938a390015 0x7c2a480050aba 0xb02002c29503aa 0xc5a00fc2bf007e)) (q (w 0x29dc2454027806e 0x1814449886507ea 0x4ac47740378bfa 0x17e48487ca807f) (w 0x8fc242823d129d 0x61412588c881c7 0x19428386a701c6 0x82c071c18301c6)))) (q (q (q (w 0x2af4162413f890a 0x60e0ff84a282f3 0x14620c2c2310ad1 0x30c4be41878976) (w 0x2c0c2818b0c8187 0xaac06141eb8e36 0x7de12b86d10187 0x7f612b80c30d95)) (q (w 0xfb2061c2570185 0x2ca105c9231096 0x21940398987039e 0x112c3a288010b8a) (w 0x28fc2c886c48167 0x73c0a742278f26 0x2b1424684810722 0xc62116c5c510ca))) (q (q (w 0x9b6116825b8c0a 0x11142258a390f29 0xbfc13e83fc84ef 0x1dc24480d684fb) (w 0x35e039883f1036 0x2ea140ca1b0815 0x23ba05dc4190726 0x11d40e1429f8ab6)) (q (w 0xa7c57f42c1893e 0x231c0c0895a85d7 0x56c042805700ca 0x37c175815f0cee) (w 0x1a940ba86e682b7 0x4d40b4417584a2 0x56c175830582c2 0x56e0ad82eb02e6))))))))) (q (q (q (q (q (q (q (q (w 0x5ca183c15f0939 0x77a182c2eb060a 0xbac22040e381c6 0x77c0af828083bf) (w 0x57c02082148503 0x77e14081df05d6 0xc604b81ed0061 0x25e17581df129d)) (q (w 0x77e175817500ad 0x1ca4007818100ad 0x57c50d815b05d6 0x2ec16081c8801f) (w 0x3c08589ef0086 0x3e04b81df02be 0x1cb2021c15f093d 0x56c06d80bb814a))) (q (q (w 0x23240bb8ada8217 0x19417583070726 0x15c021810b1086 0x10e00780970762) (w 0x15e04b83b1001d 0x10740d4805d0061 0x57c03d815b093e 0x25c007804300ae)) (q (w 0x2abc05d400f860a 0xc60c486771436 0x5241fb834d091d 0xab2021c457094a) (w 0x219437640578a5e 0x5600a879e80bb 0x1d2a03dc39b050d 0x5ec39d409785b6)))) (q (q (q (w 0x42e2f1876a8177 0x29ec1c7805d0bd9 0xe5c1b3405d84ea 0x2c2a0a4c27504ae) (w 0x204c1f9415b8eb6 0x123a0bbc0650632 0xf5c0fa814f0722 0x223421783f48313)) (q (w 0x175a0d4c8210b42 0x6243bf41df88de 0x62606987850f06 0x281a079c0f3084d) (w 0x4440bf41ed9472 0x5fe0698a9e8223 0x1b8a10ac0d3111d 0x9d610c876f112e))) (q (q (w 0x1be453480d301e5 0xe5c1b540f38ef6 0x18c431d87d504ea 0x145c33986710b8e) (w 0x9d61dc80f30a5e 0x2bbc20282150dc5 0x2b8a10ac45108a6 0x72c328821510ee)) (q (w 0x9d409d80810952 0x1b8a079c3b901e6 0xb6c505820b0432 0x1c5c4b286b68277) (w 0x4cc46742158f26 0x18fc48d8a648267 0x203c16d892284eb 0x1b3a140c7a90ef6))))) (q (q (q (q (w 0xe32175c79d02d6 0x8b2182c7f107aa 0x122c0f380730822 0x181413b85bd10ca) (w 0x8e448287250bfa 0x1e2c283806502de 0x104413640738e46 0xe3433d80ff0826)) (q (w 0x1cc3ca852f0896 0x1dfc3c98765022e 0x1ce3c4878b0e46 0x8e40b787a114ad) (w 0x1943f8877b071a 0x5bc37140ff8a0e 0x113451c82750de6 0x79e27b838d088a))) (q (q (w 0x8e40f381f70ee1 0x40428380650652 0x1574039810101fe 0x25f4059825a81ff) (w 0x112c3be82570552 0x82a059c101071a 0x1fcc3b881e785b6 0xe32059c1010166)) (q (w 0x2cc3cf87ab0896 0x1cc08080ff060a 0x1ce0a181730aba 0x17f435185bd0c79) (w 0x28e41e684488167 0xf1453281c701ff 0x7de194823902de 0x14ac09a82710d45)))) (q (q (q (w 0x4d63628153080e 0x4d43728aef078d 0x45c0fb87950a5e 0x1943bf87930eca) (w 0x4d62ae80730a0e 0xf3451c89410b19 0x71c0fb84490432 0x7de03284f7078a)) (q (w 0x4bc36c422d8a0e 0x1ea43bd812f901e 0x1a442e380d684b7 0x3cc09d8a53077a) (w 0x86438f877d0dc6 0x35e08082af0552 0x1df4371803d1059 0x20410583150e3e))) (q (q (w 0x54c4be403d8202 0x35c01e821904ae 0x1b1a01ec25b0202 0x96c01e87670186) (w 0x157409a8101045a 0x124a01ec0730972 0x141c032803d047e 0x1e240c4852a807b)) (q (w 0xf601e812a80e7 0x179c53d855b1541 0x1dbc15489050bfa 0x4ac3f287870aba) (w 0xf601e879d05d6 0x1e643e589050ed5 0x1dac34b87cc81af 0x3ce3cc87830f96)))))) (q (q (q (q (q (w 0x95c33a855b0a55 0x1e0c335876b0a6e 0x4ac2ae803d0286 0x4ee0a18344826b) (w 0x123201ec03d026a 0xcc209ac39d08ae 0x12442524189866e 0x1a6c357814b130e)) (q (w 0x1b42de8865091a 0x17f4302839100ee 0x8b616d860910b6 0x1c423883b30661) (w 0x5c237425b89ee 0xaf40e582250ca2 0x10f41da851b0a2e 0x216c07780fd01f6))) (q (q (w 0x19bc2ef85bd029a 0x59a112c3170bfa 0x18a402181678396 0xb0c0a384910ca6) (w 0x115411280750442 0x1a2c432857d088a 0x18142f888930cde 0x10ac18b85fd0bfe)) (q (w 0x156c039404385b6 0x28e203ac55d0eca 0x3b452b8385164e 0x279c34242258d6e) (w 0x163422284710dc6 0x9b627b82d305b2 0x279c493827d1515 0x14aa138c39b074a)))) (q (q (q (w 0x123434f84450312 0x53419f80ef04e2 0x82c0a382928313 0x9c606482570552) (w 0x1dac13ac0cf08dd 0x26c07e872b0a12 0x9c442d814d0312 0x18142de85e710ca)) (q (w 0x12e413683170bfa 0x28e20c4c22509ee 0x2a14036851f08e2 0x8cc0c487c10d5a) (w 0x15740a1821d0472 0x1baa0c4c03d00ea 0x141c22287c110f2 0x96c1cd83b306ca))) (q (q (w 0xf40c4806500e2 0x81c02c407180ea 0xafc04681350b52 0x17c42d58865039e) (w 0x17f4301860501fa 0xb6c304821510b6 0x203c12b83a5070a 0x1d043bd86b701da)) (q (w 0xdec24640598286 0x16ac4328487011a 0x181420984110922 0xc6404580cf0c06) (w 0xbdc15482611196 0x1df43a288010d72 0x11e432881668117 0x121c23e81b10c4e))))) (q (q (q (q (w 0x115425684950656 0x15ec09a898701fa 0x1a2c432814d0bf2 0x17fc30285bd0cde) (w 0xb6c29786090bfa 0x51c116408b8116 0x22c064863903ce 0x9d202cc14300b2)) (q (w 0x14242f8801f01f6 0x95c0f386e105b6 0x1dac29b87cd0bfa 0x16439587cb01e6) (w 0x157401e842b0972 0x39202cc07100ea 0x17fc1ec83530d16 0x1d2c46b82050117))) (q (q (w 0x14bc12b86970532 0x1dc440b806d05b6 0x1fc43e086ad0fe6 0x10c3e6406d8fd2) (w 0x141c3e1872b074e 0x1d4038806d00b2 0x157401e842b0972 0x5f451c89e88087)) (q (w 0x59a02cc4f7075e 0x11f424086510c4a 0x15a409a89870822 0xfbc337882110ca) (w 0x1cc2fe86010c0a 0xf421584b90632 0x14bc3c487830f16 0x45c02c87950f26)))) (q (q (q (w 0x10c2ae803d0eca 0x1c611c8a5680db 0x1dec283841f00ca 0x82c21440738f96) (w 0xb4c21e80ef00e6 0x243451c858d07c6 0x13dc1d7817d02e2 0xcf41cc40738746)) (q (w 0x11bc24b80770742 0xd8c28e81cb0ca2 0x111421e843f076a 0x8241d0849480eb) (w 0x15f43a4848d07b6 0xafc09a807512be 0x1884337868b10ca 0x3bc07e80fb0be2))) (q (q (w 0x9c2fe85ff0c0a 0x9e16d82570c12 0x1dec40787410ffa 0x29402140758f96) (w 0x104c22b80a080ef 0x235c07e80cf0ba2 0x79c370866f0e96 0x1f342fe825705b6)) (q (w 0x3cc3b58537074e 0x1d403b87c30e56 0x10c03680730972 0x22a03ac03d0aba) (w 0x1d2c10288d701e2 0xb6c29781e70d2e 0x1fc43f98771102e 0x1b403980750fd2))))))) (q (q (q (q (q (q (w 0xf4215855d0086 0x34c37040438256 0x1ce06981a880db 0x10c0a1855d0029) (w 0x3b414c40158256 0x11a411f86f9101e 0x3c4105404388d6 0x17e43ca877d0df6)) (q (w 0x20418b85ff0d16 0x1d6222846b08d2 0x4bc20f8a3900e1 0x10b412b80650086) (w 0x10f2021c7930ef6 0x17041da899701de 0xc2436280730542 0x16405940718f2a))) (q (q (w 0x1d940698071120a 0x10c03a852b0f06 0xf400a855d0ab6 0xec44e6843c80b3) (w 0x24342c6849907c6 0x2bc27b83f906ca 0x172c03686fa80e3 0xe14350406d8dc6)) (q (w 0x6424c83b10192 0x20403680f10416 0x1f341cb828e80db 0x2a0c12b86e113ee) (w 0x1c403680290cbe 0x14ac021807500b2 0x50c01e80150ab6 0x52200ac12b0aba)))) (q (q (q (w 0x1ea4363865f081e 0x156c295876701a6 0x543cc877f0aba 0x18fc17340158256) (w 0x5cc00a40439472 0x103424940598286 0x50c0b0846b02be 0x5601e801500b2)) (q (w 0xf600a83130651 0x31417e879b1329 0x157c48381f10286 0xe0202cc0150626) (w 0x1b62388a390472 0x344519890700b2 0x187420d80150626 0x187201ec03d002a))) (q (q (w 0x9b403f4059802a 0x8e411f822515ca 0xf40b7828d0286 0x241c0f8832901a2) (w 0x1b402c80150626 0xc4c06889070652 0xf601e816f002a 0x14ac2af86a901e5)) (q (w 0x1a4415484090c0e 0x14bc2fc88d710ba 0x187458182db0226 0x1024403874a80db) (w 0x2b942af852b018a 0x1c630e8b0305b6 0x1fd439c80270eed 0x179c42240278a06))))) (q (q (q (q (w 0x90c2fe8257097e 0x9c07987c70ed6 0xb6c03681eb00e2 0x2c0c0898ae50a5e) (w 0x9e01e80150c3a 0x1d5201ec0150225 0x13dc4ba858d0642 0x4c4591407183fe)) (q (w 0x126418183e306fa 0x11cc4868a3906ca 0x28cc0e3844900e2 0x3444838859078a) (w 0x9c00a831309ee 0x25d2038c0151606 0x1ce19081391282 0x39203ac2af0049))) (q (q (w 0x1254096820d0202 0x159c1d883530336 0x17c434588210932 0xf6425683790936) (w 0x17f42ff8601088a 0x179446b859f0802 0x12140a18075012e 0xf402c82db0a5e)) (q (w 0x9e0388027002a 0x9c01ec015119d 0x12bc256857a804f 0x11cc18d82fa80e3) (w 0xaa4354853680eb 0x181c21d8a3c80ef 0x1a7c414864d0a5a 0x102403b82870736)))) (q (q (q (w 0x2b9427b80ad0a56 0x1fe00a8027052a 0x70c115835f0195 0x1d627b831b00ea) (w 0x44c013801500fe 0x1fe00a8b03002a 0x97201bc0ef006d 0x17840f981b502a6)) (q (w 0xec21880010bb6 0x9fc16181a5013a 0x19642fe80130be2 0xa5403b85e5105a) (w 0x44c47784fb0202 0x1fc16d8027002a 0xdc060400180b2 0x2b4295828b0812))) (q (q (w 0x2b9414a80770bca 0x1fc000811305b6 0x4e00a802700b2 0x10f458383b51385) (w 0xbf422e846b032a 0xa2c060814f01de 0x17f429585bd1126 0xa5403b85e5015a)) (q (w 0x1fc16d80150226 0x50c013800100b2 0x4ea000c03d0026 0x400a816b077e) (w 0x121a000c015119e 0x84402840138922 0x22041c14027920e 0x65c22e40378936)))))) (q (q (q (q (q (w 0xde0cc80368077 0xf60a18b0112fd 0xd341bb80130589 0x123c271821f03a2) (w 0x2234321817f07ee 0x16f41db85f30b42 0x1a1c4c185bf0b82 0x4e204825701a6)) (q (w 0x1f2c009824b00dd 0x141c3e1872b0ed6 0x14ac57f81431602 0x34c107848e8027) (w 0x1e0c3b2878503ea 0x14ac58084850026 0xeec1c780528027 0x3c44c188910562))) (q (q (w 0x74c1ca86c31242 0x170c2f985b50b56 0xf407885bf0b82 0x86406486a10dc6) (w 0x1c7c3bd8771006e 0x2c0400c876b0ee6 0x27ca01bc52b0286 0x1b2c06180ef0076)) (q (w 0x50c28387cb0f82 0xf634987ca8077 0xde01b803b15fd 0x170428a8821128d) (w 0x34c343898306ce 0x178c3c1403b8556 0x156c009803700a3 0x14bc3f240138256)))) (q (q (q (w 0x95201bc5190fce 0x88416240538a5e 0x1f2c33581fc80b3 0x19428387830ed6) (w 0x8f400981431602 0x7a2009c54f0256 0x1640a8407f88a6 0x17b42f485c50be6)) (q (w 0x141c07186ca80b3 0x8f400980650117 0x17c01e8184811b 0x2bc16a87cb074e) (w 0x3c05c815f013b 0x5e2052cb01082a 0x1640bf821f0446 0x19ac57f825701a6))) (q (q (w 0x34c0a185e3014a 0x3c05c8b01082a 0x4ac028808d0026 0x12f401640138712) (w 0x1b2c02f803d0ad6 0x34202cc1130f8e 0xffa046c31d047a 0xa1453240218042)) (q (w 0x5bc123808d05f2 0x1af41ca8052811b 0x2c0438287170e32 0xdb41f040538026) (w 0x1cb2052c0090242 0x178c02f40b38bc6 0x122c32685ef14f6 0x2f4055843d088a))))) (q (q (q (q (w 0x199c059811d02ae 0x1bac204835c8167 0x19428387cd0f96 0x14405984cd047a) (w 0x14ac2a78053014a 0x1461c4808d0ab6 0x144029c5e30f81 0x95c564803680a3)) (q (w 0x4c2f18708806f 0x187c02f81d88167 0x14404685e30f96 0x1461c4854f00a6) (w 0x30e1a0802d0da1 0x3163e5871b09c5 0x14401fc03f15fd 0x32e02687d680a3))) (q (q (w 0x1dac58080130e06 0x14602880139602 0x9a067c2ab00b9 0x95c2d340e3847a) (w 0x14b456582270c86 0x128451c8a3d088a 0x91c0718a6505f2 0x1440c7816f063a)) (q (w 0x38e05983890256 0x203c3e680c7019d 0x9cc37c40cf8db6 0xeec23781b681cb) (w 0xa5c1a1801f00ba 0x31c1b484330412 0x1b643e58155057e 0xd7416f897b0e82)))) (q (q (q (w 0x208406780e508b6 0x17bc2d288930d16 0x193432186450c8e 0x156c29586670ba6) (w 0x62c0c7829104ae 0xe2409580e300a2 0x1461c4854f0166 0x14bc4f281870acd)) (q (w 0x144029405d84ae 0x7241c982c080a3 0x38e0ea806480a7 0x192072c1d700c9) (w 0x8740444085810a 0x3b610e824c8113 0x192078c22f00c9 0xd5c03240fb93ae))) (q (q (w 0x4061c5806481fb 0x19208ec83b00c9 0xc040324121943a 0x34610e80d0825f) (w 0x9a098c8a500c9 0x8740ed4027843a 0x4e654e8064826b 0x192005c00b00c9)) (q (w 0x13403240e781ce 0x50e1598064809b 0x1920a3c8af00c9 0x1184032414984be) (w 0x41e083806482a3 0x1920aaca4f00c9 0x11c032416783c6 0x3e610e80f8808f)))))))) (q (q (q (q (q (q (w 0x192041c08300c9 0x77403240e181c2 0x42610e810882d7 0x1920b8c37500c9) (w 0x280403241798306 0x16002806482fb 0x2e2021c04300c9 0x22c0284065801e)) (q (w 0x19940ac405195fe 0x2e6007815f02ae 0x5fe2508ac90569 0x4a0c1c0cb0ed5) (w 0x31c04e401380a2 0x2c042ad86cb0056 0x94c01540518326 0xe9c02887bf0ab6))) (q (q (w 0x2bfc28387830f96 0x64c5808389011a 0x4e01f80130166 0x4e009854f0711) (w 0x4e0098b010215 0xfe00980011179 0x2b92028c013119d 0x17f42f882bf04da)) (q (w 0x241c0f889050122 0xa3406882f5001e 0x95c02883130652 0x1a7a046c1130c3a) (w 0x1f0203dc40900f6 0x219403d87ed0186 0x24142fe86051126 0xac27b80510552)))) (q (q (q (w 0x236146808d015a 0x234028804115c9 0x276581808d8226 0x104c39c80170141) (w 0x279400f85d108ae 0x79c04b86e100ba 0xaa4009825700da 0x17f433785f10bce)) (q (w 0x1a2c03886011042 0x1b616d86970bfe 0xb8425e838f0f8d 0x11541a784810c4a) (w 0x1a7c560815b08ae 0x2b4015840909c6 0x2084432807100da 0x180430288930d16))) (q (q (w 0x1a5c16d85fd0bfe 0x1874154828d013a 0x1b6572808d00a2 0x2b94036804100a1) (w 0x14c02d406d8226 0xca202dcad7031a 0x1d402d831300e6 0x1d601f806d0026)) (q (w 0xaa046c2090345 0x2760c6805313e2 0x134c05b85b10cad 0x78429985350146) (w 0xfd419d829301d6 0x31c0fd89470ad6 0x140c36a8afd005a 0x14c146802b00b2))))) (q (q (q (q (w 0x179c44988210b6a 0x2c0c34b85fd0c02 0x286154812d031a 0x17405680590055) (w 0x23202cc28d0a06 0x167c10280b503c2 0x14bc4f2801f057e 0x17c42f382a904ae)) (q (w 0x17fc34580710bfa 0xd0c233405d87da 0xb40fd856b0676 0x17405688db15fa) (w 0x1643e386f50daa 0x19bc44985e70552 0xfb430088210bfa 0x28438580a11606))) (q (q (w 0xfc03a80510c3a 0x1a9a02cc8ef00da 0x140c36581810122 0x60404886b280bb) (w 0x164028805d0daa 0x29ea028c11311de 0x65416b405993e2 0x1b622786f480bb)) (q (w 0x1c624a85f115cd 0x1d616985411479 0x7c415f88c1020a 0x1d418b408d920e) (w 0x17c42fe88c1020a 0x1b8203ac907011a 0x1b2c046c2a7018e 0xc4c12b80751606)))) (q (q (q (w 0xac30e8013119e 0xefc14680510aa2 0x233c03a8b03011a 0x1544015861d04ae) (w 0xc4c028828d0026 0x2b9402088ce80eb 0x1440f2801300ea 0x23bc03a404191de)) (q (w 0x183a03ac05103ca 0x95c1dc807f0152 0x1fe30e8b0309f6 0x1fa050c0bd02ad) (w 0xb5403283130652 0x144020807502be 0xd2a020c05103ca 0x5ec53a4051831a))) (q (q (w 0x26240f8831080eb 0x1ee433807a80ff 0x1ec48240a38056 0x102404b871909ee) (w 0x2a62ad802a80f7 0xa3438b857900f6 0x1c3c09f870f0e0e 0x11ec46081ec80f7)) (q (w 0xde403840b382de 0x235c2fe83d9082e 0x1a5c16d80970b3e 0x1af4059871911ca) (w 0x2a62038c2570e2e 0x175c2ee81bf0366 0x211400b80b388de 0x3dc07a85e70be2)))))) (q (q (q (q (q (w 0x193c034820b0bfa 0x12e403886dd05b2 0x1c612b86fd0e2e 0x1ec03880910451) (w 0x1c5c2bc87050e0e 0x4c0208015051a 0x24142ad80a2802b 0x1e0a038c28d09ee)) (q (w 0x1a8c51f8829074a 0x45c3c987890062 0x22aa018c013051a 0x1e1c087878302e2) (w 0x1e1415688290896 0x1e4c3c480310056 0xc6009828d022e 0xc404083d10dc9))) (q (q (w 0x45c03887950a5e 0xa343c487930efe 0x28f2018c0130082 0x28e417f84450d02) (w 0x23042ad8a090056 0x16203dc28d02de 0x10242b486830bde 0x156c3d5802b0a5e)) (q (w 0xa3432f828d00f6 0x77c0df40598f52 0x15ac16981e1003e 0x28f406a80cd13ca) (w 0x10d42f785a51042 0x193432186470a5a 0x1024222848b055a 0x156c504802b1472)))) (q (q (q (w 0x12e4146816f1182 0xaa03dc72704ae 0x156c3d582c900ae 0x16432f828d00f6) (w 0x10414687a90f3e 0x15e00a80310026 0x19bc3ef817f1381 0x17f4015847108fe)) (q (w 0x24142ad80710086 0x33a021c2a9051a 0x1661548409012e 0x1fcc34b83f1012d) (w 0x10c2ad802b00b2 0x10e1548257051a 0x7c06a80cd0165 0x179c2f882d900d2))) (q (q (w 0x17f401587350de2 0xa34482855b00e2 0x16615482570972 0x68400b809b0165) (w 0x17c44f28a7b003e 0xfb410585fd0bce 0x10c02c808100f7 0x4c02084b90552)) (q (w 0x15c00a803104ae 0xe6c1bf817e8087 0x11fc1aa87e51382 0x28e413e844508e2) (w 0x5bc4608a5711da 0x3a436c40598972 0x1841d284a7011e 0x26c03f86b708ee))))) (q (q (q (q (w 0xa040e680170122 0x16ac43289e5003e 0x180c30285e70be2 0x179437087cb0bfa) (w 0x1ff43a08257051a 0x16447b880f05b6 0x7c23b8372802f 0x35406685f10cde)) (q (w 0x95c18a80690bfa 0x23b413788f705b2 0x15dc0b788c114ae 0x7e37c87410972) (w 0x219424680911449 0x23dc2f287cb0c0a 0x5c00f880f15a6 0xc402b80430fe2))) (q (q (w 0x5e00a80130082 0x4c00b8091129d 0x14bc2038786802f 0x1e5436280510056) (w 0xa340c6805b00a6 0x7e3c98017002a 0x1c92018c3cd1471 0xf1446081c701fe)) (q (w 0x2bb2021c01702de 0x2043ca874b0ab6 0x1dfc08b801f0086 0x10414680130f26) (w 0x1b1c2cc879c8087 0x197c3d4809d0f56 0x1f9c063807480af 0x3bc05040598db6)))) (w 0x63402c81e70dc2 0xeb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(2,123707340152878),(3,98967590600839),(5,810742502202130478),(6,98967590600851),(7,1761313),(8,139102583791803),(9,1581242),(10,9150422816959765078062),(11,9150593969138767945774),(12,14564114486),(13,1139540462862155890),(15,74960263712030796093513774),(16,7969961829221199372423),(17,102814471741486),(18,1884184),(19,139103389040687),(20,1013409982253522998),(21,14362787926),(22,12618117929805699014681),(23,127558450094295),(24,1139534412930883699),(25,16644497528),(26,1035928528602734689),(27,7505115550092362003010017387044919),(28,11476787246),(29,2454456314850465771467085281697806),(30,136345415245902),(31,136354878406814),(32,15436562487),(33,74960263522848275461160992),(34,544755279439118145865691332752),(35,1116995521522630702),(36,846779545021571226),(38,100066228879406),(39,121510666264731),(40,123709756268701),(41,123709487841437),(42,103372308143959300899389462),(43,343045836488257264277050566001769400950848),(44,5111706999458514410715695332917303),(45,1139547060267376797),(46,136904298438801),(47,136344676802615),(49,9335115471219240378523),(50,704545),(51,1139513520800653469),(52,284745856257174233466464870422),(53,69823362131476081516896302),(54,1035913683047817249),(55,86871082655759),(56,626467479809034114673249017888),(57,626472621765734230339750412444),(58,23021159918549201202923948249270410088148717985824),(59,74961887183172107359494201),(61,164715775311140354395588047153778267635744),(64,1135012671697158205),(65,1035927980524789806),(66,87420772081710),(68,648596970684858415),(69,15032770593),(70,309519769648685224554079191065),(72,1187886),(74,102814673125422),(76,12885835840),(79,1400686012351053880),(82,986405976809758835),(83,5866771765802547855384),(84,15503638614),(86,1761394),(87,139103322202272),(92,819742553691799585),(93,284753715345052498620337020950),(95,102815679758382),(96,19647258430245742634549270),(98,871585959134110333777847369760),(100,819734300642762767),(101,100066229084214),(107,11807033205447031636000),(112,118210050646062),(113,100616522227758),(114,127004801294382),(115,103366643630126),(118,864785697730592815),(120,12953428014),(121,792357796619728951528634564640),(124,68009973429068588358172719),(125,657603620183785518),(126,6899902023371278147630),(128,1017933375103647790),(129,14942272559708702466054),(131,6899775913785283199022),(132,824246153520504879),(136,102816485187731),(137,16644882552),(138,129757540212782),(142,102815478431790),(144,716152614697680912),(148,981871590655615111),(149,1892466),(151,106114952839214),(152,720663361889591342),(153,15791448860575337668639),(154,467997858884264295008499187759),(155,1035945574924869696),(156,124259511918638),(157,105558351028255),(158,5111781306087595994004788444061743),(159,12885696545),(160,6899902026121064046707),(161,139103389048878),(162,1117019163707097185),(163,139101778436142),(164,102816619585582),(168,12081061934),(169,3691241495),(170,720663362090917934),(176,105563720744993),(177,86871888756769),(178,58034195383254618657267743),(179,1040434327991672878),(180,105563720646689),(181,8486344547101800710190),(182,123158255616033),(183,16979959863),(185,123158188507169),(186,864776900026048537),(187,463015871227637802397853810719),(188,129757070057518),(190,720663361621123118),(193,12215115830),(206,1139534415481421978),(213,94018043199622),(214,98416089710726),(215,124804368777350),(220,92918531571846),(221,95117554827398),(222,99515601338502),(226,15168020526),(227,16980320460),(228,123709823836320),(229,23757373539),(242,2039922),(247,16980246697),(251,5132063715993479164407428233977902),(253,11437526309087280939033),(257,102816283836462),(267,1654957),(268,123707273224246),(280,13909362977973501091862),(282,1417262),(283,11342585902),(285,34760011924706101771321366),(296,85771571175457),(300,1139540460647653546),(304,2398328948755641090062),(305,102816485367922),(306,5387070839943407607825),(307,842273747041992818),(308,123708816752797),(309,9335043393282626437235),(316,837755296960430113),(317,869298094189404320),(320,6369300612286909530330409959120922),(324,5111553493986764110345656603181088),(330,1499250),(333,842273747041992855),(335,1761327),(337,136354878693581),(338,98968060395688),(348,76171477202684576669786159),(349,134705409581170),(358,15235440754),(359,123709286916241),(366,15235178610),(377,1139535512979595432),(378,1117019165787865203),(391,6899902032168378056819),(393,15436898419),(401,711649014735486991),(402,9335115471219240435867),(404,16980394202),(409,51512615428902368443526764086327394335),(412,842273747646120104),(420,1013412731167154318),(424,118210385412143),(428,121510196109427),(440,106115422855322),(448,98967590625448),(449,123709890977992),(451,16712040618),(458,117659959279639),(463,9335169523759611019379),(467,1135043453391888462),(468,123709890822301),(471,129757875871889),(482,1139547060267753587),(484,103366643671179),(485,6936818046562150465651),(486,1139534415615238259),(487,1103481976277581939),(489,869297544567799922),(494,9334894774494520754291),(495,9150598470542459920441),(500,916113412467674390415538610231),(501,1013412731167154326),(509,86445095576572960602062879),(513,12550758446),(522,12214255649),(525,15436529718),(530,139102248304828),(539,1013430876665798801),(544,123158188490785),(547,710652543034993828015091712032),(548,139103322177696),(556,8080516178031825715357),(561,123709823377553),(562,139103724642491),(608,71334297747797115429912608),(611,124259445063818),(613,126453636219014),(627,6936818032266620067982),(637,15436824666),(661,14362820694),(667,1116998272918601785),(674,1013416029702013070),(689,42041297796418856933272514776873041942),(697,554661819595834264948295598105),(705,986404327542382734),(716,309521584070549423609117614102),(719,37783211994006760236449824),(720,3449143),(734,3383583),(738,3514655),(739,3547423),(745,871585959133831136440144814112),(748,916151799441142539984130727986),(755,3383607),(760,3383611),(761,3416379),(765,711649014735487006),(771,3547457),(775,15436316700),(779,1116972981198831736),(782,15436562490),(792,3514711),(805,120410617634955),(815,136352328237113),(817,76169411027718040785748122),(819,136354475982937),(822,3416435),(823,3383667),(826,26296202859679909463449626),(827,968361891486376071),(836,9150449851754554531870),(838,103366643761299),(896,1134992873239355453),(905,1035914781552861214),(916,864771402066083904),(923,1008886590141939808),(933,309521584070535900715876286496),(935,824246703410593939),(938,121510666264714),(943,102816283877515),(999,113648177610738081756774490),(1000,12953198638),(1005,1116979574979878942),(1033,2629919),(1035,9150593972441799458873),(1050,4464634531777360625696),(1056,1008911880251637793),(1058,11437526296992653131814),(1063,1013416029701980302),(1065,8154325639884241059904),(1068,16980394186),(1077,123709555286176),(1080,37783396492986988710043665),(1091,3210026233040361226265),(1118,15436333086),(1120,1384494),(1122,12214255663),(1123,12885426223),(1126,126456722743360),(1127,15436611648),(1130,986394433816969373),(1134,102816753819802),(1136,563003285641371677),(1138,9298275992726473170974),(1142,8053899350),(1143,1884207),(1147,136343804387383),(1151,15167873163),(1153,15167774859),(1154,1441218405574565920),(1155,16980394154),(1161,2040035),(1162,1859767),(1164,990912328639144083),(1165,139104060407989),(1171,129757875929289),(1176,1013416029702013078),(1188,113643639274792352479641625),(1193,1117016417008984224),(1195,9298172442926029996188),(1198,1013397337668722827),(1201,134702725243050),(1203,36574286084320138514333728),(1220,93469629595694),(1227,10551929453568162258970),(1228,1441288232414748704),(1231,986403780672577695),(1232,16912449583),(1234,102816485294234),(1239,123709354016928),(1240,986394433817034909),(1241,9298023808193931870364),(1256,98416425255046),(1261,968376734960574611),(1272,864791189852258327),(1276,864777994169081871),(1279,986391134678106271),(1284,864790096045736000),(1285,37783396492986989851140125),(1290,102816753819818),(1307,98967590412366),(1308,16980345013),(1309,10603585566),(1310,16980541628),(1314,16980541501),(1318,824246703410618515),(1323,1116991675178483832),(1326,711653962940539014),(1327,824252750724522122),(1330,124806650757288),(1341,11437499272096421175318),(1342,1139513522210095258),(1343,98967590600728),(1348,1013428676904345745),(1352,98967590412335),(1364,1013413282802032797),(1368,106115422740637),(1372,1950127362490720312),(1377,1116992768381034553),(1388,12482723887),(1391,1499183),(1394,15436873824),(1397,9150598488137800417440),(1400,981871589849776161),(1404,12953395246),(1405,842273747645841542),(1407,1581102),(1408,1581239),(1409,16913318012),(1416,7084207325725359808569),(1420,6936818045460759527558),(1423,12483747926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1d4407808d0db1 0x197c028802b00ae 0xa340c6805b00a6 0x28e405d885280a7) (w 0x1b1c4f88a09081e 0x1d60b78577051a 0x29ec063803114fd 0x1d448285fd0bce)) (q (w 0x71c015844907be 0x5bc1e288c10ab6 0x2522018c485051a 0x197c36389f10462) (w 0xa343d5855b0056 0x1d4154807a80eb 0x10425c80310102 0x5c021805304ae))) (q (q (w 0x23b2018c013002a 0x12e403486d9018e 0xc43d480530df2 0x4c00a80170086) (w 0xc43d488f70082 0x7c13c40318026 0x7e01880130efe 0x10e02d805100ad)) (q (w 0x14e00980af03ed 0x10c363809102e9 0x29a021c065051a 0x2f4063815702fa) (w 0xfa43e7405782aa 0xa3432f80590a5e 0x19441a1810280b3 0x69c0e587cb0fca)))) (q (q (q (w 0x15401b80590502 0x18c42f9866d0cf2 0x29ec2f685e90bce 0xa3432f805100ae) (w 0x1560488250806f 0x7c0298043006e 0xc40af800f00ca 0x12e41468015002e)) (q (w 0x231c00ac0130082 0x291415f40178026 0x211428c821f0a5a 0x17f42f385f10cde) (w 0x12843e58257120a 0x141c3c18017004e 0x87c422401f802a 0xb6c2f385f1057e))) (q (q (w 0x4c07987cd0bfa 0x5412b8507051a 0x5c3c1801f0f96 0x5200bc0150a0e) (w 0x4fc3e0401f95b2 0x4c00b80150a0e 0xf140e38448804f 0x252455c86828063)) (q (w 0x231c15486cb0f9a 0x57c018850700ca 0x9c00f85070f96 0x4ac00a8013002e) (w 0x153c02040158082 0xd440154015802a 0x7e01686bc802f 0x1e643b3855d1199))))) (q (q (q (q (w 0x5f2013c0150026 0xe0c24d402d81ba 0x10da01bc1911512 0xdc21084230706) (w 0x42ae8702806f 0x601f80150026 0x106a01fc09102d1 0x10e2a98041802a)) (q (w 0x6000854f0002 0x2304005806302b9 0x241c0bc803914be 0x8d427b832910b2) (w 0xd439b400b8002 0xb6c2978572806b 0x18740898b03004a 0x1042af8013119e))) (q (q (w 0x23bc02083130016 0xe600a804c8017 0x10600580010aba 0x10602080151189) (w 0x2e020855d0015 0x2c0a020c0150305 0xb64157840f0e96 0x183c012852b00e6)) (q (w 0x144009855f0c3a 0x9c000800b0082 0xcc00080410aba 0x132a020c0010082) (w 0x634526802d02aa 0xa42ae800b0002 0x2c7a005c00b002a 0xca45818a0b0772)))) (q (q (q (w 0xc4c30e84fb0c1e 0x2c00080390aba 0xcc3bd400b8082 0x1daa005c0150016) (w 0x2c47785070aba 0x994090400b802a 0x29340aa80fb0e52 0x5420a802d0026)) (q (w 0x9a009c15f0002 0x4e005801300aa 0x540058adf0829 0x153c021400b8026) (w 0x32c000400b8016 0xa52000c0150ed6 0x9aa000c0010016 0x2e000830f0872))) (q (q (w 0x1a3405885851231 0x2005c0010016 0x98c000401391aa 0x9e1728000802b) (w 0x2014c2ef0001 0x7e4000402d85da 0xe610080008067 0x2020c4030001)) (q (w 0x4940004043824e 0x15608c800080a7 0x202bc1230001 0x4340004059823e) (w 0x18e08d800080b7 0x2034c2e90001 0xb4400040738596 0x1ee178800080eb)))))) (q (q (q (q (q (w 0x203fc2c70001 0xdc4000408192c6 0x23e1a48000811b 0x204bc0fd0001) (w 0x40400040498092 0x27608e80008137 0x2050c9db0001 0x285400040a391ba)) (q (w 0x2be19c8000814f 0x2058c64b0001 0x4d400040b394fa 0x2de58c8000816b) (w 0x205dcaa90001 0x2ac400040c38cc6 0x32e1338000818f 0x2066c3cb0001))) (q (q (w 0x1d7c00040cf81ce 0x356101800081a3 0x2073c29b0001 0x96400040e988b2) (w 0x3ce08a800081d7 0x207ac1430001 0x2fc00040f7828e 0x3f60a08000817f)) (q (w 0x207fc3c90001 0xbcc0004101933e 0x4160a480008207 0x2085c4e70001) (w 0xf74000410d861e 0x4561e98000821f 0x2083c1070001 0x8c00041179362)))) (q (q (q (w 0x4600880008047 0x208cc1670001 0x11c000411b934a 0x19e0338000808f) (w 0x208ec9ff0001 0x1ac00040e181c2 0x47e1f5800080d7 0x2090c4650001)) (q (w 0x444000412395f6 0x4960b580008223 0x204ac0950001 0x5dc000412787f6) (w 0x60998000825b 0x233c03b852f0b3d 0x2bfc03bc1131606 0x13c407a807305a6))) (q (q (w 0x542099c31301e6 0xb8c03b41358236 0x2bfc58188cf0c1e 0x13c4099813500aa) (w 0x10418980f301ea 0x4ce081890680ef 0xc5c3b389970e0d 0x1e7a09fc6070b8e)) (q (w 0x1dc43878817025a 0xac09f864d0ba6 0x2444608133015a 0xb4c077805515fe) (w 0x542096c07300ea 0x1dc0968141802a 0x2bfc0b940778082 0x35203bc077025b))))) (q (q (q (q (w 0x49a09ac041026a 0x4dc38983171026 0x100400c839507ee 0x20405386330aea) (w 0xac169830b027e 0x238430740198082 0x10045818ae5119e 0x33403983cf0aea)) (q (w 0x1540298aff0032 0x3d4285813501de 0x8d40208387025a 0x1dc0f289130aa2) (w 0x1de08280d48033 0x6f401180e30539 0x1cc099830b014e 0x10c0298235015e))) (q (q (w 0x10446080e900ee 0x185a00cc0191602 0x23fc04d4035806a 0x1dc04b809a80ef) (w 0x3bc03080948103 0x352030c14b029e 0xc4c16e801b009e 0x10448384f701ee)) (q (w 0x13e18980808037 0x171432180010189 0x2b401581270b7a 0x2bfc20d801b009e) (w 0x7945728019117a 0x2102000c019009e 0x657f80010122 0x26c03b89030129)))) (q (q (q (w 0x414a80190626 0x407082f48003 0x41c04280948033 0x6402b801b8106) (w 0x1d542c740818002 0xaec53284fd042e 0x560818073002a 0x44c307840911c1)) (q (w 0x2bfc5728b03119e 0x6bc04280bf002a 0x6c02d806300ee 0x38401580410106) (w 0x5604080190002 0x57200cc0670881 0x19e0a280dd010a 0xd404280e30139))) (q (q (w 0x2b94033805900c6 0xa9200ac0150002 0x46c18981c51182 0x15c020801b01aa) (w 0x13c00d40018002 0x5402781e480cf 0x600a85530002 0x5605882cd0271)) (q (w 0x1b8c3be82e3062d 0x1262040c7670432 0x142c28682f5005e 0x427780f30872) (w 0x13c02081350626 0x5344cb80c8805f 0x17f44cc8098812f 0x1860a980610b7a))))))) (q (q (q (q (q (q (w 0x10e4286819b0939 0x2bfc02a84ef01e6 0x1d9a04cc0410122 0x18632f80610182) (w 0x1c0c38b8713003d 0x4fc319839500c2 0x26416e807305a6 0x10409a80ef15fe)) (q (w 0xbc00080ad0056 0x4a452e8124803f 0x2444608a65005a 0x7c03b82dd00e6) (w 0xbc09a8041046a 0x4bc0038086803f 0x1f4457c80f1022a 0x4d400a805502c2))) (q (q (w 0x10400f800f05ea 0x45457c8a64800f 0x5a200ac0410482 0xb403d8a65046e) (w 0x1840a0807280c3 0x4d403b801502c2 0x7c0208007005e 0x404c8134800f)) (q (w 0x1c0f2804f0626 0x1c02b8134800f 0x233c4438024802b 0x8c04e884f039a) (w 0x26c03181af010a 0x4041804d0036 0xbc00380e10056 0x274406a4015802a)))) (q (q (q (w 0x4c40ab8159010a 0x6e00a815f000e 0x26c0d7802302f9 0x6c02b805900c6) (w 0x56003801502be 0x2c4e889311365 0x3540678051010a 0x20c03381c5012a)) (q (w 0x244c277838703ca 0x10400a80070002 0x6e02b80768017 0x5400389130016) (w 0x48c1898902800f 0x1404a80d50196 0x2e02080070002 0x154c52b8b1104c1))) (q (q (w 0x6f40dc872902ca 0x10c2fd83230376 0x14580805500a6 0x2c07780070002) (w 0x1dc18982948003 0x600580070002 0xa54189801b0015 0x1dc2000c001000e)) (q (w 0xe0c21e40058666 0x2e264809c800f 0x299200ac95715d5 0x6e48384f701d6) (w 0x111a00fc08701f5 0xb4c18b87ab0a5e 0x19d2011c5bd0bfa 0x93c00280810cbe))))) (q (q (q (q (w 0x190c2e9802300e6 0x17042de85a10bfa 0x1f6c4b34005812e 0x1b74383868905c6) (w 0xac002871911ca 0x3944c480470ab6 0x24411a801b003e 0x154029804315fe)) (q (w 0x104460813501de 0x43c00d40058002 0x24452e800a8037 0x409a800500ee) (w 0x1c0c48287068017 0x19cc30385c7012e 0xb4039824f0bb2 0x11c2ad8a650056))) (q (q (w 0x4a457f8989046a 0x6c005811901ca 0x3bc00280770942 0x402088c1026a) (w 0x1457f803e800b 0x42ae80010256 0x1aa002c0010a9e 0x1400080e1046a)) (q (w 0x23bc000c0010256 0x9c051831e800b 0x216403f83248017 0x6e194890709ee) (w 0x35a00fca3b0001 0x53c28385bd0bfa 0x8c06980a88047 0x7c00280010242)))) (q (q (q (w 0x109429684c08047 0x28da012c4f7147a 0x14dc1d780250052 0x1e44fc806f0f96) (w 0x1409080010046 0x153c27b816f003e 0x141c0004023800a 0x8e01180258ed6)) (q (w 0xac365840f0075 0x428387cb0ab6 0x451d80050a9e 0xbe2a780048053) (w 0x7ec20782ab013d 0x88c2ad802b0d96 0x1e401783a70f96 0x40148023000a))) (q (q (w 0x157401280011476 0x9ea002c00111de 0x4e08b801300d2 0x58a011c8c70001) (w 0x57c01180130496 0x3bc11d4013800a 0xea443584010016 0x2bc41418045088a)) (q (w 0x9a418f8247056e 0x5b4125816300d2 0x4c01182410a9e 0x19420a80d302be) (w 0x141c09d400b800a 0x4005830d0027 0x2e00088ef000a 0x2c0400280130001)))))) (q (q (q (q (q (w 0x432002c01f0016 0x74044400b8356 0x572009c15902ae 0x7e000808913a2) (w 0x22400580db02b9 0x8e00280fd0002 0x66002815f0031 0xd2012c05b0881)) (q (w 0x3f400540298aba 0x199c09e400b800a 0x24c0f740358056 0x5740cf83810186) (w 0x42408e80b50426 0x48c05b874f01b2 0xa62a980010052 0x29201dc9150651))) (q (q (w 0xa600280290abe 0x2b0c03883a71069 0x156c3de84090ed6 0x141c477854f0f96) (w 0x23bc3e0855d0002 0xfe0008507118e 0xcc08882490701 0x4c4e8811d0882)) (q (w 0x401480a50016 0x55c0ac801d001e 0xa6002803f02be 0x3c00080190069) (w 0x1574014854f007e 0x14012800111de 0xa7c0004019807e 0xa603e8158804b)))) (q (q (q (w 0x1f2c1d3805f0511 0x199c28387c10ed6 0x23bc58080110a9e 0x640008025018e) (w 0x6bc2634011800a 0x15c03180590356 0x4404580008033 0x8c0c880a08023)) (q (w 0x157c00880050016 0x2240c881568047 0xfe2c180ab006b 0x1394020c92705e9) (w 0xb3c0ab89d100ea 0x1c1978191006e 0x294005803f0202 0x1400080110046))) (q (q (w 0xcc0e080ec806f 0xdc00f80750186 0x4005803f033a 0x1401180a50022) (w 0x297c01a815c803f 0x29400f812300ea 0x4400280010046 0x40598a90803f)) (q (w 0xec42a78014806b 0x1d4019803511de 0x40c8815713a2 0x3f400f80230022) (w 0xee42b14037800a 0xf343df803d0f96 0x153c32f8507118e 0xac008800111de))))) (q (q (q (q (w 0x1d2c3e5403f817a 0x23bc2a78537007a 0xfc4d08507118e 0x4c0ae810b05a6) (w 0x3f401580370112 0x8c00280010016 0x297c03a4023803e 0x6444ae81570246)) (q (w 0x1d201bc011000a 0x57201fc1230356 0x86c276804b01ce 0xe406880ff1366) (w 0xee002803b007e 0x2406c808902b9 0x7c01180370076 0x222004c0050002))) (q (q (w 0x2c07e800d0492 0xb403d808f0002 0x2400880050176 0x8e01c80e6803f) (w 0x47c00f8a4d007e 0x440028009031a 0x1e742cc87a88013 0x197c36387ab13e2)) (q (w 0xa60c88028803f 0x231c3e5803d12cd 0x161c169852d0a0e 0xac27b83cd0b1a) (w 0x4c017865f004a 0x4400480290006 0x259a016c001000a 0x1f2c01e83a70e02)))) (q (q (q (w 0x6340168507118e 0xa400180010026 0x197c012802b0022 0x2b7c0028009005e) (w 0x91400640038002 0x2c0468049004e 0x64c4988545003a 0x3e458080050022)) (q (w 0x2c04000800b0142 0x24c42a2801d0326 0x1e92004c011000a 0x1742a7850500da) (w 0x2400180110002 0x1d401980348017 0x74008895d13a2 0xc0af815702b2))) (q (q (w 0x102009c0050012 0x110c00384e5075a 0x25744e88075001e 0x2c05c80ab0022) (w 0x55c0ac801d006e 0x24002800302be 0x340888014800f 0x4c00383b10492)) (q (w 0x1d405c80330016 0x25744e8800f006e 0x55c0ac801d0022 0x14004800302be) (w 0x22401180fc800f 0x55c0ac801d0002 0xc0af8005000e 0xc2c03940038012)))))))) (q (q (q (w 0x6b40dd81ab037a 0xc031805b00b2 0x1640d7801b000a 0x1e002800300c6) (w 0x1400881910061 0x254c4d784828013 0x19dc00484630762 0xc02b805b000e)) (q (w 0xbc00280110322 0xbc0188010800f 0xe7c03f84ec8013 0x13dc1e6836f1236) (w 0x15c02c8009078a 0x4401780050006 0x2e00f80168013 0x1f2c3e688710f7d))) (q (q (w 0x2c28386eb0d4e 0x2456f805b00ae 0xc0008007005e 0x640014007800a) (w 0x84427400b800a 0xd64151848307ce 0x15c2ad81c901be 0x140c9800300b6)) (w 0x400582b90022 0x15c00380091602 0x4ac01780050006 0x111de))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h88 h95 h97 h103 h117 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523243 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1069 117),Z2223,Z3616⟩,⟨Z334,(R u82 Z1325 82),Z2377,Z3863⟩,⟨Z634,Z1546,(R u120 Z2794 120),Z3963⟩,⟨Z794,(R u98 Z1937 98),Z3220,Z4051⟩⟩,⟨⟨(R u65 Z127 65),(R u55 Z1145 55),Z2261,Z3680⟩,⟨(R u1 Z424 1),Z1395,Z2488,Z3901⟩,⟨Z659,(R u34 (R u1 Z1663 1) 34),(R u123 Z2941 123),Z3984⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,Z3333,Z4071⟩⟩,⟨⟨(R u1 Z212 1),(R u120 (R u88 Z1223 88) 120),(R Z2327 u125 125),Z3756⟩,⟨Z516,(R (R Z1470 u31 31) u61 61),(R u55 Z2607 55),(R Z3922 u76 76)⟩,⟨Z723,Z1763,Z3004,Z4013⟩,⟨(R u82 Z907 82),Z2089,Z3463,(R Z4105 u103 103)⟩⟩,⟨⟨Z300,Z1267,Z2351,Z3816⟩,⟨Z557,Z1514,(R u117 Z2732 117),Z3943⟩,⟨Z778,(R u98 Z1840 98),(R u123 Z3068 123),Z4032⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3559,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2229,Z3620⟩,⟨(R Z349 u103 103),(R u82 Z1332 82),(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨Z645,Z1550,(R (R u55 (R Z2829 u53 53) 55) u56 56),(R Z3969 u103 103)⟩,⟨Z805,(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4056⟩⟩,⟨⟨Z146,(R u88 Z1161 88),(R Z2273 u76 76),Z3706⟩,⟨(R u65 Z446 65),Z1401,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z666,(R u34 Z1719 34),(R u123 Z2953 123),Z3988⟩,⟨(R u82 (R u65 Z859 65) 82),Z2052,Z3372,Z4077⟩⟩,⟨⟨(R u65 Z232 65),(R u120 (R u88 Z1227 88) 120),Z2331,Z3762⟩,⟨Z524,(R Z1494 u95 95),(R u123 Z2635 123),(R Z3926 u76 76)⟩,⟨(R Z746 u47 47),(R (R Z1794 u97 97) u103 103),Z3015,Z4017⟩,⟨(R u82 Z914 82),(R Z2112 u97 97),Z3488,(R Z4111 u103 103)⟩⟩,⟨⟨Z307,Z1280,Z2358,Z3830⟩,⟨Z574,Z1529,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3947⟩,⟨Z782,(R Z1875 u53 53),(R (R Z3094 u59 59) u64 64),Z4036⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z2157 98),Z3574,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u88 (R u82 Z1103 82) 88),Z2235,Z3637⟩,⟨(R Z379 u24 24),(R (R Z1363 u31 31) u59 59),(R Z2461 u64 64),Z3879⟩,⟨Z650,(R (R Z1627 u24 24) u31 31),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3974⟩,⟨Z812,(R u55 Z1968 55),Z3317,Z4062⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u88 Z1211 88),(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨(R u65 Z452 65),Z1414,(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z700,(R u98 Z1737 98),Z2968,Z3996⟩,⟨(R u18 Z886 18),(R u120 Z2057 120),Z3413,Z4083⟩⟩,⟨⟨(R u65 Z239 65),Z1236,Z2337,Z3773⟩,⟨Z530,(R (R Z1499 u95 95) u125 125),Z2667,(R Z3931 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1812 34),(R u127 (R u123 Z3050 123) 127),(R Z4022 u103 103)⟩,⟨Z934,(R u34 Z2119 34),Z3496,Z4115⟩⟩,⟨⟨Z314,(R u18 Z1293 18),Z2365,Z3840⟩,⟨Z621,Z1534,Z2753,Z3952⟩,⟨Z786,Z1905,Z3111,Z4041⟩,⟨Z1023,Z2174,Z3589,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1119 82),Z2250,Z3651⟩,⟨(R u1 Z411 1),Z1381,(R (R Z2482 u111 111) u128 128),Z3897⟩,⟨Z654,(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z3980⟩,⟨Z823,(R Z1980 u47 47),Z3323,(R Z4067 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R u120 (R u88 Z1215 88) 120),Z2311,Z3737⟩,⟨Z491,(R Z1445 u76 76),Z2594,Z3917⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2992,Z4005⟩,⟨(R u82 Z901 82),Z2076,Z3445,Z4099⟩⟩,⟨⟨(R Z272 u2 2),Z1251,Z2344,Z3795⟩,⟨Z550,Z1503,(R u120 Z2680 120),(R Z3938 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),Z1824,(R u127 (R u123 Z3057 123) 127),Z4026⟩,⟨Z964,(R u34 Z2128 34),Z3510,Z4121⟩⟩,⟨⟨Z320,Z1311,Z2370,Z3858⟩,⟨Z628,Z1539,(R u120 (R u117 Z2782 117) 120),Z3959⟩,⟨Z790,(R u34 Z1922 34),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨(R u117 Z1058 117),(R (R Z2196 u47 47) u59 59),Z3596,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,Z2224,Z3617⟩,⟨Z340,(R u82 Z1328 82),Z2380,Z3864⟩,⟨Z637,Z1547,(R u63 (R u55 Z2823 55) 63),Z3964⟩,⟨Z795,(R u98 Z1942 98),Z3222,(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),(R u55 Z1148 55),Z2266,Z3683⟩,⟨(R u1 Z426 1),Z1397,(R Z2511 u53 53),Z3902⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),Z2947,Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),Z2018,Z3337,Z4072⟩⟩,⟨⟨(R u65 Z221 65),(R u120 (R u88 Z1224 88) 120),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),(R u123 Z2622 123),(R Z3923 u76 76)⟩,⟨Z724,Z1764,Z3010,Z4014⟩,⟨(R u82 Z909 82),Z2091,Z3464,(R Z4106 u103 103)⟩⟩,⟨⟨Z302,Z1268,Z2354,Z3817⟩,⟨Z558,Z1516,(R u117 Z2733 117),Z3944⟩,⟨Z779,Z1852,Z3071,Z4033⟩,⟨(R u18 Z984 18),(R u98 Z2151 98),Z3560,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1093 18),Z2230,Z3632⟩,⟨Z353,Z1337,(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨Z646,Z1552,(R u120 (R u88 Z2898 88) 120),Z3970⟩,⟨Z806,(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4057⟩⟩,⟨⟨Z147,Z1167,Z2276,Z3716⟩,⟨(R u65 Z447 65),Z1404,(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z669,(R u34 (R Z1729 u2 2) 34),(R Z2963 u125 125),(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u120 Z2054 120),Z3395,Z4078⟩⟩,⟨⟨(R u65 Z233 65),(R u120 (R u88 Z1228 88) 120),Z2332,Z3763⟩,⟨Z525,(R (R Z1495 u95 95) u125 125),(R Z2643 u119 119),(R (R Z3928 u76 76) u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),Z1799,Z3016,Z4018⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2114 u97 97),Z3489,(R Z4112 u103 103)⟩⟩,⟨⟨Z308,Z1285,Z2359,Z3833⟩,⟨Z588,Z1530,(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3949 u103 103)⟩,⟨Z783,(R u117 Z1886 117),(R (R Z3096 u59 59) u64 64),(R Z4038 u103 103)⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z2158 98),Z3575,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1107 82),Z2240,Z3639⟩,⟨Z388,(R (R Z1364 u31 31) u59 59),Z2472,Z3881⟩,⟨Z651,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2912,Z3975⟩,⟨Z813,(R u55 Z1970 55),Z3318,Z4063⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u120 (R u88 Z1212 88) 120),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z459,Z1433,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z701,(R u98 Z1739 98),Z2977,Z3998⟩,⟨(R u18 Z890 18),(R Z2059 u103 103),Z3424,Z4085⟩⟩,⟨⟨Z249,Z1242,Z2339,Z3774⟩,⟨Z531,Z1500,(R Z2670 u56 56),(R Z3933 u76 76)⟩,⟨Z752,(R u34 Z1813 34),(R u127 (R u123 Z3051 123) 127),Z4023⟩,⟨Z940,(R u34 Z2122 34),Z3498,Z4116⟩⟩,⟨⟨Z315,(R u18 Z1296 18),Z2367,Z3841⟩,⟨Z622,Z1535,Z2773,Z3954⟩,⟨Z787,(R u34 Z1906 34),Z3117,Z4042⟩,⟨(R Z1046 u53 53),(R (R Z2191 u47 47) u59 59),Z3591,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1120 82),Z2252,Z3656⟩,⟨(R u1 Z417 1),(R u123 Z1383 123),(R (R Z2484 u111 111) u128 128),Z3898⟩,⟨Z656,(R (R Z1632 u24 24) u64 64),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨(R Z824 u76 76),Z2011,Z3325,Z4068⟩⟩,⟨⟨(R u1 Z206 1),(R u88 Z1216 88),(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨(R (R Z509 u66 66) u76 76),Z1447,Z2598,(R Z3918 u76 76)⟩,⟨Z720,Z1751,Z2997,Z4006⟩,⟨(R u82 Z902 82),Z2080,Z3452,Z4101⟩⟩,⟨⟨Z275,Z1256,Z2345,Z3799⟩,⟨Z551,Z1504,(R u120 Z2690 120),(R Z3939 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1827 98),(R u127 (R u123 Z3061 123) 127),Z4027⟩,⟨Z966,(R u34 Z2131 34),Z3521,Z4122⟩⟩,⟨⟨Z328,(R u82 Z1316 82),Z2371,Z3859⟩,⟨Z630,Z1541,(R u120 (R u117 Z2783 117) 120),Z3960⟩,⟨Z791,(R u34 Z1923 34),(R (R Z3199 u61 61) u64 64),Z4048⟩,⟨Z1063,(R u123 Z2199 123),Z3613,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2226,Z3618⟩,⟨Z343,(R u82 Z1329 82),Z2435,Z3866⟩,⟨Z638,Z1548,(R u63 (R u55 Z2824 55) 63),Z3965⟩,⟨Z796,(R u98 Z1943 98),Z3223,Z4054⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1150 u24 24) u31 31),Z2270,Z3697⟩,⟨(R u65 Z434 65),Z1399,(R u117 Z2525 117),Z3903⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),Z2948,Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,Z3339,Z4073⟩⟩,⟨⟨(R u65 Z225 65),(R u88 Z1225 88),Z2329,Z3759⟩,⟨Z519,(R (R Z1473 u31 31) u61 61),(R u123 Z2628 123),(R Z3924 u76 76)⟩,⟨Z729,Z1769,Z3012,Z4015⟩,⟨(R u82 Z910 82),Z2097,Z3465,(R Z4107 u103 103)⟩⟩,⟨⟨Z304,Z1273,Z2356,Z3823⟩,⟨(R Z562 u76 76),Z1527,(R u117 Z2736 117),Z3945⟩,⟨Z780,Z1854,(R (R Z3092 u59 59) u64 64),Z4034⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),Z3564,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),Z2231,Z3633⟩,⟨(R Z377 u24 24),Z1341,(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨Z647,Z1606,(R u120 (R u88 Z2901 88) 120),Z3971⟩,⟨Z807,(R u55 Z1961 55),(R (R Z3227 u125 125) u128 128),Z4058⟩⟩,⟨⟨Z158,(R (R Z1181 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨(R u65 Z449 65),Z1412,(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z671,(R u98 Z1735 98),Z2965,(R Z3994 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,Z3399,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),(R u88 Z1229 88),Z2333,Z3764⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),Z2647,(R Z3929 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1800 34),(R u127 (R u123 Z3045 123) 127),Z4019⟩,⟨Z917,(R Z2115 u97 97),Z3491,(R Z4113 u103 103)⟩⟩,⟨⟨Z309,Z1286,Z2361,Z3835⟩,⟨Z590,Z1532,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3950⟩,⟨Z784,(R u117 Z1898 117),(R u123 Z3101 123),Z4039⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u98 Z2160 98),Z3578,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 (R u82 Z1113 82) 88),Z2242,Z3641⟩,⟨(R u88 Z395 88),(R (R Z1366 u31 31) u59 59),Z2476,(R Z3895 u76 76)⟩,⟨Z652,(R (R Z1629 u31 31) u64 64),Z2922,Z3978⟩,⟨Z818,(R u55 Z1974 55),Z3319,Z4064⟩⟩,⟨⟨Z194,(R u88 Z1213 88),Z2307,Z3733⟩,⟨Z471,(R Z1443 u76 76),(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z713,(R u98 Z1740 98),Z2978,Z3999⟩,⟨(R u18 Z894 18),Z2064,Z3434,Z4091⟩⟩,⟨⟨Z261,Z1247,Z2341,Z3793⟩,⟨Z532,Z1501,(R u120 Z2678 120),(R Z3934 u76 76)⟩,⟨(R Z772 u111 111),(R u34 Z1814 34),(R u127 (R u123 Z3055 123) 127),Z4024⟩,⟨Z960,(R u34 Z2125 34),Z3500,Z4117⟩⟩,⟨⟨Z317,(R u18 Z1299 18),Z2368,Z3849⟩,⟨Z624,Z1536,(R (R Z2776 u53 53) u56 56),Z3955⟩,⟨Z788,(R u34 Z1911 34),(R Z3123 u128 128),Z4043⟩,⟨Z1051,(R (R Z2193 u47 47) u59 59),Z3593,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1129,Z2254,Z3661⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R (R Z2485 u111 111) u128 128),Z3899⟩,⟨Z657,(R u88 Z1643 88),(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨(R Z825 u76 76),Z2013,Z3327,Z4069⟩⟩,⟨⟨(R u1 Z207 1),(R u120 (R u88 Z1217 88) 120),(R (R Z2325 u111 111) u125 125),Z3741⟩,⟨Z512,Z1464,(R u55 Z2600 55),(R Z3919 u76 76)⟩,⟨Z721,Z1753,Z2998,Z4011⟩,⟨(R u82 Z903 82),Z2083,Z3460,(R Z4103 u103 103)⟩⟩,⟨⟨Z277,Z1259,Z2348,Z3800⟩,⟨Z555,Z1506,(R u120 Z2691 120),Z3940⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),(R u127 (R u123 Z3062 123) 127),Z4028⟩,⟨Z967,(R u34 Z2135 34),Z3524,Z4123⟩⟩,⟨⟨Z331,(R u82 Z1319 82),Z2374,Z3860⟩,⟨Z632,Z1542,(R u117 Z2788 117),Z3961⟩,⟨Z792,(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64),Z4049⟩,⟨(R u117 Z1064 117),(R u123 Z2204 123),Z3614,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1082 18),Z2228,Z3619⟩,⟨(R Z348 u103 103),(R u82 Z1331 82),Z2450,Z3868⟩,⟨Z643,Z1549,(R u63 (R u55 Z2826 55) 63),Z3966⟩,⟨Z797,(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),Z4055⟩⟩,⟨⟨Z139,(R u88 Z1158 88),(R Z2271 u76 76),Z3703⟩,⟨(R u65 Z443 65),Z1400,(R Z2538 u97 97),(R Z3906 u103 103)⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),(R u123 Z2952 123),Z3987⟩,⟨(R u18 (R u1 Z840 1) 18),(R u120 Z2051 120),Z3341,Z4076⟩⟩,⟨⟨(R u65 Z231 65),(R u120 (R u88 Z1226 88) 120),Z2330,Z3760⟩,⟨Z522,Z1481,(R u123 Z2634 123),(R Z3925 u76 76)⟩,⟨Z735,(R (R Z1793 u97 97) u103 103),Z3013,Z4016⟩,⟨(R u82 Z912 82),Z2103,Z3467,(R Z4108 u103 103)⟩⟩,⟨⟨Z305,Z1274,Z2357,Z3824⟩,⟨Z571,Z1528,(R u117 Z2745 117),Z3946⟩,⟨Z781,Z1867,(R (R Z3093 u59 59) u64 64),Z4035⟩,⟨(R Z995 u24 24),(R u98 Z2154 98),Z3572,Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4167,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1095 18),Z2233,Z3635⟩,⟨(R Z378 u24 24),Z1344,(R (R Z2460 u47 47) u64 64),Z3876⟩,⟨Z648,Z1618,(R u120 (R u88 Z2904 88) 120),Z3972⟩,⟨Z811,(R u55 Z1964 55),(R Z3228 u125 125),Z4059⟩⟩,⟨⟨Z159,(R u88 Z1210 88),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨(R u65 Z450 65),Z1413,(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨Z695,(R u98 Z1736 98),Z2966,Z3995⟩,⟨(R u82 (R u65 Z866 65) 82),(R u120 Z2056 120),Z3412,Z4081⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2335,Z3765⟩,⟨Z529,(R (R Z1497 u95 95) u125 125),Z2656,(R Z3930 u76 76)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1811 34),(R u127 (R u123 Z3049 123) 127),Z4020⟩,⟨Z926,Z2117,Z3495,Z4114⟩⟩,⟨⟨Z310,Z1288,Z2363,Z3837⟩,⟨Z618,Z1533,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3951⟩,⟨Z785,(R (R Z1900 u97 97) u103 103),(R u123 Z3105 123),Z4040⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2170,Z3579,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u88 (R u82 Z1115 82) 88),Z2243,Z3642⟩,⟨Z401,(R (R Z1367 u31 31) u59 59),Z2479,Z3896⟩,⟨Z653,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R Z2933 u59 59) u61 61),Z3979⟩,⟨Z819,(R u55 Z1977 55),Z3321,Z4065⟩⟩,⟨⟨(R u1 Z200 1),(R u88 Z1214 88),Z2309,Z3735⟩,⟨(R Z484 u2 2),(R Z1444 u76 76),(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨Z718,(R u98 Z1742 98),Z2991,Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),Z2067,Z3439,Z4097⟩⟩,⟨⟨Z262,Z1248,Z2343,Z3794⟩,⟨Z536,Z1502,(R u120 Z2679 120),(R Z3937 u76 76)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1815 34),(R u127 (R u123 Z3056 123) 127),Z4025⟩,⟨Z962,(R u34 Z2126 34),Z3505,Z4118⟩⟩,⟨⟨Z318,(R u18 Z1303 18),Z2369,Z3854⟩,⟨Z626,Z1538,(R u120 (R u117 Z2781 117) 120),Z3958⟩,⟨Z789,(R u34 Z1916 34),Z3177,Z4044⟩,⟨(R u117 Z1053 117),(R (R Z2195 u47 47) u59 59),Z3595,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u55 Z1142 55),Z2257,Z3670⟩,⟨(R u1 Z421 1),Z1394,(R (R Z2486 u111 111) u128 128),Z3900⟩,⟨Z658,(R (R Z1655 u95 95) u128 128),(R u123 Z2940 123),Z3983⟩,⟨(R Z829 u76 76),Z2015,Z3328,Z4070⟩⟩,⟨⟨(R u1 Z211 1),(R u120 (R u88 Z1218 88) 120),(R (R Z2326 u111 111) u125 125),Z3745⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),(R u55 Z2601 55),(R Z3921 u76 76)⟩,⟨Z722,Z1754,Z3003,Z4012⟩,⟨(R u82 Z906 82),Z2086,Z3462,(R Z4104 u103 103)⟩⟩,⟨⟨(R Z296 u66 66),Z1262,Z2349,Z3813⟩,⟨Z556,Z1510,Z2697,Z3942⟩,⟨Z777,(R u98 Z1839 98),(R u127 (R u123 Z3063 123) 127),Z4031⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3536,Z4124⟩⟩,⟨⟨Z332,(R u82 Z1323 82),Z2375,Z3861⟩,⟨Z633,Z1545,(R u120 Z2793 120),Z3962⟩,⟨Z793,(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),Z4050⟩,⟨(R u117 Z1065 117),(R Z2218 u111 111),Z3615,Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
