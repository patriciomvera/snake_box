import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 136353804124246) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 16443187381) (lf 136903762043093) (lf 3326247)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 15101305041) (lf 3408225)) (node (lf 125356406571176) (lf 15638012041) (lf 129758144512170) (lf 113259361976336)) (node (lf 26941189349415) (lf 1728595) (lf 1693419988130136120) (lf 123156980039726))) (node (node (node (lf 1663131) (lf 133055940280416) (lf 1663131) (lf 1663131)) (lf 101167352037526) (lf 120410617757850) (lf 3522871)) (node (lf 33537319477275) (lf 3825606689) (lf 893029) (lf 3391851)) (node (lf 1384489) (lf 15772377291) (lf 9298240007367613317292) (lf 548888)) (node (lf 3288719405) (lf 133055538446547) (lf 1711436585662906428) (lf 15369420854))) (node (node (node (lf 1433743) (lf 136354877866086) (lf 1433743) (lf 1433743)) (lf 101717040857256) (lf 123709890977997) (lf 3195205)) (node (lf 87971266216078) (lf 1745101) (lf 127008828350631) (lf 3539315)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 134706483716275) (lf 102265050841116)) (node (lf 1080961228892078224) (lf 16443482325) (lf 2040033) (lf 16107651130))) (node (node (lf 15944596496403) (lf 103366643761306) (lf 9298167940976811278492) (lf 3342675)) (node (lf 15100813457) (lf 126458200129735) (lf 128108608430249) (lf 3441021)) (node (lf 15772115115) (lf 53331750412361) (lf 112434676543674628493180980) (lf 12482723875)) (node (lf 133053122248883) (lf 118211594469526) (lf 3211535) (lf 123159127523406)))) (node (node (node (node (lf 2617434119) (lf 15369715802) (lf 2617434119) (lf 2617434119)) (lf 31339772796967) (lf 1117015867454554312) (lf 3408175)) (node (lf 1270046982634954770) (lf 1135011022429913260) (lf 1013430876934635680) (lf 3539297)) (node (lf 30239724199943) (lf 58829979623499) (lf 129207784521898) (lf 9664503824)) (node (lf 11142112670088899674150) (lf 63228026216531) (lf 136905641238745) (lf 128654538260526))) (node (node (node (lf 11611119757) (lf 15436914790) (lf 11611119757) (lf 11611119757)) (lf 3825655849) (lf 68725987057755) (lf 3473723)) (node (lf 121508719730843) (lf 1441185969377509408) (lf 1941733) (lf 3539307)) (node (lf 3825606697) (lf 6241755211) (lf 16175145169) (lf 15033171992)) (node (lf 3288670225) (lf 6241853525) (lf 16980549821) (lf 133053121708086))) (node (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (lf 32439015923739) (lf 121510733455517) (lf 3162439)) (node (lf 10335993998) (lf 1630279) (lf 127558852591782) (lf 3252619)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 134156727763122) (lf 119857237147676)) (node (lf 63225878454323) (lf 48934106587159) (lf 3187075) (lf 13825065027))) (node (node (lf 1237015) (lf 4094124085) (lf 6510338135) (lf 3473751)) (node (lf 417827) (lf 7047028807) (lf 1925227) (lf 3408255)) (node (lf 4094009387) (lf 132505178595533) (lf 136905641320629) (lf 15033172003)) (node (lf 4094074931) (lf 66526963769431) (lf 3244315) (lf 16107814990)))) (node (node (node (node (lf 1171597) (lf 133055537627226) (lf 1171597) (lf 1171597)) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3244337)) (node (lf 12550643867) (lf 516143) (lf 106994141352965631956762658) (lf 3408231)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 13429720636300764741676) (lf 133050571571216)) (node (lf 97318524477583) (lf 102158438020455122562727954) (lf 1121530463204868280) (lf 138550143057966))) (node (node (node (lf 43431850270727) (lf 16241279077) (lf 43431850270727) (lf 43431850270727)) (lf 66524279136281) (lf 68725718605853) (lf 3375425)) (node (lf 6936696433977169445004) (lf 680003) (lf 57731273482279) (lf 3342701)) (node (lf 11879653543) (lf 5436448781) (lf 1085497268139327664) (lf 15704342552)) (node (lf 97318524493969) (lf 7852433429) (lf 139104664395965) (lf 113262180548666))) (node (node (node (lf 7674638247921714299016) (lf 16913399932) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11584834533905444192282) (lf 123709890928797) (lf 3359055)) (node (lf 2214830097) (lf 47834057990151) (lf 66527500754985) (lf 3449251)) (node (lf 102816082665643) (lf 114912858300615) (lf 68727597867123) (lf 126454307012636)) (node (lf 63225610002451) (lf 12617996333166656798742) (lf 3293443) (lf 15435874371))) (node (node (lf 47832447000599) (lf 68723570860085) (lf 6376054863) (lf 3391835)) (node (lf 434221) (lf 7047028745) (lf 1630362445917470794) (lf 3539327)) (node (lf 7315365933) (lf 114912858284177) (lf 9298262528114529304756) (lf 16643981347)) (node (lf 7852204085) (lf 66526963769429) (lf 3522845) (lf 119861129461846)))) (node (node (node (node (lf 1269903) (lf 15369764960) (lf 1269903) (lf 1269903)) (lf 101717107859607) (lf 121510733439131) (lf 3408183)) (node (lf 1794203) (lf 4228325409) (lf 133056343867619) (lf 3211625)) (node (lf 127005875364007) (lf 14698520779) (lf 132507057873069) (lf 286744)) (node (lf 96768768688270) (lf 133605361377491) (lf 68727329235005) (lf 117659958689846))) (node (node (node (lf 1187983) (lf 16912449637) (lf 1187983) (lf 1187983)) (lf 8120639529) (lf 53332555702301) (lf 3506497)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3391859)) (node (lf 15637815465) (lf 15906480331) (lf 1666395641519816754) (lf 16912449560)) (node (lf 132503030800529) (lf 14295916693) (lf 2072825) (lf 12483076154))) (node (node (lf 5570224147) (lf 102816351084699) (lf 139103053652125) (lf 3490127)) (node (lf 6509830169) (lf 127008023060679) (lf 132506789404873) (lf 3219847)) (node (lf 129205167038635) (lf 114363102445710) (lf 68727329415221) (lf 136349911810076)) (node (lf 133602945179827) (lf 118211661586583) (lf 3482023) (lf 16643981379))) (node (node (lf 14362787991) (lf 4094009373) (lf 12986944728738600517664) (lf 3539291)) (node (lf 1876137) (lf 13490512009) (lf 130307900334283) (lf 95667175669776)) (node (lf 12685025453) (lf 123709085556881) (lf 66528306077753) (lf 11677491246)) (node (lf 12685058227) (lf 53332287234073) (lf 3260709) (lf 126458199326806))))) (node (node (node (node (node (lf 1543626759) (lf 138552827412566) (lf 1543626759) (lf 1543626759)) (lf 12685058197) (lf 123709622509769) (lf 3162411)) (node (lf 1269787) (lf 103916399599773) (lf 15101304993) (lf 3440993)) (node (lf 1368103) (lf 1663051) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 26941189349391) (lf 50033618231379) (lf 1693419987324829752) (lf 11677769774))) (node (node (node (lf 1663147) (lf 136354475212896) (lf 1663147) (lf 1663147)) (lf 100617260679318) (lf 1810525) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 1441185969646010416) (lf 958565) (lf 3441003)) (node (lf 3288670247) (lf 1053962173398221003) (lf 16175177937) (lf 13825064984)) (node (lf 3288719401) (lf 1744981) (lf 1711436585126035516) (lf 126456051843126))) (node (node (node (lf 1695887) (lf 138553901154406) (lf 1695887) (lf 1695887)) (lf 136351858458792) (lf 139103322218715) (lf 3227973)) (node (lf 10738679958) (lf 1876173) (lf 127558852821190) (lf 3277173)) (node (lf 1400875) (lf 1695823) (lf 133605898215603) (lf 10469531676)) (node (lf 1466419) (lf 14832803989) (lf 1974497) (lf 133053390143546))) (node (node (lf 29139004497941) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3359063)) (node (lf 123156108116112) (lf 1646665) (lf 8855486620552901755048) (lf 3506557)) (node (lf 1053944579064430763) (lf 53331750412305) (lf 112434676557187076642734132) (lf 13825064995)) (node (lf 133053390684339) (lf 1777753) (lf 3277077) (lf 15369617486)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 31339772796951) (lf 1794139) (lf 3457327)) (node (lf 1286299) (lf 1135011022027194524) (lf 1859683) (lf 3162467)) (node (lf 56628540203047) (lf 58829979639883) (lf 1941613) (lf 126453501706256)) (node (lf 11142112670088899674126) (lf 50033618214931) (lf 136905641107641) (lf 16107552814))) (node (node (node (lf 13758603405) (lf 15705350250) (lf 13758603405) (lf 13758603405)) (lf 3825655833) (lf 53332555816989) (lf 3506491)) (node (lf 103914654638221) (lf 1441184869865881632) (lf 2007269) (lf 3178861)) (node (lf 7046832169) (lf 7315497035) (lf 16175145137) (lf 827416)) (node (lf 11215841098488869093392) (lf 7852466261) (lf 16980484317) (lf 136351656640566))) (node (node (node (lf 44532435656719) (lf 138554169589866) (lf 44532435656719) (lf 44532435656719)) (lf 11584834534455804051498) (lf 139103053766861) (lf 3342663)) (node (lf 1318945) (lf 47834058006599) (lf 127008761233574) (lf 3375481)) (node (lf 58827831894059) (lf 12322848423588720623630) (lf 1099011914909499570) (lf 123155772080156)) (node (lf 63225475784723) (lf 12617996333166656897094) (lf 3195139) (lf 14362001475))) (node (node (lf 30238247673875) (lf 4094124077) (lf 6510338127) (lf 3490135)) (node (lf 811043) (lf 5973352521) (lf 59930565173323) (lf 3441023)) (node (lf 4094042157) (lf 114912858316945) (lf 139104664576213) (lf 15435874339)) (node (lf 7852171315) (lf 53332287348761) (lf 3375389) (lf 133054732320846)))) (node (node (node (node (lf 1269901) (lf 136354072559706) (lf 1269901) (lf 1269901)) (lf 11437260579116744491030) (lf 12765570287955624935450) (lf 3162419)) (node (lf 14698127515) (lf 4228341807) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 100617059377319) (lf 129206509478091) (lf 13429788191944442740780) (lf 136349106503696)) (node (lf 96218744414351) (lf 120410953392339) (lf 2072701) (lf 102266795671606))) (node (node (node (lf 43433863553039) (lf 16242221170) (lf 43433863553039) (lf 43433863553039)) (lf 3825639449) (lf 68725987057749) (lf 3408193)) (node (lf 8117288054694580748428) (lf 811075) (lf 1612345848116297798) (lf 3285391)) (node (lf 12416524455) (lf 7315628109) (lf 1990771) (lf 1966104)) (node (lf 132503030849705) (lf 14564368595) (lf 1139544861982818492) (lf 117660227125306))) (node (node (node (lf 5570207763) (lf 136355683172466) (lf 5570207763) (lf 5570207763)) (lf 103916399648939) (lf 123709890863261) (lf 3408207)) (node (lf 6509830173) (lf 56630687883271) (lf 13282128667113555558440) (lf 3506553)) (node (lf 11745468587) (lf 114912858267791) (lf 66528306159701) (lf 128653330300956)) (node (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3326211) (lf 15704342595))) (node (node (lf 47832446984211) (lf 68723570860061) (lf 1843297) (lf 3440987)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1630362445917470762) (lf 9663873040)) (node (lf 11879686315) (lf 132506252353743) (lf 9298276040562678857908) (lf 16912449571)) (node (lf 4094074901) (lf 53332287332377) (lf 3178789) (lf 123159664394326)))) (node (node (node (node (lf 1400975) (lf 126458870415456) (lf 1400975) (lf 1400975)) (lf 100617327796375) (lf 120960977617098) (lf 3424567)) (node (lf 14698373275) (lf 4094107697) (lf 133056612303075) (lf 3309929)) (node (lf 100067236446375) (lf 129207314800843) (lf 139104127639725) (lf 11677319192)) (node (lf 96768768655502) (lf 119861130461395) (lf 68726792364093) (lf 119858981978166))) (node (node (node (lf 11745239183) (lf 16913309820) (lf 11745239183) (lf 11745239183)) (lf 8120639513) (lf 68725987057693) (lf 3522881)) (node (lf 10805797015) (lf 1679561) (lf 128108608643271) (lf 3424627)) (node (lf 12416524425) (lf 14832771277) (lf 1666395641519685682) (lf 10469269532)) (node (lf 1080961229026328744) (lf 14832836821) (lf 2072817) (lf 15369453626))) (node (node (lf 3422773267) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3539279)) (node (lf 6509830161) (lf 127008023109831) (lf 132506789404841) (lf 3375485)) (node (lf 12550791339) (lf 113813011087502) (lf 68727597867093) (lf 138548935098396)) (node (lf 133603213615283) (lf 118761685926086) (lf 3514795) (lf 16912449603))) (node (node (lf 31338296188951) (lf 8389107757) (lf 12986944728738600452128) (lf 3244381)) (node (lf 1482925) (lf 14564335817) (lf 130307900137643) (lf 100065222246416)) (node (lf 15906250925) (lf 123709085524113) (lf 66528305946681) (lf 113261375242286)) (node (lf 12148170901) (lf 66526963769369) (lf 3309861) (lf 128657222615126))))) (node (node (node (node (node (lf 2617368583) (lf 123159932829786) (lf 2617368583) (lf 2617368583)) (lf 16443220149) (lf 136904298930391) (lf 3244331)) (node (lf 50029725442067) (lf 139100906021037) (lf 15101272225) (lf 3490145)) (node (lf 30239724216359) (lf 50033081294923) (lf 129758144315562) (lf 119856431841296)) (node (lf 26941189316623) (lf 63227757764691) (lf 16712114393) (lf 15369355310))) (node (node (node (lf 909820593553129612) (lf 138553498501216) (lf 909820593553129612) (lf 909820593553129612)) (lf 1515577) (lf 53332555817045) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 1441185969646010400) (lf 1876195) (lf 3457387)) (node (lf 3825541159) (lf 1679437) (lf 16175177905) (lf 14362001432)) (node (lf 3288719377) (lf 6241820755) (lf 16980549869) (lf 128655075131446))) (node (node (node (lf 13892968591) (lf 16108044394) (lf 13892968591) (lf 13892968591)) (lf 1531963) (lf 123709890977949) (lf 3293509)) (node (lf 10738679950) (lf 1876181) (lf 127558852821158) (lf 3309941)) (node (lf 32438747504683) (lf 44535523139655) (lf 134156727894226) (lf 113260167282716)) (node (lf 32439284441139) (lf 16443416725) (lf 138555110064352) (lf 136351925076026))) (node (node (lf 10182981059645284720658) (lf 102816283967642) (lf 9298167940976408625308) (lf 3408215)) (node (lf 319523) (lf 5436416071) (lf 9150634525732254580904) (lf 3359103)) (node (lf 1417261) (lf 53331750363153) (lf 139104933028083) (lf 14362001443)) (node (lf 1482805) (lf 53332287348821) (lf 3375385) (lf 126457662455886)))) (node (node (node (node (lf 13422952585) (lf 128657491050586) (lf 13422952585) (lf 13422952585)) (lf 11437260579666835947558) (lf 51133398212635) (lf 3506479)) (node (lf 12550643867) (lf 516155) (lf 63229100089443) (lf 3309923)) (node (lf 56628003266567) (lf 12175328513094859710530) (lf 68726792478797) (lf 128652524994576)) (node (lf 11142112670088899641358) (lf 63227757748243) (lf 16712016057) (lf 133052584837166))) (node (node (node (lf 918828892453732493) (lf 1966181) (lf 918828892453732493) (lf 918828892453732493)) (lf 8120639543) (lf 68725718605909) (lf 3522875)) (node (lf 121506840682637) (lf 581699) (lf 1892455) (lf 3244397)) (node (lf 7046897705) (lf 6241787981) (lf 132506789224625) (lf 1875992)) (node (lf 97318524526737) (lf 5973385237) (lf 16980484285) (lf 138550679928886))) (node (node (node (lf 114909770817677) (lf 16242311282) (lf 114909770817677) (lf 114909770817677)) (lf 11584834534455804051482) (lf 121510733389981) (lf 3244363)) (node (lf 2214830105) (lf 56630687899719) (lf 1908841) (lf 3408249)) (node (lf 10994520702001000833058) (lf 12322848423588720590862) (lf 133605831098546) (lf 10469810204)) (node (lf 32439284424723) (lf 103366625961301253300994070) (lf 3227907) (lf 14630469699))) (node (node (lf 47830433718291) (lf 4094124061) (lf 6376087639) (lf 3539287)) (node (lf 368681) (lf 7047094345) (lf 59930565173291) (lf 3473791)) (node (lf 3288702989) (lf 123709085573321) (lf 139104664576181) (lf 1966115)) (node (lf 4094107701) (lf 48934106505241) (lf 3391773) (lf 136353267253326)))) (node (node (node (node (lf 1400973) (lf 138553095848026) (lf 1400973) (lf 1400973)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3277107)) (node (lf 120409073885339) (lf 4228309039) (lf 133606435250403) (lf 3457383)) (node (lf 127005338443943) (lf 13893214411) (lf 139104396091627) (lf 138548129792016)) (node (lf 792729753094504590) (lf 133605092925651) (lf 68727329366109) (lf 12214362166))) (node (node (node (lf 43433863536647) (lf 16643981413) (lf 43433863536647) (lf 43433863536647)) (lf 8120639541) (lf 53332555767837) (lf 3440961)) (node (lf 8117414157133615939732) (lf 630857) (lf 1612345848116297766) (lf 3482023)) (node (lf 15637749927) (lf 14027432139) (lf 64329148424243) (lf 16241279000)) (node (lf 132503030849681) (lf 14832804051) (lf 778303) (lf 119859250413626))) (node (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 103916399648923) (lf 139103322218653) (lf 3440975)) (node (lf 2214797329) (lf 98531217785703672605851654) (lf 13282196222757233557544) (lf 3539321)) (node (lf 129204361732267) (lf 114363102478534) (lf 66528306159669) (lf 16107405340)) (node (lf 92487031319405306755432466) (lf 119311441748119) (lf 3350935) (lf 1966147))) (node (node (lf 47832446984199) (lf 4094074909) (lf 53332555735073) (lf 3473755)) (node (lf 1417385) (lf 14564270279) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 12684992683) (lf 123709085573265) (lf 2039929) (lf 100067235512366)) (node (lf 7852236853) (lf 66526426865689) (lf 3195173) (lf 14362124374)))) (node (node (node (node (lf 1663119) (lf 128657893703776) (lf 1663119) (lf 1663119)) (lf 101167352135846) (lf 120960977617050) (lf 3473719)) (node (lf 14698373275) (lf 4094107681) (lf 827491) (lf 3342697)) (node (lf 126455515512999) (lf 14698537163) (lf 8855504637150434525356) (lf 12214255640)) (node (lf 96218677297294) (lf 133055269994707) (lf 1711436585663037532) (lf 123157516910646))) (node (node (node (lf 13892722831) (lf 16108011622) (lf 13892722831) (lf 13892722831)) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 10805797007) (lf 1745097) (lf 128108608643239) (lf 3473779)) (node (lf 15637881001) (lf 15906513101) (lf 1666395090623021106) (lf 95667980976156)) (node (lf 1080961229026328720) (lf 16443449557) (lf 2072801) (lf 126456320278586))) (node (node (lf 5570256915) (lf 103366643826858) (lf 8265136760400524181660) (lf 3162451)) (node (lf 10805813393) (lf 117661570236615) (lf 136904835915977) (lf 3391869)) (node (lf 129205167055019) (lf 1712209) (lf 68727597867061) (lf 11677319203)) (node (lf 133603213631667) (lf 118761685926038) (lf 3547567) (lf 117661569302606))) (node (node (lf 48932092846101) (lf 8389107741) (lf 12986944728738332016672) (lf 3318163)) (node (lf 1876141) (lf 15638077641) (lf 129207851638955) (lf 102264245534736)) (node (lf 15906349229) (lf 8855378520966094717072) (lf 1693419988130267224) (lf 117659421818926)) (node (lf 16443154611) (lf 66526426767385) (lf 3326245) (lf 16107880534))))) (node (node (node (node (node (lf 4764852231) (lf 14630559834) (lf 4764852231) (lf 4764852231)) (lf 1499191) (lf 136903762043081) (lf 3359023)) (node (lf 50031738724379) (lf 139100906021021) (lf 15101206689) (lf 3514795)) (node (lf 56628003282983) (lf 58829174317131) (lf 1062978719843958954) (lf 123154966773776)) (node (lf 25841409253391) (lf 63227623530515) (lf 16712114361) (lf 126455514972206))) (node (node (node (lf 11611021453) (lf 15435874405) (lf 11611021453) (lf 11611021453)) (lf 3825655861) (lf 53332555817037) (lf 3440955)) (node (lf 121506840682651) (lf 1441185969645944864) (lf 1908965) (lf 3506539)) (node (lf 7046766631) (lf 5436448843) (lf 132507057660081) (lf 14630469656)) (node (lf 3288702993) (lf 7852433491) (lf 16980549853) (lf 16107618358))) (node (node (node (lf 13892968591) (lf 133056611369066) (lf 13892968591) (lf 13892968591)) (lf 33539064487979) (lf 139103053766869) (lf 3342661)) (node (lf 10738647182) (lf 125358554317000) (lf 1044962122311188646) (lf 3342709)) (node (lf 58827026571307) (lf 44535523106831) (lf 134156727894194) (lf 117658213859356)) (node (lf 63225610018867) (lf 1761367) (lf 3162371) (lf 138550948364346))) (node (node (lf 14228553877) (lf 1548349) (lf 6510338139) (lf 3424599)) (node (lf 352291) (lf 5973286983) (lf 9150666052578913616040) (lf 3383707)) (node (lf 3288703019) (lf 123709085573325) (lf 136905641320661) (lf 14630469667)) (node (lf 3825639475) (lf 53332287348809) (lf 3522841) (lf 128656685744206)))) (node (node (node (node (lf 13423149193) (lf 16107913306) (lf 13423149193) (lf 13423149193)) (lf 11437260579666835947542) (lf 12765570287955625001034) (lf 3522863)) (node (lf 14698127515) (lf 516151) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 12175328519691929477186) (lf 68726792478765) (lf 16107307024)) (node (lf 11142112669538808283150) (lf 102157552558725185994768402) (lf 16711884985) (lf 136351119769646))) (node (node (node (lf 1171471) (lf 1966309) (lf 1171471) (lf 1171471)) (lf 66524279136297) (lf 68725718605901) (lf 3350935)) (node (lf 121508719763613) (lf 614467) (lf 57731273482311) (lf 3309933)) (node (lf 7046766601) (lf 7315529805) (lf 16174948529) (lf 15435874328)) (node (lf 132503030849709) (lf 7852499029) (lf 16980353213) (lf 12482797626))) (node (node (node (lf 114910844690577) (lf 16644964472) (lf 114910844690577) (lf 114910844690577)) (lf 11584834534455803985946) (lf 139103053766813) (lf 3342667)) (node (lf 53328528777241) (lf 56630687948871) (lf 66527500755017) (lf 3424633)) (node (lf 10994736874783114616866) (lf 12322848423038629232654) (lf 2007157) (lf 15369207836)) (node (lf 63225878470707) (lf 12617996333166656897046) (lf 3285391) (lf 15033172035))) (node (node (lf 47830433718279) (lf 8389107771) (lf 6376087631) (lf 3359067)) (node (lf 434217) (lf 7047159881) (lf 58830516477995) (lf 3506559)) (node (lf 7315267629) (lf 132505178595529) (lf 134706483601589) (lf 16241279011)) (node (lf 3825639445) (lf 66526426882073) (lf 3490077) (lf 138552290541646)))) (node (node (node (node (lf 1663117) (lf 15033213024) (lf 1663117) (lf 1663117)) (lf 101717107957911) (lf 121510733439179) (lf 3359031)) (node (lf 1532059) (lf 4228358201) (lf 128658297356515) (lf 3506535)) (node (lf 127005875314855) (lf 129207314784459) (lf 132507057873101) (lf 10469212184)) (node (lf 96768768688294) (lf 133605361361107) (lf 68727329366077) (lf 113261912113206))) (node (node (node (lf 1216014781417381894) (lf 16644874360) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3825541145) (lf 68725987057741) (lf 3473729)) (node (lf 8117414157133615939724) (lf 696393) (lf 1612345848116068390) (lf 3359091)) (node (lf 12416589993) (lf 14832738507) (lf 1666395641519816786) (lf 16643981336)) (node (lf 132503030833297) (lf 16443416787) (lf 25636356158) (lf 123157785346106))) (node (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 103916399583387) (lf 139103053717661) (lf 3457359)) (node (lf 53328528744465) (lf 118211393167559) (lf 136905372803303) (lf 3187075)) (node (lf 12550774955) (lf 114363102478478) (lf 68727329415253) (lf 133051376877596)) (node (lf 102816619602099) (lf 119311441649815) (lf 3449251) (lf 16241279043))) (node (node (lf 14429905047) (lf 8389107765) (lf 12986944728738600517712) (lf 3490139)) (node (lf 1482921) (lf 15638012103) (lf 1630361895557480490) (lf 9663963152)) (node (lf 15906218155) (lf 132505178595473) (lf 66528306077785) (lf 102266258800686)) (node (lf 12416622771) (lf 66526963769417) (lf 3227941) (lf 15369683030)))) (node (node (node (node (lf 1400987) (lf 16107962464) (lf 1400987) (lf 1400987)) (lf 101167352135830) (lf 120960977551514) (lf 3506487)) (node (lf 1286173) (lf 4094042145) (lf 860261) (lf 3359083)) (node (lf 126456052383911) (lf 15772278987) (lf 9298226494919463764140) (lf 12482723864)) (node (lf 1450033) (lf 133055538430163) (lf 1711436585663037500) (lf 12214640694))) (node (node (node (lf 113811198713999) (lf 133056342933606) (lf 113811198713999) (lf 113811198713999)) (lf 136901614297257) (lf 123709890978005) (lf 3178821)) (node (lf 10805764239) (lf 1876169) (lf 128108608413863) (lf 3506547)) (node (lf 15637749897) (lf 15906611405) (lf 134706483716307) (lf 100066027552796)) (node (lf 1080961229026295952) (lf 14564368533) (lf 2040049) (lf 128655343566906))) (node (node (lf 5570453523) (lf 103366643826842) (lf 9298167940976811344028) (lf 3293523)) (node (lf 15100813469) (lf 126457663258823) (lf 136904835915945) (lf 3416479)) (node (lf 15772016811) (lf 53331750412365) (lf 112434528969722038816768052) (lf 12214255651)) (node (lf 102266796671155) (lf 118761685827734) (lf 3383707) (lf 119860592590926))) (node (node (lf 84628054252200188107210772) (lf 103916399665309) (lf 15101305049) (lf 3375457)) (node (lf 1876149) (lf 15638143177) (lf 129758144512202) (lf 9664225296)) (node (lf 1433647) (lf 8855446076609772716176) (lf 1693419988130267192) (lf 119858445107246)) (node (lf 12685090997) (lf 123709622509781) (lf 3162407) (lf 133055269191766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cca42cc39907b5 0xbec163485b8476 0x217e1ae835690bb 0x21861ad82f306ad) (w 0x18c2431c3fb0e5d 0xfec39948658dce 0x18ea433c84f103e 0x218c40d463b8bba)) (q (w 0x1b4436748639082 0x130a435c63510d3 0x16ec40f486d892a 0x21c6373860690df) (w 0x21ce148828f0ee9 0x1b3c43ac6d10d05 0x160443cc47d10ef 0x21f637785b690f7))) (q (q (w 0x177c43fc6e50b6d 0x1b2a441c6cb1103 0x8ec2c048858dce 0x2226373867e910f) (w 0x16dc33f86e70dc9 0x188a446c47d1117 0x176434a46238dce 0x87a448c4b9111f)) (q (w 0x219430348938266 0x221644286168c0f 0x106a44ac3fb0e49 0x89410f48978636) (w 0x226e09a84e69133 0x217244ec3990835 0x227e1ac885d866a 0xb1a450c2910319)))) (q (q (q (w 0xb1a1b8c36b06e2 0xa3443f48a3862a 0x2184170487f8bbe 0x5740ce48a586b6) (w 0x22a61f78728914f 0x1d52455c1dd04b9 0x1602456c80f0856 0xb241ad48839106)) (q (w 0x22c61368754915f 0x1e4a459c5bb0f81 0x1fc245ac28d051e 0x201245bc46708d2) (w 0x22de45b87f308da 0x87244fc89f06b5 0x22e608b84c9027a 0x1dda45dc14b0315))) (q (q (w 0x202a45ec291051a 0x31a45fc7f105b6 0x1b5c30948c181c2 0x74e07981d30be6) (w 0x832309c0770191 0x12fc27248c3845a 0x9bc15144e585ee 0x231e1008572918b)) (q (w 0xbcc16f8369058d 0x232e0fb81de9193 0x2172466c6230c61 0x464262485d8766) (w 0x23462dd8824919f 0x234e36e86df0d01 0x1dd246ac0470189 0x177c36d48d78082))))) (q (q (q (q (w 0x236614682a68bbf 0x18e446dc6870d09 0x195a46fc47b11bb 0x1a1c32c48e18d6a) (w 0x186a306c60d0cb3 0x1b7c319461b8bae 0x1b9c33748e38dba 0x18aa472c67f0cdf)) (q (w 0x1b7c31245db8bb6 0x176e2ed867691cf 0xa9a474c66f0db5 0x1acc2fc48eb91be) (w 0x19603280f30bc6 0x17f415c85d50c8d 0x23b616d83548bc7 0x1f7a477c6eb0b6d))) (q (q (w 0x1f7a478c77f008e 0x176430548f38086 0x18de31b818d11eb 0x1fca47bc0430fc1) (w 0x1e0247cc46b08e2 0xb1a47dc77d08d2 0x119c40448fd86ce 0x119c40a48ff9032)) (q (w 0x1b9c30b4901904a 0x21ae43585809207 0x844482c9030c61 0x24263688666920f) (w 0x1b2c485c6e70cc5 0x182c35a86ec921b 0x243e0c6860b8b6e 0x1952307c5dd0c1d)))) (q (q (q (w 0x8b440049119212 0x46411149138f32 0x112e22582c6922b 0x1b7248bc90b0cfd) (w 0x8b441149198dbe 0x31248ec79d1237 0x248604b891f8086 0x1852491c0470331)) (q (w 0x7562fc81d50b9e 0xae22e7c7f70201 0x20ec08046158c7e 0x3cc2ea85fc924b) (w 0xae40f786470bab 0x249e18e841e8bfb 0x151a494c0410189 0x24b6252892b8956))) (q (q (w 0x24be21083d906b5 0x24c612f801f04b9 0x314499c01b04c9 0x21c433f4935812e) (w 0x24e646e82a6926f 0x1eca49dc09b0191 0x1e0249ec7b708d2 0x1043bd493f82b6)) (q (w 0x10406449418086 0x14124a2c0971287 0x11c064494782ba 0x252e23587229293) (w 0xa9a4a6c4950a01 0x110c20e494f8c6e 0x254e373865092a3 0x1b7c33849558cfe)))))) (q (q (q (q (q (w 0xd624acc66512af 0x741aa495b85ae 0xc7420d495d86b2 0x258608c84c892bf) (w 0x8c4b1c1190339 0xd641ab82e112cb 0xe244054967808a 0x9b43ad4969907e)) (q (w 0x2194372496b84de 0x9f4432c5b7054e 0x25be0ad819c92db 0x25c639e827d0f21) (w 0x15124b9c48d1039 0x6624bac4a50956 0x25e6022897782b6 0x1e3a377c6870ddd))) (q (q (w 0x20124bdc77d07d2 0x25f63a588250862 0x25fe0ba817d0a09 0x2606254833d0a41) (w 0x260e15e82c106fd 0x1a7a4c2c5510b01 0x52c127469f8dce 0x694154498784e6)) (q (w 0x69431b82a89313 0xe0421046378b6a 0x1aee36886ba9317 0x1b024c6c6e70d6d) (w 0x18dc38246c18bba 0x1f7c478803d0216 0x23c6017846b08ce 0xa924c7c0af0515)))) (q (q (q (w 0x26462d088e391c6 0x42c31b499384fa 0x26561c982c68c6f 0x160a2efc5df0d6d) (w 0x175c37046b78d96 0x147a2ebc6cf0b42 0x7fc12f451f8952 0x2464366499783ee)) (q (w 0x266e31882a49333 0x267615288cd0499 0x20124cfc0d90e49 0x171a4d0c7e108de) (w 0x42f989a38dae 0x269e0a389a581e6 0x1bf24d4c4cd0afd 0x16024d5c7b1007a))) (q (q (w 0x1b7c35c49ad87f6 0x26c60a5818e935f 0x1a424d9c23b0e51 0x14f425c86b90dbe) (w 0x62c30382a68d73 0x17242e380008c0f 0x172647386908b8f 0x160a348c5510a75)) (q (w 0x1822442c211110a 0x1c92304c6250dbe 0xed423249b58476 0x8ac1168736936f) (w 0x2336466824e9373 0x8b43ba49bb854a 0x208423587ea937b 0x1e742358796937f))))) (q (q (q (q (w 0x208c23587ec9383 0x1fbc23588249387 0x271e04d841c938b 0x2684233846b0fbd) (w 0x272608582109343 0x9424e5c36f058d 0x63a4e6c5b5039e 0x177431649cf8216)) (q (w 0x18b611889ac8bbb 0x12e24d6c0690191 0x129424c49d18216 0x274e31186da8933) (w 0x1eda2ecc5d90c39 0x27560e181cf04ca 0x275e00f80210a11 0x14224ecc50b0a01))) (q (q (w 0x277600d89db803a 0x277e3f084690fb9 0x278647c88b70636 0x160a4f1c22d0551) (w 0x145428049e590ee 0x16d4136899c93cf 0x1ca24f4c1cf133b 0x111c22549eb8456)) (q (w 0x112e04c8420888f 0x273a4efc8f913bd 0x241410749cf8b6a 0x1a924f7c2a513db) (w 0x5e40cc49f18d6a 0x4c40cc49f382ea 0x17662ec869493eb 0x172625c85c91399)))) (q (q (q (w 0x1a8234ac1cf0499 0x123427b46a18dbe 0x27de2ee824a939b 0x27024fcc03d01c5) (w 0x11ac3db49fb8086 0x119c47949fd8f62 0x23ce4d0834311ee 0x27fe3da84670f6d)) (q (w 0x280640d84671015 0x280e40d846b0fc9 0x270c48d82311295 0x197636b865c9237) (w 0x15443f7494b8c7e 0x281e18d8420940b 0x1e2c504c1a50e1d 0xb5c1ff82c69417))) (q (q (w 0xb7a506c3e107ba 0x283e1f083dd05ea 0x1a4a508c3990841 0x224c08e4a138da2) (w 0x285616d835a9127 0xd5a50bc441083d 0x11041634a198032 0x2876220841a9437)) (q (w 0x287e0cc801f0189 0xd5a510c3bb058d 0x1b0429e4a23808e 0x1b06109848d0c42) (w 0x1072512c2d706a9 0x3ec0e04a27866e 0x217642e83de9453 0x28ae1ff8403058d))))))) (q (q (q (q (q (q (w 0x286a516c0f50485 0xfbc2c04a2f887e 0x6f2519c5511463 0x9920dec1bf01ea) (w 0x120c06241bf8386 0x28de0108356946b 0x57c0ce4a39946a 0x23f61b688fc9477)) (q (w 0x47251ec04706b5 0x224c1114a3f8266 0x44d1863e9483 0x7344d249a38572) (w 0x8142b94a43838a 0xe40624a458b62 0x29262458546948f 0x992525c1dd0445))) (q (q (w 0x178c0794a4d83ba 0x1dec238877c8bc7 0x1ff423887e8949f 0x1df4236877e94a3) (w 0x1ff4236880e94a7 0xe407080c494ab 0x16c4102828a94af 0x125e252849694b3)) (q (w 0x296e3f3846b1039 0x29763bd846b0f01 0x118249cc93908f1 0x31a22fc45f0582) (w 0xe641ee44618086 0x29861e0854494bf 0xaa2531c397083a 0x3ca532c20f120a)))) (q (q (q (w 0x66450541d583aa 0x289c2104a67833e 0x29a60ee854c944f 0x220a535c4c10931) (w 0x222c23c4a6d8aa2 0x29c64ab86e894df 0x10a4539c5b7081e 0xc144d14a7588ce)) (q (w 0xbf417984c8860b 0x29e6010841a94ef 0x9f41524a7b883a 0x21ae43582a494fb) (w 0x14f253fc09b04bd 0x15f2540c4f70492 0x130c2a284cd0a9e 0x4ec17c800e9507))) (q (q (w 0xf4448b847c85f3 0xe2c1c189a2950b 0x1a9435a8674950f 0xc2c352c4f7081e) (w 0x7f4102825c9513 0x20942dc88229517 0x2a3e16d83e0951b 0x672548c4290825)) (q (w 0x16f414549f593ea 0x28660108a189527 0x2a5620888e508f1 0xc342e9862f0c9d) (w 0xf41ac430d8002 0x2a660ee8546952f 0xf406e808d0189 0x2a7604780c49537))))) (q (q (q (q (w 0x159c080851909cd 0x25541a44a9f8ade 0x99c1304aa188fa 0x1e2c28a87909547) (w 0x199c43a8478954b 0x2a9e2158a6e90eb 0x1312554c1611499 0x11f2555c11709b6)) (q (w 0xfec23c4aad86c2 0x2a962148aa4955f 0x1bbc3354ab194de 0x2ace1e886ef8b6e) (w 0x29ba55ac6e90b6d 0xa1c39e4ab78876 0x2ae6214842b0f22 0x1c6a55dc42914dd))) (q (q (w 0x1b7c3744abd87f6 0x2b062db8abf8dba 0x191c15c4ac38b3a 0xf4403d871a8c8f) (w 0x1a04332858108f2 0x167436e86df0d9a 0x153c2b587910852 0x2a96552847880f7)) (q (w 0x1c6a562c0d90e35 0x148c3c54ac787de 0x2b2e2e1878a9593 0x1dc1ee4acd8f02) (w 0x10c5648356959f 0x2b4612085909593 0x185a569c62d0e35 0x10c06446179112)))) (q (q (q (w 0x2b5e021835a95ab 0x1dda56cc6ed0b6d 0x3645584adb84de 0x1dc38d846f10e6) (w 0xf6c1f18a2b0f02 0x2b76160878507c2 0x1e2a56fc0cb0185 0x222423b4ae18b7e)) (q (w 0xfac38d48898dca 0x2b96343866a95c7 0x30c18280831521 0x1a4039807506c2) (w 0x19dc34283d108ee 0x2ac434380cb0cd6 0x1de43ba887310fa 0x10a423787830eba))) (q (q (w 0xb3c3c585150f22 0x16dc55f85a28cd7 0x7743bb88bd04de 0x14543c884290cd6) (w 0x1ec1d185490f16 0x19ae285846f059e 0x2b343c7877d12f6 0x1dec16f8add15c2)) (q (w 0x2ac63c3877f1592 0x16dc12885dd0de1 0x274e4e985a284a3 0xb7a558c44b1561) (w 0x1dea55fc3db063e 0x1e3c3358ac9863e 0x2b3427c85450ace 0x1e3c563877f0f0e)))))) (q (q (q (q (q (w 0x1df427c85450ace 0x15141de8abf0642 0x29f2335cab109f2 0x312558c6890c76) (w 0x18f43104ac78196 0x16dc10786f10c43 0x2b9e038823115bb 0x1df2574c0d914dd)) (q (w 0xa642db4aeb95c6 0x1ba4340858108f2 0x167436e86df0d9a 0x159c3c7854f0852) (w 0x168a14cc56b0f22 0x11e434286870dc6 0x2bb6139824c8d03 0x131408b8ad30ee9))) (q (q (w 0x1e2c28c810109b6 0x167436e86df0d9a 0x2b4e28587850852 0x2a7c262821b0235) (w 0x170c2904aef892a 0x2b4c3c08aef01ea 0x153c3c282c107ba 0x1e3c2a683bd0ade)) (q (w 0x15142b587910ace 0xb72569c66b092a 0x2a7c28484c3063e 0x2a7e24a80f502ee) (w 0x170c3c0897b00f5 0x40426d84c30592 0x1df45298a9f0a42 0xb04285877f15a6)))) (q (q (q (w 0x159c3c7856f0f0a 0x19ac24a85450ad6 0x1ec53c8a6280f7 0x19ac24a85450782) (w 0x19ae16f83da80f7 0xd52529c03d0df1 0x145c3c54a7985c2 0x1e1403d8a9f858e)) (q (w 0x2b4e08e821c80f7 0x2bbe10e80f70239 0x1cf2472c8e508f5 0x99c04180a1016a) (w 0x168c20880a18196 0x19fc36d8673154a 0x198c33386e70da2 0x29e43bd82cf0796))) (q (q (w 0x1df42df897b0a46 0x10a41ca83b9076a 0x145428b8791058e 0xe0428587850f16) (w 0x1e04233878700f6 0x2a960ee88bc816b 0x25ec1e582cf1591 0x19c436f86650b7e)) (q (w 0x14543c88429081e 0xb1c1ca877d0f16 0x119c05a83030672 0x1e1c03d83810f0a) (w 0xe5c54f40b58f02 0x1ec05a877f0f0a 0x2a7e11d871a816b 0xae434586d70c7d))))) (q (q (q (q (w 0x2d656580b48c7f 0x2b263418909079d 0x137c578c1170989 0x15a40ec854695e7) (w 0x190e32182b895eb 0x132a57bc2dd0985 0x2ad244dc4c31136 0x93c312c6250dbe)) (q (w 0x2bee102825e95f3 0x142457ec01b06ad 0x2c0624a8aff863e 0x76416e811b0995) (w 0x125457b84db0202 0x2c0c2918b009607 0xb1c1ca83b70a8e 0x1e143c585190a2e))) (q (q (w 0x1ee05a849500f6 0x2d61ae830314f1 0x87a580c26f0495 0xc4c53c458b8b16) (w 0x104a581c2c711fa 0x2c1618280c30106 0x138a50ec3171439 0x26c45e4b07826a)) (q (w 0x15a40ec85489613 0xf4448b84769617 0x2c3e32282b8961b 0x15142a681fd0ae5) (w 0x231c57785729623 0x21cc45e81dd0a92 0x2c56204866a9627 0x135258bc5bd0f01)))) (q (q (q (w 0x2c6625984b9024e 0x1412529c0db14a5 0x1ec189836915fa 0x2bf63c58785058e) (w 0x2c12444c8890b6d 0xe2c1c180690012 0xf2c1e884b906c2 0x19c4333869308ee)) (q (w 0x1b9c36f86d10cfe 0x1b9437486eb0196 0x1d743bc85b714de 0x2c4c16784670f06) (w 0x1dec58a877d12f6 0x1e1c3c0842915fa 0x164c5708b110916 0x19c63c585c30f0a))) (q (q (w 0x19c4374c5bb0f21 0x255423d46718f16 0xe0c18249558696 0xf2c26780090716) (w 0x198c25984b90692 0x1a1c37386970ca2 0x11dc58686850cfe 0x7c5134383859e)) (q (w 0xb1c18b807b0a0a 0x1946338877f0f0a 0xe44331c94b0571 0x19de34386768ce3) (w 0x10824a5caa510e5 0x9443bb4aa5813a 0x50c041825984b2 0x2bf60e185050842)))))))) (q (q (q (q (q (q (q (w 0x19aa582c0cb08f5 0x293e52e8a4f07fe 0x2aea558cab108f1 0x2c4e4a5871b01b2) (w 0x2b84565878112f6 0x16ec3c54b158a92 0x2c5458ec7911637 0x2c7e01184fe962b)) (q (w 0x1b342be4b218a02 0x1b7429886df099a 0x5c408085a10372 0x19f4357851102ca) (w 0xd8c15c86f90c8a 0xe0c1ae836106be 0x1dec590848b0f16 0x1e143c1875d0ef2))) (q (q (w 0x1682322c42909d2 0x1b8423c8a910142 0x28621486830ce6 0x1b443678a9f0b01) (w 0x28405a84768ce7 0x191433984290d06 0x2b2c3c0897b0532 0x15ac1e283c10f22)) (q (w 0x1ec58a854f0ade 0x2b843c786510746 0x93205ac77d0f0e 0x1dc43942998c4a) (w 0x18ac4a58b008adf 0xfec23b86850d0e 0x1ddc1ab835d0e36 0x14140a181610036)))) (q (q (q (w 0x1e3c03d866b157e 0x70c565878115c2 0xf8c58946258a92 0x1e0421485490c4a) (w 0xd5a312c0b51596 0x11e4181835d14a6 0x1b4434180a108ee 0x2af454f85810d9e)) (q (w 0xef41e283c10cd6 0x1e0421486250a9e 0x2b843c786511596 0x19c2050cb1d016a) (w 0xd2402c84cf06be 0x195c1e883cb0966 0x1b4435a86670d26 0x16dc16786eb0dda))) (q (q (w 0x1de457e8303016b 0x1dfc1d185330f06 0x189618d8afc878b 0x25ec4a583c50ef6) (w 0x15242458acb0f02 0x1e3c328807b0a8a 0x2843bf878715c2 0x1de405a43c58efa)) (q (w 0x19441d185330f06 0x1e1c1818ae10f1e 0x2d6050877f1612 0x14040e1814304b1) (w 0x2c2405a848b0a9a 0x1dec565878112f6 0x106c20e88970106 0x194403d83c50782))))) (q (q (q (q (w 0x1df4050877f15c2 0x96644b866a816b 0xa921e2c3ff087e 0x1cf4318809515b6) (w 0x29bc372843b0dce 0x1c6c11d80d90b6e 0x19ac1f183bb083a 0x252c312894b0f22)) (q (w 0x1ec2a4878b0b76 0xf143c08ae10f1e 0x1944050877f016a 0xef41e08258878b) (w 0x2843bf80b5078a 0xc6c22540a18ca2 0x2b2c3c084670efe 0x28632880a1149e))) (q (q (w 0x2d62db8a710821 0x10fc44b4259810e 0x253424a8b1e878b 0x28603d80a10c4b) (w 0x21aa322c2db07b5 0xb241a646518476 0x15c625585708caf 0x231a272c4a709c9)) (q (w 0x12ac2b946678956 0x1476254851c8ae7 0x139a271c4a709c5 0x12a429044e7894e) (w 0x19c61e08a448a43 0x134a0a7c0e7029d 0x128c2b044d3893e 0xc3e157830e8ac3)))) (q (q (q (w 0x158a26ac49f09a9 0x128c2af45638946 0x144e25085128abf 0xe42288c4a10a21) (w 0xac41c743918562 0x536073814c871f 0x43a088c0e50221 0xab416a410f81ca)) (q (w 0x1246075849085ab 0x124a247c0eb091d 0x10451d449381d6 0x1a1614688c48ce7) (w 0x74a349c28f1185 0x10c51c41d381d2 0xc36157830c8d6b 0x2a12366c0e7134d))) (q (q (w 0xabc18246cf88d2 0x1b462358aa0860b 0x2a1a36ec4671575 0x11a458646e18562) (w 0x1b9e2338a948dcb 0x21c1c3e90705 0x174c00045d18ba2 0x172e2e580008ba7)) (q (w 0x3ca000c5cd0001 0x17d407945cd8be6 0x17d62fb80f28be7 0x3ca2fbc5f901e5) (w 0x190415c40f38bf6 0x16de37885b68573 0x17ba2f6c6df0bd9 0x18f42f345ef8d0e)))))) (q (q (q (q (q (w 0x17c631e85f08bcf 0x19222fcc6d70d15 0x1b5c2ff45fb8dae 0x180e36b86028bff) (w 0x17ca2e5c6d90b95 0x1b6415c45f38db2 0x636480008573 0x190a2fac6c90be9)) (q (w 0x1acc2fb463d8d92 0x190633e865e8bef 0x2c3a2e8c67d0ba1 0x18bc30046438cfa) (w 0x174e31785d28c03 0x123a248c2b30921 0xacc249448f8566 0x124624e84908927))) (q (q (w 0x124a247c49d091d 0x129424d4493893a 0x139609a84e48937 0x261a317c4ab0ce1) (w 0x11c41c142938526 0x7ee0fd80668707 0x2bb2324c9570ca5 0x9b41524653810e)) (q (w 0x19c61858a728cbf 0x178a33ec2eb0bc5 0x18c2343c4cf09a2 0x24441a7468b9102) (w 0x1b261da8a608d67 0x1b5e2a383b70a99 0x31236cc9590829 0x23412f46df8106)))) (q (q (q (w 0x1bb613d85d48dd7 0x1bc616882cb1345 0x22c06280110165 0x231634582a89187) (w 0x19a463c48b0a99 0x2ce05980b70406 0x74a101c3810a91 0x1a406049878472)) (q (w 0x70c1c088c6934f 0x28e60e18a48918f 0x168244cc1c31131 0x19242074a3b9232) (w 0x291631d82a48c93 0xa92474c8e90821 0x23a42d04a498d16 0xd3a474c273010e))) (q (q (w 0x14d42084a4f91c2 0x1482329c5a10ca6 0x29862848a5382ee 0x1c41e74a7189fe) (w 0x175e2eb858094e7 0x2a162a8843104fa 0xb44543c2cb0609 0x144432186ae9523)) (q (w 0x134a54ac1710d5f 0x107a2f9c5f30d32 0x10c44744a9f8636 0x2a8603480c691d3) (w 0x106a55dc5510f21 0xc6c5384abf8606 0x2b6e1c083dc94e3 0x194a576c26f10c9))))) (q (q (q (q (w 0x402329c431010e 0x4b42694afd8f0a 0x2c26441857d1603 0x2c3622b8459058d) (w 0xa92358c5d50d61 0x2b1423e4b0f81b2 0x2c561c083da9627 0xf6a58fc40f0592)) (q (w 0x1ab42884b23873e 0xb6426c84c28a23 0x2c9e55e878e964b 0x2c92594c2d90985) (w 0x19043464b25892a 0x2cb65628a6e9657 0x12545884b2f964e 0x2cce24a84fe9663))) (q (q (w 0x2cd62c181f10ac1 0x15ae2b583950a89 0x2c7259acb350af9 0x151a58ecb2f0852) (w 0x29ec3bf456d8ada 0x24241e583810846 0xd22597c2cf11de 0x174a59bc32d0652)) (q (w 0x2cba59cc34d0006 0x2cbe4bd877d163a 0x3bc09685611105 0x1a643628b3509a6) (w 0x23bc43482b90c86 0xf4402c839081df 0x23c0604b358796 0xe4459c86609677)))) (q (q (q (w 0x1661e583d100b2 0x12543c48abf09e1 0x23bc43483811506 0x1e343bf8ab50d42) (w 0x136443646618592 0x13c43c4407b80f6 0x2cd4164834500f6 0x1854346865d0922)) (q (w 0x1de43c183610c86 0x1ee3c6850b0f0e 0x314541c01d083d 0x11f4065808f157f) (w 0x190a03dc77f00f6 0x9ec23e80f306c2 0x167c11c8235053a 0x1cf403d855114da))) (q (q (w 0x1e4421d84370866 0x1de43c1850b0b76 0x108c58e878f0eba 0x2424597897b0efa) (w 0x2ad448c86a111de 0x16203dc87d11b6 0x107202cc3610596 0x2c2259cc381011e)) (q (w 0x2bf2584c8ef10d2 0x87c26d816503b2 0x8944de853101e6 0xa9c152819f0252) (w 0x1a4584855d0b32 0xd7423a8b39079e 0x18ec211875d0f06 0x1e1c47789090b6e))))))) (q (q (q (q (q (q (w 0x2cea4dec43b0e7a 0x2ce603480cb005e 0xd2c181808f083d 0x165433083cf1672) (w 0x1cf44de847d1612 0x197421d8491166a 0x185407786990d1a 0x108c3c182b90c86)) (q (w 0x1dfc3c688db0f0e 0x242443e865900b2 0x1663bc875d11de 0x16602c84370dd1) (w 0x3be15c86991611 0x11f41e88b390699 0x1cf407783610596 0x1e4421d84370aa2))) (q (q (w 0x1de43c180590b76 0x1df458e877f0f1e 0x23bc4848b2f12f6 0x1ec43e88db0cb2) (w 0x16421986e880b3 0x1ee190841e80b3 0x2c042c046618126 0xae615c86990afa)) (q (w 0x10f631e867b0879 0x70c105821f0ee9 0x82e11280690a76 0xe3a02cc0590f15) (w 0xe3e29c853700be 0x19ee28b831709fd 0x154407783611625 0x21f446d87790f06)))) (q (q (q (w 0xe6453d40ef895a 0x1e3c077878d0d33 0x2c743bf80590846 0xa9a077c433086e) (w 0x3cc13d859f02de 0x1d743c18475046a 0xc3e187834888eb 0x11d41c784af091a)) (q (w 0x190c30a864d0cba 0x15f426884cf0c7a 0x1de43c18a6d0aa2 0x21a435d85b70c76) (w 0x196455a891911de 0x11d6219843710fa 0x1e1a257c4230d31 0xf1c3c780ef08ea))) (q (q (w 0x1dfc02c84af0f1a 0x2af43c586e9163a 0x82c1e740598f1e 0x82e2ea869c81df) (w 0x2cb223ac2d907b5 0x234c23c405980b2 0x11e2374c5a10c9b 0xe3a469c2a511ba)) (q (w 0x2af402c49bd8cc6 0xbdc26240598f1e 0x16c412f4b018996 0x2b2423c4b098a92) (w 0x9840fc81e09593 0x83a58ec2651627 0x8c1304b2d8386 0x2ce60488260965f))))) (q (q (q (q (w 0x18c41544b3b82c2 0x2cfe56085a0967b 0x16602c85c30f01 0xf2a5a0c26f0b3d) (w 0xe041e54b43859e 0x2d1e2bd85a0968b 0x1e2a559c2cf1565 0xb64591405980b2)) (q (w 0xe7453d4b23857a 0x2d2e0ee821c9693 0x11362268449058d 0x13fc284833f14a5) (w 0x17d4302814e94a7 0x1816445847a829f 0xc0c29b859509e1 0x23c20e841f0702))) (q (q (w 0x13125a6c43b0e7a 0x7dc0f14b4f8236 0x195a5a8c2230442 0x195e06483df005e) (w 0xb1a5a9c51709fd 0x2ca2203c4070802 0x9bc1524b2989ba 0x2d5e13788d896ab)) (q (w 0x5362e686030299 0x180e47786bb0a6d 0x141a2b8c2050ae1 0x9bc49c4b598606) (w 0x2d0e1c48b4296b7 0x162c2a34b5d8dde 0xcfc19c841a8b17 0x2d8619d82c696bf)))) (q (q (q (w 0x97a5b1c0670171 0x76c2a44b6583ba 0x2b8402c4b678ad2 0x2da631f849280b3) (w 0x2b4a5b5c39b0a89 0x12545944ad383ba 0x124c2fc85cc9653 0x194e139865296db)) (q (w 0x2dbe01e80dd0189 0x3125b8c2db0985 0xad416a4b73807a 0x1542e9830d0c96) (w 0xf2c20784110016 0xe0422542b5879e 0xc361aa82c90796 0x29ca225c1230bc5))) (q (q (w 0x741ac464b87d6 0xb6c5bac8ed14e7 0x2de61ae860496ef 0xf3c1e5800b05a9) (w 0xad61c482b485ab 0x236c5628abd08f1 0x2d4a55ec78110fa 0x286420f4b538626)) (q (w 0x10c4574b7b8636 0xc6c44b83810796 0x2df648583ca915f 0x16825bfc31d11d9) (w 0x21dc23c4b818aa2 0x2e0e15e845c90ef 0x157a0f3c1e703a5 0x28822afc6430d8a)))))) (q (q (q (q (q (w 0x133426446c5866e 0x7d41d5855e970b 0x2e2618f8356970f 0x2e1e2d18b870b39) (w 0x272a5c5c31306a9 0xdbc51249cb86d2 0x2b86570878e944b 0x1e1416383950141)) (q (w 0x2e3601080c48143 0x142c2984b8f86b6 0x257616b895c9723 0xad255ecabd15c1) (w 0x11e433f890b0cde 0x2b861f4847c856b 0x21e25c9c4d716e1 0x22ba43cc57d06ba))) (q (q (w 0x1e0423e867f1216 0x2af42118b7b06ba 0x25ea457c0590ef6 0xe4c3be88af0b7e) (w 0x225c1b4836f058e 0x1dfc211878516f6 0x1dec3c08abd0852 0x154443c436980b2)) (q (w 0x2e4c266878f16ee 0xbb4331487996e2 0x1e3c2a8857d071e 0x1b2c4d7847d0b7e) (w 0x12344408ab50cfe 0x1de43c188790f0e 0x2af421484370866 0x1df43c487910f02)))) (q (q (q (w 0x2c9a331c0590ef6 0xfdc4de48799726 0x26bc2df878f0aa2 0x21e43c3848d156a) (w 0x1de43c1877d0cc6 0x2af421484370866 0x1e4402c877b0f02 0xbb415c46638f12)) (q (w 0x19fc365847d0afa 0x3bc1c0895e8573 0xc7418640ef8b02 0x236c186c47d06ba) (w 0x1dfc21180ef0da6 0x242c02c877b0852 0x12b42a882b9131a 0x1e0455e8433086e))) (q (q (w 0x16fc3c787830ef2 0x1e441b4849b0cc6 0x27ba077c78d0f16 0xdbc4ad42b9839e) (w 0x1e2c1c982c70086 0x107c188841d0f0a 0x108c21d873d011e 0x10a43bf80590ef6)) (q (w 0xc463c08abd0f22 0x2ad435089af1699 0x107c18d8789091a 0x108c21d873d011e) (w 0x1e0455e84290efe 0x3ba1b4c0590ef6 0xc441b4878715d6 0x12bc3c087910f1a))))) (q (q (q (q (w 0x2af43c884290efe 0x2b9418640ef8f02 0x1df4440887d0cfe 0x1dfc02c877b01de) (w 0x2af43c087910852 0x1e04077877d15c6 0x3be1d9839e80b3 0x226a02ccb1b00b1)) (q (w 0x1afa186c4c305fe 0x9b4127431195ca 0x12be098811a86d3 0xf3a331c33d058d) (w 0x2b1402c46d38712 0xe241e540598f02 0x166565805890f3 0xf4a44bc55110d5))) (q (q (w 0x93a457c40f12b2 0xfbc3c745db8bb6 0x1a0621d868092b3 0x175a4adc43b0dd1) (w 0x21c208495f8aa2 0x2af61f5877c937b 0x1482562c4951135 0x16962d2857301f6)) (q (w 0x1c72571c04f01c5 0x108c5374aeb81b2 0x22d4553879a964f 0x22c04b80990e7e) (w 0x7e40988100954f 0x9940ce819913e6 0x21cc45a815b04c2 0x1cfc21d87ac8263)))) (q (q (q (w 0x1bec3d380dd0b76 0x4c43cb888d06c6 0x107c00e831d018a 0x2d3655387a10846) (w 0x2a9c3d0813114dd 0xa445374b7b969a 0x2d365a68b7b11ae 0x1e8414888d70261)) (q (w 0x235e2dd87a68263 0x1e6c09886dd0f5a 0x322098caa7169a 0x264497c31d125e) (w 0x119c234879b0f32 0x27ee23989fb1382 0x2a9e28285250331 0x14125a6c42916b5))) (q (q (w 0x27ec0984b5b82be 0x27ee0ad82608263 0xeb40f7805300c9 0x1044094816d00fa) (w 0xa9446c80a50146 0x19fc31d85f10cde 0x1c72032c26d0d12 0x16fc03ec7ab07f6)) (q (w 0x17f2098c1310f4e 0x4a40b68331075a 0x1eb2052c0a50146 0x170c3d3416d8b76) (w 0x23621d6c79d0663 0x2ac22fec26d0d16 0x10ec49c4ab18876 0x8ec3d5493984fa))))))))) (q (q (q (q (q (q (q (q (w 0x2e4e0ae826496f7 0x237e21488df16ad 0x1422098caeb0261 0x4c41d64aeb892a) (w 0xeb634586848263 0x29ba5cac16104c9 0x16c0e94b9787f6 0xfec11d88d283a7)) (q (w 0x8d413b82a491a7 0xa940f885a09733 0x68c2e641f184ee 0x23345ab4b9b8342) (w 0x11441634b9d84de 0x8cc1524b9f88a6 0x68c0794ba184d2 0x7e41324ba38342))) (q (q (w 0x4025d3c261174b 0x154429b4ba98f42 0x6460c884ae9757 0x1512257c42b0dcd) (w 0x9825d6c3bd0766 0x6d40cc4baf850e 0x2eb624a8bac9763 0xe6a5d9c1af0331)) (q (w 0x14bc0cc4bb58766 0x27d408f819c976f 0x286a5ddc15f1773 0x6d40cd4a1b8776) (w 0x2efe06f80c4977b 0x11c1ac4bc1811a 0x2f1648586b69787 0x2d0a5e3c3630da1)))) (q (q (q (w 0x2d0a359c2cf0d66 0x298236cc3890db2 0x151a530cb33092a 0x13d25e4c1db0ad2) (w 0x4540cb4bcb860e 0xa4e0438292822b 0x10725e6c1030339 0xeec20e4bcf888e)) (q (w 0x1b2c4434bd1858e 0xcf457f4887931a 0x13340818884867b 0x12e2442c4c30996) (w 0x14b40cc45d98bb2 0xbd45138bd095ff 0x23625e8c3e107ba 0x2644d048cd919a))) (q (q (w 0x1d2c13989c497a7 0x268440c844d088e 0x16d411589ee97ab 0x2f5e0fc828a93df) (w 0x21bc4e24bd982f2 0x32c03489ef04de 0x1ca403b89c1018a 0x277c0208bd30192)) (q (w 0x8ac137899097b7 0x153c2d38423138a 0x20841cc8549083a 0x16d45ed81c3039e) (w 0x1dc4e080c50196 0x2f4c06487291342 0x27ba5edc9df0082 0x9941338bdd8386))))) (q (q (q (q (w 0x1edc49f8bdf84c2 0x32c4e0872917b6 0x324062806900ee 0x1040bf89df17a6) (w 0x70c49f826497b7 0x1a4065817f13de 0x1edc04d80c90e52 0x86c1324be18082)) (q (w 0x24fc5f2c19d17c7 0x26c0648be10262 0x2f863db804102fe 0x24fc3948bdd04c9) (w 0x1a405d80770f3a 0x3225eec0cb02fe 0x22dc5ee8be7812e 0x2f763db804117c2))) (q (q (w 0x9825f0cbe70f6d 0x5fc5f080bb127e 0x299249fc7b70082 0x99c49f4a658456) (w 0x241c154493f97ba 0x1edc04b80c497bb 0x24fe020893f17c3 0x108420f83b516c1)) (q (w 0x28f45118b6185e6 0x206418e809917d3 0x7f40ef4beb97b6 0x6625f6c54d0a8a) (w 0x2864571c01f15c6 0x1045ed80c9018e 0x2fc600f819c97df 0x104064808b17dd)))) (q (q (q (w 0x217642e835897df 0x70c0e7854d1041 0xaa43188903041e 0xb6c1ec84970456) (w 0x8c0628a3d0196 0x674339819f003e 0x1ca403485b50336 0x2fac45b80770f3a)) (q (w 0x1045ed893f17de 0x207c13788d097e7 0x8444818631054a 0x22c06280cb0456) (w 0x1e7439480690b6a 0x2fbc5f588b700ee 0x2fcc0818041127e 0x241e48382a497eb))) (q (q (w 0x2fde2da826d0456 0x1e7439480690196 0x40c45b8bef00ee 0x2fac5fa874b17e6) (w 0xb6c5dc493f927e 0x314010801f147a 0x2fbc03b893f17e7 0x1045ed8beb116e)) (q (w 0x2f6e04c80c4927f 0x2fbe0208beb9342 0xe642a281fd0a99 0x2fd40ef854c97eb) (w 0x56c58e4bf58732 0x29962da8a6497f3 0x7c06480690e46 0x11ac0cd819d033e)))))) (q (q (q (q (q (w 0x1045f780cb127e 0x2fe25fdc9bf039e 0x11ac5fd87b10136 0x2fee10389a1127e) (w 0x284400e80230339 0x11ac3ee89a117f6 0x26125fdc93f08d2 0x2d5a4c2c9c31236)) (q (w 0x246c0cf8211120a 0x289c01184070332 0x1f8c2da83d50842 0x24fc234846b0fba) (w 0x40c5f780cb1342 0x104064806917f6 0x130424b490597a6 0x2d525fecbf510b2))) (q (q (w 0x32c2da85bf1236 0x270c1fd898497ff 0x240c3188bfe930b 0x2ff44df81cf0426) (w 0x2fbc4d085b5120a 0x1a45fd8103040e 0x1f745e980410192 0x24fc23587b108d2)) (q (w 0x241649f846b0fd2 0x32c06e8bf70e89 0xaa40cf819897fb 0x107c48180230c62) (w 0x38c115844f0422 0x40c5f780cb0b6a 0x324391806917f6 0x24fc2358bd30082)))) (q (q (q (w 0x2ff448287ef1342 0x32403487230f62 0x2f4c5fd81030082 0x241649f846b17de) (w 0xcfc0bd80ad0059 0x14140cc841f004a 0x2ff4482832102be 0x40c5f789a10f62)) (q (w 0x324391806917f6 0x24fc2358bd30082 0xb40ad8bde805b 0x10406480690e46) (w 0x32c49f846b17a6 0x104309402d97de 0xb44e08bd3120b 0x24fc234846b0fba))) (q (q (w 0x2fbe08c8220805b 0x1dc3fb831d17d1 0x11c064893f08d2 0x26e44834be9805a) (w 0xf6421049078b6a 0xc7451e80470192 0xb402380c900f2 0x3225f4c09917d2)) (q (w 0x2fee01680470042 0x2b8a5fec523101d 0x3245fd8a230116 0x2b8e0168047018e) (w 0xd5c16d80231771 0x15344084bfb86b2 0x1a453281c3039e 0x56c3da879b0e4e))))) (q (q (q (q (w 0x28f41ec815f092e 0x11c03b8bb90046 0x2fa43f88ae3005a 0x32c49f846908ce) (w 0x8ac5ee4bff833e 0x8c0ce81031803 0x67c5ff82db147a 0x1c9c03480470b6a)) (q (w 0x1fc457180770f36 0x24fc2338be908d2 0x84a5ffc0cb005a 0x73c2ecc48d0bb2) (w 0x3dc0ef854d1022 0xb6c1ec811f092e 0x203451e82c9117e 0x1ed4081815f0046))) (q (q (w 0x2ffc4bc819b0332 0x1e6c03480470b6a 0x11a43f88ae300ee 0xb449f846717d2) (w 0x1fc4571807717e6 0x119c016804717d2 0x2e3a016c93f08d2 0x268416d811f8086)) (q (w 0x4d408d493f916e 0x1c12571c4c30996 0x2e3e0d2880f06ee 0x1c9a5f4c22b0e4d) (w 0x2fdc3a44bf381b2 0x25c393808b0f6a 0x23c406380c500d2 0x23cc06348f197e6)))) (q (q (q (w 0x42c5f488f097ff 0x2804016877f100a 0x1dc5ff48f1927e 0x23c43cd4bff916e) (w 0x3345fb48f197fe 0x1e74045810b0e96 0x2f8403480770e52 0x22dc47980c7018a)) (q (w 0xb447884670f02 0x2362478c93f1402 0x1c1a479c26d01a2 0x24fe0d2881f06ee) (w 0x2641a188f70189 0x122c27b4be191e2 0x26fc4ea8a6497ef 0x1c1c50881a501aa))) (q (q (w 0x1ca401c801d0036 0x30c03480771382 0x2f844ef8beb17a6 0x2756016878111e2) (w 0x1ec2304c6090495 0x2f860e181cf04ca 0x29925f5cbd30185 0x35c4df8be1034a)) (q (w 0x7400d87011422 0x1dc09887230072 0x1dec5e98beb00d2 0x11a4478802d0fba) (w 0x132a4eac9d508d6 0x10c4ea4be185b6 0x52c13689ba93ab 0x16d4041809b127a))))))) (q (q (q (q (q (q (w 0xd6c5b083569377 0x27545ed88f096c3 0x275616c82c691e3 0x17225f5c2db15c5) (w 0x1726085814b091a 0x3dc09981e3043d 0x6225ffcb51023a 0x16d431488f5171e)) (q (w 0xda4233802d0efe 0x20c2da880d0296 0xda601684670efe 0xda45c7cbfd0a09) (w 0x28641ad88bf0216 0x1dfc010801f078e 0x119c3da808b0e92 0x22fe04b802d0132))) (q (q (w 0x8840e182251339 0x2e3c1b481030446 0x7c04180cb1432 0x1ed404587490042) (w 0x26445f879b012e 0xda623388f10176 0x148c28248bf903e 0x2864010801f133b)) (q (w 0x10c413989d2971f 0x17243ce49d38526 0x2ec041882117fe 0x1edc016878111e2) (w 0x43408389a48b93 0x18c0308687096e 0x1ca444785ef0146 0x18ac287850d1046)))) (q (q (q (w 0x9cc4e984010c52 0x24044be83dd0526 0x125c2e4856b072a 0xb241d18b8f103a) (w 0x22fc50c835b1192 0x1d2c3db8a151402 0x205c3b48781100a 0x8404b83690f9e)) (q (w 0x23fc04180cb0116 0xb447880bb0132 0x436246853680c7 0x141a1b4c0630191) (w 0xcec1bf43a38a16 0x17264d7853a8803 0x1c1245fc60f0311 0x1c9a464c70708ce))) (q (q (w 0x1dfa47fc72908ce 0x8324e9c78108ce 0x2dc44144b8f839e 0x2f7a5fec4a5094e) (w 0x119c3cd4bdf8196 0xb44e94c038f3a 0x285442e8a8e93a7 0x119c407485d85b6)) (q (w 0x12744d24c05903e 0xb6c26449a58566 0x40c0858a010993 0x6946004c0793a6) (w 0xddc29488c9180e 0x274c47880cb0b6a 0x9bc13089fe9193 0x2804085890704ce))))) (q (q (q (q (w 0xd641ab82db0046 0x16ec2df89011192 0x30141b4806911fe 0x23c40658c0313a6) (w 0x18c49780630c26 0x1f8c235881880c7 0x232623587e886d3 0x23fe0318bd30191)) (q (w 0xb1c1f182d910b1 0x15242a783c10b02 0x270c48d820f0386 0x270403483690b6a) (w 0x2684513841d00ee 0x23c447f80bb00c6 0x152446585909203 0x12ec16c82c70782))) (q (q (w 0x21a4480840710b2 0x13dc35486a30c42 0xda45fa848b092e 0xc0c513841d00ee) (w 0xb452e814b048a 0x2ec210832114b6 0x18c4d088ff11e2 0x1c8c23587288d47)) (q (w 0x92c13987549197 0x8ac107861911ce 0x2f3c22689c50b7e 0x1a44d085b505b2) (w 0x52c46588f10176 0x26fc0e7802d14ba 0xf6c47f80771382 0x24060318369080e)))) (q (q (q (w 0x2404501810b0bb1 0x16d420383db0592 0x1a41b4802d14ba 0x1dc4e089bf039e) (w 0x27122ecc06311fe 0x26845e78bd5130a 0xb64571490186d2 0x12345018901120f)) (q (w 0x239c36584f70496 0x187430c890313e2 0x73c2ec891b041e 0x52c35189bf0936) (w 0x1a40168a5d0b6a 0x107446580771382 0xc8452d8303144e 0x23fc47880bb0842))) (q (q (w 0x27f22ecc0631342 0x108401185d917be 0x23c405d80691342 0x23fc46580771382) (w 0x42c36045d980c6 0x2b8c50146a38b6a 0x1a8e52d849b0d46 0x7840fc826102c2)) (q (w 0x1a40168a5d0386 0x1dc4e088f10176 0x26fc47f83d90702 0x18c4d085d90732) (w 0x16d4481899a83c3 0x1b0613388f10196 0x111c14084e10201 0x2e044cc857e888f)))))) (q (q (q (q (q (w 0x133422389c50aa2 0x1b041088103098e 0x26842da89c31236 0xda6211826706d2) (w 0x280a223c5b10ae1 0x246c1b486c11392 0xda60168a5d0b6a 0x3dc0ff84e30b21)) (q (w 0xda42df8ae30516 0x111c2d784650576 0x55c24d841f015e 0x99412f81610046) (w 0x2ec034802d03c2 0xf5403b89c111e2 0x26fc1c988ff07b2 0x18c4d085d90732))) (q (q (w 0x107c19086a283c3 0x2ec034802d14ba 0x73c1ec838111e2 0xe644df81e113fa) (w 0x1dc4e089a10bb2 0x296a1b4c06311fe 0x2b8c27f8a03091a 0x154424589c50b56)) (q (w 0x18644d7853b0a7a 0x16d44e1891b041e 0xf641c08069005a 0x26fc0f089fd039e) (w 0x23fc03b89c10732 0x26842ec8369082e 0x9bc4f7436980c6 0x23c406585b9138a)))) (q (q (q (w 0x7844fe81cf06d2 0x26842ec8399137e 0x232c03b89c100d2 0x207a031c06311fe) (w 0x163c4e141e19192 0xe042a8822107ba 0x63c29e85390206 0x18a431388f50d76)) (q (w 0x2fc01785b50496 0x29740a588f100c6 0x29021b4c26f005a 0x2fc01683690386) (w 0x280c24688f100c6 0x273c0e7860886d3 0x52c13783691382 0x2974031802f0b6a))) (q (q (w 0x7821b4ca03005a 0x108c5c089c30b7e 0x23c405e801d083e 0x99c4d089c500c6) (w 0xda44fe80bd04c2 0x14f44c686db138a 0x23c405f8a0f0702 0x26fc501848d00c6)) (q (w 0x24ca223c0630036 0x27f422384c78386 0x18c05e89bf06d2 0x107a1b4c9c511e2) (w 0x2f4263444794a6 0x18a263c06311e2 0x27642cf44e18036 0x154429d898d0db6))))) (q (q (q (q (w 0x271424c89bf0702 0x13841308267098e 0x283c1cc836914b6 0x18c05e89a1017e) (w 0xcfc28344c791e2 0x14822b8c317083e 0x16fc2b8850102fa 0x138413084c71386)) (q (w 0xda452d8499017a 0x23c405f8a0f0732 0x296a263c9a100c6 0xe6424c836913b6) (w 0x18c05f89a1141e 0x18240c7436991e2 0x42c0e783690286 0x27f41378bff1382))) (q (q (w 0xbc2da89c5098e 0x26fc501802d14ba 0x23c405f8a0f0732 0x7821b4c9a100c6) (w 0x1c021b4c3690b76 0x27f2263c70708d6 0xa9c1338b5704c2 0x23c405e80cb0b6a)) (q (w 0xe426381a50036 0x1a42270c02d14ba 0x9944e183810386 0x13144fe84d7154a) (w 0x6340c581030296 0x13843188871131a 0x26fc24d84c7034a 0xe400e801b1422)))) (q (q (q (w 0x297405e802f0b6a 0xda42dd89c5005a 0x296c47880631342 0x24642a8859c86d3) (w 0x18cc4df84230a16 0x1384508841f0a0a 0x16fc4e1801d0036 0x2f42dd89c506d2)) (q (w 0x7844d088f100c6 0x69413782a683c3 0x18c02181e086d3 0x18c01688fa80c7) (w 0x23c227841e805b 0x113e18e8b6083c3 0x2a941ce83b5083d 0x135e1da839c898f))) (q (q (w 0x18c3fe8469103d 0x15c6085881a89c3 0x18c4ef844f116d 0x23da2c7c4691032) (w 0x18c234858f11f2 0x27844ce83568b1f 0x176603189df09c2 0x23c406589b31375)) (q (w 0x22dc047874b005a 0x24fc5ce460980c6 0x27842ec83570286 0x26c49e8609103a) (w 0x208c2c78083017a 0x32c2da8469104a 0x22dc2dd802d11e2 0x138403189df0b7e)))))))) (q (q (q (q (q (q (q (w 0x2e740d287028b1f 0x17641ab814306ee 0xb406585b513c2 0x13842dd858f1006) (w 0x23c405e808313be 0x18c45b809b127a 0x1fec4da89ba8bb3 0x32c04787470bb2)) (q (w 0x200445b802d11e2 0x138403185bf0b1e 0x1fdc0218b60805b 0x277c45b802d063a) (w 0xb82016c0630b1e 0x170c52a406386de 0x16f4016436f805a 0x163e2a8881489c3))) (q (q (w 0xb22ecc2f705c1 0xbd417046098b86 0x186604580c485c3 0x18604280610145) (w 0x1422042c48d0a71 0x1e7219cc5010672 0x9f43a545718ae2 0x18a618b8a168c4f)) (q (w 0x11e2351c08d0185 0x146428046c18876 0xbec17e8590916f 0x232e4fb85b69193) (w 0x239420948f184de 0x402472c5b50856 0x26c13248f98f76 0x23fe00c819891f7)))) (q (q (q (w 0x982480c09704c1 0x6bc47f491b91fe 0x151c36b8666925f 0xc2c1b188e48ccf) (w 0x6bc0a9819691cb 0x21de43b8580927b 0x16d41b1830b12a9 0x261658082dc92ab)) (q (w 0x13124ccc4950995 0x7fc12e499b892a 0x4dc0998196933b 0x26ce1da839a9343) (w 0x9824ddc2cf16f9 0x1dfa4dfc15113e6 0x2706211842b083e 0x6524cec1f71339))) (q (q (w 0x1fa24e1c1370266 0x10ac3ad49c586c6 0x23943da49c98852 0x1efc3d886fd0e82) (w 0x239604180970132 0x2da24e7c0970f6d 0x8f447c49d3899e 0xfec02887c5035a)) (q (w 0x32c23984af01c6 0x7024ecc7410e3e 0x90c07d88ff0b86 0x27644e780e10b82) (w 0xf7c17c82df05e6 0x4c045801f0106 0xe040998019018e 0x1dc45e8119141e))))) (q (q (q (q (w 0x4e04c828d0f6a 0xf8c2578485139d 0xa343a087b50026 0x22c0418a0f0702) (w 0x6406380cb0132 0x4e45e811900ee 0x23fc027848701c5 0x7c45e80131432)) (q (w 0x1dc00c80c70116 0x1d641fd87168027 0x204c1fd872685f3 0x4c0ce88bc93b3) (w 0x1f02009c019003e 0x277e3db89db8b86 0x4e45e80131209 0x1d0247cc28d11f1))) (q (q (w 0xd2a4f0c7b70856 0x1a3c24849ef92a6 0xc2c1a449f78baa 0x4e00988b493fb) (w 0x9040fb81ff04b5 0x293c33a49c39386 0x4c233ac40f0592 0x56c00949ff851e)) (q (w 0x10430989c29403 0x270e0098a01012e 0x992500c29115f9 0x4c10a8a03812e) (w 0x38a50bc9c310e6 0x8fc50082830b82 0x2ae44af4a4f90e6 0x1dfc3c6878107f6)))) (q (q (q (w 0x8943c7871b0f22 0x38c143829104ce 0x257c06f8a9292bf 0xe4527824301ea) (w 0x32406181f71496 0x1dc111801304aa 0x2a4a4afc9c310e6 0x37c2e0824301ea)) (q (w 0x293e439822303ee 0x293c07180af1505 0x32401c80c312be 0x4c03b822304aa) (w 0x184a4afc9c310e6 0x2e40714a4f812e 0x296e04d826094ab 0x4c50b895f1201))) (q (q (w 0x285e00d8a4e92bf 0x32252ec98d0a75 0x257a57ec0770036 0x4c4e18873142e) (w 0x16d4324834e8027 0x1d2421d88148c93 0x28143f5495f9392 0x1dcc34388429387)) (q (w 0x272624f85510aaa 0x982502c5b510ed 0x285e04b80c50036 0x2b2243ac8750da5) (w 0x745084b698b6a 0x2e7603c80c296fb 0x1cfa5e7c28f1751 0x5742844bd3851e)))))) (q (q (q (q (q (w 0x80e2a7820297ab 0x129415f84a715ed 0x1ea614787a895ef 0x2f7e15d82bd08c5) (w 0xb1a4bec95f12f9 0x23fa1bcc37906f6 0xdee12e826502f2 0x24461e589110691)) (q (w 0x112a601c02f0331 0xa3c574444b864e 0x104a602c473005a 0x25420e4c078616) (w 0x11cc0168b4c9813 0x302e0a584f2969b 0x303617f82f510d9 0x1a4a607c11703bd))) (q (q (w 0x139c5a74c118206 0x3056333821e9827 0xb1a60bc22103bd 0x158260cc51709b2) (w 0xc6c1ab4c1b8d8e 0x36411588c4983b 0x12344488ad8983f 0x30861c488ae9123)) (q (w 0x1c7a4bdc97b0f01 0x139a611c7c507de 0xfa44544c2585fa 0x1cdc1f588229153) (w 0x22543f94c279152 0xbf457f84e2912b 0xaf4160837c89c7 0x309c44a880086fb)))) (q (q (q (w 0x30a6185884a95ff 0x30ae39183eb0fb9 0x30b61ed82f70cd5 0x872617c01b032d) (w 0x1145fd41e383c6 0x30be617819a97f7 0xe2436983110a79 0x176427183588623)) (q (w 0x286400f8bb689c7 0x25de02089768bb3 0x1e625dbc2cf0d9d 0x10744be4c31851e) (w 0xa7451d4c338846 0x10a436e8ab51106 0x286e2018a1a9477 0x2ed261ac3c706dd))) (q (q (w 0x129c5834c3787aa 0x22564548894960f 0x1b4a35ac4810d69 0x11bc5a146d388da) (w 0x2d0e1468ba09153 0x30624d2c0eb1349 0x25d45884ba18952 0x157e251855e9623)) (q (w 0xda25aec46f16b9 0x34c49c43698522 0x2a262378a889273 0x237a36cc46f0db1) (w 0x11b445748df88ce 0x181e1488606915f 0x3002576c28d15d9 0xa344784c01851e))))) (q (q (q (q (w 0x1a1e24f868691e3 0x307a488c4711221 0x154c4e44c19851e 0x19614680648aa7) (w 0x192a15ac4670569 0x11b443c464b88d2 0x19c6237867090f3 0x1aca469c0d911a5)) (q (w 0x11b4610447188e2 0x138e4fa84e28d67 0x1472032c08700c9 0xcc1a6451d82ee) (w 0x272623482cf06c6 0x15ce36b85730a8d 0x26b260fc389095d 0x108c20e49ad805e))) (q (q (w 0x30e616e886c9843 0x2d8261dc48d0969 0x16d43404c3d8636 0x1fbc1b187148d03) (w 0x1bd41b18744987f 0x288c0318a3c9883 0x1fbc167884280c7 0x7e60fc821e9887)) (q (w 0x256a622c2df07bd 0x8c452495b8b6a 0x23fe00f88fe988f 0x31262628b0109cd) (w 0x287a625c0410c31 0x150c24c4a1f8082 0x313e03b8bfe989b 0x2302628c11d0441)))) (q (q (q (w 0xce42904c538076 0x20dc0804c558a02 0x26164c284ca98af 0x108262cc31f1149) (w 0x1fca62dc49b0a86 0x208462ec8050da6 0x1ffc2a8880298bf 0x318e18584f698c3)) (q (w 0x87a5dbc363176d 0x57448d4c658026 0x31a61fd8a0498cf 0x3a58fcb1f0691) (w 0x13941ac43018602 0x77433344e58336 0x31b62298a2a98d7 0x20dc41985511075))) (q (q (w 0x31c6252810098df 0x2132639c1d70201 0x204a63ac8510aa2 0x53263bc7590862) (w 0x84130414d82d2 0x31ee1cc854498f3 0x994130828318e5 0x9fc0eb825a98fb)) (q (w 0xf8417a8a2098ff 0xfbc36942f587ba 0x31fe0488c7e9443 0x320662a817b0a01) (w 0x3082641c1190439 0x8c1ab4c218702 0x45c6394c858036 0x2e02643c21f0442))))))) (q (q (q (q (q (q (w 0x2b045c045df8bbe 0x104410185a09583 0x21f444086770db6 0x322603b8bee8407) (w 0x31c2645c1cf041d 0x31c2646c99d1342 0x97a647c23d047e 0x2bec54c4c918502)) (q (w 0x21f432c834e95f7 0x7c0118a109927 0x325e2e18732992b 0x16d45ee4c99805a) (w 0x326e240802c97bb 0x40264ec04709c9 0x1f8c0804c9f8e5a 0x328e45e80589943))) (q (q (w 0x32963f0830b1009 0x1c7a653c06907b9 0x32a601687b7172e 0xb44108b970e69) (w 0x2e3e1468b8e972f 0x402655c8190201 0x18341a548299052 0x22fc2db460d8316)) (q (w 0x1eac0858840917f 0x2f461cc8bd0995b 0xbfe17b82ff10b1 0xbce17982fb10b1) (w 0x216425d831d1859 0xbfc16386c50d92 0xe6420e8a271422 0xbfe0d282a685f7)))) (q (q (q (w 0x99214cc28d0531 0x2740b08509189a 0x153c51c46c5954a 0x284c2bf8693096a) (w 0x2a6251cc8690c36 0x6222c3cc6b0b0e 0x14c2616c2610286 0x14946404c4d86ee)) (q (w 0x73410945258a02 0x231611688c4839b 0x2ec2640c1dd0a91 0x3ec5164bb18076) (w 0x176e2ed8412945b 0x2202657c5c30ff9 0x2692658ccaf005a 0x68c0d0857303ca))) (q (q (w 0x63c02b80030386 0x42c10886930312 0x15d424587991226 0x199c5778572934b) (w 0x77447887b28ccf 0x18844d286670386 0x32bc01685b70c1e 0x122c40185750522)) (q (w 0x1ffc256817f09de 0x188434944ef891a 0x26962e18afe8ccf 0x2bbe2cb857b1491) (w 0x1fcc3048ae90e49 0x15442494cb38b86 0x173434385f90afa 0x8d42ae8882996b))))) (q (q (q (q (w 0x32cc21b8433196a 0x6844778869134a 0x1fd43e582910346 0x1fcc30488010eca) (w 0x32ce2dd88030b86 0xd5c27284fb1899 0xfe1bb803f0332 0x153c6308a990f65)) (q (w 0x21a4152857f04de 0x18242db88ef0c76 0x3182272c5bb1006 0x15fc0e1854f0a8e) (w 0x23bc31088690d26 0x313630485bb0b6e 0x2db62a8855d16d9 0x99c1378c670f65))) (q (q (w 0x2db2633c5bb1006 0x32de2d085a302de 0x1ff265cc16f0b3d 0x18ec58749a5934a) (w 0x8e42c187250daa 0x170c3f9880109a2 0x190a65dc19f18ce 0x8ec5874cbd8866)) (q (w 0x160c53689d2997f 0x124c1b0863e93a7 0x167c01f85510fba 0x22340d3816f0e06) (w 0x274c11a82a1196a 0x21a465b84370866 0x32ec55a88ef1232 0x20043b287f50f96)))) (q (q (q (w 0x200c2e187f30c12 0x67c659877d18ce 0x1eca01fc7fb0b76 0x269401f828d12ee) (w 0x1ff40cf8cb30efa 0xa9c0658a1e807f 0x182463385b70c76 0x1ecc06d8aec834f)) (q (w 0x14940da815d0e06 0x18243fd848b034e 0x16ec40185c30fe6 0x31820d3c03f0ffa) (w 0x15fc0a182671156 0x1e643d981890546 0xeb447a863b10d2 0x2b642db88ef189a))) (q (q (w 0x8e42dd88030c12 0x2004245810709a2 0x69c3be803f0ffa 0xeb613b86ec820f) (w 0x200431fccbf0e49 0x30b2376c5c30fe6 0x15f43f884b1012a 0x9ec3d98b6d1476)) (q (w 0x1d1c376826704de 0x18ec43489a51272 0x2b642db88ef11ea 0x1fd40d3877d020e) (w 0x1fcc30488010eca 0x1ff42dd88030b86 0x14944bb403f807e 0x1ecc3be815d020f)))))) (q (q (q (q (q (w 0x16ec01f828d0522 0xfe3fd848b0ffa 0x69e2db863b0c7d 0x246a376c5970afd) (w 0x140462a852502fa 0x2a6463049a582ba 0xa443be49d38a9e 0x2db610687989477)) (q (w 0x99c616c0cb142d 0x1a143d982a30552 0x200c4dac801136a 0x9bc31f4c558b76) (w 0x18142258c4c9967 0x2bbc2cc879909ea 0x15fc27283f107ee 0x1d943fa87cb0b06))) (q (q (w 0x2b644f885c30fe6 0x5ac5cc88ef10d2 0x200c2db863b054a 0x14c2225c6090b76) (w 0x1824285859b16f2 0xfc421b868689cb 0x29e22cdc88d0c0a 0x14c43ee851f0576)) (q (w 0xc0c2cd835d06c6 0x18440d584e509ea 0x112c26684d10bea 0x5ac48d814302a2) (w 0x267c5cc82a504ce 0x1d943fa87cb02fe 0x2b644f884e9095a 0x18ec65987b3033e)))) (q (q (q (w 0x16ec40186090b6e 0x5463fe85c30fe6 0x274c3cc810b1899 0x23bc43485bb0afe) (w 0x70c5b6444b8c12 0x13d40a1825d1156 0x99c14f84e509de 0x112c26684b10c7e)) (q (w 0x32cc3d981510efa 0x27c42e187f31002 0x31540cf862115b2 0x16ec40185b70c76) (w 0x12343ff87fd0c12 0x93a0a8c48b007e 0x13b40b788f103a6 0x112e00e819883a7))) (q (q (w 0x190c0a583650355 0x59c2fa80f30c22 0x151c23e81c311e2 0x153c2ad857b086e) (w 0x122c0e9859f0b46 0x21f446d85b70bba 0x8e41168ab51232 0x6ae15082350536)) (q (w 0x15cc57d801f1515 0x6ac3d98a9903ba 0x18ec62a81511226 0x18243f988030b6e) (w 0x1f2c3fe85c30b76 0x200424587650fea 0x54601f848d0ffe 0x6ae12f809b0735))))) (q (q (q (q (w 0x6ac2d482050ae5 0x2a640ee8a690dae 0x6ae14687b31862 0xfc24687ff02a2) (w 0x10cc323403f8916 0x16fc3fe4151886e 0x2a2a01fc03f03a7 0x2a640ee857302c2)) (q (w 0x13be1fb8aac8963 0x18c228fc4371979 0xfdc269459b9962 0x18fc3f946118afe) (w 0x74c40087fd0b86 0x27da489c26f0c7f 0x1eca4e9c5510aba 0x18fa489c59b1226))) (q (q (w 0x14088463f8b36 0x26d24fbc1890316 0x246a2cdc59b03a6 0x1a7430849b582b6) (w 0x274c2ea86cb1106 0x26d43be81a31102 0x1ff42e186090fe6 0x20042cd819f0536)) (q (w 0x99c13b827b03a6 0x1d943fa89130c7e 0x2408741d3807e 0x43e2dd87fc8013) (w 0x26fa0e9c1d31006 0x8746398041012e 0x1df446781190b1a 0x1fdc618829115e6)))) (q (w 0x1ecc01f87f90916 0x26122c6c1d3051a 0x4642958529193a 0x30c4148877d119e) (w 0x1fe40e9858d0ffa 0x1fc48b007e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(4,10847144907794660253719),(9,14429921343),(22,1835103),(31,14362107990),(44,95663820357678),(48,703177750965524787600633831443),(49,8892366589103936454831),(50,58654213787730314096133783631901753373),(61,129207382007962),(62,1116992769656299574),(66,13651113095330943262770),(80,73450914479689449346547758),(82,212523165492200682788326650029407069528578917757329434),(89,8117522243524672831628),(90,3468402267056396288026),(119,133055538471123),(121,14905419600110310195234),(131,9298217483319410811050),(134,13651113095330943262802),(135,16980295766),(136,10847144912192706764806),(138,1040428282691272873),(143,13893157024),(152,1490998),(166,247606446115881703097323814946),(167,262473513392659557448776220706),(168,123315045737123898500644930),(182,132503365976118),(200,100067437764751),(211,64681995898349345231585340),(213,9150679559528564572223),(222,131953275027600),(223,102815746965555),(230,93694038682141518159069203),(234,2312442300355490579888528234397714),(240,139102919409821),(241,8929061902373466046630),(243,282280554205729115229634494482),(248,114859759342597480827494432),(252,851281496925184150),(253,14228545685),(257,4929066278123741773621262914387994),(261,13318999609771288756258),(296,3468267141473241481242),(300,28413151371725998391779357),(329,94905289007702009469853725),(332,423371354281492506),(346,1282437145588709876344517400990511179273355296),(348,284744949599716521992184397846),(362,6937391252185562137352696987500616),(368,126458401571015),(377,1094495120404390089),(378,8412710711340798935190),(380,1116978476005138460),(381,8966167083895043580058),(383,11806195463339513217041),(384,15637741705),(386,2028466290842674116885172300431366),(390,74962256293719262833090758),(391,6775141880085588885621298107613254),(392,284755831186615783449415794710),(408,15100985398),(412,129207784546474),(414,1067482319471370445),(436,11806479189566281744401),(439,14631485535),(440,1026937277300465809),(444,1026944424327389329),(445,842270998598623402),(446,1080981022584717456),(449,1349335297463611990350640413746811213680492578),(455,916177787583101432530488442964),(456,12470512453668838203410),(465,1058470170803388525),(470,15089999657227509891106),(482,8670983144970466771151),(512,8855446083207178027152),(515,1121521666105204940),(542,2515266406971510306941989988876316),(547,76171182131347190535766170),(549,111612242813098),(550,1026942225773822109),(551,1026941125456511118),(559,1135030266232520860),(560,13892845718),(568,284757342233196325944452268046),(570,1040450275608510665),(583,194620672491619),(584,194621209362531),(585,194621209395299),(587,15705358563),(588,16242229475),(589,16242262243),(599,29319808829438021958082586),(600,76171477315286115179520183),(611,8929210537655118815386),(612,1044962121573064870),(617,1621353597059530792),(618,1621361843598065704),(619,133055739773139),(624,2072671),(625,70428415458710187276583054),(626,4888635171855629228626641687126048),(627,1117024664621220008),(631,106389936675054051289276448),(648,1783485382936592428),(649,1639378441399271468),(654,1080994218401956011),(655,122408351372412926619615298),(656,1135039063399170220),(658,1135036313881682090),(681,5111736709112615321188628100038700),(687,297140974714950986839901093940),(688,13724936101522781667380),(689,13724936103172250435636),(693,1139544311555875029),(694,1139544311555596466),(695,118209178165311),(696,8486511180284925698087),(697,9298276039463032750258),(707,9298253512116429856951),(709,75264598406563314047271062),(711,9298140864396686942298),(722,9150688574425945243852),(731,28991799358),(739,1751936541212688390),(740,1878064824006098994),(741,1769950939722170374),(742,14315123789751604543522),(743,963869287847886934),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(747,37783396497491139636985912),(748,1085481321395085454),(749,1906774311216278323433512003518490),(750,3547451),(751,13688047119174080364604),(753,2028448957264014187371642338213922),(755,3547417),(758,3416349),(759,3514653),(760,3547421),(761,259998239548003133278107533346),(762,14647165183078376472610),(763,14794739135668052885538),(764,3187043),(765,3187015),(766,3468267141473107181597),(767,3186983),(768,3350823),(769,4280162592940142247998),(770,3579091739247529934880),(771,2213825487468602064910),(772,1974367),(773,20334755902),(774,1906744597028558015456429025345550),(775,3547439),(777,118209782169742),(778,14315123807345938333762),(779,2892087),(780,10738704526),(781,3449143),(784,3547447),(785,3383611),(786,133606502392039),(787,1008892086827352125),(788,1058469622188712090),(790,13872496542762679066649),(791,136355885326525),(795,255044362147287244147764895758),(797,3547457),(798,14647165200672710262850),(799,117653516042300),(800,3318099),(801,14942313105852063088706),(802,1040450275608510671),(803,15052993570294320398402),(804,227808473316528056540720521230),(805,12618009843415447429145),(806,14056855885013754511392),(808,36574286084318489246695449),(809,63145348290970495287153816260730904605),(811,827009236169686802115452338255),(812,3514703),(814,3187027),(815,11806195462790361382941),(816,129207382007965),(817,1067478470241165512),(819,1950125162796302374),(821,8486475169637500305608),(823,3383643),(824,3948017612972844769342),(825,15772016806),(826,492728548786953075409384194062),(827,3514715),(829,1085496717980950733),(830,16617155289764583561958767352223170594),(832,309517654397539365418002808861),(834,1441220604195176496),(835,2454431560583041301546289728946210),(837,21542715454),(840,13651153631026661179442),(841,1396182408629731366),(842,94904919870141509616984090),(844,133605428519127),(847,3383659),(848,3416427),(849,102815075901590),(850,264948790558054204299589271594),(855,269902968788159846498022473772),(856,13466573562360965169186),(857,34760011924705551143452694),(858,15101305039),(859,1855549573910167608),(860,34760417784597621097512998),(861,3449203),(864,106390084249006641569333277),(866,1058472370967756987),(868,133605831188693),(870,2170465435547780508135207559380998),(871,29319698144468883111936022),(872,29319698112943136233275424),(873,12618090910408166268950),(875,133605831123122),(876,284757342233196325944452268058),(878,4612122917624927993888),(879,10738581531),(880,247615514129579597174357114886),(882,29319845722928921377816598),(883,29319845736440270149648410),(884,309520072249205632218914324512),(885,103366643826845),(886,113643639274789055085649976),(887,23019110462),(888,2028456387322359838346025126608914),(980,133053121708095),(1044,1035926881885814886),(1068,1094495120471548102),(1069,16107118649),(1070,8523422700980246069390),(1071,113813010628689),(1072,113813011112078),(1073,1117019166458298457),(1074,423372453860212768),(1075,136355549806681),(1076,3449209),(1077,36574286084318489246892064),(1078,1094503917638443206),(1079,16980377696),(1080,3383599),(1081,12215238719),(1082,2332717293200714834256562932154390),(1083,299616551934922590019721297952),(1084,12618090910408166268998),(1085,299616551934922587820161171488),(1086,28723363902),(1087,27716730939),(1088,27716730942),(1089,4464634535077439062072),(1090,4685796227187585439156907138277398),(1091,1670901989993283609),(1092,3579091739248066953278),(1093,23690199102),(1094,3579091737048506679328),(1095,3481959),(1096,34760565381074805980643366),(1097,8486326530506415726742),(1098,123159664599129),(1099,309521584070535899066608844832),(1100,100615380738099),(1101,74962256293719262832951494),(1102,1094495670428688586),(1103,8412692695292820635790),(1104,1360113478899384334),(1105,1026937277166215368),(1106,1035945575932575886),(1107,1058448728514674830),(1108,103367400792108542938767439),(1109,1094478076094898346),(1110,1080983767806124125),(1111,27808651550416138681237526),(1112,131951864815675),(1113,16980066362),(1114,12483739711),(1115,1085496717980573866),(1116,1040440377856114857),(1117,91277847263391892245962766),(1118,12483674175),(1119,3468267135425726201894),(1120,123705125642382),(1121,120957017759892),(1122,4464535438291236159520),(1123,133597307232307),(1124,1121530461661241528),(1125,3468267142023601340458),(1126,18740564079054366466899994),(1127,1044962122311065775),(1128,132506184548448),(1129,36573585135081778856820761),(1130,113811198836890),(1131,16980033590),(1132,1441184870067208224),(1133,3514721),(1134,2892097),(1135,37782510941179011878223904),(1136,3481935),(1137,1715905546915610656),(1138,4746593925704502560081979898282016),(1139,3416379),(1140,37783211930970660580843549),(1141,240188780772685948737670217760),(1142,1040449725382910154),(1143,28186492990),(1144,563001634427650090),(1145,1441184319573041169),(1146,3481903),(1147,123154899664974),(1148,837768498281513023),(1149,120409074057386),(1150,1026944424327389391),(1151,11812593819),(1152,12617998506),(1153,3383607),(1154,118209782341786),(1155,8523413693780588937390),(1156,3449175),(1157,3383639),(1158,3088727),(1159,3468267135425726169102),(1160,26599578134329822517215302),(1162,1040432131183337622),(1163,2892119),(1164,3416445),(1165,846779546095444138),(1166,1117015865104793657),(1167,13892845722),(1168,13893066912),(1169,113811266068650),(1170,1135006073687965820),(1171,120960977592474),(1172,11745362074),(1173,133606032556210),(1174,16309330098),(1175,1085463729074946203),(1176,12617998514),(1177,102816283836559),(1178,12550815904),(1179,2892079),(1180,37782510954694209008173085),(1181,120409073827982),(1182,132502896615590),(1183,8265082711149895884847),(1184,9597206574),(1185,11745312918),(1186,12550791318),(1187,1062978718233223343),(1188,113811198787734),(1189,133602676686911),(1190,1094504467595583658),(1191,18740564029514220541575182),(1192,1139534415481421978),(1193,3383631),(1194,2170458015767001613512579800506382),(1195,3416411),(1196,9150368735829206351897),(1197,309520072249178594676352221213),(1198,118211460325577),(1199,1135026963334570077),(1200,1044962120432017583),(1201,1040432130981970062),(1202,1040443126635159694),(1203,7896143326083057901743),(1204,8929260079443331440723),(1205,138548934582331),(1206,4612109390880442679325),(1207,102816082608270),(1208,1135002774078464046),(1209,8634085096041432768608),(1210,16309330130),(1211,12550799535),(1212,113812004274351),(1213,9150593984535890436142),(1214,1135030266030686301),(1215,129206173802669),(1216,1135039063399211180),(1217,1080987070167130256),(1218,1040455773099507878),(1219,2454453842596057850413397265711122),(1220,11806195461140489961489),(1221,120410080493651),(1222,3383667),(1223,9298154412583192723617),(1224,37783211921947516931080224),(1225,37783211921947516662448157),(1226,8412701704141611303112),(1227,102816753819802),(1228,1094503917571063974),(1229,1094503917638443174),(1230,102816753819818),(1231,117654254436385),(1232,101716571013289),(1233,247613398103517356855681761286),(1234,9298240006267967332527),(1235,87971266150423),(1236,1693481561117065272),(1237,837748151007264784),(1238,10334953487),(1239,3416435),(1240,91277847263391892178780174),(1241,121510666354899),(1243,9298167940976341516444),(1244,16643465271),(1245,124825391327876395779637327),(1246,104575551798932480008347677),(1247,842269349196808334),(1248,61057174051084099417128989),(1249,9298248997517256466510),(1250,1080977166776803345),(1251,120960977617083),(1252,100949106403997718168330257),(1253,1085492868750647503),(1254,13355960682153647882282),(1255,123155704971322),(1256,13208332681418425950255),(1258,8523422700980582056135),(1259,15772434587),(1260,1117012560865607769),(1261,15101018170),(1262,15772434575),(1263,12483035194),(1264,8264979100320718872634),(1265,11806461176817576706080),(1266,1589837195895308344),(1267,1139543212648317098),(1268,284754923200821343185275166746),(1269,123151745228855),(1270,11843088949288446083094),(1271,15237433987234829778958),(1272,3481963),(1273,103915594293390),(1274,96218677321870),(1275,6126015639875800311292665824362536),(1276,1008920126790271119),(1277,103366643802266),(1278,100949253964441708053258310),(1279,1491007),(1280,810743601982406719),(1281,12550815914),(1282,299616551934913580619765579808),(1283,1058466323049865370),(1284,131951059410991),(1285,131953073455153),(1286,68917073721256414755258518),(1287,1035946125889749142),(1288,1094495120404332698),(1289,3449191),(1290,1040449725315760270),(1291,12617998496),(1292,13960339611),(1293,8412728729038447386839),(1294,1058469622188753101),(1295,11812593824),(1296,103367622207080622914215958),(1297,114363102478511),(1298,1085485721589465289),(1299,120410617782426),(1300,1080963428250878096),(1301,1026944424662982860),(1302,16644513965),(1303,1026944424931451080),(1304,13872496542762007986201),(1305,113643639274792352479641625),(1306,123709890445454),(1307,114363102093454),(1308,1042418959786412277014991396902),(1309,117659421818943),(1310,113813011087535),(1311,126456253759655),(1312,1035928531555958934),(1313,2028404386284037923462673126932486),(1314,1950092727538876448),(1315,10738679953),(1316,423372453860278304),(1317,1094477526070509718),(1318,1094477526070542490),(1319,118210050842766),(1320,131955758317663),(1321,9298240006267967611082),(1322,554663635456630103686543179916),(1323,15100756113),(1324,1103503417425625244),(1325,120409141239978),(1326,1860050425496617010),(1327,1094495120471548054),(1328,76171292834334579537576138),(1329,1094498968963555482),(1330,28714017582901922745229334),(1331,1080957378722119729),(1332,1094498968359362743),(1333,133056142303399),(1334,37783396492988639521259576),(1335,3579091739248066805792),(1336,76171182131347190535807180),(1337,114363102486726),(1338,4612122917624525439038),(1339,127007620407462),(1341,14765744338),(1342,11806479191216153165853),(1343,120409141239986),(1344,7505387856700126030729720984199195),(1345,120960977158287),(1346,37783396492986990253768733),(1347,16617195862012337906097615151594356742),(1348,32342381650910976496230442),(1349,134702725243050),(1350,123153624793184),(1351,1040449725517127830),(1352,2028466291749552967052931537059858),(1353,1013413832088191132),(1354,269902968788159846498022473789),(1355,114363102445713),(1356,1099011914909311159),(1357,113812004118673),(1358,120407261945998),(1359,1058466873409659034),(1360,10738581527),(1361,102815746965565),(1362,120410617757883),(1363,8892389100502855794830),(1364,1094503914618151066),(1365,1085494518957400233),(1367,106389936675054052161355801),(1368,309514329740854960195490807837),(1369,31133308239327159910907926),(1370,27918057534),(1371,37782510954694209008042013),(1372,57128644842754463595454510),(1373,9297942706013082640430),(1374,7895990143215137570841),(1375,120960977207450),(1376,37783396492988639789695036),(1377,4612208495364099768382),(1378,614091710584585833374241325254),(1379,10335928353),(1380,240188780772721991280060792854),(1381,15100919854),(1382,11677728814),(1383,118761685926071),(1384,75264635327072509407690920),(1385,73450729886136926427529384),(1386,13892796566),(1387,13893189830),(1388,28454928446),(1389,118761685434451),(1390,3468267139824309649430),(1391,10335993889),(1392,106389936675054051826204704),(1393,1040455772025569454),(1394,3514711),(1395,36573474423075646063656985),(1396,3579091739248066805785),(1397,1094503917571096746),(1398,563001634427633696),(1400,1044962122311065769),(1401,1121523315976364201),(1402,1121529913046130869),(1403,127008962691278),(1404,3468267142023601274906),(1405,73450582312183786861117594),(1406,118209782309018),(1407,136354475982937),(1408,127008761258150),(1409,581901340111485295569820836040),(1410,12987232960764153921616),(1411,1080992019110232231),(1412,76473524203656097062863002),(1413,1121529911972389045),(1414,1139536064882999453),(1415,11806353090426855424025),(1416,9298276039463033012434),(1417,8929066404873313271962),(1418,118761685827667),(1419,139099898642478),(1420,891425031574011810672575840326),(1421,16979968046),(1422,1089973926376063130),(1423,57495885677360311363502085869878763594),(1424,15839617250),(1425,8929264583050610270409),(1426,8966203116541158547657),(1427,8153897781426429345824),(1428,9187573052624927908041),(1429,2908499),(1430,11437787504121840328726),(1431,111613048217754),(1432,623996742166823858302160109778),(1433,1094504467595583690),(1434,6937420966373282454330931436748870),(1435,12322848430735546228806),(1436,103366643761309),(1437,129205234262173),(1438,1855517135095595040),(1439,4612208487667383910460),(1440,1711436585663037499),(1441,1441184319908610073),(1442,12618523257621661278278),(1443,114852565094394337404878905),(1444,1089992070801309908),(1445,1094477526137757862),(1446,309514329630174495753434955808),(1447,8560329705972183711912),(1448,1089973376687325334),(1449,1085496717980852429),(1450,11806479191216354689056),(1451,1441220604195110944),(1452,1062978719843696715),(1453,129758144315567),(1454,34760417753075723381891134),(1455,130306826453197),(1456,8412701699742960402574),(1457,66498742345067553988231308),(1458,1094478076094898330),(1459,1121529911972421813),(1460,240188176162233725026115518486),(1461,9003105606939157643476),(1463,113809990828177),(1464,1044962122311327951),(1465,113810192154769),(1466,1040449725382910150),(1467,127008023118031),(1469,1116992766971658265),(1470,1094495120403939471),(1471,1040451924875935951),(1472,14020088512500852293692),(1473,8265136760399987286172),(1474,127006881923177),(1475,517249969341432039186687935647780430217282),(1476,129206576603278),(1477,1058460275534569670),(1478,13624410254),(1479,11437499272096421175334),(1480,1085495067505197165),(1481,1058448728716075162),(1482,129205167079578),(1483,73148276773028320197984288),(1484,11806479223652149010464),(1485,14315123789751940145186),(1486,117659959296154),(1487,1026944424931295389),(1488,8892398125847945208020),(1489,14905419600110645796898),(1490,851283146058317978),(1491,102816485294234),(1492,819754099772031030),(1493,13651153631026661310546),(1494,1094503917571219669),(1495,1139513521471725722),(1496,132502896590993),(1497,1085463729074946190),(1498,119861331804371),(1499,255044967790932804960025493521),(1500,1035927981598785678),(1501,1058472368484507790),(1502,1085463728604979342),(1503,123705595478158),(1504,123707608768654),(1505,114363102445743),(1506,1544801199621603384),(1507,29319698108436787558088721),(1508,1121529913046163637),(1509,13355929156954645700650),(1510,96218677100583),(1511,819754099772031039),(1512,8966144560948835467414),(1513,100066027626524),(1514,1058470170803527855),(1515,1135011021960085660),(1516,1135011021960126620),(1517,14698152078),(1518,28714054498908068703895574),(1519,1135028616763613340),(1520,1040455773166624934),(1521,6899906535768877908119),(1522,56524034363538295227605134),(1523,12550586510),(1524,119852807692343),(1525,8523413693780991590574),(1526,1094498968359354550),(1527,1040432681274695830),(1528,96218408771726),(1529,119853277724705),(1530,8966135553749580988598),(1531,1630427866859126826),(1532,1089973926376104090),(1533,968388282986971311),(1534,125908511481958),(1535,8929260061856581927062),(1536,2029358041783033077782),(1537,96768768688143),(1538,436899747295846425),(1539,104576031423286146071388186),(1540,990912328639144093),(1541,13355929156955920621615),(1542,1094503917571219657),(1543,8523233530552564129959),(1544,1396207701826396210),(1545,614090803558139179633424580776),(1546,76171477315281164491440278),(1547,6863017556719449718934),(1548,436900844592824345),(1549,15053101674829869383732),(1550,1058466322915647630),(1551,284755528844466903997535723546),(1552,120406858768467),(1553,1116994968142667834),(1554,1117024664621293736),(1555,136354474958935),(1556,9298212923638247186507),(1557,963883576465236046),(1558,12617998369),(1559,11812593830),(1560,117659958689855),(1561,9298167934925336166493),(1562,14630510679),(1563,119861331779735),(1564,73450914556265487358607560),(1565,13208386729564038815782),(1566,8670996655768945770638),(1567,9298086833846011830353),(1568,7600761199081552486428),(1569,9298194954321929101383),(1570,8486475169637231820950),(1571,1035945575932321934),(1572,9150666051479267508390),(1573,11745362077),(1575,8929260077799701930158),(1576,8486331036854822174870),(1577,123706803404945),(1578,96723216239716057626427440),(1579,1116991675178483832),(1580,1058472370632253582),(1581,8634098664021563957402),(1582,846818694760842776950768074774),(1583,846824135148410040490903928854),(1584,9298249001915302977622),(1585,13355924648408021327914),(1586,968374537145204799),(1587,72846451565363140290592829),(1588,299616551934913566875400273945),(1589,76171477315281164759933111),(1590,8412728729038313152669),(1591,1135043461781430389),(1592,124806650757288),(1593,8412557571359201657000),(1594,1135040163111444597),(1595,9150566931049000927325),(1596,111613048217770),(1597,1099011914909573335),(1598,68915671624569631903293594),(1599,842273747780321437),(1600,1099011913835569335),(1601,1040432681274720431),(1602,13960339627),(1603,69823878640316744065187990),(1604,1040449723772100783),(1605,93695994050526330485137430),(1606,8375664084311025746090),(1607,1121521114201645228),(1608,1139513522210095258),(1609,3468343710914586329102),(1610,133605361377451),(1611,1843224),(1612,778264),(1613,14832771167),(1615,98967590600728),(1616,927840490828922958),(1617,102266259095598),(1618,8265123242997524987979),(1619,118761685925911),(1620,67706708632200790344679456),(1621,1008905284121591904),(1622,9150620988537844391975),(1623,15101247574),(1628,14020088509748381884461),(1631,11806461196059500052505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ba0e9c15b06f5 0x233c08c8c490272 0xdee06f8a168273 0x27da294c095153d) (w 0x1d1a295c5cd0bfe 0x10a421d87f10a52 0xb9c18745298846 0x10dc29481510fba)) (q (w 0x1f2c23e847b0852 0xc3e32787fb0fea 0x6622c6c03b0189 0x13ca2cdc9dd02be) (w 0x57c491461193e2 0x1b1619086c48c9f 0x16fc304868b18a9 0x18240d349138ffa))) (q (q (w 0x1ecc13785bf1002 0x170c3f985bb1006 0x2d1c53741a78ffa 0x17540a888810db6) (w 0x19fc5cc82a509de 0x22c52349b59102 0x220431889b493a7 0x27de57f8a6e936b)) (q (w 0x267c2df86090a52 0x16ec40185c30fe6 0x29ba294c7fd034e 0xd7c28f864307e2) (w 0xc3c29487dd09de 0x220456c867f11c2 0x16fc40086090f96 0x170c3f981a7133e)))) (q (q (q (w 0x1df40d185d51746 0x244c0cf87fb18ce 0x9dc3b2827b0fea 0x1ff42dd88030c7e) (w 0x165c4d484e4861f 0x139630488810d96 0x1e640e181810419 0x246c455825d0efa)) (q (w 0x27c427284f30286 0xc3c2db8ad90c42 0xfc31f82670536 0x20042dd88030c12) (w 0x267c489819f0b7e 0x1ff42e187f3034e 0x15fc09580f2834f 0xfdc3658ac30a3e))) (q (q (w 0xa6c441888109ca 0x318431f827704f6 0x244c0cf899f034e 0x18243b287f50f96) (w 0x16ec40185c30fe6 0x69e3fe85bf1002 0x1ecc0ee80971725 0xa443be8c31051a)) (q (w 0x464339430f834e 0xa443be8c310a53 0x12640834597834e 0x1ecc0ae830f0b2e) (w 0x69c148877d051a 0x28b40ad8c8c820f 0x125c08c8b4b061f 0x30c414687b30356))))) (q (q (q (q (w 0x6ae0d382910efa 0x1b8c46d8aff08f1 0x165e23985b51702 0x50c63e81b30895) (w 0x14dc35e89f109ee 0x302420f83810606 0x10ec3f88747012a 0x31842cb84230852)) (q (w 0x16fc40081ab0ffe 0x1df4618803f0fee 0x164c08387fb0522 0x69c14687b3133e) (w 0x32bc3f9403f8ffa 0x64c5f3403f807e 0x6ae04689fa820f 0xa343d9827d0e8e))) (q (q (w 0x200c01f8267034e 0xfe0d38a3b021e 0x322087c5f50a21 0x1b5c1cd41a78106) (w 0x147c079444b8a9a 0x158e1d385628a23 0x1a522cbc5ff0b99 0x10041ab45f5851a)) (q (w 0xfdc23b440190c2 0xa340a588ca8bff 0x1a5601789a68c7f 0x158e29c85630a79) (w 0x17542fc86c7091e 0x12544c246bd8b9a 0x277400f8b608dc7 0x147c5d147998a12)))) (q (q (q (w 0x1fd60a5824a8fe3 0x157c07881eb0d5e 0x168c2d0832f0756 0x18cc17586231232) (w 0x236446f8b4d0c62 0x3c6214826f051a 0x93c125805b03cd 0x464617405b851a)) (q (w 0x7ae246853c83cf 0x15b2127c13d15e1 0x1ac4289456d83b2 0x2ad435084f68d63) (w 0x15443ad47f7891a 0x8b439f48cb8eae 0x215c21488129227 0x269e0d289e2933f))) (q (q (w 0x11ec1f483630fd9 0x5d414549a988f2 0x168a4f1c25f04ca 0x89c5d18643065e) (w 0xab415883d29477 0x2a7e0d482a894f3 0x2742556c4290b41 0xd843674ac3859e)) (q (w 0x1c4a165c2cb07ce 0x26a64d4847907d2 0x2bbe3ac8c4115c1 0x10ec42b8c3f15c1) (w 0x1c3a4d4c9a915de 0x67c43249c5938a 0x10a41b187de95c3 0x2cfa577c47908fa)))))) (q (q (q (q (q (w 0x2dec38e4af18852 0xa4438d471d9372 0x6c4089819a967f 0xa141408caa968f) (w 0x243e085890e8503 0x6de0db81b90201 0x181a0dcc9751065 0x1412303c1a50066)) (q (w 0xa443c04b618642 0x1e34454878696db 0x1c12454c77f0ef6 0x21425bcc7150852) (w 0x191a5bdc75504fa 0x1f4a5c9c439086a 0x2f9e15887cd0ce2 0xa62618c2390759))) (q (q (w 0x45c0f14c4d8386 0x31561728b3483c7 0x3186251849f0af9 0x8d411c826b01e5) (w 0xd944c488650c86 0x40c112822098cf 0x2a52646c18d0552 0x2a562ce85a1065e)) (q (w 0x18144ab83270825 0xa9264ec427156a 0x75c1324cab96f6 0x4046398c90995f) (w 0x32c61d681509923 0x2220fec1fd0201 0x174000c0010bd2 0x2260348adc80bb)))) (q (q (q (w 0x272442045e98386 0x17fe1b085fe9967 0x32d611683e90b05 0x1d6265bc2cf0971) (w 0x8b462b49139226 0x18ec1514ba99752 0x253e148894e98af 0x32ee1f383611119)) (q (w 0x32f60e783890a79 0x178a660c0d30bf9 0x330e40387670f9a 0x1db441687d50bc5) (w 0x212c214880c998b 0xb3c24686b8901b 0x331e0be85008d73 0x4021c2c3851345))) (q (q (w 0x42c61d417382e6 0x1f140a588489993 0x1d6414988129997 0xa4e3e2884910ae) (w 0x33363e0814b1089 0x1cca0a0c1030281 0x20bc0804ccf81b2 0x334e167883c99a3)) (q (w 0x335639183fb0fd9 0x1f1266bc8090201 0xfec3794cd987f6 0x11ec66a83630e26) (w 0x5dc5994cdb88f2 0xfec42b4cdd95d6 0x336438f4cdf8e72 0x338621d875899b3))))) (q (q (q (q (w 0x338e3a2843b0fdd 0x11f423c8429187d 0x336c2148cde99cb 0x1ce41f5880299cf) (w 0x3386670885699d3 0x11e2673cce719c9 0x1d52675c47310ce 0x2002067c733019e)) (q (w 0x19a659c7131966 0x2c605880b70786 0x316205bcaa9092d 0x125425843c393ba) (w 0x33b64c085048963 0x2de440a89d915dd 0xf7a577ccdb19ce 0x29b44264ce7861a))) (q (q (w 0x2ff46734cef90a2 0x52c4254ce785b6 0x2dfc5914cf18f8e 0x2dc4186889b184a) (w 0x2c8e25682db17fa 0x78a5bfc4ad19cd 0x129c26141e381ee 0x3096677884e8987)) (q (w 0x27be33f836313dd 0x1422673c2db07bd 0x220435b4cef82c2 0x33ce16d889e8d6f) (w 0x1b4a4f0c9e10f69 0x31d40424cf595ca 0xd5a042c84d108a 0x310267bc31d0086)))) (q (q (q (w 0x2234620cc3f0876 0xfac3fe4cf994de 0x22c48f4cfb8e66 0x1c7c1f587b2923f) (w 0x1c5c1f5874699fb 0x33fe0218b888e8f 0x2e32680c03917b5 0x1dc0634b8d8072)) (q (w 0x33c5374d038072 0x341e021885c9a0b 0x2f42684cca90f89 0x342e1cc809912ea) (w 0x31a686c28d0db9 0x1dc687c0c30032 0x4fe09f83009a23 0xbea180c07718c9))) (q (q (w 0xa3412642fb894e 0x92e146824a849b 0x27f245dc28d1175 0x3744e949fd88de) (w 0x2bee0eb8afa93a7 0x2622277c46b09dd 0xa345a649898522 0x7e60ff81f8969b)) (q (w 0x1aba0a6c0e70299 0xa342ed46af8942 0x43e250810e8bb7 0x243a4d3c291134d) (w 0x1284358490f852a 0x94614682508d63 0x290a462c28f1189 0xa3457c4a4381d2))))))) (q (q (q (q (q (q (w 0x21d6233887495f3 0x2392329c28d0ca5 0xa342fe48e5851a 0x31962378c928bfb) (w 0x1762234c4691351 0xa3464545d9808a 0x11ae23585fe9353 0x1fd22ffc46f180d)) (q (w 0x11b418847f5851a 0x119e2338af08623 0x1fb2236c0d31561 0xd8c1a54ab19966) (w 0x301e00e84c695e3 0x21642780851079 0x40205ec0bd149d 0x21c257417782ee))) (q (q (w 0x20f44e487e8895f 0x22264e288889393 0x1fb2645c67f19d5 0x12341884c93859e) (w 0x96e0e1825a9967 0x1d6a611cc230f65 0x10c43a04d13810e 0x33d443e4d158f6a)) (q (w 0x20944be8ac099eb 0x202a68bc8231042 0x34661e886d3059e 0x1cc268dca790f95) (w 0x21d23fdc7fb07de 0xfa43db4d1d8852 0xfbc39747b38f66 0x310c4484d1f8ff2)))) (q (q (q (w 0x2154401884b1086 0x348e0228c589a43 0x349641283e91005 0x1d2a693c041149d) (w 0x4d45914d2985f2 0x22ea591cb7117c2 0x11d41634d2b8c1e 0x2b6e1f18ada88eb)) (q (w 0xe6453d86c91621 0x34be0a582509a5b 0x213c3fe83e9103d 0x34ce3d987c49a63) (w 0x2e2269ac0870bfd 0x125a676c31f19da 0x44c6174d378642 0x34ee06c871e9a73))) (q (q (w 0x125c69ecafb0ae5 0x292a69fc1dd1552 0x1712449c1dd1126 0x9bc65f4d4188e6) (w 0x350e42887c10e66 0x14141ab817b1301 0x57c18f80450332 0x2606148878a82f7)) (q (w 0x147c1d68ba310c9 0x2ab26a2ca6f02a2 0x1f0a326c4290c9a 0x15ec2a882a504de) (w 0x112c2d8841e955b 0x99424b80231532 0x32422d8caa904be 0x2f926a3c261050a))))) (q (q (q (q (w 0x11cc57f4d498082 0x6c40ca4d4b9a4e 0x351c143821b01c6 0x1044fd8265018a) (w 0x2514417815b012e 0xa343e082910f16 0x16c26a6cd4108e6 0xe406445b183ba)) (q (w 0x351c0ab8c909a9f 0x6c5d780e29923 0x2ebe06480c30072 0x1c443818cf50e09) (w 0x1bbe3778a208e23 0x22041338631161d 0x203c263802304c2 0x1ff42d8884d0dde))) (q (q (w 0x2ebc03480770476 0x35046a684730e66 0x108c56446ef812e 0x2b26210841f0702) (w 0xf8c1f483dd007d 0x1c3c5048c6699eb 0xcb4456842513a6 0x1f543b6888d14de)) (q (w 0x203c4408631105a 0x3506239886698cf 0x184c03483cf007d 0x107400e83810192) (w 0x29bc6338423083e 0x2b943e080591a82 0x35063778d4d10fa 0x190c15281ef1745)))) (q (q (q (w 0xfdc1368cc10146 0x319c3aa88ad07e2 0x20b43ea876d0116 0x327444085eb0c62) (w 0x1f0402c8083101e 0x1bbc6a68d410132 0x9b446987328ddf 0x1bbe66786ee98cf)) (q (w 0x34c64ec0d90e2d 0x2f0c3f44d418116 0x223416482cf06ba 0x1a43fe8d3107a2) (w 0x21f4064861315ca 0x353441e84730082 0x22b463346ef8dde 0x22c04c87c10eaa))) (q (q (w 0x1bbe6a686ef012e 0x2d0c35b826b0d0d 0x2204318823b197e 0x1bbe66786ee98cf) (w 0x19dc5378adb0821 0x1bbc4274adb90fa 0x16c62d88d3e8ddf 0x242c16483d1007d)) (q (w 0x11e41bb867f06b2 0x3240348aff01c6 0x351e2398043018a 0x1df423c89171151) (w 0x27da6a6c47312f6 0x11cc6a38d4d0522 0x24a45d880e293ef 0x16ec4af4d4782b6)))))) (q (q (q (q (q (w 0x11cc6a385b113ee 0xc4455c825a93ef 0x1e243be848d10ea 0x1c926a3c7870f1a) (w 0x8ec164873510f2 0x24241ae898906b2 0x23bc44687110c76 0x2bfc6a382910b6e)) (q (w 0x2294064802300d2 0x1c464e984730086 0x1be4167830b178d 0x25ec3c4877d0ef6) (w 0x25ee23982910f0e 0x220433f85bb19c9 0x3240118be4978f 0x10c452871117cb))) (q (q (w 0x1c4637785b113ee 0x25124bdc97b178d 0x1c444bd815b1a92 0x1bbc4fb8aff13a6) (w 0xb3c3f5471188e6 0xf44369896912f7 0x19fc01f890b079e 0x279c0648aef00d2)) (q (w 0x1c440b089dd0786 0x27dc57f89d30932 0xf0e23986ef0b62 0x1c46148868b1311) (w 0x27d463f81af19ad 0x2f1e0ad804112ee 0x8ec5e387110efd 0x274c1e187270e0a)))) (q (q (q (w 0x31121e1c6ef13ee 0x283c1cf82bd0766 0x1dc0218893073f 0xf0c4fbc613120a) (w 0x2f1e2dd88148787 0x4026a3c5bb1085 0x16ec69f4d49835e 0x277429281989a9b)) (q (w 0x35461c481ea8a4b 0x154c154816b0549 0x18c421388550fb6 0x29bc36e86b71106) (w 0x16ec69e45539102 0x774132815d092e 0x8e42678d449a7b 0x15445368b990afa))) (q (q (w 0x220431888ef10d2 0x35562dd87c69aa7 0xe240348b690852 0x10401f8d330192) (w 0xa3445e87c3120a 0x25ec41f4d5788e6 0x2be24bdc6d307a2 0x13dc3588171081a)) (q (w 0x8d411c848d1816 0x154c40687731086 0x1a843e38cf110aa 0x29bc21386dd156a) (w 0xb4c17286e0881b 0x1b4c1e883cf0ede 0x2ffa2a9c6d3107e 0x31842a98d5980d2))))) (q (q (q (q (w 0x22345728869084e 0xfa443e88ef14de 0xf0c6ab8c4f007e 0x1a44a14d5b8dde) (w 0x109c63085531abb 0x29bc4468ae510d2 0xfc1f4887d11de 0x2a7e11c8a9e8aa7)) (q (w 0xf0c6ab89050aa5 0x33922a9cd5b0dde 0x9443b04ce59116 0x1ce26abc0e701d2) (w 0x1dcc3ed8c6798ce 0x10941f487c71ab7 0x29bc36e85bb084e 0x351c01f83e9117a))) (q (q (w 0x22f401f83e90dba 0x358611a8ba29abf 0x22f436e8d550ddd 0x109c2128d5a9ac7) (w 0x1b745378d630b76 0x356e1e188bd0dde 0x2e8c4328c310551 0x29d418486470c86)) (q (w 0x355444086311732 0x1ee43d787610f7e 0x337a184c3f707e2 0x16ec398814b11e2) (w 0x29041c081c30612 0x357c1fd807719ea 0xf0c45e8ca30dde 0x1b746ad8d468613)))) (q (q (q (w 0xf0c45e86ef0612 0x24f40d981008613 0x152c0ec821b0336 0x8ec63483810a9e) (w 0x34cc034871f16d2 0x24140208943007e 0x32a449ec7bb08e6 0x125c23987c70852)) (q (w 0x109c6334c698b76 0x1dcc3ed8a6f084a 0xfa4686884318cf 0x241401f4d47851a) (w 0x16ec6348d471ab7 0x154c1e186ef0612 0x31a636e8d548613 0x190c2bd8ba30551))) (q (q (w 0x29d43028327152a 0x1b6c31884291732 0x35541fb83f11102 0x34cc03b8cf50702) (w 0x1ee43d7876118d2 0x328c37784e908e6 0x50c4784a95917a 0x29040e185430a12)) (q (w 0x33d41c08a750606 0x1b741f4803f00ee 0x154c45e8309152a 0x337c6334c698786) (w 0xc2454a88bd1086 0x1bbc2dd8c690786 0xe0c245893c952b 0x348c3d8836310fa)))))))) (q (q (q (q (q (q (q (w 0x1d843d787b9007e 0x57c5d886fd0f7a 0xe0e2dd87c70852 0x193c51185270a09) (w 0xe0a293c15f063e 0xd8c23d88db120a 0x1f1c37e87b10852 0x149c0af8bb10b76)) (q (w 0x193e1468ce48707 0x1492633c1b31a71 0xfa46ad452582be 0x2ec41c1864f18d3) (w 0x2a542dd852702be 0xf0c37785530612 0xa5e14b8a048613 0x1f1c2a884290c9a))) (q (q (w 0x1a1a1c1c28d0f86 0x2e642be859f02de 0x10cc2a8826f15da 0x220436d86cb0c62) (w 0xa344468a6f065a 0x202c3b387cd178e 0xfc1f488110f6a 0xfdc3f845538dde)) (q (w 0x354c5768b991582 0xa34440863104de 0x35143208c548c9b 0x10cc5cc81a31746) (w 0xfa44468a6f15da 0x21f457288810c62 0xb9425b464f851a 0x1f343438cc3140b)))) (q (q (q (w 0x32fc39347678ece 0x9bc14688810c62 0x2a563da85bb102a 0x68c02d81810ecd) (w 0x2e6421982a50342 0x18c4403826f15da 0x17744778a131102 0x29bc446832d0b6e)) (q (w 0x14cc1038bc7051a 0x147c2d047679016 0x2e641528ba30af6 0x1b6c318826f15da) (w 0x201e1fb828d1102 0x1ed465189d90ecd 0xc2454a47678dde 0x131a184c6ef0786))) (q (q (w 0x131a1e1ca5b0046 0x221c29b4bc78642 0x108c6048381167e 0x15444ad86e90e7a) (w 0x1e243c88787091a 0x2f9262ac2910f1a 0x38a5f2c4c7003a 0x2f9462a4d47815e)) (q (w 0x355618483c304ce 0x1d943ff8d531005 0x1fe61e78d1b0ff2 0x270c3eb876f1369) (w 0x1dbc6a247ff8aa2 0x15f429d82ed0fae 0x23bc35d888d0ffe 0x68c0d086cb18c2))))) (q (q (q (q (w 0x18c4152823510ca 0x310c1e547ff9102 0x99c0e187ff1006 0xc74011826104ca) (w 0x107c1c0887d15ca 0x1645378423083a 0x2b8657081989387 0x346e263801d0046)) (q (w 0x15f42cf84cd1721 0x27ec1338d1a9723 0x2f1c1848d551386 0x6c55149c38612) (w 0xc24693861318aa 0x7ac42549c39386 0x70c3ff884310aa 0x8c130826504ce))) (q (q (w 0x107420f8381063a 0x29bc47784230d76 0x7ae4e1830900b2 0x2b82374c5510dd1) (w 0x108c20f815b003a 0x7ac4fd826714de 0xc2436283091386 0x2e5c3488cde83d7)) (q (w 0x108420f83810846 0x98412f80230386 0x7ac47786bb08e6 0x26d43f547ff8612) (w 0x70c29d87d70ede 0xe0418e802304ca 0x108c250841d083e 0x1aec36d85a10b3e)))) (q (q (q (w 0x15ec66f888111de 0x219415281a10346 0x220431887ff04ce 0xfec1848b3f00b2) (w 0x16ec0f58d4b03d6 0x35643fc41eb8dde 0x1b2c630887d15ca 0x184c1c08ca31102)) (q (w 0x14ee0f588bd003a 0x210c5ab8b990fe1 0x107a2bdc76b0f7a 0x29bc211841d0a76) (w 0x14ee18481eb117a 0x1efa3f8cb2700f5 0x9bc3de87c3021a 0x1ce4086caad0b42))) (q (q (w 0x108420f83810846 0x1aec44086db0c62 0x19343df47f991de 0x3a4159849d091a) (w 0x201a326c6910a6e 0x1f0c41887d70ede 0xacc24e857a8fff 0x4343ff85370c9a)) (q (w 0x1b6c31883f7155a 0x43647786bb1102 0x215467889cd1095 0x9bc66c464d9086) (w 0xe0420e84231582 0xc0c32687ff021a 0xfec55a86a10ff2 0x18c4556859c821b)))))) (q (q (q (q (q (w 0x142c21187390db6 0x22041fd84ff083e 0x126429d810d0642 0xc240f588bd1946) (w 0x154414b86e8821b 0x14dc443871e852f 0xa5c211841d0702 0x1f1c3df8551091a)) (q (w 0x14ee14687bd0f86 0xeb42ea8cb910c9 0x180c07582b302a2 0x318420e82ed0702) (w 0x108c11a82390afa 0x223453686cb0db6 0x14ec2a8888114de 0x40c502851e8c9b))) (q (q (w 0x50c0a4819701e6 0x16542bc830309ea 0xa945c8841f0472 0x1a84211835d1732) (w 0x18c436586db1426 0x2ad4537888d033e 0x9bc576888111de 0x20c43eb876f108e)) (q (w 0x14ec32687c3107e 0xa9411c86b08af3 0x13c42aa82470292 0xc0c301853d09ee) (w 0xcb420e841f0702 0x18c435d86a10846 0x2ad4537888d091a 0x1f1c425888111de)))) (q (q (q (w 0x15e4421877310aa 0x108c03d41498a76 0xa343e187c7052e 0x7ac08681490fe2) (w 0x43463486ef0612 0x1ec2086c6ef0b76 0x11e4031867f1376 0xe043de8423082e)) (q (w 0xfc167857a80c7 0x193c3d84149855a 0xc741568c430ec6 0x31841e582e50292) (w 0x223431886cb15ca 0x102c440887d14de 0x22f4651803f07d2 0x1bf40348bb683d7))) (q (q (w 0x2ec44a187b1052f 0xa343de8023063a 0x2b946ae83ce8a77 0x34fc01f853b10fa) (w 0xfc1f481eb0dde 0x107c1c083991a7e 0xc240868533083a 0xfc1cc8ace83d7)) (q (w 0x43453783e307d2 0x15e60f584230612 0x15ee0868d3f117a 0x108c2108d371279) (w 0xfa2cacd3f051a 0x16541cc8d3300c6 0x34fc3778473051a 0x7ac2bd85790612))))) (q (q (q (q (w 0x18e37785bb021a 0x18a086c9cb06a9 0x1dc01f41eb812e 0xd561f48cf50613) (w 0x202c4088d531029 0x1b2c2068c610f9a 0x313c01f440d9102 0x328c6ab840d07d2)) (q (w 0x18c04181eb117a 0xe0c36e8d20881b 0x840f58553114a 0x103400c819d0206) (w 0xe7a0f5c063003e 0x154e2ec838380ee 0x1bbc031840d03d6 0xfa42a9803e83d7))) (q (q (w 0x1bbc206806303d6 0x33e41ae8a1883d7 0x2640f5440d911a 0x275c03141eb80c6) (w 0x22920f5c1eb0932 0x7aa2a9c0210032 0x15ca0f5c6ef0b76 0x2a6400f8a8b0b76)) (q (w 0x7ac03186ef03ba 0x22c4af4579892e 0x278469787528af7 0x29bc2dd857a8b2b) (w 0x193601f83e9117a 0x7c5d8855311c9 0x154c672464f8116 0x16ec327801f1762)))) (q (q (q (w 0x2a5401f83e90c9a 0x19362bc80630dde 0x290404581c30b29 0x10ac651808300ee) (w 0x18c041807715b6 0x1d9c45e84730c9a 0xc022cac57903d6 0x1032327c8f903b2)) (q (w 0x10a456d440d8116 0x1d8c57687b48ec7 0x193c2068cdf00ee 0x2ec40cc892f033e) (w 0x20c00c801f18ce 0x16542dd864d00c6 0x2642bc86ef03d6 0x2674569457980c6))) (q (q (w 0x24c44bf828b01ee 0x16ec010801f0122 0x15ec537459583ba 0x8400f85050a2a) (w 0x165445e803f07d2 0x7ac2bc86ef00c6 0x193606e8d028af7 0x1036537840d12be)) (q (w 0xd5403b85431481 0x141428a840d13ae 0x165445e8021003e 0x7ac2bc86ef0af6) (w 0x7c553435580c6 0xd54206c0210032 0xd562bc86ef00c6 0x106c65d81491689))))))) (q (q (q (q (q (q (w 0x18ec2118ce318c2 0x16dc53788691212 0x316401f83e911de 0x19ac2918c1c8293) (w 0x106c23282bd0776 0x145428b81490732 0x6400f80930a0a 0x165445e8ca30042)) (q (w 0x15e4377806308e6 0x15e4206835503d6 0x1bca031c6ef00c6 0x291c049c0db01b2) (w 0x350403181498196 0x1b2422d406380c6 0x1a457f86d283d7 0x200455880430192))) (q (q (w 0x27dc627435588e6 0x2b6448488e106aa 0xa44409885311de 0x16c21aac0630f1e) (w 0x16ec42b440d93ee 0x10343e280f10837 0x1c4c0d283550a66 0x52441a87d90dde)) (q (w 0x3c6031878f1026 0x1cdc57f842b15d1 0xe44e986130eb2 0x11cc3c7829101e2) (w 0x106a078c0631026 0x215a1aac8750852 0x34f42dd87c51a1a 0x1a457f835510a6)))) (q (q (q (w 0x3c448289431002 0x204c0a486ef08e6 0xda420d40f180c6 0x296a1aac7c50f1e) (w 0x324a1b4c3c315fa 0x200426383d1063a 0x3243098aff00d2 0x2b940d287130072)) (q (w 0xda4133887d10ca 0x1c4a206c78f0522 0xe342e3435586aa 0xf441e78b9b05a6) (w 0x1a44008cc11686 0x184c3ac873715fe 0xd5401c89d30192 0x21fc43e863115ca))) (q (q (w 0x11cc429840d0f8a 0x20d43ec87710dde 0x1e3c14880f10292 0x106a1aac0631082) (w 0x6940a486ef15da 0x2f42206c0630e26 0x10343e2441b80ee 0x2acc3f6440d80c6)) (q (w 0x2bfc0348ac9063a 0x200420680390192 0xa441aa8d4d0836 0x20dc37784730f1e) (w 0x18c07881491082 0xb341c6838486ab 0xcb41e883cf05a6 0x21f44468a6f15ca))))) (q (q (q (q (w 0x214c5f287c5051a 0x210441a87d90ee2 0x250c57f80691002 0x2b82166c90508e6) (w 0x215c011853b04de 0x34f42dd8ac90f8a 0x20040348aff059a 0xd5448280411286)) (q (w 0x52403186ef08e6 0x226412640f181e2 0x52631c862b054a 0x2942166c0df018d) (w 0x22e2169c02d0b86 0x20bc515435583ba 0x203c23787e8870b 0xc7435a841e881b))) (q (q (w 0x2b5220dc02d0132 0x56c132446f8132 0x148e20d8a508a2b 0xb427085c11a59) (w 0x28745158ace8a77 0x25d4016853b092e 0x2c42291c5230732 0x14ee20283ff186e)) (q (w 0x15e6291807706dd 0xd9c47e83951419 0x10c50c86128af7 0xb22cac52306de) (w 0x31c2ca85b1890e 0x148c20685790086 0x131e04e84c68a47 0x108420f843f0739)))) (q (q (q (w 0x264493439d805a 0x165654180c88af3 0x193e03b862b8132 0x148c04c831d0739) (w 0xe7403b846e873b 0x28b4628439d94a2 0x29041b48bd701ea 0x30c06f890517fe)) (q (w 0xb41ce80770132 0xb42e084e10a46 0x288a3b1c36f073b 0x31c0108bff090e) (w 0x1dc0218613149e 0x1034291802d0ec6 0x8ec542439d873a 0xb42e1839c8a47))) (q (q (w 0x1d8e04e841e873b 0x130c18647678632 0x130e35a802c861b 0x2afa1b7c41b06dd) (w 0xdbc528441b8132 0xe721b7c02d0b86 0xdba1cec36f16ee 0x26406184830c9e)) (q (w 0x1fc61b7802d00ee 0x293c0ee80971265 0xe743f8840c8ff3 0x19121cec02d0b86) (w 0x2ff447e8a2b072a 0x121c1ce47f1895a 0xe7601680771a1e 0xdba0f1c24f03c5)))))) (q (q (q (q (q (w 0x16d415c424f873a 0x16d4471859e8573 0x1b2c1c08a5c86df 0xf8c5158581143a) (w 0xe04348439d805a 0x1a431883dd131a 0x122406582b9054a 0x16d40e7826f073a)) (q (w 0xae61168551005a 0xe76116810b17b9 0x253a3ffc31d098d 0x1d643c7827d195a) (w 0x21aa403c24f10ae 0x32c2da8c7516f6 0x225a405c02d01be 0x1ccc4288b7b019a))) (q (q (w 0x3443794831909a 0xf8c4188754907f 0xf5451348318b6a 0xe14418808f0186) (w 0xe164278699005a 0x103601685c30819 0x4c424289b9070a 0xb412785bd0b86)) (q (w 0x1c721c2c02d08fe 0x14543e04485849e 0x1a4c5c780990386 0x134c30381270f16) (w 0x1a6c1c7848d09da 0xccc30a86430cba 0x31d45c0857f06de 0x1f5441688450e1e)))) (q (q (q (w 0x102c1e3884d0fd2 0x240c4c6891910d2 0x9f431886330c6a 0xff442885b514fa) (w 0x384065880b07ea 0x1072093c733005a 0xe6452f836f8176 0x4c406f8755024e)) (q (w 0x93c01684890b86 0x30a093c385090a 0x334396438f8832 0xfd613e8c6f1322) (w 0x12ac41d874f18f6 0x10fc22282c7094a 0x16d409384230882 0xb42de8485005a))) (q (q (w 0xff62e1884e824f 0x49e0938419805a 0x26c31489950839 0x20bc42682b90f82) (w 0xdbc1ee42b9805a 0x93c15c813086df 0xae6093802d0b86 0x20c04d89e90f8d)) (q (w 0x21543ad82c70c52 0x4c424282b91076 0xe4c06f80cb049e 0x49c016848906de) (w 0x12241b78399070a 0x1d3a15cc385005a 0xb1c2da883b07ea 0x25d4598866a87eb))))) (q (q (q (q (w 0x10fc22283f50732 0xb415c84230882 0x10641c28485024e 0x49e169840d09c2) (w 0x20f215cc3ef0e45 0x1bd21c2c6930216 0x11821fac0cd01aa 0xb447684970a76)) (q (w 0x32c38e8a7c8833 0x1e9a220c24f0b6a 0x2dec4c84461870a 0x2fea242c5b518ea) (w 0x2fec3c544ed849e 0x240c2a381c3070a 0x10c44c886310a9e 0x21445bd880f0882))) (q (q (w 0x170c2de85b50eaa 0x4c44dc80df0196 0xb45bb8497049e 0x49c01685c3109e) (w 0x203c2188484870b 0x170c220c75510a2 0x213c242c02d0b7a 0x32c06f89b9070a)) (q (w 0xb412781310b86 0xb435a8488870b 0x28ac18a84188a77 0xb42de81270a76) (w 0x3442204419870a 0x1212220c7550e1e 0x93c098822d07ea 0x14ee51b80c4890b)))) (q (q (q (w 0x14ec01e8485109d 0xe142448b9f1932 0x106401685c3024e 0x14ee41f8716890b) (w 0x170c2de8c750b01 0x3543994629805a 0x282c15486998e1e 0x202e01685c30b6a)) (q (w 0xffc06383d7113d 0x18ec40543d7805a 0x4c44dc86290daa 0x35431b4629849e) (w 0x1cdc38988410f1e 0xf5c017803d0c52 0x12141f184ed1372 0x49c20c849b1646))) (q (q (w 0xb412781310b86 0xb42e1882f070a 0x15e21c2c12719fe 0xb41c283d7945e) (w 0xb42e1882f024e 0x49c1eb802c870b 0x20bc1c2803f186a 0xfa093c02d0b86)) (q (w 0x103461a812712ba 0x1e3c6568bdc870b 0x168220cc24f0f56 0x24644288b7b18ea) (w 0x16d415484858c66 0x1e2c1ce883c89db 0x40c580819d0832 0x107c0118a6717ba))))))))) (q (q (q (q (q (q (q (q (w 0x32c03480bb017e 0x4c42e1871d01c2 0x126c0168483049e 0x120c1b783990c56) (w 0x1ea05fc02d0806 0x120c05f807b8132 0x2fe0168127070a 0xf6457184ed100d)) (q (w 0x1d545058421019a 0x126c6808041003a 0x26451a802f16fa 0x93c2e1871d1932) (w 0xdbe01684450846 0x213a1c7c38f07b9 0x282c1fa82a9090a 0x340419089291422))) (q (q (w 0xdbc38e8c990132 0x170c2118445071e 0x100c27080bf0912 0x49c127802d0b6a) (w 0x1e2a05fc2d3070a 0x130c05f412788c2 0xe142bc80be86df 0x275442c40bf86de)) (q (w 0xb42e080be86df 0xe162da8992817f 0x213a1c7cc9b017d 0x10341ba83730882) (w 0x1fc21cec0bf005a 0x100e01680bf06ce 0x2fb220cc5b1017d 0x106412780c5012e)))) (q (q (q (w 0x28ac1ca83db06a6 0xb405f836711fa 0x20bc2068403092e 0x2fc016840d06e6) (w 0xb406f839c86a7 0xe72220c24f0e3a 0x1c74220840d123e 0xb42de8353049e)) (q (w 0x2ee21a9cc35007e 0x17041a9439d82b6 0x28bc53d4353805a 0x2fc01682f30732) (w 0x3441c2444186a6 0x11141bc87550e1e 0x2fc0168423087e 0x213c1168c750836))) (q (q (w 0x110412786090f4e 0x20ba1c2c41906a6 0xb41c284418b86 0xe143048850870b) (w 0xb42e0802d0b7a 0x15e41a942d385a6 0x2272169c2d3071e 0x121c20d43538642)) (q (w 0xe3c20680bf005a 0xe3e04b8a56870b 0x290a206c1610a09 0x41441387bd0fa2) (w 0x2994600810b0212 0x33b40b2873307ea 0x284505801f00d2 0x5ec06280c70c32))))) (q (q (q (q (w 0x93c09884870086 0xdb41ba837306ce 0x100c16980bf005a 0xe5c1e240a1870a) (w 0x29c453084a51606 0x28401f8c350636 0xdb41b9836705a6 0x28605f802d070a)) (q (w 0x31450a849913ad 0x121c1698043063e 0x30d401f80bf005a 0xf5a050c0a1070a) (w 0xb4c0508a71094a 0xe141b6837306ce 0xe1449080bf005a 0xb601685bd0832))) (q (q (w 0x1d02050c3f50a75 0x220205fc71f019a 0x344c40a424f805a 0xe1619b832285a7) (w 0x9bc3d389b90549 0xf5e1c08670878b 0x1cc4201c26f11a5 0xb4146881d1092)) (q (w 0x106e03b8c448833 0x2c12230c8d30e45 0x36c23d4485805a 0x1c9a261c02d104a) (w 0xa3440288130806 0x36c3824403805a 0x13b61468b5489c3 0x9cc2ed453b8d16)))) (q (q (q (w 0x16c6185802d010e 0x1cc22dac0d90e45 0x3134101460981b2 0x118a101c02d051a) (w 0x189424a833f0d92 0x16c60a585b088c7 0x116a314c02d15d9 0x1fb2315c2bb057a)) (q (w 0x1f8413785bf08c2 0xb42e1828d0846 0x13dc463840e88c3 0x188c185814b0fea) (w 0x18ce016869f0cde 0x11ea31bcbf31009 0xb41b1803313de 0xa3438e853a8d17))) (q (q (w 0x29c482853b805a 0x1b54688853a8dab 0x1b562df85c308be 0x1c2437f89b50e25) (w 0x9bc14687070dee 0x1c742764705805a 0x106413786330c62 0x68438280dd1a06)) (q (w 0x328c31481a50346 0x117c12284230daa 0xb42df84610b86 0x16fc2e184230806) (w 0x1ca406a87068807 0x10664e980938126 0x100e2e1845f0806 0x116c19f862505bd)))))) (q (q (q (q (q (w 0x1dc1ee83df076a 0x170c2df853b0c56 0x170c22f84190806 0x30fc26187148807) (w 0x21f446d89d3104a 0x170c22f828d0846 0x80a201c02d0806 0x182c0c7446184de)) (q (w 0x7aa261c02d0216 0x7ae3128495067e 0xd7c1b081f10abd 0x181431d89190756) (w 0x16dc55a84670dba 0x276453743ab805a 0x282c64483c488cf 0x18ec276822515da))) (q (q (w 0xf16016828d0b6e 0xf140708d030e39 0xa342db863b09da 0x1a621e2c02d0806) (w 0x21c3aa83c513a6 0xf16211840308c2 0x2112230c97508e9 0x103c3f484758616)) (q (w 0xa342118ab512ae 0x2f7c20d453b805a 0x37c04580c28abf 0x157e03b855f0c17) (w 0x1b2458883810a75 0x203c20183c5092e 0x333c40f43c58806 0x207c6a1884e8a77)))) (q (q (q (w 0x91414685b70c76 0x100c1e28633805a 0x9cc0438202878b 0xcac1978b1e8407) (w 0x8b4342816f0d5e 0x156c312855f0f4e 0x168c2d082e30a16 0x1f543aa826f173e)) (q (w 0xf143f484e9105e 0x16dc31d84230406 0x196455a891912ae 0xb4146840310fa) (w 0x100c3198403109e 0x3fc2528572878b 0xf14201880e8abf 0x207c29d83aa878b))) (q (q (w 0x1704146826f0a66 0xa3421187e917ce 0x18ce1e285750806 0x118c0f584a9173d) (w 0xf1431986251652 0xeac4f584ec88c7 0xa342db863b0196 0x6c06243ab805a)) (q (w 0x1abc1d587e88d5f 0xabc2ba81310a0a 0x20c20d840f0606 0x255c33583810822) (w 0x9bc016828d156a 0x19ac1da845b067e 0x18ac31985330846 0x100c1e284630b82))))) (q (q (q (q (w 0x100c4288403101e 0xf1601686048757 0x1022201c47f0755 0x100c1d583bb0c56) (w 0x18ce574873288c7 0xa34211802d103e 0x100c23185bf07c6 0x1dc5f643ab8756)) (q (w 0x16f41d5440387ba 0x2124557873088c7 0x21f433888db103a 0x119c40246d5805a) (w 0x2ba43914467805a 0x1c1621187e119aa 0x2ba236ac4230da9 0xb4402872713b2))) (q (q (w 0x1826304881c8fa3 0x108c3e886d50ce2 0x1fc62dd83aa8dab 0x33ac40e8d350e95) (w 0x2ad443e895711b6 0x1fd63f4802d051a 0x201413688d30e4d 0xa343fa88130e92)) (q (w 0x21c3aa47f5805a 0xa3455a89570bfe 0x2012403c609005a 0x1fd4403874901a6) (w 0x1fc423184230fd2 0x1c1601687048feb 0x108c403c6711089 0x20c611d872c9017)))) (q (q (q (w 0x115c23083811015 0x1f44146870508b2 0x1fc4231828d0846 0x33aa22bc3ab0fea) (w 0x21f446d85b5005a 0xb414684230fc2 0x1fc4231828d0daa 0x115c24b84030702)) (q (w 0x16ac3124403848a 0x14c116898688af 0x28c4de82a503de 0x17b44ab863b02ce) (w 0x16dc14c8af910ca 0x1d2c043826d156a 0x108c23188171046 0x14e016828d0a66))) (q (q (w 0xeac051c45510dd 0x15ac22e405380a6 0x7be3128495067e 0x14c231c5bd1009) (w 0xaec5c140538756 0x236c2dd8cea8ad7 0xa34016842310fa 0x1d2a029c3ab00a6)) (q (w 0x16f4016828d04b2 0x966211866b0702 0x115c12c85bd0ad5 0xeac05184030756) (w 0x1d52051c3ab08c6 0xa3443e8677137a 0x34c3a44259805a 0x19ac1c0825908c7))))))) (q (q (q (q (q (q (w 0x108c2dd84570ad6 0x11cc1d5840300a6 0x11cc20c42598146 0x16e402980a304b2) (w 0x15ac20440538756 0x1e5c60287228147 0x25d41eb882a84b3 0xb468243d78fc6)) (q (w 0xeec23f80a28807 0x1fc440f40a380a6 0x28e1d580a308aa 0x102601683e30c65) (w 0x1fc4029828d0846 0x1c7415440538146 0xeac2dc80528147 0xeae2e1845e80a7))) (q (q (w 0x115e016871d1491 0x334068838f0de5 0x25c52b83f4871f 0x285a1c7c38f0e2e) (w 0x34444ff845704ce 0x120c02983ab0f82 0x1f0422f838f08be 0x83a1c7c0530756)) (q (w 0x8ac3d341bf837e 0x17041c743ab8e66 0x104012438f88be 0x1f1445a8ca887eb) (w 0x16fc1fa815b120a 0x1edc185868a87eb 0x1ec43df8ca30dfa 0x2240644457805a)))) (q (q (q (w 0x21cc0e189b90036 0x16fc130825f0262 0xb41fa84570ff2 0x16fc14884668113) (w 0x37404483f50efe 0x32c1c280530846 0x170c05680a7015e 0x335412c4089871e)) (q (w 0xc402e40a78fc2 0x19bc1a5840f0bfe 0xd8c23d867f12a6 0x1bf202ec02d0616) (w 0x27c02e80ad93a6 0x1edc21187af0ec2 0x1edc69d87bf0b86 0x14c1c785c30f62))) (q (q (w 0x966046892880bb 0x4645a5830f18d5 0x22412c805c861f 0x9643da405d871e) (w 0x2241c7805300ba 0x108c2e1845680bb 0x9940e18adc870b 0x4c443989b90036)) (q (w 0x31406187f900d2 0xe142df802d011a 0x174044838f00a6 0xf7c1c086748113) (w 0x2221c2c02d07ba 0x2d92044c38f13a6 0x330a1fac8ab003e 0xd7c48c863103e2))))) (q (q (q (q (w 0x68c0d083f107ee 0x29bc3028ab51102 0x204c148879b118a 0x1dfc3da87f9005a) (w 0x20542e188050b7e 0x14c21180890fbe 0x34ec3db405d80ba 0x1742e184188113)) (q (w 0x2bc0d5405d871e 0x1dc2c541f184b2 0x118220dc41b03ba 0x115e228845318da) (w 0x108c22fc8070fd1 0x27fc23084678702 0x114c228830f08fe 0x1dc4398466861f))) (q (q (w 0x2e7c22b82d907be 0x114618784a518da 0x11441878907173d 0x18bc1fa430f905e) (w 0x1714228830f1532 0x14c1c7805d0f82 0x14c0f887c0861f 0x1c3a0f8c38f00ba)) (q (w 0x21c40c584518066 0x32c50482a90c62 0x164411280b113a6 0x24449880150a82) (w 0x50c439805916ce 0x1fa41fa8b39005a 0x7c43e083db0976 0xc3c029805d071e)))) (q (q (q (w 0x1a7c631884488af 0x32c40f84790cfe 0x24413080b10286 0x118601683e30916) (w 0x119e0168475069d 0x170421184610fd1 0x1294203834116ce 0xe3c18787c108ae)) (q (w 0x1baa1a0c05300ba 0xe3c3e083410a86 0x196a1a0c05300ba 0xb24112846718ae) (w 0x150c2a083db0b22 0x6c4e982651412 0xb402c80c5005e 0x1f043f484df10e6))) (q (q (w 0x45c10e445780a6 0x115c230c1dd191e 0x222222bc0530f82 0xf8c40f802d13a6) (w 0x2bc054826708ae 0x9fc638846110e6 0x17043e083410506 0x108c029805d071e)) (q (w 0x502054c1f1061e 0x183c1548189044a 0x271424286890c76 0x55c08084df103e) (w 0x6f4504800d0286 0x285c06e82610196 0x2f240168059011a 0xb0c21185c10f82)))))) (q (q (q (q (q (w 0x363e083f510e6 0x2714049802d11d5 0x1644e98a09103e 0x5061338873005a) (w 0x2f240a08af30201 0x1f04161800d0506 0x1b2422d84230b82 0x170431581f10152)) (q (w 0x1741c78053061e 0x117a006c05d101e 0x108c3178a9913fe 0x125c3648b110702) (w 0x17400687c106f6 0x1712054c38f00a6 0x17440780a900ba 0x201a0a0c5c10153))) (q (q (w 0xc3e33581bd8702 0xc3c2c281bd0a89 0x1fa40f88873092e 0x50431580a90846) (w 0x1f0420d805d001a 0x18ac029805d0152 0x203c00684970282 0x34ec654400d80ba)) (q (w 0x1763db87c50846 0x18a054c8b500a6 0x1edc0548063805a 0x1f1400685c303d6) (w 0x2a602987c100a6 0xa940cf82671235 0xe3c24182588283 0xcfc19b8946837b)))) (q (q (q (w 0xed41dd866a83e3 0x7ac0f8845b04b3 0x2a400681bd0c56 0x1abc03481be837b) (w 0x23409880c31372 0x2a4477861b0906 0xb40de8873071e 0x6fe1168a38837b)) (q (w 0x6f425880911a7d 0x6f6054800d071e 0x116c19f83370819 0x7ac31580a904b2) (w 0x1704054c00d037a 0xc3e2df87c0837b 0x1e9a054c0a900a6 0x2a21a0c83d0216))) (q (q (w 0xcfc19b850502c2 0x7ac315825908b6 0x16f4006c00d037a 0x16e445a805c8153) (w 0x17602980a9001a 0x20220dec25908b9 0x1a459641eb87ae 0x16dc17a854d0c42)) (q (w 0xb421186710702 0xcde2dd800c85eb 0xb44408c8b103d 0x17a4061433f8846) (w 0x255c2ff80831612 0x108c3388381156a 0x34c40e437b805a 0xcfc065837b0ea6))))) (q (q (q (q (w 0x34427880f045a 0x2a402e8423014e 0xcde00688d7066e 0xd402b83f11345) (w 0x1a4c10884cf08f2 0x240c0df88db031a 0x18c431a863910e2 0xb4116810b0552)) (q (w 0xcde4ff8336837f 0x7be00685bd03dd 0x11ac13a83f11989 0x18d434182a508f2) (w 0xf8c201433f805a 0x186c1088069188a 0x6fc0d181a1067e 0x20f440f822d0216))) (q (q (w 0x20b43b687d50eaa 0x1fa41928423109e 0xaa20dfc7a70ad6 0x34c40f41418282) (w 0x16ec0df833f8eaa 0x96422e81f100b2 0x340f780a90ad6 0x6fe016805d066e)) (q (w 0x6fc43981f10379 0xcdc0f780a90ad6 0x102458a40a980ba 0x6f640788450ce2) (w 0x6fe40282f51039 0x26e40df888b19d5 0x29c01684970846 0x207c0de87e8837f)))) (q (q (q (w 0x108c0f58b0d05b2 0x16ec2d5862508aa 0x6fa0dec0a9001a 0x11540de81eb0b76) (w 0x108c054800d08b2 0x1e6c33887a4837f 0x15141c080a7037e 0x2a422a8423092e)) (q (w 0x2cec0de800d0b4e 0x34054805d050e 0x1741438c2c814f 0x29e00680a9014e) (w 0x21ca0dec2870355 0x2a414380a70356 0x2d202ec05d001a 0x16e402e40a7805a))) (q (q (w 0x22cc006405d801a 0x16bc498405380a6 0x174006805303ba 0xb4377881e801b) (w 0x176016887680a7 0x11f2054c02d0795 0xb423c40b5805a 0x6fe01684128357)) (q (w 0x103a0f5c02d0821 0xb423d41ef805a 0x966016847683e3 0xf4a17ac02d07a1) (w 0xb41e74337805a 0xe3e016841486f7 0xd2a1e5c02d0799 0xb41a6434b805a)))))))) (q (q (q (q (q (q (q (w 0xd260168348869b 0x25b21a7c02d069d 0xb453743cd805a 0xf460168a6c879f) (w 0x2b9a1e9c02d15b9 0xb447443d7805a 0x102601688828807 0x23ba206c02d0b6d)) (q (w 0xb455a440f805a 0x104e016887c8823 0x94220ac02d15b1 0xb459a4251805a) (w 0x115601686528837 0x195a22bc02d166d 0xb40324459805a 0x1176016887e80cb))) (q (q (w 0x16222fc02d11a5 0xb43524059805a 0xb5601682d488c3 0x23c2233c02d1119) (w 0xb449c446b805a 0x11de016889088eb 0x21ea23cc02d0c05 0xb460c447b805a)) (q (w 0x11fe01685fc88fb 0x328a242c02d0c19 0xb456044b1805a 0xa66016829889bf) (w 0x23122a0c02d0bb5 0xb431f4543805a 0x161601688648ad7 0x22fa2c5c02d0fed)))) (q (q (q (w 0xb448745a7805a 0x11b6016846c8b57 0x29e22d7c02d15f1 0xb466d45b5805a) (w 0x176e0168cc08b6f 0x345a2f4c02d1849 0xb468c45ed805a 0x180e0168af08bfb)) (q (w 0x2bba302c02d0d81 0xb435b460d805a 0x18ae0168ab68c4b 0x1c42317c02d0dd1) (w 0xb44bd4633805a 0x18fe01686ee8c6b 0x3c2329c02d1591 0x2b9417a402d805a))) (q (q (w 0x1506043854081e3 0x191a32bc30303dd 0x12121f9c3f307f2 0x2d21fcc30b0296) (w 0x109c0f8448591ba 0x4940c4466b86be 0x19d62428988824b 0x30a341c097175d)) (q (w 0x14aa345c08d01ba 0x183c6464125824a 0x9a4151452b8c76 0x5142e880f3044e) (w 0x6340c581050212 0x636147863b0c1e 0xfa420988db04b1 0x1a9616482f48d3f))))) (q (q (q (q (w 0x2e5235bc0411765 0x246420846c1812e 0x1ba631d840c8dab 0x7ea377c15d13e9) (w 0x97c00a80b9077e 0x9420fdc09104c2 0x27e406143bf8296 0x37c35147058192)) (q (w 0x1c461c08c808d47 0xa2a3a4c90d1461 0x2f640ca47a5888a 0x28842a88748832b) (w 0x1f4648582f48e93 0x56c4df89f50201 0x1fd604d8c068fe3 0xdfa3fbc30b0c91))) (q (q (w 0x34444ff437f809e 0x202e5ec8198900f 0xd22053c389014d 0xe241c7483f86ba) (w 0x58c0228c46908f 0x216604181ea9093 0x982432c22b0e65 0x73c3e04869850a)) (q (w 0x131e01184c690df 0x21c639b80710f55 0x69a43bc1a50e25 0x69e23886d9005e) (w 0x2cf2238c4c702c5 0x25c64844c7849e 0x1f0c35987b48db3 0x21f61c4833690f7)))) (q (q (q (w 0x21fe3db865f0e95 0x18ca440c87300b1 0x1aec207488381aa 0x80e2188202910f) (w 0x1042444cae50825 0x291420645c98b92 0xdf61be80b29117 0x6ea446c4290355)) (q (w 0x10520ddc0f701f6 0x15c0ea489193e2 0x7560f481d49133 0x17ca0dfc42b037d) (w 0x70c60845f38256 0x227e32c8412913b 0x18120c8c19106b1 0x10a41e248ab93ca))) (q (q (w 0x1b5636a85a2917f 0x19f2462cccd031d 0xf3c2ab850f0a1a 0x1b6c2d085a3078a) (w 0xfac05a450d849e 0x2d448b86d28aaf 0x10ec1e2467d87d6 0x6fe04381be918f)) (q (w 0x104a201c5510805 0x1b52078c2cf01e2 0x1b8405446d584de 0x16e42de80528dc3) (w 0x7fc10f48d38232 0x44c4178c7319a2 0x207c619850c8227 0x14e42e083810ab2)))))) (q (q (q (q (q (w 0x87c0e180850a7a 0x12d4152812b044a 0xf3450986bb0c76 0x2114246840f081a) (w 0x40c416876d0faa 0x1d541338851107a 0x314c3874085909a 0xcfe3aa833f01a2)) (q (w 0xb3c21883890fed 0xbc3fa87e9101e 0x349c06489490ffa 0x1404422833f010a) (w 0x25c526884d0932 0x5f40ba82830eaa 0x214408c883d0226 0x21604b89fb11a6))) (q (q (w 0x5e466841138442 0x2140ff81971342 0x27ea089c11302b6 0x56c089819d0032) (w 0xc2c0d34085810a 0x65e04b85148227 0x86c0d3c0410339 0x2160ad8085032e)) (q (w 0x1f120cbc89109ed 0xccc087433f845a 0x1b040b08b128667 0x9460e782508a1b) (w 0xabc15984f10fa5 0x22462df8afe8fef 0x2d218dc31b0f31 0x234e1bd8799922e)))) (q (q (q (w 0x1baa242c485197d 0x58448046eb850e 0x2376115821091af 0x238e1ae82c90d9d) (w 0x23a620f89b70841 0x1f9c3f28d510fb9 0x206a3f2c7df0fd6 0xc4440247e792e6)) (q (w 0x1bca3f5c8210fe6 0x30841bd48eb87d6 0x23be2078909079e 0x23c640a8ce90da5) (w 0x141243ec2cf10f9 0x24463e48f982b2 0x1e1c659877e920f 0x24363c6877d0f12))) (q (q (w 0x243e078896906f5 0x2cfc5b682911579 0x20843f387ea9237 0x249e021896e8fd7) (w 0x24be16482f5007d 0xd7423385c118bd 0x103c484892f06b2 0x10c06280cb0522)) (q (w 0x249c03b890d012e 0x70c0ee80690436 0x24ce1488412925f 0x170449cccfb103d) (w 0x24be49780770b7e 0x9e014802701c5 0x38c0288bd904c1 0xa604b813f018a))))) (q (q (q (q (w 0x55c04b84a718f9 0x9c01283510052 0x1b6408081570b82 0x132c2628af3094e) (w 0x75c02180c5125e 0x77424d80970436 0x1f94487803e804f 0x24cc2078ae50d76)) (q (w 0x261449c890d0522 0x9c03b80690936 0x70c0ee821b0b7e 0xa60ad81a6804f) (w 0x1612013c21b004e 0x1e2c34c8a0b0522 0x9e2e08026827f 0x246c06c8ab910e9))) (q (q (w 0x1c6c3be80590f02 0x295c49c86d2834f 0x1ff4499813f15ca 0x25c426880f0f16) (w 0x9c33988d704ce 0x16fc10d806903ba 0x3c43f4402780ee 0xfc4c2883d1272)) (q (w 0x86c03482910b82 0x2f1c2df87ff0936 0x25c03b81dd004e 0x4fc0ce878a827f) (w 0x9c1e18253180e 0x86c0ee8077012e 0x10ac1e240278b7e 0xd464e2881e827f)))) (q (q (q (w 0x1f9604e809112f9 0x2f8450a831f0935 0x243e13e86f4921b 0x1d2a280c15d0a01) (w 0x207441287e10b62 0x16c64be87b7100a 0x24be09989970201 0xbd249ec1191309)) (q (w 0x307c39e494780e2 0xa343bb8083011a 0x1dda4a7c77d1236 0x19f24aec28d012e) (w 0x1c6c011877f10be 0x184c034877d0786 0x98406580430192 0xa343bb895d142e))) (q (q (w 0x1c121e1c77b0f1a 0x1a0a0d3c1a700d2 0x1e340d3867d8ade 0xa343bb828708e6) (w 0x1ddc33e87fe834f 0x11cc0d3877f051a 0x1dfc180894e834f 0x34c0d3809b04aa)) (q (w 0x11cc1e182870e7a 0x1e343bd828d0eee 0x16a42a441a7962e 0x8c4e08b690702) (w 0x1df406480691236 0x16f45b680d3149a 0x774375873d0602 0x2504146877716ca))))))) (q (q (q (w 0xa343bb8097034e 0x2db448d8d1c834f 0x14cc3ff877f1596 0x1a43c8828d0eee) (w 0x31406580770efa 0x1b3a12ac7750086 0x121c1648b6d1236 0x32c642835b06ba)) (q (w 0x9543c68a4d0046 0x1dc021877d018a 0x1dd4146877700d2 0x1dec0d3895d15aa) (w 0x69e148828f0eea 0x21212ac28d13b5 0x258a12ac2550b86 0x11c03b8d2302be))) (q (q (w 0x69c12a89fe850f 0x56c5f1892684ab 0xf0e0d389ff012e 0x19f651e88e31445) (w 0x16e43e18d1d0f8d 0x86c24b802d0896 0xc740ce89630f6a 0x33f433e80210046)) (w 0x24c1e187b7007e 0xa340348077050e 0x9540d3804713fe 0x787))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949415999091713996111878),(4,10847144907794660253719),(6,1094496220117393614),(9,14429921343),(19,1121499123834839191),(20,12550791334),(22,1117019163707261025),(31,1753174),(41,1117024664420090039),(44,11677450286),(45,52174511276858908223245567086349860904),(46,36574286124867380446691360),(48,703177750965524787600633831443),(49,1117019163706990689),(50,7159938205905548295119050396401693),(61,15772385499),(62,1116992769656299574),(66,131953946189999),(68,123157785034785),(73,15033565217),(80,10470162465),(81,11807033199941420187680),(82,212523165492200682788326650029407069528578917757329434),(83,4243165518152533000218),(84,1540279456911474758),(86,102265117949968),(88,6936786507619185672332),(89,8117522243524672831628),(90,1585320401054597152),(91,8966153572544257908890),(94,968376736504094875),(95,102265050841121),(103,131951865110561),(119,133055538471123),(120,3800425643785434152982),(121,14905419600110310195234),(131,842269349062697110),(134,8892357580805170086086),(135,32947139636544433371283490),(136,10847144912192706764806),(137,371416772350995155627658633295),(138,1040428282691272873),(143,13893157024),(146,3367551376800435435113348226649338853659590690),(147,93700606493217123155779634),(152,1490998),(156,9150666051479267631279),(159,3579078221850369851421),(160,96720965439677298788204576),(164,1059731987518835362877464117274),(166,30225396254380090710122536),(167,262473513392659557448776220706),(168,123315045737123898500644930),(182,132503365976118),(185,1026919682966642856),(187,1067478468093370536),(189,1135039063264977071),(198,71946493676244855658828510660783128590),(200,7674777888649905578151),(202,623978908149531051570102501518),(203,481939041164967978),(211,11677581375),(213,1585320401323098144),(219,1085492866602901649),(220,15369650290),(221,131953543487662),(222,139100771704989),(223,12765583798203610259485),(230,93694038682141518159069203),(233,102816284008621),(234,2312442301262406305528384630046738),(240,139102919409821),(241,8929264587446643253417),(243,127005875372207),(245,1558296054712647706),(247,1558296054712647754),(248,1585320401323032608),(252,103916131229846),(253,990911227651121309),(254,1103507265045233832),(257,1094443435035156509),(261,13318999609771288756258),(293,1414163272303001642),(294,1414163272303001626),(295,3383358),(296,517946396431958042),(298,15100133439),(300,1585320401323098192),(301,846779545692618803),(320,9335061411529963667552),(323,1058459724167897239),(329,6369300612288459218998474782474287),(331,30907613902407310180356840959578161184),(332,32989308665882),(346,1282437145588709876344517400990511179273355296),(348,927808049665204302),(357,3579060206902842753046),(358,123705595445390),(361,9298140883638609731611),(362,846849518089030855946956030024),(368,126458401571015),(377,1094495120404390089),(378,1540279456911376406),(380,1116978476005138460),(381,1094502817254269082),(383,11806195463339513217041),(384,118209782366271),(386,2028466290842674116885172300431366),(388,12282159190),(390,9150666051479267909830),(391,16711630906),(392,34760233285634986286137366),(397,1058471271926030543),(408,15100985398),(409,32947139713105627036581922),(411,1540278906820018198),(412,129207784546474),(414,1067482319471370445),(415,1116994966062047287),(416,1080990366620311591),(420,1504246261309063238),(421,1504246261309063182),(422,1504246261309030414),(423,1504245711217672206),(424,1080987069696835665),(425,1094503916833038551),(426,8966158060200966676649),(436,8929210523360460988570),(439,601708682971479263127449272524),(440,1026937277300465809),(444,1026944424327389329),(445,1540279456911474710),(446,4868323061667661323153301014970508),(447,72543814259587258091184289),(449,8929260079450915717303),(450,534855082268526168386226962446),(455,1558295504352788506),(456,12470512453668838203410),(462,1035930730847658126),(463,8929260079450915717270),(465,1058470170803388525),(469,16107618361),(470,15089999657227509891106),(479,481917599077490714),(481,932328145657905215),(482,436899746759032864),(485,12617969311018801217558),(486,562984041503260701),(487,436899747295903776),(488,4612231017210124419128),(489,279253966913945622),(491,4464503913093844582425),(505,123314123386405014953541657),(506,133603280773303),(508,2170443156859309931684232843091982),(510,16644841592),(512,72543814313632103021019278),(513,37783396492986989851140125),(515,1121521666105204940),(516,544999332492329016),(518,3539006),(519,3440702),(520,3407934),(521,3506238),(522,3473470),(524,15033671713),(525,846853145309220565352855535686),(542,2515266406971510306941989988876316),(544,1876193),(547,76171182131347190535766170),(549,1094498968896454834),(550,1026942225773822109),(551,1026941125456511118),(552,1080943080708104207),(554,940939013525403965817992208413),(555,1504253408134668358),(556,100953275899619970961244239),(558,3383355),(559,4464548965583262547993),(560,32342381650910976496189482),(561,981870487184031777),(563,436897547735777312),(564,7140032177226189398194071995605024),(565,68723436568618),(566,4612122915973915672605),(567,14698537110),(568,73148646149317538956542123),(570,4612122915973915607069),(571,4243233078742872473638),(572,522480785270915134),(573,36574286124865180886564896),(574,53330005327897),(575,32438814507037),(578,299610809205174960315032666137),(583,194620672491619),(584,194621209362531),(585,194621209395299),(587,15705358563),(588,16242229475),(589,16242262243),(599,29319808829438023770046493),(600,12483674158),(609,3800308532600788828174),(611,34088618950688),(612,1044962121573064870),(617,1621353597059530792),(618,1621361843598065704),(619,133055739773139),(623,4612231017210392854588),(624,981863890114265121),(625,70428415458710187276583054),(626,40046563386632417214437304985979387936),(627,1117024664621220008),(630,1441220604195176480),(631,12987052816778052313120),(640,1062978719843836079),(646,1090000314990772378),(648,20771215915288153484462606280588328994),(649,1639378441399271468),(650,102816284008602),(654,1080994218401956011),(655,122408351372412926619615298),(656,1135039063399170220),(657,37783396492986990253547545),(658,138554237534383),(659,132506923425967),(660,129208119910575),(661,1072111387911689159028580286478),(669,16107962401),(672,27808651491857247890653213),(673,66524144861216),(681,126458200187035),(683,12986944724889504055321),(687,1135043461848539314),(688,13724936101522781667380),(689,921139219441970303187357696050),(693,481918149437308975),(694,1139544311555612853),(695,118209178165311),(696,8486511180284925698087),(697,9298276039463032750258),(700,14765744335),(701,73450656270314461604733078),(706,34088887386144),(707,9298253512116429856951),(709,4243233078743140909098),(710,96218006110353),(711,9298140864396686942298),(714,120960977158294),(715,10884029392041627942946),(717,129207784308911),(722,9150688574425945243852),(723,279249568330498086),(725,463901001410535438),(727,32989308600346),(728,5111746643766496111482519551737903),(730,188022327369750),(731,106394622638968621897580576),(739,1751936541212688390),(740,522480784197009458),(741,1769950939722170374),(742,14315123789751604543522),(743,963869287847886934),(744,1823994135250616326),(745,1842008533760098310),(746,15089887040847405711394),(747,37783396497491139636985912),(748,132505044115611),(749,436883252675215389),(750,3547451),(751,13688047119174080364604),(753,2028448957264014187371642338213922),(755,3547417),(756,76171477310785255069171768),(758,5111781311527983705351631355232316),(759,3514653),(760,3547421),(761,259998239548003133278443110434),(762,11585073225236054728730),(763,14794739135668052885538),(764,3187043),(765,3187015),(766,846820508149126327687409426454),(767,12765628834750780792858),(768,3350823),(769,12322861933837510909966),(770,12987070831177165439005),(771,2914855805465093472273),(772,128657893703713),(773,15100780694),(774,871585959134110393705056444448),(775,3547439),(776,1914089222441812010),(777,118209782169742),(778,14315123807345938333762),(779,2892087),(780,10738704526),(781,3449143),(784,3547447),(785,3383611),(786,544992735422562360),(787,1008892086827352125),(788,68723436552224),(789,4612122915973915475997),(790,13872496542762679066649),(791,309521584070576447957808676896),(793,30789479956497),(794,846824135369716858559388114966),(795,123159932780577),(797,3547457),(798,14647165200672710262850),(799,1117024664419754081),(800,3318099),(801,14942313105852063088706),(802,1040450275608510671),(803,15052993570294320398402),(804,227808473316528056540720521230),(805,12618009843415447429145),(806,118209782194321),(807,120960977658039),(808,36574286084318489246695449),(809,542278793642921171429886263318),(811,1558357077675171922),(812,3514703),(814,3187027),(815,11806195462790361382941),(816,129207382007965),(817,1067478470241165512),(819,1950125162796302374),(821,12986944727088460570656),(823,3383643),(824,3948017612972844769342),(825,15772016806),(826,29319698112930490037305361),(827,3514715),(829,1085496717980950733),(832,309517654397539365418002808861),(834,1441220604195176496),(835,2454431560583041301546289728946210),(837,102814874517649),(840,13651153631026661179442),(841,1396182408629731366),(842,87971265175567),(844,16107307041),(847,4464548965584940433470),(848,3416427),(849,123707608768662),(850,1540340479873966102),(855,11476926618),(856,37480722140563735033741346),(857,34760011924705551143452694),(858,15101305039),(859,132502896615594),(860,284758551601733291994249576486),(861,3449203),(862,4125806661722910743014263376384913609589063714),(864,15772115122),(866,129208053096635),(868,133605831188693),(870,2170465435547780508135207559380998),(871,29319698144468883111936022),(872,29319698112943136233275424),(873,12618090910408166268950),(874,563009333223735355),(875,133605831123122),(876,1139536062601158824),(878,4612122917624927993888),(879,10738581531),(880,56826525286097205461726660409856114694),(881,8966176092743230144678),(882,29319845722928921377816598),(883,29319845736440270149648410),(884,2629694),(885,139100771729565),(886,113643639274789055085649976),(887,1058448728514699406),(888,2028456387322359838346025126608914),(904,1099011912292032595),(910,16644489273),(931,963856088674541596),(932,309521584070549423609117614102),(945,120960977551547),(947,120960977576123),(972,1544788004408262688),(978,76170628665970734161887404),(980,133053121708095),(985,8265105217604838694970),(1000,1860035030454681622),(1010,1135030263950303325),(1011,8634112177563386011744),(1013,40213893525861085607136952157747953686),(1016,8412557569709665632398),(1018,1089991520709730447),(1019,199027308986435),(1020,133605092712631),(1021,1053959968669909081),(1023,1089991520709894331),(1027,14429716543),(1029,76169300311222052193534094),(1030,9298212975316300472413),(1044,1035926881885814886),(1048,15368921145),(1055,1504317179809054790),(1059,12765664862997775466522),(1060,70730646913613845308473515),(1068,1558330689396105298),(1069,16107118649),(1070,8523422700980246069390),(1072,113813011112078),(1073,1117019166458298457),(1074,16106594359),(1075,136355549806681),(1076,1139513521673158810),(1077,36574286084318489246892064),(1078,1094503917638443206),(1079,1080966172868272179),(1080,1116992771199787031),(1081,12215238719),(1082,284755528881373903497283764246),(1083,1116971880478548015),(1084,12618090910408166268998),(1085,4908882922159277873238764220268566),(1086,103367400792108542871592982),(1087,792349331851433204911765389344),(1088,12215238702),(1089,30789479899153),(1090,4685796227187585439156907138277398),(1091,3039294),(1092,2809918),(1093,34088887451680),(1094,12987070831177367224352),(1095,3481959),(1096,132506185285721),(1097,8966153550553756844182),(1098,123159664599129),(1099,309521584070535899066608844832),(1100,2312442300355490579888528234397719),(1101,74962256293719262832951494),(1102,1396214301983711287),(1103,2744382),(1104,1360113478899384334),(1105,1026937277166215368),(1106,1035945575932575886),(1107,1058448728514674830),(1108,6937183316949163745137512682283054),(1109,309521583664748076135027572765),(1110,1080983767806124125),(1111,27808651550416138681237526),(1112,131951864815675),(1113,16980066362),(1114,12483739711),(1115,1085496717980573866),(1116,1040440377856114857),(1117,11142315338119512449038),(1118,12483674175),(1119,4612122917624391122976),(1120,123705125642382),(1121,120957017759892),(1122,747788327911460493904329359374),(1123,4612122911575868964893),(1124,1121530461661241528),(1125,9298248970029465772060),(1126,18740564079054366466899994),(1127,1044962122311065775),(1128,132506184548448),(1129,29319698144469983294652438),(1130,113811198836890),(1131,15772123323),(1132,1441184870067208224),(1133,3514721),(1134,11437260579115939078166),(1135,37782510941179011878223904),(1136,3481935),(1138,579418203821350410166257311776),(1139,3416379),(1140,76170591763467142023053466),(1141,648571678628700176),(1142,1040449725382910154),(1143,542264284430116438528821035030),(1144,6937208072123024050618929030815766),(1145,1441184319573041169),(1146,3481903),(1147,123154899664974),(1148,1062978718233223341),(1149,120409074057386),(1150,1026944424327389391),(1151,11812593819),(1152,12617998506),(1153,3383607),(1154,118209782341786),(1155,8412557571358597644445),(1156,3449175),(1157,3383639),(1158,8929264581400738447502),(1159,702640715096104976),(1160,26599578134329822517215302),(1161,1116992773615460380),(1162,1040432131183337622),(1163,2892119),(1164,3416445),(1165,1008923975952834623),(1166,1117015865104793657),(1167,13892845725),(1168,13893066912),(1169,113811266068650),(1170,1135006073687965820),(1171,113812004266150),(1172,11745362074),(1173,133606032556210),(1174,16309330098),(1175,8412557572458243481754),(1176,12617998514),(1177,3506223),(1178,12550815904),(1179,2892079),(1180,131956429471833),(1181,120409073827982),(1182,8523413693231168676015),(1183,8265082711149895884847),(1184,9597206574),(1185,11745312918),(1186,12550791318),(1187,12617969311017995788313),(1188,113811198787734),(1189,133602676686911),(1190,1094504467595583658),(1192,1139534415481421978),(1193,3383631),(1194,2170458015767001613512579800506382),(1195,3416411),(1196,9150368735829206351897),(1197,309520072249178594676352221213),(1199,1135026963334570077),(1200,1044962120432017583),(1201,1040432130981970062),(1202,1040443126635159694),(1203,7896143326083057901743),(1205,138548934582331),(1207,102816082608270),(1208,1135002774078464046),(1211,12550799535),(1212,113812004274351),(1214,1135030266030686301),(1215,129206173802669),(1216,16107552831),(1217,1080987070167130256),(1218,1040455773099507878),(1221,120410080493651),(1222,3383667),(1223,9298154412583192723617),(1224,37783211921947516931080224),(1227,102816753819802),(1228,1094503917571063974),(1229,1094503917638443174),(1231,9298276025712023183453),(1234,9298240006267967332527),(1235,11806461172968749006865),(1236,11437499272096421175318),(1237,837748151007264784),(1238,10334953487),(1239,3416435),(1240,91277847263391892178780174),(1241,121510666354899),(1244,16643465271),(1247,842269349196808334),(1251,120960977617083),(1252,827016490278240970144882221073),(1253,1085492868750647503),(1255,123155704971322),(1256,13208332681418425950255),(1257,1286289),(1259,15772434587),(1260,1117012560865607769),(1261,15101018170),(1262,15772434575),(1263,12483035194),(1264,8265123232005697019962),(1265,9298001285247925452954),(1267,1139543212648317098),(1270,11843088949288446083094),(1272,3481963),(1273,103915594293390),(1274,96218677321870),(1277,103366643802266),(1278,12322906976431257542726),(1279,1491007),(1280,810743601982406719),(1281,12550815914),(1283,1058466323049865370),(1284,131951059410991),(1285,131953073455153),(1287,1035946125889749142),(1288,1094495120404332698),(1289,3449191),(1290,1040449725315760270),(1291,12617998496),(1292,13960339611),(1293,8412728729038447386839),(1295,11812593824),(1296,103367622207080622914215958),(1298,1085485721589465289),(1299,120410617782426),(1300,1080963428250878096),(1301,1026944424662982860),(1304,13872496542762007986201),(1305,113643639274792352479641625),(1309,284361177655804617240852458975203653532041354454360098),(1310,113813011087535),(1311,126456253759655),(1312,1035928531555958934),(1313,247607957310063223078939590662),(1317,1094477526070509718),(1318,1094477526070542490),(1319,118210050842766),(1321,9298240006267967611082),(1322,554663635456630103686543179916),(1323,15100756113),(1324,1103503417425625244),(1325,120409141239978),(1328,76171292834334579537576138),(1329,1094498968963555482),(1332,1094498968359362743),(1333,133056142303399),(1337,114363102486726),(1338,4612122917624525439038),(1339,127007620407462),(1341,14765744338),(1343,120409141239986),(1344,7505387856700126030729720984199195),(1347,16617195862012337906097615151594356742),(1348,32342381650910976496230442),(1349,134702725243050),(1350,123153624793184),(1351,1040449725517127830),(1352,2028466291749552967052931537059858),(1353,1013413832088191132),(1355,114363102445713),(1356,1099011914909311159),(1357,113812004118673),(1358,120407261945998),(1359,11806461176816637050897),(1360,10738581527),(1362,120410617757883),(1364,1094503914618151066),(1365,1085494518957400233),(1373,9297942706013082640430),(1375,120960977207450),(1377,108202661326189092844003375),(1378,614091710584585833374241325254),(1379,10335928353),(1382,11677728814),(1384,75264635327072509407690920),(1385,73450729886136926427529384),(1386,13892796566),(1387,13893189830),(1391,10335993889),(1393,1040455772025569454),(1394,3514711),(1397,1094503917571096746),(1401,1121523315976364201),(1402,1121529913046130869),(1403,127008962691278),(1405,8966135536155247419546),(1407,136354475982937),(1408,127008761258150),(1411,1080992019110232231),(1413,1121529911972389045),(1415,11806353090426855424025),(1416,9298276039463033012434),(1420,891425031574011810672575840326),(1421,16979968046),(1422,1089973926376063130),(1424,15839617250),(1426,8966203116541158547657),(1429,2908499),(1431,111613048217754),(1432,623996742166823858302160109778),(1433,1094504467595583690),(1437,129205234262173),(1439,11677458456),(1440,1711436585663037499),(1443,824254950418817166),(1444,1089992070801309908),(1445,1094477526137757862),(1446,37782510941183409924735008),(1447,8560329705972183711912),(1448,1089973376687325334),(1449,1085496717980852429),(1451,1441220604195110944),(1452,1062978719843696715),(1453,129758144315567),(1454,34760417753075723381891134),(1455,130306826453197),(1456,129758144454826),(1457,66498742345067553988231308),(1458,1094478076094898330),(1461,9003105606939157643476),(1462,123156980039743),(1463,113809990828177),(1464,1044962122311327951),(1465,113810192154769),(1466,1040449725382910150),(1467,127008023118031),(1468,9298140877039728304144),(1469,138554572505149),(1471,74962256293718162583183510),(1472,14020088512500852293692),(1474,127006881923177),(1475,517249969341432039186687935647780430217282),(1476,129206576603278),(1477,1058460275534569670),(1478,13624410257),(1479,11437499272096421175334),(1481,123314123386407213708361757),(1484,11806479223652149010464),(1485,14315123789751940145186),(1486,117659959296154),(1488,8892398125847945208020),(1489,14905419600110645796898),(1490,851283146058317978),(1491,102816485294234),(1492,9150404814659709632569),(1493,13651153631026661310546),(1494,1094503917571219669),(1496,132502896590993),(1498,119861331804371),(1500,1035927981598785678),(1501,1058472368484507790),(1502,1085463728604979342),(1503,123705595478158),(1504,123707608768654),(1505,114363102445743),(1506,1544801199621603384),(1507,8929282597998741119130),(1509,13355929156954645700650),(1510,96218677100583),(1511,819754099772031039),(1512,8966144560948835467414),(1513,100066027626524),(1514,1058470170803527855),(1515,1135011021960085660),(1517,14698152078),(1520,1040455773166624934),(1521,6899906535768877908119),(1524,119852807692343),(1525,8523413693780991590574),(1526,1094498968359354550),(1527,1040432681274695830),(1528,96218408771726),(1530,8966135553749580988598),(1531,1630427866859126826),(1532,1089973926376104090),(1534,125908511481958),(1535,8929260061856581927062),(1536,2029358041783033077782),(1537,96768768688143),(1538,436899747295846425),(1540,990912328639144093),(1541,13355929156955920621615),(1542,1094503917571219657),(1543,8523233530552564129959),(1545,614090803558139179633424580776),(1546,76171477315281164491440278),(1547,6863017556719449718934),(1549,15053101674829869383732),(1553,1117010367815032890),(1555,136354474958935),(1556,9298212923638247186507),(1557,963883576465236046),(1559,11812593830),(1560,123617277286604795088936994),(1561,9298167934925336166493),(1564,73450914556265487358607560),(1565,13208386729564038815782),(1566,8670996655768945770638),(1567,9298086833846011830353),(1568,76169927396920719559073873),(1572,9150666051479267508390),(1573,11745362077),(1577,123706803404945),(1580,1058472370632253582),(1581,8634098664021563957402),(1582,846818694760842776950768074774),(1584,206716307021912),(1585,13355924648408021327914),(1586,3357663246472329019406),(1587,132503433502889),(1590,8412728729038313152669),(1592,124806650757288),(1593,8412557571359201657000),(1594,1135040163111444597),(1595,9150566931049000927325),(1596,111613048217770),(1597,1099011914909573335),(1599,842273747780321437),(1600,1099011913835569335),(1601,1040432681274720431),(1602,13960339627),(1603,69823878640316744065187990),(1604,1040449723772100783),(1607,1121521114201645228),(1610,133605361377451),(1611,1843224),(1614,85768416796700),(1615,98967590600728),(1616,927840490828922958),(1618,8265123242997524987979),(1619,118761685925911),(1620,67706708632200790344679456),(1621,96723363809133160227602464),(1622,9150620988537844391975),(1623,842273747780321434),(1624,2535548817784198423396314847182882),(1626,13872496536165609562167),(1627,13208332681419566997542),(1630,111829881506892948957519927),(1631,11806461196059500052505),(1634,72538648572195291275821096),(1635,1058470169930997930),(1636,108203104088588605979025455),(1637,9150639005135377129515),(1638,1080992565912002603),(1639,16106922017),(1641,1080990360245231687),(1643,981883686357368922),(1644,1116994968679555130),(1646,1094503917571096749),(1647,1135043453861503065),(1648,9298275991627162722397),(1651,1040450275608486038),(1652,1135024762163830873),(1655,129207784521915),(1657,69823878775441777262977166),(1659,14698545359),(1661,131955757424729),(1662,963872581348958266),(1663,15772287183),(1664,14698152081),(1667,1040456872678252694),(1668,74961665795172143097921568),(1669,133605361377430),(1672,14429905056),(1674,8043618171438351753274),(1679,1035945570160394329),(1682,9298167937122211668057),(1683,118210050842799),(1684,1117015863359905820),(1685,15975362285431414972430),(1688,1117024664017354841),(1689,9150593984536695742522),(1692,100617126535337),(1699,1008927825250754704),(1700,8892357563210970554536),(1703,10335994001),(1704,111829881547431942942285874),(1712,122105972343534686463975458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c071808b1291 0x9540d383c3008e 0x7c4b1855284ab 0x3214027819a8787) (w 0x21ea33ec9630232 0x164401f8c331516 0x1a0e1468af50b72 0x404341802d103d)) (q (w 0xb8415e82bf0736 0x8645e189670592 0x138c5d881ad009e 0x8c18e8923033a) (w 0x19f424b88a50606 0x274c1e188d514ae 0x2d1c0348077050e 0x13c50c42bf808e))) (q (q (w 0x252406382e191fe 0x69c0238255057e 0x25140d3425593fe 0xafe14682550f62) (w 0x2504146896f0f61 0x2f8c12a81a702fe 0x1ec415f809702b6 0xa340d389ff04aa)) (q (w 0x95669c8100834f 0xafe1ad833506b1 0x88219ac4bf160d 0xe0405444bf804e) (w 0x22e44858c810592 0x21ac65086310a9e 0x99c141827f197e 0x3640ee806307ea)))) (q (q (q (w 0x1c8c11d846d0e8a 0x170c3f087dd07d2 0x1fbc0d385bf0fda 0xe6460444e38b76) (w 0x117c21184290fbe 0x11b43a283f504ce 0x1c8c0d383fb0476 0x1f843f787ed09c6)) (q (w 0x138e2df85bb0b86 0xe544e58a730219 0x1cda33ec2db0c8a 0x157c33e868380c6) (w 0x16ec1f18aff03ba 0x24c36747058b7e 0x130401f8a4b00d2 0xd6c50a86d70592))) (q (q (w 0x8c1ae83771396 0x7742af8c850036 0x1b92367c5bf0b76 0xb242608a4b00d2) (w 0x28541ad86d7007e 0x8400c835d1396 0x1b3c1328a190fca 0x16fc2dd81dd0abe)) (q (w 0x1a0e2df86830e0a 0x1b3e6428a1904c9 0x222a341c6830e51 0x1b3c13383770126) (w 0x774411823b07ea 0x3202372c6830b7e 0x19f44e583bd0766 0xece0ee855f0d9e))))) (q (q (q (q (w 0x1b3c133835d0909 0xfec06c81dd07ea 0x16431d82fe877b 0x2d438989790d12) (w 0x99c1ae83770a5e 0x3641de83f50d9e 0x119a17fc5bf03ba 0x2bfc17f40d781ae)) (q (w 0x1a0c2df85bb0766 0x2dc36b42ff8dca 0xbfc36789cb012e 0x16fc2dd81dd0abe) (w 0xbfe0d385c309c6 0x1fa21d9c6e90545 0x99c44542ff85fe 0x2b1c5a583f5044a))) (q (q (w 0x280c1fa82570036 0xf64534425783ba 0xef61ad88a5092e 0x151c57d84ab0201) (w 0xd6c1de81170982 0x2aa40ba801b0046 0x77412b8097149a 0x31c4495425787ea)) (q (w 0x29340ba892f077b 0x12160ff813303ba 0x7742a385a90b0d 0x31c40e98a3e89c7) (w 0x641ad84e30982 0x4cc0ff84850042 0xfd412b8223043e 0x74e0d382ff03ba)))) (q (q (q (w 0x87c111848516c9 0xfa40d5425783ba 0x121625f821c85ff 0x4020bbc4a902ed) (w 0x56445b43bd877a 0x138e0a986b6897f 0x2f1a297c649034d 0xa3432f455f8136)) (q (w 0x16a64aa81a68b0f 0xfe22edc28d0bb5 0x39c0a743f9851a 0x17ce24f85f2829f) (w 0xf0a324c28d0da9 0x25c1b440198032 0xf0e04b87f086d3 0x52232fc2911955))) (q (q (w 0xa442954149851a 0x19f614d8a3a8a57 0x1a0e1ba803d06ad 0x130a031c57500c5) (w 0x1041e14295852a 0x130e2ba85e88787 0x17ca2f4c09d0a29 0x16f440c46b78342)) (q (w 0x176118805c8d9f 0x198e430866306ad 0x2c236ac0870e95 0xbdc19a40b18022) (w 0x2014101874a85ef 0x1d1a101c8250f6e 0xcd62338ce9118e 0x19fa372c1a50e0d)))))) (q (q (q (q (q (w 0x31041e746e9849e 0x10a4393470588ce 0x2d40f883eb19d2 0x8ac4454747878e) (w 0x7ae1c081ea8eeb 0x1eb23bbc5211641 0x209442b87390c5a 0x1c7c11d87c48ef7)) (q (w 0x1fc611884088fbb 0x205242fc42b08bd 0xcfc3c948619852 0x1e9c116884e867f) (w 0x238e11684ec9173 0x1fba495c14b18c5 0x9f43e349418852 0x1f7a4a7c96b0e82))) (q (q (w 0x1a1c2f949419282 0x6ce0d98d4892ab 0x7c24aec2cf0151 0x135c21046178c2e) (w 0xbc14a44d7883e 0x198c02c814312d3 0xb0427f8bd50a12 0x5dc28443138626)) (q (w 0xdcc642417789fe 0x198e038872e89ff 0x6aa4b5ccd30fd1 0x198c3d1496d999e) (w 0x162331c95d06f6 0x282c2c247a39772 0x2d41b0815092df 0x59c0a741518356)))) (q (q (q (w 0x1dc10f414f8496 0xbac0524167844a 0x272c5398a24814b 0x188420642eb85ae) (w 0xed447e8b7492e7 0x16ba4bac2db0c8a 0x33439b49798296 0x21c13685ae92f7)) (q (w 0x208c06d8712930f 0x1d6406e87129313 0x265611d87169327 0x13c20e6c0730399) (w 0x2c3a193c327065e 0x1a12197c7371372 0x15ac2d386310412 0x826137814b049e))) (q (q (w 0x13c638b80d30e51 0x13c406c80cd0e95 0x26861f48466933b 0x141a4d1ca1915a9) (w 0xcda0becbd702fa 0x303416345079112 0x10a434f49b5975a 0x35e1b180d6936f)) (q (w 0xefe04181c3077d 0x1d42443c8870a79 0x163a3a8c84304fa 0x163e29e85390712) (w 0x131a4ddc3e90151 0x1d1c40f49bd9416 0x2b941bd49c191b6 0x271607783e09387))))) (q (q (q (q (w 0x19424e6c1dd0895 0xc7c5ad4651912a 0xe76022839c912b 0x2756211841f12bd) (w 0xf0a4f2c5bf0ea9 0x2f4c3a0873d195e 0x843a7828d0522 0x3dc51449e98046)) (q (w 0x25c5d383c293d7 0x16b463c49ef82b6 0x1cf22d6c94d15d6 0x253a4fbc74113de) (w 0x35824fcc26707ea 0xb8c314888b0a3e 0x293416380590e82 0x27a418c839712c6))) (q (q (w 0x107c6198023003a 0x1d3c211895f0132 0x1d6c3a1873b0e9a 0x1d642e1874b00c6) (w 0x1d542dd89f913ca 0x1d2c22f871685c7 0xc664f287590b86 0xb8c3aa85bb13f2)) (q (w 0xa3414889f685c7 0x194438b49e98e9e 0x99c14581f900ee 0x16ec17188cb0b86) (w 0x27a44f287590eaa 0x1b6c3f2859c83f3 0x14144c682610a16 0x122c24d853902c2)))) (q (q (q (w 0x24c40e18c731556 0x232c3ab875b03f2 0x18c2dd89e905c6 0x27943ac85c30e96) (w 0x24020fcc74f0eaa 0x27520fcc1f902ae 0x7e41338b810fca 0x16ec3ad824f0db6)) (q (w 0x1d643aa85c30e96 0x27a4171875713ca 0x257c04c89d483f3 0x1d542dd85c30e96) (w 0x167417c862e8b3b 0x170c3a589e50eb2 0x27a417187570eb6 0x1d542dd81f9129e))) (q (q (w 0x27a418c875483f3 0x99c130894e85c7 0x8d427785108633 0x222c33f81a30342) (w 0xc743a2824f0b0a 0x16418c82e312be 0x84011801d12c6 0x1cec3a6806303f2)) (q (w 0x1d2c4f287590e86 0x1d542dd875b0b86 0x27a444541f993d2 0xb8e4f281f91226) (w 0x1d9c3f28b2f11d1 0x257c1718267129e 0x170c3a585bb0846 0x2f2c3a242e38eaa))))))) (q (q (q (q (q (q (w 0x2e8c1ab84e50c86 0x150c350835d033e 0xfc41fb8411078a 0x58402c8753079e) (w 0x50c0ad801b0046 0x1d643a1873b0e9a 0x1cfc4f485c30e96 0xb8c4f281f91226)) (q (w 0x16ec4a7875b04ee 0x253c13389010eaa 0x244c44587550b76 0x32744f489e503f2) (w 0x7e63aa85c30e96 0xb8e262813d1891 0xc6604580390181 0x131657183d917d9))) (q (q (w 0x27ec1e1815b1749 0x2f8429681908787 0xb1a0c8c2db16e2 0x254c1a444e5857e) (w 0x10c67945118cfe 0x37418c459d894a 0xb6c5fe84e48633 0x1e3a272c645072a)) (q (w 0x148e39e871b0a46 0x1f7239dcb810f1d 0x1aa431d82ab061e 0x56c3df80bf18c6) (w 0x27e40cf89630286 0x69c1468c2f0082 0x164c08c849b0916 0x1aa64ff81190ce6)))) (q (q (q (w 0x50c102871108c1 0xfd404b8a4d13c6 0x1e240d3830b03ba 0x22f43c68431092a) (w 0x164c24586a90e7a 0x2732230c9ff0522 0x22f43c681dd0602 0xd0c4c246a98522)) (q (w 0x1d3608c8711834e 0x26143a7c0131911 0x118435487538232 0x69c1a1840b13fe) (w 0x69c1a1875288c3 0x170c57f85228ea7 0x11843a9878b0b7e 0x331c63947578522))) (q (q (w 0x45c36088d702c2 0x1014291475b8f0a 0x16a41c2878107c6 0x1cf421881a70616) (w 0xe1640380cb0522 0x1be41c2875b0f11 0x884527802f0072 0x22f43ab801300ee)) (q (w 0xe1623082910ea6 0x88453589c507bd 0x195a291c01300ee 0x235c35f897f0cee) (w 0x87c64381c30a7a 0x22f410a86c08b53 0x142c47c8c8e8caf 0x28cc2d183030f1e))))) (q (q (q (q (w 0x19dc36586db03de 0x70c29e86bf131a 0x89438d86570446 0x25c4252848b0b52) (w 0xe2424d873d0862 0xe1445e85230efa 0xa4420585930a66 0x256418845a988c2)) (q (w 0x1c6c36081c3004e 0x148c3be85a900d2 0x122c148840b117a 0x118429983850936) (w 0x14cc1c2849b0a52 0xc46147813108c2 0xf0a1c2c49b0ea5 0x19cc1c281dd125a))) (q (q (w 0x1bf2230c119011a 0xd3c01887c1177a 0x19dc2ff800105a2 0x318c1c586a70cb2) (w 0x1044b181431512 0x1efc185874d0916 0x1ebc3b08119034e 0x19cc3a7803f051a)) (q (w 0xc604f811908c2 0x1b9c036806f0001 0x6aa000c38910ea 0x2db448d88db01b2) (w 0x6c6318bc10d4e 0x1aa418081430916 0x102c299894b149a 0x22f4046871b034e)))) (q (q (q (w 0x241a036c2910f12 0x1dc64380f502ae 0x246c000438b8026 0x32c06f800196da) (w 0xa3412b80c30f1a 0x1c6c3ae8779013e 0xa443be88bd011a 0x1de414680008a47)) (q (w 0xa443be871b0eba 0x1e3c11d87488003 0x1df438d80010b82 0x2aa403640018522) (w 0x1be406a80010f1a 0xe2c291806913a6 0x1e1445e808d0e36 0xc4404f82910062))) (q (q (w 0xa44566400193fe 0x1edc06f8c4a8063 0x4214803108c2 0x6146831113fe) (w 0x274c0658cfd052d 0xfc0d389291286 0x1045df87b7120a 0x1ef445a808b051a)) (q (w 0x1faa036c001051a 0x9c3398aff005a 0x99403481c30436 0x56c5e08a4d1286) (w 0xa5e693808d0082 0x27fa083c10704c9 0x4205806d052e 0x14bc4d688ae80db)))))) (q (q (q (q (q (w 0xc46070858c852f 0x195434d8a131631 0xfb41f7834f0c86 0x12340648113005e) (w 0xe2414b842d085e 0xe2e0d3830b059e 0x6521f6c2cf0d65 0x25c4fd82650436)) (q (w 0x1b42c9804102b6 0x6561478131128a 0x1f742a5854f0bad 0x7641c08c230f8a) (w 0x40414b887b15ea 0xfc63384e3059e 0x102c03480770176 0xa343dd88b5034e))) (q (q (w 0x10be0ec844a885b 0x1edc15585c10fb9 0x6d433c88e50c76 0x20c47f85ff033e) (w 0xa340d383431286 0x1ef421684e9129e 0x253c205828d1a2a 0x32c0368593032a)) (q (w 0x13a424b81a70616 0x65414687c10002 0x11860af8bb0885b 0x38c146819513b5) (w 0x10b43df806d08c2 0x10b614681950f82 0xc3a230c5c30f6d 0x14a60ca830f851a)))) (q (q (q (w 0x67c2988305107d 0xaac26684cf0f82 0x14a43e287dd1156 0x257417a83a700de) (w 0x17c44a9890b00c2 0x1a2433f850b0c76 0x33f40d5895b0d02 0x34543a087b90ec2)) (q (w 0xfc167894f0816 0x22d42c9842d1a22 0x2fc0d380010f7a 0xa340ca871f00da) (w 0x1860ca828d13be 0xe041c48a0f0ef9 0x1e22036c1a70686 0x1df414586b911ae))) (q (q (w 0x40c08e839f01ea 0x87c11081c303ae 0x69c1a1840b00da 0x22f414887871102) (w 0xe8c2d1406d8a66 0x19943c4891902c2 0xa5c19b83030616 0x15bc3be82cf0712)) (q (w 0x22f43c381a700d2 0x1cf4218859312e2 0x14cc24c80610522 0x5f446b41958002) (w 0xe2c18187890036 0x1df41678389052e 0x3240368a410026 0x69c2998499032a))))) (q (q (q (q (w 0x22f400087871102 0x10c42c987790f06 0x184148873d0e36 0x1e3405b86a880db) (w 0x2de45e82911102 0x184000840b00da 0x1b603088bd012e 0x69c1a183830ef9)) (q (w 0x2dc29982911102 0x184214803082fb 0x99c013873a8063 0x24643c48b3b0d82) (w 0xcdc1f686650616 0x1e1c167888100d2 0x5f41c481a70522 0x22f4036808d016e))) (q (q (w 0xc4205800100c2 0x5f41e380310a46 0x220445e806d011a 0x102c148800100c2) (w 0xc624a89d68003 0x18614680970f85 0x215400085e91021 0xa343e182910f1a)) (q (w 0x662036c84d0b76 0x1040d989fb04a6 0xa343e1883303ae 0x1ea4426806100da) (w 0x184148878c80c3 0x1b62df884c80c3 0x25520cac0610dd1 0x7d40b583af05da)))) (q (q (q (w 0x222c26384090c4a 0x6540d580b5065a 0x36403087d70ede 0x18639a83fb0476) (w 0x186030806d10a5 0x119c21283610c8d 0x236c33583f3079e 0x8dc263406d8826)) (q (w 0xfec33a416b8346 0x20820cac0d90476 0x18642680610b86 0x231c44585ef0149) (w 0x8de21d84130c56 0x842129c22b098d 0x8ec27642978462 0xe0e1f78946860b))) (q (q (w 0x4fa0fbc1f71229 0x8c1ad413f81a6 0xeb4116888a8717 0xfb617685f28747) (w 0x1422216c11900c5 0x2e2a218ca3d14d6 0x7640d9436786ce 0x312284cc8303ce)) (q (w 0x282445d40b18162 0x72c1c3853c8a47 0x1aac35685c70c7a 0x5bc09585130d62) (w 0x63c2d382e9000e 0x223c206860f1876 0xcac20889af082a 0x137a0e5c48d032e)))))))) (q (q (q (q (q (q (q (w 0xaf4175427384e6 0xe1e44f89fc85d7 0x25d4006843f06dd 0x32c295865a8a27) (w 0x116603b80c308b2 0x169a294c99900c1 0x1852297c5af053e 0x962213c425084e)) (q (w 0x274c27842598a22 0x1e418c44f18126 0xb1c16b8a968633 0x604125451186e2) (w 0x1e9a2a5c1cf171e 0x204a2b7c73300e2 0xcdc1c4872707de 0x240c2f2433785ea))) (q (q (w 0x7f625581fc8b53 0x92a2a6c54d00c1 0x26449445d79486 0x17a603884f08bcb) (w 0x11e22f8c0010f8d 0x2a441a545ff8aa2 0x73c113814e8c7b 0x11443f4414f8252)) (q (w 0x19564a6806088a3 0x1821ccc39900c1 0x76c03041d983b2 0x15a62b4806083b7) (w 0x1822a3c54700c1 0x152403045458a8a 0x125624a80608a93 0x18224dc5330935)))) (q (q (q (w 0x1594030453f8a7e 0xe561ca80608acb 0xe821cbc39700c1 0x77403043a18a66) (w 0x159e2b3806083bb 0x126232bca1100c1 0x298c03044998a66 0x19e658880608cb7)) (q (w 0x182340c94b00c1 0x2c2c030469b9552 0x1aa659880608d4f 0x182355cb2500c1) (w 0x1b2403046ad90da 0x1afe36b80608d67 0x2d22364cb3300c1 0x2dac03046d78a66))) (q (q (w 0x1ba656980608dcf 0x18238dcac500c1 0x14cc5ff473597ea 0x1cf62998b508e77) (w 0x2fe23a4ca6100c1 0x15cc030474d8a66 0x1d3e61c80608ae7 0x31d23a9cc7b00c1)) (q (w 0x2a6403047578a66 0x1d765a580608eb7 0x1823b3cc8100c1 0x3254030476f97da) (w 0xbee17d80608f03 0x182179c2f300c1 0x2bd4030478397a2 0x15b62b680608f1b))))) (q (q (q (q (w 0x182225c44b00c1 0x305403047a995d6 0x1f0e29988a88f7b 0x130a3ebccdd00c1) (w 0x14cc2f644c38a66 0x1f9668580608bdb 0x18d23f5c5330fe9 0x15ec03046358a66)) (q (w 0xe7e299839e8af7 0x78a1b4c53306d1 0x1fe403041e38a66 0x1fe629987fe8feb) (w 0x182006c00d00c1 0xdbc03043f587ea 0x157e299855e86df 0x11c23ffca4d00c1))) (q (q (w 0x266c03044718a66 0x20465b28060900f 0x182286c5330a19 0xef403041d383a6) (w 0x95e12b8060877b 0x3ba410c5331639 0x80c03040ef8a66 0x20ce299890c8407)) (q (w 0x135a41fc92d00c1 0xd5403044d78a66 0xd4e1a9806086ab 0x182426c89300c1) (w 0x10bc03045ad8b5a 0x214e4da8060885f 0xe12018c03100c1 0x131403043858a66)))) (q (q (q (w 0x13962728060898b 0x10c242ac9cd00c1 0x142403044318a66 0x14ce37180608a13) (w 0x1f02030c51300c1 0x32c26345139162 0x2176023885c8dc7 0x1edc04f84550405)) (q (w 0x104448c895711ce 0x1d2c41288050002 0x201400088248407 0x93c31880a290db) (w 0x17b643685ec90eb 0x218438a86031049 0x6e41e146038fde 0x25c482874d0732))) (q (q (w 0x31c42d6852490c3 0x1043778bb9137e 0x16b60ad8ba70e9a 0xb0c0e081910645) (w 0x25dc5dc89f5094a 0x24142d6886113de 0x2ac012828313a6 0x10404b892904c2)) (q (w 0x994020880b02b6 0x2ae04b815b04c2 0xa0466b885f193d 0x27d41e18837051e) (w 0x16e40988a9303f2 0x99c05581bd050a 0x56c1308ba710c2 0x2ae04b89050082)))))) (q (q (q (q (q (w 0x6460d881ad0201 0x250a0d6c0411775 0x3340fc41b18116 0xa0e4b98b8e8503) (w 0x11c50a80231245 0x1a44b98210850b 0x131c0cf88ff1286 0x2fa161c103051e)) (q (w 0xb0c0658c4b0506 0xa0e081828f0156 0x67c00f86e31251 0x1041418c2f033a) (w 0x16e438e4283851e 0x9bc2c242c3920a 0x32c45a82c30e72 0x8ac38f89051252))) (q (q (w 0x67c00f82830156 0x84c0818c2f033a 0x1c7c02081cf12e6 0x1dc45a80690456) (w 0x1842141c2830156 0x1032161c415091a 0x43bf43238cce 0x1ed22d6c79100b2)) (q (w 0x7c22f8c28d0be2 0x1d6421584af00ca 0x1f1441a87711046 0x16a62d4807e80cb) (w 0xf3a308c0d909e1 0x158a333c7b713c2 0x10ec13945638d86 0x1b0e44486d284e7)))) (q (q (q (w 0x2d3a0bcc1790511 0x27b40514289934a 0x1bbe4bd87588dc7 0x202e3a080d30f6d) (w 0x201242fc1531245 0x21c40946d58daa 0x2410648618eb2 0xe2416a4009841e)) (q (w 0x50c5e6820c85ab 0x186c2fa8251053a 0x73c20888e7081e 0x177e2ef86908beb) (w 0x126a3a6c0970e99 0x9ac35e486d914e 0x1f0425787548d7b 0x21ee61587e0895f))) (q (q (w 0x18ca449c8eb0e0d 0x8ac319489f8476 0x24c394879d0e0e 0x22a64cf8822914f) (w 0x2bdc11f823d0201 0x4e4339849a9157 0x1d342dd81190b72 0x8b415241399636)) (q (w 0x22be03c89448e9b 0x22d64578119124d 0x8422e4c3890b91 0x1ce23cdc79b17d2) (w 0x24f245dc7ad11ba 0x104457811910da 0x2aac3c5486d916a 0x11c447d882118e6))))) (q (q (q (q (w 0x16b404d87850936 0x16b42af813910da 0x1b3a09cc13910da 0x1e944fd46cf88e6) (w 0xfec39646d78dae 0x20dc2df882e8f0b 0x129c467881900c6 0x26c36b478b894a)) (q (w 0x12ac3ad82c50d9e 0xa343dd84a51a4e 0x3e45e78a010f16 0x20ea367c0fd01fe) (w 0x1b3c40480010b7a 0x3e45e78a010f16 0x2b7a367c0fd01fe 0x70c14c46d780d2))) (q (q (w 0x20a408583228f17 0x129c2528059169e 0x1b3c07e80ff01f2 0x1b3c4b943238f42) (w 0x83c038872c8f4b 0x1b3c2df8ba90f4a 0x1d4c2e7883f0386 0x1e8407c80ff01fa)) (q (w 0x173e25284ab0eb6 0x1e14367883107a1 0x16fc41b84411032 0x3f407c89250b9e) (w 0x1e141e845cf81fe 0x20dc22088190d9e 0x3f407c89250b7e 0x20c441b478581fe)))) (q (q (q (w 0xe723c2c7850b7e 0x20ac33887e316e2 0x16fc41b83230a02 0x1d6c37381c30702) (w 0x10a43c2883f0372 0x12ac25285cf1012 0x1b3c25484a7058a 0x3e449284411032)) (q (w 0x1cb20dcc0ff01fa 0x1b3c1278631197e 0x1eec220881904de 0x3f407c89250372) (w 0x16ec2df883701fe 0x1fe41d040f9905e 0xdea07ec34303a6 0x228c08640ff978a))) (q (q (w 0x1392086c0f905d6 0x6e6256883314ee 0x215a162c21b0895 0x67c23e42eb9a4a) (w 0x1106243811e8647 0x15e41d044a587b2 0x23f41da84a5094f 0x13042b944a581f2)) (q (w 0x154c4f5819d03be 0x25c08f8a1f003e 0x16f42e0848711aa 0xe54023837306ea) (w 0x129607c88fd094a 0x1104254c2c90a0d 0xe040348343034e 0x3e447e8395007e))))))) (q (q (q (q (q (q (w 0x12ae24389208883 0x26a437e88830e3d 0x1a420686211372 0x14061a181a700b2) (w 0x14022e7c3d9023d 0x129425581310b82 0x1e2220c44106ea 0x10c1ac84a587b2)) (q (w 0x259c4b744418882 0x2efc15e80cb129e 0x28641cd80c514ae 0x170c67b804301fa) (w 0x1dc1a181a70b7a 0x2844b744ab8882 0x10c4a780c50032 0x16f424389211186))) (q (q (w 0xdcc1ba8343034e 0x3e447e83b50772 0x217c08c884886eb 0xdd425545018336) (w 0x248a1bac44100ee 0xe6a220c0470a02 0x259a227c0f9089e 0x113c15e82c106fe)) (q (w 0x3f400c80c50882 0x1dc1ba8047050e 0x14064e086388957 0x24fc49c84af101d) (w 0x12be1a181a7054e 0x253c4ce835d0a02 0x58c28e81750b66 0x1641848381004a)))) (q (q (q (w 0x1dc07e8343034e 0xdd41da83b706d6 0xe5c25580c5009a 0x9607c89d306e2) (w 0x236c0f787471009 0x12bc31886390cde 0x26741ae894f12fa 0x1edc49f847e809b)) (q (w 0x19440943b786ea 0x1342dc83b71342 0xe040fc80250606 0xd0c0d380590612) (w 0x267403b80fd06ba 0xe5c255837513a6 0x1dc25380f906e2 0x9607c8371076a))) (q (q (w 0x12bc05a826d0f6d 0x19b4485863b0cfe 0xb242dc8c270796 0xe840fc835b0e92) (w 0x9461e831f18b2 0x164184838100d2 0xd741a181a70956 0x26741b5807701fa)) (q (w 0x9607c837513a6 0x309c1e58799076d 0xe0403485b903f2 0xd0c0d380590612) (w 0x12ac1ba899d06ba 0x1a2431d84ae809b 0x52c4664065933a 0x1d1c4e7881d127e))))) (q (q (q (q (w 0xb24026894f00ca 0x7c08f83a10f52 0x2ec04c85530042 0x274c4ce80250106) (w 0x16418483750702 0xd741a181a70956 0x113a012c07701fa 0x944c1839b0132)) (q (w 0x96021807706ea 0x13605a89170795 0xe0403484a906b1 0x10c1a181a70612) (w 0x224405a4025804a 0xf2a032c0db06ba 0x1941ac82c91122 0x18c431c890b11b6))) (q (q (w 0x295205dc0430702 0x26cc06280170772 0x33dc50c83570736 0x309c1bd43578086) (w 0x19fc48583810b7e 0xa9c133835700ca 0x12406d81a50176 0x234a024c343034e)) (q (w 0xd741bb80931126 0x2dbc5bc40658702 0x242c33f81ab12fa 0x32c2df8c270796) (w 0xd6406282c90b76 0x1a40328cf71432 0x9418483750702 0xe843c640658086)))) (q (q (q (w 0x258418e8497005a 0x13205dc01906b6 0x14b405d82c91122 0x113c15e896706ba) (w 0x6427184410202 0x12402c828718ce 0x1a41a181a701b6 0x9418483750702)) (q (w 0x19403b80fd0086 0x69c283401981f2 0xc241c080690686 0x18ec27640498592) (w 0x208c1bd823b0cda 0x16ec41285bf184e 0x1edc024811f0196 0x9400c872901fa))) (q (q (w 0xe0403480770612 0xf1c03c401986ea 0x12620b89b2804b 0x532012c0190049) (w 0xf4c12385550352 0x65c23c88751116 0x8ac40b87e70c66 0x208c3ce881d0e52)) (q (w 0x1941418ae280cb 0xddc24d87070b7e 0x207c0868359072a 0xfc1ec88f7063e) (w 0xd0c0d3879d004a 0x641ba838100d2 0x6403c40258606 0x10ac05c82f880cb)))))) (q (q (q (q (q (w 0x2d40f8826713b2 0x93c318867f054a 0xed41c98021002e 0x69c1ae89cb0772) (w 0xf6453980f90686 0x19601285bf00ca 0x6403285bf0e39 0x29d42dc88ba80cb)) (q (w 0x1a4108879b0e3a 0x186c3d383410702 0xd0c0d387a3081e 0x24a205dc0430032) (w 0x2fac17e828506fe 0x185c10840fd96e2 0x232405c89b90846 0x4c4120806713e6))) (q (q (w 0x24a44f581c101c6 0xd0c0d3828513ea 0x4361ca835d0086 0x4cc31888c90145) (w 0x16408d8a09049e 0xe542728511021a 0x40c07e849b0a7e 0x2ec2568b770372)) (q (w 0xdd40348343034e 0x3e402183d50032 0x8418a80170046 0x94181831d063e) (w 0x9600c807900ca 0x9456b80190949 0x642e78078804b 0xb1a00cc0250196)))) (q (q (q (w 0x3e4515402581f2 0x28e07c889a80cb 0x40205dc0f90d51 0x3e420340fd81f2) (w 0x43607c844c8203 0xde208dc0f90e35 0x3e4639411f81f2 0x53607c8c868267)) (q (w 0x341a0dcc0f90f05 0x3e42bd41c181f2 0x6de07c81b68483 0x31b2141c0f906dd) (w 0x3e436c42c781f2 0x5ce07c817285f3 0x95217ec0f90635 0x3e4497425581f2))) (q (q (w 0x6ce07c81b28613 0x214a189c0f90625 0x3e41e1431b81f2 0x18607c806086af) (w 0x21721b5c0f90a11 0x3e40c8436f81f2 0x3e607c8a1a8323 0xd3214bc071052d)) (q (w 0xacc5d5434d8c7a 0x52c0cb43718562 0xa3415982af0962 0xfac39043758f5e) (w 0x191400c8ce686f3 0x50c601834e86ff 0xab420981970cb2 0x1f6a1d0c2b3055e))))) (q (q (q (q (w 0xa3c1d043b58b76 0xede2df87d88743 0xd3c1a4804b0a86 0xabc15684130cb2) (w 0x67c0da86ff051e 0x32c550404b8742 0x1f6411685430422 0xbc0c181870b7e)) (q (w 0x65c32c8621069e 0xabc1568933081a 0x81c440828f0566 0x1f2a025c7c90096) (w 0x1a4c08184c91376 0x24cc2068ae50c42 0x81c15882ad1102 0x56c08a4349851e))) (q (q (w 0x1f643e783490366 0x12c26d85bf0b86 0x217a08ac1db0386 0x1bb415141b38366) (w 0x8b41a48181099a 0x1f643e786930fee 0x18c436586210d42 0x10440cb85bf0b86)) (q (w 0xacc157824f081a 0x2204025828f09d2 0xdfc3e54181840e 0x3f40d981808547) (w 0x76c2dd87db022a 0xdfa08ac04b0386 0x29d43e741818202 0x170c3ed87cd0367)))) (q (q (q (w 0x50c2dd88fb0693 0xac415982af032e 0xa8a08ac115051e 0x1b2c2c083e307d2) (w 0x8b42a88371131a 0x16ec3ec87cf0fb6 0xa8e02585bf0b86 0x4521d0c0710e41)) (q (w 0x2643e641158546 0xac41578083071e 0xa8c03c89488547 0xe842da866512ae) (w 0x12c08a8375040e 0x40c60042a3878e 0xdcc04984c90e42 0x67c0da852d00d2))) (q (q (w 0xb6c142836f1786 0x4541ba82a30f96 0x9bc3a6404b8096 0x1b2c3168720822b) (w 0xf041a94285931a 0x1aac33d8753004a 0x22742a342a3892a 0x1604266854f100e)) (q (w 0x242c31086cb196a 0x8b41f480a90cda 0x16fc2e187d90f9e 0x1f4c24a82b1055a) (w 0xd221a9c7cb0096 0x2ac15185bb10e6 0x81c15882af06a6 0x1c82151c04b0fa6))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c137842908be 0x170c2dd87d90f9e 0x1cd43e6828d0b7e 0x81c02587d3092a) (w 0x12e1a982a30f5e 0xa3c3ec85ff0fb5 0xacc02585bf0b76 0x1544142404b8562)) (q (w 0xfec390428586e2 0x170c3e785bf0fb2 0x6dc1b186fe8547 0x1f245d3853104b2) (w 0xbcc33c84fd09f2 0x112417d8657140e 0x302404a8423021a 0x2561cc82af055a))) (q (q (w 0x222c086c0d90e41 0x1f3404a87af04de 0x1d0c15882af14ea 0x16fc15187db08da) (w 0x2562dd85c30f9e 0xe6433c86b314f5 0x25424b8a750f9a 0x1f3c2df82b1055e)) (q (w 0x2562dd87db0b86 0xfa40dbc8890151 0x8b414280950f96 0xa3c3ec87cf0fb6) (w 0xab42df85c30b76 0x12e3ea804b0562 0x26ea04ac49505f9 0x19212cc2b1055a)))) (q (q (q (w 0x170c3ea428586ce 0xac415681b68547 0xbce3bc8291036f 0x103c48483790151) (w 0xd2603b87e485fb 0x2fc21a9c04b0f2a 0x1043ec80c9085a 0xa8c3e783750b7e)) (q (w 0x1f4c3ea804b0f2a 0xd9c04d825686cf 0x1bfa1b3c04b0f2a 0xbcc01183631762) (w 0x3643e4841f009a 0x1c842bc809907d6 0xac4156836700d2 0xd4c3e582a30f9e))) (q (q (w 0xbfa026c07b0faa 0x4341db8259122e 0xa8c3e7804d0846 0x1361a987cb0faa) (w 0x1f6c2e180010365 0x1f3415882af0b76 0x7fc0a64001809a 0x3ec48a816307ea)) (q (w 0x43ea404d83b2 0x1de40d284588003 0xd8c36883e3120a 0xbc06580dd0dfe) (w 0xabc15686130186 0x22c025879500ee 0x694295840c821b 0x69c3e480470ef2))))) (q (q (q (q (w 0x32c309802f021a 0x22c06180dd0dfe 0x436025879500ee 0xab41a181a705f9) (w 0x58e08687cb0562 0xde408681b70f95 0x16320d9c10d0f96 0xd8c37f81ff81ba)) (q (w 0x1de404683791222 0x6cc14682910f5e 0x4343e581630f92 0x1f3c15882af055a) (w 0x57427b87d2821b 0x1bfc4f88bb10286 0x2a41b186690faa 0x349c3e583791222))) (q (q (w 0x69c14887af0ef2 0xacc15782ad051a 0x57602587950562 0xacc4434163836e) (w 0x58a000c0010562 0x70c000416386f2 0x1f52000c7cf02ba 0x894445827d076a)) (q (w 0x1f2c03b8001043e 0x1d0c069815d02c6 0x1f3c0258795021a 0xe6c05d40018546) (w 0x16f4292404b857a 0x2ea069c49515c6 0x146c2e0811b057a 0x15142a681fd116e)))) (q (q (q (w 0x14a43568135092a 0x22dc08d410d8caa 0xe5421780fd0b82 0x1ab409a8495057a) (w 0x46e069810d0a52 0x137410d85a50a8d 0xe6c0128ba107be 0xce418d810d0236)) (q (w 0x1ab429484950caa 0xaec3a4410d81a6 0x15b435f8ba109ce 0x1b240bb81d90f1a) (w 0x4d424a810d0046 0x34e06985290d5a 0xe6c2de85c10175 0x125419c802505b2))) (q (q (w 0xc7c3a7410d81a6 0x46e29080f509ce 0x1ea432a83950b86 0x125408682bd0672) (w 0xa243b741358b82 0xf7462484e70436 0x170c290811b01ea 0xce418d87a90caa)) (q (w 0x125408686bf057a 0x4362de81350b82 0x46e08680230d91 0xb0409ac5c30e91) (w 0x43408d84fb0b7a 0x3dc0ec8b4e82bb 0x303c0bb4163892a 0x58e24a880702c6)))))) (q (q (q (q (q (w 0x139c17180f7182d 0x58e24a816305ee 0x15cc3de80f71825 0xf64292816102c6) (w 0x145c2e080bb05ba 0x16f40698495004a 0x574086811b09f6 0x16f415d813481a7)) (q (w 0x436086811b09f6 0x34c24a833d0049 0x34e0ae811b021a 0x17ca042c0850f81) (w 0x4362c185810aaa 0xce208dc23b0e71 0xfec1e741358286 0x1c3c06d854282bb))) (q (q (w 0x1ac20b1c84f0f4e 0x17520b7c16f0346 0x222c0b581a103d2 0x8ac23e806d07a6) (w 0x15ca0d9c00101b2 0x3342c341b7892a 0xf3c215880e83fb 0x213c08a87c084b3)) (q (w 0x32208ac8510f4e 0x12544ee828993ae 0xa4445c888a8547 0x401a85c6855b) (w 0x91c12e87c0806b 0xd40c7825d8286 0x70c02b81e91736 0x22e4108820d0a86)))) (q (q (q (w 0x1db43d38341109e 0x103c30d87e9105a 0xab4133841511ea 0x70c133825c806b) (w 0xa5400185c684bb 0x84402b883d04ba 0x7a45cd83411172 0xab4207861b024e)) (q (w 0x1e9c0bf8543105a 0xe000876d109e 0xa44036816b0ba9 0x1ccc3b6882d0002) (w 0x1b8a02bc81f199e 0x1e9c2b785b91372 0x180408841279022 0x1b423e85a700de))) (q (q (w 0x1bac0e181270d86 0x21443e08755011a 0x9ac0d0827902d2 0x20b414880ed04f6) (w 0x99c25687330ffa 0x83a036c00119f6 0x20443d3856f0b52 0x1d543e0808d0b92)) (q (w 0x9a40f481f303ea 0x1b402b823304ea 0x1ff4148847319f6 0x214202bc2670e66) (w 0xb9c2be406d8b72 0x2602037c4cf0966 0x22f2042c28d010a 0x18c4ef40ed8bca))))) (q (q (q (q (w 0x24a43e2801f12c6 0xa3445e828f0f26 0x17c42dc88bd0082 0xa34611401f81da) (w 0xc3c03187c481db 0xa3c14687930f6e 0x4442e180848223 0x446147828d0f26)) (q (w 0x178a093c6730709 0xbc409783b10656 0x13cc27b858102e2 0x1b2c155808100fe) (w 0x242c31d85e713e2 0xdec07f866d0cd2 0x1f1406587b90ec2 0x7940a1819f0f7e))) (q (q (w 0x1a400f80ed007e 0x184c4c2848b009a 0x1c7c0d3834317e2 0x1044b181730fba) (w 0x4643398385185e 0xa3c3c98111117a 0x7e000830f051a 0x7c026c3810a91)) (q (w 0x5cc0ec8c830402 0x19cc6178963070a 0x1e4c08881190082 0x7e45e828f051a) (w 0xa3c14680850f25 0xa3c146879318ce 0x194a00fc01f117a 0x120c0668b6d1236)))) (q (q (q (w 0x16b40fc8bdb083e 0x2cfc3be82f904fe 0x6c0ab83bd0046 0x1ffc641811700d2) (w 0x20440ee875d04ae 0x1fe00f80970522 0x1fac0ab8be31275 0xbe42d6807f0272)) (q (w 0x7c04b8291022e 0x16ec2af85ac80ff 0x1fc3ae87110936 0x1fe042801f0522) (w 0x1fc08c812706d5 0x177c3c7407f810a 0xe0421180850b7e 0xda4552876304ce))) (q (q (w 0x184c2d68791003a 0x1a0407a80bd05f2 0xc04055814d0386 0xa4403f80771a22) (w 0x110c071407f803e 0xda407a80af17ae 0x5f401c811d0c9e 0x88442680bd0c26)) (q (w 0x1dc68883010156 0x20603f801f078e 0x2f600f87eb1275 0x1ae43c489dd0191) (w 0x1df405e877f0712 0x69c14887870102 0x70c00f80970932 0x23ea05ec07f1482))))))) (q (q (q (q (q (q (w 0x2b9443e877f08e2 0x1e2424684b90d2e 0x2f4034821b0d82 0xb3c00f811d01ea) (w 0xa443c380810efa 0x2f608181a700fe 0x279a076c93b003d 0x18c5b640ff82c2)) (q (w 0x14f43bf838112a2 0x3fc3c4848d1aa2 0x26bc3658a330f22 0x21417a86651216) (w 0x70c59f823b07de 0x8743c78069012e 0x126405e84850442 0x2043be82cf003e))) (q (q (w 0x69c03f82910f0e 0x107c0578a588103 0x6c011875b018a 0x1a6c05b87ff092e) (w 0x1ba41fa80f5012e 0x318a03fc07f003e 0x2de334877f13e2 0x251403fc08100fd)) (q (w 0x145400f4081803e 0x25c040821b00fe 0x1fc00f8029003e 0x1fe2dd80848053) (w 0x246a040c2910b5a 0x2f601480130b7a 0xfa07fc097003d 0x7a088c0290026)))) (q (q (q (w 0x295c505411d82b6 0xaac2988a0a824f 0x1be427980d50a16 0x19a4028863b13e2) (w 0xb7417a8a770cda 0x4f409d83550592 0x1a413380fd026e 0x95c408848b132e)) (q (w 0x69c1a18139130a 0x44407f8013044a 0x55c0148b3f0286 0x7c0b08789002a) (w 0x2da097c11d0522 0x95c07687c3091a 0x3fc00f81a70686 0x2de14887870222))) (q (q (w 0x153c3ad85bb1575 0xbd448586cb1462 0xb3c04280b700d2 0xfbc0978787092e) (w 0x50c0888225034e 0x5843c48029167e 0x21608e8291003e 0x1e3c11f823d01f9)) (q (w 0x7c1488157010a 0x21600d811d0052 0x1ffc009855f0101 0xa400f80ff010a) (w 0x1dfc05e81128103 0x7c0d387eb0b5a 0x1e2408880290026 0x7c3ff80c90522))))) (q (q (q (q (w 0x2043c3808501fe 0x99400f40818522 0x21a43f585ac816f 0x85c04081390192) (w 0x1ffc0098291016e 0x7c01480ff010a 0x99410b89448027 0x3fc00f80850052)) (q (w 0x85408340138026 0x7c01480130432 0x5d4184408181fe 0x2dc03f85ad14fe) (w 0x3fc00982150102 0x27fc00f82910052 0x70c2a785468027 0x3ac65b876a803f))) (q (q (w 0xd8c449402981ca 0x1fe00983350e0a 0x1032040c0130825 0x4c23340858026) (w 0x2f600086f0816f 0x22b413380dd142d 0x4c1158c051116 0x19d2076c7a707c6)) (q (w 0x8ac076870f06a2 0xf8c40f8733199e 0x4c1a180590f4e 0x3fe16d830c81db) (w 0x41e00985131115 0x16a088c17f1481 0x177446c82a50252 0x1cca02dc0130c76)))) (q (q (q (w 0x134a089c755019a 0x24e44b6411d8d3a 0x4c3ba412f903e 0x4c50482528273) (w 0x22b406781aa8277 0x4f62de8850819f 0x33e40f8939019d 0x536009810b052d)) (q (w 0x62a0b0c0130811 0x4c0c441698026 0x5f6009818e82e3 0xa9a0c4c0130551) (w 0x4c108418b8026 0x69e00982a4831f 0x84a0ecc0130419 0x4c1e641e58026))) (q (q (w 0x7ce00086cc83d3 0x21aa100c013079d 0x4c53a420d8026 0x84600983d0841f) (w 0xf4a109c0130db9 0x4c1eb42158026 0x866009824e842f 0x104210ec013081d)) (q (w 0x4c20a423d8026 0x94e0098670849f 0x174a12ec0010ba1 0x421e42758002) (w 0x9fe000864284f3 0x191a146c0010c29 0x42e3428f8002 0xa9600085ca8523)))))) (q (q (q (q (q (w 0x2642153c001170d 0x4c5ae42a98026 0xabe009845e8557 0x2e6202cc01300b1) (w 0x4c44b42b18026 0xad600082b48567 0x221215ec0010d0d 0x4c23a42dd8026)) (q (w 0xb9e009847685c7 0xf12178c01308f1 0x428f42f38026 0xbf60098ca885ef) (w 0x32fa180c01309bd 0x4c63243098026 0xc3e0098584861b 0x162a195c0011485))) (q (q (w 0x4c2d343398026 0xd4e0008b92867b 0x130a1aac0010cf9 0x4c31243678026) (w 0xdc6009862a86df 0x29a0a0c0130281 0x4c09240a78026 0xdd6009869e824b)) (q (w 0x131a1bcc00107e5 0x40c643858026 0xe86009887e831b 0x2a7a1d8c0131189) (w 0x4c07843b58026 0x65e009819681e3 0xcd21dbc01311dd 0x4c38243358026)))) (q (q (q (w 0xef6009896e8773 0x2921e1c0131115 0x4c3f840a58002 0x73600981cc878b) (w 0x34220a8c00102a1 0x4c18943c78026 0x5ae009816a8627 0x26da1e5c0131379)) (q (w 0x4c19743cd8026 0xf3e0098650865f 0x35a104c0130411 0x4c11b40d78026) (w 0x4c09f42378002 0xf46009852e827f 0x72e00080130395 0x175a1e9c0011961))) (q (q (w 0x421343d58002 0xe1e00983868003 0xe8a1ebc0131341 0x4c13943a38026) (w 0xfae009874c84e7 0x17d21f9c0130a0d 0x4c33344078026 0x103600988be8813)) (q (w 0x26c2161c0130585 0x4c1d9440f8026 0x2600980088767 0x57214bc013052d) (w 0x4c0d9415d8026 0x96600982588367 0xd208ac0130229 0x4c00140358026))))) (q (q (q (q (w 0x4e109806c8007 0x63a036c09706ad 0x1641a080850c42 0x8ac05583578f4e) (w 0x159401a44118f4e 0x151c3aa80cd0cbe 0x1c3c0e1848b0d16 0xd0444181d90972)) (q (w 0xf7c16480ab00b2 0x20f4115841100d2 0x188410c86310f4e 0x104610e8a13010a) (w 0x6e2209c0910ffd 0x3d45684415813a 0x16e41418bd70782 0xabc42783570202))) (q (q (w 0x1ccc13380af0456 0x31447d8a5b174e 0xbec513881f0156 0x108400e841500d2) (w 0x1e9c1cc841d0846 0x27604e87810ffe 0x3e418e80610821 0x271c5528a270e66)) (q (w 0x2741cc8077012e 0x1a2c3aa4061882a 0x27639980cd0d32 0xe140558097024d) (w 0x1ccc202884f0476 0x1fd4208409d813a 0x50410c863081eb 0x38450b40f982b6)))) (q (q (q (w 0x8ac1e1813b04ce 0x164093c7330f4e 0x1fd43d3822b01f2 0x3443aa40f98e66) (w 0x122408f870f0d46 0x1ad400640d18196 0xf741ca80f901a2 0xa9a04ec061013a)) (q (w 0x2144214820f09d6 0x15d400985b905de 0x122c18988450006 0x284c1a084b9096e) (w 0x8f410e80591232 0x943d3839d064a 0xdfc16b81d3107a 0x184407882d0686))) (q (q (w 0x346164853b103e 0xe1c456868b06a1 0xb7c151884504a6 0xb2440f8061101e) (w 0xe041ca80d10fd2 0x3e61ee809d07be 0x3e416c80f50e65 0xf741c0839501a2)) (q (w 0x3b2068c09d07be 0x214404881bd04ae 0x203c12c82130eaa 0x27429d881f00c2) (w 0x2463f480d107c6 0x2dfc54783950b39 0xc1ce805881db 0x2441a181d301da)))))))) (q (q (q (q (q (q (q (w 0x203c06883e30026 0x27429d881f00c2 0xd0c0e9839c8007 0x4c43283568027) (w 0x74c3d3800300d2 0x162442740138686 0x40c2a784c9078a 0x186c0e1818f0a92)) (q (w 0xdfc1f1821d042a 0x6403487330456 0xd0c0e987a70006 0x295c34c40138026) (w 0x2ac02c8097024e 0x207c0d987328123 0x203c3b6882d0122 0x1e9c001806900c2))) (q (q (w 0x4c3f480ab00b2 0x1842001c00300ee 0xda41fa401388e6 0x24642d810680c3) (w 0x26423780190841 0x694314409d863a 0x3b60cf830e81a3 0x5a207ac43b0551)) (q (w 0xf0a07cc1a50066 0x2754157411f844a 0x295c41285bf10ae 0x181c428871513a6) (w 0x50c0ad802300b2 0x99c04b873904ca 0x49e0ee81d307ea 0x49c06581dd1269)))) (q (q (q (w 0x20429a89c2824f 0x8c403883c5042a 0xdec57280808277 0x56e24a876e8283) (w 0xb0a0decc7102ed 0x8dc18741cb8396 0x57c5b0423784fa 0x966310808484a7)) (q (w 0x2fba141c86f0f4d 0x17438f41f783ee 0x15fa02ec7c519b2 0xca417942a78be6) (w 0x20432c835f0696 0xabe085818e8553 0x14e414884a30b99 0xb0e07381cf028a))) (q (q (w 0x2ce1ff82c70165 0x9342d781450655 0x63a126c0850bba 0x1a40c742c78ae2) (w 0xb6616c802485af 0x20743db8d2b0109 0xf7c07783e085bf 0xbee2e1869881df)) (q (w 0x66c0ce813702e5 0x32c68080a0826f 0x5cc2228abe82e7 0x24a0b9c0cb0132) (w 0x5ce0b980cb1a02 0x2672189c3e306fd 0x1bf218ec09313a6 0xc04006432581aa))))) (q (q (q (q (w 0x1c4c38a826f123e 0xc94065842301aa 0x170424480a1192e 0x3606585bd00ca) (w 0x1224045802b0165 0x28400680cb08a6 0x12042e1837c801b 0x22c48f86190022)) (q (w 0x5cc050800d0196 0x2ec402c400d863a 0x274c1408c968023 0x2d02006c31d001a) (w 0x99c12d402b8aa2 0x4c403483b3042a 0x32c00680c300ee 0x30c03b81310456))) (q (q (w 0x282400d8c970196 0x32c04b8a57018a 0x170c00680ab00b2 0x3420c899d001b) (w 0x1400382e6801b 0x1e0d78058800b 0xaca032c26f0271 0x16641e140ab84de)) (q (w 0x2ce11d820102c2 0x20b9c103031d 0x21e417282d50bf6 0x20410080b715ca) (w 0x106c32e828c8003 0x238422b843306c2 0x93c10080b71212 0x3c440d41af843a)))) (q (q (q (w 0xa060cf838484b7 0x62a0a7c29b029d 0x84c3e3428d8d7a 0xb963da8d3305ab) (w 0x13b2192c3e90425 0x8643188629029e 0x5f2194c23d11ce 0x100a0bec0e701ca)) (q (w 0x4dc5f7434b8712 0x262cb800886d3 0x1a3a1bec1a100b5 0x16213ac49304ea) (w 0x318441a41998332 0x4640fb8368870f 0x7f611d81fc86d3 0x16ec112894f0785))) (q (q (w 0x9ec153439586d6 0x6d60da81e6854f 0x1c9c4ec823b0565 0xc4c01f41e79026) (w 0xcfc10887c68567 0x1f5c0de43138f8a 0xdfc24a831f085e 0x12545558b530636)) (q (w 0x1141c58962837b 0x1edc699888c808b 0x40c017840e8637 0x11218fc4cb06b2) (w 0x9bc1e1404585b6 0xf8c1bf8d32873b 0xfa41bf803e8783 0xb6c14243c587c6)))))) (q (q (q (q (q (w 0xda402c428586fe 0x3fe07f837e86d3 0x7c21f0c1190e79 0x5421afc35f086e) (w 0x8cc2ea837986f2 0x10ec180423386be 0xffe3e38741129e 0x100e31485430f59)) (q (w 0xa9a202c5430f89 0xf0c36583f704ee 0xcfc3b082190626 0x10143e287c70aa2) (w 0xa9e3c987b70b76 0x10fc52980490175 0xe5c0ad4049892a 0xfde17f884e8177))) (q (q (w 0x13bc14783f102a1 0x9bc197415186be 0x162147c5bb10ae 0x17cc1b741b5836a) (w 0x10161f6836e87e3 0x1046314826f06f9 0x1f044168851199a 0x9b42a04415810a)) (q (w 0x18c3d344178856 0xe2c0ce441d909e 0xc940f3438b80b2 0x107e2dd884e864b) (w 0x167a213c09d0f61 0x2e22219c4a30942 0x21f440944378482 0x275c223443d9082)))) (q (q (q (w 0x1e341908176887f 0x1cca0bbc49515e6 0x1106428806580ca 0xf741ef839305b1) (w 0x40c5c2836e85b3 0xae615c87ec8727 0x9209dc13b0e3d 0x2ee24a80bb0cf6)) (q (w 0xf7624f849d0969 0x15aa13ac0eb04e9 0x1782138c1c904e2 0xb5201bc037054a) (w 0xa963db87b50782 0x236c10082ff0565 0xedc01f42b38102 0x83e1c4820e85ab))) (q (q (w 0xc6e3da831b0f8d 0xf0604c832109ad 0xf7e3f6894105fd 0x65a204ccd90811) (w 0xd14167868d0922 0xfa417f81af05ee 0x20446d84ef07ae 0x6be10981ae832f)) (q (w 0x218a221c07d016d 0x14f21f1c3e306fe 0x1fc43d4445891e 0x336406b407f8772) (w 0x111e38f86fd0f62 0x1bd469480d70e89 0x198c39140d78e2e 0x10ec2db44498c96))))) (q (q (q (q (w 0x35e1dc80d719be 0x29a1dcc3e315fd 0x115440943e38106 0x2d6221dc7c510ae) (w 0x4ec3e2444d8a16 0x16209dc03f1846 0x55402c415f82be 0x66e0cd805882ab)) (q (w 0x1620cec19d00b1 0x10402c41198232 0xee01d80588083 0x1620c9c19300b1) (w 0x54c02c4047808e 0x113e4b3805882a7 0x2d3a229c67300b1 0x5fc39d445582fe))) (q (q (w 0x11660bf8ae288af 0x16222fc17f17d5 0x252402c4467985e 0x11be2ec805888db) (w 0x162238c96300b1 0x233c02c447598a6 0x11e6644805888ef 0x162240c59b00b1)) (q (w 0x24a402c417b82f6 0x122648280588907 0x162248c94300b1 0x319c02c44998a4e) (w 0x129629280588943 0x162253c58d00b1 0x235402c44a99246 0x6ee0bf81ba8957)))) (q (q (q (w 0x162170c2e100b1 0x320c02c425584aa 0xa1e1438058895f 0x1621dec17f0779) (w 0x5fc1e544b1912a 0x12d60bf84c48797 0x16225bc93d00b1 0x312c02c406d80da)) (q (w 0xc4618880588973 0x162218c43100b1 0x10b402c436b86d6 0x101e2038058885b) (w 0x1620c8c19100b1 0x6b402c44c390be 0x6c60d88058835b 0x162262cbf100b1))) (q (q (w 0x5fc1ab41ff83fe 0x4de09b805882ff 0x162129c25300b1 0xe5402c41f783ee) (w 0xe564b2805886af 0x1621f0c3e100b1 0x179402c4045808a 0x131e006803e80b3)) (q (w 0x4ea264c04318b1 0x32c5ce413b801a 0x6c3d444cb801a 0x1252267c3210782) (w 0xe4a26ec48b197a 0xb0c12543938592 0x153c026837a89bf 0x85c51880710386))))))) (q (q (q (q (w 0x864365803f0ff6 0x136398808115ca 0x2a820d6c2070359 0x41c0bf803d01ba) (w 0x6b411682070796 0xd21bdc84f0a76 0x18440d6837b040e 0x9d4561437b903e)) (q (w 0x8743108a13039a 0x67c25441cd810a 0x16ec1bd42758286 0x1a4045846c89c7) (w 0x253c0cd8103031e 0x2141e1819f0c42 0x11c11684e30a86 0x1a3c24989d089cb))) (q (q (w 0xd642ea8b8f0592 0x68c3108a1304d2 0xf0c1bb803d0342 0x1c542a18085043a) (w 0x20e442186330216 0x139e11687c70ee6 0x1bf41e189d3129d 0x1394273839d0c66)) (q (w 0x8b41bd84e309d2 0xe8c0d480ac86f7 0xf0c33f894f02a2 0x1f1c3d885430432) (w 0x2b611687610f72 0x1c520d4c9d30e15 0x253c13783a393a6 0x2b40d686330786)))) (q (q (q (w 0x2b61bd822d09c6 0x2b43db839d1049 0x302056c4e3045a 0x926041824912d2) (w 0x9241e882470499 0x1a4c0c7806900ea 0x2141b7862109a2 0x1f1c41c88430216)) (q (w 0xdee11684c70196 0x1d4124c2490499 0x42c349818f00d2 0xecc0d180850c42) (w 0xf3420d424d845a 0x2e8c17482ed0c82 0x684126876b0be6 0x2b9424f855b0aba))) (w 0xdbc10881610766 0x9bc11683e90102 0x423 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2332729674414680884921992781348896),(1,131955825270898),(2,517972787932028935),(3,132503030833198),(4,421967084667289578646179748031015021772834),(6,1761313),(8,132502560841774),(9,794657),(12,14161666199),(15,124252666609715),(18,14228750536),(19,1121499123834839191),(20,1612415116274950179),(21,14020088512500852424763),(22,1117019163707261025),(24,129208119681138),(26,74962256289203565623631904),(27,2877845207782699163654),(29,9731956782),(31,1753174),(32,1171502),(34,1040449725315604526),(35,13892706350),(36,41875712499088807383029146213448073330),(37,623996741871657931576532607090),(38,70730056198917588597014583),(41,1117024664420090039),(43,4868350297855661175038305097867296),(44,14698151982),(45,8782565638935489725668479102959648),(46,614074478816242221452488007712),(48,120409141239991),(49,126456119107681),(50,1080932634005528608),(54,1531950),(55,113652235457531251960594505),(61,15772385499),(62,1116992769656299574),(63,5111721881942952907779604531044384),(64,428),(66,432),(68,123157785034785),(72,1080966175620276256),(73,15033565217),(74,1058472920723611762),(78,1794255),(80,10470162465),(81,9150666051479267770566),(82,3166841946426044148029137236295895989476368410),(83,517964540790104090),(84,1540279456911474758),(85,37783396492985339040170016),(86,614089292363962158299606343712),(88,846775696730857626),(89,4612231007314519523353),(90,1585320401054597152),(91,53332220182560),(93,596758131850837812301245366386),(94,247614305093061503704348508178),(95,102265050841121),(103,12987588814962027053212),(104,562982392168710161),(105,1058472921126355058),(107,7140032177226853706167307131953184),(118,11878760480),(119,981902929555538035),(120,463919145969901590),(121,14905419600110310195234),(122,37783211944464415287672861),(124,1360130521329647633),(126,12081004712),(127,9150666051479267893455),(128,136903762043084),(131,1080966175619743776),(134,62476170258210127769589112657001414690),(135,32947139636544433371283490),(136,1035928531555762223),(137,16107405345),(138,96723363845208145057464352),(140,127005875298350),(141,138546787590201),(142,1837526379173314600),(143,12415631392),(146,411078048925822023393198867443441444667426),(147,1135009922716500082),(151,1585399025263886428),(152,1490998),(153,842273747646120104),(154,129207784546347),(155,833264898251276334),(156,32989040082969),(157,9150422793316439875617),(158,16107970684),(159,53332421509149),(160,48384350765078),(164,129361814882669232803545114),(166,93696215596118192817561625),(167,6368961373795883984928796530057262),(168,1010265462141227400649450840096),(169,11611234350),(170,129204227498030),(173,8671010161618616500338),(174,544988887400054809),(175,15771983918),(176,66528238829624),(177,9150666024535729119280),(179,118209782366265),(180,1360113478899417102),(181,25841274978329),(182,132503365976118),(183,37480722140563735369343010),(184,1360113478899417126),(185,1396207697464320022),(187,9187537021628080119922),(188,1135011022429913265),(189,1135039063264976942),(190,166029410197518),(191,8855473083354196598806),(192,1121523315238363340),(196,175925618933792),(197,175925887369248),(198,8782530964222715566986650928168974),(199,1396146674501730326),(200,98967925956654),(201,94019452526638),(202,4464548958985185861649),(203,170161290346365122795687037594315446894624),(204,96768432914478),(205,96768164479022),(206,93469629595694),(211,175925887434784),(212,126454374121488),(213,1585320401323098144),(214,129208051753006),(215,2535583481012140424776713698328608),(216,10537320494),(217,2028481148238765635688335702958102),(218,1085494516071407662),(219,76171477279255116050219122),(220,986406526230118514),(221,131953543487535),(222,72846451641947425848352882),(223,12765583798203610259485),(224,127008023109782),(229,20605366676720917908702815054700265506),(230,18943649130394983410160450095248883718),(233,102816619053134),(234,2312442301262406305528384630046738),(236,1396146674501828646),(237,102816485367922),(238,102816619585650),(240,139102919409821),(241,8523413677836462268531),(242,1396146124410372118),(243,614084150554921599356876849184),(244,68722698223645),(245,1558361475721682970),(247,1558296054712647754),(248,1585320401323032608),(249,264949393471234821048244518918),(251,1040432131384459310),(252,1277980),(253,990911227651121309),(254,1441218405171699737),(255,86321998733358),(256,53332488683552),(257,9298167939325395959904),(260,4612167936026800947247),(261,13318999609771288756258),(262,4464634531777025081376),(263,4612203985716957077578),(264,4665350387435851931115831507214383),(265,563003285842886688),(266,30790016974870),(267,544983387359035417),(268,413),(270,420),(281,479138343840596640478122039811007288967193),(283,37782621648639761320222746),(286,416),(288,8302003222002040750194),(292,217805639943657379109220082606414173110278),(293,1414163272303001642),(294,3245485149207303925595685842772015),(295,424),(296,517946396431958042),(297,129758144454702),(298,824257699667869742),(299,842273745968218226),(300,311),(301,69521499201580148003037206),(302,222653386473478),(312,4612203991212367454255),(313,4612231017210728374301),(314,113802742186027),(316,307039356319764441765379637276),(319,1824012830304206920),(320,11878727712),(321,1080966177365057587),(322,1058472921126330575),(323,1058459724167700526),(324,129207784095886),(326,2268332864237751696078384669001728166583506698423408803872),(327,96723216239664381318094903),(328,213857293451270),(329,6369300612288459218998474782474287),(330,463901001343385614),(331,11437526309087280939033),(332,32989308665882),(337,129208119640178),(338,5111781308203437701439444711063584),(339,5030634336511258725364434379161632),(340,436892599731879950),(341,4243215057748501389391),(342,9150666024530091565088),(343,11437445227251558113302),(344,1441220608355901472),(345,8523328073703642333216),(346,156547503123621811077211596800599508926496),(348,1117005963258945614),(350,299613227610234533879222730786),(351,113813212414094),(353,503637012683250568798615480422418822086662),(354,68312352552513622515048562),(355,6288116497256650051988519800659990),(357,3579060206902842753046),(358,123705595445390),(361,9298140883638609731611),(362,66196584523972169838100502),(363,1396198901371297830),(364,8523382169133892862102),(366,571996609764109550677930729494),(367,70730425426523139070091278),(368,932333643954790446),(369,563003285641232413),(370,5111781306087596138159009786445856),(371,517972787932479526),(373,9298276029016866521177),(376,63779392733266),(377,53332488618016),(378,1540279456911376406),(379,14942425704640249831496),(380,139100771770536),(381,15100674081),(382,8264979081079198007328),(383,12987052816778924843040),(384,563016481593065532),(386,11806479223651947511833),(388,1441218407722090521),(390,409871001766641678),(391,4026925088),(392,123705394077742),(393,76171477058551791911370810),(396,117659959271569),(397,7140032177226853760242391315857440),(398,1835041),(399,6125859696912937899834266526113839),(401,97313289068569),(402,5030577361346139183929063058669600),(403,1630361895557537869),(404,309519770349819125342000234528),(405,30225322453892447099748358),(407,11807033165858908635191),(408,15100985398),(409,32947139713105627036581922),(410,9298122869238288482336),(411,103372308143959300899389462),(412,517972787932512298),(414,26391433527334),(415,1116994974383554617),(416,1080990366620311591),(420,120410953146482),(421,37783396492986990186684445),(422,55497297290311987246705503494408912910),(423,1504245711217672206),(424,1080987069696835665),(425,15052993577442286829597),(426,4237311745521495003116912528462460427499331618),(427,596756921264649077257536913440),(431,12987070831176561827872),(435,9298239943588354654264),(436,1040432129304018990),(437,8892371076209278074926),(439,66527433523256),(440,563003285641101341),(442,544988887400505424),(444,8276094665860160089348510792810521),(445,5111736728757918171355634628681761),(446,71946777714159531832676183560560132128),(447,127008090284239),(449,12618117929805699014681),(450,3758489632),(451,206724829847640),(453,932353985658077230),(455,1558295504352788506),(456,12470512453668838203410),(457,8522940745992001486887),(458,1040443126634889262),(459,120410819158130),(460,120410953375858),(462,68723436617760),(463,8486484176836486152307),(464,96722330548270654896406560),(465,138549002207248),(469,16107618361),(470,15089999657227509891106),(472,91282754872004453815599118),(473,4026990640),(474,1441218403963764753),(475,66194370657973198062354454),(476,1117015866782564441),(478,1080943079433035808),(479,806229552631603247),(480,129207314858099),(481,4026990624),(482,1040445321497026649),(483,9150593969137224466464),(485,1080943079164600352),(486,4612231007314721300560),(487,67707741649882112084672537),(489,309515236545922659105659748386),(490,6368924221690545846916723656425478),(491,544988887064903712),(494,196819494412326),(495,7140032177226632345205983198953504),(496,8523233532199884972078),(497,698121170335785047),(501,1441218405239021600),(502,31738066265495212992593954),(504,2454424128408890953772322569682978),(505,47834259308566),(506,103366643867762),(507,106394622792065170369339424),(508,264946674421302480245042307086),(510,16644841592),(511,76169189527145128001282106),(512,72543814313632103021019278),(513,9297978734806208741408),(514,2454424128409222995165649341612066),(515,42921109613198906570842138),(516,614085967375065207020221579296),(518,563003285842821152),(519,11142315338119445266446),(520,8782592877849070112211625960620064),(521,842273747042017394),(522,623994323982922495002189094944),(523,3579078218551633723421),(524,15033671713),(525,846853145309220565352855535686),(526,1117024664419049526),(527,16980574328),(531,120409006129210),(534,824250549150687278),(535,8338910223695510675570),(536,71032029764226574193680430),(537,208915598712892),(539,71032693905580362717839474),(541,63145348291008883589319002928257589277),(542,6937198172229634782358807857717270),(543,9298240006267967594698),(544,1135039051452571680),(545,9150404769023802130464),(546,111838699127129623132520498),(547,9150512904347421777978),(548,6937153599133337321810194516820023),(549,1017933376915914866),(550,1058470168655405131),(551,7896143326083057901614),(552,1080977169930641423),(553,15771942958),(554,8560329705972183662639),(555,8486340044052465868847),(556,1040455772025569327),(558,3383355),(559,8523413693780991590447),(560,132503634182202),(561,981870487184031777),(563,11812519982),(564,7140032177226189398194071995605024),(565,68723436568618),(566,113809789468718),(567,132505043951662),(568,1040432130646196270),(570,123705125642286),(571,1044962122311065646),(572,1040449723772100654),(573,36574286124865180886564896),(574,53330005327897),(575,32438814507037),(576,129207784308782),(577,10738679854),(578,1121499123901980838),(580,118209782169646),(583,194620672491619),(584,10335993902),(585,194621209395299),(586,129208120270962),(587,15705358563),(588,132506923425838),(589,15705333875),(592,132503433453614),(594,138554237534254),(595,87971266175022),(596,113811266027566),(597,113810192154670),(599,1040432681274720302),(600,129758144356398),(602,571996610391591634843256897583),(603,8523413693231168675886),(604,10738704430),(607,1085496717980688557),(609,113811266052142),(610,91269868142638),(611,704545),(612,129208053055695),(613,12215074849),(615,1058472920723669135),(617,1621353597059530792),(618,1621361843598065704),(619,986405979695562867),(622,916146661986501892092209881143),(623,33800726736819472334964161045312848277314386149382),(624,981863890114265121),(625,76473708734158226540937271),(630,1441220604195176480),(631,12987052816778052313120),(632,15032655896),(639,132506252337323),(646,1058448728984338547),(656,1135039063399170220),(657,91282754466637057448337422),(661,130872972157180921396854798),(665,8671010163818981802098),(669,16107962401),(673,66524144861216),(676,134154512908402),(677,6369444173129812637842476311650351),(681,126458200187035),(683,12986944724889504055321),(688,13724936101522781667380),(689,990463861641951598581708652594),(691,136905641074802),(692,136905640812658),(693,481918149437308975),(695,131953609859095),(696,8486511180284925698087),(707,1441184320109936669),(711,916151799441142539984130727986),(714,120960977158294),(718,8523418198480667705551),(725,463901001410535438),(727,32989308600346),(728,5111746643766496111482519551737903),(731,106394622638968621897580576),(742,14315123789751604543522),(746,15089887040847405711394),(749,53330273763357),(750,3547451),(756,1008854148978057239),(758,623996741465770981068261556284),(759,3514653),(761,31738066224962816346259490),(763,14794739135668052885538),(764,3187043),(766,846820508149126327687409426454),(769,6774948800129883323955737816694798),(770,12987070831177165439005),(771,2914855805465093472273),(772,128657893703713),(773,15100780694),(774,871585959134110393705056444448),(775,3547439),(776,15033180193),(777,118209782169742),(780,10738704526),(784,3547447),(785,3383611),(787,1008892086827352125),(788,68723436552224),(791,309521584070576447957808676896),(793,30789479956497),(794,846820507706404471567714803734),(795,123159932780577),(797,3547457),(799,1117024664419754081),(800,3318099),(804,68726725247035),(806,118209782194321),(809,542278793642921171429886263318),(812,3514703),(813,1017933926604423282),(815,96723363809133159824875552),(816,129207382007965),(821,12986944727088460570656),(823,3383643),(827,3514715),(828,9298276030116244635762),(829,1085496717980950733),(833,123708951314577),(834,1441220604195176496),(840,13651153631026661179442),(841,1396182408629731366),(842,87971265175567),(844,16107307041),(845,1058448729051447410),(848,3416427),(850,1540340479873966102),(851,1121511768218574962),(854,1058473471284658290),(855,11476926618),(859,31738066224962816346284066),(861,3449203),(864,15772115122),(866,129208053096635),(873,12618090910408166268950),(874,8265123215508995792923),(875,10335035415),(879,10738581531),(880,56826525286097205461726660409856114694),(882,1008885487811043375),(885,139100771729565),(887,136349911810081),(910,16644489273),(926,837770147146154099),(935,71032952232058840738758770),(936,1135033560404377661),(939,1135039055613829235),(941,1099002566443196530),(942,842274297670320242),(945,120960977551547),(947,1098993770350174322),(955,9298240006267967471788),(957,113648325319804157141418100),(960,120410953048178),(965,98410317701146),(966,1121520564311597170),(985,8265105217604838694970),(1000,1860035030454681622),(1006,136351924568121),(1011,8634112177563386011744),(1013,986405978688839795),(1018,118210050842738),(1023,842273747041992818),(1027,1058473471284396146),(1029,1008908581581832225),(1030,9298212975316300472413),(1032,846779546565034098),(1040,842273197286178931),(1059,12765664862997775466522),(1066,8338910223695779127410),(1068,1558330689396105298),(1069,16107118649),(1072,9150566931048664883227),(1073,1117019166458298457),(1074,16106594359),(1075,136355549806681),(1080,1116992771199787031),(1083,1116971880478548015),(1084,12618090910408166268998),(1089,30789479899153),(1094,12987070831177367224352),(1095,3481959),(1100,2312442300355490579888528234397719),(1103,544961395582771217),(1104,1360113478899384334),(1106,1035945575932575886),(1107,1008906381753581615),(1108,9298276029017134923869),(1109,75264155630656302309892268),(1110,1080983767806124125),(1112,131951864815675),(1113,16980066362),(1116,136355549462585),(1120,123705125642382),(1128,132506184548448),(1131,15772123323),(1133,3514721),(1135,37782510941179011878223904),(1136,3481935),(1137,11806479223651947700256),(1140,76170591763467142023053466),(1142,1040449725382910154),(1144,6937208072123024050618929030815766),(1145,1441184319573041169),(1146,3481903),(1149,120409074057386),(1153,3383607),(1159,702640715096104976),(1166,1117015865104793657),(1167,13892845725),(1168,13893066912),(1173,109411734719758510718410799),(1176,12617998514),(1177,3506223),(1179,2892079),(1180,131956429471833),(1183,8265082711149895884847),(1191,138550948626493),(1199,1135026963334570077),(1205,1080990368231252039),(1212,481918149437284378),(1214,1135030266030686301),(1215,129206173802669),(1217,1080987070167130256),(1218,1040455773099507878),(1219,50031738830877),(1220,1117015862554853409),(1221,120410080493651),(1223,9298154412583192723617),(1225,1116981226327212048),(1226,85770027606044),(1227,102816753819802),(1230,15033663521),(1231,9298276025712023183453),(1233,13960339606),(1235,11806461172968749006865),(1236,11437499272096421175318),(1237,837748151007264784),(1244,16643465271),(1252,827016490278240970144882221073),(1257,1286289),(1259,15772434587),(1260,1117012560865607769),(1262,15772434575),(1265,9298001285247925452954),(1269,131953543487632),(1272,3481963),(1284,131951059410991),(1287,1035946125889749142),(1289,3449191),(1296,103367622207080622914215958),(1323,15100756113),(1324,1103503417425625244),(1325,120409141239978),(1341,14765744338),(1343,120409141239986),(1344,7505387856700126030729720984199195),(1347,16617195862012337906097615151594356742),(1350,123153624793184),(1355,114363102445713),(1357,113812004118673),(1358,120407261945998),(1365,1085494518957400233),(1377,108202661326189092844003375),(1386,13892796566),(1391,10335993889),(1394,3514711),(1407,136354475982937),(1408,127008761258150),(1424,15839617250),(1429,2908499),(1437,129205234262173),(1446,37782510941183409924735008),(1451,1441220604195110944),(1455,130306826453197),(1457,66498742345067553988231308),(1463,113809990828177),(1465,113810192154769),(1468,9298140877039728304144),(1469,138554572505149),(1472,14020088512500852293692),(1476,129206576603278),(1478,13624410257),(1479,11437499272096421175334),(1486,117659959296154),(1489,14905419600110645796898),(1498,119861331804371),(1504,123707608768654),(1520,1040455773166624934),(1531,1630427866859126826),(1541,13355929156955920621615),(1549,15053101674829869383732),(1560,123617277286604795088936994),(1567,9298086833846011830353),(1572,9150666051479267508390),(1581,8634098664021563957402),(1582,846818694760842776950768074774),(1595,9150566931049000927325),(1599,842273747780321437),(1602,13960339627),(1607,1121521114201645228),(1611,1843224),(1618,8265123242997524987979),(1619,118761685925911),(1622,9150620988537844391975),(1626,13872496536165609562167),(1634,72538648572195291275821096),(1636,108203104088588605979025455),(1637,9150639005135377129515),(1638,1080992565912002603),(1644,1116994968679555130),(1647,1135043453861503065),(1648,9298275991627162722397),(1655,129207784521915),(1663,15772287183),(1674,8043618171438351753274),(1679,1035945570160394329),(1684,1117015863359905820),(1688,1117024664017354841),(1689,9150593984536695742522),(1699,1008927825250754704),(1703,10335994001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1d38b2b0721 0xbd405485810926 0x223c57286cb1586 0x2a630e861f1206) (w 0x129a1c8c6110159 0x32c049899d0116 0x2094137824d074f 0xe443db88171036)) (q (w 0x138c05680cb098e 0x26e41ce8856815b 0x208c30884e30f8a 0x68c12440ad815a) (w 0xecc0ec806900ea 0x9260428621031e 0x762126c5bd0159 0x170c056401f803e))) (q (q (w 0x86431881150723 0x210a1cec24d040e 0x26a408583c90d22 0xd9c3e08b8f039e) (w 0x87435d80850c42 0xecc123817086cf 0x7643078a090f82 0x5c604286210216)) (q (w 0x1fa2123c03d1181 0x5c412387c1039a 0x42c0c7806900ea 0xd9c0428621015a) (w 0x9340d684e9045a 0x170c41e839d098e 0x2b61c8884f015a 0x127429c41718b72)))) (q (q (q (w 0xca442841ad8946 0x73610e86bb035a 0x5c63e081710881 0x1112123c083080d) (w 0x1734148868f071a 0x1943e0424d8baa 0x43c324429190a2 0x267401d8a9c821f)) (q (w 0x20921b3c0cb0126 0x14ec0b840138026 0x2b42df80ad0b82 0x5c61f48000815b) (w 0x9a409180e50011 0xf0c1c28b8f04d6 0x1aec0d680850c42 0xa32004c1cf043a))) (q (q (w 0x8a4113814f0ee2 0x6b41948009045a 0x87431885dd0d76 0x260e7845d010a) (w 0x2b425684e90f82 0x131c10b84f08247 0x91c253414f839e 0x32c0a789890076)) (q (w 0x57c2188452829f 0x53c04442478042 0x4ec091414f8246 0xe4606584b8851b) (w 0x85403484750141 0xe4437781cf045a 0x48e146814f0246 0x10a41b184270f69))))) (q (q (q (q (w 0x1bf466c805d08f6 0xcfc3e287b713a6 0x3d43a0405d840e 0x1f1c2a8805d129e) (w 0x1edc3e2833f0b76 0x183202ec123040e 0x2207ac63911b6 0x17405684e9095a)) (q (w 0x170c0914009874e 0x28240b140098012 0x274c083405d903e 0x8b4103805d0247) (w 0x45202ec84f0012 0x81c22e86310b7a 0x63202ec05d0f82 0xa64128829f030e))) (q (q (w 0x6b40728adf0106 0x1aec0348073171e 0x21410e82150c42 0x17208ac1cf098e) (w 0x152c342413b8276 0x9bc31d86210bba 0x8b408a813a829f 0x14f209dc05d0012)) (q (w 0x424247825d071a 0x3cc2e681e50bf2 0x92c04181450dae 0x18842ee86bb0532) (w 0x87414e8229044e 0x20d40e78115010a 0x131c09d87c50ee2 0x2b425684e900ba)))) (q (q (q (w 0x81c153405d8012 0x253a079c0ad095a 0xfac47189a70746 0x117431880090b76) (w 0xa3c411413b81e6 0x3cc22e86310276 0x16ec02e40f380ba 0x3cc2e1805c8277)) (q (w 0x58e1bb8a9681e7 0x3469985bb0625 0x1d408481e4830f 0x7961168114831b) (w 0x89c146c1450499 0x215c08a846b0452 0x6340d681e50ee2 0x21410e86210d76))) (q (q (w 0x4ec0e784c709d2 0x2b42568207030e 0x170c079805d0012 0x219c16e400980ba) (w 0x1a40ad871d07b2 0x2424a82070546 0x1e4248405d815a 0x4ee24a89d701e7)) (q (w 0x17454683230e6d 0x16f42dd813b0902 0x2410380ad092a 0x12d4151405d8b26) (w 0x9a41f8413b892a 0xf0c3b68d310342 0xdba0c3c22d0a86 0x207c69883d705da)))))) (q (q (q (q (q (w 0x61e116803f030e 0x17409d85bb095a 0x22cc10380ad0012 0x129202ec5bd083e) (w 0x61c3e041e5892a 0x81c0f2813b095a 0x213c02e80ad0012 0x3dc0ef81b6830f)) (q (w 0x125405d84d908aa 0xfb465a40bb83ca 0x9a4412877307ae 0xf0c0d0831b04de) (w 0x8b42a1867f0d96 0x4ec01f84ad0432 0x240c380bb03ca 0x6de02e8207015a))) (q (q (w 0x1b6c1f383e506a9 0x84c20686290786 0x208c42b826f0432 0x22a43e28771106a) (w 0x61c05d81b71026 0x1740f2813b007e 0x61e10380ad0012 0x34c05d804900f5)) (q (w 0x79409d81870093 0x2410380ad00ba 0x584310801e80bb 0x1334403401f810a) (w 0x125400f836f0206 0x174006822d15fe 0x208a00fc009015a 0x7e02e801f0c22)))) (q (q (q (w 0x12400f40bb8b7a 0x2402e800d0176 0x1c3a004c0ad040e 0x2200fc10713a6) (w 0x16fc3bb40498b72 0x10fa02ec0090092 0x12402e867b062e 0x14f4041898a80bb)) (q (w 0x87435d81cf04a2 0x122c0a184fd0f82 0x164425d83da8177 0x14f4112854f0702) (w 0x122c0e789a90a72 0x87435d80850c42 0x1a402e87c10277 0x2b4004810105b2))) (q (q (w 0x11ac0d182c2830f 0x18c4428855916ae 0x214310818d0432 0x73c29e838d0a72) (w 0x137a0dbc21d0d76 0x45414e82270452 0x87435d80850bba 0x14f41c681b7039e)) (q (w 0x94c3e081cf031a 0x21410e86210d76 0xfc02e848b0092 0x16fc0248521030e) (w 0x2ec28241878012 0x2ee0c3831700ba 0x87435d82830a79 0x81c05d8b5f0702))))) (q (q (q (q (w 0x16fc0c3805d0916 0x83c3da405d8012 0x12c205dc7b70f8e 0x4ea0c3c0490a42) (w 0x14f41c08101194e 0x87435d81cf0916 0xe2419488148203 0x122c29e8101007e)) (q (w 0x6b402480ad09d2 0x240e7821d0d76 0x8601080f28203 0x1f0402481010eed) (w 0x64c4c240f380ba 0x50c1288083018a 0x8610380210a06 0x1aec01084dd0c6d))) (q (q (w 0x148402e80ad043a 0x131c00680cb0092 0x860c380f30112 0x13a43e081cf0399) (w 0x20c14c40f38092 0x118c13784e103fe 0x11aa080c815100a 0x40426e8013026a)) (q (w 0x73c263821d0d76 0x2b401080f30112 0xa42010c05d0092 0xb241f940f38092) (w 0xc0c060835b00d2 0x26ac05380bb0106 0x1ed406d84290712 0x32c1a187b70f8e)))) (q (q (q (w 0x39c14640bb898e 0xa7411382290496 0x1aec0c681ad022a 0x21410e86210bba) (w 0x2ec060c1cf098e 0x2b425684e901e6 0x89c08740bb8092 0x10a43b681450346)) (q (w 0x19ac2358629029e 0x73c3f4880f10a2 0x124274881f0f82 0x2ec10c867f010a) (w 0x30606087c08177 0x12b427480210176 0x242df805d015a 0x242df80f28043))) (q (q (w 0x92c073824c80bb 0x89c114818d035a 0x18842ee86bb053a 0xd9c042821d022a) (w 0x2240e784c709d2 0x1740108165095a 0x137422640bb815a 0x10a41c485a303de)) (q (w 0x1b6c33b86bb04de 0x20410e80130202 0x4e0e784c70432 0x22400984b90405) (w 0x8402480ad02aa 0x30405d805d0196 0x17405684ad09d2 0x242e080090b7e))))))) (q (q (q (q (q (q (w 0x3ec16087768027 0x56c22581df0736 0x16e4190843e8043 0x12540104049892a) (w 0x16e4079800d0092 0x4c10380ad0012 0x158a004c0090b7e 0x4e0f985f703a2)) (q (w 0x2822010c03b0125 0xafc0c0404993a6 0x16741bf405d85b6 0xb042ce845e815b) (w 0x131205dc18106fe 0xaf2060c06902e6 0x5ca073c32d075e 0x67c0d8846700d2))) (q (q (w 0x2142a181070c42 0x3ce10388b9109e 0x22e40798633003d 0x16e429d801f840e) (w 0x31c06080c481e7 0x214207dc0cb0042 0x1963e0806501e6 0x192079c109031d)) (q (w 0x4062de80658a76 0x12e2084c3930705 0x170400f410f81be 0x1704032401f80ca) (w 0xc4401d80c0826b 0x214310806508ea 0x7c10388b90d32 0x3ca032c0650b82)))) (q (q (q (w 0x68c19580c180ea 0x3334104846b0342 0x22e44168851108a 0x21431087c1040e) (w 0x2400f84c70202 0x11b200fc13500ca 0x1352032c047098a 0x16ec00f40f38416)) (q (w 0x4d62e1801e8203 0x336417e859902c1 0x81c3e2833f07d6 0x4043e382190c62) (w 0x7c2df813b8f6e 0x68c44c4145826a 0xe140ec818f04ee 0x188410c8631034e))) (q (q (w 0x39c100414f810a 0x337c3bd836f016e 0x8b41f5826b04d2 0x1dcc412884310ae) (w 0x8643658631040e 0x208a073c1450202 0x55613788e3065e 0x51410c863101ce)) (q (w 0x7c2e1801f0b7e 0x3ea044c08901cf 0x21431080fb9372 0xbac1bd414581ce) (w 0x56e006810110ae 0x131c065810b0491 0x206c108884082cb 0x10cc10482a102ca))))) (q (q (q (q (w 0x2240a2815b04de 0x131c06582190db6 0x16fc07380090c12 0x4ea044c135003e) (w 0x2da073c01f0b86 0x9ac1348cdf080a 0x215c11683eb0806 0x12b41038773104a)) (q (w 0x40410c86310112 0x864318815501ce 0x39e00f85c301ce 0x39c31085c301f5) (w 0xcf207dc01f010a 0x8bc082836f0256 0x8c40848296826b 0x20457280850c42))) (q (q (w 0x1904174841a8213 0x4ee0d08ba30be6 0x228208ec3ad0239 0x474082818f0d2a) (w 0xecc2cc837505da 0x183c205808f0276 0x20457280850c42 0x16042ad855d196a)) (q (w 0x4ee10c86cb045a 0xc9c37080bd006d 0x2284245807500e6 0x4840828455031e) (w 0xbb435b83b3023a 0x156c09d87b5079a 0xc4c2c084cd0aba 0x202c3d980db196a)))) (q (q (q (w 0x1d843dc87c70f6e 0x1b2c04484ad040e 0x214310860f0432 0x8f4350808115ca) (w 0x131c00680cb0202 0x39c004860901f6 0xadc60d4037845a 0x7140d086b70baa)) (q (w 0x1582039c56b0766 0x1a7436384d3056e 0x1cc13582690baa 0xbac65a8581026a) (w 0x1b2c3b98839104a 0x1ce0a5822d0432 0x10cc03ac0c107a9 0x82413781a10346))) (q (q (w 0xdc0a5811500e6 0x1b6c04484ad045a 0x2142ee86210432 0x3ec263800d0202) (w 0xde07380090c12 0xa840d081a300e9 0x215c665820904de 0x182401b87c5106a)) (q (w 0x40404285dd0c42 0x3ec07384c70012 0x7c2df801f0b86 0x1c3406a87308013) (w 0xde00487a6803f 0x24098405380a6 0x1d6143836880e7 0x236c12580b50f6d)))))) (q (q (q (q (q (w 0x62c31886390c46 0x12bc05c81c304ce 0x27ac4c1813700ce 0xd7402780e30802) (w 0x3214255819f15fe 0x66c03b8143002a 0xda423884c5072a 0x14c02380730232)) (q (w 0x2262dc817a80a7 0x20433b8a81108d 0x8f4350821d0d76 0x9d42d740c18712) (w 0x6c4041894f061e 0x35602380770c26 0x67c034862911e1 0x154c01184a908da))) (q (q (w 0x35401f88a5103e 0x11c04087c115ca 0xdc029809d0b72 0x39e261825481ab) (w 0x31c0d882e101c5 0x3ee02380770c26 0x38c2b3845b16c5 0x67400c821b0a92)) (q (w 0xc5423681790322 0x120c0738023002e 0x1e3407d88a50aa6 0x16e404e8089092e) (w 0x14c06a804700e6 0x19c0bc80b8802f 0x260c4f5840101c6 0x12ac6428015009e)))) (q (q (q (w 0x13140ce819b072a 0xdc08c85b9008e 0x120a00bc053002e 0x6600680cb0aa6) (w 0x1314255404f802e 0x13c08c802100a7 0x2400b80cb0262 0x5a010c5c1002f)) (q (w 0x216c21d404f8b7a 0x13c4a781f90786 0x8642ee86770db6 0x27401080850102) (w 0x268a010c017021e 0x12a2027c0770482 0x13c452802301da 0x16f4023810f129e))) (q (q (w 0x6400b80730042 0x8602380748033 0x131464284870955 0x1cc08c8047033a) (w 0x14a00bc019002e 0x207200cc119008e 0x1edc3f388050182 0x22941818553005a)) (q (w 0xb943db404f807e 0xa1c123846c80a7 0x11bc309406780e6 0x19c2e1809d009e) (w 0x16fc0238073002e 0x1c073404f802e 0x1e00b84a101fa 0x27400380fb085d))))) (q (q (q (q (w 0x5c24c84970b86 0x1ca003c073009e 0x113a010c0070042 0x2f8458084670a5a) (w 0x5c010849b08ee 0x8603980070232 0x2bfc0c487d10c61 0x13fc034819f0592)) (q (w 0x674032819b0716 0x464022803f008e 0x1c010836b044a 0x5c2df8073002e) (w 0x32c00c8006802f 0x1e00480170262 0x132400bc07708ad 0x10da00cc007006e))) (q (q (w 0x18fc40f84c900ee 0x660218019006e 0x28241e5847f1329 0x31c16680e10f82) (w 0x203c51087328043 0x2b940108069013a 0x18fc40f803f0102 0x213c0038037002e)) (q (w 0xefc08840178086 0x148a010c0770c26 0x1052022c02f007a 0x18fc004881f0b7a) (w 0xdc00380170032 0x11e5c68682802f 0x7e40e80cb003e 0x1d2a027c08b017d)))) (q (q (q (w 0x282032c09313a6 0x9b40328619008e 0x314041804f12f2 0x1c31f801f0196) (w 0x10c00c8037002e 0x4fc05281aa802f 0x176c2c3842b010e 0x20446d85ef04da)) (q (w 0x118200cc2190c62 0x1cc00b87c500c6 0x13e00c8758808f 0x20d43b888130116) (w 0xcca032c063005a 0xac18082390342 0x9bc2768b570562 0x13a42dd802b904a))) (q (q (w 0x2e22033c7691046 0x16ec4128b57127e 0x19410c8631000e 0x1cc0238017013a) (w 0x1d602180170b86 0x16a044c09d00c9 0x16ec412826f0a1e 0x229418184f50672)) (q (w 0x206c40b814b0042 0x8f43508085103a 0x16e03489a28043 0x5c00485c30041) (w 0x1cc03a80470112 0x1b9416f4021800e 0x1c4c0d281688143 0x170c05040b99996)))))))) (q (q (q (q (q (q (q (w 0x224010802f007a 0x1d40398017008e 0x154c0624017800e 0x5c065800d0086) (w 0x86137862e802f 0x23b418f830317ed 0x33fa01ec14b05b6 0xf1405b804786ba)) (q (w 0x1d6427881f002e 0x22600b80770381 0xddc5bc81950e71 0xad467f800706ba) (w 0x12b41a18773102a 0xfc04e85bb09d2 0x1cc00b83c50112 0x9bc19240a180ea))) (q (q (w 0x224029803f0142 0x1d4039809d0b76 0x15441e787288143 0x306412826f017f) (w 0x16ec04480530142 0x14e0398075013a 0xad2050c6770291 0x1dc4411899f0772)) (q (w 0x22401f80531026 0x13a42568343013a 0x5c03980750b76 0x5c04a81bc80a7) (w 0x14e03a807300a6 0x1b2c40783870001 0xd0c07f8219007e 0x274029849b095a)))) (q (q (q (w 0x212a03ac017078a 0x1efc2dd880d0042 0x14c04e8075078a 0x16ec03a4021802e) (w 0x205413781e680eb 0xa9401e803f0002 0x1a841ae838700ea 0x8f405b860f0d96)) (q (w 0xf1401080850432 0x5c25680070686 0x184c01f4021813a 0xee405c8001005e) (w 0x1d64307808b16de 0x1dc44098019010a 0x27401087c5106a 0x14c25680070686))) (q (q (w 0x2342000c073002e 0xee4394823b0156 0x43db8823103e 0xbd2000c017095a) (w 0xd6401f82c900b6 0xd744228045007a 0x2dc572860f0d42 0x1f040408085047a)) (q (w 0x5c1e28053000e 0x16e40682b28043 0x268c1ac80690d49 0xf401f80758086) (w 0x2b9430786a106ba 0x21411e82a5016e 0x842dd805b0102 0x5c0298007078a))))) (q (q (q (q (w 0x10444124021813a 0x21440f814b0b76 0x243db8817103a 0x16ec2088856807b) (w 0x20d46658085109e 0x2401e80210f8a 0x60008053000e 0xcc2010c37d0d11)) (q (w 0x832029c0010012 0x1ccc137823b07de 0xfc3e088510eae 0x5c00085bd050a) (w 0x1c9c1a5871680b7 0x170c02d40898e72 0x254069405b8002 0x16e000801700b6))) (q (q (w 0xd6204ac3ef0e65 0x21e2051c0a306da 0xbc05182c9012a 0x2b94307880f0762) (w 0x204042803f0206 0x1c04e80ff1892 0x16c24d81e30002 0x42e18053002e)) (q (w 0x1c004841480a7 0x402985bd00b6 0x41fe80010b86 0x32c48f899c8003) (w 0x1f1c68a830080a7 0x334044405b929e 0x34c0fc84c700b6 0x16f4065891f013a)))) (q (q (q (w 0x16e00b800100a6 0x215c4308c77014d 0x247c02d87c51026 0x34c2de84c70196) (w 0x5c0008053013a 0x11436f8978802f 0x16f44a787c1003e 0x14c23980850c1e)) (q (w 0x32c48f8017000e 0x402985c30002 0x103200bc5b90003 0x2744078851008e) (w 0x1d5200fc017103e 0x33344c386290092 0x2743e0880f10a2 0x16fc003801f002e))) (q (q (w 0x1e00085c10002 0x400385c100a5 0x1e1d482788003 0x5e31f807707c1) (w 0x424d84b70c7d 0x213c2168452803f 0x5e01b8017003e 0xe7c03b80990921)) (q (w 0x403b873d0232 0x1040af8198803f 0x16e44288629033e 0x1a449c80f0806f) (w 0xb9c081873d008b 0x20f44b58037108a 0xfc00087e90f82 0x5e0398017003e)))))) (q (q (q (q (q (w 0x46425b84530935 0x4039801f002e 0xc243994017903e 0xe4504852a808f) (w 0x1d52024c077005e 0x264045880f0032 0x1db403980490c26 0x5c04287c1105a)) (q (w 0x20f4022845680b7 0x226000803f0fd2 0x72421c84351989 0x4a409782cb0342) (w 0x41c034830f0ad6 0x274c06488b10eaa 0x333407c870f0072 0x1fa41e08099108a))) (q (q (w 0x183c3e0845d0cfe 0x16c000803f010a 0x15c1de4095802e 0x203c00c875513a6) (w 0x1fa402d8089012a 0x1cc3b6882d0f82 0x5e40f8001002e 0x18fc02bc04106d1)) (q (w 0xe64507405b80ee 0xe0442c84888113 0x22204ac077141e 0x8ec09140a380ee) (w 0xfc1eb83510e66 0x4427805b014f 0x1f0202dc0090f4e 0x25201bc05b006e)))) (q (q (q (w 0x10a40f8867f0cde 0x20c05081be812b 0xec32686130eaa 0x2144137809506a2) (w 0x22440785b90616 0x6ba01dc7e900ee 0x16e44b588511272 0x1f04416803b007e)) (q (w 0x5c00487a70fd2 0xdc422800100b6 0x203c62d84ae8077 0x67c0a98b4d1156) (w 0x119c2388395098a 0x24e442889850082 0x46402b85b900ee 0x402d80370076))) (q (q (w 0xde00487a70f82 0xfe201dc0090839 0x19341a88a0908a2 0x333418584170eaa) (w 0xd24151880f108a 0x1f0400487a700ee 0x29c02bc0010fd2 0xdc00b884f0076)) (q (w 0x282446f403b8002 0xdc3e0800106a2 0x283c33b81ea80b7 0x19343aa80870292) (w 0x1dc407842900b6 0xec2dc885104de 0x1f0400080090f4e 0x5c00080770112))))) (q (q (q (q (w 0x353a02dc0090f4e 0x274c06780878132 0x238433f89c90e1e 0xfc022824f0432) (w 0xdc3f4883d00b6 0x14ac04240458002 0x243d38a0908a2 0x21c02dc0370002)) (q (w 0x125401c82888113 0x105c4e98754812b 0x2544228ccd0616 0x5c02d8089101e) (w 0xdc00087e90f82 0xb14299405b808a 0xea044c49502ee 0x8430240958b72))) (q (q (w 0x1d5404a885105c6 0x24e43e0882d1162 0x15c02d8089199a 0x243d3803b008a) (w 0x8601b8001002e 0x1c3c2ab893701f1 0x8204ac7e906a2 0x224666809513a6)) (q (w 0x15c01f805b0e66 0x1e9c01b803b008a 0x5e00b80010012 0x863a581fd0e51) (w 0x18d200bc017103d 0x17f201bc7df0572 0xdc167843d1a3e 0x5a01bc069066e)))) (q (q (q (w 0x244427403b8b82 0x403b839e808b 0x16e314813c80af 0x170400b810f0089) (w 0x7f43994045802e 0x16a044c9d30eaa 0x2243e080171412 0x213c3e082190c62)) (q (w 0x44a00bc03b008a 0x5e00b869913a6 0x2e0401dc2f71745 0x11631482b104de) (w 0x5a02dc5c3002d 0x17541a940898b76 0x13b40d082328123 0xd7c1bc40958c52))) (q (q (w 0x22e04581fe8143 0x26400f802309ad 0xf1a008c0170022 0x444be85ed00ca) (w 0x1cc044808b129e 0x1bec1b184428023 0x4004879d0f2e 0x1fb41b189928117)) (q (w 0xedc03480c300c6 0x19fc047809f016a 0x304411409f8432 0x27c03f40a78f6e) (w 0x7c01f8aff014e 0x1ca200fc08b0002 0x1edc4118825060a 0x18c433f860d00ff))))))) (q (q (q (q (q (q (w 0x2ae10c808b8002 0x460088089003e 0x5b200fc23502dd 0x19fc36d84ef008a) (w 0x1e5c3d5845d0c62 0x1e4c3af879f0f3a 0x11600080170012 0x1cdc42b816b0129)) (q (w 0x1f1441a87710fda 0x18c449988db00c6 0x400b85bb0432 0x1da4015882280c7) (w 0x86436d86310f6e 0x5c27485bb00c6 0x11fa015c011008a 0x7843a583a1003e))) (q (q (w 0x7e3b487b70b26 0x1bc5d183a504fd 0x18a413785a10a6e 0x7c41282710aa2) (w 0x52c27b8303060e 0x206c3f3881d1816 0x205c3b487e11046 0x1b6c36586310f6e)) (q (w 0x93c4f8888f0432 0x7e000821d0d76 0x7a037c001088d 0x44022802b00c6) (w 0x16ec032831a803f 0x236c02b802b802e 0x2072022c0451266 0x201403387e71256)))) (q (q (q (w 0x18c400b87b70fc2 0x93c4f882190db6 0x16ec04540578002 0x11402b4063802e) (w 0x1c8c44f8700808b 0x4400f804480af 0x7e08c84528023 0x1dc23c81f70485)) (q (w 0x7c24d8aab096e 0x5c008800100e6 0x7e1ff87c48023 0x253c1e182730235) (w 0x5c2dd89d3003e 0x11603b8086803f 0x29c00f837110ad 0x274c0fc804515fe))) (q (q (w 0x7e03980170b76 0x2dc17984ef000d 0x19fc154862911e6 0xcc0d283630c62) (w 0x1e5c3d586fb08ba 0x243c9879f0f3a 0x69438640078002 0xbc081852b081e)) (q (w 0x183c03b86130e7a 0x30fc05986f28013 0xfc57f83d706c6 0x108c04786610012) (w 0x19fc2db805701ae 0x4037845d010a 0x1c4a003c40b000e 0x1c3e2885701a2))))) (q (q (q (q (w 0x4400f80170b76 0x1c1c0688824800f 0x7c2dd80070f6e 0x62003c011002e) (w 0x276469487190e56 0xb4c052400987f6 0x80417988390ee6 0x253c2ed82730b0e)) (q (w 0x5c2dd81f912be 0x102410c85eb0c62 0x204a008c00713a6 0x4441a8771009e) (w 0x4600389d30812 0x1d2c13685bb0bd9 0x5c4e980110f6e 0x1c10c8063000e))) (q (q (w 0x1064003c0170b86 0x2674003401180b6 0x1fba003c05b0022 0x463f0874506e2) (w 0x1e00b85bf000d 0x68c0d082350121 0x9b42ed83c30402 0x7e03b81b88033)) (q (w 0x18c4000809f00fd 0x1a42ca40338432 0xfc10083b70846 0x116003808f003e) (w 0x7c57f8033007d 0x224039808f000e 0x40518072803f 0x644ca4033800e)))) (q (q (q (w 0x194c12d80108033 0x664034802315fe 0x67c04c80410922 0x4019803f061e) (w 0x10600f8089129e 0xd84014801919c1 0xcd400883870402 0xfc0008aff0fba)) (q (w 0x93c44782190d96 0x1eda008c94f0786 0x10400888230042 0x7c10c86310112) (w 0x274c05540118066 0x4400cc0170b76 0xce0328408803f 0x1b54136878b02cd))) (q (q (w 0xcc3db874b0742 0x8643188011003e 0x44015403380e6 0xcc03982190cfe) (w 0x1edc00f80208023 0x86431880111046 0x119a008c0170b86 0xdac08c82250502)) (q (w 0x1c0088073002e 0x32403483f2803f 0x136435684cf0592 0x196c33c80250702) (w 0x16ec01f84950cf6 0x1cc1a4808f002e 0xf2010c0070022 0x7c57f8021008a)))))) (q (q (q (q (q (w 0x7e03980070692 0x5c0da80e300b1 0x275c19088e88043 0x16ec00f84950cf6) (w 0x9600b8011000e 0x2640348aff076d 0x86433f8469010e 0x840008025007a)) (q (w 0x16ec1a4803f003e 0x1cc00b8011000e 0xd5a00cc019003f 0x1cc00b8011000e) (w 0x10bc07e40218032 0x277459086130a32 0x5c24a80311556 0x242044007800e))) (q (q (w 0x1c2d882930402 0x25f400080850bba 0x5c00885bb0032 0x170c010801f00e6) (w 0x267420c8001802e 0x16fc00b85c30002 0x1e1228001802e 0x2004c6c50001)) (q (w 0x76c000401183ae 0x660ac8000802f 0x200fc09b0001 0x2340004021812e) (w 0xae1308000804b 0x2018c2630001 0x994000403384be 0x1060ee8000807b)))) (q (q (q (w 0x2022c1570001 0x1a6c000404f9262 0x16659d800080af 0x202dcbc10001) (w 0x265c000406394b6 0x19e099800080cb 0x2037c75b0001 0x1d9c00040738eba)) (q (w 0x22663f800080ff 0x2045c7eb0001 0x278c000408d87ea 0x2466778000811f) (w 0x204ac7ff0001 0x7ec00040978d82 0x26e3b180008133 0x204fc2f90001))) (q (q (w 0x143400040a39022 0x29e46b8000814b 0x2055c1d30001 0x9c00040b3890a) (w 0x2d612b8000804f 0x205cc8210001 0x12fc00040c18dd6 0x33653f8000818f)) (q (w 0x2036c06d0001 0x1fd400040d190aa 0x35647d800081a7 0x2030c0610001) (w 0x248400040d79536 0x3b6209800081cf 0x2078c1270001 0x1c0ea40018006))))) (q (q (q (q (w 0x1e003814e8007 0x207c42882370ea9 0xcba07cc76d105a 0x80207dc26707d6) (w 0x4064be80ff95fe 0xaac259857705e1 0x344246888f0712 0x201424b881d049e)) (q (w 0x4163f9881b059e 0x17b2083c001007d 0xcf2087c8250c4e 0x762088ca090682) (w 0x47208ac1c7044e 0xfac2bf858105de 0x46611686310d96 0xa54095814701e5))) (q (q (w 0x23d40b440f38b56 0x72c173411b849e 0xe1409680128243 0x1aec00281830a86) (w 0x51c10e8a131992 0x188408581150242 0x2c12e4005810a 0x8b4349818f03a2)) (q (w 0x144508ba301e6 0x214310860f022a 0x8745098cc905d2 0x1ce2002c10b05ce) (w 0x2e40a88571442 0x4e11f81170165 0x19408b801901f9 0x6610f8223007a)))) (q (q (q (w 0x68c11983ad034d 0x18c433f80a10342 0xc04219803a80cb 0x13bc35b857f0536) (w 0x1b6c365808111b6 0x21431d82b10432 0x30c41c2403b8aa2 0x236c0a8803b061e)) (q (w 0x8c01e403b8102 0x223442b40a18842 0x1d92079c8231026 0x3ae07480eb0b1e) (w 0x22a440983e30059 0x7ba08ac8011046 0x2f4543834d065a 0xeac32f40bd85a2))) (q (q (w 0x16e403680850c76 0x114408d412193a6 0x1b405c81431412 0x9407c411b8242) (w 0x16e408d81218106 0x12602486128237 0x135c0674123810a 0x324013803d0046)) (q (w 0x19a01ec9d30072 0x99c0158033008a 0x236c01e8a090316 0x48c042863b0102) (w 0x40c22888a08067 0xf411f8a090166 0x20446d81230066 0x1b408d80850c1e))))))))) (q (q (q (q (q (q (q (w 0x172019c5b90242 0x1e456a403d8086 0xf6019803d008b 0x44202ec8650cbd) (w 0x50c3d3805d01ba 0x18ec03680b901ce 0x16e401e8033010a 0x20c2dc80f8807b)) (q (w 0x2b5201ec03d004a 0x24e4446406780ee 0x236c40f8851101e 0x27403380798102) (w 0x8401e80330b72 0x36c01c870e8067 0xcc06580c5103e 0xf4012899c807b))) (q (q (w 0x219c08640338066 0x213c27783850342 0x1fa4256881f1172 0x1b2c04088db006a) (w 0x1b4019876d0432 0x1c7422f817e806b 0x2b5405280690936 0x11401a803300da)) (q (w 0x219c1004035806a 0x7c012881f115a 0x11a01ac033006a 0x214030863b04ce) (w 0xd4019881f109e 0x1541a380bc807b 0x21e42128345071e 0xfdc1eb83890da6)))) (q (q (q (w 0x236c09187fd1a62 0x20432c8ae50cee 0x1db440f884f101e 0x1b401e87e9105a) (w 0x5c201ec0350066 0x203c3fe863f095a 0x124416881f109e 0xf41a1809d010a)) (q (w 0x8401a803300da 0xd62df8033863a 0x80403e82af10c5 0xf6042862100d2) (w 0x116401e82c70f39 0x1a4042871d0c42 0x32424d83d90846 0x29426b84210136))) (q (q (w 0x1b405c80230036 0x70c07d804e807b 0x324034871d042a 0x18ec05c801b0262) (w 0x322022c035010a 0xd3c01c818505ae 0x150c4d38ca50e0e 0x208c48e879d103a)) (q (w 0x116416480450fc2 0x18ec040865900da 0xd401e80850c42 0x189a01ec0a50936) (w 0x14383804793a6 0x1f9c40e89a707d6 0x205c411879d1036 0x1b401e80450ed2))))) (q (q (q (q (w 0x29401a80850c76 0xf62dd8032800b 0x108c224838114f5 0x1ec4bf898e808b) (w 0x6400880610642 0x16ec00480770186 0x261e080050066 0x88411280f5034d)) (q (w 0x277405384c104ce 0x1dc30980ef0072 0x462df802d0b76 0x183400cc9d30201) (w 0x4404088db0093 0x1401985bf0b76 0x99c02c40118012 0x43c394823b0786))) (q (q (w 0x4441180090b76 0x26a004c0330b7e 0x21c00e80611a8e 0x4603b86130186) (w 0xb5441180bf1049 0x354034802715fe 0x18401180c904ce 0xf400884d70116)) (q (w 0xec3804011800a 0x5f40d287090e26 0x1964307852b0c06 0xc3200ec081010a) (w 0x1f8440e8805194a 0xe416484ad003a 0xbc03b80ef073e 0x16ec0368613006a)))) (q (q (q (w 0xcc00280090022 0x2bfc0248c5c803b 0x20446d8ae500d2 0x228430686e48077) (w 0x1f8201ec9850206 0xb60168115020a 0x20446d849b0079 0xb601680850c1e)) (q (w 0x274c4be80ff021d 0xec064802f005a 0x16ec036801d006a 0xcc00280090022) (w 0xddc64280b8800b 0x1bcc5bc815c8013 0x1c7431987130e0e 0x16ec004809d006a))) (q (q (w 0x26002803300da 0x1d418783d31005 0xd741b281a5076a 0x80405b80eb16f2) (w 0x317407983870032 0x236c31d86cb0d76 0x21410c821d15ca 0x16ec2df8aff0102)) (q (w 0xcc036806900ee 0x2b540048005013a 0x2e2002c021000a 0xc7400240098036) (w 0x12008c5bd000b 0x3845b9401994ae 0xf0c4878714803b 0xce2e08004805b)))))) (q (q (q (q (q (w 0x197a016c6330059 0x1c74042863b0b86 0x4403680050066 0xd4004805a806b) (w 0x16ec1de4009800a 0x6c01c802b04ce 0x8ec43b402b8c26 0x1704042802d0a56)) (q (w 0x182c01780390056 0xae64b80770c26 0x2004381889f0e49 0x3240138030806b) (w 0x228419e802f0286 0x99c11280b30206 0x2141de83850c1e 0x9e03685bf1412))) (q (q (w 0x37c05881430111 0x7a413d81f9024a 0xbe0f68267040e 0x7e425680370c15) (w 0x18442881e9005e 0xe1401a882d04ce 0x295c504876d077a 0x214307808115ca)) (q (w 0x4401385c30056 0x1b4002800914ae 0x7a40058034804f 0x2045728a0903f2) (w 0xb241b983588017 0x1a406f83370016 0x27456a80e70086 0xd4008808115ca)))) (q (q (q (w 0x7400480670066 0x260368005004e 0x2400c82fb0009 0x2dec15640058042) (w 0x282445c83848013 0x4600280008017 0x661c281a1000d 0x7609c827b000d)) (q (w 0x9e10c806508f9 0xae4ce83190125 0x2142017c1b3101d 0x1ccc416876d004e) (w 0x16e43f487a7103e 0x9e03680110056 0xbc018c01f076d 0x1ccc416876d0ade))) (q (q (w 0x2bfc3f487a7103e 0x9c008803f0056 0x6a43a8402780da 0x3a41ee8002805f) (w 0x42c0c781d900d6 0x5ac09c81a1005e 0x1b4115847d1106 0x214310800d000a)) (q (w 0xc3a019c21d1426 0x7201ac21900ca 0x1e742b888250456 0x1b43b488170e52) (w 0x16fc013401d800a 0x9ec0858006806f 0x1cac38c87390e5e 0x1e0403140078786))))) (q (q (q (q (w 0x80413e8cde8073 0x18344e9895f03f2 0xee10c867f001a 0xec45380471049) (w 0x16ec1e182670072 0xdc38e800d000a 0x242006c06d004e 0xe600284950642)) (q (w 0x3f426d804b0e9d 0x31c01c844b002e 0x5e00285bb092a 0x206c0a682cf0151) (w 0x1b439487e11046 0x1140d54039800a 0xfc38e80390c22 0x86433f84e915fe))) (q (q (w 0x3400b808115ca 0x4c42058027006e 0xa415e88428073 0xcb41d7859903ea) (w 0xdbc17f81a107be 0xe1400e83d702c2 0x86433f80f30786 0xa6036821d1426)) (q (w 0x13c42f480d9058d 0xfc38e85bb0052 0x5c042862115fe 0x1b40138037001a) (w 0x1ce200bc1310072 0x1343948723032e 0x70c10a887100e2 0xe1c03180cd0286)))) (q (q (q (w 0x8641e186cb04ce 0x2bfc01f80050b76 0xdc38e80270816 0x4c400680170056) (w 0x1ce4277811c802f 0xdbc39487190e46 0x12b407983870212 0xa433f86cb0346)) (q (w 0x16ec10c83c3070a 0xac00b813100da 0x1c74006803f15fe 0x5fa006c027006e) (w 0x170400640178ade 0xa60708b9c804f 0xa2015c5bd0019 0x40058009004a))) (q (q (w 0x34002806d0056 0x942654001804e 0x170c00080098226 0x47c0394001801a) (w 0x2e002809f022e 0x3dc0dd800f00a1 0x119414582bb0676 0x296403784970016)) (q (w 0x3141cb80af01c6 0x5413380a10136 0x15c0ba80230036 0x7c06a80cd063a) (w 0x14000804100da 0x1406980008017 0x86433f80ce801b 0x402080c1001a))))))) (q (q (q (q (q (w 0x1642006c00b000a 0x12f42b486a7176a 0x323c009807301fa 0x125c0ba85c501a2) (w 0x2340108097012a 0x104006801101a2 0x2e00580050002 0x502006c00501a5)) (q (w 0x1a4102807f0702 0x10405180b5011e 0x3401f80050042 0x1c2437b8034801f) (w 0x99c30387070de6 0x3b44e980a30286 0x16fc57f800f004a 0x3c403680ab001a))) (q (q (w 0x14000800b0b76 0x295c1de400b863a 0x1b400280a304ce 0x3600580010042) (w 0x252005c5c30015 0x32c01080050d5e 0x6000800b001a 0x1e2005c2590299)) (q (w 0x1ccc038881f0062 0x16fc2e085b91272 0x4c403680bb007e 0x1400083430156) (w 0xee4084884e801b 0x4401f84ad0b7a 0x2ac098800d0b76 0x1ccc00280010686)))) (q (q (q (w 0x264016400f8b76 0xf0c0b183bb04ce 0xdfc16d8011015a 0xd0c055806d08be) (w 0x99c0274011800a 0x166410040138786 0x1ce439483b90232 0x1c407285c30e56)) (q (w 0x8540ec88710ade 0x18840d180130386 0x86404283c3070a 0x1b40078011007e) (w 0x2ac098871d095a 0x400680050686 0x2dbc43283ca801b 0x864318805d004a))) (q (q (w 0x141a180ab0262 0x16e42df800100da 0x16ec00b8106801f 0x34007871d00da) (w 0x1400083430156 0xf2c06b8b7a8023 0x6442b4013855a 0x1b441a8771195a)) (q (w 0x6439c4015800a 0xcc085872b0e32 0x18cc2e1801d005e 0x1c7400880130786) (w 0xd0c055800d001e 0x4e000806d000a 0x1dac0a0805f0005 0x1c41f78217104e))))) (q (q (w 0x1c002806d0016 0x6840d18013007e 0x1c7400a83c3070a 0x41a180ab001e) (w 0x340368011000a 0x9f406b873e8007 0x1eb431983c30df6 0x3c38e80110006)) (q (w 0x41a180ab00da 0x170c0044003800a 0xd0c055800300a6 0x50002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h55 h56 h59 h61 h69 h76 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4122,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1329 82),Z2252,Z3506⟩,⟨Z590,Z1533,(R u128 Z2475 128),Z3759⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3906⟩,⟨Z1130,Z2064,(R (R Z3094 u59 59) u64 64),Z4025⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4138,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z674,(R u32 Z1623 32),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z970,(R u69 Z1898 69),Z2805,(R Z3926 u76 76)⟩,⟨(R u32 Z1184 32),(R (R Z2116 u73 73) u97 97),(R (R Z3200 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨(R u79 (R u69 Z340 69) 79),Z4156,(R u79 (R u69 Z340 69) 79),(R u79 (R u69 Z340 69) 79)⟩,(R (R Z1441 u76 76) u96 96),Z2357,Z3633⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1739 98),Z2636,Z3841⟩,⟨Z1021,(R u98 Z1949 98),Z2947,Z3945⟩,⟨(R Z1234 u96 96),(R u98 Z2160 98),(R u128 (R u127 Z3296 127) 128),(R Z4061 u56 56)⟩⟩,⟨⟨Z460,(R (R Z1497 u95 95) u125 125),Z2379,Z3706⟩,⟨(R u79 Z812 79),(R (R Z1796 u67 67) u97 97),Z2683,Z3876⟩,⟨(R u69 Z1069 69),Z2016,Z2990,Z3985⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2222 u111 111) u123 123),Z3384,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1343,(R Z2275 u76 76),Z3538⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1548 u96 96),(R Z2483 u111 111),Z3764⟩,⟨Z934,Z1860,(R (R Z2752 u119 119) u125 125),Z3910⟩,⟨(R Z1151 u55 55),Z2076,Z3111,Z4029⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4142,(R u69 Z281 69),(R u69 Z281 69)⟩,(R u32 Z1399 32),Z2332,Z3594⟩,⟨Z707,(R (R u32 Z1631 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3809⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R u128 Z2902 128),(R Z3931 u76 76)⟩,⟨(R u32 Z1199 32),(R u34 Z2128 34),(R u128 Z3216 128),Z4047⟩⟩,⟨⟨⟨Z353,Z4160,Z353,Z353⟩,Z1464,Z2362,Z3642⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1746,(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z1032,(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨Z1242,Z2174,Z3318,Z4079⟩⟩,⟨⟨Z512,(R u32 Z1501 32),(R u63 Z2388 63),Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2700,Z3882⟩,⟨(R u18 Z1081 18),Z2040,Z2995,Z3999⟩,⟨(R u18 Z1293 18),Z2229,Z3445,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4130,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R Z1366 u59 59),(R Z2299 u61 61),Z3547⟩,⟨(R u69 Z652 69),(R u63 (R u32 Z1562 32) 63),Z2512,Z3786⟩,⟨Z941,Z1880,(R Z2776 u56 56),Z3915⟩,⟨Z1161,Z2089,(R Z3121 u123 123),Z4033⟩⟩,⟨⟨⟨Z307,Z4147,Z307,Z307⟩,Z1404,Z2339,Z3614⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),Z2598,Z3817⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),(R Z2908 u119 119),(R Z3935 u76 76)⟩,⟨Z1214,(R u34 Z2137 34),Z3222,Z4053⟩⟩,⟨⟨⟨Z402,(R Z4164 u56 56),Z402,Z402⟩,(R Z1473 u61 61),Z2368,Z3680⟩,⟨(R u32 Z791 32),Z1764,Z2656,Z3861⟩,⟨Z1051,Z1985,Z2966,Z3955⟩,⟨Z1251,(R Z2195 u59 59),Z3325,Z4091⟩⟩,⟨⟨Z522,Z1507,(R u63 Z2399 63),Z3735⟩,⟨(R u18 Z894 18),(R u34 Z1815 34),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u18 Z1094 18),Z2044,Z3016,Z4013⟩,⟨(R u18 Z1303 18),Z2235,Z3458,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4134,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1375,Z2309,Z3574⟩,⟨(R u79 (R u69 Z659 69) 79),(R u32 Z1612 32),(R (R Z2538 u81 81) u97 97),Z3794⟩,⟨Z961,(R u69 Z1887 69),Z2783,(R Z3920 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2102,Z3196,Z4039⟩⟩,⟨⟨⟨(R u79 (R u69 Z328 69) 79),Z4151,(R u79 (R u69 Z328 69) 79),(R u79 (R u69 Z328 69) 79)⟩,(R u32 Z1412 32),Z2344,Z3618⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),(R Z3939 u76 76)⟩,⟨Z1227,(R u98 Z2152 98),(R u128 (R u127 Z3291 127) 128),Z4057⟩⟩,⟨⟨(R u1 Z421 1),Z1490,Z2375,Z3686⟩,⟨(R u32 Z796 32),Z1780,Z2679,Z3868⟩,⟨Z1058,(R (R Z2009 u111 111) u119 119),Z2972,Z3959⟩,⟨Z1265,Z2211,Z3335,Z4099⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u32 Z1514 32),(R Z2458 u64 64),Z3741⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),Z2732,Z3900⟩,⟨(R u82 Z1113 82),Z2052,Z3086,Z4020⟩,⟨(R u82 Z1319 82),Z2241,Z3493,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4123,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1331 82),Z2254,Z3517⟩,⟨Z618,Z1534,(R u128 Z2477 128),Z3760⟩,⟨Z917,Z1852,(R Z2749 u119 119),Z3907⟩,⟨Z1132,Z2065,(R (R Z3096 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4139,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3589⟩,⟨Z694,(R (R u32 Z1628 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨(R u18 Z971 18),(R Z1899 u97 97),(R u128 Z2899 128),(R Z3928 u76 76)⟩,⟨(R u32 Z1187 32),Z2117,(R (R Z3201 u61 61) u64 64),Z4044⟩⟩,⟨⟨⟨(R u79 (R u69 Z341 69) 79),Z4157,(R u79 (R u69 Z341 69) 79),(R u79 (R u69 Z341 69) 79)⟩,(R (R Z1446 u76 76) u96 96),Z2358,Z3635⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z3847⟩,⟨Z1023,Z1958,Z2958,Z3947⟩,⟨Z1235,(R u98 Z2161 98),(R u128 (R u127 Z3298 127) 128),Z4062⟩⟩,⟨⟨Z471,(R Z1498 u125 125),Z2380,Z3716⟩,⟨(R (R Z829 u76 76) u96 96),Z1799,Z2696,Z3878⟩,⟨(R Z1071 u81 81),Z2020,Z2991,Z3993⟩,⟨(R (R Z1286 u73 73) u81 81),Z2223,Z3417,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1344,Z2276,Z3540⟩,⟨(R u79 (R u69 Z646 69) 79),(R Z1552 u96 96),Z2488,Z3765⟩,⟨Z935,Z1866,Z2753,Z3912⟩,⟨(R Z1153 u55 55),Z2077,Z3113,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4144,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u32 Z1400 32),Z2333,Z3595⟩,⟨Z711,(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3810⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R u128 Z2903 128),(R Z3932 u76 76)⟩,⟨(R Z1205 u56 56),(R u34 Z2131 34),(R u128 Z3217 128),Z4048⟩⟩,⟨⟨⟨Z362,Z4161,Z362,Z362⟩,(R Z1469 u61 61),Z2363,Z3651⟩,⟨Z777,Z1751,(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z1038,(R Z1982 u55 55),(R Z2962 u123 123),Z3952⟩,⟨Z1245,(R Z2191 u59 59),Z3319,Z4081⟩⟩,⟨⟨Z515,(R u32 Z1502 32),(R u63 Z2390 63),Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2706,Z3883⟩,⟨(R u18 Z1087 18),Z2041,Z2997,Z4005⟩,⟨(R u18 Z1297 18),Z2230,Z3451,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4131,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R Z1367 u59 59),(R Z2300 u61 61),Z3553⟩,⟨(R u69 Z653 69),(R u63 Z1568 63),Z2513,Z3787⟩,⟨Z948,Z1881,(R Z2779 u56 56),Z3916⟩,⟨Z1167,Z2091,Z3177,Z4034⟩⟩,⟨⟨⟨Z310,Z4148,Z310,Z310⟩,(R u32 Z1406 32),Z2341,Z3615⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z2912,(R (R Z3936 u56 56) u76 76)⟩,⟨Z1215,(R u98 Z2145 98),(R Z3228 u125 125),Z4054⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4165,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1478,Z2370,Z3682⟩,⟨(R u32 Z793 32),Z1766,(R Z2670 u56 56),Z3863⟩,⟨(R u69 Z1052 69),Z1991,Z2968,Z3956⟩,⟨Z1259,(R Z2196 u59 59),Z3327,Z4093⟩⟩,⟨⟨Z528,Z1510,Z2435,Z3737⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),(R Z3895 u76 76)⟩,⟨(R u82 Z1103 82),Z2045,Z3017,Z4015⟩,⟨(R u18 Z1305 18),Z2236,Z3488,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4135,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1381,(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R u79 Z660 79),(R u32 Z1617 32),(R (R Z2539 u81 81) u97 97),Z3799⟩,⟨(R (R Z964 u67 67) u81 81),Z1892,Z2788,(R Z3922 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z3197,Z4040⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4152,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1413 32),Z2345,Z3619⟩,⟨(R u79 Z751 79),(R u98 Z1735 98),Z2623,Z3837⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨(R Z1230 u96 96),(R u98 Z2154 98),(R u128 (R u127 Z3292 127) 128),Z4058⟩⟩,⟨⟨(R u1 Z423 1),(R Z1494 u95 95),Z2376,Z3688⟩,⟨(R u32 Z797 32),Z1789,Z2680,Z3873⟩,⟨(R u69 Z1063 69),(R (R Z2010 u111 111) u119 119),Z2977,Z3960⟩,⟨Z1268,(R (R Z2217 u111 111) u123 123),Z3337,Z4101⟩⟩,⟨⟨Z571,(R u32 Z1515 32),(R Z2459 u64 64),Z3745⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),Z2736,Z3901⟩,⟨(R u82 Z1115 82),Z2055,Z3087,Z4022⟩,⟨(R u82 Z1322 82),Z2242,Z3495,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4124,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1332 82),Z2255,Z3521⟩,⟨Z625,Z1535,(R u128 Z2480 128),Z3762⟩,⟨Z922,Z1854,(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨Z1135,Z2067,(R u128 Z3109 128),Z4027⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4140,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1394,Z2330,Z3591⟩,⟨Z695,(R (R u32 Z1629 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨(R u18 Z972 18),Z1905,(R u128 Z2900 128),(R Z3929 u76 76)⟩,⟨(R u32 Z1190 32),(R u34 Z2122 34),(R u128 Z3214 128),Z4045⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4158 u56 56),(R u69 Z342 69),(R u69 Z342 69)⟩,Z1447,Z2359,Z3639⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨Z1025,Z1959,(R (R Z2959 u123 123) u125 125),Z3949⟩,⟨Z1236,(R u98 Z2163 98),(R u128 (R Z3316 u96 96) 128),Z4063⟩⟩,⟨⟨(R Z483 u2 2),(R (R Z1499 u95 95) u125 125),Z2381,Z3718⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2697,Z3880⟩,⟨Z1076,Z2029,Z2992,Z3995⟩,⟨Z1288,Z2224,Z3432,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z4128,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,(R Z1363 u59 59),Z2285,Z3542⟩,⟨(R u79 Z647 79),(R u63 (R u32 Z1557 32) 63),Z2499,Z3773⟩,⟨Z936,(R Z1875 u5 5),Z2761,Z3913⟩,⟨(R Z1154 u55 55),Z2080,(R u128 Z3115 128),Z4031⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4145 u56 56),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1401 32),Z2335,Z3596⟩,⟨Z712,(R u34 (R u1 Z1663 1) 34),Z2594,Z3813⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2904,(R Z3933 u76 76)⟩,⟨Z1211,(R u34 Z2132 34),(R u128 Z3218 128),Z4049⟩⟩,⟨⟨⟨Z394,(R Z4162 u56 56),Z394,Z394⟩,(R Z1470 u61 61),Z2364,Z3665⟩,⟨(R u32 Z789 32),Z1754,Z2647,Z3859⟩,⟨(R Z1044 u5 5),(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨Z1247,Z2192,Z3321,Z4083⟩⟩,⟨⟨Z516,(R u32 Z1503 32),(R u63 Z2394 63),Z3724⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z2707,Z3884⟩,⟨(R u18 Z1088 18),Z2042,Z2998,(R Z4009 u56 56)⟩,⟨(R u18 Z1299 18),Z2232,Z3452,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4132,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1369,(R Z2302 u61 61),Z3559⟩,⟨Z654,(R u63 Z1571 63),Z2525,Z3789⟩,⟨Z950,(R u69 Z1882 69),Z2781,Z3917⟩,⟨(R Z1176 u95 95),Z2093,Z3194,Z4036⟩⟩,⟨⟨⟨Z319,Z4149,Z319,Z319⟩,(R u32 Z1407 32),Z2342,Z3616⟩,⟨Z720,(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2922,(R Z3937 u76 76)⟩,⟨Z1218,(R u98 Z2148 98),(R u63 Z3246 63),Z4055⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1479,Z2371,Z3683⟩,⟨(R u32 Z794 32),Z1769,(R Z2673 u56 56),Z3864⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),Z2969,(R Z3957 u56 56)⟩,⟨Z1260,Z2200,Z3328,(R Z4095 u56 56)⟩⟩,⟨⟨Z532,(R u32 Z1512 32),Z2450,Z3738⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u82 Z1107 82),Z2046,Z3071,Z4017⟩,⟨(R u18 Z1306 18),Z2239,Z3489,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4136,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3577⟩,⟨(R u69 Z664 69),(R u32 Z1618 32),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1893 69),Z2802,(R Z3923 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2114 u73 73) u97 97),(R (R Z3198 u61 61) u64 64),Z4041⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4154 u56 56),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1424,Z2354,Z3620⟩,⟨(R u79 Z752 79),(R u98 Z1736 98),Z2624,Z3839⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),Z3943⟩,⟨(R Z1232 u96 96),(R u98 Z2157 98),(R u128 (R u127 Z3293 127) 128),Z4059⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z2377,Z3697⟩,⟨(R u79 Z805 79),(R (R Z1794 u67 67) u97 97),Z2681,Z3874⟩,⟨Z1064,Z2011,Z2978,Z3981⟩,⟨Z1274,(R (R Z2219 u111 111) u123 123),Z3339,Z4103⟩⟩,⟨⟨Z581,(R u32 Z1516 32),(R Z2460 u64 64),Z3756⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),Z2745,Z3902⟩,⟨(R u82 Z1120 82),Z2060,(R (R Z3092 u59 59) u64 64),Z4023⟩,⟨(R u82 Z1323 82),Z2243,Z3496,(R Z4120 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4125,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1341,Z2257,Z3536⟩,⟨Z628,Z1536,(R u128 Z2481 128),Z3763⟩,⟨Z924,Z1855,(R Z2751 u125 125),Z3909⟩,⟨Z1141,Z2074,(R u128 Z3110 128),Z4028⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4141,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u32 Z1395 32),Z2331,Z3593⟩,⟨Z701,(R (R u32 Z1630 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3808⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2901,(R Z3930 u76 76)⟩,⟨(R u32 Z1196 32),(R u34 Z2125 34),(R u128 Z3215 128),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4159,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1452,Z2361,Z3641⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123),Z3849⟩,⟨Z1027,Z1965,(R (R Z2960 u123 123) u125 125),Z3950⟩,⟨Z1239,Z2170,Z3317,Z4064⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1500,(R u63 Z2385 63),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2699,Z3881⟩,⟨(R u18 Z1077 18),Z2039,Z2994,Z3997⟩,⟨(R u18 Z1290 18),Z2228,Z3439,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R Z4129 u56 56),(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R Z1364 u59 59),(R Z2297 u61 61),Z3543⟩,⟨(R u79 Z648 79),(R u63 (R u32 Z1560 32) 63),Z2511,Z3774⟩,⟨Z940,(R Z1877 u5 5),Z2762,(R Z3914 u56 56)⟩,⟨(R Z1155 u55 55),Z2086,(R u128 Z3116 128),Z4032⟩⟩,⟨⟨⟨Z300,(R Z4146 u56 56),Z300,Z300⟩,Z1403,Z2337,Z3613⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),Z2597,Z3816⟩,⟨(R u18 Z986 18),(R u34 Z1917 34),(R u128 Z2905 128),(R Z3934 u76 76)⟩,⟨Z1212,(R u34 Z2134 34),(R u128 Z3219 128),Z4051⟩⟩,⟨⟨⟨Z399,(R Z4163 u56 56),Z399,Z399⟩,(R Z1471 u61 61),Z2365,Z3670⟩,⟨Z790,Z1763,Z2655,Z3860⟩,⟨(R Z1046 u5 5),(R Z1984 u55 55),Z2965,Z3954⟩,⟨Z1248,(R Z2193 u59 59),Z3324,Z4085⟩⟩,⟨⟨Z521,(R u32 Z1504 32),(R u63 Z2396 63),Z3733⟩,⟨(R u18 Z891 18),(R u34 Z1813 34),Z2719,Z3885⟩,⟨(R u18 Z1089 18),Z2043,Z3001,Z4011⟩,⟨(R u18 Z1302 18),Z2233,Z3456,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4133,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1370,Z2307,Z3572⟩,⟨(R u79 (R u69 Z658 69) 79),(R u32 Z1607 32),(R (R Z2537 u81 81) u97 97),Z3791⟩,⟨Z952,Z1886,Z2782,(R Z3918 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2096,Z3195,Z4038⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4150,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u32 Z1411 32),Z2343,Z3617⟩,⟨Z721,(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),(R Z3938 u76 76)⟩,⟨Z1224,(R u98 Z2151 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4056⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1481,Z2374,Z3684⟩,⟨Z795,Z1777,Z2678,Z3866⟩,⟨(R u69 Z1057 69),(R (R Z2008 u111 111) u119 119),Z2971,Z3958⟩,⟨Z1262,Z2205,Z3333,Z4097⟩⟩,⟨⟨(R u79 Z557 79),(R u32 Z1513 32),(R Z2456 u64 64),Z3739⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨(R u82 Z1109 82),Z2047,Z3085,Z4018⟩,⟨(R u82 Z1316 82),Z2240,Z3491,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4137 u56 56),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨Z671,(R u32 Z1620 32),(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1894 69),Z2804,(R Z3924 u76 76)⟩,⟨Z1182,(R (R Z2115 u73 73) u97 97),(R (R Z3199 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨Z336,Z4155,Z336,Z336⟩,Z1429,Z2356,Z3632⟩,⟨(R u79 Z755 79),(R u98 Z1737 98),Z2630,Z3840⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z2946,Z3944⟩,⟨(R Z1233 u96 96),(R u98 Z2158 98),(R u128 (R u127 Z3295 127) 128),Z4060⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),Z2378,Z3704⟩,⟨(R u79 Z807 79),(R (R Z1795 u67 67) u97 97),Z2682,Z3875⟩,⟨(R u69 Z1065 69),Z2013,Z2989,Z3983⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),Z3341,Z4104⟩⟩,⟨⟨Z588,Z1532,(R u128 Z2473 128),Z3758⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3904⟩,⟨Z1129,Z2063,(R (R Z3093 u59 59) u64 64),Z4024⟩,⟨(R u82 Z1325 82),Z2250,Z3498,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
