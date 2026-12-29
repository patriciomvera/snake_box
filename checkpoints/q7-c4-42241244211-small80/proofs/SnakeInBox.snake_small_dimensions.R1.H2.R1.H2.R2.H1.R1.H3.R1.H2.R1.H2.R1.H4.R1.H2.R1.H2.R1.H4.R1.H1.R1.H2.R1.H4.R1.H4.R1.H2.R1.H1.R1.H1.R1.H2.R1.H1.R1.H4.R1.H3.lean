import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603724830) (lf 155655) (lf 155655)) (lf 1482915) (lf 1744981) (lf 66528306159701)) (node (node (lf 10035389081661512712200) (lf 12483076154) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 16443220149) (lf 123709622493337) (lf 3260675)) (node (node (lf 100615985488019) (lf 138553095848026) (lf 100615985488019) (lf 100615985488019)) (lf 103916332548252) (lf 139103053652125) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 99740291179273090748661770) (lf 66527500755017) (lf 3383707))) (node (node (node (lf 188423) (lf 12482723875) (lf 188423) (lf 188423)) (lf 15772115115) (lf 14832803989) (lf 9298276040563618513108)) (node (node (lf 12013723795) (lf 16241279040) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 1558295504352788506) (lf 3490073)) (node (node (lf 119309428007061) (lf 16912449637) (lf 119309428007061) (lf 119309428007061)) (lf 1859779) (lf 1585320401323098144) (lf 3490139)) (node (lf 122606352326807) (lf 14832738507) (lf 7181262891) (lf 1875984))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 63225610002451) (lf 122609976533143) (lf 16980599027)) (node (node (lf 117108525703317) (lf 16241279043) (lf 117108525703317) (lf 117108525703317)) (lf 136351858458776) (lf 1810525) (lf 3309863)) (node (lf 50031738724379) (lf 56630687948871) (lf 1013430876934635680) (lf 3309929)) (node (lf 35736342749201) (lf 44535523155985) (lf 13429720636300764741676) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 8929061900174174208146) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 47832446984211) (lf 119861129461846) (lf 47832446984211) (lf 47832446984211)) (lf 1126003273486385306) (lf 105181121531399715324264476) (lf 3350935)) (node (lf 120409073885339) (lf 99135754527527676485877768) (lf 7047274595) (lf 3342709)) (node (lf 123705863938201) (lf 102158438002440724053245970) (lf 64329148424243) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (lf 10847144904496058220550) (lf 7852466261) (lf 112434676543674628493180980)) (node (node (lf 5570207763) (lf 133053390143546) (lf 5570207763) (lf 5570207763)) (lf 11437233557518980268054) (lf 136904298930329) (lf 3449251)) (node (node (lf 118208171532423) (lf 128657893703776) (lf 118208171532423) (lf 118208171532423)) (lf 175926223011896) (lf 9298167940976811278492) (lf 3342667)) (node (lf 121506840682637) (lf 981896882577490058) (lf 16712016103) (lf 286736))) (node (node (node (lf 4764917767) (lf 1597475) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 1540279456911474758) (lf 2039929)) (node (node (lf 14161436819) (lf 1597518) (lf 14161436819) (lf 14161436819)) (lf 35737953558553) (lf 121510733439131) (lf 3490077)) (node (node (lf 7969714099905612644488) (lf 136354877866086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1679555) (lf 123710025212113) (lf 3318163)) (node (lf 999887088878043286) (lf 14027432077) (lf 138004616011947) (lf 16643981328))) (node (node (node (lf 106507) (lf 16241279011) (lf 106507) (lf 106507)) (lf 100617462112403) (lf 972895731106496662) (lf 16846315755)) (node (node (lf 954862087519248530) (lf 16912449603) (lf 954862087519248530) (lf 954862087519248530)) (lf 1414163272303001626) (lf 53332555816989) (lf 3277107)) (node (lf 50031738707987) (lf 118210990497927) (lf 8634112179769926238370) (lf 3342701)) (node (lf 35736342732825) (lf 53331750395921) (lf 16980484301) (lf 126454038577176))) (node (node (node (lf 24740957921293) (lf 126456051843126) (lf 24740957921293) (lf 24740957921293)) (lf 3825639445) (lf 66526963769369) (lf 139104127525053)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 35738222026781) (lf 123709890977949) (lf 3473729)) (node (lf 120407194820747) (lf 13490512009) (lf 6913024071) (lf 3424633)) (node (lf 123156108116120) (lf 118211795902611) (lf 1666395090623021106) (lf 123155772080156)))) (node (node (node (node (lf 1597579) (lf 15369224222) (lf 1597579) (lf 1597579)) (lf 127005875298439) (lf 14564368595) (lf 136905641320629)) (node (node (lf 3422773267) (lf 1597504) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 15435874405) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1597507) (lf 15101321375) (lf 3359063)) (node (lf 8117414157133615939732) (lf 7315497035) (lf 1117020816129425608) (lf 524304))) (node (node (node (lf 13355786375) (lf 1335374) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 122610110882003) (lf 1693419988130136120)) (node (node (lf 29139004497941) (lf 14631329882) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023593) (lf 122610245001371) (lf 3440927)) (node (node (lf 7969822190145161560200) (lf 138554169589866) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1876169) (lf 123710025113761) (lf 3490145)) (node (lf 1318945) (lf 5436465227) (lf 1126029664987136202) (lf 10200834072))) (node (node (node (lf 352267) (lf 16912449571) (lf 352267) (lf 352267)) (lf 133602810945683) (lf 53332287348821) (lf 16846250171)) (node (node (lf 47830433718291) (lf 15033172046) (lf 47830433718291) (lf 47830433718291)) (lf 103916399583387) (lf 68725987057749) (lf 3424567)) (node (lf 87421711769747) (lf 1035937878814244998) (lf 860261) (lf 3482023)) (node (lf 53330676293661) (lf 123159329734856) (lf 843855) (lf 138548666662936))) (node (node (node (lf 2080514059) (lf 138550679928886) (lf 2080514059) (lf 2080514059)) (lf 12416622771) (lf 119311441764505) (lf 1139548160517701820)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 68723570860077) (lf 121510733389981) (lf 3178821)) (node (lf 6862900449933387776138) (lf 15638143177) (lf 128108608413863) (lf 3187075)) (node (lf 417827) (lf 120410953375891) (lf 138005018468531) (lf 128653330300956)))) (node (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 7046766601) (lf 14832836821) (lf 139104933028053)) (node (node (lf 10403094675) (lf 15033172032) (lf 10403094675) (lf 10403094675)) (lf 101167352135846) (lf 51133398212635) (lf 3293461)) (node (node (lf 31338296188951) (lf 16241279077) (lf 31338296188951) (lf 31338296188951)) (lf 811075) (lf 1008928926708973726) (lf 3539287)) (node (lf 1302559) (lf 5436448781) (lf 7315742763) (lf 14362001424))) (node (node (node (lf 891803995751907463) (lf 14631067738) (lf 891803995751907463) (lf 891803995751907463)) (lf 32439284441139) (lf 122610110881943) (lf 136905574121656)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 9224371956933029675162) (lf 3227941)) (node (lf 32437539397651) (lf 1026937276964864194) (lf 1013431976714764496) (lf 3260771)) (node (lf 53328528793629) (lf 647243) (lf 9224435015574619766954) (lf 10201071640))) (node (node (node (lf 5033517067) (lf 12214362166) (lf 5033517067) (lf 5033517067)) (lf 133603213598867) (lf 53332287348761) (lf 68727329235005)) (node (node (lf 47830433718279) (lf 15704342606) (lf 47830433718279) (lf 47830433718279)) (lf 138001260044443) (lf 68725987057693) (lf 3391803)) (node (lf 102814874558611) (lf 5973352521) (lf 1908965) (lf 3506547)) (node (lf 53330676293649) (lf 63228026216531) (lf 1941713) (lf 100066027552796))) (node (node (node (lf 5301854225) (lf 12482887738) (lf 5301854225) (lf 5301854225)) (lf 12685090997) (lf 136903762043081) (lf 3162371)) (node (node (lf 118208171548823) (lf 126458467762266) (lf 118208171548823) (lf 118208171548823)) (lf 103916399665309) (lf 139103322218701) (lf 3293509)) (node (lf 8043618171440365453450) (lf 50033081294923) (lf 1044962122311188646) (lf 3416479)) (node (lf 1466531) (lf 8043744303020015894674) (lf 1099011914909499570) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603749406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 6241820755) (lf 68727597867093)) (node (node (lf 1204243) (lf 15369453626) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 136903762026649) (lf 3293443)) (node (node (lf 118208171532435) (lf 15033213024) (lf 118208171532435) (lf 118208171532435)) (lf 138551150198964) (lf 9298167940976811344076) (lf 3424585)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 66527500754985) (lf 10200743952))) (node (node (node (lf 319495) (lf 12483584058) (lf 319495) (lf 319495)) (lf 15771984011) (lf 9003002018649834406036) (lf 9150688575524852891828)) (node (node (lf 14161207443) (lf 16643981376) (lf 14161207443) (lf 14161207443)) (lf 35737953558581) (lf 122610379350227) (lf 3522841)) (node (node (lf 119307817394313) (lf 16913309820) (lf 119307817394313) (lf 119307817394313)) (lf 630857) (lf 1585320401323032608) (lf 3539291)) (node (lf 122606218076311) (lf 15906480331) (lf 13355929156955920744490) (lf 15435874320))) (node (node (node (lf 13422895238) (lf 15436374118) (lf 13422895238) (lf 13422895238)) (lf 63225878437907) (lf 999917878962176198) (lf 16980599019)) (node (node (lf 117110136316053) (lf 16241942642) (lf 117110136316053) (lf 117110136316053)) (lf 1531963) (lf 53332555817045) (lf 3244331)) (node (lf 32437673615379) (lf 47834057990151) (lf 1859683) (lf 3359083)) (node (lf 53328528793617) (lf 53331750412361) (lf 16980484331) (lf 119856968712216))) (node (node (node (lf 13624369291) (lf 123157516910646) (lf 13624369291) (lf 13624369291)) (lf 8929061901273685835922) (lf 66526426865689) (lf 139105067245789)) (node (node (lf 30238650327047) (lf 123159664394326) (lf 30238650327047) (lf 30238650327047)) (lf 1126002723126591642) (lf 123709890978005) (lf 3375425)) (node (lf 102815008776339) (lf 14027399367) (lf 57731273482279) (lf 3252619)) (node (lf 88521290514584) (lf 102158438020455122562727954) (lf 1666395641519816786) (lf 10469621788)))) (node (node (node (node (lf 1597575) (lf 119857371365406) (lf 1597575) (lf 1597575)) (lf 12282290311) (lf 5973385237) (lf 112434676557187076642734132)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 136903761928345) (lf 3514795)) (node (node (lf 118209782210711) (lf 133055940280416) (lf 118209782210711) (lf 118209782210711)) (lf 1441187618913452064) (lf 9298154428528259072156) (lf 3162451)) (node (lf 121508719763613) (lf 1053954476615417994) (lf 15638257865) (lf 1335312))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 3020251149) (lf 1540279456911474710) (lf 66528305946681)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023607) (lf 121510733373595) (lf 3522845)) (node (node (lf 7969822190145161576596) (lf 138553901154406) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1745091) (lf 123710025212065) (lf 3375457)) (node (lf 122056529404058) (lf 15906611405) (lf 130307900137643) (lf 16912449552))) (node (node (node (lf 2885787659) (lf 16241680498) (lf 2885787659) (lf 2885787659)) (lf 133602945179827) (lf 999917878962077846) (lf 16846315739)) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (lf 1414163272302936090) (lf 68725718605909) (lf 3391797)) (node (lf 50031738707979) (lf 127007083520135) (lf 8929260084949279064226) (lf 3162479)) (node (lf 53328528777241) (lf 53331750363153) (lf 1135037413930598604) (lf 128653061865496))) (node (node (node (lf 42333143965709) (lf 128655075131446) (lf 42333143965709) (lf 42333143965709)) (lf 7852204085) (lf 66526426767385) (lf 1139548161054703836)) (node (node (lf 84022336846697872777953286) (lf 128657222615126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723839311931) (lf 139103053766869) (lf 3506497)) (node (lf 120409073901723) (lf 14564335817) (lf 6912794663) (lf 3449251)) (node (lf 1335331) (lf 133605361361107) (lf 138005152948435) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 126454441230366) (lf 1335443) (lf 1335443)) (lf 1035927981061849222) (lf 14832804051) (lf 139104664576213)) (node (node (lf 5570256915) (lf 639040) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 9150593986187708924056) (lf 3457297)) (node (node (lf 7896026202252887867526) (lf 15436914790) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 581699) (lf 14967070935) (lf 3408215)) (node (lf 8117414157133615939724) (lf 5167996941) (lf 1925227) (lf 548880))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 1400999) (lf 119311441748167) (lf 1693419987324829752)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023577) (lf 120410684874907) (lf 3490079)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 1745101) (lf 123709890961617) (lf 3514795)) (node (lf 18144022470681) (lf 5436465223) (lf 1126029664987136170) (lf 10939990040))) (node (node (node (lf 614411) (lf 16912769148) (lf 614411) (lf 614411)) (lf 102816619585683) (lf 66526426882133) (lf 16846119099)) (node (node (lf 30238650343447) (lf 827470) (lf 30238650343447) (lf 30238650343447)) (lf 138001394393259) (lf 53332555767837) (lf 3506487)) (node (lf 87421711769739) (lf 1646665) (lf 893029) (lf 3359091)) (node (lf 35736342700049) (lf 1728595) (lf 201217742258254) (lf 86871887822876))) (node (node (node (lf 5301739531) (lf 12482773050) (lf 5301739531) (lf 5301739531)) (lf 12685058227) (lf 123709622509769) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 123159932829786) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860061) (lf 139103053766813) (lf 3195205)) (node (lf 8043492070650799079562) (lf 14564270217) (lf 127008828350631) (lf 3219847)) (node (lf 811043) (lf 133605092909203) (lf 1126034063570518226) (lf 133051376877596)))) (node (node (node (node (lf 73735) (lf 138549069316126) (lf 73735) (lf 73735)) (lf 1400875) (lf 16443449557) (lf 139104933028021)) (node (node (lf 12013707411) (lf 1876032) (lf 12013707411) (lf 12013707411)) (lf 101167352135830) (lf 1558296054712647754) (lf 3211543)) (node (node (lf 84628054252200188107210772) (lf 16242221170) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1630403) (lf 1843297) (lf 3359067)) (node (lf 1288047087694594070) (lf 7315628109) (lf 59930565173323) (lf 14630469648))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 22541666230281) (lf 22541666230281)) (lf 63225878454323) (lf 119311441649815) (lf 136905573990584)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280857) (lf 9224371956933029609626) (lf 3309861)) (node (lf 50029725442067) (lf 1630279) (lf 1013431976714764448) (lf 3309923)) (node (lf 18144022437905) (lf 647239) (lf 1126029114627145898) (lf 10201096216))) (node (node (node (lf 10403029131) (lf 13087719478) (lf 10403029131) (lf 10403029131)) (lf 6863008549520194945170) (lf 66526426882121) (lf 1711436585663037532)) (node (node (lf 47832447000599) (lf 16241279054) (lf 47832447000599) (lf 47832447000599)) (lf 846779546229620890) (lf 68725718556701) (lf 3440955)) (node (lf 120407060603027) (lf 7047094345) (lf 1941733) (lf 3539315)) (node (lf 88521357631641) (lf 63227757748243) (lf 1908945) (lf 102265050841116))) (node (node (node (lf 5301854219) (lf 117660227125306) (lf 5301854219) (lf 5301854219)) (lf 12416622741) (lf 119311441666201) (lf 3187075)) (node (node (lf 100615582834823) (lf 128657491050586) (lf 100615582834823) (lf 100615582834823)) (lf 139100906021045) (lf 123709890863261) (lf 3342661)) (node (lf 8043618172539877081226) (lf 58829979623499) (lf 127558852591782) (lf 3441021)) (node (lf 1859747) (lf 8929188018558074372242) (lf 1126033512673722546) (lf 10940039198))))) (node (node (node (node (node (lf 1138823) (lf 13087522846) (lf 1138823) (lf 1138823)) (lf 15302295714) (lf 7852433491) (lf 68727597867061)) (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 9002857885867424759956) (lf 136904298930377) (lf 3326211)) (node (node (lf 118209782145171) (lf 15369764960) (lf 118209782145171) (lf 118209782145171)) (lf 138551150198940) (lf 8265136760400524181660) (lf 3457353)) (node (lf 103914654638235) (lf 129207314768011) (lf 66527500509225) (lf 10469212176))) (node (node (node (lf 581639) (lf 524323) (lf 581639) (lf 581639)) (lf 129205167022219) (lf 1761367) (lf 9298262528114529304756)) (node (node (lf 12013756563) (lf 16912449600) (lf 12013756563) (lf 12013756563)) (lf 31339772813337) (lf 122610379350171) (lf 3244315)) (node (node (lf 119309428072601) (lf 128658296356966) (lf 119309428072601) (lf 119309428072601)) (lf 11953940565911115726914) (lf 1585320401054597152) (lf 3178845)) (node (lf 87971601793174) (lf 14832771277) (lf 138004616012003) (lf 15704342544))) (node (node (node (lf 13423018121) (lf 15704342563) (lf 13423018121) (lf 13423018121)) (lf 92484965266054652776169490) (lf 8191327264458147414166) (lf 16980599003)) (node (node (lf 117110136348821) (lf 16643981379) (lf 117110136348821) (lf 117110136348821)) (lf 33539064487963) (lf 53332555817037) (lf 3309867)) (node (lf 32437673615371) (lf 98531217785703672605851654) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 53330676293663) (lf 44535523123217) (lf 15906726093) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 1482805) (lf 66526963769417) (lf 139104664527069)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 1548349) (lf 123709890977997) (lf 3408193)) (node (lf 120407194820755) (lf 14564270279) (lf 7047274567) (lf 3375481)) (node (lf 123156108132508) (lf 120410953392339) (lf 1666395641519816754) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (lf 15503646887) (lf 6241820693) (lf 139104933028083)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 9150593986187843240136) (lf 3547567)) (node (node (lf 118209782145159) (lf 136354475212896) (lf 118209782145159) (lf 118209782145159)) (lf 175926223011872) (lf 15101321435) (lf 3277139)) (node (lf 6936696433977169445004) (lf 1679437) (lf 136904835915977) (lf 12214255632))) (node (node (node (lf 10134560903) (lf 1597603) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 1540279456911376406) (lf 1693419988130267224)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 66524279136281) (lf 122610245066955) (lf 3359007)) (node (node (lf 7969822186296669536392) (lf 133056611369066) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1679561) (lf 123710025179345) (lf 3408225)) (node (lf 122056529404054) (lf 14832738445) (lf 138004481728683) (lf 85772107743256))) (node (node (node (lf 5033271307) (lf 16643981347) (lf 5033271307) (lf 5033271307)) (lf 102816485367955) (lf 999917328870719638) (lf 16846315707)) (node (node (lf 17044108140563) (lf 14362001486) (lf 17044108140563) (lf 17044108140563)) (lf 1414162721943142426) (lf 68725718605901) (lf 3359031)) (node (lf 85231410240267290920763402) (lf 127008023044231) (lf 8929278099347788546210) (lf 3285391)) (node (lf 35736342732817) (lf 15101206733) (lf 876647) (lf 133051108442136))) (node (node (node (lf 13691363466) (lf 133053121708086) (lf 13691363466) (lf 13691363466)) (lf 7852171285) (lf 123709622509781) (lf 1139548161054703804)) (node (node (lf 84023517546404981246148614) (lf 133055269191766) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 33539064504349) (lf 121510733455517) (lf 3522881)) (node (lf 120409073868947) (lf 15638077641) (lf 128108608643271) (lf 3506553)) (node (lf 319523) (lf 133604958691475) (lf 134706483716307) (lf 15369207836)))) (node (node (node (node (lf 1597587) (lf 128653464518686) (lf 1597587) (lf 1597587)) (lf 7046766631) (lf 16443416787) (lf 139104664576181)) (node (node (lf 5570453523) (lf 14362001472) (lf 5570453523) (lf 5570453523)) (lf 101717107957911) (lf 1794139) (lf 3178773)) (node (node (lf 7896026205551422750854) (lf 15704342629) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 614467) (lf 14967070879) (lf 3424599)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 7315742819) (lf 1597456))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 1392806) (lf 119311441748119) (lf 136905641238745)) (node (node (lf 10182981059645284720658) (lf 15033983072) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107974297) (lf 9224371956933029675210) (lf 3522847)) (node (node (lf 32437673631771) (lf 138554706460786) (lf 32437673631771) (lf 32437673631771)) (lf 1876173) (lf 123709890896033) (lf 3539297)) (node (lf 18144022470673) (lf 663631) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 133603213631667) (lf 53332287348809) (lf 9298289549712696230074)) (node (node (lf 47830836387863) (lf 1876046) (lf 47830836387863) (lf 47830836387863)) (lf 102816351084699) (lf 68725987057741) (lf 3522871)) (node (lf 102815008792731) (lf 5436416071) (lf 958565) (lf 3391859)) (node (lf 53328528744465) (lf 50033618231379) (lf 15906709713) (lf 10469269532))) (node (node (node (lf 2080514055) (lf 12482797626) (lf 2080514055) (lf 2080514055)) (lf 12148170901) (lf 136904298930391) (lf 2056415)) (node (node (lf 87421443301511) (lf 14630559834) (lf 87421443301511) (lf 87421443301511)) (lf 68723839311925) (lf 139103322218709) (lf 3227973)) (node (lf 8043618172539944263826) (lf 15638012041) (lf 127558852821190) (lf 3375485)) (node (lf 1368227) (lf 133605361344659) (lf 1126034063570518194) (lf 136349911810076)))) (node (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 10994736873683535806474) (lf 14564368533) (lf 136905641074869)) (node (node (lf 14161191059) (lf 15435874368) (lf 14161191059) (lf 14161191059)) (lf 101167352037526) (lf 1558296054712647706) (lf 3277079)) (node (node (lf 84628054252200188107210760) (lf 16643981413) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1663171) (lf 53332555800657) (lf 3391835)) (node (lf 88521357615255) (lf 7315496973) (lf 59930564976683) (lf 15033171984))) (node (node (node (lf 40133852274697) (lf 15033720928) (lf 40133852274697) (lf 40133852274697)) (lf 32439284424723) (lf 122609976631495) (lf 136904768684216)) (node (node (lf 99516339626131) (lf 15704342595) (lf 99516339626131) (lf 99516339626131)) (lf 101717040857240) (lf 9224362949183415074970) (lf 3326245)) (node (lf 32437539397643) (lf 47834058006599) (lf 1013431976714698912) (lf 3342691)) (node (lf 35736342749209) (lf 1712209) (lf 1941613) (lf 13087473688))) (node (node (node (lf 11476770955) (lf 12214452278) (lf 11476770955) (lf 11476770955)) (lf 8929061901273753084066) (lf 66526426882073) (lf 1711436585663037500)) (node (node (lf 30238650327059) (lf 16643981390) (lf 30238650327059) (lf 30238650327059)) (lf 1126003273486450858) (lf 68725718491165) (lf 3506491)) (node (lf 102814874558603) (lf 5436416009) (lf 2007269) (lf 3277173)) (node (lf 123705863954589) (lf 63228026183699) (lf 15839592656) (lf 10469507100))) (node (node (node (lf 5301854215) (lf 119859250413626) (lf 5301854215) (lf 5301854215)) (lf 16443187381) (lf 136903762043033) (lf 3195139)) (node (node (lf 118207768879239) (lf 133055537627226) (lf 118207768879239) (lf 118207768879239)) (lf 139100906021021) (lf 139103322218653) (lf 3162439)) (node (lf 1286173) (lf 58829979639883) (lf 127008761233574) (lf 3506557)) (node (lf 368681) (lf 8929206032956583854226) (lf 2007157) (lf 100066161770526))))) (node (node (node (node (node (lf 1204359) (lf 10603839518) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 6241853525) (lf 112434528969722038816768052)) (node (node (lf 1812111379) (lf 128655343566906) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 123709622395033) (lf 3350935)) (node (node (lf 100615985488007) (lf 126458870415456) (lf 100615985488007) (lf 100615985488007)) (lf 138551150149788) (lf 9298167940976811344028) (lf 3162443)) (node (lf 121506840682651) (lf 1053962173263995074) (lf 13282128667113555558440) (lf 10603446288))) (node (node (node (lf 2617434119) (lf 1335360) (lf 2617434119) (lf 2617434119)) (lf 1053944578863022218) (lf 48934106587159) (lf 9298276040562678857908)) (node (node (lf 14161240211) (lf 639043) (lf 14161240211) (lf 14161240211)) (lf 35737953558569) (lf 121510733439179) (lf 3391773)) (node (node (lf 6789122479188201341064) (lf 133056342933606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1646787) (lf 123710025212121) (lf 3244381)) (node (lf 999887088878043286) (lf 15906513101) (lf 130307900334251) (lf 16241278992))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 102816619602099) (lf 999917878962176150) (lf 16980598971)) (node (node (lf 954848893111279762) (lf 16644595832) (lf 954848893111279762) (lf 954848893111279762)) (lf 1414163272303001642) (lf 68725987057755) (lf 3326251)) (node (lf 50031738740763) (lf 127008023060679) (lf 133606435250403) (lf 3309933)) (node (lf 18143888220177) (lf 53331750412305) (lf 139104127639757) (lf 15369175064))) (node (node (node (lf 909820593553113227) (lf 15369420854) (lf 909820593553113227) (lf 909820593553113227)) (lf 7852171315) (lf 53332287234073) (lf 139104664527037)) (node (node (lf 47832447049751) (lf 15369683030) (lf 47832447049751) (lf 47832447049751)) (lf 35738222026797) (lf 139103322218715) (lf 3440961)) (node (lf 102815008776331) (lf 15638012103) (lf 7047274535) (lf 3408249)) (node (lf 123156108132504) (lf 133605092925651) (lf 1666395641519685682) (lf 119857237147676)))) (node (node (node (node (lf 1335435) (lf 10604027934) (lf 1335435) (lf 1335435)) (lf 15503515783) (lf 7852433429) (lf 136905641320661)) (node (node (lf 5570224147) (lf 548928) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 138553498501216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 175926222979104) (lf 15101321431) (lf 3342675)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 16712016073) (lf 12482723856))) (node (node (node (lf 11208302727) (lf 639011) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 1540278906820018198) (lf 1693419988130267192)) (node (node (lf 15944596496403) (lf 14630469699) (lf 15944596496403) (lf 15944596496403)) (lf 66524816023605) (lf 122610245066907) (lf 3408159)) (node (node (lf 7969822190145161576584) (lf 136355146301546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1745097) (lf 123710025179297) (lf 3440993)) (node (lf 122056462254230) (lf 15906480269) (lf 129207851638955) (lf 86871619387416))) (node (node (node (lf 221195) (lf 16644333688) (lf 221195) (lf 221195)) (lf 133603213615283) (lf 1777753) (lf 16846250203)) (node (node (lf 30238247673875) (lf 14630469710) (lf 30238247673875) (lf 30238247673875)) (lf 103916399648939) (lf 68725718605853) (lf 3408183)) (node (lf 85232590957988797898440714) (lf 963880284776317062) (lf 827491) (lf 3309935)) (node (lf 53328528777233) (lf 15101206729) (lf 876623) (lf 136349643374616))) (node (node (node (lf 13691486349) (lf 136351656640566) (lf 13691486349) (lf 13691486349)) (lf 93091568025198314593337364) (lf 136903762043093) (lf 1139548161054572732)) (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 33539064438813) (lf 139103053766861) (lf 3547567)) (node (lf 120409073868939) (lf 14027399305) (lf 128108608643239) (lf 3539321)) (node (lf 352291) (lf 133605361377491) (lf 134706483585203) (lf 126454307012636)))) (node (node (node (node (lf 873787397950750854) (lf 133051511095326) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046897705) (lf 14295916693) (lf 134706483601589)) (node (node (lf 10134659219) (lf 14630469696) (lf 10134659219) (lf 10134659219)) (lf 100617327796375) (lf 51133398278171) (lf 3195157)) (node (node (lf 1253401) (lf 15705350250) (lf 1253401) (lf 1253401)) (lf 680003) (lf 14967038111) (lf 3490135)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 7315742795) (lf 638992))) (node (node (node (lf 13356032135) (lf 14630469667) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 122610110881991) (lf 136905574121688)) (node (node (lf 10182981059645553156114) (lf 1876163) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136901614297269) (lf 8191345281055680184474) (lf 3178789)) (node (node (lf 50029859676187) (lf 138555109113976) (lf 50029859676187) (lf 50029859676187)) (lf 1876181) (lf 123709622460577) (lf 3162467)) (node (lf 35736342749213) (lf 5302214727) (lf 1126029664986939562) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 12214337590) (lf 5033385995) (lf 5033385995)) (lf 133602945163411) (lf 66526963769431) (lf 2072701)) (node (node (lf 30238247673863) (lf 15435874382) (lf 30238247673863) (lf 30238247673863)) (lf 138001260109995) (lf 53332555702301) (lf 3359035)) (node (lf 120407194837147) (lf 4899528713) (lf 1876195) (lf 3424627)) (node (lf 53330676293657) (lf 63228026200147) (lf 1941737) (lf 10940022812))) (node (node (node (lf 5301739527) (lf 13087752250) (lf 5301739527) (lf 5301739527)) (lf 16443154611) (lf 123709622509721) (lf 2048222)) (node (node (lf 100615985504407) (lf 15369715802) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311901) (lf 123709890928797) (lf 3260741)) (node (lf 8043618172539944263818) (lf 1663051) (lf 127558852821158) (lf 3391869)) (node (lf 1400995) (lf 8929206034056162730178) (lf 1126034063570387122) (lf 138548935098396)))) (node (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (lf 12550758539) (lf 16443482325) (lf 139104664330421)) (node (node (lf 10403111059) (lf 15704342592) (lf 10403111059) (lf 10403111059)) (lf 100617260679318) (lf 1558296054712582170) (lf 3424537)) (node (node (lf 101715631349911) (lf 16644874360) (lf 101715631349911) (lf 101715631349911)) (lf 1728707) (lf 1585320401323098192) (lf 3440987)) (node (lf 122606352326811) (lf 14027432139) (lf 7181459531) (lf 827408))) (node (node (node (lf 40134926016521) (lf 1876131) (lf 40134926016521) (lf 40134926016521)) (lf 63225878470707) (lf 118211661586583) (lf 1121530463204868280)) (node (node (lf 99516339658901) (lf 15705071722) (lf 99516339658901) (lf 99516339658901)) (lf 136351858475160) (lf 9224371956382669815962) (lf 3162407)) (node (lf 50029725442059) (lf 56630687899719) (lf 1013431976446263456) (lf 3211625)) (node (lf 53328528793625) (lf 53331750412365) (lf 68726792233005) (lf 10201186328))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (lf 8929043885775664726162) (lf 66526963769429) (lf 1711436585662906428)) (node (node (lf 47830836371475) (lf 16912449614) (lf 47830836371475) (lf 47830836371475)) (lf 1126003273486450842) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 120407060603019) (lf 7047159881) (lf 1892455) (lf 3309941)) (node (lf 123705863954585) (lf 102157552558725185994768402) (lf 1990771) (lf 10469531676))) (node (node (node (lf 1216014781417340934) (lf 123157785346106) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 12685058197) (lf 136904298930389) (lf 3227907)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 139100905971869) (lf 139103053717661) (lf 3211591)) (node (lf 51129237069845) (lf 50033081278475) (lf 1908841) (lf 3539325)) (node (lf 10773348927599370633250) (lf 8929206034056095482002) (lf 68727597867123) (lf 102265185058846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ab249cc36b0671 0x24ee37186ad8f02 0x11a43e4493d8336 0x25063c086e2927f) (w 0x7144a1c1470335 0x251647f88191116 0xc3c376c68d0dd9 0x24a449f8906928f)) (q (w 0x252609982de927f 0x1b9c4a5c76b0ed1 0x253e187862f129b 0xce24a8c5470ae9) (w 0x1dac397495388f6 0x14943b4c76912ab 0x71429249578c62 0x256e356872a92b3))) (q (q (w 0x1b5a4aec7810ec9 0x257e39586d78f02 0x7fc37c87290d75 0x253418746bb864a) (w 0x1b324b1c63112c3 0xc842d8495d92ba 0xa8414d4965863a 0x25a6345876c92cf)) (q (w 0x8d235ac68d0d69 0x82c14e496b8442 0x39c4a1496d81f6 0xc2c17487e692df) (w 0x25ce11087fe92e3 0x6b24bac0cb0535 0x7043ce497781ea 0x76c3f24979838a)))) (q (q (q (w 0x11a447087c10992 0x6c4292852308ae 0x7e412c801692f7 0x25fe155828a92fb) (w 0x26061b385710b21 0x189a4c1c2eb0611 0xb944a4498584fa 0x261e138825a9293)) (q (w 0xb1c4c4c6d70dc5 0x714175830b1317 0x226427388a4931b 0x170c2ee498f912e) (w 0x1c9c3b186f49323 0x15da26fc4df064a 0x11f431e46f5841a 0x16c24c9c5890e4f))) (q (q (w 0x1de439649958b86 0x266629189978eee 0xb7a4cdc58f0c6d 0x6b24cec2fd0c8e) (w 0x784406499f81f2 0x22b441a80169343 0x11dc07c81289347 0x269e3478774934b)) (q (w 0x1bac4d4c7330e61 0x14fa4d6c5231357 0x1a2436849af879e 0x1ddc3bc86e48d13) (w 0x1c6a4d8c30d0da3 0x26d639589b38f02 0x1b624dbc68b0db9 0x26e635786d98ef2))))) (q (q (q (q (w 0x5a4dbc9b70e41 0x1dd241cc8b11072 0x26b418649bb9366 0x214c4658016937b) (w 0x22444138016937f 0x20f445a8016904f 0x21dc4118016907b 0x27060a881531047)) (q (w 0x270e27c84f50671 0x110a238c47112a5 0x26ac186495387de 0x26960ef89a4938b) (w 0x5d60bb800d02e9 0x5c6008801502e1 0x5de19c883f002d 0x20fe18e831f0969))) (q (q (w 0xa3a366c7810d99 0x25a431849c792ba 0x27264a6863092d3 0x1b8a4e5c6ed0619) (w 0x273e14789cd8d9a 0x1b4a4e8c2370591 0x1acc14789d38d16 0x156c2ae866a93ab)) (q (w 0x27663b5871493af 0x277621689db8d62 0x1d944efc7810e21 0x278e34486b093c3) (w 0x207e42d881f002d 0x23ba4b4c9690e2d 0x279644a885f0556 0xce24f3c20d053d)))) (q (q (q (w 0x115c43749e989de 0x1caa4f5c86310be 0x1de43bb49ed93be 0x1ace34586b28eef) (w 0x1c424f7c47d0c75 0xaac48647119282 0x148a4f8c8631132 0x6aa345c68b0e62)) (q (w 0x20d410249f382ce 0x1bc4192483591ce 0x156c2ae866c93eb 0x248c429820493ef) (w 0x7fc34386bc90a7 0x1af610f82348d0f 0x19da4fcc60d0c75 0x191c33b49fb8a1e))) (q (q (w 0x27fe2ae85f493fb 0x280616f806105b9 0x111a501c21f1079 0x7e414f4a0587e2) (w 0x58c41c4a0783ea 0x6ba504c16b02ce 0xc7c2264a0b82ce 0x8842db4a0d8636)) (q (w 0x1b643674a0f8ca2 0x284e14882c91423 0x16ca50ac60d0be9 0x191433b4a178a8e) (w 0x286e1e789c29433 0x1c4c50ec7790e39 0x204450d881a943f 0x288e2c4892a9443)))))) (q (q (q (q (q (w 0x127234bc7730d2d 0x286c4384a2587b2 0x23a250dc85b10ce 0x8342bd4a278b12) (w 0x28ae10682349453 0x28b640985d1100d 0x28be40385cf1029 0x28c617582e90fed)) (q (w 0x28ce3f982e91111 0x28d63f882f71261 0x28de18d83210af9 0x5a51cc5891459) (w 0x23a2503ca0d140e 0x5a51dc8cd0ba2 0x322418c8a91062 0x15742f94a3d84ea))) (q (q (w 0x4d43f74a3f8aae 0x18e2520c8851026 0xa6a521c5590aba 0x133c4794a4584a6) (w 0x1d0a523c7e9121e 0x1dac3ab47438f02 0x1d4a524c6db0eaf 0x292e37187818f02)) (q (w 0x3e4526c1db0351 0x2946368830a949f 0x1de43674a538cbe 0x269c3a94a558eaa) (w 0x295e0a881a8934f 0xb7a52cc55b0b95 0x1d9a52dc27104f2 0x1b8c1854a5d8eee)))) (q (q (q (w 0xc2c4c482c894bf 0x298e3b8867894c3 0x18c2532c57f0c5d 0x11a431846018c02) (w 0x29a62ff881894cf 0x17923aac7790ea9 0x1b8c11b868f0ea6 0x1d4e1b980428d1f)) (q (w 0x29ae49782ab113d 0xa534ca691035 0x179a33cc67b0cf2 0x2574319467b8bfe) (w 0x89c11a4a6d851e 0x7d40fb823494df 0xaac3e74a6f94de 0x26241654a718552))) (q (q (w 0x215253ac30b14e7 0x1a3436f4a778552 0x1b7e2ff865e8d1b 0x6ba533c2ad14cd) (w 0x155c2a54a798206 0x1b5c3ba454b83f6 0x18403185ba94f7 0x29fe187889894fb)) (q (w 0x18ca540c2ab061d 0x170c2d94a838ed2 0x81c10d8234950b 0x17f4172866e950f) (w 0x2846508828a9513 0x2002545c5c30cd5 0xaac4634a8d8556 0x8fc2f44a8f9122))))) (q (q (q (q (w 0x27a627589e89523 0xa32549c41b0c45 0x19aa54ac30b139a 0x8d254bc6710502) (w 0xb2254cca6f00c2 0x162c2ee4a9b847e 0x2a7e2de85dc953b 0x2a8618e831f097d)) (q (w 0x1bc4385c7710e15 0x2a9619283df1547 0x237a383c7710e0d 0x15fc3194aa78bfe) (w 0x15e62bf85789553 0x228a555c207051d 0x139419c4aad855a 0x2ac617987dc955f))) (q (q (w 0x11324e3c9c70c5d 0xce2559c033006e 0x16442ee4ab58832 0x11b42398338956f) (w 0xab414e88569573 0x77429e4abb8542 0x2afe2428338957b 0x1892560c4130671)) (q (w 0x2b0e31b863d04fa 0x18c2557c4e3155d 0x88c11a4ac588ba 0x1ef43d98016958f) (w 0xc53186f08f67 0xf3c19c46f1864a 0x18dc2ae8ac294c7 0x2b2e0b481aa9593)))) (q (q (q (w 0x14ea566c255053d 0xb8a567c53f074a 0xdac29d4ad184aa 0xb943384ad38a7a) (w 0x2b5e20d866a95ab 0x2b6647081410fc9 0x14822a4c5570a91 0xccc2844adb938a)) (q (w 0x107c2f945078a0e 0x2b76273866e8a13 0x10aa56fc9cd061d 0x256c2904ae193b6) (w 0x12fc1d084b895c7 0x2b9e06a819a95cb 0x2ba632682550bf5 0x1aba575c2490535))) (q (q (w 0xdfc3784aed8ef2 0xd8c2bd4aef86f2 0x26e41654af186da 0x2bd609a8ae715e7) (w 0xe2a57bc475088d 0x2be625c84b500c6 0xc2a57dc2f70615 0x74c3c649c99392)) (q (w 0x172e1d585ca95fb 0x217a57fc16b05bd 0x145428b886107b2 0x10b44f685249603) (w 0x1c76576871c9607 0x2bb60a3849f1286 0x2c1624384810671 0x2afa583c2b3061d))))))) (q (q (q (q (q (q (w 0xf345314abf88fe 0xdf409b849e94c7 0x2c2e2e585dc9613 0x2c3613b828105b9) (w 0x66a4adc95b0a49 0x193433b4b0f826a 0x1e0c0da87ac9623 0x2c56320866a9627)) (q (w 0x127458bc9b50a41 0x1a1437087089633 0x17d258dc0030702 0x5540d54b1d84aa) (w 0x274e4e98716963f 0x8dc1464b21851a 0x278e4f1828c9647 0x25542904b258336))) (q (q (w 0x256c0cd47158e2a 0x256e4ee819a92ab 0x89456849dd81ce 0xf0c2924b278c92) (w 0x1bee37d83249653 0x19da595c0370aed 0x1b443304b2d8c92 0xbac0eb830b165f)) (q (w 0x2cce2ea86369663 0x1c5a59ac9970cb5 0x1bb457d47178e66 0x6c40d54b378e6a) (w 0x1b5637786d49673 0x2cee2218035088d 0xb2259ec2b90c75 0x1df43304b3f85e6)))) (q (q (q (w 0x110a398c7310e66 0x14e259dcb3b06a2 0x26d42914b4188ea 0x2d16073819a9687) (w 0x1d7a599cb330a71 0xc9430486f90e52 0x2d264ec842a968f 0x16ea5a5c0a30535)) (q (w 0xd414f4b4d86ee 0x92c2fa4b4f8afa 0xdc1a74b518c22 0x18da5a9c5750aee) (w 0x183458a4b558b12 0x2d662fe865e96af 0x2d6e308824b0bed 0x147a5aec147093d))) (q (q (w 0x3fc2494b5f93da 0xc925b0c443089a 0x9dc31346f98df2 0x2cea5b1c5f30bf6) (w 0x2a8c1924b6588ea 0x1c8639987209547 0xa3238dc9410e35 0x13ac58a494181ce)) (q (w 0x2d9e4af82c889d7 0xe2259bcb370a41 0x2da62d985b100ca 0xc2a5b5c0f70359) (w 0x13d458a4b6d929a 0xddc2d84b6f8c26 0x2dce4e18b1496e3 0x17725bac57f0c59))))) (q (q (q (q (w 0xacc4e44b778b12 0xa6c019829896f3 0x152e190854a96f7 0x152204dc09b1479) (w 0x7e4130454983f6 0x18862ae862084c3 0x188a1fcc31f07f1 0x157431246238aba)) (q (w 0x15360fd854c8c4b 0x97a1a7c31b069d 0xc7c1fe425f83f2 0x89e0fb822687fb) (w 0xfda1c4c31d0711 0xc7c1fd43f7863e 0xffe18f83fe87f7 0x98a109c1f50425))) (q (q (w 0x15644c0426383f2 0xd4618d83509303 0x96a12ec1f904b9 0x15744c2425b83f2) (w 0x189e2ae8626930b 0xe1a1c5c31d0715 0x15642c84387863a 0x261e0fc89868b23)) (q (w 0x285a51ec55d1525 0x143c5a04a178c92 0x8760f7821c9527 0x18222c3c5510b0d) (w 0xc541c046098aaa 0x182e2aa860a8703 0x912303c5550c0d 0x154c2e0424583e2)))) (q (q (q (w 0xf8e18b83e28b83 0xf821efc31707bd 0x7b410443e1862e 0xd1618983448413) (w 0x2b722a2c1f30a89 0x20145104add8c8a 0x2d0628b81ae9443 0x81255dc2b31575)) (q (w 0xc5458d4b7d83ee 0x2bbe18a8aee9637 0xa004c0090409 0x1a1400146838d06) (w 0x19f633e80028d0b 0xa33fc67f0005 0x1adc0ff40038d02 0x7fe35c81fe8d03))) (q (q (w 0xc92137c6cb04dd 0x1bdc19246b78de6 0x1ae63828360864b 0x174a1b0c70306c1) (w 0x1d2c2e946cb8e9e 0x1a9e3bc86a68ba7 0x1a7a137c77904dd 0x1dac1b0469f8ed6)) (q (w 0x1a4e3a8869286c3 0x1a8235cc7510d71 0x1ccc35446a18e66 0x1a8e37786a28d53) (w 0x1cda355c6ef0d55 0x1dc437e46ef8ee2 0x1afe3b886be8de7 0x19f22e9c7710ba5)))))) (q (q (q (q (q (w 0x1dcc35b467d8ee6 0x19fe3b1867e8d6f 0x1ce20ffc76303fd 0x1d3400146f78e9a) (w 0xc963a683248007 0x1a0a34cc7290d31 0x1ca437c46838e52 0x1b1e37086c68df3)) (q (w 0x5a342c6e10d09 0x80400b41f583ea 0x7ee0fd80168403 0x5a0f5c1eb002d) (w 0x7e400b41f783ee 0x1b86415801683f3 0x5a37ec7fb002d 0x212c00b47039086))) (q (q (w 0x1ca63eb80168e0b 0x5a399c84f002d 0x1e2c00b4737908e 0x3e0078204802f) (w 0x812009c0130409 0xc642a24205905a 0xc842a445458a9e 0x15362ab854c8a93)) (q (w 0x7aa0fdc32103f5 0xc4437041eb9052 0x81645b82048dc3 0x1c0a37ec8050df9) (w 0x230c38247039176 0x1ca63f087288e0b 0x1cda399c8c70e65 0x1e5400b4737917e)))) (q (q (q (w 0x1ce60d98af4802f 0x1be23a5c55b0011 0xfe23a6c45b08a6 0x1d3e05481f9069a) (w 0x19da3a8c141167d 0x192c33b47638c82 0x3c00481f88ed7 0x1dce174830a8ee3)) (q (w 0x16062c085830d75 0x160e31889e10855 0x2d123bcc6d50519 0x172455b478b826e) (w 0x142620985088faf 0x1fee2fa84150bf5 0xb7a414ca590bb9 0x1740c7482b82aa))) (q (q (w 0x19844dd849e905b 0xbcc26781411087 0x212e3078b54908f 0x213e1a1833d0de1) (w 0x7ea57ac1530355 0xc3259fc1070202 0x28c1fc4b7f965e 0x2e0e05483f89703)) (q (w 0x1cf25c2c2110539 0x4240d64b878d0a 0xc3c4a686329713 0x17da5c5c5dd0afe) (w 0x2e3e11b8b8d87a6 0x15fc5c8c2070af5 0x1c0bc4b938676 0x95c080829a972b))))) (q (q (q (q (w 0x18e42b78298972f 0x2e6e2c48b0a9733 0x2dfa4b3c23712cd 0x2dfe2c485dd0b7a) (w 0x2d26358845d1691 0x196a5cec47f1095 0x26ec24e4b9f8b7a 0x127450f842a9743)) (q (w 0x2e8e1ec845d01aa 0x12722c1c0db0b05 0x2e8432f4ba58e3a 0x196a5d0c2f30282) (w 0x1ddc24d85e30b36 0x2e9e4d9849c8b37 0x12725d4c3b9093d 0x2eae32f87510bc2))) (q (q (w 0xc3a5d6c93b0615 0xcec21747118e22 0xbdc4d8865e975f 0x19ba4d8c5ff099e) (w 0x3545a44bb185fa 0x2ece06d842a9693 0x160a4bac23712e9 0x1d542f14583855a)) (q (w 0x2ede06a842a976b 0x1d941858a890c61 0x2ee638c89df0dda 0x1d1a5ddc5110ced) (w 0x8bc5dec5c10df2 0x2e1e5c38544977f 0x2f0621485690bc5 0x18c25e1c1070359)))) (q (q (q (w 0x2b9a5e2c28d0bc2 0x1b8c5834bc78376 0x267a5e5c6ad1793 0x133c5d04bcd83be) (w 0x2f3e17589c89743 0x18643354bd18566 0xa842fe863a97a7 0x5045d54bd58cbe)) (q (w 0x133c24e4bab899e 0xa043384bd7826e 0x2f6e140862297b3 0x1c7a5eec23705bd) (w 0x15fc2ee4bdf8eae 0x1c7c4a5862d17c3 0x1cec26586f897c7 0xedc19e85450936))) (q (q (w 0x277c3c084290bc6 0x15fc2af862d0eca 0x17145f185dd156e 0xf642ff838d0b26) (w 0x19ac5ed867097c7 0x2f961d085b097b7 0xf825f3c1d115b5 0xecc28f43e19546)) (q (w 0x2764396842917d3 0x10a25f5c71f143a 0xec41db851f13da 0x19da5f5cbeb0936) (w 0x85c2c34bed8a2e 0x2fbe1ec8bea842f 0x2fc628b80f9088d 0x13fe27f85010671)))))))) (q (q (q (q (q (q (q (w 0x267a5f9c5430bd1 0xbfc3364bf58a2e 0x2b5e20c8ad697ef 0xacc5fcc1d70615) (w 0x110c05183fc97f7 0x1d142e04bfd8896 0x2ffe2c585748e8b 0x15fc54f4c01868e)) (q (w 0x1272601c62d0cb6 0x194433b4c0587a6 0x30262a38c00980f 0x302e1b383630bb9) (w 0x3036324854716c5 0x16c2527c517149d 0xf9c2f94c0f8a8e 0x15ea608c6410c26))) (q (q (w 0x18542fa4c13868e 0x10b404783e2982b 0xed42924c178852 0x18b410b86309833) (w 0x306e28a8676842f 0x17942f1809507bd 0x17141c185b0983b 0x30862898676983f)) (q (w 0x193c33b4c238c9e 0x309e4cb8520984b 0x26ac2904c298cbe 0x2a8c60e4c2b8616) (w 0x15f41b385769547 0x2f9e1748be6983b 0x151c60783a116d1 0x30be1a6844a985b)))) (q (q (q (w 0xb8c170827304bd 0x30ce60584429863 0x30d61b583711321 0x19b2619c5c31866) (w 0x57417045ed8bda 0x17b62f68b68986f 0x274261cca630a79 0x192c25c85f70266)) (q (w 0xe2400683f89877 0x30e4236853a987b 0xd1c5fe4c3f8a1e 0x162c4144c41865e) (w 0x252c6014829865a 0xe2c25d4c038eee 0xfec00680a71887 0x162c2a54c4595f2))) (q (q (w 0x190c2e1899116d2 0x312612a8298988f 0x4bc09880970191 0x306e3278c1a812f) (w 0x13b627884ed0671 0x197c15085fd0c71 0x1cb437687770616 0x2dfc1de85230e6a)) (q (w 0x7fc361821c89e3 0x312e0848c2e96ff 0x148a278c58909e1 0x313626c82f30e62) (w 0x313e0ab85150355 0x982628c5c90cd5 0x314e14f829d04e2 0x18e262ac1070422))))) (q (q (q (q (w 0x37c2174c578542 0x193c60f43db87b6 0x11e42378338983f 0x15d41b28b5298b3) (w 0x122c241833898b7 0x2d5420f8ac298bb 0xe9449c4c5f8b12 0x163c56149398832)) (q (w 0x17142ee4c61865e 0x31962e3833898c7 0xc32633c2eb0615 0xadc31c4c6985d6) (w 0xbec3374c6b8c36 0x97a637c61b18db 0x31c616e82e1014a 0x31ce0df80d51605))) (q (q (w 0x2b0e197836d1585 0x18ea63ac57f0ae9 0x31e630e8c77856e 0x31ee17c824705bd) (w 0x19da312c2810c49 0x298c4c84c7d8c86 0x32061758ada98ff 0x320e06581330349)) (q (w 0x126a642ca6318c5 0x184463b4c879366 0x32261fa85fa98ef 0x13c2645c9e916ad) (w 0x34c0cd4c8d85d6 0x2e1607d8b84991f 0xb7a648c9a90a49 0x10c433b4c9384aa)))) (q (q (q (w 0x184412785f6992b 0x196c1de8a9e992f 0x131c39587750a3e 0x19b417e8504953f) (w 0x3266320860d16ae 0x2e0e2f98b830be9 0xd125d5c2f31755 0x1a1458d87010646)) (q (w 0x127401480570116 0xc8e21584290936 0xe02380c4150671 0x2eca64dc9f50e0e) (w 0x2f4c19c4bb388b2 0xb7a5e9c64513d2 0x17f431f4c9d8142 0x10a40148344993f))) (q (q (w 0x171c5ed4ca18856 0xc8a651c6430672 0x190c545432387b2 0x2a7e5ba8a9e994b) (w 0x2dd63968c030e5d 0x2b5c2464c038a42 0x2a7a653c5c3186a 0x1e045e04a9f8eca)) (q (w 0xf642ff8a9f13be 0x179411b829a9783 0x1da63b485209953 0x1412655c6b70dfd) (w 0x17841464cad865e 0x1be43af8606995f 0x2c9e0b78b269963 0x32ce1f98105088d)))))) (q (q (q (q (q (w 0xce2307c60f0be5 0x32d62e18c3515ae 0x123265bc9470e69 0x10a65cc32d0666) (w 0x16641634cbb805e 0x2b0265ec2eb0cc2 0x26cc1914ac18742 0x32fe290872b13be)) (q (w 0x17a2660c6c90489 0x115c2924cc3846e 0xbac11f8a94998b 0x331e20883fc952b) (w 0x1d62379c6f31941 0x17245ed4cc98e2e 0xf642154ccb8666 0x333e1ec8428999b))) (q (q (w 0xb7a668c5ff1391 0x4040d44cd392fa 0x74c159896299ab 0x335e4db82ca92c7) (w 0x18ea651c9c31945 0x186c3374cd98c36 0x337620f833899b7 0x177266fc61b0c71)) (q (w 0x15d2670c3390756 0x18d42ee4ce38b12 0x30a2335c5c90cd6 0x50424e4c2989b2) (w 0xcc05181f499cb 0x33a608481ae99cf 0x33ae43585cf10b9 0x1492676c4c71901)))) (q (q (q (w 0x33c61598cef996e 0x207a4e2c2e91389 0x136459b4cf382a2 0xbdc26c8ada966f) (w 0x33de159886e99eb 0x31a267cc22105c5 0x16ea67dc4c7135a 0xbdc4384cfd8a8e)) (q (w 0x3406179866099ff 0x31a2679c15319e5 0x8941714d03965e 0x11a41598c2a9a0b) (w 0x342603c878c9a0f 0x342e0a181450d09 0xbd4185826b0cbd 0xbac5398c6884d7))) (q (q (w 0x13ec27b833885eb 0x343e2648be69a1b 0x3446170827305c5 0x344e43585cd10d1) (w 0x345643485d110b9 0x219c009800f103d 0x33fe67f87d89a2f 0x328426684cb1955)) (q (w 0xf644d989df0646 0x17742d286768647 0x1ff40df8c029943 0x173c650886a9957) (w 0x328428b8caa9943 0x21bc43185ff098e 0x31642398c010f6a 0x113c433885b08e2))))) (q (q (q (q (w 0x21a44a8886d065a 0x264443883650ba2 0xdc41b585cf10d6 0x32ae2ff85e29943) (w 0x2afc39d886f0a8a 0x133426588630df2 0x333c1db849b098e 0x1e04650885f07b2)) (q (w 0x219c42d89df1366 0xcb4227886510b2 0x21a44a8886d06a6 0x264443883650ba2) (w 0xdc41b585cf10d6 0x21bc2ff82169943 0x218c37c8abf0e82 0x216c26384cd0996))) (q (q (w 0x113c432885910ce 0x25444368353065a 0x21c41b285d110d2 0xdac2e7886b1322) (w 0x3466650876506e2 0x21bc2ee85ff173d 0x34645f78863157e 0x219c42d8ca10eea)) (q (w 0x2544436832d089e 0x21c41b285d110d2 0xdac2e7886b1322 0x251c3bf4b9f86e2) (w 0x1e3432d82b303a6 0x17742ff85bd10ae 0x2afc243886f0f6a 0x21b4196886710b6)))) (q (q (q (w 0xd942e8886912a2 0x173c435899110e2 0x1e32243c37106d6 0x113c5ba851f078e) (w 0x21c42ff848710c6 0x2544436836b1322 0x174443485cf10d6 0xb82650c37106ca)) (q (w 0xbdc42a87d902c2 0x75c2788c8d05ca 0x2e7c119886110ae 0x1ed442f85dd0b4a) (w 0x317423c85750af6 0x121c4318ca110de 0xd94196886710b6 0x264443885d110d2))) (q (q (w 0xdc41b585cf10d6 0x2e7e03c87fc890f 0x19dc650c78d0a2a 0x121c68c88610c9e) (w 0x121e42e85cf10d6 0x300e2ff84c71805 0x345a68cc4c91631 0x70c3c64d178012)) (q (w 0x21745f5885e9a37 0x346c3fe85171602 0x31d2580c4c71806 0x1d942f1862d0a86) (w 0x10ac38989df0eaa 0x21a458287b501aa 0x1ff41ec85d117c6 0x143c288885f10ba))))))) (q (q (q (q (q (q (w 0x21bc2ff8b0110c6 0x219442c886710b6 0x2c066758487089e 0x174463ac58910d1) (w 0x11fc55f885d190a 0x3476433885b1a37 0x217c2c48c6318b1 0x216c2e88bef10d2)) (q (w 0x131c42e844f10ce 0x2c0468e8c6390c6 0x1ff2580c86d19d6 0x328442e4d099a12) (w 0x2172580cb0110c2 0x329c28b8ca19a12 0x216c43384871946 0x342633a85c315ae))) (q (q (w 0x18d42a58be51515 0x170c65a8d090b12 0x19d458088711322 0x2c06675886710b6) (w 0x34262638bef10b9 0xc8a68ecb010ced 0x2a7c2638bc117de 0x7543c643238bfe)) (q (w 0xc8c42f84710f6a 0x1dec4a5862d06b6 0x300c5ba865b0a3e 0x2164433885b098e) (w 0x17fc2278865103a 0x126c1db885c8647 0x1dd44ef89b3199e 0x21723bdc3d90cb6)))) (q (q (q (w 0x7746504a9f80f2 0x217c3bd84cf0fb2 0xc8c4318ab90a7a 0xce443884190bfe) (w 0x216c2de85c50b86 0x164c243844f10ce 0xc8e580886d19d6 0x6c43da8b0710ad)) (q (w 0x131c431853d08ee 0xbac42b477b8982 0x1bb43bb877b0cbe 0x15fc316876f0ece) (w 0x113c19185ff0bba 0x190c4388b0110da 0x33ac68e865110aa 0x21bc23a8c628ef7))) (q (q (w 0x190c438886d0ef6 0x21c23bdcceb1a3a 0x218a583c6431a12 0x219c42d8b071a36) (w 0x34744368ceb089e 0x1282583c77b10be 0x52c42e8b75876e 0x1514046873b0d06)) (q (w 0x10ac2f185e70052 0x277c4d98781199e 0x15fc2af862d0eca 0xc8c2ff85dd156e) (w 0x217c1ec8b0710de 0x194443888550ef6 0x21644338d1d0c86 0x164c243844f103a))))) (q (q (q (q (w 0x3092046c86d19d6 0x33ac04688611602 0x106c20885f2811b 0x17141198a168647) (w 0x151c2be83230672 0x216c04686491a2a 0x236675848710ce 0x215a3bdc4c7197d)) (q (w 0x1f640ed8493191a 0x194443688551756 0x6a433b8b2d0362 0x21a424e8133090e) (w 0x2fac42f84350ba2 0x113c43184c707a6 0x207c11180669603 0x1134084810319e6))) (q (q (w 0x2fbc5d5885f0fb2 0x1a344d987771602 0x147c39a872b0e5a 0x21b41d483bd098e) (w 0x218403c87fd165a 0x283c42a8333184a 0xf3443183a7073e 0x147e227808d0f1a)) (q (w 0x147c580cc7d10e1 0x2c1e119857a8a3f 0x16242468517173d 0x147c33a85b7160e) (w 0xe9c1cf83cd0f1a 0x21a404684870666 0x14b41e8451f8ba2 0x2c1e243851f011a)))) (q (q (q (w 0x2e7a5e0c2eb0dbd 0x2c1c33b4b9f82aa 0x2fae2638bee960f 0x2c14238886310be) (w 0x2fbe227886710b6 0x17fc42b8afd17a1 0x2f463da844f10de 0x2fbc5e8847f07a1)) (q (w 0x21c442a886d10c2 0x190c32886490c9e 0x147c19c808d160e 0x23642d8867090e) (w 0x147e328822105c1 0xc8a046c08d10b9 0x2346754b078a8e 0x2fbe20883f8811b))) (q (q (w 0x88c601c2130469 0x168e2a185a298c7 0x333a684c2730cdd 0x346e2638b5f96be) (w 0x197268ec9ed12b1 0x191c3384d1f8b32 0x11fc6428abe9a43 0x21c432186709a47)) (q (w 0x1bb41868c6905ca 0x21540ec85250e6a 0xe7c507878d10ae 0x17145bb83bd1272) (w 0x16246918863089e 0x173c43585d110d2 0x349642d886710ba 0xf445bb85a70469)))))) (q (q (q (q (q (w 0x31641a78b53006e 0x216c2c48d231a4a 0x21ac046848710ce 0x21742e888690b9e) (w 0x8845cf82e09a4b 0xbdc42a87d90ca2 0x1bb41868c6905ca 0xf1c0ec85250e6a)) (q (w 0x21c45cfc8570f1a 0xce420c841b194a 0x121c227886710b6 0x349e42e85cf10d6) (w 0x173c4358b9f1601 0x23428d8cb9086e 0x113c42e8d251a4e 0xa0c5b98ca29603))) (q (q (w 0xa8417a812710e2 0x21542488b8b028e 0x86c11083330382 0x245b488570f1a) (w 0xdc018856d046a 0x177443087fd006a 0x1434288852f069e 0x216c33b84370a5a)) (q (w 0x234243844f10ce 0x174443485cf10d6 0x2c044318d2510de 0x74c6684b7390ba) (w 0x10ec17587b51576 0x15c442b878d08ee 0xf345f18c8510be 0x2164433885b0666)))) (q (q (q (w 0x234243844f10ca 0x349443785d110d2 0x190c4388b0110c6 0x1924436865110aa) (w 0x173c435864f10c2 0x2c145e8408d90ba 0x21c442a886d011a 0x216c32186510c92)) (q (w 0x34942e7886b10ce 0x23642e8b0110c6 0x17fc42b89630f19 0x21c458387b510da) (w 0x17142e18339160a 0x2c04431808d16e6 0x21ac4348d2510de 0x121c42e85cf0ba2))) (q (q (w 0x236227886710b6 0x14440aa81dd0355 0x21962088b80890f 0x258e29089b50935) (w 0x287e2508a1f0851 0x16ec2d983a30711 0x2c064338d169577 0xce25b9c25905bd)) (q (w 0x25f46444b9f86e2 0x17d25e8c85b103e 0xb725f1c24f0c22 0x63a644c2e1014a) (w 0x81c11a418f80da 0x345e0e787d29973 0x1792692c64b0bf5 0x9dc12f4d27847e))))) (q (q (q (q (w 0x110c673844a9a53 0x15fc1038a6c9a57 0x12e2696c5750afa 0xce41c584190c9e) (w 0x34c6539830c9a5f 0xc3a699c273060d 0x331c22549cf939e 0x34de05081f89a6b)) (q (w 0x17ec2f9827704b5 0x111c1b283509a73 0x34f61f88d3b889a 0x17ea69fc3ef0bf5) (w 0x35061f785f304ee 0xfbc6a0825b0bf5 0x350e10f8c309a83 0x34be25f8ae51a5d))) (q (q (w 0xa726a2c20b14dd 0x7d411a4d47841a 0xaa44e74d4983ee 0x69e0a981a69a97) (w 0xc326a6c1d70f85 0xb226a7c2e9039a 0x40c0d44a119422 0x1f0408187b29aa3)) (q (w 0x35063258d409aa7 0x141269acd350899 0x3556337866d0756 0x247a6abc23f0bcd) (w 0x8fc1454d599486 0x6260c480669ab7 0x35761b883670895 0x357e37186cd0515)))) (q (q (q (w 0x34ba6b0c65305c1 0x28342268447068e 0xfa420c84469a5f 0x41c08089a29ac7) (w 0x1400681129acb 0x35a66b281ae9acf 0xa7414c81071a6d 0x297652e865c9ad7)) (q (w 0x15da6b6c41307f5 0x2bc0c04d6f8b12 0x183458e40af8276 0x163c2ee4b1d8c8e) (w 0x80c5cf86389ae3 0x96a5cfc25b130e 0xe8413985b9059e 0x35ce2e38b150cda))) (q (q (w 0x19b425382cf0b71 0x12b433b44a7962a 0x19dc251866e8b73 0x261c2dc85bb059e) (w 0x31641b88b830c72 0x2a46b9831f0672 0xc8c30685f50be6 0x326423b82bc859f)) (q (w 0x356412d84a71706 0xc8c16782030ab6 0x17cc0548d730c52 0x1dc212dc60d0bea) (w 0x18ec31b82710ab2 0xc7c054825b059f 0x96e30685f50be6 0xe8e2d983a30b75))))))))) (q (q (q (q (q (q (q (q (w 0x129e3c780790ffd 0x39c21545b990f2 0x20040e18790930f 0x2c845d94b159132) (w 0x201c09a87e29643 0x13642904c9990f2 0x2f8c2ad87709ab3 0x307c2568b9f0b62)) (q (w 0xc8c33b84311706 0x17d42f980a9063e 0x17cc18f80a9059e 0x2438242cf8bea) (w 0x208a5cfc91b001e 0x35ce441800f0012 0x2c626bac9a90eb1 0x4c6b94d7787b2))) (q (q (w 0xb6c326825e9ae7 0x59c1704d7985c2 0x35f610582349af7 0x2044004800f0df9) (w 0x18ba6bfc8110026 0x4c4134a5d94ba 0x226c10f80091b03 0x240078d809b07)) (q (w 0x3ec14f4d819136 0x1fec4c24d858416 0x17fc5d04d878bea 0x36261e385229743) (w 0xd3a3b4c7690c61 0x151c2be4d8b983a 0x363e2a385769b1b 0x15f26c8c27905b9)))) (q (q (q (w 0x104c1fc4d938676 0x365e052829e9b2b 0x1fda6c8c2711b21 0x6b26ccc4c70992) (w 0x1eb26cdc51103be 0x1f0a6cec7f508d2 0x1b7a6cfc8ff08d2 0x13243ed4da194a2)) (q (w 0x5446a84da390fe 0x12fc572838a9aa3 0x33a628b8ce88717 0x29e26d2c5ff0ed1) (w 0x42c5034da78a2e 0x36ae105829e9b53 0x35826d6c6511575 0x42c5a04d6182d6))) (q (q (w 0x2e2628b8b889b5f 0x24025b9c64d16e5 0x36c66cc87e709b2 0x36ce46e83c70f51) (w 0x1e9a553caa711b5 0x34d26dac7ab0bfe 0x2b3c2854d358c9a 0x1c546664db78a76)) (q (w 0x19dc16c82348e2b 0x36ee10782349b73 0x36b26dec0ef0349 0x8842dd4dad8442) (w 0x3706019896a9b7f 0x142a5c6c5fd1719 0x291a6e1c32d065e 0x370c5694a479b62))))) (q (q (q (q (w 0x193405385f695a7 0x12a46ca4b7396e6 0x143428783f89b8b 0x19342a685769b8f) (w 0x27a42824dc98ca2 0x107c27f83a51386 0x373619983d09b97 0x20a26e7c2330531)) (q (w 0x3746197832714c6 0x2a2e2e18bd91515 0x2f663368dcb0ce1 0x19b26e5c50d15f1) (w 0x374e323861b05f6 0x20040eb8cb70a41 0x113c62e82a10f5e 0x204440286370c72))) (q (q (w 0x18da6eac4c10c36 0x375440689c3090a 0x31bc6e983ab0bae 0x191c40888050c36) (w 0x374e2e68814890b 0x35fa6ebca630a71 0x186c31b4485890a 0x19cc33a8b329bb3)) (q (w 0x374a599c9c30cde 0x11641f04dd3994a 0x8fc1cc80b306b2 0x60c0c085230a42) (w 0x26a41648ce5015e 0x1bac36b89b30d4e 0x50418586e30dca 0x13fc40587d305d2)))) (q (q (q (w 0x75c6e984c113d2 0x1ebc3fe8b33101a 0x9e415d82b71002 0x200c40888050542) (w 0x186c5aa8813101e 0x170c33640af8b1e 0x3764057863a8167 0x12143ff8d7f0c36)) (q (w 0x20144e18dd2815f 0x18d46e94b339022 0x20026e9c5891026 0x13fc40587d31a1e) (w 0x2ccc4068dd313d2 0x163c2c486351026 0x12143ff8811100a 0x2032599c0af089e))) (q (q (w 0x20442e48abf1baa 0x204449c85dd100a 0x2ccc0578d7f100a 0x374e13c86389a1f) (w 0x2c826eac61b0ce6 0xa841ec80db047e 0x18e440b880b0ffa 0x1ffc320864518d6)) (q (w 0x374c3374b218c36 0x20243d7880d1642 0x172462c8c5d157e 0x343c6bf861b1baa) (w 0x201424280af1666 0xdf424f40af9022 0x14ec20f8db6890b 0x143c5b24b218cea)))))) (q (q (q (q (q (w 0x2ff400383509667 0xbfc3374b6587fa 0x374e62c8bee9a1f 0x25426ecc4c71015) (w 0x34ba6edc37106ca 0x9446bf4d2f8a26 0x377e30a8d7e9bbb 0xccc3a78b631706)) (q (w 0xd3432488110712 0x20140328ddd0dfa 0x185c6bf4de18a8e 0xce41f58de38be6) (w 0x1bf41a58de10706 0x192440888051bba 0xfe26eec0650a8e 0x1bf26f0c34f000e))) (q (q (w 0x37826f2c34d07e6 0x1bf26f3c3390706 0xcb41a58b6907ea 0x17ec3fd8de51bce) (w 0x20142d580651bba 0x16ae2a386491022 0x2da61fa83850df9 0x170c5b14c3d987a)) (q (w 0xcbc1a3834b187a 0x16ac1d185b31022 0xd3a61ec5470c92 0x1c05280a11a5e) (w 0x37743a586fc9bbb 0xe141f585f30c2e 0x30f419c87fb0b66 0x201440885ab0746)))) (q (q (q (w 0x378a3a5c5470c92 0x141a78ddd87ce 0x30f419c874b0712 0x204440285ab0746) (w 0x37722d5c5470c92 0x16ea3a5c5470c92 0x151c32485ab0446 0x1d2c6328b62987b)) (q (w 0x151c40888051bca 0x1d2e32485ab181e 0x2d4c32485d7181d 0x151c4028c3d0e96) (w 0x199425e474b8b56 0x17cc2fd8b63014a 0x11742c14c6587ea 0x160c14d87fc9bbb))) (q (q (w 0x27409687af08ba 0x26141e980a919ce 0x2e0c2fe8ddf16c6 0x202461e86fd18ca) (w 0xd1c1a58369183a 0x303c3a5832f06ca 0x204440288190b56 0x35fa1a5c5470c92)) (q (w 0xb3a2c1c34b0c22 0x151c2d5c5f50496 0xd2c2c18d7f0c92 0x3074149863c8697) (w 0x162c19c42938b1a 0x83c37e45838b8a 0x16362f985f50152 0x185c2c1474b8c22))))) (q (q (q (q (w 0x20444028d7f0b1a 0x25442a3857d0c92 0x6424c2c2230696 0x130426387d31342) (w 0x2686250849b0282 0x1c7c4a58a8d0c5d 0x20246ee87af1342 0x2da41f980a71016)) (q (w 0x1ff410789730dfa 0x206c1e98ce70536 0x9f4141861516c6 0x17f430b82770502) (w 0x20143a5858d1032 0x15fc2a3857d1022 0xddc111834b12a2 0x35fc3248985181e))) (q (q (w 0x19242a38a850b1b 0x17c03181948e97 0x211c3e9820f0dfa 0x17cc3ff83eb1016) (w 0x185c127827304ea 0x160c6bf85090ff6 0x2044402874b1036 0xddc1a589510afa)) (q (w 0x16342d985bd0b76 0x1fea02fc6490a8e 0x20142c18d7f04a2 0x16cc1a589511022) (w 0x17c32485470b1a 0x9463208a1480bf 0xd2e445845d0f6d 0x1636437845d0f69)))) (q (q (q (w 0x1f123a5c0371a55 0x2432423c45708ba 0x261642387cf08b2 0x268647184690f81) (w 0x335250ac4690f5d 0x33725b4c1011b2e 0x14fc567853b06da 0x145c0d64acf8a22)) (q (w 0x17bc0548260987b 0x5a40fa4c6584ee 0x26844774cdd82ca 0x11644664985930a) (w 0x9dc14c4d978f7e 0x378e50389a29bbf 0x2cea6f2c9a70cb9 0x242a1b3c44306ce))) (q (q (w 0x9826f3c7cd08b2 0x37a614e82990142 0x366a6f5c36f0085 0xebc0364ded81ee) (w 0x6440cb867100b6 0xcb458289ae9bdf 0xb3e32482ce9be3 0xf646668cc90bd1)) (q (w 0x323e0d98c8e9be7 0x34da522c1011489 0x37d616f82e1043e 0x2032384c6c70e11) (w 0x25e64bc878703b2 0x4c2016c02d0085 0x17f41424df7817e 0xb2432f80ad046e))))))) (q (q (q (q (q (q (w 0x1a9c36c87770302 0x2a7c3c640ad85e6 0x37e630f8338953f 0x37ee17481d11379) (w 0x37f607780f5103d 0x4c26ffc3010ce1 0x38062c8837106ea 0x380e1968333091d)) (q (w 0x339a2a6c3210a99 0x10d44324ce7863e 0x172e2ad85ca886b 0x254a432c649181d) (w 0x191c63749538a26 0x2c1e3248b06981f 0x2c52637c10b1ac9 0x211c4d0497992f2))) (q (q (w 0x268618f8ac0908f 0x37f2560c64b1a7d 0x145c5e64b1581ee 0x13ae30984ea979b) (w 0x2f8a3b8c0130ee1 0x190412d4be38c9a 0x2a2e3218a8a84b7 0x1d3a69fc10d1b55)) (q (w 0xcc4630474f863e 0x35966d78d6898c3 0x34d26b4c31f1ba5 0x156c2c14d358cea) (w 0x2be641f8af88b07 0xf825b1ca3f16c5 0x190c65343e1862e 0x32d63218cb4994f)))) (q (q (q (w 0x32c262ac00718a9 0x11646394cb18aaa 0x326e18a8c9a98e7 0x33d2567c559159d) (w 0x19246164cf583a2 0x311e1938c46985b 0x16025e8c64d17a1 0x20fc62245818aa2)) (q (w 0x17b632185ec988b 0x16c42d980650711 0x1dc610287709b57 0x2dca69ac6531a69) (w 0x346a1425984b2 0x311e1968c4696e7 0x17b2683c1d71a0d 0x1a4403f45ed863e))) (q (q (w 0x220c6b9407f8cfe 0x1fec31385f48d23 0x350e1058c528c4f 0x25a26b9c2f714a5) (w 0xd3a4b4cccf0bfe 0x2cae4a885471656 0x84a5cac0051729 0x1eaa109c0370ae2)) (q (w 0x1f8a6e9c8df078e 0x2baa6fec785078e 0xe7c1c44e058202 0x38262ad8daa9c0f) (w 0x38362ab8e0b866a 0x3352707c3510895 0x95c14f4cd582a2 0x72c3ee4e118202))))) (q (q (q (q (w 0x16b62d6854c9c27 0x1b7a702ce050025 0x14543b54e159376 0x385e2c486388ed7) (w 0x38666b5820b03e9 0x65a70dc2810c71 0x9dc14d4e1d817e 0xbcc36f4e1f8c72)) (q (w 0x3c0098d489c43 0x3c00987329c47 0x15f2712c91f0012 0x145c5064d8b9b16) (w 0x389e00589a318de 0x242c4798ccd11c5 0x23b42ff88f09c53 0x30563208c149c57))) (q (q (w 0x111a716ca8b1149 0x26ec32f4e2f882a 0x3fc14d49bb97ae 0x38ce2878c069c63) (w 0x361a71ac64d05b9 0x13ec55c4e3784aa 0x4dc2678ba29c73 0x246c2ff89229747)) (q (w 0x17fc5cf4e3b923e 0x3c0098733137e 0x7ea71dce3b0012 0x155c004800f0026) (w 0x38fe12387709c7b 0x23fa720c01303e9 0x23f2721c7f5099e 0x21ba722c7f3099e)))) (q (q (q (w 0x18c0b94e478bfe 0x3332724cc8905c2 0x163442f4e4b81aa 0xbe412382da8b1b) (w 0x38d612a8e349c9b 0x95462480330535 0x394671f829a9c9f 0x191c3364e538066)) (q (w 0x395e32885b29cab 0x113450683651569 0xb9416e4e59888e 0x397622e8ccc9cb7) (w 0x15ea72fc2791afd 0x15e2730c549069a 0x57472645798676 0x398e04f829a9c9b))) (q (q (w 0xa6a732c0ff0f5d 0x83414c4e67820a 0x269e4d386de9cd3 0x2e3624e8b8d0cbd) (w 0x265e29089970dbd 0x39ae40b805f1029 0xab422e80db14d9 0x39b60858d4694db)) (q (w 0x3154737c20d1b15 0x8fc1464e718a9a 0x37966f285e49ce7 0x38f273acd911c79) (w 0xbec16f4e77856e 0xaf431d4e798c8e 0x39f636886de9cf7 0x4246a94e7f861a)))))) (q (q (q (q (q (w 0x4c3d94d53884a 0x1f1c00487c7001e 0x3a0e322866e9d03 0x4c00780090e6d) (w 0x38f43134e85922e 0x3a2628988ce9d0f 0x4c00780091061 0x92414c4e8b91aa)) (q (w 0x3a3e09a87e69d1b 0x3a12542c6431509 0x1d5c3584e918b9a 0x3a562e788d69d27) (w 0x2212747c1471d1d 0x17343814e978b9a 0x2bb274cc015117e 0x34c3e04e9b86fa))) (q (q (w 0x2441e4e9d81ce 0x1b274fc00f0026 0x3a860cb819100b6 0x3a8e44385cf10f1) (w 0x3a9649685cf11b5 0x3a9e3e585cf0f7d 0x173c46e4ea988d2 0x14005874a9d57)) (q (w 0x3aae755892e8e97 0x19d43a54ea99d52 0x24242e788d08e97 0x5040a387d29d5b) (w 0x3ac603c88ce9d5f 0x4dc3ed4eb39016 0x1ffc06a887a9d6b 0x35442f4eb78f6e)))) (q (q (q (w 0x5a75cce9d0f6a 0x241474f4ebb801e 0x4c00487029d3f 0x2e7a75ec913001e) (w 0x396425c4b9f8026 0x2b9628983ef15ca 0x305272cc0e7051d 0x3d40d74ebf849e)) (q (w 0xaa40de830a9d83 0xb2402a821c9d87 0x3f40fb4ec5858e 0x16f450b4ec781e6) (w 0x3b2e38e8bd69d93 0x355a20dc41b0c41 0x125c32f4d5787b2 0x1d543bb82c90bce))) (q (q (w 0x1d242e044978db2 0xe6c3a4c21d0d8e 0xb1c32f8055045a 0x1e0434687750592) (w 0xbac2f28de50eb6 0x18ec567863c9d9b 0x18da567c1df0912 0x227a767c55d0ab2)) (q (w 0x2c82768c9311306 0x198e33a853b0cc6 0x204a590cb2f1305 0x2d8a597c7c9037a) (w 0x2d8e190831f0656 0x26ee17b84cf1375 0x17da769c2bb1d15 0x335c24f4ed584aa))))) (q (q (q (q (w 0x23bc4c28cf099af 0x2332678c7c111c6 0x3b664758ed78b9e 0x2fe22e0c7470b81) (w 0x134437c47478dda 0x3b6e0a989a297f3 0x3b6c0d54edd92ee 0x135426886fa9db7)) (q (w 0x3b861c285ba9dbf 0x2fe2594c4651651 0x177c6f44bf989aa 0x3b9612682de9dc7) (w 0x9c76281fd0411 0x1b34739823f1ab6 0x9c1044ee78dae 0x3bae065819a9dd3))) (q (q (w 0x349a776c20d12d5 0xc22693c8ed1c56 0x1afc10446d18da2 0x3bbe26c87e48413) (w 0x2a8a778ca49058d 0x119426384d50f02 0x334452986e308be 0x58c4d14aa38616)) (q (w 0x3bd62a38a3a9de7 0x19e277bc8eb0bea 0x3b5c77b4ef9828a 0x3bee32b83030502) (w 0x1b5c37181c50619 0x3bf644a82eb058e 0x28ec70b89e51305 0x8fc16386d70dc6)))) (q (q (q (w 0x2254175885f11da 0x3c06244863a9dff 0xa0413c8efb1dfd 0x86c43d86570606) (w 0x38c011828e9df7 0x1b3436b82cb1a16 0x294c23286e31dbe 0x23bc4f289c90616)) (q (w 0x217c41988e51156 0x3c0e44a81c505d6 0x3c0c782c6111069 0x3c0e10d8ef70bfa) (w 0x3bf23a2c1ff0e89 0x217c78188ed047e 0x1e44664efd8436 0x6c40c84f038f32))) (q (q (w 0x1b8c24e830b0982 0x1f9436e86d70e42 0x29c0a389bb0596 0xbac2868dc711c2) (w 0x28ec606867707a6 0x23ac10d865711ce 0x184430b828313ca 0x20d42fe8809112a)) (q (w 0x202477e88e31dee 0x150c2bf85769def 0x81c6938e2b0c5e 0xa8415d8d5b11de) (w 0x1a244a586571dfe 0x3b0c3e086db0eae 0x8fc16386d70dc6 0x217c44a82eb11da)))))))) (q (q (q (q (q (q (q (w 0x289c3104eff906a 0x14345a98dab0666 0xd4c2af88ad0cee 0x16f41cd873b0df2) (w 0x197c2a185450806 0x17f42f285e70cba 0x1dd451d855f1dfe 0xb1c36d86d70eae)) (q (w 0x238c77b88ed047e 0x217c47288ab1dfa 0x202444a82eb0cae 0x3bec76b88eb0436) (w 0x1734474435390f6 0x3bee11985769def 0x260a77ec8e9144e 0x17f432e877f0dda))) (q (q (w 0x285c2a385bd0bea 0x22544f28a3b05d6 0x151c78282ce9dff 0x3bfe4758eff1476) (w 0x9c2a28d0b0e79 0x25fc73982c91a4e 0x22ac36686d70f02 0x8fc17586571066)) (q (w 0x1b8c4c14d2791da 0x23bc4f28d271e0b 0x17a2693c85f112a 0x342c2a1870f07be) (w 0x81c01380dd0aee 0x1e041458e730592 0x131c37186cd0dae 0x714278830b09a2)))) (q (q (q (w 0xf7e2c4823f05d6 0x17f45a985431d99 0x238c6918b5518c2 0x239c455858907be) (w 0x23ac32b88ad1066 0x3b9a1efc8ed047e 0x15434186c10d8a 0xf7e1ef8a3a9d9b)) (q (w 0x3b9e2e283830b6d 0x18f42638c5d11c2 0x22b4473858909e2 0x18f2783c2eb038a) (w 0x3c1c4718489144e 0xf7c15082a90f82 0x225451d855f1a4e 0x3bfc404885f11d6))) (q (q (w 0x349e03c879887bf 0x21ec1a98ed707bd 0xf7e0e0879886a7 0xc3277fc6491db1) (w 0xb2436b8f078dc6 0xbac32788e1028e 0x8fc4048ed907be 0x225443d8eff11da)) (q (w 0x6921a9c35310be 0x131c5298f098362 0xfe405388e30146 0x17ec28888e10bfa) (w 0x2cb43b585f50ff6 0x3c2e1758a3b0a8e 0x289c786cc5b0c79 0x233451d85d10a8e))))) (q (q (q (q (w 0x22b478582a113ca 0x9c7664f0b912a 0x356c16482c70116 0x1b8c36686d71ce6) (w 0x13c2766c23f0616 0x144447088e3098e 0x3b344f286770a2a 0xbac42f88331156)) (q (w 0x1e62787c55f112a 0x14444718f1183b2 0x28ec7878f138cee 0x22544758f0b11da) (w 0x25dc3e04f0b9dae 0x3bc0a881a49e1f 0x17ec3fd83f89e2b 0xd4c785887a9e2f))) (q (q (w 0x3c6677b88ea9e17 0x1676330859d093d 0x7343e08edd0fc9 0x6b40d5809f03a6) (w 0x3bfc7854edd8362 0x173c2e88ecc9e37 0x20cc45588cd1d9b 0x28ea78ec8ed05d6)) (q (w 0xbac47084c709e2 0x3c7c3278ed89e3f 0x1f044568acf11c6 0x3c7415089e50552) (w 0x268a78ec85f112a 0x39cc03082a91e1e 0x1b6c1038689046a 0x4cc04f82c91426)))) (q (q (q (w 0x6c40d681ab0196 0x3c6c476823f1e3a 0xbac1a98f0b0cea 0xd4e43d885f112a) (w 0x2e321f0c35907c1 0x238a5c6c777143a 0xaa41464f0b8a22 0x3c0e78188089e1f)) (q (w 0x23aa78dc0e30cf1 0x32f4330821b1d92 0x1b9436b8777058e 0x28ec4f2830b0dc6) (w 0x131c44a82eb1e3e 0x2eea65ec76b11c2 0x8dc65e88e31dfe 0x2eec78888949777))) (q (q (w 0x32f643d83531e06 0x1444764cedd0f31 0x21ec5dd8cbd11c6 0x2eee781889506a6) (w 0x6c478986750351 0x28ec70b89e51d9a 0x29413b8271119a 0x23b4131825d0142)) (q (w 0x217c41988ab1776 0x21ec44a82eb06a6 0xd64378425d9e06 0x12420780850042) (w 0x1484291865f0732 0x1dd40c181810336 0x1b5c35486b31352 0x4d426c82c90dba)))))) (q (q (q (q (q (w 0x9c441a404985e6 0xe664d6830e86a7 0x17da207c5fd14c9 0x1d4a419c9b3180a) (w 0x9fc0958127005e 0x128c2fb402f84f2 0x301630a88349777 0x182a65ec4c919c9)) (q (w 0x2a2c41a460b880a 0x23c446685cf11d6 0x3bfe26285229d9b 0x12e2766c25d1d99) (w 0x11fc29d4f138a1a 0x3c2c76e447f9872 0x25dc76d4edd83b2 0x329276dc1db1e2a))) (q (q (w 0x31f44754f0b8bfa 0x97447888cd0b9e 0x3c7e20e81969e3b 0x19ba790c4c91bf5) (w 0x2a6a791c6410c1a 0xe62792c6e30dae 0x1e6476ecedd078e 0x3b34260889513ca)) (q (w 0x3c7428888e3119a 0x315c76e4f279e06 0x163c41a87990c36 0x130445688e709fe) (w 0x37ec1e3879898af 0x3c9c2608c570fca 0x3c7428888cd11c6 0x21ec44a8f031d9a)))) (q (q (q (w 0x2a6a12ec25d11e2 0xef45bb4c578db2 0x113c32e89590b7a 0x289c70b863d0bfa) (w 0x192467e495991d2 0x3b360a18ef899fb 0x26ba76ec0dd1e35 0x13ec55f4ef9957e)) (q (w 0xc2278dc53d0a7e 0x182c2f44f1d9316 0x1d842a2860b8bca 0x1a0434386ef0ec3) (w 0x96e2a3825a8d03 0x151c2fa840f0aed 0x1bbe5788a9c8d0f 0x1d82259c4b30b75))) (q (q (w 0x3ae4404473d8e7a 0x2bc622785388ec3 0xbd2793c9c30a75 0x238426381470b3a) (w 0x19dc596864b11d6 0x1b943bb86e31366 0x21ec17581c50616 0x51c5c64f2991c6)) (q (w 0x8343434f2b898e 0x1a1e33a825d1476 0x263410d8a2b1475 0x1b9c4a58687046e) (w 0xbac0e2830b1e52 0x1a1e12e887b11c6 0x3b62794c21b1455 0x86c17a46878d0e))))) (q (q (q (q (w 0x1a1e34388ee9e5b 0xb2c330859911d5 0x1b9436b8777165a 0x2b640e88afb0dc6) (w 0x341c3e08edb0fca 0xbac47188e1098e 0x2daa56cc76b10f6 0x3cc63e08f2f8362)) (q (w 0x1a1c4048ad911dd 0x351c1a9829e95b3 0x3dc51d8353841a 0x21ec1758d070f82) (w 0x238c263825d11c6 0x202456c851511c2 0x1a1e47888ef0d0e 0x1cec2ca85610a89))) (q (q (w 0x252c5fc865d0c5e 0x1b9437384650eee 0xc2c5298cd11546 0x3cc45294aa3838a) (w 0x21ec17588e31a0e 0x75c6684ad984ba 0x23bc47187c1130a 0x2b6476d8eee97f3)) (q (w 0x3c546294ad991c6 0x6c40e8820d0fca 0x23842638a531476 0x97407b8ad90a2a) (w 0xbac4768aa31012 0x22ac472887b11c6 0x1a1c4768e2b17f2 0x23bc43d88f105d6)))) (q (q (q (w 0x51c7968a2a8d0f 0x2b662a38d8a9547 0x8346a388eb01f6 0x9744668a3b0b9e) (w 0x23bc15987c10542 0x351c51d4bf98d0e 0x39fa76dc25d01ee 0x3bbe0e282eb098e)) (q (w 0x3ec327854d1b15 0x28ec1068d470cee 0x23bc43d8eef11c2 0x3cb612e88e311da) (w 0x150c2db85bd1bc9 0x34dc1c28d8b0446 0x39a447580fb046e 0x28ec2e7820d1a8e))) (q (q (w 0x3bbc33a88e1119a 0x238c12e88ad1e5a 0x23bc476887b05d6 0x3bbc76d88089ddf) (w 0xacc3e08bf91c56 0x23c447786870542 0x51c4e88f2a8d0f 0x23ac2a386f497f3)) (q (w 0x28ec2e885cf144e 0x289e12e8687119a 0x2d7276dc59d0595 0xadc41a4eef86fa) (w 0x3cb60a98e189e57 0x26a44ac855f1475 0x3cac37286eb0eee 0x23c417588e3061a))))))) (q (q (q (q (q (q (w 0x256612e868710f6 0x3864563820d1475 0x22b44738f2b1c0a 0x28aa798c25d0d0e) (w 0x1a1c2e688e91dfa 0x289c2a688eb04ba 0x22544ac88091e62 0x3c5479681a492b3)) (q (w 0x1f943e082b901ee 0x7140e881d71012 0x22b434389590362 0x1a1e471889504ba) (w 0x25660a38f290595 0x33c2513c2b51069 0x289c4c28b8b077a 0xa84477825d0b86))) (q (q (w 0x25d41644a279db2 0x1b8c35686d71286 0x19b24bac147061a 0x170c32182e5180a) (w 0x18545dd88e099e3 0x21ec67889750496 0x2a2c12e8c7d0c86 0x26a46c488cc9777)) (q (w 0x33c6471830d0dd6 0xa642a582331509 0xb9433682771cd2 0x2a2c2608bbb19e2) (w 0x190c2e188350f32 0x20245138ed904ba 0x9f413c866c944f 0x190c2e188351777)))) (q (q (q (w 0x128c2098b8099e3 0x92c30a85f70536 0x33c66788ed89703 0x88c106854b1509) (w 0x2a2c70c8b81158e 0x190c63e88351c0a 0x97476c88ad11ce 0x1a1c44a8a2719e2)) (q (w 0x2e06795825c944f 0x13fc2278be70fc9 0x2a2c2c7863b0982 0x239c41a8c6b0c36) (w 0x2f9e12e887b115a 0x238a5e9cc1f17a5 0x289c5c08ed917ce 0x268a343c687112a))) (q (q (w 0x13046524a2781e2 0x18cc20486089703 0x3c4434346098c5e 0xa62343c89511c6) (w 0x39a25f3c27304f2 0x192441a824b1b0e 0x2b1c6374c6b8a8e 0x256411b8809053e)) (q (w 0x974106887b092e 0x125e37186d70dca 0x23824acc50d1849 0x25644768e2b092e) (w 0x97447788f118d6 0x1a1c51d8c691db2 0x225443d88f105d6 0x348c795863c892f))))) (q (q (q (q (w 0x22b44738a3b0b12 0x3b6412e84970d0e 0x3bda4accc7d092f 0x1ab44a180cb06a6) (w 0xd4e475825d10f6 0x37a42eb82770ce5 0xc3c17282a10532 0x270c37a820d061a)) (q (w 0x3bdc2a6820d183a 0x23ac1a986e30ec6 0x97445688e712b2 0x225447084970d0e) (w 0x173473888e886a7 0x256447583531012 0x286412e84970ec6 0x14447814353892e))) (q (q (w 0xd4e1a98687092f 0xd4c1ef8ec91011 0x298c78d4959912a 0xf7c4044c6b89ee) (w 0xd4c34389590a22 0x17fc3fb4353912a 0xaac18543df8fe6 0x25662e7889e8d0f)) (q (w 0xf6433d4cf19126 0x24dc26388fe9b13 0x3b262e7886a9bd3 0x18c277bc0791125) (w 0x19663b2830b0cb2 0x237a77ec3d90bcd 0x173439b4f0380f2 0x87c61b4f118e06)))) (q (q (q (w 0xa7a78dc675186f 0x4c004800f03ea 0x2372794ce3f040a 0x148c22b8f2b878e) (w 0xc1c16f4f2d8a42 0x3cce2e7892e9e63 0x53e33f86a5029d 0x234279ac5cd125d)) (q (w 0xc5c2174f3780f2 0xa9c1874f398626 0x39c4f18b449e77 0x3c0e78187aa93c7) (w 0x197a02ec05d0329 0xbdc3f14f3d898e 0x3d060538bee9e7f 0x173c49585471261))) (q (q (w 0x17c5164f438ba2 0x14543f3405f945e 0x366426c8f458fa6 0x3d1e12383069b33) (w 0x200477bcef70f21 0x3cde79b879c9e93 0x14825accb591c2d 0x115c3d44f4b88ae)) (q (w 0x3312796cf2d0a42 0x33127a6c7f51bfa 0x3d3426c89371ba6 0x1e43f14f2d9e5a) (w 0x1e43d34f4d8f0a 0x3d461ec8bd69e9f 0x23545a985d11225 0x155c1988559116e)))))) (q (q (q (q (q (w 0x3d4e33a8a00916f 0xb7a7aac07911b5 0x61e33a818b030e 0x149426383c7119d) (w 0xdc4247418b8a42 0x3d5e31d86390832 0x33de5388cf70f69 0x2ab65388aad0f71)) (q (w 0x1eba7acc5cf0f95 0x3d6e2128eb901b6 0x3d7630d82bb0c75 0x3d7e3c584c915c5) (w 0x3d86009800f02e5 0x13fc19c85c90ce1 0xa6c15a8f289ec7 0x3d9e48d8b9e9ecb))) (q (q (w 0x19d471e8b7d0b65 0x1ea4155878c9ed3 0x3db61c285b69ed7 0x3c7b7c1f50531) (w 0x14144eb4f718012 0x3dce33a8335066e 0x3dd63d584c70f35 0x206a7bbc3a507a1)) (q (w 0x2df41714dd99bb2 0x3d841714f798ee2 0x1bea7bdc67516fa 0x3d927bec4d709a6) (w 0xef45c54f7f9c7e 0x115c1558c2a9f03 0x3e0e2c488f89857 0x3e1646781410fc5)))) (q (q (q (w 0x3e1e2aa85510c59 0x18f27c4c0790f39 0x39c4304f8b8b12 0xe5c5df4f8d91c2) (w 0x15d25dfc65b0cbe 0x39627c7c3210636 0x39660e2830f139a 0x95472781fb1e2d)) (q (w 0x19d463d4f918cea 0x3c71f8e7898f7 0x3dee3b88f7a9f27 0x3aee00480131d75) (w 0x5ea7cac2770ee1 0x3dc27cbc005000e 0xbfc0c84f718ee2 0x7e47b74f99817e))) (q (q (w 0x3e6e0af815b1edf 0x3d92076c69b01d9 0x150c6c9469b84aa 0x201c28a88ce9ecb) (w 0x19fc352814c9f3b 0x19d455d414d8126 0x1ff428a88608cff 0x7440ec87848d4b)) (q (w 0x3e7e07b81a49577 0x18ea7d0c0f10df9 0x18ca7d1c2bb0c22 0x19fa7d2c2ab08ae) (w 0xbe47454fa79c7a 0xbe441a4fa98fc6 0x2df40078fa69f57 0xaac46e4fa78a2a))))) (q (q (q (q (w 0xaac7124fad90ba 0x4c3944b019602 0x1a427d7c00f0012 0x7443f14fb185fe) (w 0x8fc1ec85e89f67 0x24c426388fa9f6b 0x3ee63088e169f6f 0x1a0a7ddc77f0cbd)) (q (w 0x28427dec1490296 0x184431c4fbf846e 0x3f0e1e984bc9f83 0x22726c9c2071b25) (w 0xf6a7e2c8930ba2 0x131464d8b1b067e 0xf6424e84a10986 0xf6e2e48b76867f))) (q (q (w 0x3c5a64dc5cf1211 0x1e127e3c7710026 0x3c5a0e1c1b90386 0x19d47e34fc98ee2) (w 0x17d27e3c5150a2e 0x3f2e33a82730502 0x5a7e3ce3d1f8d 0x1dc47434fcd80f2)) (q (w 0x3dec28988349d0f 0x3a1e33a8e869f9f 0x3dc610280131ee1 0x70e0e18d170f0d) (w 0x206a68bc1b9161d 0x237c7e8c7ab00f2 0x3e267c4880c9fa7 0x19d433f8e0b16f9)))) (q (q (q (w 0x6d43f44e0b9c7a 0x3d7e0dc8f5e9fab 0x5ce16f8f5302e5 0x1ee27ebcf570cdd) (w 0x1eba7ecc1c5037e 0x3f227edc1c503ae 0x20e27e4c0131c7a 0x3f76009800f0012)) (q (w 0x3f7e3df846911b9 0x222a7eec8f71fb9 0x11a43c14fe188d2 0x148c7ef83c70f52) (w 0xadc66c4fe38a42 0x3aee3d08eba9fcb 0x24da7f3c5fd1df9 0x1eda7f4c7d108d2))) (q (q (w 0x32645734fe19fc2 0x13643fa4feb8f7e 0x1f8c26c88de9fdb 0x14842638dd29fdf) (w 0x131c7f44ff18a4a 0x3fb449b4ff39fc6 0x3fce7f98ff09fdb 0x3fd614d8b7b0221)) (q (w 0x2e7a7fbc4590f91 0x38ac32f4b9f9d0e 0x250a743c8f111de 0x21e446784c715c6) (w 0x9463b8825095c7 0x3fe666689db1285 0x210445c877b124d 0x62a3bdc8f91256)))))))))) (q (q (q (q (q (q (w 0x3fcc7ba89011b3e 0x3f7c571418b9fc6 0x51c4804ae391be 0x3141424ff3911a) (w 0x3ff61d285029ff7 0x3ffe46d83c70f4d 0x3c10280091c81 0x368e6d1887c9c83)) (q (w 0x188e51e8e2f0c45 0x21f251ec5fd0ce5 0x3c45754e2f826e 0x38c42f8844695d7) (w 0x105c04d500181fe 0x3fc71884470256 0x237403c87a8882f 0x2c3c4a187e6a007))) (q (q (w 0x3ebe3f68faea00b 0xfbc0b48a3f15c9 0x2eac47f50078c96 0x4026395818a9757) (w 0x354a76ac64d1da9 0xa1c7ad4d5381f2 0x3ec617e8fb09eb7 0x389a6e8c3311ba1)) (q (w 0x193464b4e278022 0x30863258c20992f 0x3662805c1db1e29 0x14545654d998cae) (w 0x321619a8c849597 0x37c270fc2b71c3d 0xcc45614df1864e 0x38de3268e369587)))) (q (q (q (w 0x1d125dec5531779 0x6e402447458aa6 0x151c32485f28093 0x389e00a8e26a01b) (w 0x37c2642c3291909 0x192c5724df18662 0xdae1b58ac295cb 0x2cda561c2eb1641)) (q (w 0xcbc6e64b2183a2 0x41c08081f6966f 0x104c1998c429b9b 0x22aa1fdc38b07f6) (w 0x310e18988c1199e 0xb1a807c1411a31 0x1d542cd5011845a 0x139c5c1459b943a))) (q (q (w 0x405618f85f2a027 0x21ea5d3c133174d 0x5043fb50178696 0x21f426787daa033) (w 0x13dc78f853aa037 0x40760dd87849e3f 0x2c3a589cb130f5d 0x6cc80e501f8366)) (q (w 0x120461c41b39626 0xd0447c501d8a76 0x22aa810c42d199a 0x7d46c54f399e72) (w 0x814004800f0026 0x1f2a812ce3d2047 0x23e2813c8eb08ba 0x14f2814c7ef0282))))) (q (q (q (q (w 0x404c4eb502b89ce 0x404e320855d066e 0x21ee43d845710fd 0x235a816c0790f55) (w 0x3302817c7a300f2 0x11743e44cc18006 0x284088503191d2 0x24c42e6892a8143)) (q (w 0x24b42e68926a067 0x40de3bb8d00a06b 0x40e648385d111a1 0x1e8a81dc5d111bd) (w 0x40fe03c903d8ba2 0x203281dd03b1255 0x70e0e1879d1faa 0x23c27eac64f0b65))) (q (q (w 0x221a820c90f08ae 0x17343f84e979d2e 0x173447d50438fde 0xcac5b0504591f2) (w 0x1e43d14b618636 0x412603c87a4a08f 0x1fa2825c4c711f1 0x2e3c6724d9d9b3a)) (q (w 0x2e3e36b89b30592 0xb22826c079102d 0x4146179904f826a 0xce2710c4cf1c41) (w 0x193c27184e51ba2 0x1f4c0e3878689c7 0xb1a0d9c1b31626 0x1c43424b138436)))) (q (q (q (w 0x3fac40340719efa 0x21ee43d888a9efb 0x21e47f5c0790f1d 0x3abc747880aa0a7) (w 0x415e8018818a0ab 0x399a82cd0491029 0x27c6fa505b84a6 0x417614d8111002a)) (q (w 0x2d86193831f16c1 0x281282fc2571ccd 0x3f6c4004a05820a 0x7543c84fdb9fb2) (w 0x418607f8de283ab 0x2d8c0fd8e371edd 0x309c79e50638c9a 0x2a46294c27898e))) (q (q (w 0x132438a5065853e 0xb7c12981f6a0cf 0x3fc513506985c2 0x3e8607b8fa0944f) (w 0x41ae0b181550e51 0x1ee2836c2b30f99 0x72c3dc506f83aa 0x54c0d687dd01ee)) (q (w 0x111c1a941cb8362 0x281a838c44f08ae 0x1eca503c16518de 0x1eca637c09f144e) (w 0x367a839c09f1f42 0x3fc3d78fe11286 0x88c77050758196 0x41de1f385f69dc3)))))) (q (q (q (q (w 0xb8a830d0610f65 0xb0283cc22104a6 0x41847b78201022e 0x201a83dc42516c2) (w 0x12e283ec893038a 0x714409507f89e6 0xbf48345081913a 0x75c3d650838c8e)) (q (w 0x3cbc0e5815303a2 0x3cbe32185ba8397 0x1d4e0958753024d 0x1bf2842c09f0359) (w 0x2b42843c827038a 0xfd46924ad18c9a 0x4841604d2584ae 0x417c65980ab04f6))) (q (q (w 0x2ae082825707e6 0x4860b181670e65 0x410a12bc5cd113d 0xd0446d505f8992) (w 0xcbc2088e0ea113 0x3d1c1704e0f87fa 0x19441128a8505c6 0x95e12b889c9e8f)) (q (w 0x23e4845c5d1119d 0x3e4c4d88930a11b 0x24927c9c5cd122e 0x95c7c98e959d2a) (w 0x152c7a390352086 0x173448b800e9e8f 0x3d1c10f8e4d1d7a 0x39368468b11180e)))) (q (w 0xb8c2dd831d03f1 0x3d1e32890790442 0x333c2f185691249 0x1cb44ef87810b36) (w 0x17fc1ec85210e56 0x3c648199035098e 0x1f27 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302295687),(7,15302295691),(9,15302295699),(11,80273610948624),(22,13423009929),(23,6973684503214724161686),(36,2535548817783202240660741470543901),(46,66497856824778177679360139),(47,16308748318),(56,136129065544266653944101787685919234596870),(63,23576488605835282576654342),(70,14564114486),(75,534854176828936409132123234440),(77,116560246309013),(80,7896012694752607789190),(85,74962366933644158732288147),(86,69289822828910869351608530264234631194),(87,139104932315166),(89,1139548161054695612),(118,118477903405421912725274630),(144,9150427321111833264248),(166,1683603422718953213516427619811334),(167,1825580289944514897476308764278790),(184,878304192523108507),(185,5071154588063832872629420101435538),(186,981886983952629915),(187,64080595611984007657504902),(195,8228243255208392794269),(196,66800604784014498437742731),(197,106394770402113081544810528),(199,66498447071048940483936394),(211,8191075032089131925643),(217,86871888822305),(225,123155906789409),(229,67102135213100459124072481),(234,53330609184793),(245,80273610948643),(250,873790146729820294),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(255,14647165183078376472610),(256,873797843311214726),(258,1597620),(260,1751956332824813574),(265,128106460790951),(267,113652309244507546731610184),(270,1342130966025822218),(275,128655344099466),(290,11289668611578937106450),(296,9335174031210213818548),(299,15705358400),(300,1099011912359174291),(301,9335174031210683621558),(302,117660227911766),(303,1089971177462849682),(304,1089973376486105234),(305,1089973376620322962),(309,114859759342597481028821024),(311,126034796609696959604080660),(329,75264155684704996470218931),(359,9187577560622870315190),(378,4611978784841578840090),(401,1126033512673779925),(402,14794739153262386675778),(415,2121229753846818468416880760213483324064971360622711226374),(418,12027736546106405347334),(421,9150422813659485626426),(423,117661167575174),(424,126457260597382),(425,14362820694),(432,127243279833567804797796360),(435,70428415494743934782554306),(437,1135044011537080521),(448,12175328513094859710474),(451,128657491853515),(452,119860459298954),(453,75566497802060347382907018),(460,3579082725450198745120),(465,1126029114627170474),(493,1139547610426245325),(495,9298248970029465772060),(496,2312442309725920209139147519655954),(497,12470512453668838203410),(507,1089990970954121427),(508,981902380739747986),(509,5071201634622283518270374233129098),(510,1089990970819895442),(511,1089990970954113170),(519,1693488165703065656),(523,549710667369896746673241292953),(525,1135043461982863577),(538,119861331779735),(568,8412692696941886718105),(575,75264044999740254395580576),(578,12765628834750780792858),(579,123707608785053),(587,123710025154646),(595,102265185230906),(601,75566534713562893378732187),(623,2028478672963555933725056765018140),(625,623997648418435183008615719106),(629,1139544312226996437),(630,8412710713539151020189),(632,616563959642325039907743432736),(639,9335079443521531822237),(643,1135030266232520860),(644,1126033512673812693),(655,129205234262170),(674,194620672491619),(676,15705358563),(677,16242229475),(678,16242262243),(700,1040455769877454919),(704,2454431560583041301546289728946210),(705,8744815164959368052930),(707,1621353597059530792),(710,9150548930945954291766),(712,136355080093896),(717,1032479775976032704315389599826),(718,7708172341677700124820318760296474),(721,13356465085861937627178),(725,75567051303474946289451189),(726,138004951490731),(732,12483543098),(736,1819514179955556396),(741,138554371817693),(745,213862125977678),(758,626471110829865676385589756092),(768,13872496542212319518776),(771,13724918087124272185396),(772,931043344219167655751412285492),(773,921139219441970303187357696050),(775,9224493566767822184658),(784,1135043461982863572),(785,74962440810696296556298390),(786,1135041812513849533),(787,76171551124784806201032882),(812,8357145076113027251948350610014240),(817,75869135098843875815719068),(821,76473782584179418134610125),(828,14351864145614343323654),(829,13651153631026661179442),(830,14499438098204019736582),(831,8670987650769452613770),(832,4125806661722910743014263376384913609589063714),(833,14942159955973048975366),(834,15089733908562725388294),(835,11806461178467179749408),(836,3449143),(837,1932097572630560800),(838,3547451),(839,1445753894462185570),(840,12483723322),(841,3481873),(843,3219733),(844,3318037),(845,8966144543354501931158),(847,3449113),(848,3514649),(849,3547417),(850,1004402778501988382),(851,3416349),(852,3514653),(853,3547421),(854,3383583),(857,3514655),(858,3547423),(859,14499591248083033849922),(860,128452205653182433972502536),(861,2028448957264014187371642338213922),(862,12550717579),(863,3186983),(867,3350827),(869,222108463185998),(870,3383607),(872,209461327659064),(874,3547447),(875,3383611),(876,3416379),(879,14020088512500852293692),(880,80273610948675),(886,3547457),(887,129757875871910),(888,2028448957264014187361744988487686),(889,963220717485135060304172531784),(890,127558852821175),(891,3285347),(892,14942313105852063088706),(893,15052993570294320398402),(894,711649014735487006),(896,9039931532844889342146),(897,1035908187906162790),(898,1089951383434608754),(899,3187019),(900,2711851),(901,3187027),(904,188570606698528),(906,284755528881373903497283764246),(907,3514711),(909,2842945),(910,2842911),(912,3514715),(915,1121523864993988761),(916,702641815480746012),(920,1589839395187032124),(921,1116972981198831736),(923,1053922586415644778),(924,26296350451642499535708185),(926,8276139231400080858977336694308914),(929,3383659),(930,32947139636544433371283490),(931,15975317252734481530905),(932,4021867631413578522634),(933,1130522268155568263),(934,122408203798455938494070850),(935,69823509818040105039192202),(936,11585118278274758623261),(937,6789122479188201341062),(938,3416435),(939,3449203),(944,7896026205551489368087),(945,16980533470),(948,36574286124867380446691360),(949,16309248159),(952,15302295731),(953,11806208973589243494429),(955,3416445),(956,1950089428668399638),(957,343044839668672447613547360238777735430176),(960,3383667),(965,86441553801710807428620317),(985,684627416971264024),(1003,76473708711639127818870984),(1021,1126033512673747122),(1039,819735405792378934),(1041,837749804301860922),(1043,80273610948672),(1044,1135035764461666505),(1045,9224218816401005338781),(1046,66497229585940075653529739),(1048,80273610948686),(1049,1022614039316555601932517597210),(1050,14362771542),(1052,981864992377716826),(1054,1008886590141939808),(1055,1126021967399051459),(1057,37782916774058281436413978),(1059,1008923974476701785),(1061,1121529913381945557),(1063,16617114724944771795730637837180223498),(1065,16912908412),(1074,1094504467595583690),(1085,9150593984536695742522),(1115,1876182),(1180,1026942225639678146),(1181,2629919),(1182,1445673074652561430),(1183,9150621011629736509529),(1184,11437373169657520209951),(1185,10551947470165694996502),(1186,5801383230797183359292692140400662),(1187,238048629948448),(1188,1126002723125698587),(1189,3449209),(1190,3088705),(1191,4464634540573453647904),(1192,1094503917638443206),(1193,1094495120471548102),(1194,29319698112917294823981078),(1195,36574286124865180886564896),(1196,15704121408),(1197,26599578080260235488083990),(1198,3088695),(1199,2892091),(1200,207262304370720),(1201,29319845736440270149992480),(1202,137454793089219),(1203,100615380738099),(1204,309521584070549424160954171448),(1205,15772115110),(1206,101167351931015),(1207,86441553801713007995387935),(1208,792347517355601883927392223264),(1209,1058439931279917086),(1210,455617246170867498827846516767),(1211,999887088878035079),(1212,15033679905),(1213,871575682010008341325995057232),(1214,8965991420966902775942),(1215,11437526296992653131814),(1216,136355079839911),(1217,1441220604597854264),(1218,1117015867252736089),(1219,12617969311018801094687),(1220,2629947),(1221,1445688469694595114),(1222,309514328670813196232205615135),(1223,995363693812990016),(1224,139103993397456),(1225,1121523315238174873),(1226,1139548160450642122),(1227,309521584070576447957808676896),(1228,1715924790516776992),(1229,136905573990601),(1230,1139513522008596634),(1231,999917325514956953),(1232,1026942225236975816),(1233,963850593868234838),(1234,8302003194510626160776),(1235,13688047119174080364604),(1236,3514721),(1237,2892097),(1238,1445708812874547232),(1239,1013431976446206112),(1240,37783396492986988710068253),(1241,3383643),(1242,2892123),(1243,2842939),(1244,2580767),(1245,37783211917454912755327005),(1246,3579082725450198777888),(1247,1134987379708313724),(1248,6862904954082770862138),(1249,9335079445721964413122),(1250,1589806406549372957),(1251,36574286156372784414244886),(1252,36574286084320138514333728),(1253,238048629981216),(1254,2629943),(1255,2398328961400494620694),(1256,1414228693312036890),(1257,2810167),(1258,1292563883072208918),(1259,139105000005852),(1260,3449175),(1261,2810143),(1262,26599578080272879938953242),(1263,3383639),(1264,3088727),(1265,26296202859679909463449626),(1266,1117010367546572857),(1267,127005875388566),(1268,9335079443522806939842),(1269,9150593984536427307062),(1270,2892119),(1271,1121530462063755417),(1272,1117015865104793657),(1273,999901932352168075),(1274,14315123807345938333762),(1275,139105000005820),(1276,1139547611231617208),(1277,16779059415),(1278,16980361403),(1279,1126033512875180210),(1280,1126003273486450827),(1281,8264983612170240573536),(1282,8191340775807120760979),(1283,4503237214734392859451553603436630),(1284,842260551895662682),(1285,999901932284985483),(1286,122060220686486),(1287,129758144315579),(1288,18136064262251954405949466),(1289,18136064257745605194104854),(1290,5829855740962542395422),(1291,1094504467595583658),(1292,16980361435),(1293,8302030243598127038518),(1294,3416411),(1295,27506309415048039130251290),(1296,8302030243596516425758),(1297,1135044010932404326),(1298,12765664863547799822362),(1299,6752197464743073595478),(1300,127558852591799),(1301,15503646890),(1302,15436333086),(1303,15704768542),(1304,1134992872366907451),(1305,8929061886975671803965),(1306,9298212941231439749181),(1307,15503745190),(1308,136904835317790),(1309,15436791894),(1310,1139540462862303349),(1311,137455262802130),(1312,8486340030308973068315),(1313,16711983288),(1314,842274297670262931),(1315,1135030266030686301),(1316,3039547),(1317,3039553),(1318,8191070527389791625366),(1319,968361341596418201),(1320,1715907196183052320),(1321,37783211921949166198521888),(1322,3039543),(1323,8191075032089131925651),(1324,138554371817676),(1325,1126002723596443802),(1326,37783396497499936803749944),(1327,1855518784631537696),(1328,19647258443769736931311642),(1329,1026944424327389378),(1330,1693481561117065272),(1331,13872496542762679066649),(1332,9298275992726473170974),(1333,1117021357562339383),(1334,4464580488031405129753),(1335,128655344058506),(1336,1116976274834137143),(1337,1445688469694529562),(1338,19647258443769736394440730),(1339,6863008486290155315225),(1340,999917325447807123),(1341,3121467),(1342,1126029114626760843),(1343,1441275032503779360),(1344,1441218405574565920),(1345,1589837195895308344),(1346,139103993348266),(1347,352295),(1348,1139548159443116093),(1349,139103993299125),(1350,711635265403674654),(1351,136352528539703),(1352,13651108582383788974135),(1353,1121520017039089872),(1354,309519768837001462063827255318),(1355,1139548160517701813),(1356,128655344058523),(1357,11585073225236054728730),(1358,129757875929289),(1359,12214255647),(1360,1126021967331745946),(1361,571983611118188938019704406047),(1362,2028463815567242959403672777801746),(1363,1135040155125456974),(1364,1693481561116835896),(1365,1396207697464320022),(1366,136349642858551),(1367,8412728729038447247554),(1368,702630265642000443),(1369,999917328870465671),(1370,8412710712439907877058),(1371,9150648036531136757960),(1372,8412728726839155589314),(1373,85768417058849),(1374,8302034753246813479069),(1375,9187505493132019597506),(1376,1094498968963571890),(1377,4612172457769041354808),(1378,13872496542762007986201),(1379,15771943051),(1380,9298280542513307254996),(1381,120407261962379),(1382,1094477526070509718),(1383,9187491965288492294297),(1384,1094477526070542490),(1385,76170628670473784838586524),(1386,1139548160517701693),(1387,1139548160517677269),(1388,8966176092743229816966),(1389,3579082729848245288992),(1390,1139544861244612796),(1391,170978420654112),(1392,1292581477406097430),(1393,41875712444604633398020031884451635222),(1394,8966144560948835467414),(1395,10551929440923711389721),(1396,1094498968359362743),(1397,828762948898070675),(1398,27808651491856696322809878),(1399,2028466290842674116885172300431366),(1400,1013431976714698841),(1401,1292566082363932698),(1402,999887088878067851),(1403,9187491980683735875734),(1404,75566497802060897743159500),(1405,11806479192865420607517),(1406,819690869933482009),(1407,9224358428539813773471),(1408,1116992775226138681),(1409,29319698144468883111936022),(1410,8412728726838417309849),(1411,1094503917571219669),(1412,104576031414278396255133725),(1413,9298212983021070164176),(1414,1126034609567867050),(1415,10551803340134145040406),(1416,16309272763),(1417,1414224295265525810),(1418,716156463526002742),(1419,1562802403186245664),(1420,29319845736440270149648410),(1421,262466865186225991416331452422),(1422,9335174031210079281335),(1423,999901932352168093),(1424,4612122915974116999197),(1425,1396214294534086678),(1426,16926990841650492131721238),(1427,8966176086144348250251),(1428,12987052816778052313120),(1429,8966176093294126874824),(1430,16309379294),(1431,8486213926217247629345),(1432,309517654397557380915957006361),(1433,75264118786712700272050370),(1434,1589839395724034140),(1435,15034130641),(1436,122056462254113),(1437,69521425955105635693035714),(1438,1121530462130856089),(1439,1022417731398590602),(1440,118208171557014),(1441,1562802403186180128),(1442,10551929453568162258970),(1443,2515308503280075497729613917339700),(1444,10588976081698453446681),(1445,950360688727310483),(1446,1126029114626883659),(1447,8523413676186859257991),(1448,9224493566767821938869),(1449,8560329705974331408578),(1450,136905574113496),(1451,1139547611231781084),(1452,114857140382371156335493180),(1453,9224493566766748197045),(1454,12765561280205473407007),(1455,284755528881373903497284157510),(1456,9150593988936689279159),(1457,1135044561695826115),(1458,4908912643605202259445476209877192),(1459,1589803657770450970),(1460,8191178618729053544595),(1461,999899733328912537),(1462,1697892797673570336),(1463,1139544312227045589),(1464,1126029664987136075),(1465,9224462010781151740043),(1466,12765556771658379354138),(1467,136905037242576),(1468,36574286084320138514137113),(1469,101167352135815),(1470,15302295723),(1471,262473513392650549699564290058),(1472,139104597401693),(1473,75566866831521262576779476),(1474,1040432681274515591),(1475,262474119589653374185372729350),(1476,118208238706823),(1477,71334297747781722267123744),(1478,8458383848191200402402953375744026),(1479,68626466488985379665682959290887020570),(1480,127558852591655),(1481,127000640020519),(1482,981886983818403975),(1483,1094475876803010707),(1484,75264635322574957228515506),(1485,76171514168239667063529680),(1486,1121529913382019285),(1487,9298276031216494215282),(1488,37783396492986989851140125),(1489,309521584070549423607439925273),(1490,1292583676697788442),(1491,1860071864429928530),(1492,1558296054712623130),(1493,63145348291007673556275872826944610333),(1494,1292568831210225696),(1495,1540340479806816278),(1496,9335178535359059812509),(1497,12618009843415447429145),(1498,1878064824006230098),(1499,12617969311018800898073),(1500,6957492967278382196123699555794976),(1501,1139548160517415093),(1502,32947139672586426409041964),(1503,63140865388218089759925032312006836290),(1504,114852565094406981989965883),(1505,999899733328912519),(1506,7626953570371634206016490371997718),(1507,10551929440373620023313),(1508,1855549571292463129),(1509,1292599617871151129),(1510,123709487833241),(1511,309521584107429388863228280864),(1512,601707171482019217629267410998),(1513,5132066195198731090558293689041090),(1514,114857140314784724117061689),(1515,12765709898993713274909),(1516,626473226450018471840713294012),(1517,76473782579687914410311892),(1518,1126003273486254131),(1519,3039579),(1520,15839395945),(1521,1121529913046163637),(1522,9224435015574619922637),(1523,103916131229862),(1524,12986944727638820380743),(1525,37783175050993312446734415),(1526,16778977439),(1527,981904030141407378),(1528,972895731106177177),(1529,1666456664415027250),(1530,118208238706841),(1531,9335178535360133505181),(1532,69292378575947752997978706248991203359),(1533,11806461196059701379097),(1534,73148203422957272563351750),(1535,127008761258182),(1536,127008761372873),(1537,126456052400262),(1538,1139545412208345174),(1539,15772401851),(1540,1094503917571203273),(1541,15839338695),(1542,623996742166823858302160109778),(1543,1139547609687875765),(1544,1139544311555875029),(1545,1044962121573015718),(1546,1139544311555596466),(1547,846853145309220565352855535686),(1548,1585320401054588960),(1549,15772377247),(1550,127008761258150),(1551,129207784661197),(1552,16309248215),(1553,15772377303),(1554,15772401883),(1555,37783211944481459865616416),(1556,37783211944479808718897181),(1557,299610809352780439751368302624),(1558,73450951463264434129682626),(1559,8523395679932774531207),(1560,75566792792319196128297106),(1561,9335110969269685993673),(1562,139103993274569),(1563,1126003273486278795),(1564,68917073752787110040453280),(1565,6369280803736230665563365718851643),(1566,118208238706838),(1567,8412728728488422949024),(1568,73148535482366097423524041),(1569,12618662935181008764995),(1570,5071201634622283522776726666641612),(1571,9335142501614104477897),(1572,1094477526137757862),(1573,8523395679932774604935),(1574,37782916796570231252451357),(1575,120407261962397),(1576,1139548161054572749),(1577,8929061901822569136274),(1578,8929264565456209174663),(1579,15385102504420222361626),(1580,9187505488733838868674),(1581,8560329705974532849858),(1582,9187505488733100589209),(1583,76171514204268464082493656),(1584,1135044011537137865),(1585,1058472368484212870),(1586,134704335896755),(1587,11806479192865622130720),(1588,1441220604597854240),(1589,616563056637872164558351892637),(1590,9335178535359059812533),(1591,55314075418151553732362264),(1592,75566792796825545340256426),(1593,3579060207452397232153),(1594,1121524412534538294),(1595,1121529912375042229),(1596,1121515068766740661),(1597,8228090130622240235674),(1598,16980467934),(1599,76473229105300411766177986),(1600,37782510945687009954848800),(1601,87971600752663),(1602,1058473470882119885),(1603,1860037229746470986),(1604,1126003273486385299),(1605,626472924476854024459007885506),(1606,616563959642325039907743424544),(1607,10551785325185745502233),(1608,1932097572362125344),(1609,9224466514930870706330),(1610,137453517856979),(1611,1121529911972421813),(1612,837756402579128347),(1613,128657893621839),(1614,9224218816399394660499),(1615,1121523865061097589),(1616,12215107638),(1617,5132063721132041249219137427275970),(1618,139104597401820),(1619,9335169523212271427798),(1620,111832427540413526741770338),(1621,13651153631026661310546),(1622,8265136760399987286172),(1623,93696068076206599713513494),(1624,297140974714950986839901093940),(1625,8966117537701804040339),(1626,9335110972568355045570),(1627,194068164837408),(1628,1392679),(1629,13423141001),(1630,12765583798204147130397),(1631,1282437145588709876344517400990511179273355296),(1632,1338782651207984607975840436797446),(1633,1666430276136091730),(1634,12987052816778589241376),(1635,1089990971155439762),(1636,3039575),(1637,9335178537559559733453),(1638,12618090910408166268950),(1639,12618090910408166268998),(1640,309521584070535900715876286496),(1641,619043469044415206315850285190),(1642,8191178615430451536019),(1643,27808651491857247890653210),(1644,1139547609419415733),(1645,9335178538107838890165),(1646,8080547694432385982598),(1647,1139547610493157557),(1648,70126110248358183530201282),(1649,136904701657286),(1650,12765561280206010277917),(1651,116009685147786),(1652,118208171556999),(1653,15704965174),(1654,37782510941183410327478304),(1655,3579064711051689263136),(1656,1916992),(1657,6715331001493094449206),(1658,563003285641371677),(1659,1116992773347090489),(1660,1126029112009703578),(1661,37782510941179012280967200),(1662,1094503917571096746),(1663,9297978754048064987190),(1664,14020088505352482938909),(1665,37782916774043986845720608),(1666,9224430485583491711115),(1667,4464548965583463874585),(1668,9335178535359059763379),(1669,123615100291544634567647238),(1670,8412728729037172129949),(1671,9335178535359059763357),(1672,1126002723327918234),(1673,128658296979510),(1674,15436529718),(1675,10551974491763392094230),(1676,29319808829438021958082586),(1677,309519770017737215563648335942),(1678,12654903332112488210463),(1679,14020088509751536091179),(1680,1139540462862303419),(1681,75264303285685782591512770),(1682,1094498968963309715),(1683,117653516181535),(1684,1103514961828012178),(1685,67103352950434546278785162),(1686,571996609764109550677930729494),(1687,5071174398127919812001342900322442),(1688,2398346977998295793690),(1689,138551150141596),(1690,9261233907786281304210),(1691,873796744135131270),(1692,75566829861463123251609746),(1693,8486502191235264069766),(1694,69521425968616430548181126),(1695,118209782366343),(1696,73450582456316567458594962),(1697,8929061901821495361671),(1698,1053944579668131975),(1699,127005942538390),(1700,106662426919046),(1701,2398324448454615703574),(1702,8043465016613079097377),(1703,1441187618846122001),(1704,8191322730618527391891),(1705,968361341193633816),(1706,626473226745148367570164220060),(1707,111829918476942290041921591),(1708,12987070831177165439005),(1709,11437499272096421175334),(1710,1049460773398061206),(1711,1445686270402904102),(1712,986391685037899935),(1713,8191349782456485200019),(1714,8191178614880360022102),(1715,963870386017198219),(1716,75264044968212307621019794),(1717,7158165463547197513866),(1718,1089992620221554834),(1719,136904701657254),(1720,136905037054153),(1721,37783211921949165929889821),(1722,3039585),(1723,284755528881373903497283764250),(1724,56826413423925238221193362),(1725,9224218816400468467851),(1726,12282314887),(1727,12080889886),(1728,1474624),(1729,102816418193472),(1730,100617260572807),(1731,76171551124784806201073842),(1732,111830250545370408986271794),(1733,1040455773099180166),(1734,1094503917571063974),(1735,1094503917638443174),(1736,1126002723596443818),(1737,127008760193063),(1738,995415378779332754),(1739,963853889651286094),(1740,8227950487142316875806),(1741,123705729687702),(1742,9150593952648576835612),(1743,9150566928848098377817),(1744,309521584070553915114385768480),(1745,8265123232005697019962),(1746,309521584070576447957808644128),(1747,118208171557011),(1748,67103315912809767085621382),(1749,9224435015574619898060),(1750,1058470171877269642),(1751,118209782210714),(1752,1135026963334570077),(1753,136347495702609),(1754,1135040155125456912),(1755,623989790068521253647527706780),(1756,122058341400731),(1757,15503540359),(1758,720663361889706131),(1759,1126029114627145915),(1760,129205166858375),(1761,1135028616763613340),(1762,995413179554291858),(1763,1013432525933666450),(1764,9261310487122358526118),(1765,619040750105163338754219933890),(1766,7158160953350030549130),(1767,101167352135851),(1768,1135035764461805769),(1769,138546787393617),(1770,9335174027362191507637),(1771,68917073752787110309036226),(1772,9298140884736309698590),(1773,1094503917571219657),(1774,4464634531228745654297),(1775,1103483076057931942),(1776,8043744303020015943879),(1777,67102135172563114608607318),(1778,37783212025555599678210098),(1779,8929233021562488823895),(1780,9298276025712023183453),(1781,14026875014),(1782,123707340349593),(1783,76473782453557432929198228),(1784,1013431975439237273),(1785,34760233285634986286137366),(1786,75565021909394467344015494),(1787,65288783476248604570755208),(1788,76473598022154291630325941),(1789,3579082725450198769693),(1790,85768417189916),(1791,76473782525632620898189468),(1792,74961998034774437586477204),(1793,1008925627905581208),(1794,1026921882392453267),(1795,119860794843274),(1796,9224430508676457644236),(1797,1058468522609770634),(1798,137454725931226),(1799,4908912643605202254939673397969030),(1800,1094475325906346131),(1801,702614872478982169),(1802,12802603403636021887036),(1803,136905574113464),(1804,7158165463546727645322),(1805,1121523863249158325),(1806,66497856869815823421874316),(1807,1121523862846480534),(1808,114852565094406981922807837),(1809,125357346160774),(1810,16644472952),(1811,107214665932886),(1812,846824135148410040490903928854),(1813,9298249001915302977622),(1814,1058466870858842176),(1815,8043618117555973234715),(1816,968375087236792473),(1817,129207717519547),(1818,1094478076094898346),(1819,76171477315281164759933111),(1820,68917073748281861346967709),(1821,1135043461781028981),(1822,1859764),(1823,125356876423347),(1824,15302295719),(1825,9150566931049000927325),(1826,8929206002164486258781),(1827,9150404784419448447030),(1828,619035913590084008211354206364),(1829,103367400738063698075312153),(1830,4665503920110683981874183933992992),(1831,1094477526137757831),(1832,1026923531727200406),(1833,8412557571909225865351),(1834,1139544861982556347),(1835,1062978719843836074),(1836,29319661151888348744564767),(1837,1126002723126591549),(1838,103367622207080622914215958),(1839,103916265259038),(1840,8634121186418619629703),(1841,828762948696760467),(1842,7932924197298468274200),(1843,968375087236792467),(1844,127005942538418),(1845,1040418382992457758),(1846,1040449723772100767),(1847,1040455773099319430),(1848,73148646203360735290384543),(1849,11437499272096421175318),(1850,1126024713963249834),(1851,136904432885943),(1852,1139513522210095258),(1853,9187577545775906193560),(1854,11843372711803125203004),(1855,37783396492987538466111520),(1856,12080840728),(1857,1139544860909068476),(1858,15704948842),(1859,940910601334199779885021052988),(1860,122609975640142),(1861,1474638),(1862,828762948898177171),(1863,981870484633411611),(1864,15704948839),(1865,3039519),(1866,15705358438),(1867,128658297012282),(1868,1053968769729249414),(1869,264946977058585753522872246294),(1870,963853886832238615),(1871,15033860192),(1872,8117486230121018007700),(1873,15704997946),(1874,16242262130),(1875,15704719384),(1876,1117021360649674841),(1877,16644915320),(1878,15705309280),(1879,711654509138894875),(1880,119852807479313),(1881,119857371365393),(1882,6862891406993494630427),(1883,7896044219949998620695),(1884,963870386016215063),(1885,1474576),(1886,15436513382),(1887,1139544311555645621),(1888,999886538786676871),(1889,11806208974138932191257),(1890,94911671576630870917136428),(1891,7932973744041330139274),(1892,128655074910262),(1893,10588994098295986184221),(1894,117570471193471488694116358),(1895,16711983320),(1896,11807051242930184871992),(1897,136901614051406),(1898,1099011913835569335),(1899,14362173526),(1900,15705227350),(1901,63145348290970494991996903881989120026),(1902,117570471175457090184601610),(1903,123315045737123898500644930),(1904,1126029114627285131),(1905,6863017558368784269427),(1906,9224218816401206624403),(1907,1126029114157408426),(1908,1324114368224616471),(1909,1288112508703596570),(1910,129208119943351),(1911,104576031414278396255363103),(1912,1670868451063119914),(1913,64684431147823790384267350),(1914,1094503917302759510),(1915,524319),(1916,616563056637872155212973097120),(1917,127558852821163),(1918,13651113095329869389874),(1919,12986944727088527679520),(1920,1121530462734844057),(1921,16912449567),(1922,1855551770315939896),(1923,226503757889568),(1924,87421510402081),(1925,139103993299061),(1926,75264192600716640456818872),(1927,11437274089915626496022),(1928,1053968766440915078),(1929,9224385467731911786650),(1930,720663362091032723),(1931,75566829861467523177136274),(1932,128658297241686),(1933,1004406083547275403),(1934,2398346977999235465258),(1935,68010268667061703579771020),(1936,3579078221850571399197),(1937,1139547611231649980),(1938,11843327642267988451354),(1939,626466576952155204009168748704),(1940,1026923531660066966),(1941,1116958684795772945),(1942,106394770402078992993280032),(1943,1139539913509257386),(1944,76171550850030591093735578),(1945,136355146301519),(1946,136355146301543),(1947,15033171999),(1948,188030850195478),(1949,1441187618577784864),(1950,14020088509750865256508),(1951,702630266581557309),(1952,981904030141407387),(1953,1135040711994867791),(1954,1004388484850630684),(1955,71032730672954526699438214),(1956,1294400),(1957,12987052816778924843040),(1958,10469236764),(1959,133048558018591),(1960,104576695600647841765384221),(1961,1004406083547447435),(1962,133048557625361),(1963,75264635291046463315312792),(1964,128653061644312),(1965,711652309847171095),(1966,1139547609419391129),(1967,29319808829440772280672285),(1968,8412697181296973283483),(1969,626473226154798504119117512861),(1970,127004733890631),(1971,16241819762),(1972,1062978719978348724),(1973,1116992767508553744),(1974,9224435015574149742731),(1975,7158165463545855164550),(1976,125356675096756),(1977,9335083948771970334876),(1978,1135026959375114256),(1979,123160135082184),(1980,1126025263719022746),(1981,68916999947778272603127964),(1982,708157923351723369901733822496),(1983,1026923531659845782),(1984,71331087865690260811218976),(1985,1121524414950457434),(1986,981870485908709403),(1987,206716307021912),(1988,123155906297935),(1989,136904701575352),(1990,8043744286519219970071),(1991,15571148995),(1992,4929177720839230410356922451640458),(1993,41875590789774393216649779898999308320),(1994,16443539635),(1995,981886983952621703),(1996,76472675473257231524511897),(1997,66195846789364493908664454),(1998,122601586933790),(1999,824246703410593945),(2000,6752197464743073595422),(2001,1121529912375025817),(2002,113643491624268673533354039),(2003,1058471271724384415),(2004,103916398821404),(2005,963874236656754774),(2006,1116992768381034553),(2007,12080873500),(2008,139100905775162),(2009,702614873418768417),(2010,111829881506892948957519927),(2011,9298212975316300472413),(2012,1121529913381683381),(2013,1945623766286172220),(2014,122407096840672632358789126),(2015,54101644302786668746031130),(2016,1121529913448792245),(2017,9224362949182877810771),(2018,1884224),(2019,1094500068743348383),(2020,9224466536923183890612),(2021,1094498969231794357),(2022,657601420891643935),(2023,68916999808162834387533910),(2024,138549069316175),(2025,16912728188),(2026,1062978719844098218),(2027,5132068675008150598438717417259160),(2028,83569393541151),(2029,86871619936289),(2030,14631207002),(2031,1116976276981882958),(2032,9150422813660022513722),(2033,12987624804168506245152),(2034,1139547609419407541),(2035,13651694059681800183858),(2036,9298275989428407902297),(2037,102259883458591),(2038,9298275991627162722397),(2039,1134992874514653262),(2040,12987642788330043277344),(2041,9298140900131283918875),(2042,64684320575458384909893778),(2043,8486186877131357364311),(2044,284753715345052498618726211606),(2045,73752334156245677089636509),(2046,9298167940976811344081),(2047,133048558166097),(2048,621519350156129751178126221465),(2049,16643981343),(2050,86446239585456102966550550),(2051,8966104026349407748235),(2052,124528657696332519165403168),(2053,87421711753363),(2054,1099011915513651410),(2055,29319808829438023770046493),(2056,11585046203638290464813),(2057,9335147001915733975254),(2058,1126034063570518211),(2059,9150548933144977547322),(2060,9297861642867312123931),(2061,8043618171438351753274),(2062,68917073752787108832215193),(2063,10551803339584254976022),(2064,846820508149126327687409426454),(2065,1040456873416507572),(2066,127008895582388),(2067,8634040080387332194393),(2068,8486484144393913065499),(2069,9335065933273680707744),(2070,138546787246111),(2071,15435874335),(2072,8486466127797655748697),(2073,138554170458236),(2074,133056612319346),(2075,15385147566806989758493),(2076,15436873824),(2077,16913318012),(2078,15435685904),(2079,15435685919),(2080,9298167937122211668057),(2081,128658296766492),(2082,128658297274458),(2083,126450682945567),(2084,128649974636575),(2085,8486484127351483146333),(2086,1089957978893312017),(2087,11584825526706189361181),(2088,11585118260681968443421),(2089,12482723871),(2090,981871590654828571),(2091,16644292728),(2092,128653464518735),(2093,968376736571383955),(2094,41542715769455781328310738345587310726),(2095,8634112140178782658651),(2096,549710363957679060771939205144),(2097,623996742166607659126263726214),(2098,8929174493463661822102),(2099,284755528844466903997535723542),(2100,619028659481759492425294889094),(2101,6899798441129537486876),(2102,8928908745346887721017),(2103,83569393795105),(2104,67103131458874879391834201),(2105,55314075418151553731903512),(2106,3189344159723688743968114826629234776542019608),(2107,9224471048768947134642),(2109,614085967522769778845787701382),(2110,86867928793121),(2111,76473782462581677969612954),(2112,1035914782559707169),(2113,626456299680560257235109888134),(2114,999887088878051475),(2115,5829828728713110102049),(2116,1089933788899369031),(2117,14630576218),(2118,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e4c83cc4571e31 0x29143fc80029f27 0xc2c07582a10d3a 0x5483482e517f6) (w 0x4dc09d80291e22 0x2c646218ccf027e 0x1c541ec86ed13be 0x40d482187350e56)) (q (w 0x417c14385211e32 0x3d1c7c982570c8e 0x420a001ce4d0a96 0x3d1c7c980031d32) (w 0x3d1c83c8e4d0a96 0x3692001ce4d0a96 0xa68199035098e 0x148c48a88bd177d))) (q (q (w 0x40d426385ff0b36 0x1bac3bb89a92066 0xf4c12b830f0dca 0x113c22f8465088e) (w 0x416c15081050052 0x3d1c001907b13fa 0x2c44726851b0a96 0x152c7a390448007)) (q (w 0xe58880031c9a 0x33342169089124d 0x4ee085907481d7 0x23622cdce0f1a75) (w 0x3a5434ec5cd0ba2 0x20bc0a3833e9b4b 0xcfe2e8887911b6 0x39419f90470ef5)))) (q (q (q (w 0x3ac06581af145a 0x277c4d9894b1f0e 0x115c7f8872b0e5e 0x11e2c9804706a6) (w 0x3fc516903f15c5 0x36bc2cd80cb01d7 0x36941118a85008e 0x11e00680030a96)) (q (w 0x95a19fc7d70671 0x1dee22b903319da 0x1f5e49f85cd0f95 0x11c49fcb2d1b49) (w 0x2b8e1758c26808f 0x383e4958c278bfe 0x208c3828c27137d 0x15943164c27904e))) (q (q (w 0x1cbc4ef894b199e 0x17fc26385210e56 0x115c4428889111a 0x2a9c57188929c9b) (w 0x3a662e88ae391be 0xc1a98e4d08ae 0x3d1c707889c9e8f 0xc1a98e4d08ae)) (q (w 0x249c2e888da9c1f 0x4a707ce0f1e8f 0x417e3218a8b13ae 0x417c834c3a10711) (w 0x2a142d8831d03ee 0x369470786430b86 0x32a2707c54b008e 0x18b431885610542))))) (q (q (q (q (w 0x1cac39787811296 0x223426385ff0a42 0x24aa2b0c8851112 0x1ddc74c889d1782) (w 0x4142b085210e5a 0x131c74c892a9783 0x3d1c08285611782 0x3a5463e869c8ac3)) (q (w 0xc2b0869d98fa 0x383c28d804720f6 0x3f8415a86908ac3 0x17fc1758a529783) (w 0x224c46f8ca9898e 0x32a44954e958542 0xa8474a85d1113a 0x1f3415a8f669953))) (q (q (w 0x3af2654c4691952 0x31f43eb82b51d22 0x2a47338bc11952 0x4142b0846920e2) (w 0xc28d8e0f20f6 0xacc5624561808e 0x32a65968e969783 0x1dea707c5d11125)) (q (w 0xc6548353165a 0x41ea001c5610ec6 0x11c2b080030156 0x9cc33940038a36) (w 0x4232023c26104ee 0x265c81940038006 0xf1c3c740aba06a 0x22142e888788ac3)))) (q (q (q (w 0x2a60548b4a8ef7 0x3b825a5c64f1b49 0x2d2c33b4ca98c9e 0x9dc68440038006) (w 0xd941b4812c9697 0x95c17b90429a13 0x5746d880ab2066 0x3e4c82240ab8006)) (q (w 0xa8401490449d23 0x2ac748907b20b6 0x26c43dc40298a36 0x3fa43e68d9d0157) (w 0x41e422380ff0f86 0x113c001851b02ba 0x111a6cec02908d2 0xc6ce8e9118de))) (q (q (w 0xa42348457089e 0x40cc4d890429b3b 0x57412b9045206a 0x367405383ff20c2) (w 0xc014845708d2 0xa432a86768053 0x367635690088053 0x4ee2cd813b01fe)) (q (w 0x3c42613cc271071 0x1f72748c16d02de 0x410a74ac8a509b2 0x57c819825719ea) (w 0x17fc5188c289d33 0x40cc74b82572086 0x3a64788815b206a 0xa8420b4e999d22)))))) (q (q (q (q (q (w 0xbac26c8a5303ca 0x95c82187d70bfe 0x57c81a90331d2e 0xd4c234851b02d2) (w 0x2814788844f08ae 0x3a64227845706a6 0xa600180291d22 0x33b4495415f980e)) (q (w 0x393457185d1113a 0x95e0af8353211a 0x166c065810b01d5 0x3ae006815f04ae) (w 0x115c234813b06a5 0x3ae0af800d01d6 0x29c04f8d3b04ad 0xc0af80eb184e))) (q (q (w 0x41c4053907a8277 0x115c234835318de 0xc28d80eb0276 0x174441840eb82be) (w 0xbcc4cb413b8e06 0x22943ee8e9504af 0x30a220bc8731142 0x17443f147d785ee)) (q (w 0x1f5e3eb8ae38fde 0x40ec3eb8cf507bd 0x29f409d815b082e 0x12ca09dc54b0c9e) (w 0x2d84502907103ee 0x115c234835318de 0x193c53e813b089e 0x146c014815f01d6)))) (q (q (q (w 0x3a82001c54b0006 0x1a74001402983ce 0x10940b48a068007 0x29405385fa81d7) (w 0xe49f8002814b 0x4ee0ec81d70f05 0x56e40a8485100d 0x57e51681c51f89)) (q (w 0x209c0eb90730359 0x42140e581990362 0x191483f41cb8362 0x105e284850287bf) (w 0xc59c8e0f2101 0x12cc0e28a2c8967 0x1e42259c0031672 0x1a7655d87dd039e))) (q (q (w 0xc25981cb02bd 0x1b641758bf88007 0x72e2e888dc82bf 0x1b7418589670591) (w 0x72c49444b38dd6 0x194c3278a6e8397 0x353a3ebc677000a 0x6f43df493f94e6)) (q (w 0x28165be823492cf 0xb8a503c6451995 0x184c83b4b61843e 0xc7c18d84428c27) (w 0x42c07581ae97f3 0xa7c07b82c081d7 0x8040fa81f91ede 0x15642ad85dc984f))))) (q (q (q (q (w 0x31be0828d3c9853 0x112c2f88571053d 0x294432e4571888e 0x29265248a9a94a3) (w 0x43a69dc2a11ce5 0x3d6c3b0410f823e 0x1d8623a8bf8823f 0x16ea4aec95d1ce5)) (q (w 0xacc5c54d3d9c92 0xf601e86f09c1f 0x1efa724c1cd0f05 0x74c3c24e4d88ba) (w 0x39243d64e918392 0x3a5617b8da09c93 0x294a1a4c3490889 0x18f431b82a10bfa))) (q (q (w 0x80c15e8a42888b 0x3b862c48c5a9d33 0x2cca7c9c1df0a75 0x212e23a884b07ce) (w 0x2cce209841f0bf1 0x34e2804c3630885 0x40d6190831f002a 0x2c6058823904dd)) (q (w 0x4a4097827b0191 0x410e2e18daa84df 0x2c2c2b882130469 0x19d422586490c82) (w 0x111c209850b066a 0x1841a886410cea 0x112c1f98179000a 0x7740ce8dc3088e)))) (q (q (q (w 0x193432086750a7e 0x5e40818d628ae3 0xf3c0bb4d639b6e 0x13dc0a881ad0212) (w 0x5de1d285351ac6 0x218442a87510fb1 0x1b3436b82891436 0xa1411b830f0dc6)) (q (w 0x18411a800f040e 0x3922144c153060a 0x54c1448a1b9d22 0x1f6a144ccf7057e) (w 0xa22724c7b70392 0xcdc21080cb0216 0x36dc33181ad179a 0x190433a817702a6))) (q (q (w 0x5de2b885350c9a 0x19d40d68109104d 0x14d433a8d6302a2 0xa141798fbe8513) (w 0x229415f8857060a 0x3c10388730fba 0x1840a98133046a 0x3efe2e788869ac7)) (q (w 0x358c822caad10ad 0x2f3419b84210216 0x54c6db8663035a 0x190433a81770512) (w 0x5de2b885350c9a 0xd8c31b85eb0885 0xce2144c67506da 0x5dc76782891096))))))) (q (q (q (q (q (q (w 0x35220bbc571074a 0x19d40d781030212 0x86c539428982ee 0xeb41d08067061e) (w 0x29821b6ca310362 0x15b45998571846e 0xdb428584130886 0x6c46e186750b22)) (q (w 0x14d43248c291616 0x3a8c1b6c6411462 0x24022b6c64d0c92 0x8dc5894591a032) (w 0xe84033c28500ce 0x3428580c7075a 0xe1c0378066818f 0x3c06383330842))) (q (q (w 0xc2c2fe86e30dae 0x1304518859114a6 0x33dc2b68ea31852 0xc1429a81b10c92) (w 0x33c415f864d0c82 0x6bc0ef86490216 0x2e6c6d240678cea 0x14d4320864900df)) (q (w 0x5dc14480671d9e 0x19e0bb86750356 0xa2403381dd15e9 0x84c69540678cea) (w 0x5de2e78736818f 0x193453742139062 0x19046148b0b018e 0x31e33a85350c92)))) (q (q (q (w 0x237a144c0790f09 0x3daa1c3c9310b9e 0xdb4285cfad00f2 0x17c747864d02ea) (w 0x18ea1b6c64919e2 0xd442f5844b021e 0x190433a8b9b1676 0x3a8a087cc290c92)) (q (w 0x370c324810f06da 0x193403385350c82 0x31e063800d000a 0x112c2f88981053d) (w 0x20e2087c675088e 0x1bf439b88311d36 0xa7a1b6c0cb021a 0x378c2f8856d8e96))) (q (q (w 0x1924212836d088e 0x78a2c8c6751966 0x3a331c10f01fe 0x14d4614874b98ee) (w 0x30a458586631097 0x164429a86410c92 0x130403381b1018e 0x1ffc775810e8cc7)) (q (w 0x4342b649818c9a 0x212c59d88230be2 0x190458589811736 0x32cc29a81b10c92) (w 0x1ad432688830cea 0x1f6c09b8b090e46 0x1ffc43e8879110e 0x192426080c70cc6))))) (q (q (q (q (w 0x19046e180670c9a 0x1b8c6348cf0818f 0x32c32490050d5a 0x36dc209805f088e) (w 0x19c33a80c70c82 0x7040db87848adb 0x17c2b68cf10be3 0x28822b6c0670c92)) (q (w 0x31c29f856d1e06 0x31e03386750c82 0x1f8c2b6c5cf0fe1 0x19240638ea28cc7) (w 0x37446d240c78c9a 0x212e29a8c291a1a 0x23544c0c5cf122d 0x298603c879a9443))) (q (q (w 0x1c74539c1470939 0x1e43d04b099286 0x2c4e53188d51022 0x13dc589884b0a7d) (w 0x19043248067018e 0x99474540678cea 0x33b423384611962 0x18ec1c682a114a6)) (q (w 0xd9c20985eb0a06 0x341c46e8445191a 0x233c44987bf05d6 0x177c26088d1114e) (w 0x31e03386410cea 0x1f2c233c2eb1a0d 0x17ae484889f125e 0x17aa425c10b021d)))) (q (q (q (w 0x2c4e32485eb8b9e 0x19242608c2900de 0x19c28381db018e 0x3ff2599c1b10c82) (w 0x19c5998cb3966e 0xf4c5d34b338c82 0x3e45f886e30352 0xbac7d680c70616)) (q (w 0x233c3cb889303b2 0x2ccc33a84c111a2 0x19d44cf4ba780ce 0x13044258ba70bd6) (w 0x19246148b0b1666 0x29ba2f5c0670c82 0xd9c57a81ad19ce 0x193433a85eb1736))) (q (q (w 0x2c2c59980670a0e 0x32cc32486411852 0x24c22f5c64100ce 0x17ac1c3484b8b9e) (w 0x2d722f5c6410c92 0x3c1453a89b30b42 0x233c0a388d91f5a 0x30a4260806f05d6)) (q (w 0x400415c810e9667 0x224a087c67501fe 0x4162599c8071666 0x173c47d4ba78b9e) (w 0x32cc5d38b329a57 0x43c5894b3392f2 0x164408780c70e96 0x17ac26089791666)))))) (q (q (q (q (q (w 0x19c6598c291616 0x19047e986490c82 0x41f446840678bd6 0x24240e2889e818f) (w 0x17c2c8c5cf021f 0x1e5a2f5c0c70c92 0x1d2e468889303b2 0x2c4e3cd81d9112d)) (q (w 0x12ca599c1d90f49 0x19c7514ba78e42 0x1672033c64d0c92 0x1b8c37289b30eee) (w 0xacc7c28a7518ce 0xbac46e87bf1a1a 0x224c23a847708e6 0x236446f88d5119e))) (q (q (w 0x19c2e784c111a2 0x383a2cec6410c92 0x2ae449787cb0756 0x227c299847508ee) (w 0x113c3248909122e 0x31a22cec0670b3a 0x7243f14a758dda 0x11dc2398d0d0f7e)) (q (w 0x358e46888d51126 0x173c3e581c90fe1 0x11cc6148d0d19e2 0x19c324853308ee) (w 0x16746b186491936 0x6dc3f3453380ce 0xbcc66b459d9016 0x358e1be8cd78282)))) (q (q (q (w 0x233c449874b19d9 0x190428d844f11be 0x1bb463489589b6f 0x113c26085210e6a) (w 0x3a6e0d8899e9b87 0x124a6a6cd4d112d 0x19d46e18e9b00de 0x140c1d28335065a)) (q (w 0x36dc42584190a36 0x190429980670c92 0x224c0638cec80df 0x124e28d88df119e) (w 0x225c44f8eef1001 0x1cac37689b318d2 0x19242f585210e6a 0x190422784930a36))) (q (q (w 0x192426084931096 0x19042998067089e 0x1c6c187406780de 0x21e43248fbe80df) (w 0x34b2033c64d00ce 0x173c45f4493855a 0x19c2f5c8a90a67 0x1c6e4fd80678c92)) (q (w 0x24f2425cba714e5 0x36de761893d81a6 0x1e426e1c5571c11 0x27445c64e0980f2) (w 0x3a6e033867693a3 0x140a775c06717d9 0x2422777c32d065e 0x18445aa4b339666))))) (q (q (q (q (w 0x2fd60ed8bf49e0b 0x4ec3e281d30f39 0x23ec2e788ce8277 0xbac1e389bc9ffb) (w 0x3a2447988970f36 0x3a262e79048937b 0x57e0af86e518d1 0x17c6788e8911a2)) (q (w 0x13044bc8e9b137a 0x26f638d8eeb00ce 0x30b42a383ab082d 0x1e1c1e38cfa882f) (w 0x2742800c80d100e 0x31a437186e50dae 0xbac2609001028e 0x174447c49d1838a))) (q (q (w 0x3f144e8908ca003 0x26f420b8a2d2072 0x26f638d8eeb00ce 0x27461d283ab156d) (w 0xe1c20b85d11255 0x26f446f871b00ce 0x40665398a2e937b 0x312a82cc2b91c61)) (q (w 0x2c5c5ae4c4b8a2e 0x7043cb4b17838a 0xf825aec893100e 0x148c29080850816) (w 0x1acc4d48181200a 0xdec16586dd0d52 0x3abc80c849f0b42 0x2144e58722810b)))) (q (q (q (w 0x234c3f188d905d2 0x33c402f8ead1d12 0x143c21285df0982 0x27540cd40858a2e) (w 0xf4c0378a728817 0x217420580cb0892 0x81c40381471f5a 0xd1c2c5857b1452)) (q (w 0x224c27f8da50a2e 0x2144de84c111aa 0x3a2402f440b9d36 0x3a6c28b840b13ab) (w 0x145c28789788817 0x2e40798128a033 0x3a6c80c840a8173 0x1d8c4de440b9ffa))) (q (q (w 0xeac6088504a0b7 0x40e4608cc2d0a8e 0x302481c505f937a 0x143c482905f09fe) (w 0x417e20589bd1d36 0x2d9a656c32d1959 0x184c29182e5046e 0x2adc28283bd17b2)) (q (w 0x32b426085c313a2 0x30440338eaf0a36 0x145c84689bd0a36 0x146c4de8c111ee6) (w 0x38f430a8bf68c27 0x140403385c31b56 0x102c82f905b0c26 0x7343cd440b937a)))))))) (q (q (q (q (q (q (q (w 0x102c80c905a96cf 0x4ec83788988817 0x416e3068b5497ef 0x15242fa82710ee1) (w 0x3b3c4fc806720b6 0x416e4de840b0c1a 0x19c2e18bbb1ed1 0x3a6c82d8ecf13f2)) (q (w 0xce2205c9bd0816 0x170c6e185ed1866 0x30ce33285f68bdb 0xb227b4cbd9156d) (w 0x11cc4e1505b9d5e 0x3ece7d98892a0bf 0x41866568c1113a1 0x10c451f89bd010a))) (q (q (w 0x70c20c850500ce 0x3a6c28b840b0a4e 0x23cc3098d2a810b 0x145c0e18085119e) (w 0x2162058e9b0a4e 0xc3a309cc351d59 0x92c6788d2b99ee 0x19942f985f71c7a)) (q (w 0xdc451f89390bba 0x3f6c29087350dda 0x14042388613089e 0x10c451f808509fe) (w 0x3a6c293851700ce 0x30d426089bd0816 0x28fc4de808509fe 0x19c2058e9b0862)))) (q (q (q (w 0x11c664a85f6810b 0x10c42f98b770a91 0x14141d583a51d36 0x21423a860d0832) (w 0x184e03389bd0816 0x1c8a5c7c141171d 0xb9424d889b0e8e 0x27dc1e982a106fa)) (q (w 0x28fc52189170f8e 0x13fc48288f711aa 0x26f403384c10c26 0x21423c847d08ea) (w 0x9cc23846138816 0xe8430685b11c7a 0x19c2828d550756 0x26f430684750832))) (q (q (w 0x11c6309840b010a 0x11c42808dc309fd 0x102c04284790c26 0xb22042c067137a) (w 0x1abc44886d905d2 0x11dc06587bd203e 0x1ca42878bf9141a 0x44194832b0a0a)) (q (w 0x51c11b80150016 0x22c42128e27100a 0x140c28787608817 0xca6194832b16c6) (w 0xdb4224844f162d 0xc7c0058891210e 0x201400a80110636 0xdf445a84251c4e))))) (q (q (q (q (w 0x16c445488b1117e 0x102c194866509fa 0xc7481a85fb0be6 0xb0c0428321063e) (w 0x237a042c0670982 0x1c6c283432b9e7e 0x102e15987c286db 0xce2238c137191d)) (q (w 0x13ec6e885351852 0x93c3b844fb89ee 0x16e433b81870a0f 0x13ee27d8cb31852) (w 0x13ea309cc3719a5 0x3bac1b6808500ce 0x1d1e07e8c2e89f7 0x121402780770299))) (q (q (w 0x148c39589b30936 0x3a8a0a6c37d078e 0x145c58f437d810a 0x62c7ef8a82890b) (w 0x1bc24e476191ba 0xd3407e844907a6 0x4cc0ae81591062 0x141c16f406f8982)) (q (w 0x1d840378fa90893 0x2c2c0be80670afe 0xdb44fd8cb31f5a 0x3fc2037c0671442) (w 0x3eb4037844f196e 0x33c402f8ead1d12 0x27ec27d837d090a 0x39d2037c06706da)))) (q (q (q (w 0x41471b9063043e 0x83469f829f1892 0x19c1be806f04aa 0x1d866148b9a80df) (w 0x19c4fd8cb300de 0x26f62e78e8480df 0xdf4242897900dd 0x19c1b689fb09f6)) (q (w 0x145c588406f9ffa 0x1840ac81f686db 0x532242ce351926 0x24711414d80f2) (w 0x1be0378da489f7 0x15f2506c15903f5 0xb7251fc34d041e 0x184c4be815903ee))) (q (q (w 0x5745064613986e 0x5740ac8830941b 0x2c2e10f81f69507 0x19c4fd84170ef5) (w 0x283a20bc08500de 0x17da1d0c3ab0742 0x370c209841f0a0e 0x19c38d83a10a06)) (q (w 0x2cea037c41700de 0x3b5220bc4130832 0x39ea281c413083e 0x107e209841f192e) (w 0x1ba58bcc7d00dd 0x15842914b1f8ec6 0xc3c37589a91737 0x145c3ff81c510fe)))))) (q (q (q (q (q (w 0x130443982ab163e 0x21fc445885510f2 0x1dea617c0850e36 0x1dea64ac06f1822) (w 0x2141be8c2f04b6 0x252c304425b80de 0xc9437382650eba 0x117c232830f1d16)) (q (w 0xeac2ee8b8b0afe 0x229c469838d074a 0x3741bd83e08c13 0x127424f85230a42) (w 0x1ab44d989a90336 0x100418786e30dd6 0x201c09b86090a0a 0x23743f188d91f5a))) (q (q (w 0x234446988cf1126 0x130432b85df084a 0x96c037836d0386 0xdb44ea40dd8e36) (w 0x37667580dd04b6 0x1bc03389fb1821 0xdee17d8e3c86db 0x19c2e185ed1b56)) (q (w 0x1bc27a84f90a1e 0x1e1a1f0c0dd04b6 0x372200c7d3039a 0x2cdc55b45ed962e) (w 0x32b483085050b86 0xdb42f6806f1ee6 0x234206ec3e101ba 0x162c730436d9f66)))) (q (q (q (w 0xbf4309820f147e 0xbf44fb84ff1b4a 0x1bc06e806704b6 0x88428382dc87c3) (w 0xbf44fb83e105fa 0x1bc06e806704b6 0x27dc2e18f6881bb 0x3afc2d38bba87c3)) (q (w 0x107e20c841e8a0f 0x3f3a128ce3d04a1 0x109420f8d5505f6 0x3dcc28b860d00ce) (w 0x3d747bd441f8a1e 0x145c7b9841f08fa 0x37412d8b1f0a1e 0x31644cd441f80de))) (q (q (w 0x140430682fd13ee 0x107c17e89f709fe 0x1bc033825b01ba 0x324c0308e3481bb) (w 0x107e588837c84b7 0xcfc7348bbb1f9d 0x145c2818255084a 0x32b428283ab074a)) (q (w 0x19c20f850f1ee6 0x3741be850300de 0xbf469f8484874b 0x19c1be8255074a) (w 0x2cb41bec0dd00de 0x143c64a837c874b 0x1dea20fc085074a 0x220c20f84ff1812))))) (q (q (q (q (w 0x107e1be806f010a 0x37428183a10a09 0x141c16045038a1e 0x38d40868e4f0d36) (w 0x140417e8dc3090a 0xdf420f83a50a06 0xdf606e806f00ce 0x21e474d8517094d)) (q (w 0x10d414d4085810a 0x3b5473b89f9074b 0x2143068b1d04aa 0x1be03780dd06fa) (w 0xc742e785b1117d 0xca42f986650642 0x1bc190831f1152 0x17c4200406780ce))) (q (q (w 0x2cec20b8b6480df 0x2a9c46e408580ce 0x388453d875081bb 0xdf61da85228653) (w 0xee424f89b30e56 0x34fc08281f68803 0xa842b84105853e 0x105e1068d47053e)) (q (w 0x3ca471f8d910535 0x19ac55f441f8cea 0x2165578084894f 0x1ff2281c3212029) (w 0x1f7208fceb9023e 0xe942fc450783ba 0x15c61798a12874b 0x17b6190855714c5)))) (q (q (q (w 0x3f22304c4cf19ad 0x3b3c2c786370c22 0x1d764d084428e37 0x1c6a4d0c9db085d) (w 0x2e0c2ab89c3157e 0x140c27a84f909ce 0x270a38dc6410c1a 0x11d476786370b1e)) (q (w 0x190430685030e36 0x1fbc17988848e37 0x5c60b88aa093ab 0x276e1e685d51b55) (w 0x18ea4fbc9b719c9 0x250c75a49fb8a5e 0x3ac43cd4a138336 0x2a867b08f7894f7))) (q (q (w 0x34f2553cbb50d5d 0x143c29f4ab78442 0x2c7613e82bc962f 0x18ea1edc3cd07b5) (w 0x15f258fc2b71bbe 0x9247334b378a9a 0x18ec2c78700976b 0xefc77f47018c7a)) (q (w 0x30461118a2a9813 0x385a617c51318dd 0x442637c2b71bbe 0x1bc264ac005001a) (w 0x1bc2049c4030126 0x2d52206c40d010e 0x21c0cd46198c32 0x3412043c0cd0236))))))) (q (q (q (q (q (q (w 0x16da066c1670ca2 0x2f8431946f1874e 0x2f8618486e71296 0x1e9c0e08b39102d) (w 0x25dc3824b399142 0x1fcc59c815102a6 0x70440b81b1039a 0x1e9a382c8a10f4e)) (q (w 0x228438287cd03a6 0x2ce65e58ae68e0b 0x3b52659c0791001 0x6ec3dc4cd387a6) (w 0x5b4051838a99af 0x27845624d058ca6 0x141a69ece5d0bfe 0x33e2283c899099e))) (q (q (w 0x131c2834cf98ca2 0x334e2fe8cd28a0f 0x6ba6e1c20d0af9 0x17fc5624db99b72) (w 0x42408188269bbf 0x389e15a829a9c47 0x399e0b1816d0a31 0x19d46d68f1b156d)) (q (w 0x2d3a55bc50d0a22 0x364c2174b4f8422 0x364e34489d90522 0x39ee46885151f11) (w 0xcec1a0857b120d 0x8fc09a89e28683 0x129e29684a69d37 0x1282758c717199d)))) (q (q (q (w 0x9e43374eb587b2 0x3326664842e9d73 0x1282524ca491aad 0x3f34454471d8e3a) (w 0x3afe0058011002a 0x3b562c48d2316a9 0x31c2775c2bb16f9 0xdc431c4c719b22)) (q (w 0x63e006818e9dff 0x215a78dc5891f1d 0xb2a794c7b901b6 0x4112117c22f045a) (w 0x139c6224f3f99ee 0x3da627c8cca9ec3 0x14ea7bcc23f1421 0x22b27d9c4fd03ba))) (q (q (w 0x26bc7934fcd97f2 0xfde5b283f69e4f 0x2d9645f864312c9 0x3fc65bb855d14c5) (w 0x139c4e18535188d 0x40567c78b528a6b 0x5400b501f8b12 0x170c5e950458022)) (q (w 0x2d5430c8ff097a7 0x3fc630d8e8a8c33 0x27a4741506196aa 0x241c2e689089d07) (w 0x21fc3b987e88b9b 0x284c43e506f9132 0x25945ec4a13a00a 0xe7c6d54bd98b86))))) (q (q (q (q (w 0x190c6d250058b62 0x27e45dd8e3ca0e7 0x36942e190730a96 0x163c31f5075a0c2) (w 0x41a47458bd31776 0x16c446a88a9194a 0x2a141118ff10b86 0x41848398da520ea)) (q (w 0x34c0de8d4a8c7f 0x3fc66c8863a97a7 0x15d26dbc1bd1b6d 0x2e0a5a9cb5306c6) (w 0x19d461684f50cca 0x41862a3850f0a1a 0x39c3df869b10b9 0x1a6e46a80cb01aa))) (q (q (w 0x2eda839cfad1125 0x3f2c0074bb788ba 0x14342a3867f156e 0x2a1c1664ab78442) (w 0xe04384821c950f 0x12841148059071e 0x1c8416682c914e6 0x17a43ad87590d1a)) (q (w 0x8fc42e4229828e 0x41d60de8ae68e13 0x1bb435a830b1292 0x1f8a4a4c1bd0cea) (w 0x9cc2fb5077836e 0x44283cc6750502 0x1b44743507b8152 0x8342b7863913ca)))) (q (q (q (w 0x210a83ec8950a96 0x16cc2dd85bd06ee 0x23c409984cf20fa 0x2c3413982fb05c6) (w 0x239c45684fb1b22 0x88411a822105ca 0x324e3268c929087 0x13741af82411549)) (q (w 0x18bc2f285e309b6 0x38ac4218e8719a2 0x23bc45588e511da 0x1ddc371878111e2) (w 0xc24373894b0dca 0x1f940e68ef505ca 0x88416e82f905f6 0x20d43cc88950a86))) (q (q (w 0x1f9424388088483 0x238c0ec889489bb 0x343480e48438f32 0x70426e48e59be2) (w 0x210c1a98895039a 0x131c29044dd8f32 0x2a961108f189087 0x386a064c4210191)) (q (w 0x2cd44214e1b84f2 0x18dc58e863c966b 0x29c25783f8963b 0x3f2c16f85fb0ff6) (w 0x283a743c64d049e 0x280277ac5c70706 0x83c4bf89a3046e 0x2c3472a4a01840e)))))) (q (q (q (q (q (w 0x2a1278cc64705f6 0x41f612e8ed90442 0xb6c40481671de5 0x9c444a823317a6) (w 0xaec3e082071c36 0x15d401b8639106a 0x2f4e47785890aee 0x2f4c786827d1069)) (q (w 0x162442f88ad04ba 0x280411a4bd391de 0x1ddc32e82e51912 0xc3c37186e50d9a) (w 0x217c26e889513ca 0x8842d985bd0c52 0x23c476c825d0ca2 0x23960f088e49403))) (q (q (w 0x41f45e98e2b1401 0x1a3c1204a019476 0x137444a89e5061e 0x974328854310be) (w 0x385c47788ed1c56 0x20d43288d91161a 0x28042a682210a96 0x170c78c468f84ba)) (q (w 0x153441a82210d1e 0x253a347c25d1402 0x12f24a7c5dd0afe 0x37142fb4a0182c2) (w 0x964326824f0892 0x239c337883504b3 0x88476c4bd38c9a 0x1a3c6028bd29b8b)))) (q (q (q (w 0xbec41a4bd384ba 0xfe25e9c25d17a6 0x12a620984a9014e 0x127a364c6f70d91) (w 0x238a37bc6610b2e 0x1f0422784891ab2 0x13744f282a90c76 0x22545e988f110be)) (q (w 0xf4c25088e091e3 0x193433b85f70962 0x33e409983770d1e 0x283c37189b304ba) (w 0x13742eb8d33061a 0x23ac44a82e517a6 0x279612e8fab1dae 0x27964f282811069))) (q (q (w 0x2f4e16e82210a91 0x20d41278dc505b9 0x974347864d13ca 0x1a3c2a38ed893cb) (w 0x193433b88351d0e 0x902602c25d0d1e 0x279442f8fcb1c36 0x193476b88eb049e)) (q (w 0x1bac4d488f10d1e 0x137444a82e5061a 0x97417c87e50502 0x193433b883504f2) (w 0xb72120c68f04ba 0x93c6028241154a 0x974347864d106a 0x39cc3158d568483))))) (q (q (q (q (w 0x1c8c36a80e7130e 0xf6438f875713b2 0x18ae4b8889684bb 0x1a3e22884550df5) (w 0x33323f2c5d110d1 0x116442fc52513da 0x23c6174893e91d7 0x24fe2e18a8b1bfd)) (q (w 0x25c61e483cb13e9 0x2124f2c5470cfd 0x2a962878a9308ea 0x2ba2602c1b70ee5) (w 0x31241068ce70a92 0x2d22673c21f0442 0x167444b4b4987b2 0x24c426787f08b3b))) (q (q (w 0x10b47c6880a9b8b 0xaac4394dff999e 0x4dc3f84e2b9116 0x21f42ce862a9daf) (w 0x18ae7ec88988b3b 0x1b643bb8d1f058d 0x18c42f0842a9a3f 0x323c358894b13b2)) (q (w 0x323e22e80d313c6 0x4142238cecb08e1 0x274c7394ecb9372 0x36c786c42d1de7) (w 0x18fa7d5c45d1e33 0x149453f4fd9996a 0x1b4c36689a90dc6 0x337e66f8934a0a3)))) (q (q (q (w 0x3e2a83ec3bb0859 0xaac3e6893318ba 0x230c48d82a10552 0x420e073842ea0ff) (w 0x2c5264ec09f1939 0x3ec51350858556 0x4ac1b98ab4944f 0xbf44154ab5824e)) (q (w 0x8961128d7a9057 0x2eca6bdc2b51fb9 0x25ac788508793be 0x94c0fc8297146e) (w 0x91c5be8d7c84a7 0x94e14a8a4304a6 0x1f1440681bd0c55 0x11643c142959fb6))) (q (q (w 0x3c46342868e8c57 0x1af21cfc39f0de1 0x6aa129c253052e 0x10541fe42978a22) (w 0x362c220857c8de3 0x331c378863a8883 0x37666ec880c8de3 0x19a72bc2211cad)) (q (w 0x128c5c14c219842 0x3f6e33a85090be6 0x389a844c5171199 0x51c2004e278496) (w 0x86c1bb8608a11f 0x182633a85b30b62 0x42461ec84c71611 0x38f2849ca5b16f9))))))))) (q (q (q (q (q (q (q (q (w 0x3f0673b856f1f82 0x31da7dcc2b71f71 0xadc1258611074a 0x425606d842c874b) (w 0x2afc31e509788b2 0x3b2e7658b0ea133 0x1aba84dc5e11e79 0x94c14e5037a06e)) (q (w 0x2e365c686e484a7 0x27fa4b3c967100d 0x2b4484989ff9c7a 0x424e13c82550c9a) (w 0x7dc0fd831f15d1 0x193471a8c9d213b 0xa6c8498c92a13f 0x2ae46eb4c9384aa))) (q (q (w 0x83c60e509389ce 0x94e1298298a143 0x2df2851cc9d035d 0x27fc5be50a58ab6) (w 0x20040da879093ff 0x32120dac06f0fba 0x3ec7d04c858666 0x41ae0b3906a9f43)) (q (w 0x2ca12dc64d04b5 0x191c41540b38c86 0x89632882249057 0x3f6a6dfc6511b7d) (w 0x194c57f4fdb9842 0x2bae15a8aea95ff 0x30ba277c4ef140d 0x14348154a07800e)))) (q (q (q (w 0x96e12d909e985f 0x184a809c5572025 0x193424246138c9a 0x11263268448890b) (w 0x3b526b1c4cf1ac5 0x346824ed59e36 0x186678d86189a0b 0x316a59dcbf91675)) (q (w 0x2fe41b34c5b9f1e 0x138e27384e286cf 0x2c23ebc20b0fad 0xcb44e840b185da) (w 0x2746321904285db 0x13ea5a9cf8f16a5 0x7bc5bf4205840a 0x1c0618f870096ff))) (q (q (w 0x3aa7d5c2ad1f55 0xc5c04940eb8a26 0x37fe2128dfe8127 0x3d82815c50f2125) (w 0x2fe40424f618c8a 0x2fe62888fb2810b 0xa773c64f1dcd 0xa9405840038c52)) (q (w 0xa9619a82ec8163 0xf82176cf1b1dc1 0x190c5ec43e18c86 0x3b862868f6097b3) (w 0x53a042c50f0109 0x55c5264f61809e 0x1b544a04a4d8a2a 0x410e22b87689f67))))) (q (q (q (q (w 0x4c25b0c16f16c1 0x2a343fe509383ca 0x427e1bd866e951b 0x11340b2834d03f5) (w 0xfbc289900715ca 0x401e1f2902a889b 0x372a815c1410fd1 0x30e41e68411196a)) (q (w 0x1434322883f13ae 0x1e46bf4c2f985e 0x44414f4dcb9d76 0x4c72080090ee2) (w 0x382c706800e8223 0x1e9c5e387cc801f 0x362440c4bc7902e 0x19d40074d899016))) (q (q (w 0x382e7478e2e801f 0x23fa5a6c21b1699 0x173c76b440b8816 0x1002717cffd0802) (w 0x2d2c3b84ed7826e 0x88c2c18a16a14f 0x28fc4a881f92153 0xfcc21e83e70bea)) (q (w 0x19d4281900d0a8e 0x4204847877aa157 0x423e2e8805f049e 0x4cc0a38cf90ef5) (w 0x42be8408400a15b 0x131c75e908f215a 0x23e44838ca51256 0x308428785132156)))) (q (q (q (w 0x423e2e8851700be 0x42ae2e890af120d 0x3084858ca8b001d 0x9dc85650b38a26) (w 0x24ac26390ab1d7a 0x144c47c89072166 0x174428b805f0a1e 0x42a44a850aba11e)) (q (w 0x2d8c1f9843d0402 0x383430b8615181a 0x151c51f86750a26 0x144c84790ab001e) (w 0x423c308800e887b 0x3b5a21ec513087a 0xbfc3f8810f0992 0x423e2e786150cde))) (q (q (w 0x51c44382f90891 0x3ff42008e2f0266 0x3edc08785cf122e 0x3ff47568e85211e) (w 0x144c33a85cf087a 0x145c02f8c210a1e 0x4dc7d48448821f 0xc3221ec8d50266)) (q (w 0x17f44194b8d971a 0x3eb4187894f0dc6 0x176c2c485d71d56 0x8cc0828a3f1cc2) (w 0xcac16e8f530c26 0x93c21e8b8d05ca 0x131c449815f10f2 0x233c02f8675070e)))))) (q (q (q (q (q (w 0x3a2c06388d10a26 0x143c08788a91b4a 0x3eb452f46138a2e 0x27e473484c9171e) (w 0x10c43f188791126 0xb9417f82fb04f2 0x18545a5866f0bee 0x19d474580c70c26)) (q (w 0x144c4678c210a2e 0x43c6d2850f11a2 0x184e289800f0863 0x31c46f815f1125) (w 0x19d443c86131516 0x233c28b805f1842 0x143c08788d10a26 0x2e34449415f8862))) (q (q (w 0x237c16e84c705ca 0x2a2c063824f087a 0x233c28b805f1842 0x144c287810f11a2) (w 0x10c40af82210cea 0x43e2188513001e 0xe8a0afc12d0f7d 0x6440d9443196fa)) (q (w 0x299c438443d8362 0x184e48789370fa2 0x5ec0ba805b032d 0x1edc159888a82eb) (w 0x233c0a3887882f7 0x2a3440c4833900e 0x299e715885494bf 0x5ca218c43113a1)))) (q (q (q (w 0xaac63341738cea 0x308626388de971b 0x38ae3088615126d 0x28c43ed82f71119) (w 0x343e30a8d0e9463 0x233a0bac1750321 0x35b425f4c219842 0xbac68144bf8976)) (q (w 0x35b60f085409a07 0x16c62d890a50b75 0x8fc25089b70599 0x15ac5364e2f87b2) (w 0x274c217456b8aca 0x8dc4f34a6d8522 0x177c2a1854b0bd2 0x2bac4b68f6e9cc3))) (q (q (w 0x391449a4f6f856a 0x106449c8ce09c8b 0x22640e6879c99c3 0x16c234ec69d0fd2) (w 0x18442d5508f8a8e 0x7e656381f88b57 0x42a63d782b31031 0xa8414d8e310216)) (q (w 0x39960858e649c63 0x416e3e982e920b5 0x3b6a26fc39b09bd 0x6cc57d4edb85e6) (w 0x35fa855c8010fa6 0x338462f50ad9f72 0x270c85690b38b12 0x42aa856c811100a))))) (q (q (q (q (w 0x42ae40087af0566 0x91285ac0ff1a8d 0x2442cf85450d92 0x2e8424e849b0bc6) (w 0x206440583d91b12 0x24485a88088123 0xa1c2af82a1055e 0x1b7c3ba87811366)) (q (w 0xc2440082f71032 0x1b7c3bf86ed2156 0x1f4c40082f714d2 0x205a048c8191036) (w 0x42b4048824580be 0x34344e18aaf0982 0xca2048c811100a 0xc2440046c9847e))) (q (q (w 0x205c36f877f0dda 0x17c85988190982 0x204440289c31036 0x42ae1ec8ddc9b13) (w 0x297c6c482f71001 0x206c048805f2166 0x201468687d31386 0x3c02048ca2d1022)) (q (w 0x32c0af4d898572 0x1b8c3568a13207e 0x1bc7478b39061a 0x1efa0afc77b145a) (w 0x14445964b398ba2 0xb9417d827f02be 0x3f145dd86150cda 0xdd40e58a3b1c7a)))) (q (q (q (w 0x32d463f871b00ce 0x38345b2854b1386 0x164c32185c313a2 0x13e427a84fd1b4a) (w 0x2a04497415f89ce 0x1fc2336c89f10d6 0x14447c950ad85d2 0x26c05d81729f27)) (q (w 0x3aca859c0970262 0x14343cd850d0a22 0x4bc13d81289d67 0x86c61985b6a16f) (w 0xb2c11b8377102e 0x127c1e983d902b6 0x33940a082e920b6 0x13043e987ff1002))) (q (q (w 0x57a0adc9b30dae 0x311c4e145b7a0c2 0x13f428687e11867 0x416e28788b70a52) (w 0x127c1ec83b911b5 0x41864d98137093a 0x41843f1905b0ad9 0x28ba82dc4fd0982)) (q (w 0x32740b950b9988e 0x42f60db830ea177 0xb9417490b320a5 0x1b8c85e830d0542) (w 0x42dc065819b0d5a 0x143409b8ef7040a 0x3acc293852b09ea 0x30a427e8511036a))))))) (q (q (q (q (q (q (w 0x3d3627e8f4d0a52 0x56c85ec6e31a9d 0x42fe40087d30ffe 0x4c404b827f2165) (w 0x4c61388d7e812f 0x4c413fc6752175 0x2df464441319cbe 0x397c09890b704de)) (q (w 0x20243c390bf012e 0x144433a8c291e9a 0x13d427e850d0a1e 0x3acc293852b0a52) (w 0x4c63718772812f 0x1f4c40087ff02b6 0x4dc75787da82b7 0x4c682d813084df))) (q (q (w 0x30a6448889b1385 0x13f43f687e11385 0x16e628885b89913 0x32c07384b30f19) (w 0xee424f8aed0e42 0x130403c878505d2 0x13f42888eb31d5e 0x1b8c5c7905a95db)) (q (w 0xba42ee86651a9e 0x19d457687e30f2e 0x3acc29484fd0982 0x1e1a576c09706ea) (w 0x144433a8aed217e 0x143c1a98eb309fa 0x2c0214aed8b72 0x270a5c7c5591386)))) (q (q (q (w 0x2e3c0af88b71f1e 0x3d24287809715da 0x13f40da4aed8a22 0x397e28788b6971f) (w 0x3d362888ebf0121 0x3d367a68e5f1385 0x2a82859c2011541 0x2e3c5768f4d0662)) (q (w 0x19d4288850d09fa 0x42fe371830ea177 0x9f425485f720b6 0x90409582df0542) (w 0x2bac05d824d193a 0x19d485990bb05f6 0x14ac27e850d0a1e 0x2e3c5768eb30a4e))) (q (q (w 0x10419883270a22 0x2ad2254c0971e9a 0x26c71f8271022a 0x3455082fb02e6) (w 0x143428786750952 0x14ac27c84f509fa 0xc9c2888b8f15da 0x25c7a680410662)) (q (w 0x173c63f88148083 0xdd4198832709ea 0x3d340208511100e 0x1062888f49012e) (w 0x25e747826f10f9 0x3c04dc9bd1d15 0x2284519830c822b 0x2874371849d07b2))))) (q (q (q (q (w 0x9bc50986af0d5a 0x6cc260850f06a6 0x143427e80410a22 0x9be5d2819a82e7) (w 0xf6413781371f5d 0x239c7e743759ece 0x1304287817306ea 0x13f402085110366)) (q (w 0x239c7e7835286eb 0x12a627e85110a1e 0x270c2e78c470f95 0x3543e387bd0f7e) (w 0x10429483750952 0x42e404843758a1a 0x1444294850d06ea 0x270c6238ffc86eb))) (q (q (w 0x14a41ba88f71162 0x19d47e443758a1a 0x143c1ba90130953 0xc3c3dc43758a1a) (w 0x2d9430a8c328a57 0x14a428685c30166 0xbec2c983750406 0x4dc331481586ea)) (q (w 0x28bc75283d904de 0x6cc120811f1ffa 0x9fc4f3815e91cf 0x143428788e7048e) (w 0x13f402085110982 0x9fe40a837505f6 0xbec13f861504b1 0x9fe1ba82030a1e)))) (q (q (q (w 0x27414289e7057d 0x15242fb83f90146 0x34aa04ec6151706 0x17c6788a131276) (w 0x1c6c04e824b023e 0x13f402085110366 0x1434287837504fe 0x2a7204ec67509ea)) (q (w 0x14a42a4809d0cd2 0x13d4286850f1706 0x19d430a85031386 0x202a04ec3750406) (w 0x16dc04e415b82b6 0xdd433a86150a06 0x218474d887c813b 0x56c0b987e711fa))) (q (q (w 0x3f9466c811f0542 0x6cc293850d0cea 0xdd427e80410a22 0x274287827f06a6) (w 0x23fc647886086eb 0x5cc3f387c311fa 0x47c79f815b012e 0x14440d9850d0cea)) (q (w 0x9fc1a984fd0082 0x16de1ba809d0a1e 0x5cc509893b0b39 0x10428881b30a1a) (w 0x167604e827f09fa 0x1f0c3dc81310f59 0x14342ce80d51d6e 0x13f402085110366)))))) (q (q (q (q (q (w 0x274287827f06a6 0x12741748ba68263 0x1f0c3dc87ad07b2 0x6cc06580d51d6e) (w 0x225a2cec09706a6 0x4c42ce81730816 0x13f4260850f0a22 0x143404e827f0082)) (q (w 0x56a0b9c5b706ea 0x1ebc40088190566 0x41b4450415b8366 0x56c09881731266) (w 0x9fc1a9809d06ea 0x144433a84fd0082 0xc32020c50d0a1e 0x5ec3fa809d85d2))) (q (q (w 0xd4c57386ad0dc6 0x4c615981b3012e 0x2b9c35686e30139 0x129c4fc415b86a6) (w 0x275c43b888902e7 0x1fca13fc6750082 0x9fc0ad87e102e6 0x25c33a804113ae)) (q (w 0x143c28681310366 0x222a098c2a10a22 0x17f456287f5180a 0xb94519866f1e46) (w 0x10433a81310616 0x1ab437186b11296 0x25c287835315ce 0x4c628881b30a1a)))) (q (q (q (w 0x113c1db863f11b9 0x333472e84a1085e 0x27443e415b87b2 0x354098815b0fce) (w 0x1ac44ec86af143a 0xd4c57386ad0dc6 0x6cc28680970a1e 0x3540ad409d8a22)) (q (w 0x1ac44ec86af143a 0x4c6287835315ce 0x151c0b9ca8b0861 0x4c44508fc519e2) (w 0x1044eb809d112e 0x6cc28680970cea 0x24fc3e5409d8a22 0x19d404e87bf0b9e))) (q (q (w 0x170c742409d8082 0x10433885cf0367 0x217213fce8b0cea 0x2a2c5248da51cd2) (w 0x2d2c28688cf11b6 0x21aa1bac0410cea 0x24b46d28a491cd2 0xdd42e785c311f6)) (q (w 0x143413f8b4b04fa 0x19bc2fe850f06a6 0x9fe33a80410ce2 0x173c54590ad19e1) (w 0x1f8c174889286eb 0x173c1ba81b28817 0x143404b827f0816 0x144433a80410ce2))))) (q (q (q (q (w 0x173c2e188868367 0x10433881b310f2 0x168458d41b38cea 0xe3c07280df00a2) (w 0x418450982cb0942 0x20bc35686d71366 0x236c1ec87e3036e 0x152c0b94051919e)) (q (w 0x3e2a0b9c9d71b4a 0x144783427f8912 0x143c1a987e3036e 0x146288850d012e) (w 0x1b6a1baca8b0601 0x39c54d823f1b26 0x105c07d8d8a871f 0xe3c0db886b041a))) (q (q (w 0x3ff475283d90fe2 0x19d40b983750a9a 0x1442e782e506a6 0x143404b850f0082) (w 0x6cc172809d0a22 0x173c1ba888680a3 0x6cc020805110f2 0x1441ba8cf080a3)) (q (w 0x2172028c0410366 0x1c845a284a10772 0xaac76441b38d66 0x6cc375830b20e6) (w 0x39a47fe8eab19e2 0x2c141e98701036a 0x17dc2a482e504f2 0x185460a866f0a06)))) (q (q (q (w 0x170c2e48fc9214e 0xd4c33a804113ae 0x144428680970a1e 0xc02028c051013a) (w 0x1040288671152e 0x24fc51740518cea 0x14402085110cea 0x2a6c5448d5680a3)) (q (w 0x19c204ec7550db2 0x56c7fe41b38b86 0x143c1a9850d1d4a 0x1ac44ec86af143a) (w 0xe3e5458f6686eb 0x56c253ca8b1fb9 0x143c1a9850d071e 0x1ac44ec86af143a))) (q (q (w 0x3ff20adc3750082 0x1040ad8147094e 0x51c530415b8a1a 0x144428683759066) (w 0x6447318856871f 0x19bc13e828302ea 0x275c8538d8105fe 0xe3c83a819b0362)) (q (w 0x104286867502b6 0x144288850f06a6 0x250c0e0878282b7 0x10ba1c7c7b90f86) (w 0x276425084a7876e 0xe3c35786b1143a 0x1f0c3e6814707b2 0xd4c286815b0f7e)))))))) (q (q (q (q (q (q (q (w 0x3984218415b8a1e 0x1d642e787cb1516 0x333a1c7c7bf13ae 0x1384203859d876e) (w 0xde41bf86790e4a 0x1c5c39084a114e6 0x1f340a383d9071e 0x1efc3e187b10f76)) (q (w 0x47c07280d501be 0x146c32b815b0196 0x5f428880410cea 0x143c1a9850d00a2) (w 0x56c8588a2e82b7 0x56e28880410a1a 0x56c1c7cd0f1f91 0x1044eb850d0a1e))) (q (q (w 0xe3a0adc0510cea 0x19d402089d70a1a 0x1e421c7c50f00a2 0x1b3a270c1bd0376) (w 0x1f340a38e73013a 0x3eac47f409d8f86 0x8fc4f181470776 0x170c56a8db68b43)) (q (w 0x23f44508ea5028e 0x143433a84e10b42 0x6f409844e18082 0x233c449883311b6) (w 0x10433a809d09c2 0xd4c7ad838f155a 0x1444286815b0a1e 0x28bc78590aa813b)))) (q (q (q (w 0x202c3d788171032 0x56c020850d013a 0xe3c288850f06a6 0x4c614382bc813b) (w 0x6ce33a80410365 0x13863e182a9112d 0x6cc2a6901f1b49 0x6ce04e838f0a1e)) (q (w 0xc9c196858f2131 0x1044eb81310366 0x27430d815b0cea 0x3c6c55f86188367) (w 0x6cc333817307b6 0x19d402089d70a1a 0x5ca0d9c09d071e 0x19bc17f81311c2e))) (q (q (w 0x27402086750366 0x14340ad838f00a2 0x170c65a8618813b 0x1dec2e7888707b6) (w 0x21dc33a804113ae 0x221a098c09d10f2 0x21e428685cf001e 0x10402886751a1e)) (q (w 0x5ec5dc8ccd1112 0x6f4098834b1116 0xd4c020867510e6 0x143443e87ff0f6e) (w 0x1444287809d1d6e 0x19d40208dee813b 0x4c6028809d03c2 0x56e44b81c10f35))))) (q (q (q (q (w 0x4520bdc00f1379 0x2fc09841b38a1a 0x6cc028809d05fe 0x2df47d882dc80a3) (w 0x19d44eb8f7b214e 0x1444607809d8586 0x4c602880410a1a 0xce41a5c2331839)) (q (w 0x19bc16e838f8c3e 0x15348538e8b05f6 0x22a402889d70b86 0x1040b981311996) (w 0x2722d0c6750a1a 0x143428885a1152e 0x168602886750082 0xb742a688bf071d))) (q (q (w 0x45417d8a8b0cde 0x14346658173214e 0x14433a804113ae 0x4c62d085cf0262) (w 0x225c47f8bc10f85 0xbec04e417391c2 0x1444286804100a2 0x19bc30a809c871f)) (q (w 0x14342888131071e 0x10602886750082 0x14640c845d0f5d 0x15f204ec44f1085) (w 0x259c44941318b5a 0x168615c8b84871f 0x16de33a827d1d71 0xba409a84170395)))) (q (q (q (w 0x32c3fa888b1146 0x1fd444581350336 0x23fc26484008c33 0x143c28988dd121a) (w 0x18644378b4506a6 0x18663fa888b026a 0x199e48681d90f51 0x10aa334c5df18c1)) (q (w 0x1c964ef86cd195e 0x27e4767827904a1 0x192405242519e46 0x7443dc40a58a8e) (w 0x1fa23d8c7ad0f8a 0xd7420648158392 0x239e1118ee691c3 0x33e249fcd0d1579))) (q (q (w 0x2f944e8496792fa 0x209a4f1c6430b86 0x335a544c1a902a2 0x226c448879111ca) (w 0x1e543d088e49543 0x2a840de81c10f06 0x2ab62ff8d569543 0x2ad65838ddb0671)) (q (w 0x128255ecbd91321 0x131c7164ad5828e 0x275c8534aed8982 0x2c1e22b842893af) (w 0xa7a58dc15b1015 0x20625a5c5591c7e 0x24cc47f87cf1c96 0x6f440c4b8591de)))))) (q (q (q (q (q (w 0x24ec4a14b8f8f9e 0x2e9e1508ba598ce 0x2b9a5dcc0071a85 0x2f063e8881b1fe6) (w 0x324a5f2c0051a89 0x2ba478b80a70146 0x211c5bc4c1584aa 0x33e4699851e908f)) (q (w 0x30ce1108dba96f3 0x410a623c5cf0fc5 0x1bb432c4c618bfa 0x19ea32cc71913be) (w 0x2a5437184270f02 0x323e07d8bb8884f 0x11340b2816b1a81 0x544399444d95ca))) (q (q (w 0x26ac6334ae582a6 0x390471e8d6e993b 0xf3c1f38b3a995f 0x332e087847514c6) (w 0x6ba66bd0091675 0xb5c14f4cd982a6 0x362c003803518a6 0x241a098c5ad0262)) (q (w 0x36e462a45ad9fee 0x8346e18d8b006a 0x35061388b7c9a67 0x350e4378cf71b41) (w 0xa7a6a2c2b31a79 0x33526a0ce191a82 0xa5a6c9c1dd0a22 0x92c78b429783ba)))) (q (q (q (w 0x35061198d409b43 0x6c40ef8b9b10fd 0x3d45ca81a49737 0x354628b8d50972b) (w 0x1f7c3c2814d0fe1 0x16246d24ddb8faa 0x66c03a8ecc9bdf 0x13045458de89c5b)) (q (w 0x398e17e8e349c97 0x127c361837f0439 0x1b5c4d981ff0596 0x2bec6b986e30c0a) (w 0x7fe0a082f70566 0x16244858d230889 0x17444998927191a 0x193c47e8e4503fe))) (q (q (w 0x230c48d89191092 0x228417b817d125a 0x1c1433b8889126a 0xcec5c841ff8f9a) (w 0x36c1569097051e 0x37c4557901c888b 0x3be455746c38a1a 0x1396286847f09ca)) (q (w 0x2282496cc1711d9 0x301c7524b91861a 0x3a6e156828e9d1f 0x17145bb8233073d) (w 0x36c70f886c873f 0x2c3431c4e1f8196 0x3ace33a82211b22 0x205c75bcf4f11b5))))) (q (q (q (q (w 0x1ac2cc87489d73 0x60c330822b0096 0x1b9435387770097 0x1b945c8422b861a) (w 0x3ffc6fd45998362 0x1fcc48584d91142 0x161423586b89d93 0x2041dd806b177a)) (q (w 0x1a4c46081ff0076 0x1f341598afb0dd2 0x20201dc9351142 0x1dc09e8139007a) (w 0xec11780690b7e 0x1b5c3bb86930cc2 0x1b8c37286e90c06 0x21241598afb14a6))) (q (q (w 0x222417989191182 0xee45087cd126a 0x249c32f85fd1da9 0x246c2cc85d10eee) (w 0x1e9c0d8803b1266 0x3a942c9851103be 0x24d444482f31d72 0x425201dc7f311b6)) (q (w 0x1a61dd803d88ba 0x144401d8c251c89 0x24b201dceb91d4a 0x193c227870b17da) (w 0x3914267853913ea 0x246446084c109b6 0x1ae28887f3126a 0x8bc557814111f9)))) (q (q (q (w 0x180c2278bbd0a72 0x2a7449982b31716 0x340c32f85bd16ee 0xf141e083b300d6) (w 0x277c3bb803b077a 0x1b8c37289270dae 0x22843d3830d0ba2 0x230428881df0f9a)) (q (w 0x236c0d888c31236 0xbcc75c8ea50b26 0x3b243f989351112 0x2c3201dc9351112) (w 0x2a5a035c2210ca2 0xbd445040818956 0x1b5c3718b9083ff 0x1a2c48543c18596))) (q (q (w 0x41fc18783cf0dd6 0xcb42608e6910da 0x2a2c4938bbb04ee 0x174432180b317b2) (w 0xef42ec88db1d4a 0x12ae7b388a11236 0x249c54e861f1ec5 0x17442e186430166)) (q (w 0x230c48d88db1d4a 0x136a2cccf6709b7 0x22847b38a330956 0x24d416183c105ca) (w 0xae414d41ff83fe 0x136e33a8cda8783 0x147c170854d1df5 0xaec7c545bf8cea))))))) (q (q (q (w 0x113c6f384571266 0x174449346938a36 0x145c4768f670d26 0x205c288890b11b6) (w 0x33ec45046939d6e 0x3a9447e8eb31112 0x14542e889270b12 0x236c288890b078e)) (q (w 0xaec66f8eb7102e 0x174449385891ece 0x41fc45046b991b6 0x81c1cf886d051e) (w 0x2c0c19d857b1452 0x162435c87cd1c3e 0x1cd436a88ed0cea 0x17444938f670a4a))) (w 0x236c1e386931d4a 0x205c28b85111216 0x6b99d6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8486502173637977514081),(4,15302295687),(7,129207583326388),(9,15302295699),(11,80273610948624),(20,554663636047047513434815135892),(22,13423009929),(23,6973684503214724161686),(29,9298248986524824862834),(30,12618117929805699014681),(32,16980386015),(35,76473487377727441545355410),(36,2535548817783202240660741470543901),(37,63144090313623758366330402801736433681),(40,9150296712869919252510),(46,66497856824778177679360139),(47,16308748318),(51,133605495619799),(52,12618117929806302994457),(53,134705946517685),(55,86871888109601),(56,136129065544266653944101787685919234596870),(63,23576488605835282576654342),(64,76473782525632072283234459),(66,69521647356570215791648968),(67,708186330525489717430808944659),(70,14564114486),(72,1013431425616298014),(73,2028471242300489109506482273075206),(75,8043618172539943247899),(77,1917108),(78,12987485177736650776608),(80,7896012694752607789190),(82,1094503917570711699),(84,116010826260627),(85,376371555339248590555829215256),(86,69289822828910869351608530264234631194),(87,139104932315166),(88,126034796605192810220724249),(89,139104597401788),(92,65289927079803932852248712),(99,123155906150433),(100,995394484165582994),(102,1058448728715944075),(110,1135043461780512846),(117,986406528176349318),(118,118477903405421912725274630),(130,64986920965243517267132554),(135,16309280983),(136,8412679168549207654552),(138,14967062708),(143,963870386419859479),(144,9150427321111833264248),(152,75869024445398830084874406),(157,123155503390753),(166,145656971797817566969107077688709546737681),(167,1825580289944514897476308764278790),(173,119852807495711),(175,139103657795805),(184,75566055066678583721443484),(185,113648177610738079072419930),(186,4462669911486872350414054800654482),(187,1053922586415644751),(189,122610177704015),(195,8228243255208392794269),(196,66800604784014498437742731),(197,106394770402113081544810528),(199,66498447071048940483936403),(211,8191075032089131925643),(217,15101321396),(218,10604478497),(225,123155906789409),(229,16644882552),(234,53330609184793),(245,80273610948643),(250,873790146729820294),(251,873792345753075846),(252,8670843511388631089286),(253,124804368777350),(255,8928737574471355072538),(256,873797843311214726),(258,1867956),(260,1751956332824813574),(265,128652659474566),(267,113652309244507546731610184),(270,1342130966025822218),(274,1058449279075737739),(275,128655344099466),(276,2332739577330310856690096788619295),(277,2535529001070945684662935194124305),(279,1414190210337841178),(288,14362787926),(290,10604134430),(296,1139547611231650008),(297,1121499123901980838),(299,2535600816706162261670368614023197),(300,604188189827517873662702608565),(301,8965964399369407094918),(302,859166961513258265664530341919),(303,1089971177462849682),(304,1089973376486105234),(305,1089973376620322962),(309,114859759342597481028821024),(311,27808651527870649867649046),(319,1121523315909263513),(324,85767208820764),(329,75264155684704996470218931),(330,123155906756641),(331,123705729720474),(338,136354878693581),(359,9187577560622870315190),(374,1121523315976642774),(378,4611978784841578840090),(401,1126033512673779925),(402,14794739153262386675778),(404,37783396492986988307562525),(405,1134992873239355453),(415,626472621765747737291415683266),(416,70125962426643834552836167),(418,12027736546106405347334),(420,67103352950441143818174599),(421,127008761258155),(423,117661167575174),(424,126457260597382),(425,14362820694),(432,127243279833567804797796360),(435,8597218688323234226386),(437,1135044011537080521),(438,123155771932705),(442,8043618172533433688091),(445,139103456174267),(446,1585320401323024416),(448,12175328513094859710474),(451,16913350780),(452,119860459298954),(453,75566497802060347382907018),(455,86871619780641),(460,3579082725450198745120),(463,9224493562370111152295),(464,129207449002171),(465,1126029114627170474),(466,9187573047676252905653),(480,1121496924475826326),(493,1139547610426384589),(495,9335052420824926757018),(496,76473708734158224930390204),(497,12470512453668838203410),(507,599232500440088166436014022856),(508,981902380739747986),(509,5071201634622283518270374233129098),(510,1089990970819895442),(511,1089990970954113170),(512,3579082731498452025370),(517,85767141957691),(518,16617236399593237087901235419493253126),(519,1693488165703065656),(523,571983612040409045366091284506),(525,1135043461982863577),(527,8412719703145078669462),(531,3579439765654531617179110517549393493321203744),(536,76473782521133422001995956),(538,119861331779735),(542,66497856766229733121884193),(544,8523413698176286384262),(546,6937351677399448699159830407340057),(548,1094500066394595482),(550,601708682971479262575478431894),(563,37783396411922745173434393),(568,37782289539703984942719001),(575,75264044999740254395580576),(578,73449401725068868234485894),(579,123707608785053),(585,571996609764109550677863374870),(587,123710025154646),(595,12617964804670193491990),(596,8966144563148060541108),(597,9335142487318439280672),(601,1059731987518848873676346228762),(607,619043167846117597221368316050),(621,9335174020214560358581),(622,14362001441),(623,2211030263823540322784191168659484),(624,981868287690743863),(625,75868618603524459457110210),(626,9187505493132153733280),(629,1139544312226996437),(630,8412710713539151020189),(631,1139547061408719053),(632,616563959642325039907743432736),(637,15302410420),(639,9335079443521531822237),(641,137455330025667),(643,5940567732800946135104),(644,1126033512673812693),(645,1116992767508553759),(655,129205234262170),(661,1441235447400628248),(665,15705071695),(666,626470808561485763232447086753),(674,194620672491619),(676,15705358563),(677,16242229475),(678,16242262243),(688,837722862441324602),(693,4464575984432851640345),(694,128653330079772),(696,309502843506551433487194472470),(700,1040455769877454919),(704,2454431560583041301546289728946210),(705,8744815164959368052930),(707,1621353597059530792),(710,9150548930945954291766),(712,1053965463408877599),(716,9335142486768683819122),(717,599232500440088165882096926854),(718,103367400738063698075705419),(720,1121523313090437255),(721,13356465085861937627178),(725,9224493566768426270901),(726,8486511163792654278743),(728,1126029114627145908),(731,1139533316036698293),(732,123710024925242),(735,73148572416389388388753562),(736,1819514179955556396),(741,138554371817693),(742,128658297323616),(745,213862125977678),(757,1917123),(758,124809670983889),(760,85766269313055),(768,13872496542212319518776),(771,13724918087124272185396),(772,584378731273534541975605698589),(773,921139219441970303187357696050),(775,9224493566767822184658),(777,931007081019835655304376189044),(780,708176664100139236426242064415),(784,1135043461982863572),(785,74962440810696296556298390),(786,1135041812513849533),(787,76171551124784806201032882),(789,684600475647664144),(799,139104932790350),(812,849264650346164774728439889952),(817,15704752156),(819,1117015860943790113),(820,1135044009792184435),(821,76473782584179418134610125),(822,11807033228536776048672),(828,14351864145614343323654),(829,13651153631026661179442),(830,14499438098204019736582),(831,8670987650769452613770),(832,4125806661722910743014263376384913609589063714),(833,14942159955973048975366),(834,15089733908562725388294),(835,11806461178467179749408),(836,3449143),(837,1932097572630560800),(838,3547451),(839,123314123386405015691821122),(840,12483723322),(841,133055873171545),(843,3219733),(844,3318037),(845,8965959840787150921751),(846,15033663521),(847,3449113),(848,3514649),(849,3547417),(850,1004402778501988382),(851,3416349),(852,3514653),(853,3547421),(854,3383583),(857,3514655),(858,3547423),(859,14499591248083033849922),(860,9187568542420377534481),(861,2028448957264014187371642338213922),(862,12550717579),(863,3186983),(865,8412728727937257570457),(867,3350827),(868,37783396492986988307603485),(869,222108463185998),(870,3383607),(872,209461327659064),(874,3547447),(875,3383611),(876,3416379),(879,14020088512500852293692),(880,80273610948675),(886,3547457),(887,129757875871910),(888,9187568539678109270162),(889,963220717485135060304172531784),(890,127558852821175),(891,940939006552453628518105317402),(892,14942313105852063088706),(893,15052993570294320398402),(894,711649014735487006),(896,9187505488183814619320),(897,1035908187906162790),(898,133055806062625),(899,3187019),(900,819718359335002163),(901,3187027),(904,188570606698528),(906,284755528881373903497283764246),(907,3514711),(909,1139547611231690973),(910,1292583126337929242),(912,3514715),(914,1022573837773095336522956595222),(915,1121523864993988761),(916,702641815480746012),(920,1589839395187032124),(921,1116972981198831736),(923,1053922586415644778),(924,26296350451642499535708185),(926,8276139231400080858977336694308914),(929,3383659),(930,32947139636544433371283490),(931,8523395679932774555783),(932,4021867631413578522634),(933,15033024545),(934,122408203798455938494070850),(935,69823509818040105039192202),(936,11585118278274758623261),(937,6789122479188201341062),(938,3416435),(939,3449203),(942,564567761451555793583455404230),(944,9298280538115193675984),(945,16980533470),(948,36574286124867380446691360),(949,16309248159),(952,15302295731),(953,11806208973589243494429),(955,3416445),(956,1950089428668399638),(957,15436562490),(960,3383667),(965,86441553801710807428620317),(984,1008892088638775320),(985,684627416971264024),(1003,122060489023623),(1010,126456051654710),(1021,1126033512673747122),(1034,8264843959344669401113),(1039,819735405792378934),(1041,837749804301860922),(1043,80273610948672),(1044,1135035764461666505),(1045,1139513522008613021),(1046,66497229585940075653529739),(1048,80273610948686),(1049,981886983951990811),(1050,14362771542),(1052,981864992377716826),(1054,1008886590141939808),(1055,1126021967399051459),(1057,12987070831177367224352),(1059,4543789635498434097596882393235481),(1061,249111617477254935836288426313509052342298),(1063,16617114724944771795730637837180223498),(1065,16912908412),(1071,284755528844466904000756973590),(1074,1094504467595583690),(1085,9150593984536695742522),(1115,1876182),(1136,136128400686889749762659555718424179056646),(1138,8412728729586524987545),(1139,129207314784395),(1141,284755528844462396549617623062),(1144,2398342465051947122705),(1180,1026942225639678146),(1181,2629919),(1182,11843057410895304146969),(1183,564568668182777955658795049117),(1184,11437373169657520209951),(1185,10551947470165694996502),(1186,5801383230797183359292692140400662),(1187,238048629948448),(1188,8782835536162544072894824801624089),(1189,3449209),(1190,3088705),(1191,71334297747797115429912608),(1192,1094503917638443206),(1193,1094495120471548102),(1194,29319698112917294823981078),(1195,36574286124865180886564896),(1196,15704121408),(1197,26599578080260235488083990),(1198,13909362977973501091862),(1199,2892091),(1200,207262304370720),(1201,29319845736440270149992480),(1202,137454793089219),(1203,73450914385104508235628678),(1204,309521584070549424160954171448),(1205,15772115110),(1206,101167351931015),(1207,86441553801713007995387935),(1208,117269494288329120636485649),(1209,1058439931279917086),(1210,455617246170867498827846516767),(1211,999887088878035079),(1212,15033679905),(1213,871575682010008341325995057232),(1214,8965991420966902775942),(1215,11437526296992653131814),(1216,15705350223),(1217,1441220604597854264),(1218,1117015867252736089),(1219,12617969311018801094687),(1220,2629947),(1221,1445688469694595114),(1222,309514328670813196232205615135),(1223,995363693812990016),(1224,139103993397456),(1225,1121523315238174873),(1226,1139548160450642122),(1227,309521584070576447957808676896),(1228,1715924790516776992),(1229,136905573990601),(1230,1139513522008596634),(1231,999917325514956953),(1232,1292580927314640918),(1233,963850593868234838),(1234,8302003194510626160776),(1235,13688047119174080364604),(1236,3514721),(1237,2892097),(1238,1445708812874547232),(1239,1013431976446206112),(1240,37783396492986988710068253),(1241,3383643),(1242,2892123),(1243,2842939),(1244,2580767),(1245,37783211917454912755327005),(1246,15704948815),(1247,1134987379708313724),(1248,6862904954082770862138),(1249,9335079445721964413122),(1250,1589806406549372957),(1251,36574286156372784414244886),(1252,36574286084320138514333728),(1253,238048629981216),(1254,2629943),(1255,2398328961400494620694),(1256,1139539913509388492),(1257,2810167),(1258,8486340029207381065789),(1259,139104999932083),(1260,3449175),(1261,75566534745091940000940241),(1262,26599578080272879938953242),(1263,3383639),(1264,3088727),(1265,1139539913509413082),(1266,73450914551757489952866442),(1267,127005875388566),(1268,9335079443522806939842),(1269,9150593984536427307062),(1270,2892119),(1271,1121530462063755417),(1272,1117015865104793657),(1273,999901932352168075),(1274,14315123807345938333762),(1275,11621863147636018077725),(1276,1139547611231617208),(1277,9187577550726460014753),(1278,16980361403),(1279,1126033509586452651),(1280,75565981279710536294424733),(1281,8264983612170240573536),(1282,15302295718),(1283,1035948325248360595),(1284,842260551895662682),(1285,999901932284985483),(1286,1022419930287661190),(1287,129758144315579),(1288,18136064262251954405949466),(1289,86446239720617418101612566),(1290,5829855740962542395422),(1291,1094504467595583658),(1292,16980361435),(1293,85772108046369),(1294,3416411),(1295,27506309415048039130251290),(1296,1917157),(1297,1135044010932404326),(1298,12765664863547799822362),(1299,824242854582894678),(1300,127558852591799),(1301,15503646890),(1302,15436333086),(1303,15704768542),(1304,1135009371148263485),(1305,8929061886975671803965),(1306,9298212941231439749181),(1307,15503745190),(1308,136904835317790),(1309,15436791894),(1310,1139540462862303349),(1311,127008761372807),(1312,8486340030308973068315),(1313,16711983288),(1314,842274297670262931),(1315,1135030266030686301),(1316,287236849089221411937397956634),(1317,3039553),(1318,986375740105891990),(1319,968361341596418201),(1320,37783211994006760236449824),(1321,37783211921949166198521888),(1322,3039543),(1323,8191075032089131925651),(1324,138554371817676),(1325,1126002723596443802),(1326,37783396497499936803749944),(1327,1116992773749678110),(1328,119852807872543),(1329,1026944424327389378),(1330,1693481561117065272),(1331,1116994974383554617),(1332,9298275992726473170974),(1333,1117021357562339383),(1334,26297162157928486757777430),(1335,128655344058506),(1336,1116976274834137143),(1337,12765561280206010277919),(1338,1950127362490720288),(1339,6863008486290155315225),(1340,999917325447807123),(1341,14630469663),(1342,1126029114626760843),(1343,1441275032503779360),(1344,1441218405574565920),(1345,842259452384034894),(1346,139103993348266),(1347,1414162721943117850),(1348,549693740342265190275968188480),(1349,139103993299125),(1350,819742001720664094),(1351,136352528539703),(1352,13651108582383788974135),(1353,1121520017039089872),(1354,309519768837001462063827255318),(1355,1139548160517701813),(1356,128655344058523),(1357,11585073225236054728730),(1359,12214255647),(1360,1013431972485406751),(1361,571983611118188938019704406047),(1362,616563661211475943816483635394),(1363,1292596872448065618),(1364,1693481561116835896),(1365,1396207697464320022),(1366,916113412467674390415538610231),(1367,8412728729038447247554),(1368,702630265642000443),(1369,999917328870465671),(1370,73450914551760238665105602),(1371,73450914551760239202132155),(1372,8412728726839155589314),(1373,85768417058849),(1374,9335110974768116465852),(1375,9187505493132019597506),(1376,1094498968963571890),(1377,4612172457769041354808),(1378,13872496542762007986201),(1379,15771943051),(1380,9298280542513307254996),(1381,120407261962379),(1382,1094477526070509718),(1383,9187491965288492294297),(1384,1094477526070542490),(1385,76170628670473784838586524),(1386,12765556771658043711519),(1387,1139548160517677269),(1388,8966176092743229816966),(1389,3579082729848245288992),(1390,1139544861244612796),(1391,170978420654112),(1392,1292581477406097430),(1393,15436316700),(1394,9150301219222755262584),(1395,10551929440923711389721),(1396,1094498968359362743),(1397,100617461899411),(1398,8670784919508599136320),(1399,2028466290842674116885172300431366),(1400,1013431976714698841),(1401,1292566082363932698),(1402,999887088878067851),(1403,9187491980683735875734),(1404,75566497802060897743159500),(1405,11806479192865420607517),(1406,819690869933482009),(1407,986391685037965471),(1408,1116992775226138681),(1409,29319698144468883111936022),(1410,8412728726838417309849),(1411,12618117935304398225478),(1412,27808651527885493341773846),(1413,873801143523885190),(1415,10551803340134145040406),(1416,16309272763),(1417,119853277724705),(1418,716156463526002742),(1419,1013428677844271264),(1420,29319845736440270149648410),(1421,119857371365409),(1422,1121523865061081240),(1423,1121515066753458342),(1424,4612122915974116999197),(1425,1396214294534086678),(1426,16926990841650492131721238),(1427,8966176086144348250251),(1428,12987052816778052313120),(1429,8966176093294126874824),(1430,16309379294),(1431,8486213926217247629345),(1432,309517654397557380915957006361),(1433,1053965465221079073),(1434,309520072655047512639608127520),(1435,1089999768187879590),(1436,10201391128),(1437,8486502191785355919560),(1438,1121530462130856089),(1439,1022417731398590602),(1440,118208171557014),(1441,1562802403186180128),(1442,10551929453568162258970),(1443,2515308503280075497729613917339700),(1444,86744892187379471762055193),(1445,1049441529796804758),(1446,1126029114626105387),(1447,1040455771018903687),(1448,9224493566767821938869),(1449,1044962122311319761),(1450,136905574113496),(1451,1139547611231781084),(1452,114857140382371156335493180),(1453,9224493566766748197045),(1454,10603839521),(1455,284755528881373903497284157510),(1456,1126020315916681355),(1457,1135044561695826115),(1458,139104060203114),(1459,981834201152364573),(1460,8191178618729053544595),(1461,999899733328912537),(1462,1697892797673570336),(1463,1139544312227045589),(1464,1126029664987136075),(1465,9224462010781151740043),(1466,12765556771658379354138),(1467,136905037242576),(1468,1135036311264264346),(1469,101167352135815),(1470,15302295723),(1471,32040223802813787805122570),(1472,139104597401693),(1473,75566866831521262576779476),(1474,6937198175856412664564704217071704),(1475,262474119589653374185372729350),(1476,118208238706823),(1477,71334297747781722267123744),(1478,96718677800160054364004384),(1479,9150296712871999447073),(1481,127000640020519),(1482,65893320078456071998611591),(1483,1094475876803010707),(1484,75264635322574957228515506),(1485,871566008648087541979649007674),(1486,1121529913382019285),(1487,9298276031216494215282),(1488,37783396492986989851140125),(1489,309521584070549423607439925273),(1490,309512515282083774287235506198),(1491,458075596825053846703043764246),(1492,1558296054712623130),(1493,63145348291007673556275872826944610333),(1494,1292568831210225696),(1495,1540340479806816278),(1496,9335178535359059812509),(1497,12618009843415447429145),(1498,968375087236817043),(1499,12618117929806504124441),(1500,1089973376687194247),(1501,1139548160517415093),(1502,32947139672586426409041964),(1503,63140865388218089759925032312006836290),(1504,5801393134317497642352485331558432),(1505,999899733328912519),(1506,7626953570371634206016490371997718),(1507,86447125038229973073846298),(1508,1855549571292463129),(1509,1292599617871151129),(1510,123709487833241),(1511,309521584107429388863228280864),(1512,601707171482019217629267410998),(1513,9224407989576258773170),(1514,114857140314784724117061689),(1515,12765709898993713274909),(1517,76473782579687914410311892),(1518,1126003273486254131),(1519,3039579),(1520,71334297747781722267156536),(1521,1121529913046163637),(1522,128655344197767),(1523,103916131229862),(1524,12986944727638820380743),(1525,37783175050993312446734415),(1526,16778977439),(1527,981904030141407378),(1528,972895731106177177),(1529,1666456664415027250),(1530,118208171581593),(1531,15033630753),(1532,1139534415279677597),(1533,11806461196059701379097),(1534,73148203422957272563351750),(1535,127008761258182),(1536,127008761372873),(1537,126456052400262),(1538,11806208973589243486237),(1539,15772401851),(1540,12986944727088460570656),(1541,15839338695),(1542,623996742166823858302160109778),(1543,1139547609687875765),(1544,129208119910539),(1545,1044962121573015718),(1546,75566829861467523177210039),(1547,846853145309220565352855535686),(1548,1585320401054588960),(1549,15772377247),(1550,127008761258150),(1551,129207784661197),(1552,1135026959375114318),(1553,15772377303),(1554,15772401883),(1555,74960558977053760920043654),(1556,1139534415615557696),(1557,299610809352780439751368302624),(1558,73450951463264434129682626),(1559,9335065932174169153696),(1560,75566792792319196128297106),(1561,129208119943303),(1562,139103993274569),(1563,1126003273486278795),(1564,68917073752787110040453280),(1565,6369280803736230665563365718851643),(1566,118208238706838),(1567,8412728728488422949024),(1568,73148535482366097423524041),(1569,12618662935181008764995),(1570,5071201634622283522776726666641612),(1571,10469859356),(1572,1094477526137757862),(1573,1040450275608092807),(1574,37782916796570231252451357),(1575,120407261962397),(1576,1139548161054572749),(1577,8929061901822569136274),(1578,8929264565456209174663),(1579,15385102504420222361626),(1580,9187505488733838868674),(1581,1044962122311344342),(1582,9187505488733100589209),(1583,76171514204268464082493656),(1584,74051171000361621890990112),(1585,1058472368484212870),(1586,134704335896755),(1587,11806479192865622130720),(1588,1441220604597854240),(1589,616563056637872164558351892637),(1590,9335178535359059812533),(1591,1121523313090666662),(1592,75566792796825545541599402),(1593,3579060207452397232153),(1594,1121524412534538294),(1595,1121529912375042229),(1596,1121515068766740661),(1597,8228090130622240235674),(1598,16980467934),(1599,76473229105300411766177986),(1600,37782510945687009954848800),(1601,87971600752663),(1602,129208187363533),(1603,1860037229746470986),(1604,1139534415615557660),(1605,626472924476854024459007885506),(1606,616563959642325039907743424544),(1607,1089973376687218823),(1608,1932097572362125344),(1609,1094477526070411414),(1610,963857191877664907),(1611,1121529911972421813),(1612,837756402579128347),(1613,128657893621839),(1614,13023964301730452537376),(1615,1121523865061097589),(1616,12215107638),(1617,5132063721132041249219137427275970),(1618,139104597401820),(1619,9335169523212271427798),(1620,129207784661131),(1621,13651153631026661310546),(1622,1008927827197239452),(1623,136904701673652),(1624,297140974714950986839901093940),(1625,86866720718865),(1626,9335110972568355045570),(1627,194068164837408),(1628,1392679),(1629,13423141001),(1630,12765583798204147130397),(1631,1282437145588709876344517400990511179273355296),(1632,1338782651207984607975840436797446),(1633,1666430276136091730),(1634,12987052816778589241376),(1635,1089990971155439762),(1636,1670883296013762582),(1637,616567590294190183953049723074),(1638,12618090910408166268950),(1639,12618090910408166268998),(1640,309521584070535900715876286496),(1641,1094477526070108243),(1642,8191178615430451536019),(1643,8486502191785355919569),(1644,999886538987978891),(1646,8080547694432385982598),(1648,8560316192426871554242),(1649,136904701657286),(1650,12765561280206010277917),(1651,8965959894120512446615),(1652,118208171556999),(1653,15704965174),(1654,37782510941183410327478304),(1655,3579064711051689263136),(1656,1916992),(1657,6715331001493094449206),(1658,563003285641371677),(1659,1116992773347090489),(1660,129205167079578),(1661,37782510941179012280967200),(1662,1094503917571096746),(1663,9297978754048064987190),(1664,14020088505352482938909),(1665,4612172457769041354784),(1666,8634076146022420242579),(1667,4464548965583463874585),(1668,7416487435122425118868),(1669,123615100291544634567647238),(1670,8412728729037172129949),(1671,9335178534809303949469),(1672,1126002723327918234),(1673,128658296979510),(1674,15436529718),(1675,10551974491763392094230),(1676,29319808829438021958082586),(1677,309519770017737215563648335942),(1678,12654903332112488210463),(1679,126035128903319903525101618),(1680,1139540462862303419),(1681,75264303285685782591512770),(1682,1094498968963309715),(1683,117653516181535),(1684,1103514961828012178),(1685,11807033199947460124704),(1686,571996609764109550677930729494),(1687,5071174398127919812001342900322442),(1688,2398346977998295793690),(1689,73148535500382694821781663),(1690,9261233907786281304210),(1691,873796744135131270),(1692,75566829861463123251609746),(1693,11437814554856864014358),(1694,309521584070549423609117614102),(1695,118209782366343),(1696,564559297568663248804192075914),(1697,41209759644251811781819241856537903136),(1698,309521584070549423609721593878),(1699,127005942538390),(1700,106662426919046),(1701,2398324448454615703574),(1702,981868288160776225),(1703,1441187618846122001),(1704,968361891486474387),(1705,968361341193633816),(1706,626473226745148367570164220060),(1707,111829918476942290041921591),(1708,12987070831177165439005),(1709,11437499272096421175334),(1710,1049460773398061206),(1711,1445686270402904102),(1712,986391685037899935),(1713,37782879876059936313393181),(1714,8191178614880360022102),(1715,963870386017198219),(1716,75264044968212307621019794),(1717,7158165463547197513866),(1718,8302025743848535466137),(1719,136904701657254),(1720,136905037054153),(1721,37783211921949165929889821),(1722,3039585),(1723,284755528881373903497283764250),(1724,56826413423925238221193362),(1725,981886435874512986),(1726,12282314887),(1727,12080889886),(1728,1474624),(1729,102816418193472),(1730,100617260572807),(1731,76171551124784806201073842),(1732,1121530462734835865),(1733,1040455773099180166),(1734,1094503917571063974),(1735,1094503917638443174),(1736,1126002723596443818),(1737,1013410532143898771),(1738,995415378779332754),(1739,963853889651286094),(1740,8227950487142316875806),(1741,123705729687702),(1742,86749725833375357455835168),(1743,9150566928848098377817),(1744,619043470225141949867436187794),(1745,8265123232005697019962),(1746,1917158),(1747,118208171557011),(1748,67103315912809767085621382),(1749,9224435015574619898060),(1750,1058470171877269642),(1751,118209782210714),(1752,1135026963334570077),(1753,136347495702609),(1754,1135040155125456912),(1755,2398346975798534291481),(1756,999901932754821270),(1757,15503540359),(1758,720663361889706131),(1759,129207784521915),(1760,129205166858375),(1761,127008761233591),(1762,9298212941231439978587),(1763,1013432525933666450),(1764,9261310487122358526118),(1765,12080889935),(1766,7158160953350030549130),(1767,101167352135851),(1768,1135035764461805769),(1769,138546787393617),(1770,9335174027362191507637),(1771,68917073752787110309036226),(1772,9298167939323516395550),(1773,4746470113866593654284746064396316),(1774,4464634531228745654297),(1775,113643639274792352479641625),(1776,8043744303020015943879),(1777,67102135172563114608607318),(1778,37783212025555599678210098),(1780,9298276025712023183453),(1781,14026875014),(1782,123707340349593),(1783,16712024297),(1784,1013431975439237273),(1785,34760233285634986286137366),(1786,75565021909394467344015494),(1787,65288783476248604570755208),(1788,76473598022154291630325941),(1789,3579082725450198769693),(1790,85768417189916),(1791,846816880043695580120248672326),(1792,74961998034774437586477204),(1793,1008925627905581208),(1794,1026921882392453267),(1795,119860794843274),(1796,5302124575),(1797,8043618171432042995739),(1798,137454725931226),(1799,71334297747781722266927129),(1800,1094475325906346131),(1801,702614872478982169),(1802,12802603403636021887036),(1803,136905574113464),(1804,7158165463546727645322),(1805,136904768463029),(1806,66497856869815823421874316),(1808,114852565094406981922807837),(1809,968361341193633856),(1810,16644472952),(1811,1094475326912929942),(1812,846824135148410040490903928854),(1813,1103515511516266616),(1814,7890565457472423925014783756255249),(1815,284753715308100463677694885914),(1816,74961333740315296645193758),(1817,129207717519547),(1818,1094478076094898346),(1819,76171477315281164759933111),(1820,68917073748281861346967709),(1821,1135043461781028981),(1822,1859764),(1823,125356876423347),(1824,15302295719),(1825,9150566931049000927325),(1826,9298249004116675018845),(1827,9150404784419448447030),(1828,6862891440529069260833),(1829,74962071767705884943982685),(1830,684613669787197518),(1831,1094477526137757831),(1832,1026923531727200406),(1833,8412557571909225865351),(1834,1139544861982556347),(1835,129758144512187),(1836,29319661151888348744564767),(1837,1126002723126591549),(1838,103367622207080622914215958),(1839,15369773279),(1840,13651613032275862511698),(1841,9335146978823103660189),(1842,968374535332282392),(1843,8265145765399077544083),(1844,127005942538418),(1845,1040418382992457758),(1846,1040449723772100767),(1847,1040455773099319430),(1848,73148646203360735290384543),(1849,11437499272096421175318),(1850,1126024713963249834),(1851,136904432885943),(1852,1139513522210095258),(1853,123160269381728),(1854,11843372711803125203004),(1855,37783396492987538466111520),(1856,12080840728),(1857,76473561128674390548431036),(1858,15704948842),(1859,8966135555948537143477),(1860,15704121375),(1861,1474638),(1862,828762948898177171),(1863,133055806660722),(1864,85766269313049),(1865,3039519),(1866,309521584070553915114117136413),(1867,128658297012282),(1868,136904567079064),(1869,11437526291493953937430),(1870,963853886832238615),(1871,15033860192),(1872,8117486230121018007700),(1873,15704997946),(1874,16242262130),(1875,15704719384),(1876,1117021360649674841),(1877,16644915320),(1878,15705309280),(1879,711654509138894875),(1880,15827824379233628250182),(1881,9187537022178104402101),(1882,12765664862997775466522),(1883,16241279007),(1885,1474576),(1886,15436513382),(1887,1597471),(1888,999886538786676871),(1889,11806208974138932191257),(1890,94911671576630870917136428),(1891,7932973744041330139274),(1893,37781108803955435071840278),(1895,16711983320),(1896,11807051242930184871992),(1897,136901614051406),(1898,9187577556224555385057),(1899,29319845736435318991872029),(1900,15705227350),(1901,63145348290970494991996903881921765402),(1902,117570471175457090184601610),(1903,123315045737123898500644930),(1904,626470808524578760987141374156),(1905,6863017558368784269427),(1906,9224218816401206624403),(1907,129207314784426),(1908,1324114368224616471),(1909,1121521663957360793),(1910,129208119943351),(1911,1135030266232520905),(1912,1670868451063119914),(1913,12654984380961251581974),(1914,1139539913039519931),(1915,524319),(1918,13651113095329869389874),(1919,1121530462198112440),(1920,1121530462734844057),(1921,16912449567),(1922,1121529913381945525),(1923,226503757889568),(1924,87421510402081),(1926,284752808613717738307371589654),(1927,11437274089915626496022),(1928,16617317561422626556905373725637033990),(1929,9224385467731911786650),(1930,720663362091032723),(1931,75566829861467523177136274),(1932,284752808613717738307371589657),(1933,16711999683),(1934,2398346977999235465258),(1935,68010268667061703579771020),(1936,3579078221850571399197),(1938,11843327642267988451354),(1939,76472970819354883301851296),(1940,819738700904136727),(1941,1116958684795772945),(1942,106394770402078992993280032),(1943,1139539913509257386),(1944,76171550850030591093735578),(1945,136355146301519),(1946,136355146301543),(1947,15033171999),(1948,188030850195478),(1949,1441187618577784864),(1950,14020088509750865256508),(1951,136351656902713),(1952,981904030141407387),(1953,1135040711994867791),(1954,1004388484850630684),(1955,16242229362),(1956,1294400),(1957,12987052816778924843040),(1960,104576695600647841765384221),(1961,1004406083547447435),(1962,133048557625361),(1963,75264635291046463315312792),(1964,128653061644312),(1966,1139547609419391129),(1967,29319808829440772280672285),(1968,222849156487367541195838472198),(1970,127004733890631),(1971,16241819762),(1972,9335178537559559774413),(1973,1116992767508553744),(1974,9224435015574149742731),(1975,873798945171775626),(1976,125356675096756),(1977,9335083948771970334876),(1978,1135026959375114256),(1979,123160135082184),(1980,34758831188952601950732314),(1982,708157923351723369901733822496),(1983,1026923531659845782),(1984,71331087865690260811218976),(1985,1121524414950457434),(1986,981870485908709403),(1987,206716307021912),(1988,123155906297935),(1989,136904701575352),(1990,8043744286519219970071),(1991,15571148995),(1992,4929177720839230410356922451640458),(1993,1013430876934234265),(1994,16443539635),(1995,981886983952621703),(1996,76472675473257231524511897),(1997,66195846789364493908664454),(1998,122601586933790),(1999,824246703410593945),(2000,824242854582894622),(2001,1121529912375025817),(2002,113643491624268673533354039),(2003,1058471271724384415),(2004,103916398821404),(2006,1116992768381034553),(2007,12080873500),(2009,15975272211790069907487),(2010,111829881506892948957519927),(2011,9298212975316300472413),(2012,1121529913381675189),(2013,1945623766286172220),(2014,122407096840672632358789126),(2015,128655343345722),(2016,9187573050425635954855),(2017,9224362949182877810771),(2018,1884224),(2019,1094500068743348383),(2020,9224466536923183890612),(2021,1094498969231794357),(2022,122060287795286),(2024,138549069316175),(2025,16912728188),(2026,1062978719844098218),(2027,5132068675008150598438717417259160),(2028,76473745627645273106301006),(2029,1099011914909606109),(2031,1116976276981882958),(2032,9150422813660022513722),(2033,12987624804168506245152),(2034,1139547609419407541),(2035,13651694059681800183858),(2036,9298275989428407902297),(2037,102259883458591),(2038,9298275991627162722397),(2039,1134992874514653262),(2040,75567051303460099660882090),(2041,9298140900131283918875),(2042,64684320575458384909893778),(2044,284753715345052498618726211606),(2045,73752334156245677089636509),(2046,15705260122),(2047,133048558166097),(2048,126458467663951),(2049,16643981343),(2050,9224435015574619898065),(2051,626466576952141692661269102786),(2053,87421711753363),(2054,1099011915513651410),(2055,29319808829438023770046493),(2056,11585046203638290464813),(2058,1044962122311319752),(2059,9150548933144977547322),(2060,14967037985),(2061,8043618171438351753274),(2063,1121523315976618184),(2064,846820508149126327687409426454),(2065,1040456873416507572),(2066,127008895582388),(2067,8634040080387332194393),(2068,8486484144393913065499),(2069,8264843959346414444571),(2070,138546787246111),(2071,15435874335),(2072,8486466127797655748697),(2073,138554170458236),(2074,1126033510593151158),(2075,10588994107642506338333),(2076,15436873824),(2077,16913318012),(2078,15435685904),(2079,15435685919),(2080,9298167937122211668057),(2081,36574286124867380379582496),(2082,13087326224),(2083,126450682945567),(2084,128649974636575),(2085,8486484127351483146333),(2086,1089957978893312017),(2087,11584825526706189361181),(2088,11474883668547752886304),(2089,12482723871),(2090,981871590654828571),(2091,16644292728),(2092,1121514516997619865),(2094,41542715769455781328310738345587310726),(2095,76472970819354333613318338),(2097,623996742166607659126263726214),(2098,8929174493463661822102),(2099,284755528844466903997535723542),(2100,121510666264714),(2101,842260551895662620),(2103,96722330548270654896406560),(2104,67103131458874879391834201),(2105,136351656296505),(2106,10551929459065653248025),(2107,702604427185627167),(2108,1094497319091937461),(2109,529902114440353494074335092870),(2110,1540279456911450134),(2112,1035914782559707169),(2113,12617964804669589348383),(2114,48060446713487482973331513),(2115,15237447501882203758617),(2116,122606217510990),(2117,14630576218),(2118,15436824666),(2119,9224466540772346904756),(2120,2535585955985303265378411156332566),(2121,554662426383223026768657154184),(2123,12618009843414642122777),(2124,75264192587205291147804856),(2125,940872213031940002235445379123),(2126,73449143448125039587704966),(2127,9335178535359529844923),(2128,127008761258119),(2129,75566054927062595414474899),(2130,15906275499),(2131,1139548159980830899),(2132,9150296712868308394014),(2133,36574286205931623916429337),(2135,569500174404722395090243936282),(2138,1040449723772100761),(2139,7969808679346279465096),(2142,1855518784564207633),(2143,226503757856800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cfc374c27113cd 0x83437a8ac71ad6 0x23b4461844510da 0x205c288890b0a2e) (w 0xacc45044459d6e 0x1116222857f0c66 0x242a424c0f71a8d 0x3adc40b851119de)) (q (w 0xaac424886c9183 0x1f3445088c10542 0x3d9c35c8933088a 0x249c36a89df1296) (w 0x174439a872b0e5e 0xf1c34985251d4a 0x205c288890b11b6 0x76445044459d6e))) (q (q (w 0x205c288890b088a 0x3094222c7a71d6e 0x1ae622286768d27 0x2306105820d0005) (w 0x130426c8a8b1269 0x3ffc4508f671bf6 0x12ac2cc49199d4a 0x3d9c222870505fe)) (q (w 0x33ec34988fc8957 0x3ffc45084ab126a 0x1c1448c87f31d4a 0x55428f44ab888a) (w 0x1114747451f85f2 0x166425588888b33 0x13444b885248957 0xbac3758adb1352)))) (q (q (q (w 0x1d7429c469398d2 0x16d41558b8b089e 0x176c2eb89331d4a 0x15d4671823310da) (w 0x246c600857d1b86 0x12ac48588a10e0a 0xea3aec8ed088a 0x1e461f881703ba)) (q (w 0x246c2218bfd0826 0x12ac48584451186 0xf3470789329233 0x11dc55c84750f9a) (w 0x194446d8919089e 0x15342d28c7d0c9e 0x111438288c31236 0x22843ae84ab1216))) (q (q (w 0x23b422286770f4e 0x21b485a87cc8ebb 0x246615082ab0566 0x246449984751f15) (w 0x2466255890b0542 0x11d476a827d1f15 0x279c085904c924f 0x391402588f0925b)) (q (w 0x23944d287f31d5e 0x9ec138892d057e 0x12ac48588c31236 0xc3c37287770d4e) (w 0x23f422287051232 0x24b649a88a105d6 0xc1472281410159 0x24d422287050fe6))))) (q (q (q (q (w 0x30fa056c88911fa 0x205c05681dd1a1a 0x2224493892d00f2 0x1b9463e864f0ca2) (w 0x236c48c830f1d4a 0x1d741a3834d0086 0x22847b387a70cee 0x111438288c31236)) (q (w 0x2b647684ab1216 0x77401d85351515 0x12ac48588c31236 0x242c14b81ab0602) (w 0x86c0ff81330956 0x8d444484450e0a 0x25bc1478817040e 0xc2c37186ad0d9a))) (q (q (w 0x23943e680db0552 0x190c327830511fa 0x230c48d886d0d72 0x12ac48584450e0a) (w 0xb942cc8889015a 0x2f9c181403b9142 0x111401d820d18fa 0x12c0ff403b8b32)) (q (w 0x193c47e8e450282 0x1ddc63e89350d72 0x28cc18686e50d4e 0x1c143f988a10f4e) (w 0xc0e2cc8889088a 0x8b402c83910e91 0x1b8c4d98d03093e 0x1b478f405998d2)))) (q (q (q (w 0x1642608c390666 0x23940ff8bc715ea 0x230c255890b1236 0x228463486e30d5a) (w 0x205a0ffc4450e0a 0x7fc09981470356 0xec4448593015a 0x31f449a85990606)) (q (w 0xee32788fd088a 0x19da056c9af1a19 0x205a01dc4450076 0xec3d381dd1eaa) (w 0x3a94255890b0606 0x39d4734403b9e8e 0x88c6e68f4883ff 0xc0e4f388911456))) (q (q (w 0xb02182c9df20f9 0x20045638d6b04e2 0x83444886291dee 0x3602222c1170606) (w 0x982124c3030492 0x1114451824918de 0x9867768303041a 0x834448824903f1)) (q (w 0x9843dc8c8f0606 0x92c6c042499dda 0x225a124c2490606 0x36bc659426192d2) (w 0x1843c888931b16 0x15341068a6f000a 0x226c71f82490607 0x117413088a4888b)))))) (q (q (q (q (q (w 0x228c3dc8e790ca6 0xad444a809f1bea 0x4141008be7056e 0xa84448821f1b06) (w 0x279c73480350606 0xcec01d820d088a 0x28ac124854d1b86 0x39a4125877084c3)) (q (w 0x11161248cf08607 0x66a255c1410fb9 0x38cc3db45999ec2 0x173c3e587b905d6) (w 0x31a43dc46b98f7e 0x1dbc3768c070f6e 0x328c3e885ff0c5a 0x30fc0d88b2d0076))) (q (q (w 0x1f3c239844f0a1e 0x2ae4642857f08ea 0x11b63e387bd08da 0x1d9c3bb86b90dbd) (w 0x19c01d85ff0c5a 0x13044e18aaf0fa2 0x113c642857f08da 0x1f1c3de8ab908e6)) (q (w 0x1eba236c4750f9e 0xfbc61d447380f2 0xb9451e43ef8076 0x1efc2368f588d73) (w 0x11ce0ee847288db 0x335a382cb2d0075 0x143c29c8dd707ce 0x1d7659c87c88e93)))) (q (q (q (w 0x1ee2239c4730f59 0x1e9e0d886ed15f6 0x19da3e6c95300cd 0x104c3e68bfd09c6) (w 0x110e28785390886 0x1f3a3e6c1b10155 0x19c01d8c5f0156 0x343455787ad0f86)) (q (w 0x14fc0d88443068e 0x1f4428787c70a72 0x2ae3de846d0eba 0x1f443e787cd0075) (w 0x1f3611b8e688887 0x1e0c3df844308e5 0x39940e68b0e8887 0x1dfc3da86b5088a))) (q (q (w 0x1fce0658e210d92 0xbcc40bcc070f6d 0x1f2c3f9881690db 0x104c3d684470b9e) (w 0x1f3c2218c3f09ee 0x11b43ae87bf0a1e 0x1e0c3e387bd14c6 0x2ae3e8803b0156)) (q (w 0x133c3d3886d1f75 0x1f443c187bf08e6 0x3d64287846d0a76 0x2d5462f82a10bfa) (w 0x1efc3e380ab1f16 0x3a9a055c46d0eba 0x143c05587c3184a 0x2ac5968ea68157))))) (q (q (q (q (w 0x143c3b140ab8a1e 0x173c63e87ca8887 0x2ae3df850f0156 0x319a236c4fd0a75) (w 0x1242239c2eb17aa 0x190c2e18c3515ae 0x1e9e6c6803a8923 0x1fce0a9815103ed)) (q (w 0x205e26184c513e9 0x2cda436cac10075 0xc746df48898c9e 0x117447f48a18642) (w 0x10b421783d90f86 0x1f1406d8e289187 0x3c9c82f8c3e91b7 0x30bc79348ed8082))) (q (q (w 0xea47ec4e70082 0x2c4401d464d8c9a 0x24662ae8f949217 0x111a48dc0d30155) (w 0x17ec01d492d98ca 0x24ce715803a8bf7 0x20fa3b1c7630075 0x2cea49ac04109ce)) (q (w 0xc9c4a9c50f08ea 0x30b401d4327863e 0x246e48d8e9c934b 0x3892519cf351251) (w 0x28f611086511a22 0x32ba1c5c5150715 0x41dc4494a9d9e0a 0x33c455b8fc49573)))) (q (q (q (w 0x25bc2de90369583 0x9244398dab10ae 0x19d47e28ac10a8e 0x133c08788951136) (w 0x104452850d112e 0x1caa56bc80119e2 0x1e42182c0e7060a 0x224c1828525078e)) (q (w 0x113c7d184fa961b 0x115c22c88a30f72 0x226c4488857161a 0x22560878899112a) (w 0x33c444a82491f89 0x20040da8ad7112b 0x6d444a4ad78fba 0x160c30448959002))) (q (q (w 0x3f1443985471656 0x226c448810f1582 0x104452850d112e 0xcb4199889519e2) (w 0x3c1a304c7dd15ae 0x1ddc37b48958d5a 0x32c6a346f7943a 0x1e2c0cd82a110ba)) (q (w 0x1bdc37286af15f6 0x1f8c46c84cf026e 0x3ff476c8e890656 0x43c0da8da5070e) (w 0x17c020850d0c12 0x2b5e17b8f068f17 0x1a6c11582cb10f1 0xee4029882f00fe))))))) (q (q (q (q (q (q (w 0x127c07280df062e 0x1b5c4d9819b17ae 0x4dc17b8ad70d5a 0x1fe0878a3b099e) (w 0x1fc47c850d2115 0x17c2868609036a 0x1fe020903b15c6 0x2b647e4824b169d)) (q (w 0x1434706810f041a 0x1e2c03f85470cea 0xccc2eb8daa8457 0x34e46c783f90d37) (w 0x43c33a8007041e 0x1a6c5c14ad78a8e 0x151c33a800f04ee 0x9dc007469b821e))) (q (q (w 0x1a6c595832f1706 0x2bee08785470cea 0x3c5c006823313c9 0x43c56b8ad915f6) (w 0x27962a386750a1a 0x151c0878e870951 0x14347068ab68953 0x1fc11589e50cea)) (q (w 0x4ec3dc407f8f16 0x209c0ec80168457 0xaec30e8f0093cb 0x2ade2968ecf040a) (w 0x54454900502ed 0x17b42ec800b0022 0x3b3c286867514c6 0x18c70341778a5a)))) (q (q (q (w 0x5de55b817695f7 0xaf255bc50f2049 0x3b3c28785110222 0x5ea088c1770a5a) (w 0x176c31b41778a1a 0x14b4088827d02f7 0x4442ed863c8223 0x15bc4b541118a5a)) (q (w 0x65c1d48ea0961b 0x4aa588c27b04f2 0x37dc05f836f005a 0x1e1c0de8782805b) (w 0x74c0e087ae965b 0x20445314b2d965a 0x397c5314b37900a 0x2cde2888b371d7e))) (q (q (w 0x9cc8558e690ff9 0x2c440168ea10f5e 0x2e846bf87d3018a 0x28b401d8a6907b2) (w 0x206c40587ff00be 0x1444020850d1032 0x444298852d0a52 0x2cdc199850f06a6)) (q (w 0xffc053818e80bf 0x31475082810846 0x14340bb818f8666 0x14c4296852907ff) (w 0xa22211c50f166e 0x108c80183d91742 0x143c1a981110076 0x412402f442380be))))) (q (q (q (q (w 0x1e402f4b398b9e 0x151c4ed8b2a9723 0x276c5c887a293b7 0x19d42e884231672) (w 0x2cdc197850f0a1a 0x66c49d8c668847 0x39c5ae90731126 0x14440a3842310ba)) (q (w 0x17c28783530222 0x3c0c02f850d14f6 0x17a211c05f0082 0x129c75a4b39a0a6) (w 0x1abc3588a1d13b2 0x105c0658a13094f 0xbac08a818f036a 0x14c42968529088a))) (q (q (w 0x2ce402f81470846 0x143c1a9803b07b2 0x411c288850d166e 0x411a5c8c5d100be) (w 0x19d45c88e8913b6 0x2cdc197850f0a1a 0x143453085d100be 0x63c7454b9180be)) (q (w 0xec1ec8ba10fc6 0xd4c298852d0a52 0x233c08888dd0a1e 0x2cdc59c850d1722) (w 0x2dec83d829a9723 0x92c588802d0bee 0x2e4403f81150c2e 0x1444287850d0cea)))) (q (q (q (w 0x2cdc298852d0a52 0x1047818b390846 0x32ec14f402d80be 0x26ec3c2405f8252) (w 0x36d475d83d9031e 0x298c4ed87910076 0x173c3d187a5079e 0x1e6c3c387950ba2)) (q (w 0x1ea43cb87a10f56 0x1444020850d0cea 0x444298852d0a52 0x283a0c7c50f0482) (w 0x19d468885d915f6 0x454211c2210a1a 0x1e40c745d98a1a 0x28bc2ec802c831f))) (q (q (w 0x3fea0c7c511031e 0x3ea430b8b11049e 0x14443c5817d1d16 0x22a453185310a52) (w 0xb40c7854d11aa 0x1e842ed8b528f43 0x3a2a3d0cda50a1e 0x1e840c7802d0846)) (q (w 0x3047d48ea0831f 0xf3401685310a52 0x5f446a88a914c6 0x2edc6698ac48847) (w 0x9544a487190ede 0xacc69e87a18076 0xf644dd494981aa 0x1f8c01d80dd13b7)))))) (q (q (q (q (q (w 0x237c288880700fe 0x233428688cf0082 0x1efc21188930a1e 0x233446e88931292) (w 0x144440388df119e 0x44428780410a1a 0x1e4211c18f005a 0x400c2ff89bb0f0a)) (q (w 0x283e01d83d90222 0x14b4294850f07fd 0x22fa1ffc4230a62 0x298c2f680111b5a) (w 0x14340168a0f07fe 0x40b421185cf1cbe 0x2b421ffc4230082 0x3c40fd8a0d105a))) (q (q (w 0x298c060805f01f6 0x14c42968529079e 0x1fc020811116c6 0x30542ab82550a22) (w 0x19d4287802d0a1a 0xffc530405f831e 0x349c02f850d0846 0x3f1202fc50f0846)) (q (w 0x17c70443cf888a 0x25243c1405f8846 0x1043cc87a90f56 0x382401680790a1e) (w 0x17c088818f0846 0x17e211850d14c2 0x17c28885d9145d 0xbac164402d805a)))) (q (q (q (w 0xbe471e405f828e 0x303430b900c8223 0xffe0e087a2831f 0x108e1dd83b51605) (w 0xea294c0d508b2 0x151c2d5452d942e 0x30843b445318c92 0x17f405945d981ba)) (q (w 0x185e50a88188bdb 0xea325c64b0075 0x93c01d424b8496 0x1846308803a849f) (w 0xea30ac6150075 0x17cc01d45f58bea 0x17de2fb803a8be7 0xea2fcc5f90075))) (q (q (w 0x151c01d46498c92 0x18862ef86208a8f 0x15323ccc97d0075 0x177c12f454d8bbe) (w 0xff62ef83fc84bf 0xea320c6410075 0xf9c01d460d8c1a 0xfae1f5803a87cf)) (q (w 0xea1f6c3ed0075 0xfcc01d43f587ea 0x17be2f7803a87e7 0x98a32ac5df0ca9) (w 0x95401d42638bbe 0x152e2ef854a84ab 0xea416c5df1591 0x2d5c01d494995d2))))) (q (q (q (q (w 0x283e566803a92fb 0xea50acb5b0075 0x303401d4a1796de 0x2b262ef8bda94c3) (w 0xea566cb9d0075 0x2e5c01d495192a2 0x1426284803a95d3 0xea3fdc7fb0075)) (q (w 0x177c62f44eb89d6 0x2196432803a95f7 0x3112588c5df1881 0x177c62a4b378bbe) (w 0x2d4e61d803a9673 0xea1b5c5df06d5 0x31dc01d4b579706 0xc8e191803a96b7))) (q (q (w 0xea5b7c5df18a5 0x2f8c01d42cf859e 0x2dce2ef8b729707 0xea312c5df0c49) (w 0x361c01d4b9197a2 0x2e762ef8db4972f 0xea5e3ce370075 0x2cac01d46278c4e)) (q (w 0x1dae3b5803a9657 0x38ea5e8ce4f0075 0x38d401d4bd58bbe 0x2f6e624803a97b3) (w 0x39c25b1cb630075 0x325c01d4be38bbe 0x3036645803a97fb 0xea4fcc9f90075)))) (q (q (q (w 0x3c5c01d4b5196a2 0x30be67e803a985b 0xea61dcf910075 0x3f2c01d4c419e86) (w 0x31267e3803a988b 0xea311c5df0c45 0x177c6214c53a01a 0x3156692803a9887)) (q (w 0x4192277c5df09dd 0x177c2cd4c5f8bbe 0x11e2ef80468b37 0xea632d0630075) (w 0x121401d406780ce 0x1126224803a890b 0x37263bd0350075 0x177c7b440dd8bbe))) (q (q (w 0x2b46568803a9917 0x3b821fdc5df07f5 0x3f2401d4c978bbe 0x31c62ef8c709947) (w 0xea1fbc5df07ed 0x1c6c01d45038a06 0x14d62ef85348e37 0xea659c5df1a51)) (q (w 0x339c01d4cbb9d0e 0x96612c803a99a7 0xea66bd0790075 0x3f0401d4cdb9f72) (w 0x338e7ed803a99bf 0x1bc220dc5df0835 0x27fc01d46f18bbe 0x339e84e803a93ff)))))))) (q (q (q (q (q (q (q (w 0xea649cc930075 0x177c618425b84b6 0x331e2ef8cc69863 0xea1d2c3a50075) (w 0x177c25f460f8c1e 0x33f6847803a897f 0xea687cd0f0075 0x43c01d45ab8b56)) (q (w 0x3496731803a821f 0xea693cda10075 0x29401d444d889a 0x2ad655a803a814b) (w 0xea5c2c5df1709 0x177c5dc4ccb9996 0x34a62ef8d329773 0xea647c5df191d))) (q (q (w 0x259c01d425184a2 0x2c9e593803a92cf 0x4c260acc150075 0x384401d41318bbe) (w 0x16fe2ef85be9a67 0xea130c5df04c1 0x2b6401d43038606 0x1d263a4803a95b3)) (q (w 0x2222221c4430075 0x177c46d48898bbe 0x2a7654e803a91b7 0xea69ccfa30075) (w 0x2b0401d4d839c4e 0x1826304803a9583 0xea3c5c78b0075 0x1a6c01d4ad795ae)))) (q (q (q (w 0x12a6254803a8d37 0xea03fc07f0075 0x14c401d418f831e 0x14c62ef85d88077) (w 0xa622eccf6b0f21 0x15da2efc27d1232 0x361e3b88e3d0ab2 0x416407f847d1259)) (q (w 0x24b633a82b913de 0x34d20eac1d703a9 0x145c33b8db9006e 0x243a4f7c109000e) (w 0x173c4184d359fd2 0x5ac6d682129b1b 0x59c4f7816b83f6 0x145c6d44d8f82c6))) (q (q (w 0x36364f78d8c9b43 0x8844508c3112cd 0x27bc6c687370ca2 0x3a524b3c2871b1e) (w 0x369c4b34d8d8556 0x37431749679b1e 0x207a6d3c8931f5a 0x145c4b38a791b42)) (q (w 0x3a9a4b3cd8f13de 0x3e40658cf11a96 0x145c0d581b11416 0x8d41038d8f0ca2) (w 0x29e64b3821f17da 0x218c26384f11a85 0x29e442b886110e2 0x6ac0d88a0b01f2))))) (q (q (q (q (w 0x87c601864d0a2e 0x363c6d7864713de 0x29e64b38bed0ca6 0x21bc23a8c751639) (w 0x218443887d91362 0x352c6784d4390ae 0xa5c0558d431a97 0x282c07c80cb14f2)) (q (w 0x194428b81ab0362 0x157c32986470c9a 0x27bc6c78daf1806 0x87c5f68235040e) (w 0x33fc42b4a7992ce 0x32c14b80ab1a96 0x6ac0d88a0b01f2 0x81c32386510a2e))) (q (q (w 0x29e46d78bed046a 0x33fe6c78967043e 0x131c3c6814d10b9 0x2184438886305ee) (w 0x216440e885710d6 0x145c0d581b10586 0x2fb432886470ca6 0x33fc6c78daf14f2)) (q (w 0x33c470b8d2a829b 0x53414886cd0dc6 0x35e411b8cb304e2 0x81c53c82e505b6) (w 0x19343288c03046a 0x32c07c81b117da 0x87c5058daf0356 0x27bc6c78967001a)))) (q (q (q (w 0x133c76d414d8a2e 0xfc469742f78282 0x1d420b2c1650c9e 0x210c44c496793ee) (w 0x1b7445189a915ee 0x111c3a886c9089e 0x29405387dd047e 0x59444b8b4102a2)) (q (w 0x21cc452889b0a2e 0x112052ce23029a 0xe42bd83710246 0x83c1a68c4b035a) (w 0x145c71180a5104e 0xa843ba8b588073 0x1b2450886d71146 0x1f7428382f30ea2))) (q (q (w 0x4cc0b48153112e 0x8fc28b81af035a 0x225a022c14d10e6 0x145c3ee8751184a) (w 0x2960a68873114a 0x193c1c281890975 0x148c1e388928247 0x226409188970a0e)) (q (w 0x67405281dd0f22 0x29611188a50a2e 0x2bd409985710fb9 0x26a436c80a50356) (w 0x32c14886d30d9e 0x229428b823f008a 0x2b1c103814d10e6 0x145c67887050072)))))) (q (q (q (q (q (w 0x1160028c628073 0x30f2052c0391f89 0x71c3c841898362 0x141e3dc81c78fba) (w 0x62471180f915ea 0x29628b80a50362 0x3e474880ab0f61 0x354c0e980168ae3)) (q (w 0x40c084857115ea 0x6c40d681b10a2e 0x2f3405545718a2e 0xc2c2788a668f63) (w 0x13645cd87350dda 0x226e43f888d10f2 0xaa4533847d0f6d 0x1eda4f7c44f1642))) (q (q (w 0x2c6415483d317e2 0x226c0d649f79642 0x226e0a6851701f2 0x27dc44d84f11fc1) (w 0x22343ed887d13de 0x294518857110fe 0x102a052ca47029a 0x2844278c2e90ada)) (q (w 0x17fc4a7456d847e 0x176c2eb8a951116 0x2b1c2bb83871bde 0x226c10389ce9137) (w 0x53428b81af0196 0x249c27d489b8ae2 0x173c4d888871116 0x223443e80a50fb6)))) (q (q (q (w 0x1b346ad888310f2 0x8d418582070dc6 0x5a40a980611462 0x5342b8889b0266) (w 0x3efa44dc2870022 0x6bc03180611e5e 0xa3c6ad80cb10f2 0x145c18786e30d9a)) (q (w 0x249e103889b029a 0x1847248f2f0ad9 0x2bd407c813300c6 0x249c0d881ad0356) (w 0x81c44d814d0a2e 0x1b8c3668e728adb 0xc3c493cea31137 0x6ac0d781b10196))) (q (q (w 0x15b4563823500c2 0xc322b6c14d0a2e 0x3cfa4e7c1531462 0xa1c07c843b1f16) (w 0x1c9c755443b8542 0x3c944e749ef9e5e 0x7a44f78a31014a 0x5a403180610362)) (q (w 0x6b466c87b10266 0xaac154843b035e 0x145c2b685750542 0x1ecc2c4814d050e) (w 0x40c51f82a91e7e 0x2a52031c10b01f2 0x1cdc63e89bf0ae2 0x15b441188310b9e))))) (q (q (q (q (w 0x32c51f851700c6 0x362a031c14d0206 0x7a611180a58a9a 0x10ee0028a2b041a) (w 0x17b22b6c22319d5 0x1d5c16585e305ca 0x32f4391871f0d1a 0x1bbc27f87d90282)) (q (w 0x218c4f185430a96 0x170c54588550082 0x219c42d822118fa 0x1722f6c4950436) (w 0x17246fc405d80c2 0x1cde10186710cde 0x2cea4e7c20d0261 0x36921fbc67507ee))) (q (q (w 0x2f40ca49ef8b52 0x28462eb857693ef 0x8cc2d489ef0a9a 0x29e61198d6e93df) (w 0x65257bc5cf20e5 0x358c3ee40c5818a 0x37125a0c89f1126 0x6d25acc4cf188e)) (q (w 0x1bb418581b10356 0x28c45ac86610efe 0x17475186751682 0x429413c85cb04f6) (w 0x193411380610c82 0x16f410d85a913de 0x27bc2d48641070e 0x27bc32585a91ffa)))) (q (q (q (w 0x42941258dce80bb 0x192c2d48ffc8b97 0xbac6784b4193de 0x237c4c188929807) (w 0x30f67518ed10b9e 0x16a4320864d0dc6 0x12641654c4b93de 0x126667882eb1586)) (q (w 0x6bc4198c030595 0x19d4103828f0196 0x300e75180610436 0x300c50884990b45) (w 0x89c10d85bd0b9e 0xe1c3268ea30c96 0x12662d489ef0c82 0x51c484893f1cd5))) (q (q (w 0x2b0c16584c71b8a 0x156c33a8cf105d6 0x89c008821b0b7a 0x3a8c52c83a7065a) (w 0x27bc32083870c9a 0x33ac24cc4990b52 0x312c36686d70e86 0x27bc02e85cb0b52)) (q (w 0x1762d48da51682 0x33ac155895920e5 0x17415085cb0b52 0x1762d48eab13de) (w 0xe9666d85490749 0x1b3436b87430931 0x385c1508c3d0dc6 0x42941d28ceb0c22))))))) (q (q (q (q (q (q (w 0x1934325864100ba 0x16a46d285a913de 0x16a44f7864b1ffa 0x13244e2852280bb) (w 0x222c48688a30fea 0x3d2c4f68cce8933 0x1fd22d1c4c908ae 0x2b9a2d4c90d197a)) (q (w 0x77c79f45cb9692 0x1b7c26f865c8e87 0x55c14b44df8bfe 0x24fe58a81ac9213) (w 0x1f6442b81cd0f19 0x2bd40d8893e92b3 0x24fe65089590362 0x218c42b81d90f19))) (q (q (w 0x25642888ca092b3 0x122469c493f927e 0x27160538dc692b3 0x2b628880ad0a75) (w 0x24fe49f8afd0f69 0x2b642d88670159 0x2b249fc93f10ad 0x2b6650808d03ba)) (q (w 0x198a4f6c54710d1 0x3f0a331cffd0992 0x199c45149ef8266 0x2c0e690448ccf) (w 0x13e419c8c291912 0x2966644867289f3 0x22a4561c5d11175 0x2c566058bfe95fb)))) (q (q (q (w 0x2d063b786331d55 0x3c922d4c5a911fd 0x221c0a0877305d2 0x2d2647d87f1113e) (w 0x225a5ffc9f120dd 0x40ac47944ab8956 0x2db65b6862e9807 0x302e83988dd1126)) (q (w 0x182a614c2ab16d9 0x1c1c3af83810b3e 0xaa405a86950d32 0x9a404483d70556) (w 0x127c3b98393009a 0x1b8c0c1818119ca 0x1b5c35487210eae 0xba416486dd0db6))) (q (q (w 0xa2a026c23f0282 0x136a044c28d1dd2 0x164451740b585fe 0x93c2fb4181818e) (w 0xa2e27e813a84d3 0x8ac14581d51131 0x75c40a428b89fa 0xe4c70988988727)) (q (w 0x31f444f43938456 0xe4c02088930b9e 0xa2e1458a1b0516 0x360475d81cd1f5d) (w 0x6c40208df08b23 0x164427a820309f2 0x1fd2145c28b0d3a 0xce227ac7a9039a))))) (q (q (q (q (w 0x307c2e184eb162a 0xcbc59544eb8a8e 0x16461508c6689f3 0x30343068c351335) (w 0x2644777460b8b86 0x1a5649c8ce11a46 0x229234ccc331419 0x2c4c7ba84c703b2)) (q (w 0xcc42ac9014902b 0x374c0e785229273 0x1e320e7c90f0f56 0x2a6c165893f0096) (w 0x1cac3ba81cf05e6 0x1c8c4d986ab0d1a 0x1aae1ec8ce50282 0x9f42e780b3110d))) (q (q (w 0x264643c869104f2 0x18c41db8c870ec9 0x222c43d85ff12d2 0x21fc263835307b2) (w 0x266c15d86909337 0x21e43db8991111a 0xa8428a851110fa 0x2fa466749918a2e)) (q (w 0x1c7c4d989d90e56 0xec41db8d1a8e3f 0x266e1ec871f0936 0x126c07080e915dd) (w 0xf6436689b31ce6 0x21344c1891d0dc6 0x115c22a845113d6 0x260e28885171336)))) (q (q (q (w 0x228c577c4571335 0x269c33d49839306 0x2264486823f05d6 0xad415d898310c6) (w 0x260e1ec82a10a22 0x3dc1068d8713cd 0x356c52a8fb497d3 0x30f628a800e94ab)) (q (w 0xd4c4c185cf1d0a 0xedc5af49838a2e 0x115c38f849b0762 0xf6442982bb126e) (w 0x2fa615a8be896bf 0x218c43884c71305 0x2922625cbe90a22 0x24340c885ff0266))) (q (q (w 0x3a7c15d827904f6 0x291c44c81db05d6 0x14544c184c1098e 0x312c288851706a6) (w 0x1b741db8eb09307 0x8d410d82cd1c5e 0x4cc0a88201041e 0x65c0c8845700b6)) (q (w 0xaec13c827b126e 0x76c26088cb047e 0x14444878b5f1b62 0x312c4c188530a2a) (w 0x334202dc51706a6 0xaec47f84571626 0x24041758ffd1f4e 0x16c47b88f3112e)))))) (q (q (q (q (q (w 0x145c1a982a10a2a 0x269c556405b8a22 0x65c76988dc832f 0x217446f8c2105d6) (w 0x16c46788d11126 0xd4c288851517d2 0x32344c2405b8a2e 0x1efc3e184c71336)) (q (w 0x8ac3dc87d10f8a 0xd4c28a851100b6 0x3a02dc9910a2e 0x173c3e585c31776) (w 0x38f449c427b8cea 0x145413d82bb195e 0x3c324c1c05b0a2e 0x3aac756886b08ae))) (q (q (w 0x76c85b80cb0b9e 0x316c19d8cad06d2 0x175c2a68575202a 0x16dc13e8bbb0166) (w 0x19d408a82b504f2 0x144415085150a2e 0x15b42e78b4886d3 0x89c0d281b103b6)) (q (w 0xda41a9456d8a2a 0x14544c1827b0a2e 0x17a213dc05b1322 0x1bb43c0830b058a) (w 0x258c39a872b0b3e 0xf647a58b19197e 0x157c260874b08ae 0x20bc28a88cf0542)))) (q (q (q (w 0x144444988d1114e 0xda42db8e8a86d3 0x3b4c28b835311ba 0x264402d827b0f7e) (w 0xdb468c87e280b7 0x2374099815508ae 0xf6474582bb14b6 0x233c46890890f7e)) (q (w 0x16c28a85110cea 0x13042db8a4684f7 0x32b42eb901486d3 0x8842a685b71776) (w 0x28224c1c6751b22 0x280c09089bf15de 0x48628b85111cce 0x42dc227869d1aed))) (q (q (w 0x15f47fe80311d5a 0xda44c18121041e 0x5540d182210a9a 0x9047a98133033e) (w 0x9e41388a5b1b22 0x145c33a82b50576 0x28aa090c5110a2a 0x26f216ac9e705aa)) (q (w 0xc1c63849838442 0x3dcc10249839306 0x5540d182d51306 0x48428885150cea) (w 0x38f449c801285ab 0xb8c090851704be 0x361a12fc67505aa 0x19d4171825f041a))))) (q (q (q (q (w 0x2df212fc2d50242 0x48412f8e3d1272 0x2d544c241218a2e 0x5541b48b19089e) (w 0x19d413e8a5b0266 0x3a0428a85110a2e 0x1f143e187c107b2 0x16c13d81210456)) (q (w 0x16e28a85110a2e 0x2fac2278f8b1309 0x1f043e187c50fa2 0x3f5c30d8e808243) (w 0x34643d6425f8cea 0x9ee16f882b0266 0x39443768f3f0a55 0x1c5429080cb0e6a))) (q (q (w 0x130485342d58f8e 0x97c4c2827b05aa 0xf643e387c50cea 0x1efc09087c10f86) (w 0x145c288805b0456 0xbec740425f8a2a 0x145c3df812104be 0x48602d85150a22)) (q (w 0x258c39589df0b39 0x3a12fc3d90a42 0x1624176854d1d66 0x9ee28b85151f16) (w 0x330a16aceb30a99 0x1cac2cf8e790f02 0x2c6429089630266 0x19bc05984c111b2)))) (q (q (q (w 0x20ac331436985f6 0x17f448c806b0ed2 0x115c2988e8b06d2 0x234483988dd07b2) (w 0x14542888675119e 0x1232295c5170482 0x68c093812b06e6 0xa0c30f8e79033e)) (q (w 0xdce28885171232 0x20ac14284211aa9 0x19d433785110a2a 0x32c216442185f6) (w 0x15d480a833b1a12 0x148439589df0bae 0x167628b88490482 0x9042ce84571e65))) (q (q (w 0x212413d852b0a2e 0x108413a8c9b0a9a 0xdcc3378e550982 0x9ec295867505f6) (w 0x2faa1b9c5111092 0x1ccc41e89bf08ae 0x59c5b944219072 0x4bc061848c8b3b)) (q (w 0x363449740c3824e 0x24c43f8889f10d6 0x30c0ed8a470b9e 0x83c850857d0062) (w 0x14542a6851701ea 0x3442061c5111092 0x362c2108e670466 0x167412085150186))))))))) (q (q (q (q (q (q (q (q (w 0x212413d852b0cea 0xdcc2a685170a22 0x145c2a689392046 0x399c6198d488187) (w 0x2284110800f1a22 0x167428b85150186 0x30e33a85111092 0x1a72097c96b0a99)) (q (w 0x144428a800f0a3e 0x30c4688801284f7 0x1b21b9c69d02aa 0xbe40c8818d075a) (w 0x1a740d88155017e 0x153449c837316fa 0x21242ce80c304f6 0x144428b86750242))) (q (q (w 0x144434e40c380b6 0x141198d8a8243 0x63628b854d044e 0x5c41e81d9104d) (w 0x49a13dc20f2016 0x169c07786ef0086 0x88c28b8d8b03ee 0x1c7c24e4373946e)) (q (w 0xeb640a8b1307b2 0xeb444c89f117c1 0x329c20d828505ca 0x169c2c485db0cce) (w 0xc4227857d0af6 0x694093812b0266 0xdcc00380f504c6 0x1d2c0c6822304f6)))) (q (q (q (w 0x14540d88121017e 0x30c02d884906a6 0x2e1a018c5170a22 0x10bc7da80e901c2) (w 0xdfc1db87170eae 0xb3471786dd0db6 0x3522090c23f07b2 0x76c0d280ef01ea)) (q (w 0x218c09081331806 0x23cc46888b510fe 0xd4c28a883b1166 0x88c2c9821b0a2e) (w 0x265421041278a22 0x7dc418831d1e36 0x19d407780f503f6 0x63628882230a2a))) (q (q (w 0x20c439481410241 0x208c0f588390dc2 0x1a2c3ac41eb903e 0x150c5458fb50982) (w 0x8cc67d8d8b0fee 0x98e0a084ab1bfa 0x10bc66780e91e21 0x26cc24d8379076e)) (q (w 0x4fc5cd872b13be 0x21d441087db1b46 0x49c1ec82631102 0x76c0f580830062) (w 0x212410d85930446 0x145c1a9805b0a22 0x20e2af85150186 0x25ec2278f8b11fd))))) (q (q (q (q (w 0xb1c36e89a90a4a 0x1f9c11f83c705d2 0x20c44b887d0f36 0x49c018821b0a2a) (w 0x16c06188490a2e 0x1f62041c1db0abe 0x20c35288550282 0x16c42480c30332)) (q (w 0x32b4021408383b6 0x1aac2278a8b025a 0x4b61ec84c9201e 0x1f543ef81210fb1) (w 0x2e6a09fc593025a 0x4fc6d1849d136a 0x145c1a9851507b2 0x1f9a09fc1db0a22))) (q (q (w 0x225c43e879b11e2 0x6340938083027e 0x76c0f580bb0062 0x212410d85930446) (w 0x30c28b835300b6 0x1f8a041c55f0a2a 0x20c4678879025a 0x6940ed81eb0176)) (q (w 0x88c2c9821b0a2a 0xc40c6855f024e 0xd4c02d85111092 0x1f8a018c5170186) (w 0x224c3cb8f8511e2 0x21344628120825b 0x113c22b85ed1f16 0x13240a0900f0d56)))) (q (q (q (w 0x89c09381b10b26 0x157c02d8849000a 0x83c0ed812d07b2 0x30c1a9821b0a22) (w 0x3ed209fc5150a2e 0x13042a285231aea 0x1fdc7de8a8b0e76 0x1f646fe8cfb0242)) (q (w 0x4fc3ee87d50fbe 0x145c1a98515025a 0x6c42c980190436 0x14113812703b6) (w 0x157c02d80c31092 0x26cc1dc849a8033 0x21e46d18b9b0e56 0xd4c28a83d90032))) (q (q (w 0x30c28881db0a2e 0xba44c58d4e8033 0x21f43cd87e7047e 0x76c00c8861112e) (w 0x16c42480c30a2a 0x257c29240198436 0x4ac099844f059a 0x3ff2093c0f5034a)) (q (w 0xc608b85150062 0x86c05f81270fe6 0x30c43e823f1162 0x45c02d884910c2) (w 0x3e743cd83c71626 0x144428a88f30332 0x4b60078ffc824f 0x7ac0d280990ea5)))))) (q (q (q (q (q (w 0x88c093818d172a 0x157c2e78ffd025a 0xd4c02d88490436 0x3e7428b81170186) (w 0x1a02093c5150332 0xc34634845705ce 0x1d5437185251e76 0x1b4c36786cd1352)) (q (w 0xe7c62e413f847e 0x4fc4bf88ff1f16 0x19d42af8235040e 0x22c447a883711ee) (w 0x218443e823f112e 0x173c3cd83c71626 0x23cc09682651ffa 0x16c42480c306a6))) (q (q (w 0x14440cc8f9d022e 0x49c0c6c5150a2e 0x63400c8030824f 0x14540968127033e) (w 0xbb45354031822e 0x234041854d1692 0x30c02d88490a2a 0x640ed81b10a2e)) (q (w 0x29ac2b64127822e 0x21240418f8b10d6 0x6840cf80c300b6 0x173c09381170032) (w 0x13244b3804c8033 0x21e442e87e3047e 0x16c42480191126 0x30c1a9803107b2)))) (q (q (q (w 0x76c0d88517022e 0x300c2e781208033 0x22cc468887f10c6 0xba442b404d9076) (w 0x1a3416682cb047e 0x20e0a08cbd0e46 0x1f8c2e7800f0fe1 0x49c0418690824f)) (q (w 0x6410d835307b2 0x14542af821b009a 0xc402d85111092 0x145c08b80c306a6) (w 0x1a5431e401983b6 0x2a2c4bf856f0fea 0x9943f8813f150a 0x33ec3fb81270b9e))) (q (q (w 0x1f843ec8dfd047e 0x1f6c3f587dd0faa 0xd4c2af87ed0fc6 0xedc43c404d840e) (w 0x168c22b900f12c6 0x1262041c4c907b2 0x97c43c41279b66 0x49c7c5844f201e)) (q (w 0x13426483d90106 0x16c4248515009b 0x145c08b80c306a6 0x8d40ed81b10062) (w 0x353a00cc5110032 0x1fa460182e91e4a 0x21fc431879d024f 0x14540ed80191132))))) (q (q (q (q (w 0x16c28888490186 0x27c41844019822e 0x1b5c2fe86e31c2e 0x218c44c8a9b1492) (w 0xa0434a8190827f 0x2fc70b85891f16 0x22d44828e9f1d5a 0x1b3465c897e831b)) (q (w 0x24344f883090dc6 0x8fc09f8133031a 0x2264431879d024e 0x6465428eac827f) (w 0x218c2a18cb914a9 0x21fc28b83530062 0x144442489f10186 0x243c0c8811700b6))) (q (q (w 0x226400c813f05d6 0xc443f805b1092 0x144408b80c306a6 0x20f209fc5150a2e) (w 0x54c0a88235041e 0x1e74093813f031a 0x145444c887f10c6 0x30c02d85111092)) (q (w 0x7d2093c019022e 0x113c7c5413f9e36 0xa443698717199a 0x4fc0a981a50196) (w 0x8d48058207041e 0x45c061835300b6 0x4fe00c80310a2e 0xd4c28a804d0469)))) (q (q (q (w 0x30c02d88490a2e 0x1a740938031022e 0xf1c828404d8a22 0x115c155897f03b2) (w 0x2b9400b8831104e 0x175c2d9418d82a6 0x150c75585750323 0x1d546668fb508ae)) (q (w 0x1b4c367833b0e2e 0x694065829114da 0x402c103820f031a 0x8fc026813f046a) (w 0xc41ec85110cea 0x145c08b80c306a6 0x217a026c1270032 0x32c7c5893f13d6))) (q (q (w 0x8d41078cf3034a 0xc428b80c306a6 0x21741e3808d0032 0x16c28888490f1a) (w 0x1f6209fc127022e 0x1e341e3813f1e42 0x2124026885d10ae 0x49c018811700b6)) (q (w 0x3e2c227825e809b 0x1f6c6d180830932 0x1e3c0ec8879078e 0x3e2c43d408390e6) (w 0x7641a98715089e 0x390209fc8730f1e 0x1304263888d1f32 0x54c0d280cb027e))))))) (q (q (q (q (q (q (w 0x8d4805820f03ea 0x13444188770106 0x145c1a98515024e 0x45c061805b0a22) (w 0x3522026c0190062 0x2df2093ca3703d2 0x22342e18675152e 0x89c44184c1098e)) (q (w 0x2d0c24e413f800a 0x3d40d28133027e 0xf1c0ec900b024e 0x21e443f878f0106) (w 0xf6402d851510e6 0x45c06183530062 0x13411980190a2e 0x2fc5be40838a22))) (q (q (w 0x3d942f4413f8256 0x1a3438c875b199e 0x113c046823f059a 0x4fc0bc418d87b2) (w 0x38340c6812b0132 0x6940998061044e 0x16c42485150cea 0x145c08b80c306a6)) (q (w 0xc6119821b0062 0xc407780f5024d 0x145c02682330106 0x155c49c40198032) (w 0x3ab422b8eaa8063 0x236c1548710809b 0x9045fb889910c6 0x20e6cb88d080c3)))) (q (q (q (w 0x1f1204cc62b0f39 0x9f4657406180c2 0x2614061cf8b16aa 0x145c0188511089e) (w 0x2ce405241278032 0xacc29883690166 0x31bc5f385df11ba 0x233c28b8675041a)) (q (w 0x224c28888d10a2a 0x2eca052c0190f7e 0x29442e82a90e22 0x224c3df8e8b07b2) (w 0x2fdc28a88cf11a2 0x29609385110032 0xf1c1d98ccf0f35 0x1bac4ef89a90a4a))) (q (q (w 0x1f4209fc30f0dc6 0x32bc30d82a917d6 0x3e2c70b808d09c2 0x5e609f82a11e7e) (w 0x1e4479483c711d5 0x1840bc88970f72 0x35aa030cbf70062 0x83451b85170876)) (q (w 0x24346ef890e82f3 0x2f9c2ef894b0166 0x4fc3738ead18de 0xa8402d830f022a) (w 0x184222820d02f2 0x2fdc28a8517014a 0x16e09385110032 0x2f9c4f38f531b99))))) (q (q (q (q (w 0x8340bc8e3f1b22 0x22b41208353106a 0x145c018867500b6 0x1861ec8bb280b7) (w 0x408a052cde91219 0x49e01882b71cee 0x191c09fc05b0ced 0x6360b190a282f3)) (q (w 0x18820d0c1630425 0x17fc53241e98666 0x89e5ac838683d7 0x2de46dd816303e9) (w 0x33c4110896b019a 0x36ec0b5425f9122 0x5ae0b1816705a2 0x194c5b08d0507f5))) (q (q (w 0x1ddc36f82271ffa 0x3aac1c3830d0dca 0xbe4139825f19f2 0x6ac0d881af05ca) (w 0x1f1a12fc05b02d6 0x2f547128205108e 0xc1c24381db1b02 0x5ac0d581b104be)) (q (w 0x3ff212fc05b05ca 0x178c11b83d915fe 0x1bb418442638bca 0x98c148c75b04e7) (w 0xe1c2ff8cf10b2a 0x98e2e790731d56 0x41cc13186d10cb9 0xe1c2ff8cf10b9e)))) (q (q (q (w 0x3e4c02642639d56 0x377c31887cb089e 0x1dba168ceab0bfe 0xb4626082d104e6) (w 0x29ac16886d10dbd 0xe1c678826310d6 0x36ec0fa42639d56 0x22844b58225031a)) (q (w 0x9020c6c6510442 0x16c12f818d04c6 0x93411982da844b 0x16c0c681a10426) (w 0x13438a41a1841e 0x77c5238ffd1d5a 0x358406581b103b6 0x282c0b381ab1ace))) (q (q (w 0x63412081a1043e 0x15e431741a180b6 0x1b9c4ef894b085e 0x3cfa109c30f0dc6) (w 0x194c1c54263a10a 0x84c1e983d91ffa 0x6762a681b1033a 0x84e51a85cf0655)) (q (w 0x6ac13180cb0339 0x17fc1098155035e 0x87c755838719e2 0x63412081a1046a) (w 0x634112809b00b6 0x67602d817904be 0x68680f82ed0cd1 0x634720816b1a21)))))) (q (q (q (q (q (w 0x16c328822112d6 0x5ac2a681a082d7 0xc60bc819d0062 0x4be106812f1a51) (w 0x2292018c05b0062 0x23520b5ca311562 0x80c75e81798ba2 0xba452c8922831b)) (q (w 0x157419882e505d6 0x192451042258ab6 0xcdc2ae855716ae 0x155c37a818c84bf) (w 0x51c7bc418d8ab2 0x36ac4418649044a 0x156c19a85571cae 0x290c580426391ee))) (q (q (w 0x3b3a168c2030542 0x2602183ce990912 0x360416888d504c6 0x98e0c688670406) (w 0x155c0bc85771225 0x98c10383098ab2 0xcde23b8bf084c7 0x204410185711b01)) (q (w 0x1a1a1b4c8b704c6 0x220c1128d5b139a 0xb44433825f033a 0xc1c48f82031b02) (w 0xc2410382631022 0xda40c681791226 0x19243668d5a82f3 0x245c3438dab0dc6)))) (q (q (q (w 0x235444185cf044a 0x81c1b48179029a 0x247c13188110612 0x63443382d1060e) (w 0x36042ad83350aae 0x3f5404d41798406 0x155c10183090466 0xa0bcc1790ab6)) (q (w 0xf442ee418d97ca 0x156c2ac83350662 0x4345dc417982f2 0x10ac4f08632833b) (w 0x250c0a3871c8407 0x97e8208936844b 0x5ae0b58a3110e5 0x10aa131c9451145))) (q (q (w 0xaa454a42d19a3a 0xc261508298860f 0x17d2198c5a91115 0xcec2b98a6d046e) (w 0x76c57a4335840e 0x19242a485f886d3 0xe2e1fe806686e7 0x18bc31985ff04bd)) (q (w 0xce60bc833884bf 0x27a21d6c1791385 0x5e453143b982f2 0x106e0bc8abe87fb) (w 0x298221dc1791609 0x5e4009448d82f2 0x260bc80088027 0x316224cc17915f5))))) (q (q (q (q (w 0x5e465a44ab82f2 0x14ae0bc8c3e8a3f 0x30e22abc17918fd 0x5e4276455982f2) (w 0x156e0bc8c5c89db 0x13fa2aec1791a45 0x5e43b844ff82f2 0x15be0bc8dd68adb)) (q (w 0x38fa2b8c1791ad1 0x5e4702457382f2 0x16760bc8e528af3 0x2df22cfc1791819) (w 0x5e45cf45a382f2 0x16a60bc8f708b4f 0xcfa2edc1791891 0x5e4271433f82f2))) (q (q (w 0x17b60bc8a0489c7 0x2aba224c1790891 0x5e471c45f982f2 0x18860bc8d0c8c3f) (w 0x3baa27dc17909f5 0x5e4741462b82f2 0x107e0bc841e8d03 0x328a102c1790409)) (q (w 0x5e4042468b82f2 0x1a560bc8f26810b 0x1c0229ac1790a69 0x5e447246a582f2) (w 0x1b460bc8aa48d57 0x3f6212cc17904b1 0x5e472046ef82f2 0x1c760bc90068e03)))) (q (q (q (w 0x338238fc1791efd 0x5e484c472382f2 0x10c60bc84308e53 0x2ad2226c1790899) (w 0x5e455e475382f2 0x1dc60bc8cae8eaf 0x35023cdc1791995 0x5e436147c782f2)) (q (w 0x13960bc84e48d87 0x23b223fc17908fd 0x5e43a447d582f2 0x12a60bc84a88e93) (w 0x23f23f5c179156d 0x5e40c747ed82f2 0xc0e0bc8302831f 0x31aa3f9c1791539))) (q (q (w 0x5e4560481182f2 0x5960bc8164902b 0x182a275c17909d5 0x5e4061460b82f2) (w 0x5e606d8e9a8187 0xb8c16f82f913fd 0x47240fc941046e 0x20861ca811b11c2)) (q (w 0x167615b859d04a5 0x32aa1b9c3730bed 0x229a411c3170632 0x1e43c9482b8b9e) (w 0x3a41ac8a70f27 0xc64548483985f2 0xc5456a485f862e 0x32ec61e4867862e)))))))) (q (q (q (q (q (q (w 0x151c41a88031216 0x200c5f6882b117a 0x20ac45e8649106a 0x20d45f688029107) (w 0x22de41588bd0c92 0x235641587051179 0x13042638d0f1191 0x50450e87df0936)) (q (w 0x115c2148a1f0e26 0xc5418985ab118a 0x22bc0078649062e 0x235428885151166) (w 0x220c43a88b71156 0x200c41588bd0a8e 0x4fc4014883906a 0x310a09fc883106a))) (q (q (w 0x774295853b089e 0x1f7c26084c71166 0x232445787510936 0x1c8409f86430c9e) (w 0x1d6c3ac868d0e2e 0xc4418a823f10be 0x16c41588bd062e 0x4fe41a88031106)) (q (w 0x200c441805b180d 0x22f409f8875106a 0xc3c447413f9056 0x115c21487190dda) (w 0x2f2241ac3170626 0x1744453485f93be 0x4fc46ac8b9116f 0xc5c1898b06827f)))) (q (q (q (w 0x50414b87de91b7 0x219c25088030266 0x19da14bc317062a 0x30d42b743158c96) (w 0x1286197850d09ce 0x22f2325c7931005 0x39d45e347939056 0x238601686769057)) (q (w 0x11ca441c88311a9 0x76c7cf409d813a 0xdc663844a91cb 0x5445b786e11566) (w 0x220c0ab815502a6 0x4fc42c810b0a2e 0xde09f88591b5e 0x23145b481b11069))) (q (q (w 0x39dc59f82a116de 0x34a45638d6b0062 0x22e445e805b041a 0x220c18885d10b9e) (w 0x229c455813f10b2 0xde459803702a7 0x4fc42c810b13cd 0x22dc45c88b302a6)) (q (w 0x1eec15c8d4682a7 0x236c0658459118a 0xc4c4558f390852 0xc4e09f8859062e) (w 0x42c6a382a1061d 0x4fc42c888f0626 0x1d64376871711aa 0x54c11b85e90eb6))))) (q (q (q (q (w 0xc6401b87df03a2 0x22cc441888f062e 0x54e174904e806f 0xde45380370c95) (w 0x2164288814d025d 0x4be01b8883027e 0xb72189cc070f25 0x8843ef85731072)) (q (w 0x173c2ff88bd1376 0x10445788a71192 0x200c18986750a1a 0xdc4478317025e) (w 0x4fc42c8883118a 0x2f7c411412f91aa 0x200c45788c910ce 0xdc02d850d0082))) (q (q (w 0xa5c01b43139106 0x220c41187590e42 0x22bc32787928c97 0x1c8414b464b8c96) (w 0xdc32288af0eb2 0xb043558300852f 0x8dc3398e6917ce 0xa5c2f185e90bfa)) (q (w 0x153460e83ad1422 0x19dc32588c918fa 0x83409788750626 0xc6418888c511aa) (w 0x216401b8883062e 0x113c061412f827e 0xa5e2ae80c2827f 0x22e445e83138b12)))) (q (q (q (w 0xdc18885d10b9e 0x1c1201bc8a7025e 0x43c382412f8082 0x151c34d8c2c8623) (w 0x8cc33f43178c92 0xc443828317001a 0xc5e3d389510a8e 0xc6602086650a71)) (q (w 0xfe418c87f30919 0xd1c1c48b57001a 0x30bc296833906c6 0x19242a383a30ea6) (w 0xd3a18cc3170636 0x30bc1f38389000a 0xc6419783170746 0x1fea1a3c5470c92))) (q (q (w 0x151c2f983191232 0x21ca18cc3470c92 0x1b6437182c7061a 0x37821a3c6af0d5a) (w 0x18d459543638866 0xd8c2f9848d1526 0x4bc18b85470c92 0x16ac549868a86c7)) (q (w 0x8021c4c5470c92 0x3784313834d07e6 0xcb41c4848d0e9e 0x19248028dab134a) (w 0x4bc18b831b0a8e 0x19618c886500ca 0x192403283331b55 0x175c59540658a8e)))))) (q (q (q (q (w 0x1941978539021e 0x151c32483230a12 0x14e2191c64911c2 0xe242468de1021e) (w 0xce41d583a706c6 0x19409783170636 0x151c1a540658646 0x3b92032c0650632)) (q (w 0x444224412f85f2 0xc5e08785188223 0x32c18ccbad0335 0x7d46f181bd0612) (w 0xc7c212810f0f66 0x31942fd8c2d20b2 0x4cc50686fd104e 0x5540ae816102b2))) (q (q (w 0xbe400482550c9a 0xc265ec8d2505ca 0xce2191c61d0671 0x3444102432d87ca) (w 0x2bcc509434b8442 0x66a1a6c2c320aa 0xfb419c436395e6 0x335c31d858f17de)) (q (w 0xe2630882791c36 0x6f447985111015 0xe9e44b87c31a9a 0x1ee43c881bb1001) (w 0x7643ca43ab965a 0xd8a1f3c8b51122 0x3342a443ed828e 0x19d460a82551876)))) (q (q (q (w 0x1eda1f9cae9021e 0x1bb4676830f14ee 0x2cd2219c8430e6a 0x130c5a3448d898e) (w 0x1a2a261c037098a 0x1eaa284c10f1976 0x130a0ddc81b0376 0x18cc08d835b04da)) (q (w 0x34d430985210a4a 0x18a408b8921121e 0x2c2c097856c8be7 0x2a2a097c2df05c2) (w 0x16c69442e193c6 0x99417386ba8c27 0x168c79d82c71812 0x1d64376868d1352))) (q (q (w 0x1e8c2f381d90eb6 0x18ac11f863b0bfa 0x19fc6d6821b110a 0x21044928929008a) (w 0xf6444e87c91222 0x90428a805b0a96 0x113c2e880370a2e 0x114422c845508ae)) (q (w 0x1f9428b82410b9e 0x185462942e780b6 0x76c796418f831e 0x1df4784812b1352) (w 0x30b479e80a70146 0x24cc2f7828305d6 0x19d42fe827d0c2a 0x51c5170a2a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8486502173637977514081),(4,1474695),(7,129207583326388),(9,1474707),(11,80273610948624),(12,1040454120140644467),(20,554663636047047513434815135892),(22,15101321425),(23,6973684503214724161686),(24,1040449174217416819),(27,67),(28,76170849999845027173818400),(29,1121525515335147634),(30,12618117929805699014681),(32,16980386015),(34,129208052793483),(35,76473265944722270825103475),(36,2535548817783202240660741470543901),(37,63144090313623758366330402801736433681),(38,1117021365481447511),(40,9150296712869919252510),(44,2535563671553438754935985439768602),(45,127008559587443),(46,16846266539),(47,94905288935630121780789279),(48,103367400765086945107173401),(49,571996610391470020608471343159),(50,1058472921126355058),(51,121510666362994),(52,12618117929806302994457),(53,134705946517685),(55,86871888109601),(56,136129065544266653944101787685919234596870),(63,1013432522309337202),(64,76473782525632072283234459),(65,1008923974476439630),(66,8486515705333084250312),(67,708186330525489717430808944659),(68,93702598165047054264844328),(70,14564114486),(72,1013431425616298014),(73,2028471242300489109506482273075206),(75,8043618172539943247899),(76,1008889885388103696),(77,1917108),(78,517287690242628605853346771535619414253600),(80,7896012694752607789190),(81,12455271857770872753202845162335118648816447401258909813973051),(82,9298276029017134923869),(84,116010826260627),(85,123709487775768),(86,123707273224246),(87,139104932315166),(88,126034796605192810220724249),(89,139104597401788),(90,9335174020214560301213),(92,65289927079803932852248712),(97,16711999704),(98,66498779238556251163148428),(99,123155906150433),(100,995394484165582994),(102,1058448728715944075),(110,1135043453391888462),(117,986406528176349318),(118,118477903405421912725274630),(130,64986920965243517267132554),(135,14967038066),(136,1022419930287652978),(138,14967062708),(143,963870386419859479),(144,1282437145588588169503867508872468180469301274),(145,581898921927556945864444559499),(147,1121523315171074231),(150,122610177704026),(151,75565021909394467545366662),(152,75868618540450971573862515),(157,123155503390753),(159,16711999577),(166,14429937823),(167,1825580289944514897476308764278790),(169,11584848044704326213661),(173,119852807495711),(175,139103657795805),(178,581901642010853739663337873546),(181,138550948626493),(184,75566055066678583721443484),(185,113648177610738079072419930),(186,4462669911486872350414054800654482),(187,123710024876111),(188,11437526309087280939033),(189,136905573990609),(192,128657894129697),(195,8228243255208392794269),(196,118208171524129),(197,106394770402113081544810528),(198,70730646949631097253601377),(199,9150643533480057020530),(200,1126029115097104554),(203,2535600816705977789725482202652727),(206,968376186748067955),(208,9298280536465590632563),(211,8191075032089131925643),(217,15101321396),(218,10604478497),(221,1134993975837728793),(225,123155906789409),(227,85766202204185),(229,16644882552),(231,12987642858151246266397),(234,6509830169),(244,1135043461982560371),(245,13873000950870357991480),(250,873790146729820294),(251,873792345753075846),(252,8670843511388631089286),(253,124804368777350),(255,75566387144096309264662698),(256,873797843311214726),(257,36573843362474465589395478),(258,180),(260,1751956332824813574),(265,1135035759427330109),(267,113652309244507546731610184),(270,1342130966025822218),(274,27506087995559712257204246),(275,1135035759427559515),(276,2332739577330310856690096788619295),(277,123155503128600),(279,1414190210337841178),(288,14362787926),(290,10604134430),(292,129208119910464),(293,100617462112370),(295,102816485367922),(296,1139547609688113266),(297,1121499123901980838),(298,102816619585650),(299,2535600816706162261670368614023197),(300,73752629421246646180028530),(301,6936818045460558168178),(302,859166961513258265664530341919),(303,7626810007714493832351594782195768),(304,127005874872384),(305,708176663915671796788658708502),(308,9224471030625125965938),(309,114859759342597481028821024),(311,27808651527870649867649046),(313,238048629981240),(317,571996004157672785518852653089),(319,1121523315909263513),(324,85767208820764),(325,139103053250593),(328,203963769520184),(329,75264155684704996470218931),(330,123155906756641),(331,9187537022178641584322),(338,136354878693581),(359,9187577556224219463794),(360,240186967199498103152007438358),(362,75264192582700590867849331),(368,1139539913509388469),(371,552176269512654650961665138767),(374,1121523315976642774),(378,4611978784841578840090),(379,940939013525403961419945697309),(385,127005942538354),(386,13023797680640209903647),(387,309519768837001461512527880214),(388,6899906535768206827634),(392,15772344434),(393,1121525515335508162),(394,14899961970),(395,1008928926708514930),(396,19647258430245742634549270),(401,9187582042779671871669),(402,14794739153262386675778),(403,1121522766153703619),(404,37783396492986988307562525),(405,1134992873239355453),(406,8080642294216836841666),(408,856729468851422489244722987090),(410,41543324348210360406924907378681241622),(411,1013428127752511641),(412,116561924391106),(415,76473708711630331725807810),(416,70125962426643834552836167),(418,12027736546106405347334),(419,10589268800828678160416),(420,67103352950441143818174599),(421,137454725587098),(422,4421956529798799172582221770121238),(423,117661167575174),(424,126457260597382),(425,14362820694),(432,127243279833567804797796360),(433,18136064199188913963876374),(435,8597218688323234226386),(436,999886538988003467),(437,1135044009322422387),(438,123155771932705),(441,1099004767009914994),(442,8043618172533433688091),(445,139103456174267),(446,1585320401323024416),(448,12175328513094859710474),(451,16913350780),(452,5050872178461140509467297585733746),(453,8154442783510117376146),(455,86871619780641),(457,123155772538913),(460,3579082725450198745120),(463,9224493562370111152295),(464,129207449002171),(465,1126029114627170474),(466,9187532510879211233394),(467,1004422573872332833),(469,10604445729),(470,1139534415615557826),(476,1139532216458084546),(480,1121496924475826326),(487,1499200),(493,1139547610426384589),(495,9335052420824926757018),(496,76473708734158224930390204),(497,12470512453668838203410),(499,15033983009),(501,120410819158130),(502,27505276271257128777539606),(503,6369280797389296321104462620360763),(505,569519823729341132465121779826),(506,120410684416114),(507,621515420999642051045511200883),(508,981902380739747986),(509,5071181823954766790326662043091059),(510,123709286916290),(511,1035883993750577183),(512,3579082731498452025370),(517,85767141957691),(518,16617236399593237087901235419493253126),(519,1693488165703065656),(523,571983612040409045366091284506),(525,1121520016837673154),(527,1004405533523132566),(528,41875712459469585054825261708742418511),(529,3579064714900919287830),(531,3579439765654531617179110517549393493321203744),(536,9335178530411660394676),(537,3772978842397303845547785587269664),(538,119861331779735),(541,1013429226861772953),(542,66497856766229733121884193),(544,8523413698176286384262),(545,139103322169458),(546,15503646784),(548,103366643630194),(550,69823546725023105737212018),(563,37783396411922745173434393),(566,9335065933273478987933),(568,37782289539703984942719001),(569,7708108006276379231926934898696224),(575,9187491980684071288992),(578,58639839069354975934070898),(579,123707608785053),(582,37783211994024354503131168),(584,9335169523211801641112),(585,571996609764109550677863374870),(587,123710025154646),(588,9298280536465255104627),(592,9335110970919221797058),(595,710612342524821478048868286486),(596,8671010168767589605490),(597,1121515618656944322),(601,1059731987518848873676346228762),(607,619037123106316535034809565299),(609,2515308503280075556285756197109812),(621,9335174020214560358581),(622,14362001441),(623,4237311749011185027091816076414821594164592668),(624,981868287690743863),(625,9261305980226008473794),(626,1121520016971808928),(629,9335110974217756622962),(630,995415927595483293),(631,1139547059865100403),(632,1053928079074238523),(634,1116978477548445729),(636,8671014676764995264626),(637,1589428),(639,1139532215182966941),(641,137455329632370),(643,85772108038177),(644,9224389972980739301490),(645,1116992767508553759),(655,1139539912905294018),(660,3579060206900091281433),(661,1013430876867412128),(662,1062978720179241074),(664,41875712444584986988392238206501191712),(665,15705071695),(666,76473229073771364003094643),(674,194620672491619),(675,129208120270962),(676,15705358563),(677,15436898419),(678,15705333875),(683,9335110974767915237570),(684,8302034753247082201248),(685,1121515617918664857),(686,9187537022178238865602),(688,837722862441324602),(693,4464575984432851640345),(694,1474739),(695,8302034753247350784194),(696,9187460452737296728210),(697,12550856883),(700,101167351980179),(704,2454431560583041301546289728946210),(705,8744815164959368052930),(707,1621353597059530792),(710,9150548930945954291766),(712,11806749441829015871520),(716,389297982911288827668288268795826355191814),(717,569519521498012310903213572211),(718,1121499123834855559),(719,76473745632143924662911090),(720,1121523313090437255),(721,1474731),(723,1135043460505960562),(724,12349530292),(725,9224493562369775411314),(726,8486511163792654278743),(728,1126029114627145908),(731,1139533316036698293),(732,123710024925242),(735,70126220937816629493055603),(736,1819514179955556396),(741,299616249482075199291347124249),(742,128658297323616),(745,213862125977678),(748,136351656124432),(749,122607627395186),(751,134702456807590),(757,1917123),(758,1474726),(760,85766269313055),(761,281388759364315432095647388939581475090411104866869270),(762,1126034062429274226),(763,1126034061355532402),(764,1013431426891710658),(765,1126024165750882418),(768,13872496542212319518776),(771,13724918087124272185396),(772,1004389588792131648),(773,9335174026811563065458),(774,139104933027954),(775,9224493557421100908658),(776,136905640812658),(777,8523413693229624975475),(778,139104664068210),(779,9150296712870456139806),(780,708176664100139236426242064415),(783,8302030247998388715677),(784,1013431425616593053),(785,74962440720620453369135219),(786,1135041810500395123),(799,139104932790350),(800,16980598898),(804,16846250098),(806,16845856882),(810,9298289545313575714931),(812,849264650346164774728439889952),(817,1053962170041901149),(819,136354475212833),(820,1135044009792184435),(821,76473782584179418134610125),(822,11807033228536776048672),(828,14351864145614343323654),(829,13651153631026661179442),(830,14499438098204019736582),(831,8670987650769452613770),(832,9335151500016058122428),(833,14942159955973048975366),(834,15089733908562725388294),(835,11806461178467179749408),(836,3449143),(837,1126019767972823154),(838,3547451),(839,123314123386405015691821122),(840,12483723322),(841,64470093344386203849763575853694058513),(842,9335065933273479266464),(843,3219733),(844,8671010170964532240539),(845,71032989125551936765321330),(846,15033663521),(847,3449113),(848,3514649),(849,3547417),(850,1121515068632694968),(851,3416349),(852,3514653),(853,1013431974969450649),(854,3383583),(857,3514655),(858,3547423),(859,14499591248083033849922),(860,1139540462861721661),(862,12550717579),(863,3186983),(865,1013430325702033561),(867,3350827),(868,37783396492986988307603485),(869,222108463185998),(870,3383607),(872,75264118786712700137832642),(874,3547447),(875,3383611),(876,3416379),(879,14020088512500852293692),(884,1040433231030558870),(886,3547457),(887,9335174026810556432462),(888,9187460449436949430387),(889,963220717485135060304172531784),(890,127558852821175),(891,126035128862779262621941786),(892,14942313105852063088706),(893,15052993570294320398402),(894,711649014735487006),(896,1474727),(897,1035908187906162790),(898,15772401778),(899,3187019),(900,819718359335002163),(901,3187027),(904,188570606698528),(906,284755528881373903497283764246),(907,3514711),(909,1139547610023698546),(910,76472860111864994654159042),(911,102816619372694),(912,3514715),(913,1044956624149086402),(914,1022573837773095336522956595222),(915,1121523864993988761),(916,9187523507529656582328),(920,1589839395187032124),(921,1116972981198831736),(923,76473782453564032280920245),(924,26296350451642499535708185),(926,8276139231400080858977336694308914),(929,9150598470542459920441),(930,32947139636544433371283490),(931,8523395679932774555783),(932,69521536653585026551136370),(933,15033024545),(934,122408203798455938494070850),(936,11585118278274758623261),(937,8671010165468115255410),(938,3416435),(939,1139539913911894204),(942,15436283928),(944,9298280538115193675984),(945,16980361330),(948,36574286124867380446691360),(949,14698143858),(952,16711999668),(953,11806208973589243494429),(955,3416445),(956,1950089428668399638),(957,15436562490),(960,3383667),(965,8634089659018379493490),(972,7158178972145177116786),(973,75264118786712700204892274),(976,37056023646223041410304920798164672537),(984,123709487833112),(985,684627416971264024),(995,58639654529843450191429770),(998,127005942538291),(1002,1139534415212855456),(1003,122060489023623),(1010,126456051654710),(1013,127008694329524),(1014,1139534415481290912),(1017,136904701575282),(1032,75263934305764461755236509),(1034,1013432524255150144),(1035,117269494288334069109948482),(1039,51512655902103433705891240298641023007),(1040,209530010150096005081521412084636491548285924710367238),(1043,80273610948672),(1044,1135035764461666505),(1045,623997346813984908279941513330),(1046,9298280537014675341427),(1048,80273610948686),(1049,981886983951990811),(1054,1008886590141939808),(1055,1126021967399051459),(1057,12987070831177367224352),(1059,4543789635498434097596882393235481),(1060,1040432681274564761),(1061,249111617477254935836288426313509052342298),(1063,16617114724944771795730637837180223498),(1065,16912908412),(1071,1544801197003898905),(1078,1017933926738837618),(1085,9150593984536695742522),(1092,9261305976925929652339),(1098,157784281153568),(1101,11843327641718031310870),(1104,15772180667),(1120,999899733798363233),(1121,846825948315481241548315213846),(1138,824246153520562329),(1139,129207314784395),(1156,123709756268701),(1157,14899699826),(1164,2007219),(1165,1013393482733314071),(1171,97024930938033243708383254),(1174,9261387039519393898649),(1178,1139548159779496131),(1181,2629919),(1182,11843057410895304146969),(1183,12214255649),(1184,11437373169657520209951),(1185,10551947470165694996502),(1187,238048629948448),(1188,1017928977057505394),(1189,3449209),(1190,3088705),(1191,71334297747797115429912608),(1192,1058473471284658290),(1193,9187514500331140169928),(1194,29319698112917294823981078),(1195,36574286124865180886564896),(1196,1121520014421336178),(1197,26599578080260235488083990),(1198,13909362977973501091862),(1200,207262304370720),(1201,29319845736440270149992480),(1202,137454793089219),(1203,37782326473739374294351901),(1204,309521584070549424160954171448),(1205,15772115110),(1206,101167351931015),(1207,86441553801713007995387935),(1208,117269494288329120636485649),(1209,1058439931279917086),(1210,455617246170867498827846516767),(1211,999887088878035079),(1212,15033679905),(1214,1139547610761887858),(1215,11437526296992653131814),(1218,1117015867252736089),(1219,12617969311018801094687),(1220,2629947),(1221,1445688469694595114),(1222,309514328670813196232205615135),(1223,995363693812990016),(1225,1121523315238174873),(1226,1139548160450642122),(1227,309521584070576447957808676896),(1228,1715924790516776992),(1229,309519770017741720812610314319),(1230,1139513522008596634),(1231,999917325514956953),(1232,1292580927314640918),(1233,963850593868234838),(1236,3514721),(1237,2892097),(1238,1445708812874547232),(1239,1013431976446206112),(1240,37783396492986988710068253),(1241,3383643),(1243,2842939),(1244,2580767),(1245,37783211917454912755327005),(1247,1134987379708313724),(1248,6862904954082770862138),(1250,1013432525933666459),(1251,36574286156372784414244886),(1252,36574286084320138514333728),(1253,238048629981216),(1255,9261305974176143990899),(1256,1139539913509388492),(1257,2810167),(1258,8486340029207381065789),(1259,139104999932083),(1260,3449175),(1261,309520072913274905323253260317),(1262,26599578080272879938953242),(1263,3383639),(1266,657601420891791393),(1270,8670992131822111735862),(1271,9224362949182877229083),(1272,1117015865104793657),(1273,999901932352168075),(1274,14315123807345938333762),(1275,66497856869814173953056908),(1276,1139547609419415666),(1277,9187577550726460014753),(1278,16980361403),(1280,75565981279710536294424733),(1283,1035948325248360595),(1286,1022419930287661190),(1287,842273746773524594),(1288,130307631890598),(1289,86446239720617418101612566),(1290,9224493548622994382962),(1291,1139540463198052466),(1292,16980361435),(1293,85772108046369),(1294,3416411),(1297,1135044010932404326),(1298,12765664863547799822362),(1299,824242854582894678),(1300,127558852591799),(1301,15503646890),(1302,15436333086),(1303,15704768542),(1304,1135009371148263485),(1305,136355147202680),(1307,15503745190),(1308,136904835317790),(1309,15436791894),(1310,1117021912754765944),(1311,127008761372807),(1312,8486340030308973068315),(1314,842274297670262931),(1315,1135030266030686301),(1316,287236849089221411937397956634),(1317,3039553),(1318,986375740105891990),(1319,968361341596418201),(1320,37783211994006760236449824),(1321,37783211921949166198521888),(1323,8191075032089131925651),(1325,1126002723596443802),(1326,37783396497499936803749944),(1327,1116992773749678110),(1331,1116994974383554617),(1332,9298275992726473170974),(1333,1117021357562339383),(1335,128655344058506),(1336,1116976274834137143),(1337,12765561280206010277919),(1338,1950127362490720288),(1340,136904701657259),(1341,14630469663),(1342,1126029114626760843),(1343,1441275032503779360),(1344,1441218405574565920),(1345,842259452384034894),(1346,139103993348266),(1347,1414162721943117850),(1348,549693740342265190275968188480),(1349,139103993299125),(1350,819742001720664094),(1351,136352528539703),(1354,309519768837001462063827255318),(1355,1139548160517701813),(1356,128655344058523),(1357,11585073225236054728730),(1359,12214255647),(1360,1013431972485406751),(1361,571983611118188938019704406047),(1363,1292596872448065618),(1364,1693481561116835896),(1365,1396207697464320022),(1366,916113412467674390415538610231),(1372,85767141728287),(1373,85768417058849),(1377,15436636239),(1378,13872496542762007986201),(1379,15771943051),(1380,76473782579684614801621107),(1381,120407261962379),(1382,1121523315909501042),(1383,9187491965288492294297),(1384,842273747041992818),(1385,76170628670473784838586524),(1387,581901642158441217897450758258),(1388,8671010163816297185394),(1389,3579082729848245288992),(1390,1139544861244612796),(1391,170978420654112),(1392,1292581477406097430),(1393,15436316700),(1394,9150301219222755262584),(1395,10551929440923711389721),(1396,828762947421626482),(1397,100617461899411),(1398,8670784919508599136320),(1400,1013431976714698841),(1402,999887088878067851),(1403,136351656534073),(1404,75566497802060897743159500),(1406,1884355),(1409,29319698144468883111936022),(1412,27808651527885493341773846),(1413,873801143523885190),(1414,1058474021040709819),(1415,10551803340134145040406),(1416,69823657419017042332819571),(1418,129757876076745),(1419,1013428677844271264),(1421,119857371365409),(1422,1121523865061081240),(1423,1121515066753458342),(1424,4612122915974116999197),(1425,1396214294534086678),(1426,16926990841650492131721238),(1427,8670956105778502656114),(1428,12987052816778052313120),(1430,86871619674145),(1431,8486213926217247629345),(1432,309517654397557380915957006361),(1433,1053965465221079073),(1435,5071181823954803706365797377605747),(1436,8523233532200489115763),(1437,8486502191785355919560),(1438,1121530462130856089),(1439,1022417731398590602),(1440,15939103901042480971832),(1442,10551929453568162258970),(1444,4746623645332425819207001845456928),(1445,1049441529796804758),(1446,1126029114626105387),(1447,1040455771018903687),(1448,9224493557419087405170),(1449,6369280797389296321101713841291323),(1450,136905574113496),(1451,75566866754955670596518002),(1453,1121515066753458290),(1454,10603839521),(1456,1126020315916681355),(1457,1135044561695432818),(1458,139104060203114),(1459,981834201152364573),(1460,8191178618729053544595),(1461,999899733328912537),(1462,36574286156377732552261664),(1463,6863013045421294633075),(1464,1126029664987136075),(1465,9224214310050988122227),(1466,12765556771658379354138),(1467,136905037242576),(1469,101167352135815),(1471,32040223802813787805122570),(1472,139104597401693),(1473,1121520564580032626),(1474,6937198168602709920719459677266008),(1476,118208238706823),(1477,71334297747781722267123744),(1478,96718677800160054364004384),(1479,9150296712871999447073),(1480,559615093345517799776568885302),(1481,127000640020519),(1483,76171551124775457600716914),(1484,75264635322574957228515506),(1486,1134973634403524624),(1488,37783396492986989851140125),(1489,309521584070549423607439925273),(1490,309512515282083774287235506198),(1491,458075596825053846703043764246),(1492,1558296054712623130),(1493,63145348291007673556275872826944610333),(1495,1540340479806816278),(1496,9335178535359059812509),(1497,12618009843415447429145),(1498,968375087236817043),(1499,12618117929806504124441),(1500,837770146072289395),(1502,32947139672586426409041964),(1503,63140865388218089759925032312006836290),(1504,5801393134317497642352485331558432),(1505,999899733328912519),(1506,7626953570371634206016490371997718),(1508,1855549571292463129),(1509,1292599617871151129),(1510,123709487833241),(1511,309521584107429388863228280864),(1512,842274297670066290),(1513,9224407989576258773170),(1515,12765709898993713274909),(1517,842274297670320242),(1518,1126003273486254131),(1521,70730683807090447654051955),(1523,103916131229862),(1525,37783175050993312446734415),(1526,16778977439),(1527,981904030141407378),(1528,972895731106177177),(1529,1666456664415027250),(1530,118208171581593),(1531,15033630753),(1532,1139534415279677597),(1533,11806461196059701379097),(1534,1121511768487010418),(1535,792356586808438597562869219360),(1536,127008761372873),(1537,8265123215508995792923),(1538,11806208973589243486237),(1539,15772401851),(1541,74960115953424575723175968),(1543,1139547609687875765),(1544,129208119910539),(1545,1044962121573015718),(1546,75566202636138019198263410),(1547,846853145309220565352855535686),(1548,1585320401054588960),(1549,15772377247),(1550,127008761258150),(1551,129207784661197),(1552,1135026959375114318),(1553,15772377303),(1554,15772401883),(1555,74960558977053760920043654),(1556,36574286156377732552253472),(1557,299610809352780439751368302624),(1562,139103993274569),(1563,1126003273486278795),(1566,129207583015071),(1568,1135031908989550671),(1570,1017936124017287282),(1571,10469859356),(1574,37782916796570231252451357),(1575,120407261962397),(1576,1139548161054572749),(1578,1017933924591100018),(1579,15385102504420222361626),(1583,7785363769252576936051),(1584,74051171000361621890990112),(1587,11806479192865622130720),(1588,1441220604597854240),(1590,9335178535359059812533),(1591,1121523313090666662),(1593,3579060207452397232153),(1594,1121524412534538294),(1595,1126007121710071922),(1596,1121515068766740661),(1597,8228090130622240235674),(1598,16980467934),(1600,37782510945687009954848800),(1601,87971600752663),(1602,129208187363533),(1605,9335178537558418759795),(1606,616563959642325039907743424544),(1607,837770146273615987),(1608,1932097572362125344),(1609,842273745968218226),(1610,963857191877664907),(1611,626468390340871114055342456947),(1612,837756402579128347),(1614,13023964301730452537376),(1615,1121523865061097589),(1618,139104597401820),(1620,129207784661131),(1624,297140974714950986839901093940),(1627,194068164837408),(1629,8338932741693915963506),(1632,1338782651207984607975840436797446),(1634,12987052816778589241376),(1636,1670883296013762582),(1638,12618090910408166268950),(1639,12618090910408166268998),(1640,309521584070535900715876286496),(1641,6899911046515599270002),(1642,8191178615430451536019),(1643,1004418178309595250),(1644,999886538987978891),(1646,8080547694432385982598),(1647,9187519005028131332210),(1649,1099002568859426930),(1650,12765561280206010277917),(1651,56524034345510701504708722),(1652,118208171556999),(1653,15704965174),(1655,3579064711051689263136),(1656,1916992),(1658,563003285641371677),(1659,1116992773347090489),(1660,129205167079578),(1662,9224430509774358347890),(1664,14020088505352482938909),(1665,4612172457769041354784),(1667,4464548965583463874585),(1669,123615100291544634567647238),(1671,9335178522162302787698),(1672,1126002723327918234),(1673,128658296979510),(1674,15436529718),(1675,10551974491763392094230),(1679,126035128903319903525101618),(1680,1139540462862303419),(1683,619038331995242651073016643698),(1685,11807033199947460124704),(1686,571996609764109550677930729494),(1688,2398346977998295793690),(1689,824250001945419890),(1691,873796744135131270),(1692,1121515066619011186),(1693,11437814554856864014358),(1694,309521584070549423609117614102),(1695,118209782366343),(1698,309521584070549423609721593878),(1699,127005942538390),(1700,106662426919046),(1703,1441187618846122001),(1704,968361891486474387),(1706,626473226745148367570164220060),(1707,111829918476942290041921591),(1708,12987070831177165439005),(1709,11437499272096421175334),(1710,1049460773398061206),(1711,1445686270402904102),(1714,8191178614880360022102),(1718,8302025743848535466137),(1719,136904701657254),(1720,136905037054153),(1721,37783211921949165929889821),(1725,981886435874512986),(1726,12282314887),(1727,12080889886),(1728,1474624),(1729,824258247879999602),(1730,100617260572807),(1732,1121530462734835865),(1733,1040455773099180166),(1734,309521584070553915114050027549),(1736,1126002723596443818),(1737,1013410532143898771),(1738,995415378779332754),(1740,8227950487142316875806),(1741,123705729687702),(1742,86749725833375357455835168),(1743,9150566928848098377817),(1746,1917158),(1747,931007081019646470582438789198),(1750,1058470171877269642),(1755,2398346975798534291481),(1757,15503540359),(1758,720663361889706131),(1759,129207784521915),(1760,129205166858375),(1761,127008761233591),(1762,9298212941231439978587),(1764,9261310487122358526118),(1765,12080889935),(1766,7158160953350030549130),(1768,1135035764461805769),(1769,138546787393617),(1770,9335174027362191507637),(1772,9298167939323516395550),(1773,4746470113866593654284746064396316),(1774,4464634531228745654297),(1775,113643639274792352479641625),(1778,37783212025555599678210098),(1781,14026875014),(1782,123707340349593),(1783,16712024297),(1785,34760233285634986286137366),(1789,3579082725450198769693),(1790,85768417189916),(1791,846816880043695580120248672326),(1792,74961998034774437586477204),(1793,1008925627905581208),(1797,8043618171432042995739),(1802,12802603403636021887036),(1803,136905574113464),(1804,7158165463546727645322),(1805,136904768463029),(1806,66497856869815823421874316),(1808,114852565094406981922807837),(1810,16644472952),(1814,7890565457472423925014783756255249),(1816,74961333740315296645193758),(1822,1859764),(1825,9150566931049000927325),(1827,9150404784419448447030),(1829,74962071767705884943982685),(1830,684613669787197518),(1836,29319661151888348744564767),(1837,1126002723126591549),(1838,103367622207080622914215958),(1840,13651613032275862511698),(1843,8265145765399077544083),(1844,127005942538418),(1845,1040418382992457758),(1846,1040449723772100767),(1847,1040455773099319430),(1849,11437499272096421175318),(1851,136904432885943),(1852,1139513522210095258),(1853,123160269381728),(1854,11843372711803125203004),(1855,37783396492987538466111520),(1856,12080840728),(1858,15704948842),(1861,1474638),(1862,828762948898177171),(1865,3039519),(1867,128658297012282),(1871,15033860192),(1872,8117486230121018007700),(1873,15704997946),(1875,15704719384),(1876,1117021360649674841),(1877,16644915320),(1878,15705309280),(1880,15827824379233628250182),(1881,9187537022178104402101),(1882,12765664862997775466522),(1885,1474576),(1886,15436513382),(1888,999886538786676871),(1889,11806208974138932191257),(1890,94911671576630870917136428),(1891,7932973744041330139274),(1893,37781108803955435071840278),(1897,136901614051406),(1899,29319845736435318991872029),(1900,15705227350),(1902,117570471175457090184601610),(1903,123315045737123898500644930),(1905,6863017558368784269427),(1907,129207314784426),(1912,1670868451063119914),(1913,12654984380961251581974),(1914,1139539913039519931),(1915,524319),(1918,13651113095329869389874),(1919,1121530462198112440),(1920,1121530462734844057),(1921,16912449567),(1927,11437274089915626496022),(1928,16617317561422626556905373725637033990),(1929,9224385467731911786650),(1930,720663362091032723),(1932,284752808613717738307371589657),(1933,16711999683),(1934,2398346977999235465258),(1938,11843327642267988451354),(1940,819738700904136727),(1941,1116958684795772945),(1942,106394770402078992993280032),(1944,76171550850030591093735578),(1947,15033171999),(1950,14020088509750865256508),(1951,136351656902713),(1952,981904030141407387),(1954,1004388484850630684),(1956,1294400),(1957,12987052816778924843040),(1960,104576695600647841765384221),(1961,1004406083547447435),(1963,75264635291046463315312792),(1964,128653061644312),(1966,1139547609419391129),(1967,29319808829440772280672285),(1974,9224435015574149742731),(1975,873798945171775626),(1979,123160135082184),(1982,708157923351723369901733822496),(1984,71331087865690260811218976),(1985,1121524414950457434),(1986,981870485908709403),(1987,206716307021912),(1988,123155906297935),(1989,136904701575352),(1990,8043744286519219970071),(1991,15571148995),(1993,1013430876934234265),(1995,981886983952621703),(1997,66195846789364493908664454),(1998,122601586933790),(2000,824242854582894622),(2002,113643491624268673533354039),(2004,103916398821404),(2006,1116992768381034553),(2009,15975272211790069907487),(2010,111829881506892948957519927),(2011,9298212975316300472413),(2014,122407096840672632358789126),(2018,1884224),(2022,122060287795286),(2024,138549069316175),(2025,16912728188),(2026,1062978719844098218),(2031,1116976276981882958),(2032,9150422813660022513722),(2033,12987624804168506245152),(2034,1139547609419407541),(2035,13651694059681800183858),(2036,9298275989428407902297),(2037,102259883458591),(2038,9298275991627162722397),(2039,1134992874514653262),(2040,75567051303460099660882090),(2041,9298140900131283918875),(2042,64684320575458384909893778),(2044,284753715345052498618726211606),(2046,15705260122),(2048,126458467663951),(2049,16643981343),(2050,9224435015574619898065),(2053,87421711753363),(2056,11585046203638290464813),(2058,1044962122311319752),(2059,9150548933144977547322),(2060,14967037985),(2061,8043618171438351753274),(2063,1121523315976618184),(2064,846820508149126327687409426454),(2067,8634040080387332194393),(2068,8486484144393913065499),(2070,138546787246111),(2071,15435874335),(2072,8486466127797655748697),(2073,138554170458236),(2076,15436873824),(2077,16913318012),(2078,15435685904),(2079,15435685919),(2080,9298167937122211668057),(2081,36574286124867380379582496),(2084,128649974636575),(2085,8486484127351483146333),(2089,12482723871),(2091,16644292728),(2094,41542715769455781328310738345587310726),(2099,284755528844466903997535723542),(2100,121510666264714),(2101,842260551895662620),(2104,67103131458874879391834201),(2105,136351656296505),(2106,10551929459065653248025),(2110,1540279456911450134),(2112,1035914782559707169),(2113,12617964804669589348383),(2115,15237447501882203758617),(2118,15436824666),(2120,2535585955985303265378411156332566),(2121,554662426383223026768657154184),(2123,12618009843414642122777),(2125,940872213031940002235445379123),(2127,9335178535359529844923),(2132,9150296712868308394014),(2133,36574286205931623916429337),(2135,569500174404722395090243936282),(2139,7969808679346279465096),(2142,1855518784564207633),(2143,226503757856800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d45ab869b09f1 0x21ec007818f0146 0x19d422785470a12 0x115c3e785110a2a) (w 0x3aac28b824108b2 0x90422b89291146 0x28e2e882e70a2e 0x3a053cda5027e)) (q (w 0x176a095c5150076 0x29c09587c91a72 0x116417385d10146 0x28e28b8241089e) (w 0x3ab4288812b2071 0x17f42fa40a78a22 0x1156288804c85cf 0xfe22f3c5472071))) (q (q (w 0x19fc00685d709f2 0x8cc1fcc5170a2a 0x2b5c56c8e9f031e 0x19d428a85092072) (w 0x145c120851108aa 0x2b5c1198ad889f3 0x142427c85b32072 0x144422a85150cea)) (q (w 0x11542f385170482 0x90428880a3014e 0x16c81c40a78a2e 0x144405180a708ab) (w 0x237469c8e8a8147 0x23747698082814f 0x90428888d108ae 0xbac77844f98a2e)))) (q (q (q (w 0x21e410d823f1aae 0x36940228dad0cfe 0x145c120885d11be 0x142628a805b0a96) (w 0x17f42848f5d0409 0x237405384f90c76 0x20c44988d108ae 0x904288844f0146)) (q (w 0x16c80040a38a2e 0x4b2053c515119e 0x23fc3e180a71a72 0x28c479845708b2) (w 0x145428885170482 0x24642fd40a3889e 0x151c67e82cf095a 0xbe434540a78cea))) (q (q (w 0xb3e0878675090a 0x1cd418182a1128d 0x121628d84450276 0x148422787f31309) (w 0x43c222813b090a 0x23a2242c4c70a36 0x143473d44f98b5a 0x16b622b90028a13)) (q (w 0x20022f7c51520ad 0x1f4c3c385f59a9e 0x149439a86ed0ffe 0x115c28685150386) (w 0x189e284851306a6 0x111406582e9082d 0x1e3468b81350c57 0x1e43c787850f46))))) (q (q (q (q (w 0x1ad42e88627060a 0x14540e185250e6a 0x17bc28484570a1a 0x1e32313c51306a6) (w 0x1e8c4ee895b0c56 0x1e1c09a85d10766 0x18ae6fe83c70f1e 0xd4c2f784570c4e)) (q (w 0x143428a81c30a26 0x1c47a545ef8a12 0x224c20584b31352 0x39c07280df10ba) (w 0x234c28983530196 0x21e424a8f9d105e 0xdc28a8c990fc6 0x36945458e8a80e3))) (q (q (w 0x178417282c88c4f 0x42fe83e30cde 0x189c2af8345042e 0x1adc3a0870d0dfe) (w 0x130426986f9064a 0x1cac2158f2d1e96 0x1ab436c894b13b2 0x66c4ad86af0d62)) (q (w 0x19d41e483cb00e2 0x3e74469850d0386 0x32643f18879092a 0x237422b87970a2a) (w 0x144c1a985090bde 0x102c2594001806e 0x32c073885d1126 0x429289551352)))) (q (q (q (w 0x21e464c88dd08ae 0xd4c24a85ef1f3a 0x143428a81c30a26 0x54c44940018a12) (w 0x32c42e83c1046e 0x1ad43468d17168a 0x113c31f8fee80e3 0x181a10bc5250a46)) (q (w 0x17f41338b3d0e12 0x1d7c179865f0092 0x147431f86f9039e 0x234c314844f08a2) (w 0x1e5c1e583c9105e 0x19ac2ad42f3806e 0x148446f84c10c7e 0x85c1de82f31ab2))) (q (q (w 0x1dfc45487e30cea 0x1f8c64c80710e6a 0xd4c24a8f9d10f2 0x143428a81c30a26) (w 0x3662038c0010a12 0x85e7e884d90512 0xbce7ae80c31d79 0xbcc227862b0a49)) (q (w 0x70c28983530ba2 0x4284850d0a2a 0x1c428a821700e2 0x3d7475d42f38a12) (w 0x16f45bb903c864b 0x1e3c19281cf1a02 0x113c1de8dfd078e 0x1dfc17985210a46)))))) (q (q (q (q (q (w 0x142428685150386 0x2a7a0e7c0710002 0x8dc5a280cb0782 0x1e7c02481351a2e) (w 0x374c3c787870f12 0x12601b8dfd078e 0xd4c02482170a45 0x143428a81c30a26)) (q (w 0x1ad403880010a12 0xa247a24049839e 0x3c4210bc071092a 0x37c03d87890f3e) (w 0xdc68b807901ca 0x173c10e40df9fd6 0x90c16482cd05de 0x1cc03b86850272))) (q (q (w 0x203c3c3868f0d8e 0x135c06f87ff0ff2 0x113c2608251042e 0x144c1a985250a46) (w 0x142428685150386 0x1a3435a80710002 0x1ce01b8049039e 0x122c2ad83b90cd5)) (q (w 0xef41e383250f2a 0x142433a804900e6 0x54a024c0710002 0x2a7c1e08791046e) (w 0x4d468b8b450196 0x1ce3c787870f0a 0x1e43ff85150be9 0x1a3403986ed00e2)))) (q (q (q (w 0x402487350d6a 0xd4c28681c30a12 0x3d1203bc5150a26 0x1cc03b80df80f2) (w 0x12439a86b50d1a 0x1254284800100e2 0x14540e1851306a6 0x1bb42fa40018a1a)) (q (w 0xf1c22c85250e6a 0x1e440687ff0f5e 0xd4c24a8f7d01be 0x143400081c30a26) (w 0x116429240498a2a 0x3e743d783c700e3 0x1ab485e4073901a 0x1cac03c807280ef))) (q (q (w 0x70c00080490d5a 0x1454286851306a6 0x1dc4494073892a 0x1ce024807310f2) (w 0x1fa46fe80710f59 0x124356872b00e6 0x14540e1851306a6 0x95a024c0010a1a)) (q (w 0xecc4ad407389b2 0x4d406a895506a6 0x1e0c3c787870f0a 0x1243ce87970132) (w 0x143428a81c30002 0x1f22000c51306a6 0x2dd421440498ba2 0x36b453e8b7280ef))))) (q (q (q (q (w 0x152c6d280998cea 0x396170843081bf 0x145c47480a31335 0x3694072903b098e) (w 0x70e47c854b0cea 0x70c4098147215d 0x2214072903b098e 0x152c33a8da501be)) (q (w 0xdc42741c391f2 0x21b462a89a2839f 0x3b8a10bc7991722 0x4cc1a5421d9d1a) (w 0x35746094243968a 0x8c434185c084a3 0x23c010839100a6 0x2f5c24f81830cc2))) (q (q (w 0x26cc35387770336 0x133c37186e50d5a 0x38b44b84021806e 0x6f454a4053806e) (w 0xc62047c2a901a6 0xa2614c82578542 0xb3668b89b902a5 0x34ca170c89b0ee5)) (q (w 0x26b463342ef841a 0x194412142f3898e 0x99c1ad84c28487 0x18c431985211086) (w 0x1ac4356894b0e56 0x99e0cd8955164a 0x1d32079c0f3088d 0xdc3414325806e)))) (q (q (q (w 0xe4601b8684868b 0x27d21dcc0370df1 0xdc37d43cb806e 0x114601b86b68863) (w 0x19f222cc0370cf1 0xdc65844b3806e 0x135e01b8d0a89a7 0x2ef2284c0370b01)) (q (w 0xdc76f451d806e 0x170601b8edc8b03 0x2efa0a7c037029d 0xdc7de45e1806e) (w 0x103601b840c8bdf 0x33022fac0370d1d 0xdc3494607806e 0x166601b85988c4f))) (q (q (w 0x137a315c037102d 0xdc09044df806e 0xde01b88208243 0xd4a184c30915a1) (w 0x191449a46358586 0x192e0878cba8c7f 0x25a332c17d1c15 0x144403f40978332)) (q (w 0x19ae31f87ec80ff 0x1a521a5c6510695 0x190468746798082 0x16ae32485aa8cfb) (w 0x3052324c6471761 0x190c4ca467f8c9a 0xe2e1c58d948d07 0x1b42250c63f0941))))))) (q (q (q (q (q (q (w 0x18fc38e4685864e 0x6e60dc8ed68d1b 0x11fa347c647213d 0x6fc29446939022) (w 0x59600681648a53 0x392095c05b0255 0x8445b740e58c86 0x25e455081b48d2b)) (q (w 0x39c4d08b448d6f 0x136626c8a528d77 0x227c4438b8d125d 0x215a363c93110d6) (w 0x1bb436a830b051a 0x3f4a368c42f0e32 0xab401b46e18a2a 0x1eac0e088a4806f))) (q (q (w 0xadc0548bee8df3 0x31ba37dcb5b142a 0x16a481d86ff841a 0x1c3615b88528e13) (w 0x334c14d47098e12 0x214a184c30904aa 0x6d43e88309056a 0xc264528199037a)) (q (w 0x223432682211055 0x96c14d471d870e 0x66a12dc25517a2 0xb945688133112a) (w 0xa6c12d80cb19a6 0x1c723a6c8a504aa 0xb0c3a6870d8e1a 0x337c68389368e3b)))) (q (q (q (w 0xb9416787d1148e 0xa6c12d83f301ee 0x9544658bdb17a2 0x1b84087867f114a) (w 0x1c32087c511121e 0x3341c3425b8586 0x96c5748bd1137e 0x96e12a871d1036)) (q (w 0x2f4408789f3137d 0xc2440d81b115d2 0x75c487410f84b6 0x3dc79887d1090e) (w 0x9543268c9314b6 0x96c184881b114a 0x366c487410f821e 0x7240e881070fa2))) (q (q (w 0x59c0b187f7137e 0xc2440d810f02aa 0x2f12087c8a504b6 0x76467741638556) (w 0x77c36141679ba6 0x14440208fd28393 0x3dbc1d582f483a3 0x111411a84fb0436)) (q (w 0x51c108800b000a 0xeac4e4425b8a22 0x1a547d080512152 0x206412282eb0bfe) (w 0x140e8825b1002 0x143c1a98511000e 0x29ec40541d18b72 0x746288850d03a2))))) (q (q (q (q (w 0xeac7a482f51e05 0x8d410d85a31ede 0x1484681470416 0x10428685110016) (w 0x7442888a2d03a2 0x25b20e8c1d10ef6 0x81212dc1d10572 0x82c5dc829f0496)) (q (w 0x202c0b5834c8613 0x37cc0ba843d10fa 0x113c293823704ea 0x177c58f8b7b13f6) (w 0x86c0328e7717ce 0x150c11a8a6f040a 0x10400380050afa 0xd4c288850d1f2e))) (q (q (w 0x32c12d81d10a1e 0x161848033006a 0x5ac1a38a131459 0x8dc13a8175087a) (w 0x2c7c4fd8b7b0a4e 0x1c5f385df056e 0x14442868f970082 0x86c004825b03a2)) (q (w 0x1401980cb046a 0x88420f40058612 0x15f20baced91b82 0x84401a8dc10a9a) (w 0xa7c12385ec83a3 0x746108800503a2 0x1b8c356819b145d 0x10d42a081b1061e)))) (q (q (q (w 0x177c09985f704b2 0x19d42f68be718f6 0x954222802d0a22 0xa8450780cb00ca) (w 0x143c286821117b6 0x36940e8807f000a 0x16002820b12d6 0x74652085d11931)) (q (w 0x8463bd8d032075 0x96e3bd81d11a61 0x3f1214fc4e71515 0x8447e2425b84b6) (w 0x1c121a3c5bd0613 0x25ac002800716de 0x4c43bd434d8416 0xfce10580050cee))) (q (q (w 0x12fc0e585af0af9 0x66c09988ff0c9e 0x13a4789441f8196 0x2f043fb83d30c9e) (w 0x40c221acddf176e 0x16bc66885d10afa 0x193c25f82eb0f7e 0x107c21a87c30fa2)) (q (w 0x250c0cd8b0f0266 0x206a20fc3530196 0x107c3d788191bbe 0x4084419441f86a6) (w 0x4c458f82f5089e 0x1f5c33b82051782 0x1ab44ef894b083e 0x1c18786e30dce)))))) (q (q (q (q (q (w 0xfcc01a821b000a 0x41c08680fb06a6 0x25ac11a834d0196 0x262c634441f8416) (w 0x8dc098903b05d6 0x86c00282990cee 0x8d41f9841f0542 0x82c4b5834d021a)) (q (w 0x3ec08383ab079e 0x1c140028c7d069a 0x154164410d800a 0x3c941864055858e) (w 0xbc411786608263 0x10b400f859885e3 0x1acc38b811d010e 0x34c4a086d30d42))) (q (q (w 0x21c00d814e803f 0x1032043c04f023a 0x14941ae801b098a 0x26a408e811b0a42) (w 0x2c9402786d30d42 0x6e06981bf051a 0x13e46e82ad0f7d 0x5a0a7c547172d)) (q (w 0xfe40c7434da016 0x4542a3852d0076 0xda411185150032 0x25ac3e38ad687e7) (w 0x313c6dd80f50032 0xd340038977041e 0x17443d287a307e6 0x25e40d8874b0b9e)))) (q (q (q (w 0x33221a6c69d07ce 0x150c2a38fb507b2 0x7541a6822a87f3 0x5440fd434d8a36) (w 0x16c1f989770352 0x6c44bc869d0a8e 0x107e4bb8a88881b 0x9ec6c5824915ad)) (q (w 0x36b420f85170032 0x25e40d883f3149a 0x209a00cc40d0d3a 0x6407a80ef07e6) (w 0xd340ec8fc519e2 0x146c11589790d3a 0xeec1fc401983aa 0x38f42d840f581ce))) (q (q (w 0x8cc18d857c8493 0x289213dc1f703f6 0x7da1a6c2cb136e 0x9ec38185d11152) (w 0x20fc279817083ef 0x193c1118f6c82e3 0x596081816484f7 0x34fc1fcc01503ed)) (q (w 0x19c46ec4105820a 0x3fc854440d8982 0x8346bf8d4718de 0x200418782a1145a) (w 0x264c3d744358a2e 0xc3c15082a914be 0x10d43fe8a2d1002 0x10d628b87350dda))))) (q (q (q (q (w 0x148c21ec3c70f0d 0x145c4068807086a 0x170c51744358a1e 0x10d46ec840d090f) (w 0x145c28785130cea 0x103417f8d7e881b 0x10d46ec84c90fa6 0x145c40685131016)) (q (w 0x158c2f2440d8a1e 0x34e0698b24886b 0x308481d85d12095 0x149e6d28a8b098b) (w 0xaa404685730535 0x1efc39a86ed061e 0x113c21c847d0a42 0x18ec0358da48873))) (q (q (w 0x144c08a84390186 0x24f43df44399126 0xadc15d830f10ba 0x45444984390542) (w 0x14b6200840d0a26 0x144c08a8a5b0871 0xbe42df44398cea 0x8846ed8def1b4a)) (q (w 0x4dc08a84391a22 0x19d4161852d0266 0x143c28b8513062e 0xe7c2bd4439881a) (w 0x30c296c4370956 0x3c6c33a81471d46 0x136c46f45638b12 0x11e43918e1b191a)))) (q (q (q (w 0x144c06181151126 0x100443c85891e36 0x158e21c840d0ac6 0x1004449805905e9) (w 0x164c07281472076 0x158c6d2854b0ef6 0x145c28983170872 0x14b217ac40d0a1e)) (q (w 0x174447c80c30b12 0x19d44588ffd119e 0xe7c2a644398a26 0x10dc255857b0aea) (w 0x144c18b86750186 0x162478d850f0a2e 0xe7c2938114873f 0x144c21c82f50982))) (q (q (w 0xbd41cf903885eb 0xab406942f58a1e 0x10342878f3681a7 0x3fc6ce819a873f) (w 0xbd420685130196 0x1ba46a3419b873e 0x3fcc53a8734886f 0x10dc07f819b0316)) (q (w 0x8345f385df0166 0xbd42068513088a 0xdd20cdc2c3073e 0x2a1c4bf43758586) (w 0x1b5c8018a9f047e 0x142c18744398d9a 0x1002285c4390dc6 0x142c449889715da)))))))) (q (q (q (q (q (q (q (w 0xbac73e437586ea 0x394262903b18d2 0x66c2a581cb1f8a 0x145c289831706ea) (w 0xe7c17a840d0a1e 0x83422084368337 0xc3c57b866c86eb 0x51c1ba84390dc6)) (q (w 0x3ff46d28cf1147e 0xc5c08a819b0a9a 0x103428785170a26 0x10e485f419b85ea) (w 0x34a21cc89320e6 0x262434340d3847e 0x170431544419536 0x24844d4807b1652))) (q (q (w 0xb7a285c4c710a2 0x149e7d487e31506 0xbec6e281b90fe1 0xdf2296c5cf05f2) (w 0x1bac187437d9352 0x131c545888c8ac7 0x28fc097457b8982 0x153445f8ddb0a5a)) (q (w 0x19d408a8d110442 0x173c2878517062e 0x414c20081330372 0x144c206839f0336) (w 0x145c18b81c3025f 0xe7c2e885130a1e 0x45463d87ee8b33 0x6e40998599025e)))) (q (q (q (w 0x66c82985d10802 0x4be289840d073e 0xb747a982330209 0x149c4d888df05f6) (w 0x19d408a85731a7e 0x414c2878517062e 0x2374289840d0336 0x6e6097889305ea)) (q (w 0x264365855f0a95 0x9d484945998b26 0x34446c882dd1506 0x61c6908da684eb) (w 0x4a42bf85d703ca 0x3b1c2bb824d0176 0x9d4119821f1616 0x145c28983170cea))) (q (q (w 0x10c46e88a90a1e 0x237a021ca3f1802 0x10c17282fb0dbe 0xee42cc854d1b4a) (w 0x113c232845f0792 0x26a429085231fc6 0x1b9c37587771296 0x41cc449830f0dca)) (q (w 0x145c18b81150f2e 0xe7c0cd90530a1e 0x23744698513081a 0x29ec0dc82f5025e) (w 0x3f42021c513081a 0x2ee26384c11516 0x14b47db8c010e6d 0x2ec2a68da5117e))))) (q (q (q (q (w 0x143c28b8317022a 0x414c53d80430982 0x144c206839f0336 0x149a05dc5cf0cea) (w 0x275c2a68da5147e 0x1f8c17e8d210b86 0x29ec26480bb1842 0x66c82980430982)) (q (w 0x144c18b8675073e 0x10e206850f0a2e 0x1cda05dcf6f1f59 0x222a097c2ff09fe) (w 0x61e099814718f6 0x66e44b814710e5 0x250c03e84b301d9 0x406402140ed80f6))) (q (q (w 0x9f413885f68087 0x79611687448373 0x71a084c1090311 0x14fc4bc41899436) (w 0x71e08481b10086 0x25e213ad081120d 0x71c08482f588ee 0x14ea0e3c1090756)) (q (w 0x25e40da84770c42 0x2c0d880430756 0x71e0e3836f0212 0xd2217ec1090755) (w 0x14ec27486210716 0x2c00380430182 0xbf423b80fd0252 0x14ea060c1c70362)))) (q (q (q (w 0x42dc09480c10192 0x10c17e80fd08ee 0x25e40e380070362 0x70400b40078212) (w 0xe4a060c8270dfa 0x3260d88043133e 0x69c0038a571079 0x10c0d88bf701f2)) (q (w 0x3f452b89e481fb 0x1c0d88043034e 0x3260648bf701f2 0x3f65e681890155) (w 0x209c00b81d30f61 0x2bd40d88d51000e 0x32407e81b10086 0x3260d88b16802f))) (q (q (w 0x1c0d88deb0171 0x4435540b988ee 0x6d400380b90182 0x1e00b80430756) (w 0x2e673581c10f49 0x1e00b800712f1 0x2262060c04318f9 0x1c06440fd8032)) (q (w 0x3265c788a2800f 0x42606385d104e9 0xbd400b800712f1 0x111479f4007802e) (w 0x1c1d541298566 0x70452f4007802e 0x2ccc44f40178bb2 0xb2a0d3c51b0313)))))) (q (q (q (q (q (w 0x71e0a0804b8096 0x17d421683550a49 0x111a13ac4d50b02 0x1c2081c3f10206) (w 0xbd61de82cb9352 0x17f436a8b230bed 0xbf629090430e6a 0xd2618283b500e1)) (q (w 0x86431585670411 0x3d2c319835d003a 0x1cac3b2811d02f2 0x1c644ef86a30daa) (w 0xab406d803d1606 0x8663238c6c8413 0x356c10a85670b0d 0x1d047428219110e))) (q (q (w 0xd6c1ca89310772 0x180429285fd0bfe 0x252c4d486310c66 0x1b8c37386eb0d9a) (w 0x8660d384c1122a 0x86431482870cd9 0x5845ee41a7834e 0x2c8443c87e3003e)) (q (w 0x19d441782a9152a 0x143446881bf092a 0x7e02188cd01aa 0x3ea461b80bb061d) (w 0x340c3bf88790dda 0x10ec2a084c10cb6 0x237c4548675190a 0x224c2ee85bd0082)))) (q (q (q (w 0x784288802d16ba 0x374480a40bb8fc6 0x104021854d1b4a 0x1efc06a8d44837f) (w 0x237c44989bb0176 0x233c1ec8511100e 0x237402188cd0a1a 0x6fc745804101ba)) (q (w 0x1ca413e86368177 0x6fc64280bb0836 0x20b205dc8a91d16 0x340a10cc6370c3a) (w 0x4750827d8982 0x3acc44981e710f2 0x75424688cf0a2a 0x2ec46888df0f7e))) (q (q (w 0x16f410c844f1c36 0x23ca0f3c36b0bba 0x1f9c44b890119ea 0xe2e2e884f886df) (w 0x19d414082b720b9 0x1674123863b0086 0x296c31d4281856e 0x19d45fe8611095e)) (q (w 0x18947a98e188727 0x91c1408a450c76 0x90415b8fe518f2 0xe7e02188ad06a6) (w 0x20c2e880c309f1 0xee60218985089e 0x2b9c47f81870c31 0x61e021835308ba))))) (q (q (q (q (w 0xf6411283b71185 0x1ac447f88dd13b2 0x14340c3845d01aa 0x10c1a98051202e) (w 0xa220c3c3b90a22 0x8340658c951a6e 0x174417587c9082e 0x1f443df87b9028e)) (q (w 0x140c387bd0f86 0x14480b850d0082 0xee4288804306a6 0x8941db86ba830f) (w 0x23fc46e83d9028e 0x25bc7498aac8513 0xa2422e87c30fa2 0x1440c3858d023e))) (q (q (w 0x104286901706a6 0x61e02183b90a22 0xdd61ba822103fd 0x10c33a8ed91476) (w 0xdd40e543c9848e 0x103612386751d56 0x173c3e48375204d 0x103422e87bf0ba2)) (q (w 0x19d400282470792 0x28f21bac3b90086 0x11c43fa80990d32 0x24dc75581cb07b2) (w 0x10c120845d11fe 0x90c2a18aa68793 0x17fc2e790270132 0x1f0c3e887bf07b2)))) (q (q (q (w 0x90402883c90f9e 0x1040c383750b1a 0x10c1dc850d0a22 0x1440d983b880a3) (w 0x113c1cf81b280a3 0x25d20c3c0510772 0x22743bd837585d6 0x1042e88a23041a)) (q (w 0x21e41ba8892873f 0xdd6020839f11be 0xdd44678f8b2001 0x143410c82b7163e) (w 0x3c75143758082 0x129c573439f828e 0xe7e1ec80d5073e 0x5da1bac3750365))) (q (q (w 0x10451c88070432 0x113c14041778a22 0x6fa140c3b90a22 0xa0408a43c99bde) (w 0x1434227817706ea 0x1dea0bbc0510772 0x3ad2140c1470b12 0x1aec35783b7143a)) (q (w 0x3e0c1ec828115ce 0x8a2140c5d118ea 0x8fc46b86bb0ad2 0x21e442e858907b2) (w 0x164c1408833119e 0x8a628685111bde 0x2ec10c839f0259 0x8a6020850d0452))))))) (q (q (q (q (q (q (w 0x28e451682190ee1 0x8840358ff08503 0x8646f783758cea 0x162415e863c873f) (w 0xa04114839f01be 0x61c0bb850d0a22 0x113c1dc804100a2 0x174406187c881bf)) (q (w 0x113c02880df0f7e 0x1461dc85110756 0x37e75580650395 0x5de76c80651475) (w 0xbac6db903f1065 0x1fc7e2877b015a 0x36943458b5b06ea 0x117406f87f32076))) (q (q (w 0x914020844f0cea 0x10c28681770a22 0x1f2403287ca830f 0x61c3df85d10b9e) (w 0x14602883b90a1a 0x61e57381331479 0x362a114c0430a31 0x5d4110857303fe)) (q (w 0xd4c76c8a3b041a 0x72a0bac0430cea 0x8dc7f341ff80b6 0x2943fa899d0c92) (w 0x419c13181330982 0x1ad457387550e2a 0x206438c871301aa 0x243447f81ff170a)))) (q (q (q (w 0x98e02881750086 0x334215eccb700e1 0x119c81d439f85d6 0x3f1407283b7898a) (w 0x16c2a58da50ef6 0x3321dcc2630452 0x152c6d28dad0ae6 0xee61dc822900b6)) (q (w 0x35415987110855 0x1154406889907b2 0x5d413183b911e6 0x14a440c426380a2) (w 0xcec6e143b991ba 0x170c216854d1b4a 0xacc5e48b8b13be 0x19bc2798000881b))) (q (q (w 0x17f43768bfb05ca 0xef403889570e6a 0x11c61598675081a 0xbac3ff852910f1) (w 0x145423886e119a2 0x15cc16f44718566 0x2fec172866f094a 0x255c39a85fd0dda)) (q (w 0x19d420683bd00e2 0x14541dc84710566 0xb7e4b08dde80e3 0xacc038840d8dc2) (w 0x35fa038c5150772 0x32c06a8a2d086e 0x5d4131851500e2 0x15fc1a0407180a2))))) (q (q (q (q (w 0x1c643b7842d0c66 0x354159820d128e 0x203448688d12072 0x98c28a83cf00e2) (w 0x6a038c05102ea 0x222c4ce82371e7e 0x2945a289430266 0x3d7c38a86b50fea)) (q (w 0x2e1440c80db0e32 0x2474426886f03fe 0x1c4120805111fe 0x66c2e5401b8086) (w 0x3bcc6664175912e 0x70e2e881c283ff 0x345407282ad0a62 0x8a402d854b1b4a))) (q (q (w 0x6e03880510036 0x1c94131c6e314fd 0x218c855811f055a 0x6c4798455121a) (w 0x10c038824100a2 0x20641a488dc8037 0x1c479f434190de 0x21541a4887888e3)) (q (w 0x2e2c17a86ea891b 0x425a17ac5c31502 0x3692253c33b10be 0xbd42a684a70926) (w 0x3344172801e8967 0x14a442e84b30dc2 0x6c28a8341023e 0x14402180710482)))) (q (q (q (w 0xd2444944b388e2 0x90402884b310ae 0x1b4a259c04300e2 0x3c6473983b30596) (w 0x200417a840c8597 0x11c425987fd145e 0x145412080510682 0x103603880430036)) (q (w 0x98a238c3bb1e31 0x11c443f82430d5a 0x218c75688d1055a 0x1454206880d121a) (w 0x14403882410036 0x115414a401b8086 0x210a00dc01b03aa 0xbbc6934071993a))) (q (q (w 0x3aac2a38263801e 0x10c33a83170396 0x11c600d8316881b 0xaf2259c2b30f41) (w 0xacc2e18b8b077a 0x6e46ca85b68993 0x369417783030582 0x14402186750992)) (q (w 0x10c33a826285df 0x308423342638a8e 0x1dea233c87911be 0x12141c343b7876e) (w 0xbbc1db82631ffa 0x28ea264c04306a6 0x13a60218ed904c6 0x283c649820b20d5)))))) (q (q (q (q (q (w 0x33612a80cd167e 0x3346d284851ff9 0x13a4177810f1642 0xf3c15984c90cfe) (w 0x144021840d08e2 0x92c0a740cd8036 0x43e33a83030b4e 0xa1c2a38b4f042d)) (q (w 0xd4c5938255115a 0xee4477414f8086 0x3b640a78a3a8417 0x1014821414f8086) (w 0xe4438783e30806 0x50c5db842d004a 0x2f2457389df028a 0x12cc41788791796))) (q (q (w 0xacc0a780d50a52 0x14541e782450416 0x14402180cd092a 0x2aa44a840cd8036) (w 0x256c358833b1296 0x53e06a81471286 0x238c0a782631019 0x226448682b30086)) (q (w 0x21fc81c8ead11e6 0x53e066801b00a2 0x53c33f85e71d59 0x53e06680430036) (w 0x3ab481c84eb021d 0x6c06688b5029e 0x3ab41319038819b 0xa541e781d70a2a)))) (q (q (q (w 0x34b2066c01b019a 0x151c072410f8a8e 0x24dc75581cb029f 0x14447f888b00e2) (w 0x75e0668cf70036 0x826249833b0411 0x22043bd80db0a8e 0x82e021824110aa)) (q (w 0x217407285d113d9 0x144021824105ea 0x248406d8208842f 0x21c423383b71882) (w 0x1441058071042e 0x124a104c0430482 0x36c47c8547094e 0x82446788610ba2))) (q (q (w 0x10c120801b00a2 0x8260eb80cd19ee 0xbf439583d3210d 0x198a105c6750a42) (w 0x82a177c4c10cfa 0x33ac34582ef01b6 0x3ff47518071070e 0x19d467b81d70412)) (q (w 0x334120801b00a2 0x7401b41d78086 0x1cac08e828f0a42 0x277c0a286a30daa) (w 0x425c4ee8c730e32 0xde0668f3e803b 0x2b14136835d0985 0x47429088431f0e))))) (q (q (q (q (w 0x1a8c39587650236 0x425c581871913be 0x43c7e2420981b6 0x36c136c2090676) (w 0x215c44b80430482 0x6c02888a3006e 0x75c67881d7019a 0x26a442185f2806f)) (q (w 0x1b9c375894b0d3e 0xbd625481ca83af 0x21742e884a910d1 0x85c0eb830e85fb) (w 0x36c17a8cf700a2 0x90400d803705fa 0x23e20ebc043019a 0x75c46785d10952))) (q (q (w 0x11220ebc0370036 0x34b40aa838706f6 0x82c19d8663098e 0x3694675820901b6) (w 0x75c2388ffd1d56 0x90400d805119ee 0x75e01b8043019a 0x8260eb80cd10ad)) (q (w 0x82406d82ad04d9 0x90400d805105ea 0x75c01b8043019a 0x75c44b81d719e2) (w 0x2b5c1038ad8806f 0xf438c86d502f2 0x36c81c810f0676 0x218c15680430482)))) (q (q (q (w 0x24ec12141d79d5a 0x12a481c4209861e 0x24340eb8ead042f 0x33400d8051006e) (w 0x904294885c806f 0x75e28a82450086 0xcec087856b11ad 0x5fc290426d855a)) (q (w 0x1a8c395811b010e 0x7438c89df0d6a 0x76156909713ba 0x51401280931765) (w 0x2f2c5e48b4513be 0xab415e8355072a 0x9b4105848d19e2 0x1254469882f003a))) (q (q (w 0xd0415682450692 0xdc28a811f03ae 0x6c02180cd0482 0x1854745402580a2) (w 0x58408840878d1e 0x130401280871fde 0x9b46d2820b1a5a 0x234c417801d0676)) (q (w 0xd040eb8349055a 0x90400d8051048a 0xdc28a811f092a 0x234200ec0cd0086) (w 0xdc28a801d1f12 0x3772012c1d5003b 0x2b641e983350bfa 0x43c74f8ad7031e))))))))) (q (q (q (q (q (q (q (q (w 0x14433a82172072 0x10c12080db0036 0x24fc012890d055a 0xa5200dc0cd003a) (w 0x3ab400e801b0a2a 0x10c24b401b804a 0x250c0c3888a803b 0x206438c80d50d6a)) (q (w 0x2002012c8ff170a 0x9847e2403782ea 0x2e8c3ec40879e7e 0x2b443087fd10e2) (w 0x21e1598086819b 0x1dbc6668ddf1201 0x34f443e410f8e32 0xdc1858bc105d6))) (q (q (w 0x1bb418783ce806f 0x940208087021e 0x6c2868511003a 0xb7a0bac04300a2) (w 0x35440d88012152 0x10c01280cd02ea 0x7428880410a1a 0x20ca066c0510036)) (q (w 0x12cc57389df20fa 0x3f141228bcb1792 0x19428880511a2a 0x35412241758a1a) (w 0x33403281cb02ea 0x6c00e85110a1a 0xc3c1218800819b 0x1ad415680db006e)))) (q (q (q (w 0x94156810f0dda 0x1444020850d0086 0x6c00e80cd01b6 0x1a4419402580a2) (w 0x2f2457389df0486 0x143428882451796 0x9403281cb1f8a 0x6c286801d019a)) (q (w 0x6c28880c8804b 0x1a60438d3c806f 0xcec3c08e611b85 0x377c4b488130eca) (w 0x1a4065811901aa 0xe3c1ec85d10376 0x14440208051074e 0x6c286804309ba))) (q (q (w 0x1a40dd4087806e 0x1374020850d074e 0x10c043811f006e 0x2cba01bc01b0a22) (w 0x1941c78fc50ba2 0x14342888025006e 0x10c76c40258036 0x3ff40348386806f)) (q (w 0x35451740699d56 0x1042868069010f 0x6c01280370a22 0x6c28680de80d3) (w 0x4a47e240c980d2 0x2e9475140cd8566 0x28bc1c38cf1059e 0x143402080051ffa))))) (q (q (q (q (w 0x207a087c5110f16 0x41d43668ea30266 0x33c45e58bc9174a 0x2b47fe8387048a) (w 0x2d8c28680cd021e 0xdc06480410cea 0x6c28880690f16 0x6f467840c9804a)) (q (w 0x1a428880c9048a 0xdc043801b004a 0x6e00d8511004a 0x9600d80790f05) (w 0x10aa01bc3051831 0x252c34489d902c6 0x1efc01287ae80d3 0x16c3e440258036))) (q (q (w 0x12203cc7bf0ba2 0x1efc28a80e50a8e 0x21e00d802500f2 0x1efc2e882630f91) (w 0x6c01280790a2a 0x1bac1de8c908193 0x210a066ca811716 0x3cfc04387d1196e)) (q (w 0x1f1409d87c30192 0x1ee401285110a2a 0x6c7ac801b00a2 0x3d5a00dc01b0f7e) (w 0x303c30d84a514b6 0x143400d80430cea 0x380c0548570804b 0x19d45ad8a15056e)))) (q (q (q (w 0x3ab2043c01b0086 0x92c5cc40a98a8e 0x49c2d4861116a2 0xce2064c0430cea) (w 0x380c31c83eb06e2 0x2d6c3088a15056e 0x19d40648ebd1176 0x43e286801b0086)) (q (w 0x1fa08cc2930671 0x19d437d4163815a 0x296c77f41758086 0x2ff420884af091e) (w 0x10c33a86110726 0x39a20bfc50d0036 0x8a2050c4370142 0x3fe484641878332))) (q (q (w 0x45415b80a10ef6 0x6c0288187000a 0x10c1a980d50332 0x6ee61a87568143) (w 0x19d405081750d15 0xc3a050c01b0086 0x215443986ed0552 0x3546668ff90e32)) (q (w 0xaa456f8e7283af 0x75c44b886110fa 0x3c3c04641d781aa 0x6e42fb863b046e) (w 0x1a244ec842b07a6 0x6c30880510cea 0xe1c5d38ffc8417 0x19470b8cf11d46)))))) (q (q (q (q (q (w 0xbac373830a842f 0x40ec3bd820b0552 0x1040b182171f8a 0x35400d8611030e) (w 0x10c1a980a103ae 0x2840eb868b00a2 0x144021867506a6 0x10c0938e688143)) (q (w 0xa6a093c01b0ae6 0x45415b8dad192a 0x15cc093854b1b4a 0x2840cc801b0086) (w 0x2645868eb2824f 0x49c05082050792 0x2620ebc01b030e 0x61c1e481d70a96))) (q (q (w 0x49e050801b024e 0x152467c8f4106e9 0x10c1278bfd1706 0x64c4e28bfc83af) (w 0x106c1d781151c36 0x3c6c56685890a5e 0x1943f98b770ec2 0x1a2a0c9c041005a)) (q (w 0x61c03f819303ae 0x10c33a80a1024e 0x1bfc00d40a18036 0x7e00f8892824f) (w 0xd2444c830710fd 0x6ec04686e1003e 0x1442c48e1b163a 0x354050850d0036)))) (q (q (q (w 0xbb200fc04306a6 0x162400f8b1d0a9a 0x1dc4021801b024e 0xb540d0401f8036) (w 0x940c3c0430b12 0x1dc400d40258036 0x28400f80250377 0x107420c8028803f)) (q (w 0x2f9a012c01b18f2 0x1ce43f180250466 0x1b8417581990436 0x36942a58c1f0dde) (w 0x143481c85291152 0x7c7e280431476 0xce40c8801b0142 0x152c60f86750b1e))) (q (q (w 0x40e429488a91b4a 0x7c0218a3b0a1a 0x123a012c01b0142 0x17f4141861d03ce) (w 0xadc01282190c72 0x6c2a58c1f0dde 0x40e429488a91b4a 0x7c0218a3b0a1a)) (q (w 0x23c42e8e8b0142 0x307c37786e10ef6 0x22a46d2801b0a96 0x28ec28690390a52) (w 0x28400f8fc50086 0xd2c2588dbe804b 0x152c6d280250053 0x1b8200fc0a1003e))))) (q (q (q (q (w 0x128c6338f7d0cfa 0xaa40dc86e70d62 0x33ac31c820b0a52 0x37bc6788ea31d5a) (w 0x19d4308803b021e 0x28428681990036 0xd4c06a855f003e 0x46405340258086)) (q (w 0x12b43a9860f0bf6 0x151c2d8831d0706 0x940dd40a78cea 0x940bf81ba804b) (w 0x3fd2012c01f0142 0x28541258e7707ea 0x43e00d80430cea 0x217410586e71d85))) (q (q (w 0x66400d85ab021e 0x1b8417584fb01aa 0x40e429488a90c16 0x6c0218a3b0a1a) (w 0x5fc745410f9b4a 0x3f14294810f10f2 0x7c0128a3b2072 0x7e02180a10a1a)) (q (w 0x1ff408f82a90595 0x61c37f880d0ffe 0x28e405782190aba 0x202400d8051145e) (w 0x16c40388050086 0x16c400805b1afe 0x2fac47c4025803e 0xb1418640a18ba2)))) (q (q (q (w 0x15a402b85e90c0e 0x28945d980d101b2 0xf646668ccf12c6 0x2844178f9d11ae) (w 0x26cc3c0877704d6 0x1cac39686ed13be 0x131481d85210e6a 0x144428a845501ca)) (q (w 0x28b451d8da51f8a 0x942a5801f00a2 0x32412040258086 0x6a057c01b0086) (w 0x1b9c18740c98192 0x36c154820b01a3 0x2bc01d8cf119d6 0x45401280c90036))) (q (q (w 0x9400f82450a2a 0x10c6288388815f 0x136c33a86110a06 0x2cc13c8f568193) (w 0x6c30880430192 0x11cc06d808c8193 0x1cbc37687770416 0x131429087350e5a)) (q (w 0x75c3bd80c92076 0x145481c85db010e 0x28ec6d28fc50a22 0x14402180af145a) (w 0x7e012801f0036 0x6c14a812b1d59 0x1572012c01f03aa 0x144402082811472))))))) (q (q (q (q (q (q (w 0x14441d540878792 0x3f12012c01f004a 0x40e42888a2d037a 0x7e00f802503aa) (w 0x14401b81270f69 0x1e43d780430f82 0x3a02012c01f0f7e 0x8ac3e28025003e)) (q (w 0x9600f875d003e 0xec7ac4051862e 0x1efc00d802500f3 0x9402885db003e) (w 0x6a028c01f0eba 0x12400f87bf00f2 0x1f2a03cc01f0f7e 0x1efc00d85cf014e))) (q (q (w 0x7c012805100f2 0x9600f87bf0092 0x1f2c3de83130035 0x1efc2e887c90b9e) (w 0x17b200dc01f004a 0x83c0fa401f886e 0x28f44b5816d02de 0x83400f40259142)) (q (w 0x1261218a9e803f 0x92028c43d100d 0x39a2012c04d08ae 0x1e600d8247056a) (w 0x1e4745805b1b95 0x2b1c7b740a7a0a6 0x17b41068a370036 0xb0c6478d8b0a9a)))) (q (q (q (w 0x2be106801b0086 0x32654f80a7814e 0x36643d803710f1 0x2374839806901a1) (w 0x1a612080e7006e 0x902068cc690dc1 0x43e02180a70b5a 0x224c18283b51989)) (q (w 0x32408780691146 0x43e02180a70482 0x904024893b061d 0x1b8c54040498086) (w 0x12443f8e730d9a 0x243444c89f11d5a 0x90406480e7021e 0x3a8a024c043014e))) (q (q (w 0x94c51b8d37158e 0x8342d08d471cd2 0x108a053c01b0572 0x215443c80e7027e) (w 0x2802064c0430482 0x356421587e307a6 0x1ab437089d90e56 0x3bd41d083830d62)) (q (w 0x407a087c6750486 0x156c08781198a9a 0x122c04680371152 0x90400d80c3089e) (w 0x234061410f8086 0x47c073810e823f 0x10c05382410192 0x4fc01b811e814f))))) (q (q (q (q (w 0x32602180a70c6a 0x43e4aa89ef05a1 0x1e5c54b86270dc1 0x19d42e285d31d16) (w 0x156c2c988d30abe 0x2a5a093c01b1152 0x49a095c6750b8e 0x1f8c24584ed027e)) (q (w 0x18d4073823f059a 0x16c02185190186 0x122c08c801b1152 0x324449885d0186) (w 0x146400d80a7015e 0x3cdc024805b0086 0x1e603c8d7e8093 0x3d2c2fe8b8114d1))) (q (q (w 0x1bac4a589a90c62 0x1e452f830f0dce 0x202440c84571002 0x379203cc05b0086) (w 0x8dc53486e105d6 0x9ec73480b30b7a 0x3dbc15a85df17ce 0x323c6c58d7f0a86)) (q (w 0x10c402801b041a 0x332053c05b0ffe 0x10c4048457090e 0x29a45e786e0815f) (w 0x29c52f87fd015e 0x206422b80790ffe 0x16c4048a2f1002 0x2a2c06840798086)))) (q (q (q (w 0x1cd46bf89730dda 0x156c29287231dce 0x28e4061844f0916 0x28bc406807900a2) (w 0x146402488051002 0x12602d801b0086 0x10c1a98a270e3d 0x4dc13740518036)) (q (w 0x29e27f80b480f3 0x25e2057ca8b1afd 0x902024c04900b6 0x414a028c04300a2) (w 0x13ea02dc54b0052 0x16ea05ac01b1ede 0x5600a831d03ee 0x6c33a8c8f016a))) (q (q (w 0x1a468a40b59952 0x2d47e281cb08ae 0x32a4028805b0586 0x152c02181990a32) (w 0x3a2a028cf370092 0x156c31d86690646 0x6c4548ed30dde 0x19d4005801480b7)) (q (w 0x307c81f805a8193 0x10c0cc851900a2 0xc22028c0490a96 0x6942de81db148e) (w 0x19d41118a7d0b66 0x33602185190036 0x2bac06684211061 0x146407280f7001e)))))) (q (q (q (q (q (w 0x10c1a980490a96 0x152c05a801b191e 0x41cc29840b58092 0x28c07281c311ba) (w 0x152c05a80430a32 0x2d602490390092 0x2d4066c5151459 0xe8a05ac0510092)) (q (w 0x19d402d88310446 0x344050903881a3 0x15e413b8b3d089e 0x3dc384829b001e) (w 0xd4c00d82b9191e 0x152c07280430a32 0x17145b889628143 0x233c02d8c2107b2))) (q (q (w 0x152c07286750386 0x28c81c804306a6 0x10c02485190142 0x12402880cd016a) (w 0x26407b871e80a3 0xa400d80430a32 0xa6024854b00a2 0x3692028c0e71ff1)) (q (w 0x40e400c80290092 0x29f467c40298092 0x143433a8dad0ae6 0xa8413f8a5e8093) (w 0x21847a887d880b7 0x12642a040a1815a 0x7401440b58912 0xa40208f02803b)))) (q (q (q (w 0x3466088f6e819b 0x6c10687eb146e 0x39c03c41198052 0x1e643787f51c86) (w 0x1c8405083bb2105 0x17fc2f187590e2e 0x10ba050c3d900f2 0x49e3ac87170776)) (q (w 0x400c2ff81378bc6 0x150c05080ad01ce 0x741ec80290a1a 0x1f620bfc119019a) (w 0x133c80d832500a2 0x38545124051899a 0x153c2a2873b00a2 0x1e4050809702d6))) (q (q (w 0xa24445405187b2 0x39c093407981ce 0x2845568fea8143 0x26402880ad00f2) (w 0xa4286804102fe 0x164c2af801d07b2 0x30a03cc119019a 0xa400d80790912)) (q (w 0xcac27b8d6c80f3 0x80c6058583089e 0x41cc06e88dd129e 0x21742bf858901ce) (w 0x1e445488930176 0xa4020802d0036 0x1e608c801d07b2 0x28602180051cdd))))) (q (q (q (q (w 0x33ac15585d7129d 0x3aac0df85ff0142 0x15341e4838719e2 0xa4020802d00f2) (w 0x3c15a897480f3 0x6c024877b05d6 0x3f14020903b0a96 0xa403c850d1b4a)) (q (w 0x2ee05687d88093 0x3361758ba10882 0x17f44dd8a490175 0x72c00782bb1e02) (w 0x1dec0a382eb019a 0x40ec7e280490132 0xf6403c854b1b4a 0xa4020850d0036))) (q (q (w 0x292c6344049803a 0x17fc43e85e500f3 0x150c47f86bd046e 0x28437f8f6f1cd2) (w 0x225c00d8d7b041a 0x4b402089011162 0x143446785d111f2 0x82443e40bb8052)) (q (w 0x9fc47f40dd952a 0x3e3406e82a10556 0x174447c80bb10c2 0x225c7fe88cf1202) (w 0x143400d80430092 0x12600e80290082 0x28205dc0410df1 0x37601481190a9a)))) (q (q (q (w 0x7043d185d116b9 0xa428880dd1f8a 0x8dc7d940dd8092 0xbe42f182dd0eb6) (w 0x17c400b87a9173a 0x150c07a878f0442 0xf6406e893f0a22 0x1040d880b5003a)) (q (w 0x19d43f5801b005a 0x5e02481c10052 0xbac3d48b9d1491 0x2d40e0878f028e) (w 0x2ec00d802d0362 0x7402480dd127e 0x32208cc0290082 0x26408c40c98022))) (q (q (w 0x374014850d002e 0x39c2a18136802f 0xf6402480dd127e 0x2d3475a4119803a) (w 0x21cc0cd812104ba 0x228c2ff81190132 0x24fc00e8017104a 0x2ec2c9855f01ba)) (q (w 0x10402481b1016a 0x143433a801b005a 0xa42888b5d0052 0x2ebc2be40178092) (w 0x271c3b2820713be 0x17fc155857f0c5e 0xe1c6788eab037e 0x10400b854d0792)))))))) (q (q (q (q (q (w 0x37449f80e70052 0x5e00e83d90092 0x72c3448d3b1e01 0x2a6c2fe85ff0db6) (w 0x1dec0a382eb1492 0x369481d8fc50132 0x143400d80170a96 0x24fc07380290082)) (q (w 0x2c6c00e804901ba 0xa4288850d0092 0x1d6c53a87fe802f 0x8342a185e30d7a) (w 0x200400d8f6f0142 0x7440583d91036 0x104402808714d2 0x5c516850d0fd6))) (q (q (w 0x396a024c0290a22 0x197411b87ff12e6 0x1e043bb867b155a 0x16f418786e30dca) (w 0x1243fe805b129e 0x28b4016801b0cea 0xf6440d8a2f1002 0x29a440c801d1016)) (q (w 0x1042868805010e 0x1260148511002e 0x16e40280d10035 0x73c38b844f1bfd) (w 0x1d640a4814b0a82 0x292426084cd0996 0x2861758197155a 0x2646888dbb1419)))) (q (q (q (w 0x2843ff897300de 0x1240d8805b127e 0x21c40c8a690fd6 0x28bc40588071036) (w 0x203c40287f91002 0x144400e8017145a 0xa4286802d0082 0x1c046c540178cea)) (q (w 0xa62004c0430012 0x6c10682b50496 0x184470b401d802e 0xa600b801b0576) (w 0x14941aa802b0125 0x26a42168987051e 0x196426a81450d9a 0x30ac18c86e30dd6))) (q (q (w 0xae15582eb171a 0x10c33a801d0d15 0x5c0a74049802e 0x198c2788c2a80b7) (w 0x33c46758ea31d56 0x10c1a9805b00df 0xb9c31640878092 0xcec4a8857f0d36)) (q (w 0x63c1e983310852 0x277c4d9894b0a8e 0x1484395872f00de 0x19d400b8087148e) (w 0x124051804306a6 0xf4c0c740878452 0x277c4d980771d5a 0x23cc43f86e31806))))) (q (q (q (w 0x5c0438bff11a2 0x124051804306a6 0xd4a03bc69d0452 0x3c024804300de) (w 0x1a7403b8e9f00ee 0x14841558cb680df 0x13046788eab19d6 0x28c0378d0f00b6)) (q (w 0x8a433a80170092 0x2b5c805820080b7 0x12463b801b07e6 0x1c203bc675002e) (w 0x33ac7518ffd0556 0x1dc6788eab070e 0x1bc02480a300b6 0x1dc756405b8452))) (q (w 0x8a4037805b00ef 0x1bc11480770032 0x16e11480170bb6 0x19d430a8ce30cdd) (w 0x37c017188a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,122610244862108),(1,8486502173637977514081),(2,123710024900743),(3,1761313),(4,127008761438388),(7,129207583326388),(9,1474707),(10,9224430507025109172358),(11,1826931),(12,794657),(13,1826968),(14,127008559784117),(15,15503646870),(16,53337808894540999463727531619241926682),(18,614088083216759097335925645399),(20,136904701632693),(21,11419330872861255594058094492264443680531996205078),(22,15101321425),(23,6973684503214724161686),(24,1040449174217416819),(27,29319698144468332349489183),(28,76170849999845027173818400),(29,1121525515335147634),(30,12618117929805699014681),(32,16980386015),(33,1827031),(34,129208052793483),(35,76473265944722270825103475),(36,127008560070839),(37,517281375679174862666744349348436142931985),(38,1117021365481447511),(39,1116976275706552375),(40,12656157502500991036186147635710505665122511486411306759880735),(41,389299645075102643614248539636182877913105),(42,1414163272303001611),(44,2535563671553438754935985439768602),(45,9150625515234129559738),(46,16846266539),(47,94905288935630121780789279),(48,103367400765086945107173401),(49,571996610391470020608471343159),(50,1058472921126355058),(51,121510666362994),(52,41210408755632508013745787037200678943),(53,134705946517685),(55,139103389343925),(56,309514329630174497402702463008),(57,309521584070576445756839034909),(60,1670904185593749536),(63,123710024679538),(64,76473782525632072283234459),(65,1008923974476439630),(66,8486515705333084250312),(68,93702598165047054264844328),(70,14564114486),(71,37783174906860529969782809),(72,1013431425616298014),(73,2028471242300489109506482273075206),(75,981886983817388059),(77,1917108),(78,517287690242628605853346771535619414253600),(81,122607761612889),(82,9298276029017134923869),(83,76473745573586683743871133),(84,1040456323525656672),(85,123709487775768),(86,123707273224246),(87,1139539913106243614),(88,126034796605192810220724249),(89,139104597401788),(92,70730683554849280934551585),(96,16980467927),(97,16711999704),(98,66498779238556251163148428),(99,123155906150433),(100,129207784693955),(102,306284372701349540659086563992056210128922),(105,299616248301339463385859964953),(108,41210611658978165478008016323190456351),(111,1117016417276723314),(114,139103993348314),(117,986406528176349318),(118,389298149470488493894053819065873750753298),(121,8191327264458147045523),(122,4766938253766190357722830500978719),(126,15032909857),(129,8191340775807120564371),(130,7932924208294927843466),(132,126458870874145),(134,129207717257351),(135,2787892634690931990078789411392028468408737814),(136,1022419930287652978),(138,14967062708),(143,136904701296694),(145,581898921927556945864444559499),(148,9150625475644864536601),(149,9335110969819777310901),(151,9335178511168059121821),(152,34759015660898587941011482),(157,123155503390753),(159,16711999577),(166,14429937823),(167,1139539913844932722),(169,11584848044704326213661),(173,119852807495711),(175,139103657795805),(177,1013432523919605814),(178,8671010166568364794003),(179,76166901865149464704385041),(181,138550948626493),(184,76473782462581676963217566),(185,113648177610738079072419930),(186,9187482971283310157938),(187,1013429777288020054),(188,11437526309087280939033),(189,136905573990609),(192,128657894129697),(196,128657893703713),(197,106394770402113081544810528),(198,70730646949631097253601377),(199,9150643533480057020530),(201,616563963332241377480123064434),(203,2535600816705977789725482202652727),(205,981886977643372571),(206,968376186748067955),(208,9298280536465590632563),(211,4746383463504526401794694638403639),(217,15101321396),(218,10604478497),(227,517281375679174862667888051999449370828817),(228,1013430325702025369),(229,16644882552),(231,2028456387322359838346022978994186),(232,1035930179481075739),(242,32947139636544433304174626),(244,1135043461982560371),(245,13873000950870357991480),(252,8670843511388631089286),(253,124804368777350),(255,284753715345052498620337020950),(256,873797843311214726),(258,180),(264,76170812975724454893592608),(265,1135035759427330109),(270,6863017558367844589683),(274,27506087995559712257204246),(275,1135035759427559515),(276,123160269373598),(279,1414190210337841178),(288,14362787926),(290,10604134430),(292,137454725710004),(295,102816485367922),(296,8523395679382079324310),(298,102816619585650),(299,55915217504139753480732694),(300,73752629421246646180028530),(301,69520097528291104557187104),(303,7626810007714493832351594782195768),(304,127005874872384),(307,1349350269887736214376938461898709597021224982),(308,9224471030625125965938),(313,238048629981240),(314,67797768039999964398932169738355474454),(317,129758144454795),(318,8154023889911033585696),(325,139103053250593),(328,203963769520184),(331,9187537022178641584322),(335,1139539913442287797),(338,136354878693581),(357,156546007458148055864755836975851614969878),(359,552187151136627574240506331250),(368,284745856257174233466464870422),(375,76473192148736023590608989),(376,114859537981668596111482906),(377,309514329630138468605683499040),(379,940939013525403961419945697309),(385,127005942538354),(392,15772344434),(394,14899961970),(396,19647258430245742634549270),(403,1121522766153703619),(404,37783396492986988307562525),(405,1134992873239355453),(406,8080642294216836841666),(411,1013428127752511641),(412,116561924391106),(415,76473708711630331725807810),(418,1823976541990764550),(419,9298226492717621018656),(421,15772115098),(422,284754017687187867269845041178),(423,117661167575174),(424,126457260597382),(425,14362820694),(432,127243279833567804797796360),(433,18136064199188913963876374),(435,8597218688323234226386),(436,999886538988003467),(437,1135044009322422387),(438,123155771932705),(439,9298167939323382153304),(441,1099004767009914994),(446,1932097572630552608),(448,12175328513094859710474),(451,16913350780),(453,8486511197880870182991),(455,86871619780641),(456,1841990940500246534),(460,3579082725450198745120),(463,309521584070535900715809177632),(466,9187532510879211233394),(469,10604445729),(470,1139534415615557826),(480,1121496924475826326),(485,1747451636638908488),(493,1139547610426384589),(495,9335052420824926757018),(496,76473708734158224930390204),(499,15033983009),(502,27505276271257128777539606),(503,6369280797389296321104462620360763),(507,621515420999642051045511200883),(508,107213860454534),(509,5071181823954766790326662043091059),(510,123709286916290),(511,1035883993750577183),(512,3579082731498452025370),(517,85767141957691),(519,1693488165703065656),(523,571983612040409045366091284506),(525,1121520016837673154),(527,549693740342265191926040969280),(529,3579064714900919287830),(531,3579439765654531617179110517549393493321203744),(536,1837523629186318408),(537,3772978842397303845547785587269664),(538,111829918476949987696984103),(539,127005875413142),(540,614073269853443532139287273498),(541,1013429226861772953),(544,299616248522722925113529073690),(545,139103322169458),(546,15503646784),(550,69823546725023105737212018),(552,1769969634775760968),(556,1751918947952836614),(566,9335065933273478987933),(575,9187491980684071288992),(584,9335169523211801641112),(592,1139539913442287817),(597,1121515618656944322),(607,619037123106316535034809565299),(610,1135033564565086301),(617,36272091640008665385730100),(619,15089702383366206349318),(620,309520072249075010235386822685),(622,14362001441),(623,517249969361716922252418954640481151582236),(624,981868287690743863),(625,9261305980226008473794),(626,1121520016971808928),(630,995415927595483293),(631,1139547059865100403),(634,1116978477548445729),(641,137455329632370),(643,85772108038177),(644,299613227610234533879222730786),(645,583966414772609378673503750622413647503383),(654,4021867635813772754988),(655,1139539912905294018),(661,1013430876867412128),(665,15705071695),(666,76473229073771364003094643),(674,194620672491619),(675,129208120270962),(676,15705358563),(677,15436898419),(678,15705333875),(683,9335110974767915237570),(684,8302034753247082201248),(685,1121515617918664857),(688,837722862441324602),(689,235299850879008),(694,1474739),(695,8302034753247350784194),(697,12550856883),(701,71031254906359749077065786),(704,15053106169082507141192),(707,1621353597059530792),(712,11806749441829015871520),(717,569519521498012310903213572211),(719,76473745632143924662911090),(721,1474731),(736,14351814606019314769930),(742,128658297323616),(749,122607627395186),(752,7707625169460216035147098670899272),(757,1917123),(759,14942272559708702466054),(763,1126034061355532402),(764,1013431426891710658),(765,1126024165750882418),(768,13872496542212319518776),(772,1004389588792131648),(774,139104933027954),(777,8523413693229624975475),(778,139104664068210),(779,9150296712870456139806),(783,8302030247998388715677),(784,1013431425616593053),(785,74962440720620453369135219),(787,7869884441453394024628792596889617),(789,14315123814493904920648),(799,139103322202307),(800,16980598898),(805,1017936123883069554),(810,9298289545313575714931),(812,849264650346164774728439889952),(817,1053962170041901149),(818,981886975428763675),(819,136354475212833),(820,1135044009792184435),(821,139103322202272),(828,1139534415279964320),(829,13651153631026661179442),(830,1139531664151781490),(831,8338910223695779127410),(832,9335151500016058122428),(833,139103993348298),(834,9187514500331140153544),(835,11806461178467179749408),(837,1126019767972823154),(838,9335065931624144855244),(839,1139544861378838715),(840,12483723322),(841,9187491980682326179997),(843,3219733),(846,15033663521),(847,3449113),(850,1121515068632694968),(851,3416349),(852,3514653),(853,1013431974969450649),(854,3383583),(858,3547423),(859,122056394154015),(860,1139540462861721661),(863,3186983),(867,792357796619918102712984354848),(868,37783396492986988307603485),(870,3383607),(872,3691613974217001789843216923885590),(874,3547447),(875,3383611),(876,3416379),(879,14020088512500852293692),(880,138553432170620),(886,3547457),(887,9335174026810556432462),(888,9187460449436949430387),(889,963220717485135060304172531784),(890,127558852821175),(891,126035128862779262621941786),(894,711649014735487006),(895,136904701305013),(896,1474727),(897,1035908187906162790),(898,15772401778),(899,3187019),(901,3187027),(907,3514711),(909,1139547610023698546),(912,3514715),(913,1044956624149086402),(915,1121523864993988761),(920,1589839395187032124),(921,1116972981198831736),(923,76473782453564032280920245),(926,8276139231400080858977336694308914),(929,9150598470542459920441),(930,32947139636544433371283490),(931,8523395679932774555783),(932,69521536653585026551136370),(936,11585118278274758623261),(938,3416435),(942,15436283928),(944,9298280538115193675984),(945,16980361330),(948,36574286124867380446691360),(949,14698143858),(952,16711999668),(953,11806208973589243494429),(955,3416445),(956,1950089428668399638),(957,15436562490),(960,3383667),(973,75264118786712700204892274),(985,684627416971264024),(998,127005942538291),(1002,1139534415212855456),(1003,122060489023623),(1010,126456051654710),(1017,136904701575282),(1034,1013432524255150144),(1043,80273610948672),(1044,1135035764461666505),(1046,9298280537014675341427),(1048,80273610948686),(1049,981886983951990811),(1054,1008886590141939808),(1057,12987070831177367224352),(1059,4543789635498434097596882393235481),(1060,1040432681274564761),(1061,249111617477254935836288426313509052342298),(1085,9150593984536695742522),(1092,9261305976925929652339),(1120,999899733798363233),(1121,846825948315481241548315213846),(1138,824246153520562329),(1139,129207314784395),(1156,123709756268701),(1157,14899699826),(1165,1013393482733314071),(1171,97024930938033243708383254),(1174,9261387039519393898649),(1183,12214255649),(1185,10551947470165694996502),(1187,238048629948448),(1188,1017928977057505394),(1189,3449209),(1190,3088705),(1191,71334297747797115429912608),(1193,9187514500331140169928),(1195,36574286124865180886564896),(1196,1121520014421336178),(1198,13909362977973501091862),(1202,137454793089219),(1203,37782326473739374294351901),(1206,101167351931015),(1207,86441553801713007995387935),(1211,999887088878035079),(1212,15033679905),(1214,1139547610761887858),(1215,11437526296992653131814),(1222,309514328670813196232205615135),(1223,995363693812990016),(1227,309521584070576447957808676896),(1228,1715924790516776992),(1236,3514721),(1237,2892097),(1239,1013431976446206112),(1240,37783396492986988710068253),(1241,3383643),(1244,2580767),(1247,1134987379708313724),(1248,6862904954082770862138),(1252,36574286084320138514333728),(1253,238048629981216),(1255,9261305974176143990899),(1256,1139539913509388492),(1257,2810167),(1258,8486340029207381065789),(1261,309520072913274905323253260317),(1263,3383639),(1275,66497856869814173953056908),(1276,1139547609419415666),(1278,16980361403),(1283,1035948325248360595),(1288,130307631890598),(1289,86446239720617418101612566),(1291,1139540463198052466),(1292,16980361435),(1293,85772108046369),(1294,3416411),(1300,127558852591799),(1301,15503646890),(1302,15436333086),(1303,15704768542),(1304,1135009371148263485),(1305,136355147202680),(1307,15503745190),(1311,127008761372807),(1315,1135030266030686301),(1318,986375740105891990),(1319,968361341596418201),(1320,37783211994006760236449824),(1321,37783211921949166198521888),(1326,37783396497499936803749944),(1331,1116994974383554617),(1332,9298275992726473170974),(1333,1117021357562339383),(1336,1116976274834137143),(1337,12765561280206010277919),(1338,1950127362490720288),(1340,136904701657259),(1342,1126029114626760843),(1344,1441218405574565920),(1346,139103993348266),(1349,139103993299125),(1350,819742001720664094),(1351,136352528539703),(1354,309519768837001462063827255318),(1355,1139548160517701813),(1356,128655344058523),(1357,11585073225236054728730),(1359,12214255647),(1361,571983611118188938019704406047),(1364,1693481561116835896),(1365,1396207697464320022),(1366,916113412467674390415538610231),(1372,85767141728287),(1373,85768417058849),(1377,15436636239),(1378,13872496542762007986201),(1379,15771943051),(1380,76473782579684614801621107),(1381,120407261962379),(1382,1121523315909501042),(1383,9187491965288492294297),(1384,842273747041992818),(1385,76170628670473784838586524),(1389,3579082729848245288992),(1390,1139544861244612796),(1391,170978420654112),(1392,1292581477406097430),(1393,15436316700),(1394,9150301219222755262584),(1400,1013431976714698841),(1402,999887088878067851),(1404,75566497802060897743159500),(1406,1884355),(1412,27808651527885493341773846),(1413,873801143523885190),(1416,69823657419017042332819571),(1418,129757876076745),(1422,1121523865061081240),(1426,16926990841650492131721238),(1430,86871619674145),(1432,309517654397557380915957006361),(1435,5071181823954803706365797377605747),(1436,8523233532200489115763),(1437,8486502191785355919560),(1440,15939103901042480971832),(1444,4746623645332425819207001845456928),(1445,1049441529796804758),(1449,6369280797389296321101713841291323),(1450,136905574113496),(1453,1121515066753458290),(1454,10603839521),(1456,1126020315916681355),(1457,1135044561695432818),(1458,139104060203114),(1459,981834201152364573),(1460,8191178618729053544595),(1461,999899733328912537),(1462,36574286156377732552261664),(1463,6863013045421294633075),(1467,136905037242576),(1471,32040223802813787805122570),(1476,118208238706823),(1478,96718677800160054364004384),(1481,127000640020519),(1488,37783396492986989851140125),(1490,309512515282083774287235506198),(1492,1558296054712623130),(1493,63145348291007673556275872826944610333),(1498,968375087236817043),(1500,837770146072289395),(1505,999899733328912519),(1509,1292599617871151129),(1513,9224407989576258773170),(1521,70730683807090447654051955),(1525,37783175050993312446734415),(1526,16778977439),(1528,972895731106177177),(1529,1666456664415027250),(1530,118208171581593),(1531,15033630753),(1532,1139534415279677597),(1536,127008761372873),(1538,11806208973589243486237),(1539,15772401851),(1541,74960115953424575723175968),(1547,846853145309220565352855535686),(1549,15772377247),(1550,127008761258150),(1551,129207784661197),(1552,1135026959375114318),(1553,15772377303),(1554,15772401883),(1555,74960558977053760920043654),(1556,36574286156377732552253472),(1557,299610809352780439751368302624),(1566,129207583015071),(1570,1017936124017287282),(1571,10469859356),(1574,37782916796570231252451357),(1579,15385102504420222361626),(1583,7785363769252576936051),(1584,74051171000361621890990112),(1587,11806479192865622130720),(1588,1441220604597854240),(1598,16980467934),(1600,37782510945687009954848800),(1601,87971600752663),(1602,129208187363533),(1605,9335178537558418759795),(1606,616563959642325039907743424544),(1607,837770146273615987),(1609,842273745968218226),(1611,626468390340871114055342456947),(1612,837756402579128347),(1615,1121523865061097589),(1618,139104597401820),(1620,129207784661131),(1634,12987052816778589241376),(1640,309521584070535900715876286496),(1642,8191178615430451536019),(1643,1004418178309595250),(1644,999886538987978891),(1646,8080547694432385982598),(1650,12765561280206010277917),(1651,56524034345510701504708722),(1652,118208171556999),(1653,15704965174),(1656,1916992),(1660,129205167079578),(1664,14020088505352482938909),(1665,4612172457769041354784),(1671,9335178522162302787698),(1672,1126002723327918234),(1673,128658296979510),(1674,15436529718),(1679,126035128903319903525101618),(1685,11807033199947460124704),(1692,1121515066619011186),(1694,309521584070549423609117614102),(1699,127005942538390),(1700,106662426919046),(1704,968361891486474387),(1706,626473226745148367570164220060),(1709,11437499272096421175334),(1711,1445686270402904102),(1714,8191178614880360022102),(1719,136904701657254),(1720,136905037054153),(1721,37783211921949165929889821),(1725,981886435874512986),(1726,12282314887),(1728,1474624),(1729,824258247879999602),(1730,100617260572807),(1732,1121530462734835865),(1733,1040455773099180166),(1734,309521584070553915114050027549),(1737,1013410532143898771),(1743,9150566928848098377817),(1746,1917158),(1750,1058470171877269642),(1755,2398346975798534291481),(1757,15503540359),(1758,720663361889706131),(1761,127008761233591),(1764,9261310487122358526118),(1766,7158160953350030549130),(1768,1135035764461805769),(1770,9335174027362191507637),(1772,9298167939323516395550),(1775,113643639274792352479641625),(1782,123707340349593),(1789,3579082725450198769693),(1792,74961998034774437586477204),(1803,136905574113464),(1805,136904768463029),(1806,66497856869815823421874316),(1808,114852565094406981922807837),(1810,16644472952),(1816,74961333740315296645193758),(1822,1859764),(1825,9150566931049000927325),(1827,9150404784419448447030),(1829,74962071767705884943982685),(1830,684613669787197518),(1836,29319661151888348744564767),(1838,103367622207080622914215958),(1843,8265145765399077544083),(1844,127005942538418),(1846,1040449723772100767),(1849,11437499272096421175318),(1852,1139513522210095258),(1855,37783396492987538466111520),(1856,12080840728),(1858,15704948842),(1861,1474638),(1862,828762948898177171),(1867,128658297012282),(1871,15033860192),(1873,15704997946),(1875,15704719384),(1876,1117021360649674841),(1877,16644915320),(1878,15705309280),(1880,15827824379233628250182),(1888,999886538786676871),(1890,94911671576630870917136428),(1893,37781108803955435071840278),(1897,136901614051406),(1905,6863017558368784269427),(1907,129207314784426),(1913,12654984380961251581974),(1915,524319),(1918,13651113095329869389874),(1930,720663362091032723),(1932,284752808613717738307371589657),(1933,16711999683),(1934,2398346977999235465258),(1940,819738700904136727),(1941,1116958684795772945),(1950,14020088509750865256508),(1951,136351656902713),(1957,12987052816778924843040),(1975,873798945171775626),(1979,123160135082184),(1984,71331087865690260811218976),(1986,981870485908709403),(1989,136904701575352),(1990,8043744286519219970071),(1991,15571148995),(1993,1013430876934234265),(1997,66195846789364493908664454),(2002,113643491624268673533354039),(2010,111829881506892948957519927),(2011,9298212975316300472413),(2018,1884224),(2022,122060287795286),(2024,138549069316175),(2025,16912728188),(2026,1062978719844098218),(2031,1116976276981882958),(2032,9150422813660022513722),(2033,12987624804168506245152),(2036,9298275989428407902297),(2037,102259883458591),(2038,9298275991627162722397),(2039,1134992874514653262),(2044,284753715345052498618726211606),(2046,15705260122),(2048,126458467663951),(2049,16643981343),(2050,9224435015574619898065),(2056,11585046203638290464813),(2058,1044962122311319752),(2059,9150548933144977547322),(2061,8043618171438351753274),(2067,8634040080387332194393),(2068,8486484144393913065499),(2070,138546787246111),(2071,15435874335),(2072,8486466127797655748697),(2073,138554170458236),(2076,15436873824),(2077,16913318012),(2079,15435685919),(2080,9298167937122211668057),(2081,36574286124867380379582496),(2084,128649974636575),(2100,121510666264714),(2104,67103131458874879391834201),(2105,136351656296505),(2118,15436824666),(2120,2535585955985303265378411156332566),(2123,12618009843414642122777),(2125,940872213031940002235445379123),(2132,9150296712868308394014),(2133,36574286205931623916429337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c00d80f71b05 0x14142098cd680ef 0x185454580b3054a 0x30ac68a4087802e) (w 0xd4c7e281cb0133 0x8a403b804300b6 0x21c523816b0d3a 0xbfc059408780b6)) (q (w 0xbac04c40a18c2a 0x1dec0e5903b098a 0x1dc02183531f8a 0x284114805b0032) (w 0x16c81c8017010e 0x8a203bc05b1b4a 0x16c6d28077187a 0x8a42ed802900b7))) (q (q (w 0xae44244077802e 0x1a7456d8fc4810f 0x355409582e50982 0x120c2ad8549014e) (w 0x34e403780a30916 0x1dc114801b02ea 0x5c02d860d0a06 0x5c11485db0cea)) (q (w 0x40ec2628c8080df 0x28c7e2877b0032 0x5c02d822902ea 0x8a42ed806f00ee) (w 0x6603b9039002e 0xbec30a82590d1d 0x16e00b80430c96 0x3aac67582131855)))) (q (q (q (w 0x16c2a38a4719e2 0x90400c80170c96 0x45434e80490086 0x5c088864a8093) (w 0x1240aa811500b7 0x1a2a024c0190452 0x12400b86750052 0xbc16e40498086)) (q (w 0x8840d1819f046a 0x192c127854919f2 0xbe00b801b0cea 0xbc00b80430d15) (w 0x6402482290cea 0x93c17c8bd2805f 0x12600b86750c96 0x6400b80a90c95))) (q (q (w 0x40e200cc115005e 0x2200cc019005e 0x400c402f9c7a 0x65460f806c8003) (w 0x311465484af0946 0x6400b8547031e 0x343a037c01b017e 0x1de00b867509e6)) (q (w 0x135c38c873504e9 0x2b6c2aa81ed0046 0x272472c8319128e 0x3a8c15580e705d6) (w 0x1346788eab19d6 0x10c1a98017048a 0x6428a89790dc2 0x640008077003a))))) (q (q (q (q (w 0x8e014800100de 0x8c000806f1d59 0x1bc01d8eac80df 0x8e01780170046) (w 0x15b412484ad0bf5 0xee00b86751c7a 0x5c00084f30cfa 0x1cc47a5406f8032)) (q (w 0xf4c570805280ef 0x130426884bd021e 0x20bc3cb845700ee 0x40fc0e582eb11a6) (w 0xd4c00c86750ef6 0x5c12240538086 0x6404cc51500ef 0x2840298fc48143))) (q (q (w 0x6428a89790046 0x16f481c80190dc2 0x3e6c065838504f6 0xad46c18f6f12da) (w 0x1bc5b180230036 0xec00c80170cea 0x2a7a000c0010032 0x115c015405381ce)) (q (w 0x234c417887911ba 0x72c22b84228057 0xd4c015804306a6 0x3f1400c86e10086) (w 0x10c1a980531a2a 0x91403780010046 0x42400c8515002e 0x40e400c80230a2a)))) (q (q (q (w 0x171c2cf40018046 0x27e4281848b0ab6 0x5c00d86750c1a 0x3dbc473855a8057) (w 0x40fc4548e8b16b6 0x8c00c801b002e 0xc84064406f8002 0x6403780988143)) (q (w 0xac15d803a80df 0x1162015c0190036 0x50c0a2862700ea 0x20bc3cb821b06c6) (w 0xdc77382eb11a6 0x156c7e2877b011a 0x1b84050801b089e 0x14c01180010056))) (q (q (w 0x64021835300de 0x34e401d80188057 0x4015801b002e 0x8c00c85150212) (w 0x6428a8017048a 0x8c6d280232072 0x25242578ad08003 0x8e00b81fb19ce)) (q (w 0x8c0788e671925 0x19d412a8b611b0a 0x6400d80170086 0x58402d803a8047) (w 0x145400b860919e2 0x22015c0010032 0x2600b85470c96 0x17f42fb824f0ad9)))))) (q (q (q (q (q (w 0x1dbc215863107a6 0x39c15589470e32 0x940158ceb1d56 0x90400c80170cea) (w 0x400480230086 0x2475680190132 0xa43b840098002 0x12bc1b940098012)) (q (w 0x19d4127806b1a22 0x8141108019002e 0x246d280010012 0x600c851512f2) (w 0x1da004c01d005d 0x2e9200cc0010a22 0x33c475583870556 0x640738ea31ffa))) (q (q (w 0xd4c020800902c6 0x428680650086 0x12243f94009802e 0x400d80170012) (w 0x16f413e85408013 0x380464285dd0876 0x40ec00782b5017e 0x14340168fc50ef6)) (q (w 0x2400d807f03c2 0x19d4000804116c6 0x3e0048da5002e 0xc645d290011065) (w 0x72c81d82eb0556 0x640738fc50ef6 0x143400b800f02c6 0xd4c00085110082)))) (q (q (q (w 0x1a2a004c0090086 0x19d4021801b12b2 0x428680170012 0x19fc19082ce8013) (w 0x42868043000a 0x6cc0004005802e 0x17f4134868a801f 0x1dbc215863107a6)) (q (w 0x15044a3844f0e32 0x2d8c75586210556 0x19d403288290326 0x78440a8041005a) (w 0x140b180e70036 0x14340bb800900fe 0x1602180170002 0x1fc0028049001d))) (q (q (w 0x9140048001002e 0x160008511002e 0x33c2004c3ff1f89 0x1428880650172) (w 0x173c000850d002e 0x2d7400285d10012 0x1dc00080050a22 0x7a000c0010a22)) (q (w 0x2a5c71e40058196 0x3e00087048013 0x21bc49b82eb1535 0x232c35540179146) (w 0x1d8a00dc91b0033 0x32c20b401d8002 0x25bc22183528047 0xa635c862e804b))))) (q (q (q (q (w 0x8e04b80231425 0x4122015cc5f20e1 0xb600085cf18fa 0xbe48680a50801) (w 0x1f32015c0ff0055 0x1b645d2805f0542 0x98481689430d5e 0x160028feb005a)) (q (w 0xb67568fb70801 0x1a44375857b06f9 0x21542e788871502 0xee43f88731116) (w 0x3aac2008e4b1c49 0x13040044041921a 0x262e186430802 0x1fa4097847b1621))) (q (q (w 0xba43e28e3d06a6 0x218c22080d301ea 0x170c07289650012 0x2600081470c86) (w 0x1194315807b0b81 0x8fc1558b25034e 0x211448a8ceb0802 0x51c2e780091d5a)) (q (w 0x36042608a968013 0x33c420086430b86 0x51c02080091132 0x158a004c0050076) (w 0x8fc1558b250a16 0x51c20084c710e2 0x10e17584408083 0x51c020890f10c6)))) (q (q (q (w 0x12626384008083 0x104029c899114a 0xec0a38009005e 0x40cc86b7000a) (w 0x260148318800b 0x39a47718e8d008d 0x1dbc0044029841a 0x188c3394009928e)) (q (w 0x105c21b8d8b05ca 0xa8400480cb1772 0x28442bf83ad0052 0x153475586f5183a) (w 0x41068a3718fa 0x245518fd08013 0x6641308feb028e 0x14d433c4009800a))) (q (q (w 0x38f428f80299516 0xee32180e51916 0xea020c8c71d56 0xee32185c312ca) (w 0x34c5a486ab0f95 0xec45f8ceb14d6 0x10600085cf0082 0x1c843558e431751)) (q (w 0x5c04786dd0f9e 0x231c451886f126e 0x3b2023c001028e 0x38841ee877f0d6a) (w 0x21c43ec8051019a 0xacc15580ad103a 0x1f62028c1470b9e 0xc2c40e88710042))))))) (q (q (q (q (q (q (w 0x16e0a3816b0882 0x110459282eb0035 0x14402d80ad047e 0x402381470b9e) (w 0x1ee435587dc8037 0x215c45280d30d92 0x104023801b1122 0x157c0048feb028e)) (q (w 0x66435b8001000a 0x2a8c1c340058002 0x11143b1800f1d46 0x3641a940098002) (w 0x221c42a831110fe 0x6e00280090b9e 0x3ab420082ef1d09 0x51c00285cf029e))) (q (q (w 0x12443840418036 0xc44820404790c6 0x146490890f04ce 0x16e073831106a5) (w 0x51c02d8ba500a1 0x173c01640518556 0xb40288052805b 0x51c020802f008e)) (q (w 0x6e00280090036 0x301437186ad0049 0x13f46878e84804b 0x3a8c32080250fe2) (w 0x8435587f0804b 0x1b1c1758ba51236 0x29ac0a38025070e 0x3a8c42288bf19d6)))) (q (q (q (w 0x2400d806519e2 0x1adc00080050b9e 0x3342002c0010332 0x23fc3e18d9f0566) (w 0x39a410e81f88013 0x8344588d7b191e 0x137c0be80228037 0x11ac23186ad0eee)) (q (w 0x319c4e486e30dca 0x6c3e180090566 0x31f448085ff05d6 0x447f887d11ea) (w 0x1f9c128812e8013 0x54c0658f8d040e 0x1b3436b8e731ab6 0x190c5408e3d0dc6))) (q (q (w 0xaac11f88b101ca 0x137a00dc00110c2 0x1ddc33284d70b02 0x38c220835f080e) (w 0x30a44e48a530dca 0x17fc5c68a9505d6 0x2184155801b1202 0x21f447a88370012)) (q (w 0x3ff40ad800f11fe 0x31f2002c005112e 0x2e3446f40098002 0x224c43c88dd10ba) (w 0x23740158fde8037 0x2f2c3df40218002 0x7c06580ff1286 0x35f2011c8dd10f2))))) (q (q (q (q (w 0x19dc0118d8b139e 0x224c004854d041a 0x10e2011c001000a 0x140cc88791066) (w 0x110442e40238046 0x237446f82eb1546 0x66444988791066 0x1d8c011c0050046)) (q (w 0x2a8c46f40258002 0x1aac468402b9126 0xbdc37b87e31842 0x1b5c4d9877711b2) (w 0x1b8c37287bf00b6 0x41cc00d8db7174a 0x237c175802b10ba 0x22a444988791066))) (q (q (w 0x9401180050332 0x253431640238002 0x17fc2ee857f18d2 0x197453a877e804b) (w 0x17fc17580250b7a 0x1401188ce804b 0x31c3558ab88047 0x40cc838f1152)) (q (w 0x1600280230057 0x3092011c0010ced 0x106002802f8002 0x11e1df84d50a45) (w 0x151439d807d0689 0x130425c83d30bd2 0x146000864f0b26 0x102411683c30a39)))) (q (q (q (w 0x2b6c32f8d030a46 0x26a4163804700a2 0x50c36b87810eee 0x1b943758133028a) (w 0x164c63481310dc6 0x1602023c2eb047e 0x11942a880518722 0x5140a181ef01c6)) (q (w 0x2a546688c2914a6 0xbac2ff8043131a 0x115c010835280a7 0x450c402191ba) (w 0x1962e18ac880b7 0x1ada035ca8b1d3d 0xe1a037c0010332 0x16c0b58eab1cfe))) (q (q (w 0x1d62608041000a 0x33ac756804d00d1 0x162c37a407786a6 0x153460080770a9a) (w 0x1d42f584ed0082 0x6640c08041000a 0x10fc62f40758082 0x13bc1968af880ef)) (q (w 0x3004000864502e2 0x29d43b7407b8a9a 0x1f2c07f835280fb 0xa8415984571a8e) (w 0x173c03e862f0c5a 0x17fc2a686f50afe 0x39a411b8d1e80fb 0xe7c31682a10ece)))))) (q (q (q (q (q (w 0x17fc03e88d90042 0x28642bf838705d6 0x3aac2a686f5041a 0x1a2010c0011d46) (w 0x142034c35308ae 0xe1a028c915108a 0xaac034807b00a6 0x3a8c0108ceb047e)) (q (w 0x140cc8eab1d5a 0x6640c080750082 0x860208cf10082 0x401083150009) (w 0x14e00083148043 0x3f3422383e507f9 0x109423b80ff0a72 0x4a45b640698002))) (q (q (w 0xbac2ff80690156 0xe1c6c5857f0bf2 0x1f5c37a8a37183a 0x3aac751820d1432) (w 0x1042a68021000a 0x1402982610002 0x17ac2fc406980de 0x8400284e71ba2)) (q (w 0xeec36840758082 0xaac22080e71932 0x3aac7518ceb047e 0xf4c20a8add05ca) (w 0x1ec57c8b3706a6 0x140cc864509de 0x1d401080690082 0x347c3f8407d8002)))) (q (q (q (w 0x11042ff86e5026a 0x33ac1c3823f0d0e 0x1f40b58eab1d46 0xc2a03ec0690082) (w 0x105459b407f924e 0x13bc03d8add15f2 0xe1a03dc0010c8a 0xb9403d8ea3152a)) (q (w 0x1aac79f891b00fe 0x140cc807d015a 0x1d403480410042 0x4cc021407b8002) (w 0x216c46584b700fb 0xc7443b863f118e 0x1403a807b063e 0xc5400080690042))) (q (q (w 0x1046788001000a 0x246d2400580de 0x143bd4021800a 0x1be35f83ca80d3) (w 0xa03ac0010319 0x6a03dc001033a 0x1bb41a9807b0fca 0x265c3bf82ab08ae)) (q (w 0x72c2ff86df14a6 0x25e3bd903b05d6 0xacc3df80fb0539 0x40fc22b8cd10542) (w 0xc460807b06a6 0x1dec81d82eb2072 0x11c434407b8002 0x25fa04cc5d11082))))) (q (q (q (q (w 0x1b8c11f85670d9a 0x6c46b885d1816 0x25c262807b0132 0x72c81c85ff05d6) (w 0x84002877b2076 0x17c84d8a728037 0x1b9436b89b30eee 0x40ca03dc2eb0dc6)) (q (w 0x8600280210036 0x266002801b1465 0xd7c0718d1f00a1 0x294c37281450286) (w 0x10c614839f152a 0x344c11f82ab171a 0xbac04c85ff00ea 0x1400d8e970042))) (q (q (w 0x6e002801b0b9a 0x1f22010c0050395 0x14600087ef0d56 0xf8433884a120d1) (w 0x88c32185c312ca 0x40140c283de80eb 0x19429c8301082a 0x1d40af8ca51516)) (q (w 0x322c4b2851f0cf2 0x190c2e18a850d06 0x400d80050a96 0x142032c0052076) (w 0x146d240519176 0xc041f0406580ca 0x1d7203ac4a1053e 0x51c26f40998566)))) (q (q (q (w 0x78c28e817d045e 0x1ddc4a5862f06be 0x154c1cd853b0dae 0x1b9437384c1080e) (w 0x294c528844f0dc6 0x66404c839f18ce 0xbac2ff85930a36 0x2bc401240998002)) (q (w 0x7bc0f240258002 0x197432f839b04b6 0x17fc63486e50eee 0x66415882af05d6) (w 0x1403280690b26 0x174445440a18042 0x45c0be86ab00a2 0x142481740a38002))) (q (q (w 0x18bc11781f10476 0x1b5c4a581d10592 0x101c37186e70736 0xe7c6338a5314a2) (w 0xbac04c80a30142 0x66401085ff00d2 0x3694032801b000a 0xd642f0401b800a)) (q (w 0x1472010c5230a42 0x6c7e2406586b2 0x154c32e401b800a 0x285c2b740698aaa) (w 0x369204cc00102be 0x29600080a18e0a 0xff42ab8371067d 0x170c5b28a170132)))))))) (q (q (q (q (q (q (q (w 0x1405040998b26 0x40e200dc0010036 0x28600d81c5000a 0x6dc01585d100a1) (w 0x6c00280a1037a 0x400c87d08037 0x1400d8fc48033 0x6e25580c2800b)) (q (w 0xae78d8b770b8a 0x25f2050c2b71769 0x11bc59d40a78b86 0x19a2054c00107ca) (w 0x1a941b340ab88f2 0x1f8a05ac0010c7a 0x237205cc8d905ee 0x17fc47f40bb9c9a))) (q (q (w 0x2e205fc5e51202 0x2e63bb8a1d0db2 0x259a064c45b0a39 0x159401e40cd899e) (w 0x1efc02780bb0c66 0x52027c1cb11ae 0x56190800b0022 0x2e646780b911bd)) (q (w 0x322068c0010355 0x8c403240c988a6 0x14842918d01073a 0x1aa44d487750306) (w 0x259c36e86d707ae 0x1fbc4ea90290ea2 0x19647c84c7110a 0x6b2069cbf106a5)))) (q (q (q (w 0xe1425f40d98002 0x4327800d02d2 0x1ce22b8072801b 0x2fe11f8fb5017d) (w 0x37600083f101e5 0x29f2071c0010e8d 0x12d425d83d317e6 0x406e86fd070a)) (q (w 0x3b606580d881bb 0x37205cc0b910f1 0xab416540dd81c6 0x3c6032892a81c7) (w 0x1863e880611201 0x38a041c38b0105 0x1f4449b88df01b6 0x3ce000844a81c7))) (q (q (w 0x14f207ac0010a71 0x40d740fb8002 0x4460008446821f 0x2be208ac0010351) (w 0x448541198002 0x49e00089fc8243 0x2d4a094c00115e9 0x42ac412b8002)) (q (w 0x4be00089ae825b 0x301a098c0011ac9 0x44bb41358002 0x50e000856e826f) (w 0x2da20a2c00115a5 0x466a41498002 0x53e0008bc28297 0x166a001c0010005))))) (q (q (q (q (w 0x41fd41538002 0x56e00086aa82ab 0x2daa0afc0011d81 0x423f41618002) (w 0x5a6000869282c7 0xda20b8c00107dd 0x409141758002 0x5de0008cd88247)) (q (w 0x107a0bfc0010d6d 0x423641838002 0x60008102830b 0x17fc6ad84350c5d) (w 0xf43e54103847e 0x2eac49b4187925e 0x1d4447d418d9116 0x18820c7c9310fe2))) (q (q (w 0x4be295861f025e 0x58c27281450121 0x441fc409182d2 0x1c26e400b8016) (w 0x150c7da85468023 0x58e5c98178828b 0x19c2954191807a 0xf1401f836080cf)) (q (w 0x73c28e80c90b0a 0xf541bf83790e8a 0x339468082f1093e 0x1e9411e82390282) (w 0x23ec498818f0fe2 0xfe48a8845125e 0x42064c0051459 0x202c6ec8a53032e)))) (q (q (q (w 0x33120c7c81b05d6 0x35220c9c4571f02 0x4ec09b8abb1e2a 0x2481d413b8362) (w 0x21040138092832b 0x15433d84d508ca 0xe7c54a81031ab6 0xaac11f80970086)) (q (w 0x1b8c3c086d70d9a 0x1ddc03486e71296 0x65e1758b8d0dca 0x235a0cfc3c70f45) (w 0x1c2c60b85650766 0x1354268835b0796 0x3d2c6628fa500e2 0x65c188824108ae))) (q (q (w 0x1ddc4a589a900d2 0x1b9437386eb13be 0x6545c682eb0dc6 0x3f143bd82ab050e) (w 0x4ea0cad0390012 0x3f14022813b87ce 0xa1c0648195032f 0x20f478a869c832b)) (q (w 0x40e20d1c1b1026e 0x6d20cac1cb032a 0x12420c2c1b1030a 0x2fe40ee812f02b6) (w 0x152c03a80e4834b 0x65400a8099034a 0x209a04cc6430192 0x60e09b818301de)))))) (q (q (q (q (q (w 0x9020d3c22d16fd 0x774097815b1e52 0x1a5c39f41a99122 0x181404a8587016e) (w 0xa3408d82150c06 0x2b14319842b067a 0x40c401e80db02f2 0x90402785d10f92)) (q (w 0x2bf4097403d850e 0x277c4a5869f007a 0x2e3437186e70d9a 0x5f40ee80a32076) (w 0x40c007403d8556 0x40a4267804a809f 0x1fbc0e487a311f2 0x2c410a81a68097))) (q (q (w 0x1541638a511852 0xaac11f85ff1ab6 0x1a437186d70d9a 0x3c34386e50eee) (w 0x13c3f7804b0f92 0x1b5c36682ab0b26 0x1ddc35386e30f02 0x1a1c373894b0dca)) (q (w 0x28c401e903b15fa 0x2647e2877b007a 0x1e5a01ec1950192 0x12e05187e3039a) (w 0x13e3df81d30f2d 0x1e8a025c5d10096 0x25608b8051039a 0x2543e481d30f45)))) (q (q (q (w 0x65401e8fc50096 0x153c2f2403d8396 0x12241d5404b8aaa 0x7643c74095830a) (w 0x404204cc87f10e6 0x327a058c51d0dae 0x17a05bc65d0bae 0x272081c96f1372)) (q (w 0x1b5c4d486e30eea 0x36c3bc409d8dba 0x1843e887190552 0xb9430d80b280c3) (w 0x86c16385a30237 0x2a419c4179950a 0x1bba054c4ab0cd2 0x193c00a8c1f207e))) (q (q (w 0x3f5411680b682fb 0x154163821b16fe 0x1b8c63440b78b26 0x1dfc05b41858dae) (w 0x234c3df8a750ab6 0x193c00a854b183e 0xa9c15082eb047e 0x11a05bca950546)) (q (w 0xb1c0f780b70ba2 0x39c04782eb030a 0x193c00a80a90482 0x8fc0be903b183e) (w 0x3f1451682870a96 0x42401e877b2072 0x40ec04e805e808f 0x40e4516908d098a))))) (q (q (q (q (w 0xf43bd823f1f8a 0x4242a5804701ca 0x168c08d830c808f 0x2a140bc86d70dc6) (w 0x16f47f782108153 0x86c0658fd5149a 0x40ec17582c7016e 0xf42a5823f0152)) (q (w 0x40e40c281171f8a 0x152c11f80a92076 0x1dec01e80471f8a 0xaa406d8a94816f) (w 0x42405b87be8213 0x152c11f80a92076 0x308c120877b1f8a 0x1fba05bc287007a))) (q (q (w 0x16f40778c4d149a 0x86c0af8fd50e06 0x152c54d82c70266 0x61411f8287008a) (w 0x17443e487a3078e 0x40ec1758109016e 0x8fc81c8fc50152 0xa1c61182410ef6)) (q (w 0x2de023854b007a 0x2ac1fb83e90de1 0x90423e8bf10046 0x4dc78a883081df) (w 0xf6406687e303b6 0xe42077ced301de 0xe5c04e843100aa 0xd6423080cf01ae)))) (q (q (q (w 0x1c454a82f31662 0x20bc07787bf0552 0xbac11f828711a6 0x4dc78a8702819f) (w 0x67c17940ef83b6 0x19407787c90552 0x131481d80cf0ba2 0x8fc81c8fc5211a)) (q (w 0x164c05b80e50ef6 0x11c022854b007a 0x65c81c4045850e 0x3c1438047008a) (w 0x50c20a817a808b 0x2ac042868512a6 0x8fc054832708ea 0x56c3df40478a96))) (q (q (w 0x14602885d10fc6 0x72451680e71d95 0x1d74327801500a2 0x3343f0805080cb) (w 0x28c032908d07b2 0x11c12081090eba 0x1dec11f80a92076 0x11401e82871f8a)) (q (w 0x1c6c05340478a96 0x13041a38d7080cb 0x11d43cd87490d0a 0x11c007406580ca) (w 0x193c00a84e4808f 0x2b8c57e8168802b 0x423411f83d9019a 0x152c072877b2076))))))) (q (q (q (q (q (q (w 0x11c0d880150022 0x56007803d008a 0x5d401ec1db0305 0x4540ef87be808b) (w 0xb8409980cb01b6 0xaac20587e30882 0x2167798e5c808f 0x28e11a821b1e39)) (q (w 0x29e40c8a69031d 0x904054c9ab0325 0x1e0426080dc8157 0x1b8c529844f0c2e) (w 0x2e34175839f0c9e 0x2440d8a69014e 0x20041438819151a 0x2a02053c80d047e))) (q (q (w 0xe7c40d85c30152 0x29c12040a988ae 0xa1c40c8a8d0152 0x29e4bc880d1002) (w 0x2c2054c4fd015d 0x1b8c203846b0736 0xbac1cf8a5114a6 0x2a440d8a69171a)) (q (w 0x20642c9815b0f5e 0x7f476240a9847e 0xd1436086c50112 0x1b5c4bf8027015f) (w 0x1b8c09e81390d9a 0xba43b982e10882 0x157c2c980a90fa6 0x2a611f87f91032)))) (q (q (q (w 0x2cb4058c15b0369 0x1ffc40080a70152 0x1041438819151a 0x3040554041802a) (w 0x29e14385c31502 0x76c52781371381 0x255c1e388788153 0x21fc3c780a91fc2)) (q (w 0x2a61438a671116 0x21ec4ab856110f1 0x299c445887f0152 0x13643ed40a9850e) (w 0x22342ff80a902d6 0x222c4398a67014e 0x2ca054c28710fe 0x2a2c17f84c118c2))) (q (q (w 0xa1c0608d810482 0x39cc01e8f288157 0x1dbc44b86d5001a 0x115c8218631098e) (w 0xe445282410bfe 0x3cfa006c2870156 0x228c143800d008a 0x22940398240801b)) (q (w 0x343ee80090072 0x5414388a31132 0x2742006c0410152 0x14043c088f3028a) (w 0x1ac371824109e6 0xa1c54080c1014e 0x1f44df403d8556 0x5d45278b891aa2))))) (q (q (q (q (w 0x88c091404583b6 0x1ae0ab89bf1596 0x11a406581770f65 0x33a4035839f152a) (w 0x114155816502ae 0x1f60b387aa80d7 0x62a055c2ab1fd2 0x2ac5c686eb1352)) (q (w 0x19ea035c04500d6 0x1e041cd80550126 0x294c23580d70dae 0xe7c54a86e314a2) (w 0x2e342ff82eb0086 0x1f1441d8903121e 0xaac11f804500d6 0x4dc78a89be808b))) (q (q (w 0x38c035c1db02ea 0x24e1558457073e 0x243c5c68427073d 0xf402282410126) (w 0xf6155823f050e 0x15407480e1015d 0x1b3436b82e905c2 0x1b8c120883b0fd2)) (q (w 0xa1c54080c1014e 0xaac11f855f0b26 0x9c04580ae808b 0x356c739805503da) (w 0x110437186cd0dae 0x1140b580278d0e 0x157c2c982ab007a 0x104054823f002a)))) (q (q (q (w 0x81c051403d801a 0x319c37186cd1ab6 0x11649b82eb047e 0x4dc5728dbd0e65) (w 0x11453881db02ea 0xe4439e40458012 0x38436b878100aa 0xc2c17086e301d2)) (q (w 0x37ea02ac2e9047e 0x247f687a91e56 0xf448680450fea 0x3602080a9001a) (w 0x3f409d81a317ed 0x3434e81b10252 0x42ac43e400d8082 0x1edc48482410bfe))) (q (q (w 0x6940ad812f111a 0x34020828703ba 0x14d4545403d9116 0x147c0148690808b) (w 0xa600686431916 0x3e4c3278bed202d 0x3344260901b089e 0xa40b5888d1b1a)) (q (w 0x21cc533803d0fb6 0x3402082871116 0x1ee469e88968053 0x3cfc45181a9114a) (w 0x240406d80848117 0x320c54a40198032 0x10e0ee80190086 0x10c49b81090f9d)))))) (q (q (q (q (q (w 0x3cfc48482410116 0x7740d2815b025e 0x7fc4c74043850e 0x3ca46c0845d1516) (w 0x21632b82870f72 0x39cc06d80451d01 0x21454086e30d9a 0x90433c81df0e86)) (q (w 0x190c64580c10a3e 0x377a022c51b050e 0x3cfc3dc8f2912ba 0x1b2412088970392) (w 0xa1c3ee88a50072 0x2141558026810b 0x157c2c9804502d6 0xa4021823f002a))) (q (q (w 0x152013c041001a 0x90433c82650e86 0x322c060851f1c4a 0x164c14386570c86) (w 0x632022c84d0abe 0x1b5c4d987771836 0xba418586e30dca 0x228c02187f5008a)) (q (w 0x1040068029004e 0xcdc1204055802a 0x23fc06683d307b2 0x24dc02a8a710392) (w 0x9c45187f5008a 0xa1c014823f0086 0x9e0068041002a 0xf43ed81cd0f1d)))) (q (q (q (w 0x22a014c02710e6 0xf60d2815b1212 0x225a01dc66b0075 0x1f7445286c9005e) (w 0x4414388a3007a 0x17fc5568172807b 0x661438f3f0032 0x23fc39d83430bdd)) (q (w 0x5c0f9854511ba 0x1d9446180bf0032 0x1b3438b86d90eaa 0x3b473986d30d9e) (w 0xa1c0ad8f3f1212 0x7343d540178b26 0x2d9c3f340198fee 0xaac1488aac8087))) (q (q (w 0x72427a80190086 0xf400b816b1436 0x1c00880290076 0x10400680270362) (w 0x2972006c0150abe 0x3e3c2ff82eb0afe 0x1a0c2da88cb0b7a 0x2a3c4488877118e)) (q (w 0x34190831d0016 0xa3a005c00f002a 0xdac1e8400d93a6 0x184487401196ee) (w 0x66031810e802f 0x357a013c1291a91 0xaa4051830b040e 0x6e78d801a8053))))) (q (q (q (q (w 0x20b4227847d0865 0x21fc2c4801b0666 0x2faa00dc873111a 0x6c01dc241027e) (w 0x21fc446887d10f2 0x2c0178009050e 0x66c024401b802a 0x226445288971126)) (q (w 0x247e9403d9002 0x11f401b82408083 0x23c3e180c3089e 0xa1c40588f3119e) (w 0x10e2638c8c806f 0x90437185910e4d 0x23c08186d70f8a 0xdc021880d00be))) (q (q (w 0x24143803d0082 0x2c00a8589005e 0x224a01bc01b047e 0x229401c88970076) (w 0x1f201cc2871132 0x113c23e87d10552 0x272a01dc90f0186 0x514035875b02d6)) (q (w 0xec12081a1002e 0x6c11f82871202 0x2401780370072 0x1cd200bc0150016) (w 0x11f429284e104e6 0xac06183bd089e 0xee70d8e1c8057 0x443b881db0752)))) (q (q (q (w 0x4242d287c316ee 0x291c01582410342 0xa1c64680430982 0xae17580230b12) (w 0x1f1201ec47d0185 0xbac11f803d0052 0x68403c81448053 0xac47980290482)) (q (w 0x6c01b8039002e 0xbc0048015050e 0xec34e40178016 0xdac7bb83a917ee) (w 0x16945bb80110ee2 0x6c400381a10046 0x542c48009002e 0xaec3b840118016))) (q (q (w 0x5e78d855b1f16 0x162478d82970021 0x2e00780150016 0x2a62008c00514d1) (w 0x36406880cb1556 0x18ca00ac1b10016 0x409c3e5818702c6 0x1fc200dc2870482)) (q (w 0x1e5a014c7a5039a 0x734623402b8b9e 0x2c678402b8056 0x13bc3468118806f) (w 0x3a8a01cc64509ce 0x14517403b8016 0x2c6d240418016 0x102c7c28440808b))))))))) (q (q (q (q (q (q (q (w 0x2fd4024cb490b9e 0xaac00580230c8a 0xe54037808880ab 0x1484662821506b6) (w 0x2d044bf804b0c02 0x1b343c0894b1352 0x1b8c37386eb0dda 0x157c11f804d061e)) (q (w 0xec0228ead0556 0x19ca02fc00b006e 0x28442bb82ff081e 0x3f8c10384c10cc6) (w 0x1b344a589a912fe 0x34ac37186e70dd6 0x8c02a86450136 0xaac756805f0482))) (q (q (w 0x2c2a68037050e 0x114020803b047e 0x1a7202fc00b1d56 0xcc418811302ea) (w 0x3442e7809f1532 0x6c4003818901b2 0x2c143804100be 0x90407681fe800f)) (q (w 0x24243ea844f1ffa 0x17ac14381dd17f2 0x9042e780468067 0xa1c0e480551692) (w 0x2c15580330bd6 0xaac005804880ab 0x1f2c06d807e8093 0x11c39b85cf05ca)))) (q (q (q (w 0x325c120809b065e 0x191427384ef0072 0xaac01980550092 0x10400585eb050e) (w 0x3aac01b803b000e 0xa2c09640398016 0xaac0198a1b0902 0x6c42f58eab0cf2)) (q (w 0xec00380410072 0x1e00e80370016 0x186c6ad82a11c2d 0x15342bb8771040e) (w 0x3484b40338b12 0x3643f87b701b6 0x3c643698eb10f85 0x12ac120800d0066))) (q (q (w 0x1a043918dd50b92 0x113c1b282a10576 0x186c70d8b551c2e 0x15d4103833b0ee2) (w 0x2c143854d0aee 0x7400385891e36 0x5c58e400d808a 0x3c6c2c483db0836)) (q (w 0x1c143800d008a 0x360ee8168800f 0x199a00bc8050121 0x15da00ac0150556) (w 0x356c1038eab03d6 0x1b8c37386cd1296 0x2c2a6804518ce 0xcc1558eaa8067))))) (q (q (q (q (w 0x2c00383870016 0xe1a019c03b006e 0x315a01cc00b000e 0x5406886cf0266) (w 0x3f401c82eb145e 0x2c01981b10132 0xec41c04015800a 0x127424d80570b2e)) (q (w 0x2fc41e583d30e0e 0x113c22f8465072e 0x131c42182f30cc2 0x1a407c844d1ffa) (w 0x13040b8404785d6 0x27242908ffd0bfa 0x26a40238ea900e2 0x1bac36b89b30eee))) (q (q (w 0xaac5c686e30dca 0xbac1438ead1d56 0x1260c88632808f 0x10a41e583b30de5) (w 0x4ac66283d306b6 0x17f436b89a91682 0x134426a8ffd0aaa 0x1bac37684c10cb2)) (q (w 0x30ac03889c90dc6 0x3aac02682ab171a 0x10402382411d5a 0xdc01d803905d6) (w 0x542af800b050e 0x4a434e4015808a 0x2a6404f820f1062 0x28bc2e780d101b2)))) (q (q (q (w 0x2c00a81b10312 0x1e9200ac005008a 0x89c2e787f1038e 0x1c03381dd0172) (w 0x3ff401b82eb0bd6 0x1ddc353800b0ed6 0x89c2e7803e808f 0x17ac003815b0172)) (q (w 0x2c7fe803b002a 0x1243df403f8eee 0xfc00d85cf0176 0x26cc4a580470482) (w 0x1b9c36686d713be 0xaac5c686e30dca 0x1dac01b80391d56 0xa1c019803b0082))) (q (q (w 0x6e00a80450016 0x1f2a014c02b0051 0x13a015c7a503a6 0xa40ad802b0b9e) (w 0x2c00a85eb19e2 0xf475340158036 0x542a6808f0342 0x28bc0038387008a)) (q (w 0x14c0058ea319e2 0x3ab475180431ffa 0x1c005838719e2 0x6200dc015008a) (w 0x35bc0d0820f19ba 0x10c7fe876b0a9a 0xe1c6788ead1d46 0x3c6c003800b0036)))))) (q (q (q (q (q (w 0x4ea00cc045002a 0x3ab4063836d0252 0x6c40c485cf19e2 0x30a00cc00b0032) (w 0x6e2a681a108ea 0x10b4202835709a5 0x1a7c215865d023a 0x1b9437389df0eee)) (q (w 0x6c41758c690dc6 0x90475382a901b6 0x11d424482650b7a 0x1d8407d838d089e) (w 0xce4061809b16ee 0x3a8c00d8acd07fa 0x646e8838719e2 0x11400a86291e36))) (q (q (w 0x1e143800b000e 0x54a005c1db02c1 0x42c5b7820d01d6 0x1c68a4015833a) (w 0xa650380148033 0x364c094814f184d 0x5845fb402b83ba 0xde0b08a1a8067)) (q (w 0x1c49f81b10065 0xe650d85068067 0x1c3fe80ff003d 0x1bb4634881a8077) (w 0x331451787350012 0x20341e3803b06a6 0x20043ff881902b6 0x3240028787100e)))) (q (q (q (w 0xf618788008077 0x147439f81fd0b0d 0x2944266846b08a2 0x1b7c1cf84cb0c5e) (w 0x206c008880b05d6 0x28bc2e78009005e 0x200440787ff1032 0x914002855f100e)) (q (w 0x1b9437387771296 0xec85487af007a 0x4600280c91002 0xbc40d89b11015) (w 0x20641228a2f0012 0x1400887d31002 0x140588978800b 0x212a002c0050756))) (q (q (w 0xbac1ec81470196 0x423426283532122 0x24017892d2076 0x40e400c8023001e) (w 0x467e28da50ef6 0x17f484689db06a5 0x362481d802f125a 0x6400780090046)) (q (w 0x447e28da500a2 0x31a2008c117000a 0xbc84684c500f6 0x40e400780092076) (w 0xee7e28da50ef6 0x51c05a80cb04ad 0xd4484683cd01e6 0x19a401782eb0d0a))))) (q (q (q (q (w 0x19408680092076 0x11d46d2877b0032 0xf67e2803b000a 0x18f42da85d501e9) (w 0x113c15083770982 0x2e9410d82251612 0x42341f683d91ff2 0x152c81d802f05d6)) (q (w 0x1d74007800901aa 0xf41a98da50ef6 0x3f1401d8011000a 0x1bfc71e4011945a) (w 0x111442b403b8dea 0xec08f403d800e 0x1401dc589000e 0x25400b40118022))) (q (q (w 0x440d8897902fe 0x25c81c4005800a 0x43a008ca471f8a 0x9ec6e682050102) (w 0x170c0728683150a 0x2b8a00bc0050c86 0x72c81c903b00e6 0xa452683530ef6)) (q (w 0x20f201fc01901ee 0x4dc0a58ae50006 0x3dc0bb81db11ca 0xe00c803f0022) (w 0x1d7417585ff108d 0x3f143bd81cb2076 0xe00180190052 0x3f1481c84c5012d)))) (q (q (q (w 0x642a580170006 0x33aa001cda5000a 0x184a008c0071836 0x4040b284371c7a) (w 0x1459c8ac7184e 0x4941604017841a 0x10dc0a48001007f 0x184c08580151cda)) (q (w 0x4410680170a9a 0x3cf2000c003000a 0x391c17584c71332 0x21c43218cea8023) (w 0x218401183c70022 0x2154431885d0f1a 0x10dc0094011800e 0x2ce45638c270202))) (q (q (w 0x10e10680050083 0x44421b803f0291 0x42c00a8e6d00ee 0x10c2a6857d0c26) (w 0xf40008011041a 0x33aa000c003000a 0x3f12001c007005e 0x334481d4011807a)) (q (w 0x1d417482b308ba 0x1dec571875d06a6 0xac0e480291b4a 0x4400280010006) (w 0x42c29b81108053 0x3a8c012852b00ee 0x138c4448be3070e 0x8c106801700b6))))))) (q (q (q (q (q (q (w 0x1400180010052 0x5c0e540258022 0xe00180251d56 0x2b200bc4370581) (w 0x14012c0070056 0x34c79f40298002 0x2e846b983d307b2 0x190c4388e47099e)) (q (w 0x218467587d90046 0x440038855011a 0xf647188352805f 0xca45d08d73046e) (w 0x39481d85ff099e 0x36943bd908d15c6 0x834020403f8a96 0xbc0cc8011007e))) (q (q (w 0x1060018029000a 0x42c73681df002d 0x10432a8be30faa 0x664017803f0046) (w 0x4400280030002 0x40439940178052 0x4341068417158e 0x72c47f82e90282)) (q (w 0x1fd4445886f1d56 0x1c0088029002e 0x60018001000a 0x24fc0a7814b004d) (w 0xe0d88005000e 0xdc00840178d3a 0x24fc0d880050006 0x4c2000c0070002)))) (q (q (q (w 0x42c00a817702a2 0x401d8019084a 0x20c56d4003800a 0x40ec00582eb0006) (w 0x36940048c1b098a 0x40e4008877b0032 0x1400680330076 0xec00c40038002)) (q (w 0x233c04e82c88017 0x306c52388df1f0a 0x224c2058da50012 0x3c2006c87911a2) (w 0x17442e780091836 0xf0411b800d1b4a 0x2b3c043803301ee 0x4001800b0572))) (q (q (w 0x2b3c0439039000a 0x14000800b0572 0x540508012801b 0x2e00080050016) (w 0x133c0a080590699 0x2460d903b211a 0x1dec6d282e90b26 0x14001801115c6)) (q (w 0xc01c800b06a6 0x6000803b001a 0x292001c00f19e1 0x3c67540098002) (w 0x1daa005c0070002 0x1c2006c0050002 0xe1c75180f71d52 0x7c1508ffd1d5a))))) (q (q (q (q (w 0x741818445001e 0x1400580090002 0xf40044011801a 0x1401280108027) (w 0x28a422e8aa8802b 0xd3c75383531296 0x41c07b810b0dce 0xa8400f80df0616)) (q (w 0x3c6e8876b0606 0x540b580130022 0x2c0048001003a 0x4e00b8011800a) (w 0x4449f80050056 0x37b450d4015800e 0x24fc00280130006 0x5400080070022))) (q (q (w 0xe943b880088007 0xc000800f001a 0x370c56140018016 0x1c42d831b0642) (w 0xd2c000c0011152 0x1612680008007 0x2003c2f90001 0x88400040098ca2)) (q (w 0x360b780008017 0x2007c16d0001 0xb64000401182ba 0x560ac80008027) (w 0x200bc6470001 0xb6c000401985c6 0x7e3298000803b 0x2012c2d30001)))) (q (q (q (w 0xb5c0004027843e 0xae09080008053 0x2017c1270001 0x36b40004033826a) (w 0xe66e48000806f 0x201dc5730001 0x2d2c000403d9cf2 0x1066888000807f)) (q (w 0x2021cb0b0001 0xc40004045829a 0xc602082048003 0xda023c01f0045) (w 0x152c001800914fa 0x802004c02b008e 0x369201bc011002a 0x7c01840098012))) (q (q (w 0x11e05883aa8063 0x36007800d1a91 0x15b2003c0070e01 0x552007c0170082) (w 0x9c0048043147e 0x168a020c00b0a9a 0x89c36f403d807a 0x1b943bb8ffd070e)) (q (w 0x1b2024ccf10d0e 0xafc4fb828503d2 0x13605e815b0c42 0xe62027c00b070d) (w 0xef47568ffd098e 0x13c00585ff129e 0x2c540268cf10556 0x168c013802500ba)))))) (q (q (q (q (q (w 0x8c00f8a3f0086 0x2c004854d007a 0x13e0058cea809b 0x2c027804d1d55) (w 0x13e1098048809b 0x8c00f804d19e2 0x33ac755800b007a 0x64c756404d8016)) (q (w 0xaac12f876d1352 0x1b4062405199e2 0x33c44a783cd07fa 0x188479f8fd30bfe) (w 0x144675405382b6 0x33aa028c24100a6 0x3aac0288cf1009e 0x2c5402690150afe))) (q (q (w 0x8c00f805d004a 0x9c004803d0b46 0x3ff2012c00b0a9a 0xaac4a3875b1dfa) (w 0xe1c2ff8cf119d6 0x28fc1208eab046e 0x168c00280410086 0x9401480090a9a)) (q (w 0x602002c00b005e 0x2c0028025808e 0x5c0078018800b 0x1e0038234801f) (w 0xb94003804919d5 0x6400e801f1d56 0x1e0018005001e 0x196c22f85950041)))) (q (q (q (w 0x26a43b4804b0bca 0x131c2ff87810eee 0xe1c37186e50dd6 0xaac1878ead1ffa) (w 0x33c200bcef7153e 0x3cfc48d828d15be 0x400a00cc15b015a 0x3c5178019002e)) (q (w 0x1c0028031046e 0x13c75540078006 0x1c00bccf119d6 0x140018031001e) (w 0xe0158003004a 0x1600180130045 0x246dd800d0005 0x36ec6a44007800a))) (q (q (w 0xbc00b80150022 0xc0048033000e 0x11c4bc4003800a 0x362a001c02b0006) (w 0xec01f8035020a 0x9c2a685771b86 0x24001820d0016 0xac00480031456)) (q (w 0x163b880088007 0x1e13b82711c2d 0x3ab456d802d0655 0x33c41b78979148e) (w 0x7409980370036 0x386c061844f000e 0xe453c820f000a 0xcc011854d003e))))) (q (w 0xc017802b0b12 0x400440038012 0x60158003008a 0x445480330a65) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h87 h88 h95 h103 h120 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u88 (R u87 Z1212 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1215 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1217 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1218 87) 88) 120)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3966 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z903 82),Z2117,Z2968⟩,⟨⟨(R Z379 u24 24),Z4057,(R Z379 u24 24),(R Z379 u24 24)⟩,(R u82 Z1332 82),Z2262,Z3323⟩,⟨⟨Z550,Z4132,Z550,Z550⟩,(R (R Z1547 u86 86) u96 96),Z2375,Z3651⟩,⟨Z694,Z1875,Z2655,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u87 Z1064 87),(R u98 Z2161 98),Z3012⟩,⟨⟨(R u65 Z446 65),(R Z4076 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1394,(R (R Z2302 u47 47) u61 61),Z3437⟩,⟨⟨Z607,Z4151,Z607,Z607⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2458 u47 47) u64 64),Z3739⟩,⟨Z757,(R u98 Z1936 98),(R u55 Z2716 55),(R Z3911 u72 72)⟩⟩,⟨⟨⟨Z176,Z4005,Z176,Z176⟩,Z1251,Z2214,(R u127 Z3151 127)⟩,⟨⟨Z498,Z4097,Z498,Z498⟩,(R (R Z1446 u84 84) u96 96),Z2329,Z3505⟩,⟨Z628,Z1763,(R Z2487 u128 128),Z3799⟩,⟨Z785,Z2015,(R Z2776 u56 56),Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1286,Z2236,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z528,Z4114,Z528,Z528⟩,(R Z1497 u95 95),Z2355,Z3613⟩,⟨Z654,Z1824,(R u55 Z2595 55),Z3849⟩,⟨Z816,Z2088,Z2922,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u23 23),(R u34 Z2131 34),Z2990⟩,⟨⟨(R u1 Z415 1),Z4062,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1362 u31 31),Z2268,Z3333⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2379,Z3670⟩,⟨Z712,(R Z1900 u103 103),(R u120 Z2678 120),(R Z3898 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),(R (R Z2191 u47 47) u59 59),Z3071⟩,⟨⟨(R u65 Z452 65),(R Z4080 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1400,Z2309,Z3456⟩,⟨⟨Z613,Z4156,Z613,Z613⟩,(R u98 Z1731 98),Z2463,Z3756⟩,⟨(R Z773 u95 95),(R u98 Z1944 98),Z2735,(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4011,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1264,(R Z2220 u123 123),(R u127 Z3161 127)⟩,⟨⟨(R Z510 u66 66),Z4101,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1470 u31 31) u61 61),Z2333,Z3559⟩,⟨Z637,Z1781,Z2537,Z3817⟩,⟨Z789,Z2026,(R u120 Z2793 120),Z3934⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,(R u18 Z1302 18),Z2242,Z3223⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,Z1503,Z2359,Z3617⟩,⟨Z659,(R u98 Z1829 98),(R u55 Z2606 55),Z3860⟩,⟨(R (R Z829 u72 72) u96 96),Z2094,(R (R Z2938 u59 59) u61 61),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3974,(R u65 Z30 65),(R u65 Z30 65)⟩,Z963,(R u98 Z2145 98),Z2995⟩,⟨⟨(R u1 Z423 1),(R Z4066 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),Z2273,Z3385⟩,⟨⟨Z560,Z4141,Z560,Z560⟩,Z1659,(R u127 Z2418 127),Z3716⟩,⟨Z720,(R u34 Z1911 34),(R Z2697 u84 84),(R (R Z3903 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3994 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1095 18),Z2197,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,Z1412,Z2317,Z3463⟩,⟨⟨Z617,Z4161,Z617,Z617⟩,(R u98 Z1737 98),Z2470,Z3762⟩,⟨Z777,(R u55 Z1961 55),(R Z2747 u119 119),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4015,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1271,Z2224,(R u127 Z3165 127)⟩,⟨⟨Z516,(R Z4105 u103 103),Z516,Z516⟩,Z1481,Z2341,Z3575⟩,⟨Z645,(R Z1795 u103 103),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z793,(R (R Z2059 u72 72) u103 103),(R u63 (R u55 Z2823 55) 63),Z3939⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4049,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1316 82),Z2253,(R Z3227 u128 128)⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,Z1509,Z2364,Z3632⟩,⟨Z665,(R u98 Z1839 98),Z2630,Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,Z2957,Z3956⟩⟩⟩,⟨⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R u18 Z986 18),(R u98 Z2154 98),Z3003⟩,⟨⟨(R u65 Z437 65),(R Z4070 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1389 u95 95) u123 123),Z2285,Z3418⟩,⟨⟨Z571,Z4147,Z571,Z571⟩,(R u34 (R u1 Z1669 1) 34),(R Z2430 u103 103),Z3724⟩,⟨Z724,(R u34 Z1918 34),(R u55 Z2704 55),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3998,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1236,Z2203,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z486,Z4091,Z486,Z486⟩,Z1430,Z2325,Z3491⟩,⟨Z624,(R u98 (R Z1745 u66 66) 98),(R Z2482 u128 128),Z3771⟩,⟨Z781,(R u55 (R u7 Z1974 7) 55),Z2751,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1280,Z2230,Z3196⟩,⟨⟨Z521,(R Z4109 u103 103),Z521,Z521⟩,Z1493,Z2345,Z3591⟩,⟨Z650,(R u34 Z1810 34),(R u98 (R u82 Z2583 82) 98),Z3840⟩,⟨Z797,Z2076,(R u120 (R u88 Z2901 88) 120),Z3944⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4053 u103 103),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1325 82),Z2257,Z3317⟩,⟨⟨Z545,Z4127,Z545,Z545⟩,Z1532,Z2369,Z3639⟩,⟨Z669,Z1854,(R Z2643 u119 119),Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),Z2112,(R Z2962 u123 123),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3967,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u34 Z2122 34),Z2977⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,(R u82 Z1334 82),Z2265,Z3325⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,(R (R Z1548 u86 86) u96 96),Z2376,Z3654⟩,⟨Z695,Z1886,Z2656,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u87 Z1065 87),Z2166,Z3015⟩,⟨⟨(R u65 Z447 65),(R Z4077 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1395,Z2303,Z3439⟩,⟨⟨Z609,Z4152,Z609,Z609⟩,(R u34 Z1719 34),(R (R Z2459 u47 47) u64 64),Z3741⟩,⟨Z763,(R u98 Z1937 98),(R Z2725 u61 61),(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z4006,(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,Z1254,(R Z2217 u123 123),(R u127 Z3152 127)⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,Z1447,Z2330,Z3521⟩,⟨Z630,Z1764,Z2488,Z3801⟩,⟨Z786,Z2016,(R u120 Z2781 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4041,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1287,Z2239,Z3209⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,(R Z1499 u95 95),Z2356,Z3614⟩,⟨Z656,(R u98 Z1826 98),Z2598,Z3854⟩,⟨(R (R Z824 u72 72) u96 96),Z2089,(R (R Z2933 u59 59) u61 61),(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3971,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 Z960 87),(R u34 Z2132 34),Z2991⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3337⟩,⟨⟨Z557,Z4138,Z557,Z557⟩,(R (R Z1629 u31 31) u64 64),Z2380,Z3697⟩,⟨Z713,(R Z1901 u103 103),(R u120 Z2679 120),(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1082 18),(R (R Z2193 u47 47) u59 59),Z3087⟩,⟨⟨Z455,Z4081,Z455,Z455⟩,Z1401,Z2311,Z3458⟩,⟨⟨Z614,Z4157,Z614,Z614⟩,(R u98 Z1732 98),Z2465,Z3758⟩,⟨(R (R Z774 u71 71) u95 95),(R u98 Z1948 98),Z2736,(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4012,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1265,(R Z2221 u123 123),(R u127 Z3162 127)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,(R (R Z1471 u31 31) u61 61),Z2335,Z3564⟩,⟨Z638,Z1782,Z2538,Z3818⟩,⟨Z790,Z2029,(R Z2804 u86 86),Z3935⟩⟩,⟨⟨⟨Z262,Z4045,Z262,Z262⟩,(R u18 Z1303 18),Z2243,(R Z3224 u128 128)⟩,⟨⟨Z533,Z4119,Z533,Z533⟩,Z1504,Z2361,Z3618⟩,⟨Z660,(R u98 Z1836 98),(R u55 Z2613 55),Z3861⟩,⟨Z830,Z2096,Z2944,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z967 u84 84),(R u98 Z2148 98),Z2997⟩,⟨⟨(R u1 Z424 1),(R (R Z4067 u96 96) u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,Z2275,Z3395⟩,⟨⟨Z562,Z4142,Z562,Z562⟩,(R u34 (R u1 Z1663 1) 34),(R u127 Z2420 127),Z3718⟩,⟨Z721,(R u34 Z1912 34),Z2700,(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3995,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 (R u87 Z1156 87) 88),Z2198,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,Z1413,Z2320,Z3465⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,(R u98 Z1739 98),Z2472,Z3763⟩,⟨Z778,(R u55 Z1964 55),(R Z2748 u119 119),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4016,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1273,Z2226,(R u127 Z3166 127)⟩,⟨⟨Z518,(R Z4106 u103 103),Z518,Z518⟩,Z1482,Z2342,Z3578⟩,⟨Z646,Z1799,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨Z794,Z2064,(R (R u55 (R Z2829 u23 23) 55) u56 56),Z3940⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4050 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u82 Z1319 82),Z2254,(R Z3229 u128 128)⟩,⟨⟨Z542,Z4124,Z542,Z542⟩,Z1510,Z2365,Z3633⟩,⟨Z666,(R u98 Z1840 98),Z2636,Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),Z2106,(R Z2959 u123 123),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,(R u98 Z2157 98),Z3004⟩,⟨⟨(R u65 Z440 65),(R Z4072 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3424⟩,⟨⟨Z588,Z4148,Z588,Z588⟩,(R u98 (R u65 Z1689 65) 98),Z2435,Z3733⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1922 34),Z2706,(R Z3908 u72 72)⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z1242,Z2205,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,Z1436,Z2326,Z3495⟩,⟨Z625,Z1746,(R Z2484 u128 128),Z3773⟩,⟨Z782,(R u55 (R u7 Z1977 7) 55),(R Z2752 u119 119),Z3926⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4037,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1282,Z2231,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z522,(R Z4111 u103 103),Z522,Z522⟩,(R Z1494 u95 95),Z2348,Z3593⟩,⟨Z651,(R u34 Z1811 34),(R u98 (R u82 Z2586 82) 98),Z3841⟩,⟨Z804,Z2080,(R u120 (R u88 Z2904 88) 120),Z3945⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1328 82),Z2258,Z3318⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,Z1533,Z2370,Z3641⟩,⟨Z670,Z1860,(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨(R u82 (R u65 Z866 65) 82),Z2114,(R Z2964 u123 123),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3968,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R u34 Z2125 34),Z2978⟩,⟨⟨(R u1 Z408 1),Z4059,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1337,Z2266,Z3327⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,(R (R Z1550 u86 86) u96 96),Z2377,Z3656⟩,⟨Z700,Z1898,Z2667,(R Z3896 u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3987 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1069,Z2170,Z3016⟩,⟨⟨(R u65 Z449 65),(R Z4078 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1397,Z2306,Z3445⟩,⟨⟨Z610,Z4153,Z610,Z610⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2460 u47 47) u64 64),Z3742⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1942 98),Z2731,(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z4007,(R (R (R Z193 u66 66) u72 72) u84 84),(R (R (R Z193 u66 66) u72 72) u84 84)⟩,Z1256,Z2218,(R u127 Z3153 127)⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,Z1453,Z2331,Z3524⟩,⟨Z632,Z1769,Z2511,Z3813⟩,⟨Z787,Z2018,(R u120 Z2782 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1288,Z2240,Z3220⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,Z1500,Z2357,Z3615⟩,⟨Z657,(R u98 Z1827 98),(R u55 Z2600 55),Z3858⟩,⟨(R (R Z827 u72 72) u96 96),Z2091,(R (R Z2934 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3972,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z961 87),(R u34 Z2135 34),Z2992⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),Z2270,Z3339⟩,⟨⟨Z558,Z4139,Z558,Z558⟩,(R (R (R Z1630 u24 24) u31 31) u64 64),(R u127 Z2411 127),Z3703⟩,⟨Z718,Z1905,Z2681,(R Z3901 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),(R (R Z2195 u47 47) u59 59),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1404,Z2313,Z3460⟩,⟨⟨Z615,Z4159,Z615,Z615⟩,(R u98 Z1735 98),Z2466,Z3759⟩,⟨(R (R Z775 u71 71) u95 95),(R u98 Z1949 98),Z2744,Z3918⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4013,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1267,(R Z2222 u123 123),(R u127 Z3163 127)⟩,⟨⟨Z513,(R Z4103 u103 103),Z513,Z513⟩,(R (R Z1473 u31 31) u61 61),Z2337,Z3572⟩,⟨Z639,Z1792,Z2539,Z3823⟩,⟨Z791,(R u120 Z2051 120),(R u63 (R u55 Z2817 55) 63),Z3937⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z4047,(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,(R u18 Z1308 18),Z2250,(R Z3225 u128 128)⟩,⟨⟨Z536,Z4121,Z536,Z536⟩,Z1506,Z2362,Z3619⟩,⟨Z663,(R u98 Z1837 98),Z2623,Z3863⟩,⟨(R u18 (R u1 Z833 1) 18),Z2100,Z2946,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z974 18),(R u98 Z2151 98),Z2998⟩,⟨⟨(R u1 Z426 1),(R Z4068 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1370,Z2276,Z3412⟩,⟨⟨Z564,Z4143,Z564,Z564⟩,(R u34 (R u1 Z1666 1) 34),(R u127 Z2424 127),Z3719⟩,⟨Z722,(R u34 Z1916 34),(R u55 Z2701 55),(R Z3905 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2200,Z3111⟩,⟨⟨(R Z483 u2 2),Z4086,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1423,Z2323,Z3467⟩,⟨⟨Z621,Z4166,Z621,Z621⟩,(R u98 Z1740 98),Z2476,Z3764⟩,⟨Z779,(R u55 (R u7 Z1968 7) 55),(R Z2749 u119 119),Z3923⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1274,Z2228,Z3175⟩,⟨⟨Z519,(R Z4107 u103 103),Z519,Z519⟩,Z1490,Z2343,Z3579⟩,⟨Z647,(R u34 Z1800 34),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨Z795,Z2065,(R u120 Z2897 120),Z3941⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4051,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u82 Z1322 82),Z2255,(R u127 Z3255 127)⟩,⟨⟨Z543,Z4125,Z543,Z543⟩,Z1513,Z2367,Z3635⟩,⟨Z667,(R u98 Z1841 98),(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨(R u82 (R u65 Z859 65) 82),Z2109,(R Z2960 u123 123),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1046 u23 23),(R u98 Z2158 98),Z3007⟩,⟨⟨(R u65 Z441 65),(R Z4073 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3427⟩,⟨⟨Z590,Z4149,Z590,Z590⟩,(R u98 (R u65 Z1692 65) 98),Z2446,Z3735⟩,⟨Z751,(R u34 Z1924 34),Z2710,(R Z3909 u72 72)⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,Z1247,Z2207,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z491,Z4093,Z491,Z491⟩,(R (R Z1441 u84 84) u96 96),Z2327,Z3496⟩,⟨Z626,Z1751,(R Z2485 u128 128),Z3774⟩,⟨Z783,Z2011,Z2753,Z3927⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4038 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1283,Z2233,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z524,(R Z4112 u103 103),Z524,Z524⟩,(R Z1495 u95 95),Z2349,Z3595⟩,⟨Z652,(R u34 Z1812 34),(R u98 (R u82 Z2587 82) 98),Z3847⟩,⟨Z807,Z2083,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4055,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1329 82),Z2259,Z3319⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,Z1536,Z2371,Z3642⟩,⟨Z671,Z1866,(R (R Z2646 u119 119) u123 123),Z3878⟩,⟨(R u18 Z890 18),Z2115,Z2965,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3969 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u34 Z2128 34),Z2989⟩,⟨⟨(R u1 Z411 1),Z4060,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1341,Z2267,Z3328⟩,⟨⟨Z555,Z4135,Z555,Z555⟩,(R (R Z1552 u86 86) u96 96),Z2378,Z3661⟩,⟨Z701,(R Z1899 u103 103),(R Z2670 u56 56),(R Z3897 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3988 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1074 u86 86),Z2174,Z3017⟩,⟨⟨(R u65 Z450 65),(R Z4079 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1399,Z2307,Z3452⟩,⟨⟨Z612,Z4155,Z612,Z612⟩,(R u98 Z1730 98),Z2462,Z3745⟩,⟨(R Z772 u71 71),(R u98 Z1943 98),Z2733,(R Z3915 u72 72)⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,Z1262,(R Z2219 u123 123),(R u127 Z3154 127)⟩,⟨⟨(R Z507 u66 66),Z4100,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1469 u31 31) u61 61),Z2332,Z3525⟩,⟨Z634,Z1780,Z2525,Z3816⟩,⟨Z788,Z2020,Z2787,Z3933⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4043,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1297 18),Z2241,Z3221⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,Z1502,Z2358,Z3616⟩,⟨Z658,(R u98 Z1828 98),(R u55 Z2601 55),Z3859⟩,⟨(R (R Z828 u72 72) u96 96),Z2093,(R (R Z2935 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3973,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u87 Z962 87),(R u34 Z2137 34),Z2994⟩,⟨⟨(R u1 Z421 1),(R Z4065 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),Z2271,Z3341⟩,⟨⟨Z559,Z4140,Z559,Z559⟩,(R (R (R Z1631 u24 24) u31 31) u64 64),(R u127 Z2414 127),Z3706⟩,⟨Z719,(R u34 Z1910 34),(R u120 Z2690 120),(R Z3902 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3993 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,Z1407,Z2315,Z3462⟩,⟨⟨Z616,Z4160,Z616,Z616⟩,(R u98 Z1736 98),Z2468,Z3760⟩,⟨(R (R Z776 u71 71) u95 95),(R u98 Z1950 98),Z2745,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1268,Z2223,(R u127 Z3164 127)⟩,⟨⟨Z515,(R Z4104 u103 103),Z515,Z515⟩,Z1478,Z2339,Z3574⟩,⟨Z643,(R Z1794 u103 103),(R u34 (R u18 Z2551 18) 34),Z3824⟩,⟨Z792,(R u120 Z2054 120),(R u63 (R u55 Z2820 55) 63),Z3938⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u86 86),Z4048,(R (R (R Z299 u66 66) u72 72) u86 86),(R (R (R Z299 u66 66) u72 72) u86 86)⟩,Z1311,Z2252,(R Z3226 u128 128)⟩,⟨⟨Z539,Z4122,Z539,Z539⟩,Z1508,Z2363,Z3620⟩,⟨Z664,(R u98 Z1838 98),Z2624,Z3864⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z2948,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3978,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z985 18),(R u98 Z2152 98),Z3001⟩,⟨⟨(R u65 Z434 65),(R Z4069 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1381,Z2283,Z3413⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R u34 (R u1 Z1668 1) 34),(R u127 Z2427 127),Z3722⟩,⟨Z723,(R u34 Z1917 34),(R u55 Z2703 55),(R (R Z3906 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3997,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2201,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4090,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1424,Z2324,Z3488⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,(R u98 Z1742 98),Z2479,Z3765⟩,⟨Z780,(R u55 Z1970 55),(R Z2750 u119 119),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4035 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1277,Z2229,Z3177⟩,⟨⟨Z520,(R Z4108 u103 103),Z520,Z520⟩,Z1491,Z2344,Z3589⟩,⟨Z648,(R u34 Z1803 34),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨Z796,Z2070,(R u120 (R u88 Z2898 88) 120),Z3942⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4052,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u82 Z1323 82),Z2256,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,Z1516,Z2368,Z3637⟩,⟨Z668,Z1852,(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R u82 (R u65 Z862 65) 82),Z2111,(R Z2961 u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u87 Z1063 87),(R u98 Z2160 98),Z3010⟩,⟨⟨(R u65 Z443 65),(R Z4074 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3434⟩,⟨⟨Z597,Z4150,Z597,Z597⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2456 u47 47) u64 64),Z3737⟩,⟨Z754,(R u98 Z1932 98),(R u55 Z2712 55),(R Z3910 u72 72)⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,Z1248,Z2211,(R Z3123 u128 128)⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,(R (R Z1445 u84 84) u96 96),Z2328,Z3498⟩,⟨Z627,Z1754,(R Z2486 u128 128),Z3794⟩,⟨Z784,Z2013,Z2773,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4039,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1285,Z2235,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z525,(R Z4113 u103 103),Z525,Z525⟩,(R Z1496 u95 95),Z2351,Z3596⟩,⟨Z653,(R u34 Z1813 34),Z2594,Z3848⟩,⟨Z810,Z2086,Z2912,Z3947⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),Z4056,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,(R u82 Z1331 82),Z2261,Z3321⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1545,Z2374,Z3644⟩,⟨Z678,Z1867,Z2647,Z3879⟩,⟨(R u18 (R Z900 u2 2) 18),Z2116,Z2966,Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
