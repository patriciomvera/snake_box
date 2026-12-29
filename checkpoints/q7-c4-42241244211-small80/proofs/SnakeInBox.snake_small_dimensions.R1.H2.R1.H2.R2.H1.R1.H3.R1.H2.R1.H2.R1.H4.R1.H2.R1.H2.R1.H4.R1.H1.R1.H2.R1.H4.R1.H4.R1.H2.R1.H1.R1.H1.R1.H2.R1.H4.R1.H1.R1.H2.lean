import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10603749406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322024707295297670) (lf 14832771277) (lf 16175145169)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 14832804051) (lf 14020088509751603462204)) (node (node (lf 7896026202252887867526) (lf 1876074) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719513) (lf 121510733439131) (lf 3506497)) (node (lf 990895282651824268) (lf 12953559225) (lf 1908965) (lf 3416479))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 53331750363153) (lf 68727597867123)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 119311441748119) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 16643981418) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 68725987057749) (lf 3359063)) (node (lf 53328528793617) (lf 12027736542807803314182) (lf 127008761233574) (lf 123154966773776))) (node (node (node (lf 106507) (lf 16241680498) (lf 106507) (lf 106507)) (lf 1941677) (lf 132505178546321) (lf 9150688575524852891828)) (node (node (lf 954862087519248530) (lf 16241279043) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796951) (lf 66526426882073) (lf 3522847)) (node (lf 120407194837147) (lf 35738222026781) (lf 123709890928797) (lf 3490145)) (node (lf 811043) (lf 5436416009) (lf 7315742819) (lf 117657945423896))) (node (node (node (lf 42333143965709) (lf 133052584837166) (lf 42333143965709) (lf 42333143965709)) (lf 16174669969) (lf 120410819158163) (lf 1121530463204868280)) (node (node (lf 87421443301511) (lf 126458467762266) (lf 87421443301511) (lf 87421443301511)) (lf 66524279136309) (lf 136903762026649) (lf 3408183)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 1585320401054597152) (lf 3506547)) (node (lf 1026919682631073954) (lf 14698520779) (lf 139104127393965) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 15369224222) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 14832738445) (lf 1666395641519816786)) (node (node (lf 114358941221000) (lf 119859250413626) (lf 114358941221000) (lf 114358941221000)) (lf 100617462112403) (lf 16443449557) (lf 16980353213)) (node (node (lf 48932092911641) (lf 16242221170) (lf 48932092911641) (lf 48932092911641)) (lf 136901614297241) (lf 14698569931) (lf 3195205)) (node (lf 10671571094) (lf 680003) (lf 7047274595) (lf 3383707))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 14027432081) (lf 112434528969722038816768052)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 12416622771) (lf 972895731106496662) (lf 3383707)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272302936090) (lf 68725987057693) (lf 3539287)) (node (lf 53328528777241) (lf 127008023060679) (lf 108807456308923179341512744) (lf 131951059927056))) (node (node (node (lf 614411) (lf 100067235512366) (lf 614411) (lf 614411)) (lf 385067) (lf 63227757764691) (lf 66528305946681)) (node (node (lf 47830836387863) (lf 123159664394326) (lf 47830836387863) (lf 47830836387863)) (lf 1396146124410372118) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 120407060603019) (lf 33539064438813) (lf 139103053717661) (lf 3260771)) (node (lf 1859747) (lf 14564270279) (lf 59930564976683) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 12953395345) (lf 133605092909203) (lf 2072795)) (node (node (lf 118207768879239) (lf 136354072559706) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136297) (lf 136903761928345) (lf 3211577)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 15101296848) (lf 3342709)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 925803) (lf 15369207836)))) (node (node (node (node (lf 73735) (lf 133051511095326) (lf 73735) (lf 73735)) (lf 15637749927) (lf 13960298694) (lf 16443662563)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 16443416725) (lf 3162371)) (node (node (lf 101715094462613) (lf 16913309820) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 1810525) (lf 3342661)) (node (lf 18144022470681) (lf 1679561) (lf 128108608643271) (lf 10939924496))) (node (node (node (lf 92919001325703) (lf 1876131) (lf 92919001325703) (lf 92919001325703)) (lf 3020251149) (lf 16175079633) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 136352327729216) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 1777753) (lf 3244315)) (node (lf 50029859659795) (lf 12685107355) (lf 139103322218715) (lf 3440987)) (node (lf 35736342700049) (lf 15503777927) (lf 136904835915977) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 117659421818926) (lf 10403029131) (lf 10403029131)) (lf 12953444525) (lf 63228026183699) (lf 1693419987324829752)) (node (node (lf 47832446984211) (lf 14362165334) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 123709622509769) (lf 3162407)) (node (lf 102815008776331) (lf 35738221912093) (lf 9298167940976811344028) (lf 3309929)) (node (lf 1417379) (lf 15638077641) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 918828892453707914) (lf 123157516910646) (lf 918828892453707914) (lf 918828892453707914)) (lf 864786797510852752) (lf 1089990970819895442) (lf 1794235)) (node (node (lf 118209782145171) (lf 15033253984) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 9150593986187843141784) (lf 3391803)) (node (lf 121506572230797) (lf 7084401006900703232156) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 127005875314855) (lf 6241787981) (lf 876591) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 1654982) (lf 16309313715)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 12617969311018801217558) (lf 3260675)) (node (node (lf 119309428007061) (lf 136354877866086) (lf 119309428007061) (lf 119309428007061)) (lf 7084382990303170461848) (lf 53332555816989) (lf 3293515)) (node (lf 18144022437905) (lf 1876173) (lf 127558852821190) (lf 105562780467216))) (node (node (node (lf 110512261243017) (lf 1335402) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 123709085556881) (lf 139104933028021)) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (lf 16443220149) (lf 66526963769431) (lf 3359007)) (node (lf 85232590957988797898440714) (lf 846779546229620890) (lf 139103053766861) (lf 3318163)) (node (lf 87045020344130017658339344) (lf 5436416071) (lf 9150666052579048063144) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 15369355310) (lf 13624369291) (lf 13624369291)) (lf 11745435793) (lf 120410953392339) (lf 136904835801273)) (node (node (lf 47832446984199) (lf 138552827412566) (lf 47832446984199) (lf 47832446984199)) (lf 101167352037526) (lf 119311441666201) (lf 3326251)) (node (lf 120409073868939) (lf 106115557187757) (lf 53332555800657) (lf 3285391)) (node (lf 1876137) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 95667980976156))) (node (node (node (lf 3154370577) (lf 12214681654) (lf 3154370577) (lf 3154370577)) (lf 32439284441139) (lf 7852433491) (lf 1711436585663037532)) (node (node (lf 118209782145159) (lf 138553498501216) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719541) (lf 1558296054712647706) (lf 3350935)) (node (lf 990878240020267148) (lf 175926223011896) (lf 860261) (lf 3187075)) (node (lf 127005875298439) (lf 14027432139) (lf 7584161873) (lf 95668115193886))))) (node (node (node (node (node (lf 1138823) (lf 117658348077086) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 15906513101) (lf 132506990739664)) (node (node (lf 9731940489) (lf 105565599039546) (lf 9731940489) (lf 9731940489)) (lf 92487031301390908245950482) (lf 16443416787) (lf 16980549853)) (node (node (lf 7896026205551489900678) (lf 16107044965) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136902151184567) (lf 14832853195) (lf 3522881)) (node (lf 1302559) (lf 12953551032) (lf 1941733) (lf 3441021))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 90068884478223274941366282) (lf 62128917192721) (lf 66528306159701)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 119311441649815) (lf 3449251)) (node (node (lf 972878684850667656) (lf 16912449642) (lf 972878684850667656) (lf 972878684850667656)) (lf 33539064487963) (lf 53332555767837) (lf 3408215)) (node (lf 53330676293663) (lf 14430052551) (lf 1908841) (lf 15369109520))) (node (node (node (lf 2885787659) (lf 16643981347) (lf 2885787659) (lf 2885787659)) (lf 12684992653) (lf 132506252353681) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 66526963769429) (lf 3244321)) (node (lf 102814874558611) (lf 68723839311931) (lf 139103322218701) (lf 3514795)) (node (lf 1368227) (lf 7047159881) (lf 7315742795) (lf 119856968712216))) (node (node (node (lf 86321394720907) (lf 136351119769646) (lf 86321394720907) (lf 86321394720907)) (lf 12953428113) (lf 133604958691475) (lf 136904768684216)) (node (node (lf 100615985504407) (lf 14630600794) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558569) (lf 136904298930377) (lf 3424567)) (node (lf 1286173) (lf 103916399599773) (lf 123709890961617) (lf 3539315)) (node (lf 1368103) (lf 13758980235) (lf 1135039063399366828) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 126454441230366) (lf 1335435) (lf 1335435)) (lf 7046766601) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 14564368533) (lf 139104664527069)) (node (node (lf 84628054252200188107210772) (lf 16643981413) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 120410684874907) (lf 3227973)) (node (lf 1302682) (lf 811075) (lf 7047274535) (lf 83572547584016))) (node (node (node (lf 40134926016521) (lf 14630469667) (lf 40134926016521) (lf 40134926016521)) (lf 837764100167843978) (lf 15101206729) (lf 112434676543674628493180980)) (node (node (lf 14161436819) (lf 12885770304) (lf 14161436819) (lf 14161436819)) (lf 12685058227) (lf 118761685926038) (lf 3244303)) (node (node (lf 50029859676187) (lf 136355683172466) (lf 50029859676187) (lf 50029859676187)) (lf 1414162721943142426) (lf 105181121531399715324264476) (lf 3293529)) (node (lf 35736342732817) (lf 118210990497927) (lf 136905372803303) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 102266258800686) (lf 2885902347) (lf 2885902347)) (lf 385063) (lf 63228026200147) (lf 1693419988130267224)) (node (node (lf 47832447000599) (lf 14362124374) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 123709622509781) (lf 3260709)) (node (lf 120409073885339) (lf 68723570860077) (lf 139103053652125) (lf 3309923)) (node (lf 434217) (lf 15638012103) (lf 7181459531) (lf 10201415704))) (node (node (node (lf 112710479126669) (lf 12214362166) (lf 112710479126669) (lf 112710479126669)) (lf 16174817449) (lf 1089990970954121427) (lf 2072763)) (node (node (lf 118209782161559) (lf 138553095848026) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 9150593986187843240136) (lf 3277113)) (node (lf 86322065875085) (lf 139101174472861) (lf 15101264080) (lf 3252619)) (node (lf 100617059377319) (lf 5436448843) (lf 925799) (lf 126454307012636)))) (node (node (node (node (lf 188423) (lf 136350046027806) (lf 188423) (lf 188423)) (lf 1515689) (lf 13960298694) (lf 16443662547)) (node (node (lf 5570224147) (lf 12483117114) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 101715094462601) (lf 15435907174) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184553) (lf 53332555817045) (lf 3162439)) (node (lf 18144022470673) (lf 1745097) (lf 128108608643239) (lf 95667175669776))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 15101206673) (lf 136905641320629)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 12416622741) (lf 53332287348821) (lf 3391773)) (node (lf 32437673615371) (lf 12550824107) (lf 123709890977949) (lf 3490139)) (node (lf 53328528744465) (lf 127008023044231) (lf 136904835915945) (lf 86871619387416))) (node (node (node (lf 11476770955) (lf 119858445107246) (lf 11476770955) (lf 11476770955)) (lf 11745468561) (lf 102157552558725185994768402) (lf 136905641238745)) (node (node (lf 30238650327047) (lf 131955757547606) (lf 30238650327047) (lf 30238650327047)) (lf 828762948696850582) (lf 136904298930391) (lf 3211559)) (node (lf 120407194820747) (lf 68723839311917) (lf 9298167940976811278492) (lf 3244397)) (node (lf 1482915) (lf 14027399305) (lf 68727060930667) (lf 138548666662936))) (node (node (node (lf 918828892453732493) (lf 12214640694) (lf 918828892453732493) (lf 918828892453732493)) (lf 1080959579624636560) (lf 1089990970954113170) (lf 138554707230906)) (node (node (lf 100615985488007) (lf 131956428636256) (lf 100615985488007) (lf 100615985488007)) (lf 66524816023593) (lf 9150593986187708924056) (lf 3440955)) (node (lf 121506572181645) (lf 9298023808194401697964) (lf 126459139874978) (lf 3449251)) (node (lf 100617059360903) (lf 7315529805) (lf 843823) (lf 136349911810076)))) (node (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 1712209) (lf 16309182643)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 8929061900174174208146) (lf 1540279456911474710) (lf 3285391)) (node (node (lf 828746454143238280) (lf 138553901154406) (lf 828746454143238280) (lf 828746454143238280)) (lf 9150449853405433594024) (lf 68725718605909) (lf 3342667)) (node (lf 35736342749209) (lf 1876181) (lf 127558852821158) (lf 9664225296))) (node (node (node (lf 900812294115631238) (lf 16107044899) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 132505178579089) (lf 136905641074869)) (node (node (lf 117110136316053) (lf 15435874371) (lf 117110136316053) (lf 117110136316053)) (lf 16443154581) (lf 53332287348761) (lf 3408159)) (node (lf 87421711769747) (lf 1548349) (lf 121510733389981) (lf 3375457)) (node (lf 319523) (lf 7047028807) (lf 8855486620552901755048) (lf 102264782405656))) (node (node (node (lf 13624500363) (lf 126455514972206) (lf 13624500363) (lf 13624500363)) (lf 16174669993) (lf 133605092925651) (lf 136905574121688)) (node (node (lf 87421443301523) (lf 123159932829786) (lf 87421443301523) (lf 87421443301523)) (lf 100617260679318) (lf 136903762043033) (lf 3162419)) (node (lf 8043618172539944263826) (lf 106115557187741) (lf 1585320401323098192) (lf 3359091)) (node (lf 1482925) (lf 1663051) (lf 139104396091597) (lf 100066027552796))) (node (node (node (lf 3154370571) (lf 131953610063926) (lf 3154370571) (lf 3154370571)) (lf 63225878454323) (lf 7852499029) (lf 1711436585663037500)) (node (node (lf 6715326495144419672198) (lf 15435874405) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 1558296054712582170) (lf 3375425)) (node (lf 990895282651873428) (lf 1441187618913452064) (lf 893029) (lf 3219847)) (node (lf 6715398561535624495238) (lf 14832738507) (lf 132507057856721) (lf 100066161770526))))) (node (node (node (node (node (lf 1204359) (lf 119857371365406) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 14027432077) (lf 1990771)) (node (node (lf 14026940557) (lf 12482797626) (lf 14026940557) (lf 14026940557)) (lf 92487031319405306755432466) (lf 14295916693) (lf 16980484317)) (node (node (lf 7896026205551422750854) (lf 16108003440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 121510733373595) (lf 3547567)) (node (lf 1288047087694594070) (lf 581699) (lf 2007269) (lf 3506557))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 15101206733) (lf 68727329415253)) (node (node (lf 14161207443) (lf 12885729344) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 118211661586583) (lf 3514795)) (node (node (lf 972878684850651272) (lf 133057014022256) (lf 972878684850651272) (lf 972878684850651272)) (lf 1414163272303001642) (lf 68725987057741) (lf 3424599)) (node (lf 18143888220177) (lf 15503794375) (lf 66527500754985) (lf 126453501706256))) (node (node (node (lf 221195) (lf 16644333688) (lf 221195) (lf 221195)) (lf 1433647) (lf 8855446076609772716176) (lf 9298276040562678857908)) (node (node (lf 17044108140563) (lf 16912449603) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828630) (lf 66526963769417) (lf 3178789)) (node (lf 120407060603027) (lf 33539064504349) (lf 123709890863261) (lf 3539297)) (node (lf 1400995) (lf 99135754527527676485877768) (lf 7315742763) (lf 123155503644696))) (node (node (node (lf 112709673787531) (lf 138550143057966) (lf 112709673787531) (lf 112709673787531)) (lf 16174817453) (lf 133605361377491) (lf 1121530463204868280)) (node (node (lf 118208171548823) (lf 131956025983066) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558553) (lf 123709622395033) (lf 3506487)) (node (lf 33537319477275) (lf 106115557138589) (lf 123709823844560) (lf 3178869)) (node (lf 56628540153895) (lf 14698504331) (lf 1080994217999302828) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 10604068894) (lf 1335443) (lf 1335443)) (lf 1384615) (lf 14027415751) (lf 1666395641519685682)) (node (node (lf 1543675923) (lf 12483076154) (lf 1543675923) (lf 1543675923)) (lf 102816485367955) (lf 16443482325) (lf 139104664395965)) (node (node (lf 84628054252200188107210760) (lf 16644874360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184565) (lf 14698504347) (lf 3260741)) (node (lf 1302678) (lf 630857) (lf 6913024071) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 14631067738) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 16174948553) (lf 112434676557187076642734132)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170901) (lf 118761685827734) (lf 3375385)) (node (node (lf 50031738724379) (lf 138554706460786) (lf 50031738724379) (lf 50031738724379)) (lf 12685107379) (lf 123709890978005) (lf 3359067)) (node (lf 53328528777233) (lf 15503909063) (lf 132506789404873) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 105564793733166) (lf 5033385995) (lf 5033385995)) (lf 11745452199) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 30238650327059) (lf 15369683030) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957911) (lf 136903762043093) (lf 3309861)) (node (lf 102815008776339) (lf 68723570860061) (lf 9298167940976811344076) (lf 3342691)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 7181459499) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (lf 16174620817) (lf 981902380739747986) (lf 1990875)) (node (node (lf 100615985488019) (lf 15369764960) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542169) (lf 8265118743802991411352) (lf 3326265)) (node (lf 103914386186389) (lf 139100905971869) (lf 123709823844560) (lf 3375481)) (node (lf 127005338443943) (lf 6241755211) (lf 925743) (lf 10469851164)))) (node (node (node (node (lf 319495) (lf 138549069316126) (lf 319495) (lf 319495)) (lf 1384585) (lf 1704138) (lf 16443662515)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 6863008549520194945170) (lf 1761367) (lf 3195139)) (node (node (lf 119307280507017) (lf 131956831289446) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184537) (lf 53332555817037) (lf 3342663)) (node (lf 35736342749213) (lf 1876169) (lf 128108608413863) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 15436374118) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 16174948497) (lf 134706483601589)) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (lf 16443187381) (lf 48934106603545) (lf 3490077)) (node (lf 50029859659787) (lf 12550824091) (lf 139103053766869) (lf 3539291)) (node (lf 53330676293657) (lf 1035945575462789254) (lf 136905372803273) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 123156980039726) (lf 13624254603) (lf 13624254603)) (lf 16174669997) (lf 102158438002440724053245970) (lf 136905641238713)) (node (node (lf 47830836371463) (lf 133055269191766) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135846) (lf 123709622509721) (lf 3309863)) (node (lf 120409073901723) (lf 68723839311901) (lf 9298154428528259072156) (lf 3309933)) (node (lf 1417385) (lf 15638143177) (lf 68726792478765) (lf 86871887822876))) (node (node (node (lf 2080514059) (lf 15369420854) (lf 2080514059) (lf 2080514059)) (lf 1080969475229286544) (lf 5973385299) (lf 2072701)) (node (node (lf 118208171532423) (lf 133055940280416) (lf 118208171532423) (lf 118208171532423)) (lf 66524816023577) (lf 1794139) (lf 3506491)) (node (lf 121508719730837) (lf 9298010295745849426076) (lf 133056209641634) (lf 3506553)) (node (lf 127005875364007) (lf 5436448781) (lf 1974385) (lf 138548935098396)))) (node (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 53331750395921) (lf 1099011914909499570)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 8929061901273685835922) (lf 1540279456911376406) (lf 3293443)) (node (node (lf 972861642219094152) (lf 16107044970) (lf 972861642219094152) (lf 972861642219094152)) (lf 9150418326558640242840) (lf 51133398229021) (lf 3162451)) (node (lf 53328528793625) (lf 125358554317000) (lf 1044962122311188646) (lf 117657408552976))) (node (node (node (lf 900812294652502150) (lf 16107462768) (lf 900812294652502150) (lf 900812294652502150)) (lf 1548461) (lf 132506252353737) (lf 139104664330421)) (node (node (lf 117110136348821) (lf 868419) (lf 117110136348821) (lf 117110136348821)) (lf 9002857885867424759956) (lf 66526426882121) (lf 3440927)) (node (lf 87421711769739) (lf 35738222026805) (lf 139103053766813) (lf 3408225)) (node (lf 352291) (lf 5973352521) (lf 9150634525732254580904) (lf 105563317338136))) (node (node (node (lf 909820593553113227) (lf 11677810734) (lf 909820593553113227) (lf 909820593553113227)) (lf 12953444497) (lf 118211795902611) (lf 136905574121656)) (node (node (lf 100615582834835) (lf 14630559834) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 136904298930389) (lf 3277107)) (node (lf 8043618172539944263818) (lf 139101174472891) (lf 1585320401323098144) (lf 3391859)) (node (lf 1876141) (lf 58829979607051) (lf 139104396091565) (lf 102265050841116))) (node (node (node (lf 3154370567) (lf 133053121708086) (lf 3154370567) (lf 3154370567)) (lf 32439284424723) (lf 7852433429) (lf 1711436585662906428)) (node (node (lf 7895918115861830975622) (lf 15436914790) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 1558295504352788506) (lf 3408193)) (node (lf 990895282651873420) (lf 175926223011872) (lf 958565) (lf 3375485)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 16175177961) (lf 102265185058846))))) (node (node (node (node (node (lf 1335431) (lf 123155906297886) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 15906611405) (lf 64329148424243)) (node (node (lf 14026940553) (lf 117660227125306) (lf 14026940553) (lf 14026940553)) (lf 102816619602099) (lf 14832836821) (lf 16980484285)) (node (node (lf 1253401) (lf 16241279077) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 14832853147) (lf 3178821)) (node (lf 10671571094) (lf 614467) (lf 1892455) (lf 3539325))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 16174948557) (lf 68727597867061)) (node (node (lf 12013756563) (lf 15369502784) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 118761685926086) (lf 3547567)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 1414163272303001626) (lf 53332555702301) (lf 3490135)) (node (lf 35736342732825) (lf 13490512007) (lf 66527500509225) (lf 9664544784))) (node (node (node (lf 352267) (lf 16912769148) (lf 352267) (lf 352267)) (lf 3154468903) (lf 1728595) (lf 2039929)) (node (node (lf 30238650343447) (lf 119861129461846) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501730326) (lf 66526963769369) (lf 3195173)) (node (lf 102814874558603) (lf 68723570860085) (lf 139103322218653) (lf 3162467)) (node (lf 1466531) (lf 14027399367) (lf 59930565173323) (lf 15369175064))) (node (node (node (lf 95118293049483) (lf 102266795671606) (lf 95118293049483) (lf 95118293049483)) (lf 16174653585) (lf 120410953375891) (lf 2072819)) (node (node (lf 100615582834823) (lf 133055537627226) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023607) (lf 136904298930329) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 15101296856) (lf 3309941)) (node (lf 56628540203047) (lf 119860459298954) (lf 1135037413527748780) (lf 123155772080156)))) (node (node (node (node (lf 89070240874630) (lf 131951999451166) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 13960298694) (lf 1666395090623021106)) (node (node (lf 1812111379) (lf 15369453626) (lf 1812111379) (lf 1812111379)) (lf 102816619585683) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 84122774184073) (lf 16912449637) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280857) (lf 990912328639266970) (lf 3293509)) (node (lf 10671571094) (lf 11953940565911115726914) (lf 6913024039) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 15033720928) (lf 110510650499207) (lf 110510650499207)) (lf 4094009387) (lf 14027399313) (lf 139104933028083)) (node (node (lf 1220629) (lf 133053792796736) (lf 1220629) (lf 1220629)) (lf 16443154611) (lf 118211594469526) (lf 3522841)) (node (node (lf 32437673615379) (lf 138555109113976) (lf 32437673615379) (lf 32437673615379)) (lf 12685107371) (lf 123709890977997) (lf 3391835)) (node (lf 53330676293661) (lf 14430036103) (lf 132506789404841) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 11677491246) (lf 5033517067) (lf 5033517067)) (lf 11745444006) (lf 63227757748243) (lf 1693419988130136120)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 101717107859607) (lf 119311441764505) (lf 3326245)) (node (lf 120407194820755) (lf 68723839311925) (lf 8265136760400524181660) (lf 3211625)) (node (lf 1384611) (lf 14564335817) (lf 7181262891) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 119858981978166) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174817425) (lf 1089988771796639890) (lf 1990843)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023605) (lf 9150562459341049888920) (lf 3359035)) (node (lf 121506572230805) (lf 139100905906333) (lf 1859683) (lf 3408249)) (node (lf 100616656707719) (lf 7315497035) (lf 876647) (lf 131951865233436)))) (node (node (node (node (lf 581639) (lf 11677319203) (lf 581639) (lf 581639)) (lf 1908905) (lf 1704134) (lf 16309313747)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 8929061901273753084066) (lf 1540279456911474758) (lf 3227907)) (node (node (lf 119309428007063) (lf 133056342933606) (lf 119309428007063) (lf 119309428007063)) (lf 136901614182553) (lf 68725987057755) (lf 3424585)) (node (lf 53328528793629) (lf 1745101) (lf 127008828350631) (lf 102264245534736))) (node (node (node (lf 110511187435657) (lf 868387) (lf 110511187435657) (lf 110511187435657)) (lf 1417387) (lf 132506252353741) (lf 139104933028053)) (node (node (lf 99516339658901) (lf 14630469699) (lf 99516339658901) (lf 99516339658901)) (lf 12685058197) (lf 53332287348809) (lf 3522845)) (node (lf 50031738740763) (lf 12550758555) (lf 121510733455517) (lf 3244381)) (node (lf 53330676293649) (lf 1646665) (lf 136905372803241) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 11677769774) (lf 11476885643) (lf 11476885643)) (lf 12953444521) (lf 102158438020455122562727954) (lf 136905641107641)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135830) (lf 136903762043081) (lf 3244331)) (node (lf 120409073868947) (lf 106115557187765) (lf 1843297) (lf 3342701)) (node (lf 1482921) (lf 14564270217) (lf 68726792233005) (lf 10940022812))) (node (node (node (lf 2080514055) (lf 126456051843126) (lf 2080514055) (lf 2080514055)) (lf 1466419) (lf 6241820755) (lf 68727329235005)) (node (node (lf 118209782210711) (lf 136354475212896) (lf 118209782210711) (lf 118209782210711)) (lf 94300641436780481642561560) (lf 1558296054712647754) (lf 3522875)) (node (lf 846763051944411276) (lf 1581121) (lf 827491) (lf 3539321)) (node (lf 127005338427527) (lf 7315628109) (lf 7584194641) (lf 10940039198)))) (node (node (node (node (lf 10134560903) (lf 12482723875) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 62128917192777) (lf 2007157)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 972878684850667668) (lf 16241279082) (lf 972878684850667668) (lf 972878684850667668)) (lf 9150449853405299277976) (lf 68725718605853) (lf 3342675)) (node (lf 35736342749201) (lf 1630279) (lf 127558852591782) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 1417357) (lf 123709085524113) (lf 9298276040563618513076)) (node (node (lf 954862087250813074) (lf 16107044931) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 48934106505241) (lf 3490079)) (node (lf 102815008792731) (lf 35738222026797) (lf 139103322218709) (lf 3440993)) (node (lf 417827) (lf 7047094345) (lf 9150666052578913616040) (lf 10201096216))) (node (node (node (lf 15944059559947) (lf 131953073193006) (lf 15944059559947) (lf 15944059559947)) (lf 16174817455) (lf 133605361361107) (lf 136905573990584)) (node (node (lf 118207768879251) (lf 15369715802) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558581) (lf 123709622493337) (lf 3359031)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 1585320401323032608) (lf 3424627)) (node (lf 1876149) (lf 12175328511995280900106) (lf 132507057627309) (lf 105563585773596))) (node (node (node (lf 1215997189231296518) (lf 136351656640566) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 63225878470707) (lf 14564368595) (lf 1711436585126035516)) (node (node (lf 7896026205551489900690) (lf 868453) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 106115288719529) (lf 14832853203) (lf 3440961)) (node (lf 8117414155484147122316) (lf 175926222979104) (lf 1876195) (lf 3391869)) (node (lf 8486322021408760414342) (lf 13758980237) (lf 16175177937) (lf 105563719991326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1052498c3cf0739 0x216a499c419078e 0x217a49ac9150bda 0x24d649a85eb0be6) (w 0x1bec35cc7890d71 0x1f2249cc185126f 0x1e2437d493b898e 0x24fe09b8184927b)) (q (w 0x1c0a4a0c4290829 0x250e1bf87038d4e 0x24ee48c893b11dd 0x1bfc4a2c7730ee1) (w 0x25261bf864d128f 0x1cfa4a5c4d90739 0x1dc63b8894d8ee6 0x2546327894f8ac2))) (q (q (w 0x254e47081371121 0x1db24aac6b90e75 0x1e2437749578f12 0x255e4ab86de8ddf) (w 0xb5a4acc39f0831 0x8442df495b85ba 0x257e1fc893092bb 0xfe420b4961882e)) (q (w 0x10a4217839c92c7 0x259e1f1839c92cb 0x1b024b4c6a50ee9 0x106c20b46c18d4e) (w 0x25b606b893e92d7 0xd043f7496f8346 0x25ce1cf841692e3 0x2840c54975892e)))) (q (q (q (w 0x30c16b4977831a 0x25ee070818c92f3 0x25f621181b30ac1 0x24562f485ef1229) (w 0x10624b0c9610831 0x67c3d0497f87ca 0xeb43d249818346 0x10cc20b49838f3a)) (q (w 0x1b6e3bc86da930b 0x261e0e682830d8a 0xb0a4c4c0f7031d 0x16542de498b85ce) (w 0xd0c1bc498d8796 0x264615a8644931f 0x189e31383470cf5 0x264e1e383cf0959))) (q (q (w 0x1bea4cac2a90529 0x266619289978dde 0x266e0d1834306f6 0x228445185311165) (w 0x1cdc3b5870a933b 0x7d42cd470b871e 0x21a445485ab0e6f 0x267e45888ad109a)) (q (w 0x1cf24d0c4e50ad5 0x15aa4d1c77f0f02 0x3940c649a58862 0x26a6414800e934f) (w 0x1c044d5c7430e81 0x19924d7c55f135b 0x1614486831509ce 0x10f42b549b18b02))))) (q (q (q (q (w 0x1a8e35186e29367 0x1bf2371c9550abd 0xdf44dac77f0f02 0x5140a4800e936f) (w 0x1cb63c4872c9373 0x1a9437a49bb8e76 0x1bc63c086f0937b 0x26f439949bf8d76)) (q (w 0x20844dc8888937b 0x20b6416800e9373 0x26e40a58143028e 0x26e6396877c8297) (w 0x3a4e0c9af06f9 0x209400749c3908e 0x20be417800e904b 0x4f4410c821001d))) (q (q (w 0x10ac1ce49c58276 0x27262a1853f138f 0x103a4e5c5670ad6 0x14bc4e349cd875a) (w 0x150c2128568938f 0x139426f89cf873a 0x14fc1ce49d19396 0x133c4a549d38a86)) (q (w 0x27564d6837c9297 0x56e0ae800902b5 0x3a0aec4250739 0x1b7a418c39d1062) (w 0x25a432749d78f12 0x27664a3864e92d3 0x1bea4edc70306f9 0x277e16389dd93ae)))) (q (q (q (w 0xb1c4f0c6a50dc9 0x1dcc39249e38d7e 0x12744f3c6bd13cb 0x27ae3c4872093d3) (w 0x1a8c35e49ed8eda 0x1afc4f082c893df 0x207640e800e93e3 0x27ce18080e30235)) (q (w 0x235a4b4c9690e4d 0x27d644f886d05ce 0xe724fbc1f505b5 0x12e443f45398a72) (w 0x1cea4fcc87110da 0x1e043bf49fb93d6 0x1a9635286be93fb 0x1c8235fc4db0cbd))) (q (q (w 0x23da49ec37d127a 0x27fe43888a305ce 0x734374877b0d8d 0x1ba60a8818a8d8f) (w 0x280643a89d11101 0x1b72501c25103c1 0xa1636582850d36 0x1a6e466882903c1)) (q (w 0x782365c707071d 0x19ac414c911108e 0x16a2423c30b0622 0x1b3a502c5ed0be6) (w 0x93a350c1cd0d42 0x1c8424e46cf8452 0x281e06d81888e43 0x18bc32f4a09829a)))))) (q (q (q (q (q (w 0x280e12b8a029417 0xb6a506c4670955 0x180a507c1c3038e 0x5440c74a118bb6) (w 0x285607b818c9427 0x285e19386f10dc1 0x53c0c44a198592 0x28760a7800e9437)) (q (w 0x1c8c50fc7810e5d 0x105a511c4f91443 0xe8c20b4a25875a 0x28a622684f8944f) (w 0x24a2515c4311251 0x196a516c86504be 0x16ac4674a2f8c5e 0xfec2b44a3191a6))) (q (q (w 0xb52519c425082a 0x30251ac1c3038e 0x5d615b848f02ea 0x15a420783fb0739) (w 0x28e615582d4946f 0x5d251dc425146d 0x48c2b381758136 0x28e45014a3d824a)) (q (w 0x302501ca3503ea 0x122c15b809d02da 0x38c4f98a3d0312 0x20320b6c3010706) (w 0x167a4f9c80f0bd2 0x7d41274a3583ea 0x10541da805b1473 0xd043fa4a3d882e)))) (q (q (q (w 0xd043f54a3f8686 0xd0444b4a419122 0x11344574a438fe2 0x2916338866f1142) (w 0x3a523c819001d 0xab40604a0f941e 0x1f9c09588da9493 0x152c1b7817e9497)) (q (w 0x293e22e84aa949b 0x24720fec1c303f9 0xa6a528c5ef0bd6 0x1972529c2af0c2a) (w 0xb5a52ac5810b0a 0x111252bc0dd051e 0x105c20c83cf07f2 0x24742f8885e94b3))) (q (q (w 0x17b42f4885c90bf 0x218a42fc85f14b7 0x23c252ec8510972 0x298642a8a5f8be2) (w 0x1f9c47c851f11b5 0x10b42d683d894c7 0xe4c1cb844494cb 0x29a61d8841694cf)) (q (w 0x29ae1a6821f0651 0x1d6a3afc7730ebd 0xebc20b475b8f12 0x29be072818894db) (w 0x29c60ea81db0635 0x19f4539c9b506f5 0x29de4da867c94eb 0x1d7453cc7810dc1))))) (q (q (q (q (w 0x29f609d818894f7 0x3a1ecc21907b1 0x179a53fc0f501de 0xf6c4ac4a818b06) (w 0x2a0e0aa818a92b3 0xdec542c997064d 0x2a263bc8690950f 0x2a2e0e680010d8a)) (q (w 0x193a546c5a30c99 0x131c32746238c46 0x2a463108812951f 0x1db23aec7810eb9) (w 0xf5c01d4a938eb6 0x248417388aa952b 0x2a465488814952f 0x1a4634986910001))) (q (q (w 0xb12349c3c70769 0x105a354c6a90dbe 0x188430646df804e 0x2a6e0a7882e9533) (w 0xb1c54ec9570ca1 0x10643498414953f 0x2a8611b822a8d27 0x7141274aa3849e)) (q (w 0x1f42551caa30386 0xca2552c2e505ce 0xb9c4264aa7932e 0xb944334aa99092) (w 0x2ab6216839c9557 0x19f2353c6a70ded 0xbac54746f78c42 0x2abe077818e951f)))) (q (q (q (w 0x63a558c0c3031d 0x1bbc3be4ab381da 0x2ade1bf88a2956b 0x93a55cc2e706fd) (w 0x2af60f18abb8436 0x62a55fc2e70ffd 0x14d429c4ac180ae 0x14e624486408a6b)) (q (w 0x2b0e1bd89dd0589 0x2b164a580df0951 0x2b1e40380790f41 0x2b265518057049d) (w 0x11ba565c27f064d 0x10b420b4acd8906 0x2b462ff85e4959f 0x180a569c5ad0c05))) (q (q (w 0x1de438e4ad58ba2 0x23a256bc7070e3b 0x14b44e34a1d943a 0x2b662188564938f) (w 0xb5a56dc1e3058d 0xbac4584add84ee 0x2b861d2841695bf 0x12ac1d184cb0739)) (q (w 0xe8c2564ae3895e 0xeb420c4ae589a2 0x2ba6297839c95cf 0xe72575c34d0fbd) (w 0x264c2558aed890e 0xe8c2074aef8802 0x2bce0ed827495e3 0x2bd630182170b79))))))) (q (q (q (q (q (q (w 0xe7257bc4890739 0xdc257cc4cb09a2 0xebc2574afb847a 0x2bfe271839c95fb) (w 0xc7a53cca790e5d 0x12041ce4b0183aa 0x198c15a86429607 0x14b45744b058cb6)) (q (w 0x2c1e3c0872295d3 0x1052584c4c10c9d 0x8642dd4b0b80b2 0x198a586c65b0cbe) (w 0x89c13a8213042e 0xf2420b4b0f849e 0x572589c56b1623 0x10cc208415d8856))) (q (q (w 0x2c56218840e8823 0xb6c16b820f03f9 0x1ed63da800e962f 0xe3c0008a890e0d) (w 0xa5415583828e0f 0x73c0074a89932a 0xe0c109831c839f 0x10f621e839c863b)) (q (w 0x159a58cc1530315 0x13bc58dc56b0802 0x63258ec391072e 0xbfc1c14b1f8142) (w 0x2c8e11e83829643 0x2c962b483cf0acd 0x2c9e463812d0fc5 0x15722b9c57f0ae5)))) (q (q (q (w 0xe5c2a949d593aa 0x108c2b045518aa2 0x2ca602c84188aa7 0x2cae32d82190cbd) (w 0x2cb601383ad0209 0x2cbe42480790f29 0x612142c2850399 0xa2416b4b318192)) (q (w 0x2cd63c086ba9667 0xb1259bc4390ad1 0x113413f84f914f2 0xf441e3859e94f3) (w 0x2cc44df83289673 0x134c2554b3b8252 0x2cfe1aa837a967b 0x179a4ecc9d906f5))) (q (q (w 0xf3401e45e7880e 0x27ec2b040238046 0x1cba5a1c49d1683 0x13ec49f872f966a) (w 0x137c1ce4b35826e 0xbd41bf4b4589ca 0x2bfe26e8afe968f 0x179a21ec4370879)) (q (w 0x15825a4c6030482 0x4a40c24b4b92aa 0x32425d89e8969b 0x64c3d84b4f9662) (w 0xeb42574b518f16 0x2d5628b84fa96a7 0x10525abc20d049d 0x2d6e27e8b5987b6))))) (q (q (q (q (w 0x2d7627c89bb0ab9 0x1ccc30487430ec1 0x1a7c37c871a96bf 0x62a5b0c00107be) (w 0x5040c54b63827e 0x27864f0872696cb 0x27bc1624b67858a 0x15725b5c18516d3)) (q (w 0x612392c725129a 0x27a40c2494d9696 0x1f625a5c0d713d3 0x6740d487f9027a) (w 0x7c42d7859a96db 0x2dc61b5838296df 0x1c825b9c19d0f6d 0xd6c1c147218f12))) (q (q (w 0x1c46388838e8f13 0x1dfe3bf8b070939 0x19fa583c02d0235 0x106c2af49b5936a) (w 0x10525bac4150e76 0x17ec32d4b778862 0x1c9e3a1872696f3 0x2dee3a28703167d)) (q (w 0x1b9a5bec18b0ff1 0x10c420b46e78e0a 0x2e060c687f896ff 0x21325c1c3090cbd) (w 0xd341934b858686 0x1d0c3c2867e970f 0x9c16c47418e82 0x134c2b24b898052)))) (q (q (q (w 0xb5c01281fc9717 0x26ec2af4b8d85aa 0x5940bd87d8971f 0x6120b2c33b024e) (w 0x1ce43b34b9181ae 0x18ae1c7862b0e1e 0x1e4a5c9c21305b1 0x6845cac84d04de)) (q (w 0x279424d4b978346 0x166c10786629733 0x7c42cd4b9b8b66 0x16825cfc5b3173b) (w 0x25742d04ba18762 0x16ac32d495d8b32 0x2e9620d8b589747 0x37c5b9cb730ff1))) (q (q (w 0x206640c800f14fe 0x198c53fc2110b75 0x2ea609b84fa974f 0x2eae24e89fb0ab5) (w 0x192a387c70f071d 0x109c20a4bad8ee2 0x2b5e56b838e975f 0x1cca5d8c4e10cbd)) (q (w 0x35c16247338e86 0x2ed605c84929767 0x6325bdcb7b0ab9 0x59433e4bb781c6) (w 0x1cc43c1855d16aa 0xdea0b2c5170e7e 0x121c2b54bb9928e 0xeb42534bbb8ad2)))))) (q (q (q (q (q (w 0x2efe2d58602977b 0x29225e0c3030cbd 0x7242b94a49813e 0xa6e0e3829a8ae7) (w 0x8020fdc1c303f5 0x161432042018386 0x190e2c286428c83 0xa622bac1c90ae9)) (q (w 0x7141154299838e 0x7fe0e181fe8457 0x263214ec1c70539 0x161431f498d8b02) (w 0xa5e0e382968c7f 0x264214ac1c70529 0x161432249918b0a 0x17962c185e48c8b))) (q (q (w 0x16ea2dcc5810b71 0x16042df45bb8b02 0x178e2c185e28b7f 0x26522dec5810b79) (w 0x71c5294995838e 0x14e62c2853894a7 0x88a550c1c51541 0x15e42d44223837a)) (q (w 0xf7e1c383de8b53 0x18a2316c57d0c59 0x6fc14146298afa 0xa060df82808507) (w 0x115a2ecc57b0bb1 0xe2422944578712 0x11561c4845488a7 0xe820f4c1bb03d1)))) (q (q (q (w 0x7042b843a1870a 0x15e62bc8a048ae3 0x2992502c06d1499 0x160c5684a4d874a) (w 0x28764228a1c94cb 0x261a544c1c71511 0xe0450141bf837e 0x280e1c38b60930f)) (q (w 0x251dc3911475 0x1a7c000469d8d3a 0x1a5634a80008d3f 0x234bc6970001) (w 0x1b140e640018d32 0x1b1636481cc8d33 0xe3a0e6c6cd0399 0x1c341c746c98e12))) (q (q (w 0xf1638b83c4871f 0xf12359c7810d65 0x1d0c35a43c58ee6 0x1abe38286ae8d6b) (w 0x1d1a35bc7050d6d 0x1de438946cd8ef2 0x1b463bc86d08e0b 0x1b2234ac77b0d29)) (q (w 0x1dac34b46c98ef6 0x1b163b586c48d2f 0x2384c7590e91 0x1d641c740018eb2) (w 0x1c3639c8718871f 0x1a72389c7390e55 0x1ce4387469d8e72 0x1b6637c86d88e1f))))) (q (q (q (q (w 0x1a7a376c6f90dd9 0x70c007469f8df2 0x74e0e9800e8387 0x3a0e4c1c9001d) (w 0x71c00741c5838a 0x7460e8800e838f 0x3a37cc7f7001d 0x21040074717906a)) (q (w 0x1cae41e800e8e33 0x3a39cc7d7001d 0x20e40074743908a 0x3e3c8800e8e8f) (w 0x782003c00703c1 0x340f0400b8016 0x15dc1c58570801b 0x15c62bf857483c3))) (q (q (w 0x29922bac2111319 0xc51e47498806 0x1dae0c88b3a8eb3 0x28ea3b9c19d169d) (w 0xe7c20747798732 0x1e0637883268ef7 0x2bd43c8c2411501 0x1fde0968b868faf)) (q (w 0x216a41ac2cd1329 0x20f642e88398bde 0x21060058007038d 0x15a2422c3e30829) (w 0xd041bd498d8a22 0x13ec2e48680932b 0x1bc450f89fd0652 0x28ee1f18a468d03)))) (q (q (q (w 0x28f632789ed0935 0x62a532c3e10829 0x1e0435d4ad1824e 0x1af44a286508f03) (w 0x2d3e0958b909677 0x180a5b0c5db15e9 0xd4c3504b878f22 0x2f163188ba29787)) (q (w 0x15a25e3c13d0315 0x2f2e42f8bc98862 0xdf25e6c3fb0829 0x2942364bcf936a) (w 0x2cde2a28b3697a3 0x19425e9c0f50319 0x168c5eac37f128e 0x1c5234bd78c06))) (q (q (w 0x2f6e0058bd9801a 0xe0c188830b04ca 0x78c2cf4bdd90b2 0x2f861cf8bdf8b46) (w 0x1cd25f1c00502bd 0xb5a4edc4fb13b6 0x2d225f2c29301da 0x9dc4ad4be78b56)) (q (w 0x180c2e88bce92b7 0x13045cc4bcf8b56 0x2cc43db4b998d7a 0x83416a4be98ff2) (w 0x2fb626e8bc497d7 0x13da5f7c9b909f1 0x32c51e4b5996b2 0xc341898bda947b)))))))) (q (q (q (q (q (q (q (w 0x1cbc27c4bf190b2 0x4b45f7867c97e7 0x171c33c4bef869a 0x171e4fe84f70c12) (w 0x21641ce84871349 0xed420b4bf590be 0xdea5fcc00317ef 0x9fc5b54bfb926e)) (q (w 0xd544db867c97fb 0x6ac4dbc6210a3e 0x2e660648b9897ff 0x632600c0cb0935) (w 0x9dc4bc4c038186 0x28f61758a3c92f3 0x8d42ec870f0ea9 0x301e3a785a8980b))) (q (q (w 0x29de59f851f14ed 0x632604c58d0c11 0x181c3274c0b81e6 0x6645984c0d858a) (w 0x304637d8b46981f 0x147c5f74c138d72 0x9ac1b28bd897df 0x2f6642c838304ca)) (q (w 0x9ca60ac33b0cf9 0x217a60bc383047a 0x2fd45e54c198862 0x2fd6167818c9797) (w 0x306e0a9814f148d 0x197a60ec4470955 0x307e33e82dd0c3e 0x3086095851f09f1)))) (q (q (q (w 0x2f6a5afcb5f09ed 0x6bc4ea4bdb90b2 0x309611e8bda9847 0x309e2d181e30b35) (w 0xe72614c2090b51 0x2f6a615c5490a96 0x6d43db4c2d8622 0x30c64fe8678985f)) (q (w 0x12b425380a508e1 0x30d65ee884c9867 0x16623a9c7530bb1 0x30e61d48c378b5a) (w 0x192c33c85a315a9 0x30f607581fa9877 0x2e560da81b31729 0x180a61fc1e10c15))) (q (q (w 0x21321e3c3cb078e 0x2d943fc4c418706 0x192c614864e9887 0xe0c5c282809853) (w 0xa8419d82dd0582 0x1b243a78c288543 0x182404c84528e9f 0xd940054b858c16)) (q (w 0x3d40748b72988b 0x268c2ae48199032 0x1572623c67d16e7 0x2e12624c37b135a) (w 0x1b540f44ad795ae 0x16841e5859a970b 0x31361a08c229897 0x612627c41b0c05))))) (q (q (q (q (w 0x37c52346e38dc6 0x29c16b4c5181d2 0x315621e856898a7 0x49262bc59910b5) (w 0x5d61c1812302ea 0x316662a84cb0acd 0x316e1c983a91865 0x16b61c885ad170d)) (q (w 0x30ee4fe89451875 0x30262ec29105a9 0x26e09181250136 0x317e29d85370739) (w 0x19f416e861f0cb9 0x1cf438189fd06f6 0x2f3c20d855f0e8a 0x1b1436b8222979f))) (q (q (w 0x2f3e2d58bce8daf 0x14a41a687410abd 0x1f640a08b7c8e83 0x166401481fa98c3) (w 0xaa414d4c638b36 0x7e4632c2db05b2 0x11fc4af4c6781e6 0x135c266839c92bf)) (q (w 0x31ae2d8859898d3 0x31b627484e10739 0x197416b82af0c85 0x35c3db88490612) (w 0x2c12637c0c30192 0x31c62d58ba3091a 0x24c624384011261 0x2c161c985b51609)))) (q (q (q (w 0xdea639c3150cc5 0x31de4268c758686 0xdf263cc59505b1 0xbf432e4c7b8686) (w 0xbf432f4c7d8c72 0x320615c864298ff 0x2f2a617cc2f1099 0x2f6a641c393072e)) (q (w 0x12ba642c36d06de 0xd0c4ea4c7998f2 0x322617e8bda990f 0x31fa645cc850d1d) (w 0x2e6c6314c7f8c66 0x323e25082d6991b 0x16b2648c343179d 0x177c5ed4c93879e))) (q (q (w 0x325e0638184992b 0x156c33c841b15a9 0x2b5628b873b0efa 0x2f6c5f8830f185d) (w 0x1dee1ed877a97e3 0x24d4617c3ad12c1 0x4dc5be4c99884e 0x27944ba4c9b824e)) (q (w 0x1dec27b49758e62 0x1dee4f5872d092e 0x17bc42f85ab10b5 0x31843fc4c9d90ba) (w 0x1662630c19d0352 0x20640c64c9f875a 0x6743fc8b7d16da 0x83c2ef8bf09033)))))) (q (q (q (q (q (w 0x106c32e8603170e 0x2b542ae855b0c3e 0x125c4f289eb0e7e 0x1fe22efc865089a) (w 0x143c1cb8c1b18de 0x180c5a48b8707fa 0x13845f44ad590b2 0x143c1ce81271836)) (q (w 0x2b544988427081a 0x27ac24b849d088e 0x15743a2873b0d82 0xe7c64984b110b2) (w 0xff420a4ad58762 0x180c5f4cb8716db 0x1eda60dc85f17e3 0xe743c984e10366))) (q (q (w 0x2b5460d8427086a 0xe7c42885df10a6 0x324c2cc859b193e 0x15c42f7885f10b6) (w 0x215442c8c9d10ba 0x217a2efc4b110c2 0x133464e8c991422 0x28462ef885918d2)) (q (w 0x180c3db85db18d9 0x1cec2ae885f172a 0x327425888590ef6 0x15c42f78c5695ab) (w 0x27ac24b839f10ba 0x2b5420d855b0e76 0x2844428844d193a 0x177c258886110aa)))) (q (q (q (w 0x284433488529423 0xe341d045df8bbe 0x24434f8a030e2a 0x13dc27c801b009a) (w 0x197a048c49b092e 0x18dc586438d8c76 0x327c42d47158726 0x21742b88c9d0bde)) (q (w 0x2b561ed84189423 0x13da60dc4830739 0x1804639497592ea 0x6cc0db87b7109a) (w 0x6d4392849698af 0xc0c3db884d0976 0x1664646839f0612 0x32742f7866310b6))) (q (q (w 0x2144226885d0ae2 0x177c43088551422 0x300625d8c009933 0x198c64682411911) (w 0x2e6c42f8c9d0c06 0x198c1848c8c9913 0x2134648884a9943 0x1e4c1818c570ce2)) (q (w 0x322421a8663191a 0x19a4432885f193a 0x214c2ef88550ae2 0x2d622efc83d1932) (w 0x6c1d04c57943e 0x24200dc49b092e 0x30ec39f4091889a 0xe8c61943a18e7a))))) (q (q (q (q (w 0x31443db4c3b8726 0x314625884c7095a 0x257256ecadd0c15 0xf442ef83ad0c02) (w 0x21642b88c9f144a 0x1edc0018c3c9913 0x12c42638c51095a 0x11341ed8974987b)) (q (w 0x13da4bac853082a 0x1cb424b8c5192b2 0x106c2ad873b13d6 0x25d6429844d12ea) (w 0x19f419d83431869 0x1dbc63089fd0f6e 0x168c1d0864b0aba 0x212c4328b870c42))) (q (q (w 0xf8442f86710cd2 0x21844288975082a 0x113c1508baa986b 0x1824305839f0db6) (w 0x17041a385990d32 0x193c2d182090baa 0x188432586790cfa 0x19c4334884b10ca)) (q (w 0x27f44a2881710ae 0x1cec39e873f0eb6 0x25d461a841b0ab6 0x2154644885114ba) (w 0x21742b885df10c6 0x1dc42ae420990c2 0x826104883c8543 0x1dea2efc6070589)))) (q (q (q (w 0x106c51246db889a 0x1dee18183828ee3 0x18a638787670c51 0x2bb23b3c3150705) (w 0x2f7c328497587f6 0x11a407884aa97bf 0x31861fe8602986b 0x322621385ab139a)) (q (w 0x19f4276833b17b9 0xc0c32e861f0c62 0x1cf44fe8c91109a 0x32362d588550aba) (w 0x21646348c891079 0xb7456d859e9933 0x18c424e865d073e 0x21443db84ed0196))) (q (q (w 0x2f7430f8c149947 0x27f465183150cba 0x213442486e713d6 0x32343a2873b0e7a) (w 0x16ac42a855d1922 0x2e1a60ac66f1096 0x6cc1cb8793086a 0x323642a87b709da)) (q (w 0x109c651cb6d0c05 0x305464684e1073a 0x219464c88591926 0x305642f85ab0412) (w 0x20f2556c4271559 0x16d45c34c15982a 0xe72646c39d085a 0x10b45784baf975e))))))) (q (q (q (q (q (q (w 0x326623484aa95e3 0x2e1c31982131929 0x16ac5d186630c06 0x20e264ac85d1072) (w 0x32542138c8d178a 0x82442c8c1510ba 0x12c464a4c1590be 0x2f1441e4c9590c6)) (q (w 0x3254213842d073a 0x82442c8c150962 0x1d1260ac85f10c6 0x199c60a4c959286) (w 0x289441e4c158412 0xbac5ef82c6994b 0x24fc3fc80f71092 0x20f41d68b530186))) (q (q (w 0x19bc336884b10a6 0x1b0437389451032 0x1d1439f87b708b6 0x10b42ad894b073a) (w 0x2164652841b084e 0x305442f820910aa 0xe5c27548198962 0x19c0bc4bdf8722)) (q (w 0xa2c5238bdb1616 0x35c5c04ca58526 0x1f640618ca51092 0x1bbc4f587f7093a) (w 0x2f1c5964ca784ee 0x1a9c3fb87d9194a 0x28c24e8a470e52 0x9dc1d8839f0186)))) (q (q (q (w 0x2aa4137803a965b 0xb7459682d90236 0x1874653876d0ca2 0xe7c1d885910aea) (w 0x2e1c2d185af082e 0x19bc42588650c8e 0x62a596c66d10a6 0x329e20c8ca580b2)) (q (w 0x1fe407080db148e 0x46a654c0c3127e 0xb7416c81f90076 0x32ae2d185af0ca2) (w 0x31de16e830118ed 0x32ac2cc861905ae 0x2e02655c66f1096 0x32ac656c84912da))) (q (q (w 0x212c64988651952 0x10d433688530cde 0x25143a286c10e06 0x12c420d855b0e7e) (w 0xcac31382829953 0x42e785c30dba 0x4dc06a807509f6 0x213c15f8b810507)) (q (w 0x1d143538865102e 0x1cf44fe873b0e5a 0x32b406184b10ab6 0x2eac24b80c30126) (w 0x212c3028ca9073e 0x217433688530cde 0x1d1436084350f26 0x106c2ad873b13d6))))) (q (q (q (q (w 0xda461646278962 0x2f1c5ee8bd90562 0x6dc3fc87d9109a 0x1e4c31381a1035a) (w 0x11fc2458b2d086a 0x13ac2788489090e 0x82442a883d1926 0x2f7c42884b110be)) (q (w 0x189e60a86471032 0xd0c33f85c50649 0x289422d8aac9033 0x2cb641e8859177a) (w 0x10543c8c3fd0f21 0x16446514b8195ea 0x6243fc4bd98c3a 0xa4c053884912da))) (q (q (w 0x19b4429866f1096 0x291c5ec8c2d8186 0x105c1cf83b1093a 0xd941c14bd9908a) (w 0x1f6442682951953 0x30c3fb881905b2 0x127416e8277185a 0x15d41cf86510c3a)) (q (w 0x2e1c20b85a30b22 0x27f44a2861f17b2 0xe8436086a713d6 0x1d1439d873d0e7e) (w 0x219442e86470aba 0x19b4429866f1096 0x264415c8382852b 0xaac61243a18c8a)))) (q (q (q (w 0x9945ed46458706 0x1874322c6450552 0xe8465185af0b22 0x36c51d43a1872e) (w 0x6d43db8415031a 0x2e5c3fc83a1109a 0xe8632384170762 0x27f40b285c30cf1)) (q (w 0x1244325876f128a 0x62a0b2c61f091a 0x1fe41f388199616 0x191442681a3082a) (w 0x16bc2c881650c3a 0xe745c384170b46 0x214442c82950742 0x219442e864714ba))) (q (q (w 0x1c8a0b2c66d10a6 0x105c1cf849718ae 0x19b44298165088e 0x5963238a5d10a2) (w 0x2bd214acc61170d 0x5945c043a18f22 0x2d720b2c64710b2 0x4dc49f82830126)) (q (w 0x32941f3409392da 0x1fe421382838832 0x212c33688530126 0x1cb439e89fd0cde) (w 0x1d1436086a70e76 0x10d43c9841b0ab6 0x191c52e885d02ca 0x205c302886510a2)))))) (q (q (q (q (q (w 0x300c24e4591909e 0x24c3fc8591073e 0x21443028817109e 0x1a9c36084350f26) (w 0x1cec39689eb0e8a 0x1cf44fe886510ba 0x29740b2841b0ab6 0x214c337884b0c8e)) (q (w 0x9ac5ed40938cda 0x1f645ee836906ca 0x6dc0d687b7109a 0x10d43c980930366) (w 0xf2c5c3409382ca 0x5962168391082e 0x21543138b2d0126 0x24e60a885f0412))) (q (q (w 0x24a2c8c435082d 0x2c0a049c2090cce 0x109c532420987f6 0x1f641b58bdc8c4f) (w 0x1edc0db81ad109a 0x1cb40484645972a 0x2462ae873b13d6 0x196a3c8c6dd0501)) (q (w 0x9dc30748178b62 0x2c0e25c85609477 0x253a596c5ab193d 0x168c512864b0836) (w 0x18842f7885b193e 0x15c442e8a1110c6 0x253e430885510ca 0x327c2d085af1879)))) (q (q (q (w 0x28444318839075a 0x217c42e8851129e 0x2e1a2d7c8550ae2 0x2d0c4a7c41b14ca) (w 0x1edc2708ca09423 0xe7c50880c918de 0x17bc64e885b0b32 0x25aa5c0c57110ba)) (q (w 0x12745cac561073e 0x1dd44f589ab17b3 0xeec5084bdd8eda 0x2f743a7864b0b46) (w 0x1d3e2fa884f10ae 0x105c2ba8c7705b1 0x1c0c4d585610836 0x168c32587770eea))) (q (q (w 0x145c42986711096 0x218c42a809310ca 0xcec1a18c408eeb 0x9dc30585c10cf6) (w 0x251432782dd05ae 0x1cf439f875b13fa 0x284606186210e76 0x1dd4508894f0ac1)) (q (w 0x35c06488490f6e 0x18842f7874f0186 0x14942908b8110c6 0x217c42e86711096) (w 0x2154049851710a6 0x1d3e43085af10ca 0x17bc64e8ca110b5 0x12c452e84bb0f6e))))) (q (q (q (q (w 0x15c42d784950e9e 0x10622d7c85510ba 0x9fc561474f8762 0x16bc62147758686) (w 0x145c42985290fb2 0x16be42a88650126 0x158242dc1f91741 0xec42cf494f92d6)) (q (w 0x16ba508c1f912d7 0x219428b88530cda 0x253a2d7c09310aa 0x11fc238494f8e76) (w 0x12b40528bbc9703 0x1dc42b04bdd875a 0x120c2448bbc8ee3 0x109c2fd839d0d1e))) (q (q (w 0x30e41088c85144a 0x217c2b885a10b32 0x1f642d7851110b2 0x215404988530a32) (w 0x2d4a60ac851075a 0x20f2612c0a90142 0xb3c32f4c15982a 0x16641ea895c985b)) (q (w 0x2eb65d685609873 0x30f636587050035 0x7ea620c7270ec1 0x8341208bdb18fa) (w 0x1cfc2b0841b0c06 0xe7c1d8849713ca 0x315e2d585990b36 0x1c8c50f8c9b16b5)))) (q (q (q (w 0x212c20b839f092e 0x2184429844d0cd6 0x322a425c5af182a 0x16842cc81f10bf6) (w 0xb7430f8b711552 0xe7c1dd86510c96 0x27ac4a28497187a 0x106c2b0873b0e7e)) (q (w 0x218c2c3884f10ae 0x144442f884b18ae 0x1f6428985150b5e 0x113442a80930a32) (w 0x15c44298861182a 0x198a2fdc85d1072 0x217a425c5b3062e 0x20f42b88ca10b56))) (q (q (w 0x12c452e84bb0f6e 0x215460a84950bf6 0x31aa2fdc5af0cd2 0x100c1ce483d874a) (w 0x16bc33385fa90af 0x16cc183865c8b5f 0x218e1d384168bf7 0x105252ecb9716f9)) (q (w 0x214c2d78a5d0a1a 0x215404988650a2e 0x6846214a5d90be 0x217c52e84350f26) (w 0x214c29487d90b5e 0x215404988650a2e 0x2976226849a90cb 0x5f404482151909))))))))) (q (q (q (q (q (q (q (q (w 0x125a554cb0b00c6 0xaec0c04b5b889a 0x9b46428bdb0d1e 0xf9c2ed83ff04ce) (w 0x217c21a84151552 0x219442985190fb2 0x1e4c42a80930a22 0x21542d7885f0c8a)) (q (w 0x24e432866910ca 0x15a22d7c62113b1 0x24c641864582ba 0x574589479390b2) (w 0x15145e588591906 0x127a3c9c0930f26 0x1552429c4f71442 0x320c0ae8569179a))) (q (q (w 0x1e4e3c988590126 0x2e1a432c9bd0651 0x320c0ae8bcb07aa 0x57442f8a6510b2) (w 0x1e4c42c80931906 0x21742d6883893b3 0x15942978bcb10be 0x320c0ae879313b2)) (q (w 0x273a3c9c8590126 0x24c3c988591906 0x24c641815d1622 0xe9441c49cf90b2) (w 0x15944e9885d082e 0x2164641815d139e 0x197a049c0930f26 0x12341ce47938c72)))) (q (q (q (w 0x15a427189d29073 0x101c30148598ad6 0x32c53c4407873a 0x273e13f8a1890bb) (w 0x2bfa4ecc5ab0b31 0x14c456c4a79884a 0x2c4e32986029553 0x197c1c1848d1901)) (q (w 0x2e5e244864296fb 0x14a46234bcb8cba 0x14a40d68c46982b 0x310e08c8180987b) (w 0x13e2623c3ff00dd 0x2940e14c57825a 0x62c3fd4c61804a 0xebc2564c6b832a))) (q (q (w 0x31de28b8c8698df 0x2dea640c13b1039 0x14a44ea4b7b8a52 0xbd443f4c8386aa) (w 0x145c4d78c7a990b 0x321e1aa8880935f 0x322e20c842907cd 0x320264dc34d0cfd)) (q (w 0x26d463d4c81827a 0x131c17a8c48936b 0x4bc099869e993b 0xa9e153867c9943) (w 0x31ea651c34f06f6 0x1a72655c343154e 0xe72098c131026a 0x1594656c5450a82))))) (q (q (q (q (w 0x32c628c8c4c995f 0x32ce43c85ef10ed 0x21d4006800b1039 0x321e64387da996b) (w 0x258265bc6210c11 0x32e61e4839310ea 0x32ee1e483cf082d 0x32d265ec51916b9)) (q (w 0x1b6c3be4cb5800e 0x33061a186f6997f 0x330e2268a0309f9 0x1662662c5ed1091) (w 0x21dc33385710c02 0x21e42f4887b0bde 0x18843254cc7882e 0x16642d185ab10fe))) (q (q (w 0x17a443d887d0ae2 0x332643c85ef10ee 0x19bc4338ad51751 0x173c1954ad59992) (w 0x220428b8ad49997 0x1cb439f8945198e 0x68420d85610e76 0x10c443884350f2a)) (q (w 0x21e420b85e910f6 0xa0c3fd4ad58962 0x21ec21384f515aa 0xa0e20b88790bd2) (w 0x12bc07a80ef1039 0x331e0a78a0695ab 0x3336663897b1039 0x16ac2cc866d0ae1)))) (q (q (q (w 0xf9456a8ccd09e2 0x10c42f788770832 0x21ec213839d08fe 0x21d465c84170bd2) (w 0x13c643c828310de 0x19b466486691101 0x6842b0873f128a 0x10d43ca84f10ff6)) (q (w 0x106c21888710962 0x17a443d828310de 0x21a2141c41710f2 0x220412f8529189a) (w 0x56433487db10ce 0xe7423f850f0292 0x12c4218842710e2 0x21d420a89311972))) (q (q (w 0x21ec2f4887889e3 0x11b2278c4f115ab 0x26bc4334c4d88fe 0x21f4347866f1102) (w 0x27ac1be8b5b0676 0x15843a2873b0e06 0x97c2ff8869036e 0x21b4664c41b073e)) (q (w 0x21bc14184b1075a 0x1e5421888711262 0x109c1ce8489086a 0x93a666c8751972) (w 0x32ca667cb5703fe 0x13c420a8ad5199a 0x31ac1a0893c89e3 0x219c43e87db16b6)))))) (q (q (q (q (q (w 0x1a1c335866702fe 0x16544348603170e 0xeb4436824f04be 0x17a42f7887b10ee) (w 0xe7443c84870916 0x16402d805510de 0x13c420683e507c6 0xe7c65c84b110ea)) (q (w 0x17c443c44f18506 0x13c4635c849127b 0x2d6c2268a2289e3 0x33462e2867a999b) (w 0x21e42f48b7710f5 0x2e1c2ca8aa299a7 0x19c466983e119ab 0x13c414184310cd2))) (q (q (w 0x17a443d85f11092 0x334e43c85ef10ee 0x17c4424866919a9 0x17bc43b85e910f6) (w 0xa0c20684f110f2 0x2eba66ac67107c2 0x17a443d8cb910ea 0x1bda5d7c87919aa)) (q (w 0x31b439e887f13fa 0x14a41a687b90aba 0x1fec3ed8773032e 0x143c093814f028a) (w 0x219c5d7839708fe 0x19a4338887d1102 0x12c443a8cd50cda 0x20741d6886d073e)))) (q (q (q (w 0x21e42f788770762 0x334c43884f10506 0x14d45f384ea8ee7 0x334c3b984871262) (w 0x17a443d8cb910ea 0x21e42f78877075a 0x2f341ce44eb8506 0x21d429ac4871262)) (q (w 0x31545ef47739972 0x17a443d8875072e 0x21e42f78877075a 0x10525d7c7730506) (w 0x13c627584f107ce 0x12c46644baf975e 0xeb443685f11092 0x13ac43785ef10ee))) (q (q (w 0x10c443882830ee6 0xe7424484350f2a 0x21e42f4887b084e 0x13c2141c8751972) (w 0x17bc43b8bbf0bb6 0x17a443d8283175e 0x16ac5df8be910f2 0xa0c5d785ef10ee)) (q (w 0xa0e43c85e910f6 0x2f42275c1ed0b35 0xfe41f344f188fe 0x1dce4dd84f687f3) (w 0x288424b48498aba 0x1640c749bb89fa 0x2f4643a8cb4975f 0xe0a5f4c4330ad1))))) (q (q (q (q (w 0x32e61b28cb58616 0x331612e8cc510f5 0x5ea664cb371689 0x8540114cd38286) (w 0xd945e840238112 0x2cc6694cd586d2 0x5f404e818099a7 0x336610881fe99af)) (q (w 0x5e40bd824300dd 0x29ae0968a6a8487 0x336e185831117a1 0x93a66ec3a50739) (w 0x6b43ea4cdf83c6 0x338e157829899c3 0xb743048a7b058d 0x339632d86630c3e))) (q (q (w 0x339e2538c610959 0x16842d181e3153d 0x2a9c1be4a9f8b32 0x277e4ef837e954f) (w 0x20ba674cb810959 0x28c0e34ceb81ea 0x7fc0ea822a99db 0x333c02b8aa3199e)) (q (w 0xfe61fc841699df 0x257c2564cf18832 0x2bf420c895f882e 0x3bc50d4afd875e) (w 0x33d60f98aa299e7 0x143a67bc1f505b1 0x70c1274cf98802 0x3d457e4cfb838a)))) (q (q (q (w 0xeb402d8cce99fb 0x277a67fc417082a 0x8440fd49df85ca 0x2a2a680c5990b42) (w 0x4f40c345a58b4a 0x34160da87c29a07 0xdf2683cbd3105d 0x2a6a684c3410356)) (q (w 0x3bc3da4a9b82a6 0xeb42d04d0b8f82 0x343e1d4839c9a1b 0xb5a680c3ad1a01) (w 0x7f40eb820f0536 0x33a42574d1198ca 0x344e13f860c99d3 0x111268aca551219))) (q (q (w 0x9fc1614d178802 0x160464f88fc8587 0x257c5a94d198afe 0x2a2a4afc3ad15ce) (w 0x167a68dc38b0aee 0x10d41384d1d875a 0x264e4c98a269a3f 0x289e07980ed1351)) (q (w 0x348600180090201 0x33b2691cb390889 0x349616c82d501e6 0x166a1d3c3a7159d) (w 0x10b41da4acf8b56 0x9e41a383249a4f 0x34ae2a0815c9a53 0x29e442c4d2d8ad6))))))) (q (q (q (q (q (q (w 0x34c61fd83e69a5f 0x1042699c3cb0769 0xf241da44118046 0x34de2da86029a6b) (w 0x1e6269cc0d70935 0x34ee45187ff0342 0x300269ec5eb11f9 0x1c38c4c0196ce)) (q (w 0x1a69fc9090016 0x20826a0c25704a2 0x350e447800b000e 0x350a6a2c44d16b9) (w 0x19bc14c4d43801a 0x12042384d478672 0x2c37c45018a02 0x20240068809000e))) (q (q (w 0x352e00688249a93 0x229c1128229000e 0x1c0058d4a9a9b 0x18845f74d4b914e) (w 0xa86150864e97df 0x353e0a681511049 0x83c15482cb0635 0x3546240846c8597)) (q (w 0x1fd2019c0330239 0x20ba6a9c5170a32 0x35564458151029a 0x1f663ec81a90f6d) (w 0x1ec26abc47f09e5 0x1f726acc7f3098e 0x2aba6adc88b0a32 0x10140c04d5d8276)))) (q (q (q (w 0x2aba6afc5450ad2 0x18841504aaf829a 0x358e07b8a0e9ac3 0x2d726b2c1f305b5) (w 0x196464f4d678a2e 0x11741ce4d6997ba 0x35b62ca865a9ad7 0x354c3f2852911d5)) (q (w 0x33a63378ce89aa7 0x35be2b38b1b0aa9 0x35c619c80a31a8d 0xe0a392c72514b9) (w 0xcdc1274d7386ae 0x35de0fb824e9aeb 0x5ec6bcc40900dd 0xe4c2aa4d7b82ee))) (q (q (w 0x354c5314d7d8722 0x35fe6be8b2494c7 0x360633785710b35 0x10e621c843f0739) (w 0x360e12d82551a91 0x17bc04981f51015 0xf5453f4d858be2 0x2e9a6c3c65d0cbe)) (q (w 0x361c32184890726 0x99c1368d48974f 0x362e01b811c9b13 0x36361c9843d0b59) (w 0x15726c7c5ef1015 0x1ecc3ff81b5192a 0x12c463682dd061a 0x18e4404865b0cba))))) (q (q (q (q (w 0x84c3314d918a22 0x1a2c3014d938b6e 0x364c49882130cba 0x2032345c5b71012) (w 0x18dc5564d958bde 0x366621e85649b2f 0x15c4107859b1b1d 0x18bc2db8663101a)) (q (w 0x363e1838662841f 0x2e8c6cacd951015 0x366a107c20f1b37 0x83e1078d490c72) (w 0x201a6cdc5ab1b29 0x20242ed8aff1b22 0x364640489310c06 0x83c6c8868b1a91))) (q (q (w 0x17c4406468b9b36 0x360c6cec7f91b23 0x1a3c158865c9b3f 0x9fc6004da18c72) (w 0x1fec16e844d0196 0x31f432e8811100a 0x18e43fe86670cd2 0x2bfc40187b3100e)) (q (w 0x36842ed8c6918da 0x83c6cd868b1b3e 0xe72107c8090cd6 0x12346b744418882) (w 0xf542df468b8ace 0x201232cc6590432 0x16cc2cd4c018a2e 0x28f62608a3c9adf)))) (q (q (q (w 0x10526cdc05902c1 0xdbc3474d9f8866 0xc0c16a4da39856 0x369e22688529b4b) (w 0x36a643f84c10f71 0x198a6d5c3d10b7d 0x13043e24dad8606 0x12ec47b4daf8972)) (q (w 0x1f026d7cdaf0fa2 0x20e26d8c8c9098e 0x15ac58d856707a2 0xf4430085ba9073) (w 0x53c0a981c28b77 0x36bc6d888d69b67 0x36d615782d49b63 0x36de47884bb0f95))) (q (q (w 0x36e63e784bb11e9 0xb6416a80a30535 0xda41b28d489b77 0xe445a289b29b7b) (w 0x9ac1328d489b7f 0x36ec19682d49b83 0x2974620860e9b87 0x16ec20b4dc5889a)) (q (w 0xf9c4994dc79a66 0x64464b4dc98722 0x1c6e36c871a9b97 0xea6e6c3150f11) (w 0x6dc4034dcf879a 0x2f424c0c9810f1e 0x2f426e8c26b04ca 0x1fea6e9c26304d2)))))) (q (q (q (q (q (w 0x132c0ae4b2f965e 0x2be42b54dd58ad2 0x376605b81249baf 0x27061a081af1381) (w 0x376e06d80e11039 0x37761c8839709d9 0x13c23a4c2410e91 0x2a428044f18942)) (q (w 0x311e02a8c468a03 0x29fa2f3c5830bcd 0x3dc5134a7f8b02 0x336e1808cda944f) (w 0x376a4c0c9811a75 0xd7c6694d3b81c6 0x2106006884099a7 0x359269bc42d1a6d))) (q (q (w 0xe545824d6581f2 0x7060e08d1a960b 0x1c523bcc3970ef1 0x1463347158736) (w 0x18a62be862898cf 0x20e267fc00319fd 0x29546c348398b02 0x320e0d78c829a37)) (q (w 0x40a6c3c1dd1b45 0x30ea07fc0ff000a 0x19c4674410389ae 0x32760da8c9c99d3) (w 0x17926d1cb571b8d 0x1aac03f4dc78476 0x14141f3407f8d2e 0x223c6a1450580b2)))) (q (q (q (w 0x2d6c31089688d57 0x350e012818c92d3 0xd94059813b1af5 0x4b46a24d7b8012) (w 0xc5f14d458a32 0xa42ca8cd897c7 0x377e6d9818e9bb7 0x349e20a8d270831)) (q (w 0x378617f82f917b5 0x7f614d800503f9 0x378e30f84470c39 0x346a6f2c13b1565) (w 0xa4c16d4d1b83ea 0x89c0e84de781da 0x37a614582931a96 0x37ae6788dc90769))) (q (q (w 0x26ea6f6c05b0d25 0x37be20a839f07b6 0x16fa6f8c1a90fbd 0x15a26f9c59b1896) (w 0x314c5594df592ea 0x62a6fbc0ed18a7 0x188461e4df99b66 0x38c0c44c3d869a)) (q (w 0x370e1068dc29bf7 0x70a4c6c98d0db5 0x33326fecd2503e6 0x3cc67d4ccd94c6) (w 0xae432e4dff81da 0x197415782d69c03 0x38161a686f69c07 0x381e005800d19f5))))) (q (q (q (q (w 0x382612882571a82 0x1c005800d0e85 0x37fc6294e0b921a 0x29744644c539bfa) (w 0x15c46f94dfd91b6 0x235431088d89c1b 0x384630084149c1f 0x102c5c34e138b36)) (q (w 0x106c3eb4e158c06 0x385e31a861c8faf 0x19f270cc5171165 0xb5a4dccc211372) (w 0x151457c4c2181d6 0x242431089109c37 0x188469f4911921a 0x2c00687431386))) (q (q (w 0x722488c911000e 0x15fc003800b001a 0x387e0fa8df29c3b 0x70a710c2871081) (w 0x120c3214e23801a 0x24a431089248c87 0x1fcc28f88e89c4b 0x38a6310887e9c4f)) (q (w 0x5a2715c029082d 0xce2026c04d00be 0xb5a02fc35f050e 0x38b601281ef1c42) (w 0x12ac25783c915d9 0x38c62608a5c9c5f 0x17a620cc410c19 0x28416b405f828e)))) (q (q (q (w 0x37ca719c28f0672 0x3c416b4e35842e 0x38e60fa82d49c6f 0x268e2ae89a30ded) (w 0x16dc5e5cbcb1b59 0x38f62f5880a9c77 0x38fe32e8b970cc5 0x39062b3821502e9)) (q (w 0x28e4551805b1c25 0x390e2b88e1383ea 0x342a722c27f0589 0x1ed2685c49501ea) (w 0x1ed2723c0ed01e6 0x1c3e3800b001a 0x1c3a34e498f8e 0x392e480800d0016))) (q (q (w 0x393600680070389 0x291c727c5f10e8d 0x394614482d4948f 0x394e2f985f11225) (w 0x4a43f24e558126 0x19742d58e549caf 0x17c47254e5984be 0x39762d58c629cb7)) (q (w 0x396431c8e5b17b5 0x3966132826b04be 0x392a5edc25f17b5 0x18bc32e4e5f8bde) (w 0x39862f888928c5f 0x224272bc1371cad 0x274c2b34e638bde 0x399e2f987169ccb)))))))) (q (q (q (q (q (q (q (w 0x1c734c5f311f9 0x3964189830d1cce 0x399c734800a9ccf 0x399e72c830d0626) (w 0xc347338e690019 0x91472e8e590626 0xc341898e1d0606 0xc4c1868bdb1cb2)) (q (w 0x1f02189c2651cb2 0x1f225edc0d7018e 0x14644164e598be6 0x340038739105e) (w 0x1c4174e678016 0x1e2a734c00b001a 0x1ba735c1ad0352 0x39b60c0817b00a2))) (q (q (w 0x1f5264bc137192d 0x1f72737c12d026e 0x3244364e718256 0x1e82739cbdb0f72) (w 0x396a73ac199033a 0x2c0074e7784ca 0x39a64768e689cf3 0x9ac17c8e771bc1)) (q (w 0x1c5a6f0c26504be 0x23f4005800d000e 0x37846318e549cf7 0x199c2b8826b04be) (w 0x34fe0068d3e9bc3 0x39f63d380791019 0x17c472583670705 0x24c73fc26504d6)))) (q (q (q (w 0xb1a6f0cde104be 0x4a46e54e8181ae 0x3a1624489909d07 0x3a1e172819b06f5) (w 0xc18782fd01f5 0x17a44794e898012 0xb1a746c8f11d17 0x1bc43518329048e)) (q (w 0x1532747c6bb0d7a 0x3a460bd817700d6 0x198a689c44d1a25 0x20e6273865f1072) (w 0x196a749c0db0319 0x1a2a74ac5850b02 0x2d12345c5670d06 0x135446687e30a8a))) (q (q (w 0x1f240cd880a9d2f 0xd5428f89b89d33 0x2c060ed8b009373 0x13ea431c15d10c5) (w 0x17a4469486590ca 0x24a74ec8d11d37 0x1e44014e9f96ae 0x3a8e4288ea18f3a)) (q (w 0x2f0a752c5210e1d 0x4f44d4434f869e 0x62a753c97b1787 0x289c0c64bc39786) (w 0x3aa65b18802944f 0x3aae29285210e21 0x36ea752c5251d49 0x7dc5d04ead8c0a))))) (q (q (q (q (w 0x1cdc0fa8e349743 0x38d671a859a9d5f 0x3ac617482e10d41 0x3ace20a80591351) (w 0x5da75ac1431351 0x4ec5034eb780c6 0x3ae610d832a940f 0x7a275dc7591545)) (q (w 0x6600c86990da2 0x2a8a75ec5290fc5 0xf946304ebf83ee 0x14943ad8ad69d83) (w 0x1bec26184c50a2e 0x2b5e1bd85af14ea 0x26a2761c3e50829 0x4cc3484ec5829a))) (q (q (w 0x3b262d5865c9d8f 0x35ba765c4e70cbd 0x1b143a94d6f83da 0x3b362f788ce8ea7) (w 0x3b3e12d82550d35 0x28c4768c24d0b35 0xf1c20b4ed3919e 0x3b5e219856a9dab)) (q (w 0x37d676b8df51b3d 0x23243ce8d8d0862 0x3b6646681a3033e 0x10e2664ccc91dad) (w 0x3b6e2b585670a82 0x1f8a76ec3e116ed 0x114a76fc79d1992 0x182c307871f0c4a)))) (q (q (q (w 0x34c2e681371942 0x39141928327019a 0x1bec4eb86ef0eb6 0x114e13f834306f6) (w 0x13f438f851b08a9 0x11c2e7869f09f6 0x24fc19480cd01a6 0x4dc35c86ef0e5a)) (q (w 0x115437d837c88ab 0x17bc46988cf1db2 0x21b441388b50bd2 0x181444f83430cea) (w 0x3b7c464445591a2 0x23340d1819f032a 0x19b422a88c68a37 0x146c3e044559006))) (q (q (w 0x114c468451b8336 0x21b446a8827116a 0x114e44f88030a36 0x28c4331862718d9) (w 0x19cc2f485ef11a6 0xb7433a88cd11a2 0x114c17287c113ea 0x21b444f888708aa)) (q (w 0x30c093818e88a7 0x391476cc32708ab 0x3b7e13f89d70dde 0x26ac5aa8ba50abd) (w 0x2b4419386f50e66 0x33c2770c8c70a2e 0x333c0018ee38052 0x25ec3e04ee5849e)))))) (q (q (q (q (q (w 0x285e50b8e449dcf 0x2342774c1e30591 0x2b441944eeb9d9a 0x232428b867f0b8a) (w 0x1bec37788c70686 0x378a776c6fd13fa 0x93c27e867b0b2e 0x105c10d85cf0b8a)) (q (w 0x3bb456884310652 0x1bf4377872d13fa 0x234c46383430df6 0x227c1a1837d0bd2) (w 0x172427d4de391a2 0x19b46f145c98cfe 0x3a9c3f14de39dd6 0x2840d881ab0f82))) (q (q (w 0x3a6a753c18d0316 0x378c753879d04c2 0x114c443889f11a2 0xdec76f86fa9bc7) (w 0x3b82776c3431dbf 0x3b9c4d44ee18686 0x93c722805705ca 0x286437981e30d46)) (q (w 0x30c09380a1064e 0x235413f818d0316 0x227c1a184531bc6 0x10f2379c88710da) (w 0xda434d4de397da 0x17a412f88d29dcf 0x94434d4eef91a2 0x2342778ccb904ae)))) (q (q (q (w 0xd947734ef38bd2 0x1bce77786f29dcf 0x28660f180c31431 0x1a4277ac1e31315) (w 0x10945a24ef781a6 0x19b4770889e9df3 0x10c40538eb29dc3 0x3bcc469897b0316)) (q (w 0x1bbc76c82c49d67 0xb941bd86fb13ae 0x3b844648eb30f82 0x227c1a1827710da) (w 0x3a9c130879c9d67 0x221c77988d31d66 0x3ace229889f0de6 0xa7405180a7031d))) (q (q (w 0xa7622986f31d66 0x23400983bd0e0d 0x19f41fa804108fa 0x59c0c2855d0abe) (w 0x1a944d5877d02d2 0xc9c37a86ef0d6a 0x1061a681290a52 0x23609b85170dc5)) (q (w 0x236214eceef0539 0xfd614e83bd8cce 0x159a229c23f02ed 0x8454a447d968a) (w 0xac415b811f0236 0x2a560ae85648de7 0x231a759c51918ad 0xc9c09b8ed98cd2))))) (q (q (q (q (w 0x227c1be86fb0dde 0x200c43688d504fe 0x11e623c862c9dc3 0x182c30787651316) (w 0x11c2e6869103c6 0x33406985fd0b36 0x24fc46988cf0656 0x231c2f485ef026e)) (q (w 0x1a3c33488d10ae2 0x9fc46c8827116a 0x1ae419e833b11aa 0x18b63ad86ef13ae) (w 0x39142c582070031 0x235c4fa864d1316 0x235413f88271196 0x227c19e833f10da))) (q (q (w 0x166c7798a308033 0x15bc0f1858f119e 0x4cc023832a8adf 0x70606680d30382) (w 0x15bc16182c905c6 0x18b430f860b0032 0x275c377875b128a 0x235413f86fb0dfe)) (q (w 0x227c19e833f10da 0x23442fe8e9a8033 0xb222c7c68f0cba 0x1d6c305856f0382) (w 0x235413f89d70dde 0x1e7425885528383 0x85c12c88d30cc6 0x3a722b7c8c904b6)))) (q (q (q (w 0x15bc34d462d84aa 0x18e40e0873b0c5a 0x27d4171858f0c3e 0x21b400c837f05ba) (w 0xcfc19d88d9048a 0x23344e8889f067a 0x2364770880311b2 0x661fa829d110e)) (q (w 0x23520e0c37d113d 0x21b4443827f07ea 0x1a9449f8ed88adf 0xfd446a8e450dca) (w 0x643e08e7305ca 0xa7446c886d110e 0x1c1a00cc803113e 0x1241f5c47507d6))) (q (q (w 0x15742af80cd01a6 0x26ac49f8ba909f2 0xc9c37a86a50e66 0x231c1db88c9026e) (w 0x22d429e8c2b0a8e 0x200c41388cd1196 0x4a4542458f8a22 0x21b42c787e30382)) (q (w 0x11c1f541c19006 0x15742af80cd01a6 0x6141958ba909f2 0x1ae4377872d1356) (w 0xfae09b86fb0e02 0x12419589bd1751 0x3340698691008e 0x13222c7c137030a))))))) (q (q (q (q (q (q (w 0x1cec27c855d0896 0x163c35d86b9143e 0x7343898a0b11aa 0xb9c17184e90d32) (w 0x232c45a82dd13ea 0xedc083886d104e 0xfac1bf889f026e 0x151c46383b71192)) (q (w 0xcf43f1853d1856 0x22d40e0833f0682 0x21b441388cd1196 0x7062888803113e) (w 0xedc46483eb06fd 0x14f46158547118e 0x209c46688cb116a 0x3a0a1dbc2e50a22))) (q (q (w 0x1f8c1a081290f02 0x640e087c1076e 0x236443688870ade 0x146c401889f053a) (w 0x235200cc89f1006 0x3b7c46a41c18cce 0x6414e88d90cce 0x13742b343b785ca)) (q (w 0x25ec5e143eb98aa 0x30c50b444b940e 0x1f04172818d15a2 0xfd446a827f0896) (w 0x227c00c886d110e 0x1326225801887eb 0x63c12781271d71 0x391416180c303c6)))) (q (q (q (w 0x1bbc1de88d504fe 0xb941bf86fb13ae 0x1324443829d0f82 0xef64368019113e) (w 0x10e4042848b0301 0x6d446485670ad2 0x1e74466844b0f82 0xfd419d83bd1d4e)) (q (w 0x2c9a1dec019113e 0x235413f83270cd2 0x2b2c0e043f58cce 0x2364436818b024e) (w 0x1bec3778019053a 0xef43f1834106fa 0x10e20e0c89f110e 0x13262b3856909be))) (q (q (w 0x3a9c0d7879d1192 0x6444f88cd0382 0x21b20e0c3bd0fc6 0x7043e081a7076e) (w 0x221c1de87e30682 0x34840af41c1913e 0x10fc0c580a11342 0x23344e98531031a)) (q (w 0x640e0829d11b2 0x23445d18ecc876f 0x95412d869b0c72 0x62c0b88022877b) (w 0x234c211879d082e 0x12c46d8841b077a 0x1c044d5855d0abe 0x23240da851106fe))))) (q (q (q (q (w 0xb9422587c10a8e 0x704436844b0f82 0xa7446c889f0032 0x231c59384fa8033) (w 0x10541ed88870cd2 0x270420d829d11b2 0x1bec39681c10a22 0xd0446481af06fa)) (q (w 0x227c44380190fc6 0x1bec37783f48383 0x7041db879d1a12 0xd0414e88d910da) (w 0x227c44380190fc6 0x1bec3778aca8033 0x24cc68b84148383 0xede3a4868e853b))) (q (q (w 0x3bbc00c43bd8ad2 0x168c54e82c28033 0x1bc456543f583c6 0x163e2f888d08adf) (w 0x6600c862d90a2 0x6d43f1844b0f81 0x4bc7634691835e 0x3360668ef68e27)) (q (w 0x1d9676b8b3715fd 0x15aa3c0c5ed11a5 0x15042a2815d15fe 0x15ac2a28afe904f) (w 0x1b340f04a178ad2 0x182c23c860e9463 0x1a84366876903c2 0x2ce456944798d32)))) (q (q (q (w 0x1da622185688d9b 0x1592542ce731005 0x17246554a9d8962 0x23444638517026e) (w 0x27f437d872d0cda 0xd0c0d1837b0dfa 0x32aa684c8c9110e 0x17144684d178436)) (q (w 0x1bbc4fe83290cfe 0x6bc59f86fb0dfa 0x1f0422587e3164e 0x23244638517193a) (w 0x2c9e33688870686 0x235a74dcbb70f81 0x23646848803164e 0x17042c481e0964f))) (q (q (w 0x3a9433d864d0e96 0x1bfc26289fd128a 0x29d42d78ad70dfa 0x3a6a2e0c1a306f6) (w 0x221c1a188c9193a 0x6d42d7474b8032 0x235c46487c11b62 0x1d2c2258ebc95af)) (q (w 0x23542e088031192 0x232c44388c90686 0x23547078ad7116a 0x221c46c8343164e) (w 0x345c51c444b91ae 0x231c46785c1826e 0x221c468866d0bde 0x1d2e46480190346)))))) (q (q (q (q (q (w 0x232e46c862d1006 0x1f044658bb70031 0x232e46b844b05ea 0x312c6f986010eb1) (w 0x75c67685710e6e 0x33dc6dd82d501ce 0x18b400c8eeb03ea 0xb7417a87c11196)) (q (w 0x3242225c8d70896 0x23242f788cf0d22 0x231c469851711a2 0x1d2c401866d1de6) (w 0x236446488870c5a 0x172419446918896 0x10ee21d84408b93 0x17bc4678ed31471))) (q (q (w 0x17d400c844b0883 0x2144348857111a2 0x112e44f858f1d3a 0x1bbc49f8979064d) (w 0x4dc1be86fb0d72 0x233c3338e428d23 0x112c46880190bde 0x3744d4444b91a6)) (q (w 0x2144779844a8e97 0x232e10c8b9c8897 0x198a225c58f0895 0x25e618485b109d2) (w 0x2b5e15582b105a9 0x3634593c4311d75 0x112c46685e911a6 0x112e468801903ea)))) (q (q (q (w 0x2f0a5cec5330ad1 0x112c4674d099bca 0x163c42888d10bde 0x233c7218eae8897) (w 0x199c2b888d10bde 0x163e31680190896 0x199c2b885e90881 0x642c788d10896)) (q (w 0x7ac6dd44418c5a 0x150421e8a168897 0x45608a80888b1f 0xaac0eb86f305a5) (w 0x16ac12f8b8c85a7 0x294448946f38606 0xb9c1bd4915922a 0x3a7617387da9a2f))) (q (q (w 0xdfa753c44d1531 0x3ae64eb8eaf8df6 0x3af6497851711d1 0x1db41bd86770c9d) (w 0x3b362f789189d8f 0x1832769c0791029 0x17bc3a3460d889a 0x1e40494ed98e2e)) (q (w 0x1fb42f487ee9dbf 0x1a5c35881389dc3 0x1a5e2f889208273 0x248a358c5ef1241) (w 0xe2424f4eef8be2 0x17a44724ef7870a 0x3bf6171837e9df7 0x24a77fc5f30125))))) (q (q (q (q (w 0x2da45c84f018be2 0x35c3544b6981ae 0x12c44ea46a98df6 0x3c1628b867c9e07) (w 0x23c2783c5e91159 0x1e43d44f098bd2 0x3c3625c855c9e17 0x1eb2787c59b1229)) (q (w 0x17c44554f1180f2 0x3c5628b87249e27 0x1ee278bc5ed0f99 0x1ef2642caa5190a) (w 0x1eca56fcaa515be 0x3c6624a8e730196 0x393278dca390125 0xc3c32f4e4d8016))) (q (q (w 0x34fe4848d3e9e3b 0x3c7e3d682e70f29 0x1e7a790c1c305a9 0x2052791c7af0a2e) (w 0xd544944c019802 0x4ac4724f258fde 0x148c3884f278fde 0x91c19545238a4e)) (q (w 0x1e43cb42478592 0x12e41738c488a4f 0x3ca60f88dba9893 0x1bbc795c2490651) (w 0x32aa796c37d0df6 0x198a124c1370492 0x35c4374f2f8b56 0xfcc6024f31918e)))) (q (q (q (w 0x3a02602c6790cfa 0x1ac04449dd93ba 0x3cd64ee837e9e67 0x38845c64f378346) (w 0x3ad60a38eb49e73 0x39e279dc34f1d55 0x58273cc007001a 0x22279ec003000a)) (q (w 0x71c7904f3f806e 0x313e2d18c4e9e43 0x3d0617d828b1841 0x3d0e0a38143105d) (w 0x3d160d781b70f19 0x197a7a3c0dd0df1 0x1a6a7a4c30f0c66 0x3a743f94f4b86be))) (q (q (w 0x2f441738e0a9d3b 0x1c00687389e9b 0x343954f4f8016 0x183a7a8c00b000e) (w 0x238a7a9c27f089a 0x3b227aac9230a2e 0x17cc4544f578c66 0x1b1e36382f69eb3)) (q (w 0x1c1a7adc6330cb9 0x65c3ef4f5d8892 0x3d8628c87de9ebf 0x13f27b1c5db177d) (w 0x209209ac13507ba 0x8dc7264f65828e 0x3da603c87a69ecf 0x1e327b5c2651c39)))))))))) (q (q (q (q (q (w 0x1caa7b6c1970342 0xd9c65a4f6f8bd2 0x3db4670878e9ee3 0x3dce2f4890499c3) (w 0x1f9a7bac1971699 0x3b4c3d74f778326 0x396e1b48e5a9da7 0x1af437886a3048d)) (q (w 0x17b439542478d76 0x3dee2f688f29ef3 0x22b2785cf0b101d 0x1ef27bec7cd036a) (w 0x1eca7bfc1a3033a 0x20b27c0c1a3036a 0x20b6006800b000e 0x3e0e0ce81970f61))) (q (q (w 0x3e0c3d981a90fa9 0x3d464828f509f07 0x1e72416c8df1059 0x39e27c2c7c10366) (w 0x6cc3c64f878f46 0x24ba735ce6b0f62 0x1fca7c4c7d3098e 0x14a43f74f8b8a52)) (q (w 0x12ec46c4f8d9252 0x9bc7a84f8f8fa6 0x3e2c4974f9184c6 0x85c62e8bca9f17) (w 0x317617f81d7041a 0x3e4e0d081b30f65 0x3e4c3c7819d0f15 0x3e5625d87c89f27)))) (q (q (q (w 0x3e5e3e681a90fdd 0x2fa7cccad71b75 0x2fe0bb817d091e 0x3da27cdcd151081) (w 0x36441378f698be2 0x24fa7cec24510be 0x217a7cfca5d13ce 0xda42294fa1848a)) (q (w 0x186c6478bc088a7 0x164c30e46138c26 0x194c2cc4c8f8cba 0x16546d64fa3894e) (w 0x323c3088fa30946 0x184630982d71b4a 0x31e416884a30b41 0x186430a8bc10cba))) (q (q (w 0x12b2308c6130c22 0x19c0bf46139872 0x1e7c09b87968c2b 0x105a63cc18500f2) (w 0xda46224c8f8c02 0xeb46478c9e988b 0x3e8e2f48920991f 0x2f2a7d2c1490a1d)) (q (w 0x2ab27d3c3031c06 0x346420b84ad08fe 0x3ea62c38b53075a 0x184a7d5c2451269) (w 0x2732309c3ad1a32 0x36ac5de8c5b1d82 0x346464f8c3912ba 0x3b066f98587075a))))) (q (q (q (q (w 0x3442309c5870c25 0x3ca2688cc651c56 0x99479c4e2b83ae 0x1662794c30314aa) (w 0x75c71d4f398b02 0xeb42564e3b85fe 0x2c0038e229f5b 0x12bc1e484f29c47)) (q (w 0x356c44444f38956 0x184618186109ab7 0x369271dce3b1e51 0x39e2794c00d0386) (w 0x6847b687a31972 0x3db62f887ca9cf3 0x2f2c7d7c2b90ef5 0x1fb27d8c5ab1d92))) (q (q (w 0x247c49087a7187a 0x30f62f88eef1126 0x36b2599c0dd1665 0x12145244dad8b56) (w 0x3ac61084ab023e 0x29545d38dba9493 0x2e340fe8dba974f 0x2d3449f87e483fb)) (q (w 0x36ee10b859a9843 0x1fa47a741f183e2 0x324c31884ec9e9f 0x18466d68ec90c22) (w 0x186c420839b09e5 0x99407b82d70516 0x32a472d838289e7 0x3caa72dc26b0c37)))) (q (q (w 0x238c353834d025a 0x1d1444989230fda 0x39ac531855d0be2 0x13cc6d8866d1cb6) (w 0x155c3088f9d04d6 0x128c27644f39ca6 0x27646498fa70912 0x15c46d685ab1d92)) (w 0xc23 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,117660227911766),(13,103375185313602399407587400),(17,936858134101762188),(25,7969898747490334834823),(32,20771215915279992755492794126762762269),(38,703177750375228977241928114187),(47,6899906541816393212043),(63,19948973277228446670471174),(70,309514329630138465305336471574),(72,156547503123621811077211596800598703620128),(73,1425454),(77,65289816507438526236926088),(95,56826155056903920744022156),(102,117570471175457090184601610),(127,963870386419859607),(129,1121529362753708233),(138,8006823760835212615820),(152,122407096840658888262115334),(154,12765628834200420605963),(156,1825580289944514897476308764278790),(165,707150362641645626),(173,981886983952629915),(174,125359426797777),(178,16913408201),(182,8301904128513366237320),(186,8154433764214355206280),(223,282280554095039643588122443794),(224,11843327642267988451354),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,194620672491619),(244,10847144907794660253702),(248,127008761110697),(253,819750800968704134),(254,599232499111769452597506064552),(255,1035927981128999046),(256,1035927981531652230),(260,1026942225236975816),(263,9335174030106943537182),(273,10994736874783114616842),(277,102266125508746),(289,66498447057536491931697290),(291,86742604520875811462660118),(292,37782289463144991374442527),(320,11289668611578937106450),(321,14564114486),(322,2312442300355490579888528234397714),(330,1135039612819472587),(331,1089973376620331187),(332,1089971177462849682),(333,1089973376486105234),(334,1080987070703943824),(336,36574286124867380446691360),(339,14020088496554242416693),(353,11437499272096421175334),(357,1116998273120755879),(361,57128534202868601499861136),(393,139104932995265),(398,9150454358654328406168),(423,123617277192009961460531234),(454,1121515068766748853),(455,14794739153262386675778),(464,623996742093014362358575358152),(467,16174882951),(475,1139544860908986556),(478,1139544861244620988),(482,127243279833567804797796360),(483,132506990485703),(492,65289669010057027776749704),(495,1486246156249423882),(501,1121528813669064924),(506,576930535424586147048366473271),(508,119860392149130),(515,72846340947973834312122568),(520,8301971692952667431052),(540,1026944424327389329),(541,1085492868750647441),(542,1085492869623087313),(544,117660630597718),(549,73146875104243433854066857),(553,869289846375661716),(554,10670530583),(555,12470512453668838203410),(572,4125806661722910743014263376384913609589063714),(574,1026944424864219289),(612,1026944424863801489),(629,1044962122311000233),(632,119861331779735),(633,343045006045216553547777624529763090309167),(640,133055739748507),(642,121509726740635),(653,963817603619627039),(657,123314123386407213708361757),(659,837748699420811295),(666,125359158403272),(668,1117027414004408500),(680,1135030266232520860),(681,12987016787981636993041),(695,15385102504420222361626),(696,1982691),(697,1884387),(698,136355079839911),(700,1621353595046060072),(711,9187564041576979865757),(712,16174858385),(722,164714113796514690470278985388312387207174),(724,13282160193960348811304),(726,1135039612752363721),(727,309521584070535900715876286496),(732,1117024664621465768),(733,128108541386920),(734,1117020816129196200),(735,1117024664621220008),(736,4685689757393031021134186086137887),(739,69293514628534381390676508779802746962),(740,63145348290970494991996903881989120026),(748,13429734148749316948012),(751,93696068076206599713513494),(753,138554573168812),(754,131957301805228),(755,138554371711148),(765,1121530463137489065),(774,13651113095329869389874),(776,41875732786451984580565994208918691992),(777,9150666051479267893398),(778,66497856833785376934101131),(781,869295894427836463),(785,13872496542212319518776),(787,16175030477),(788,297140974714950986839901093940),(789,2515308503280075497729613917339700),(790,14362722390),(791,1139547611231748280),(799,1135043461982863540),(800,1117027414004367540),(801,1135041812513841332),(802,125359426863316),(812,131957033476281),(832,8458074324795364698291946002014234),(837,1103505618395398300),(840,455617246170867498827846516767),(841,126458200146054),(842,14499438098204019736582),(843,16643981359),(844,14315123789751604543522),(845,963869287847886934),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,3449143),(850,3514655),(851,3547451),(852,11843201539279130345503),(853,837768498281513018),(855,3547417),(856,16643981415),(857,3416349),(858,3514653),(859,3547421),(860,3383583),(863,1121530462063755417),(864,3547423),(866,14647165183078376472610),(867,2434136759790973803798492227059736),(868,14499591248083033849922),(869,14315123807345938333762),(870,1085497268072161446),(871,102816082608267),(872,3186983),(875,2150183021712667094620374800023562),(876,3350827),(877,124829265238709666251997271),(879,13959880839),(881,29319845686869884500394006),(883,3547447),(884,12550660235),(886,3350841),(887,3383611),(888,3416379),(889,75264524651099022461124776),(891,14020088512500852293692),(892,711649014735487006),(897,3547457),(898,3187015),(899,2028448957264014187361744988487686),(900,3285347),(901,12876277769596593307714),(902,3318091),(903,14942313105852063088706),(904,15052993570294320398402),(905,117570471193471488694116358),(906,9335174029561080512725),(907,1035908187906162790),(908,1089951383434608754),(909,2711851),(910,3187027),(912,1860035030454681622),(914,284755528881373903497283764246),(915,3514711),(917,1080944184179867760),(918,3383643),(919,2842911),(921,3514715),(923,1044962122311065775),(924,702641815480746012),(928,37782916796570231252451357),(929,1116972981198831736),(931,80273610948714),(932,1941713),(933,64684283546847403920375894),(935,15503802503),(937,2271899778577775211286597128749090),(940,7896143322233626288267),(941,3383667),(942,3416435),(943,3449203),(946,1121521666641600657),(947,136902151209113),(948,132506252443793),(949,26296350451642499535708185),(952,12987548277609457188896),(953,1589821252104241226),(954,309519768837001462063827255318),(956,15101173958),(957,136902151209143),(959,1715919842378825750),(960,131955757334575),(964,106115422945437),(968,14757656497436332810258),(969,1139547609419415733),(986,684627416971264024),(1003,623996742093014362358306898001),(1004,6420169582762187407393),(1019,11585118278274758623261),(1035,1121530463137759433),(1036,13959946379),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,1121521666642124957),(1044,1135006073687965820),(1046,981883686357368922),(1047,1008886590141939808),(1048,7822338331537795268742),(1050,837771247530205330),(1052,136904298659993),(1054,136904701657289),(1056,1026919683100868776),(1058,13960323211),(1059,7121285487298574753916),(1060,29319845736440270149992480),(1061,1121523315305160857),(1065,27808651550416138681237526),(1067,1067478470241165512),(1068,1139547610225058000),(1069,127008761110663),(1070,2332704912893443004169322554933273),(1071,1966254),(1073,1026944424327323783),(1074,27808651491857247890653210),(1125,1040455771153162409),(1160,76171477310752275358351477),(1162,1966310),(1176,125359158403281),(1177,1654985),(1178,16108011694),(1179,2629919),(1180,1445673074652561430),(1181,9150621011629736509529),(1182,12214255663),(1183,10551947470165694996502),(1184,13758972049),(1185,238048629948448),(1186,3449209),(1187,3088705),(1188,4464634540573453647904),(1189,1026940026482163865),(1190,29319698112917294823981078),(1191,1855591904638074912),(1192,36574286124865180886564896),(1193,8486484160886587252763),(1194,2892063),(1195,3088695),(1196,614471),(1197,100615380738099),(1198,74962256293719262832951494),(1199,127008895590550),(1200,125358889926854),(1201,13758980294),(1202,125358554357905),(1203,1026937276897755275),(1204,309521584070549424160954171448),(1205,127558852329607),(1206,86441553801713007995387935),(1207,708131022280062442320593084447),(1208,8855139778499468304443),(1209,1704007),(1210,1026942225639629000),(1211,1302675),(1212,1121523314298642585),(1213,10671562887),(1214,12987016787981636935697),(1215,14698463371),(1216,1008911880251637793),(1217,896295497529737232),(1218,15101116561),(1219,8523422688884410474671),(1220,118209782210714),(1221,11437526296992653131814),(1222,124829892846855582105927767),(1223,1441220604597854264),(1224,1135043461982617785),(1225,14430052502),(1226,11806208973589243494429),(1227,2629947),(1228,1445688469694595114),(1229,309514328670813196232205615135),(1230,8154325639884241059904),(1231,559606930624056423382736355374),(1232,123709018415257),(1233,309521584070576447957808676896),(1234,16175079640),(1235,14429708441),(1236,963850593868234838),(1237,3514721),(1238,2892097),(1239,37782510941179012280967200),(1240,1031448022679232632),(1241,132506252411081),(1242,37782916774043986845720608),(1243,37783396492986988710068253),(1244,37783211917454912755327005),(1245,27506309415048039130251290),(1246,2842939),(1247,2580767),(1248,3579082725450198769693),(1249,1134987379708313724),(1250,6862904954082770862138),(1251,1026944424931451089),(1252,1139536065151606993),(1253,139103523578072),(1254,127008023118026),(1255,34758831188952051053969430),(1256,139103523578009),(1257,1139536065151606984),(1258,3579082729848245288992),(1259,3383607),(1260,1121528813870399686),(1261,27808651491859996736749594),(1262,11843201539279130247199),(1263,2398324448454615703574),(1264,2810167),(1265,1292563883072208918),(1266,3449175),(1267,2810143),(1268,26599578080260235488083990),(1269,3383639),(1270,3088727),(1271,2547999),(1272,1292563332980850710),(1273,16107421726),(1274,9150548936445525671993),(1275,1040432131183337622),(1276,9150593984536427307062),(1277,2892119),(1278,3416445),(1279,9150593972441799458873),(1280,1013409981985161270),(1281,32039338462675541940060166),(1282,9334975834338937225364),(1283,87421711753363),(1284,102815008759955),(1285,1139547611231617208),(1286,986407080079573139),(1287,824241204979908742),(1288,127558852468871),(1289,102815008735371),(1290,14429905055),(1291,1121521666642018461),(1292,50478224155869445255217178),(1293,120407194779795),(1294,74959267578856266007511130),(1295,3416411),(1296,2842967),(1297,1544785255830536218),(1298,15503909072),(1299,100615985381462),(1300,12765664863547799822362),(1301,1135030815182258288),(1302,1135013217291862062),(1303,1139547611231748312),(1304,213862125977699),(1305,1843405),(1306,1044962120432017583),(1307,8412728724089906725062),(1308,127005875364010),(1309,1666430276136091730),(1310,4464634531228745654297),(1311,1134992872366907451),(1312,8486340029205837258813),(1313,8929061886975671803965),(1314,864793938631483456),(1315,95667310641286),(1316,7969961814929762910361),(1317,8265123215508995563547),(1318,1085494518286459016),(1319,972895731307430035),(1320,1966183),(1321,134702658117778),(1322,16711983288),(1323,842274297670213779),(1324,1080987070435475600),(1325,1425521),(1326,12618090910408166268950),(1327,15033172015),(1328,15033811040),(1329,1135030266030686301),(1330,14698545357),(1331,1080987070167130256),(1332,15503851655),(1333,94905289007702009469853725),(1334,14430109831),(1335,118208171557017),(1336,1116998273120780461),(1337,1715907196183052320),(1338,37783211921949166198521888),(1339,309520072027714081350872203293),(1340,1121521666642092241),(1341,3039543),(1342,87421711728787),(1343,1080992019110232231),(1344,138554371571884),(1345,14698373279),(1346,7896026205551489368087),(1347,19647258443769736931311642),(1348,869296994879168658),(1349,2028404384168011861222355525255174),(1350,1693481561117065272),(1351,13872496542762679066649),(1352,9298275992726473170974),(1353,3088755),(1354,1026944424864317652),(1355,1116998267818156087),(1356,13651153631026661179442),(1357,8265127720761850642528),(1358,123709823778905),(1359,571996609764109550677930729494),(1360,12483649674),(1361,102266326794378),(1362,1116976274834137143),(1363,2398346977998295793690),(1364,1139543211977171160),(1365,6863008486290155315225),(1366,132506453704913),(1367,118210050646163),(1368,10671570967),(1369,100615985512595),(1370,3121467),(1371,11806925119050203201568),(1372,1441218405574565920),(1373,11745411115),(1374,11744403495),(1375,7084261359569871495198),(1376,11476918411),(1377,19647258430258388293386262),(1378,68916704763853643288092819),(1379,1008893187614048303),(1380,102266326794395),(1381,11585073225236054728730),(1382,1103514963975757970),(1383,1121528813870399654),(1384,1302555),(1385,1085497268072218825),(1386,16107618358),(1387,103916131229862),(1388,132506252443864),(1389,1396207697464320022),(1390,111832427540413526741770338),(1391,1116998270905163831),(1392,15503851721),(1393,8412728725739308417174),(1394,123709488177302),(1395,15503909066),(1396,1026944424931451080),(1397,7084252354570109820987),(1398,1026942225639637192),(1399,8412710711340798976150),(1400,132505581207753),(1401,1080969475833266320),(1402,74962293209726508034818248),(1403,1103507267595632840),(1404,1026944424662982860),(1405,864795044787683484),(1406,125358755201159),(1407,1121521666642092236),(1408,1116998273120706712),(1409,12987052816778589241376),(1410,9298280542513911234761),(1411,6789090952341408063623),(1412,13872496542762007986201),(1413,13959913611),(1414,75264635363109006095352008),(1415,616566683083154481839636349067),(1416,14564327625),(1417,9187582063123053093072),(1418,132506252296390),(1419,8486326530506415587462),(1420,14698143883),(1421,15101264077),(1422,1117016417008984216),(1423,10671579283),(1424,106115490046121),(1425,12953518253),(1426,15101296841),(1427,596755108909013901132481028262),(1428,13288824971),(1429,136905573990569),(1430,1121528813870399703),(1431,819750800297426998),(1432,10551929440923711389721),(1433,828762948898070675),(1434,27808651491856696322809878),(1435,123708816728209),(1436,127007620407462),(1437,1292599620488855608),(1438,1121520016703504534),(1439,11806479192865420607517),(1440,1544788004408262688),(1441,29319698144468883111936022),(1442,1026944424662892697),(1443,1441218405574377497),(1444,9298244508218461757648),(1445,26599578080272879938953242),(1446,10551803340134145040406),(1447,86441553801710807428620317),(1448,5756068777307792465944),(1449,127008023134358),(1450,12765709902292852490266),(1451,11745444009),(1452,1558359826454241362),(1453,12618090910408166268998),(1454,29319845736440270149648410),(1455,35063091961364546388115530),(1456,626472622171585122908373622984),(1457,12550660253),(1458,14698143901),(1459,1544765462205054998),(1460,26296202859679909463449626),(1461,16926990841650492131721238),(1462,15906504909),(1463,1085494518957400233),(1464,139101174431901),(1465,1715924790516842528),(1466,1855594103661363232),(1467,16175079626),(1468,9187577559523492823249),(1469,37782510927659966457446429),(1470,76171514204262965718819000),(1471,16175079622),(1472,1089990971155439762),(1473,1121530462130856089),(1474,14905428604010761609222),(1475,1135039612819472588),(1476,109413756493959),(1477,1121520017039089872),(1478,8486331036855090659496),(1479,1562802403186180128),(1480,10551929453568162258970),(1481,100616656699542),(1482,1585320401054523424),(1483,1135041812513890484),(1484,10588976081698453446681),(1485,1121523315976634537),(1486,123709756670109),(1487,1121523315976364201),(1488,127008761045127),(1489,1121530463808970968),(1490,663627),(1491,5111783787408652625982233968566452),(1492,12765561280205473407007),(1493,29319845722928921377816598),(1494,36574286156395326617550880),(1495,111611101757579),(1496,1121530461929537689),(1497,11437373169657520209951),(1498,73752592536779443454320793),(1499,12282224793),(1500,1697892797673570336),(1501,15101239504),(1502,127008090284242),(1503,1121528814205984976),(1504,1121530462130938039),(1505,7895922622209901772886),(1506,9187573055923462799573),(1507,10671595659),(1508,16175079644),(1509,623997044361371742119478616244),(1510,14832763085),(1511,5050916748228279694518374927663136),(1512,819754099772031030),(1513,14429708423),(1514,4464580488581832179744),(1515,596758433233301074223644999712),(1516,106398090135931332912742422),(1517,963853886832238615),(1518,127008090284179),(1519,1117015867454570701),(1520,127000640020519),(1521,981886983818403975),(1522,1094475876803010707),(1523,76171514199764864455123152),(1524,15101296785),(1525,101167352135849),(1526,9187573055923462873301),(1527,37783396492986989851140125),(1528,138554640236752),(1529,1292583676697788442),(1530,101717107859615),(1531,1035945575999668358),(1532,1035945575999668363),(1533,1292568831210225696),(1534,284744042757759830836367278102),(1535,37783396492986988710043665),(1536,9298140884736309698590),(1537,1302551),(1538,517249969260297448407461202620828797698114),(1539,14462751814677760114728),(1540,13651113095330674655303),(1541,12282224775),(1542,7626953570371634206016490371997718),(1543,10551929440373620023313),(1544,1855549571292463129),(1545,1292599617871151129),(1546,37783211944479808718897181),(1547,8855306451275415355536),(1548,15101206702),(1549,1103507267192979656),(1550,118761685434451),(1551,114857140314784724117061689),(1552,86446239585456102966550550),(1553,3579082729848245288989),(1554,127008022683795),(1555,127008760471591),(1556,931039717331005828323848421448),(1557,1139536064882999453),(1558,9187577545775973195927),(1559,1040456872812536020),(1560,1878069771875745884),(1561,8929206035155875692742),(1562,1094493471136735379),(1563,1085494518957547718),(1564,74962256293719262833090758),(1565,1089990971088363721),(1566,5111781311526581473572255529893935),(1567,111838699131638170830815282),(1568,1544798451580682290),(1569,66498926812511039862808716),(1570,8412584596254762442891),(1571,111611974123661),(1572,299610809352780439751368302624),(1573,127008761258150),(1574,981904030141407378),(1575,132506989699153),(1576,1558296054712647751),(1577,828762948495466634),(1578,1085492869623152852),(1579,12765561280206010277917),(1580,1085492869623152855),(1581,8929264583050610270409),(1582,9298280515572252205225),(1583,1026942225773822109),(1584,116009685147786),(1585,8560329705972183711912),(1586,8929061901822569136274),(1587,8929264565456209174663),(1588,1121521666105204940),(1589,12215238710),(1590,1121521666105114777),(1591,118761685434503),(1592,623997044361412295409798979800),(1593,1121523865061171353),(1594,11806479192865622130720),(1595,37782510941183410327478304),(1596,708167595791243854139286085654),(1597,1441220604597854240),(1598,1139547610493149365),(1599,1121529912375042229),(1600,6715331001493094449206),(1601,563003285641371677),(1602,1116992773347090489),(1603,9297978754048064987190),(1604,1121528813870309581),(1605,981899631020613770),(1606,9298280541963282972876),(1607,132506655146199),(1608,5050916748228279694518374927654944),(1609,1135039612752437449),(1610,194068164837408),(1611,86441553675610017862246425),(1612,1094493471136465043),(1613,14020088505352482938909),(1614,4464548965583463874585),(1615,127558852821207),(1616,123615100291544634567647238),(1617,114859759342597481028821024),(1618,13624402059),(1619,13288857739),(1620,106115221594269),(1621,4611978784841578840090),(1622,1026944424931295389),(1623,8412728726288929980573),(1624,3579078226248617910301),(1625,15436529718),(1626,106115490029721),(1627,13651153631026661310546),(1628,106115020071065),(1629,1777865),(1630,29319808829438021958082586),(1631,115157858681792632854347863),(1632,114852565094406981989965883),(1633,470969905621178990970151087914569603039238),(1634,1080970025656000566),(1635,120407194804371),(1636,1026944420635943057),(1637,11585037204685372932122),(1638,41875225666765077449196669880588877850),(1639,1035927981598785670),(1640,14020088509751536091179),(1641,990894734506696851),(1642,7121294492848293650486),(1643,990895282651816076),(1644,1049465169229701254),(1645,869296444452053046),(1646,1040456872476901575),(1647,11745443879),(1648,711654512695975969),(1649,1103514961828012178),(1650,5050894460773731803735194545209366),(1651,972895730300936330),(1652,968382784086392978),(1653,67707778714526292569571424),(1654,98416425255046),(1655,8486340043504388104326),(1656,14631354506),(1657,120410952949907),(1658,837770147750035591),(1659,1040432681274695830),(1660,8080619775119255486618),(1661,96217066455174),(1662,125358755274887),(1663,968388281309192331),(1664,8523413693779313803398),(1665,87421711728779),(1666,8043465016613079097377),(1667,8265109706362737213536),(1668,7896030709701208490070),(1669,7932816107608877383704),(1670,127008761372838),(1671,8523422700980582056135),(1672,599232499923435199039578226834),(1673,111829918476942290041921591),(1674,15369437304),(1675,11806461178467179749408),(1676,15369691238),(1677,75264635363083714307678375),(1678,127558852731046),(1679,8892272001414918930600),(1680,963870386017198219),(1681,72544072581561033482879120),(1682,828762947891486858),(1683,1085493968396435590),(1684,11585118260682304167978),(1685,1026944424931369117),(1686,1026944424931426461),(1687,1139547610225058009),(1688,121510666264714),(1689,1049465171377447046),(1690,1035947225669755014),(1691,136905372827849),(1692,12617969311018801094687),(1693,716156463526002742),(1694,15436914801),(1695,1089970077414260850),(1696,1026926829993582727),(1697,11208482951),(1698,284755528844466903999347687453),(1699,56826413423925238221193362),(1700,810742502202261534),(1701,864790096045736000),(1702,58035339234529919429312576),(1703,7084391984856363483200),(1704,995415378779332754),(1705,1135026963334570077),(1706,8264857502583775559738),(1707,9150593986187641815192),(1708,9150287705671201398812),(1709,8265123232005697019962),(1710,118208171581587),(1711,1013422628717961364),(1712,309521584070576447957808644128),(1713,7932924197847889428614),(1714,968374537145409671),(1715,37782510941183411468107802),(1716,9187519004480523149459),(1717,8412683687543608770707),(1718,9187577554024525258919),(1719,1121523315976298665),(1720,56826413423925238221193367),(1721,106115422945461),(1722,102816082608283),(1723,127005338452103),(1724,995390085313699978),(1725,58337349292467098156687504),(1726,1135028616763613340),(1727,1135030815786868892),(1728,127558852501670),(1729,1085466477988134942),(1730,824250551633797150),(1731,9335151509361906786461),(1732,1085466476847177758),(1733,7969898747490334834833),(1734,9298244507668705976521),(1735,1121523865061089449),(1736,10603585566),(1737,136905372663977),(1738,15436333086),(1739,9335174032310597877969),(1740,8892357587952868196564),(1741,8043694749126906568850),(1742,11678236702),(1743,15101149329),(1744,9335174027362191507637),(1745,8597218683922435883142),(1746,1121502422369714342),(1747,34760011924705551143452694),(1748,9150404799260976144438),(1749,1117024664621293736),(1751,1117015863091470423),(1752,1117015867252736089),(1753,986380138286637190),(1754,1103483076057931942),(1755,1008889886528970839),(1756,8929233021562488823895),(1757,127008760996006),(1758,7121294485151041167390),(1759,1085492869622997145),(1760,1085473625149259806),(1761,8929075413172348158121),(1762,34760233285634986286137366),(1763,131957301805227),(1764,14631379082),(1765,10551785325185745502233),(1766,1121502422637977753),(1767,896308694488260742),(1768,1085473625283657782),(1769,869294795721416758),(1770,1026944424864325847),(1771,1026944424528707788),(1772,7969822201690302128264),(1773,128106460790951),(1774,1008925627905581208),(1775,986380138286596230),(1776,139104396050625),(1777,75264598474125008059506897),(1778,100615985537171),(1779,1094475325906346131),(1780,4929100957977402469016370397888576),(1781,1035947775425069190),(1782,1035945573516140678),(1783,62871484833978003927744538),(1784,7084252339176946802713),(1785,9150666051479267508390),(1786,1026944424058880145),(1787,101167351980179),(1788,120407731724422),(1789,100615985512601),(1790,846818694760842776950768074774),(1791,824254949747777674),(1792,1121523863249158325),(1793,9187523484988258820246),(1794,114852565094406981989916701),(1795,8412526041763293757574),(1796,125357279051951),(1797,1116991675178483832),(1798,9150675063626660118694),(1799,9298249001915302977622),(1800,16175145162),(1801,8892371099299224150191),(1802,1135039612819472525),(1803,8966135550450710519986),(1804,9298023757610624966720),(1805,8412728729038313152669),(1806,124806650757288),(1807,74962256293718160435437736),(1808,8412557571359201657000),(1809,1026919682631073959),(1810,9298249016208954138736),(1811,9150566931049000927325),(1812,9150404784419448447030),(1813,8929264565456276480169),(1814,68915671629080378624761991),(1815,8412710711340798935190),(1816,103367622207080622914215958),(1817,6936818046012461760659),(1818,1117024664487215270),(1819,968375087236792467),(1820,1040432681274720431),(1821,5111783787408689519474229879693486),(1822,126454441320478),(1823,9298280542513306992820),(1824,8302007716804031750297),(1825,8929309626191696027823),(1826,11437499272096421175318),(1827,6752224486891466080280),(1828,810742502202212376),(1829,98967590600810),(1830,1026919682631098536),(1831,80273610948655),(1832,828762948898177171),(1833,1884207),(1834,1884334),(1835,981870484633411611),(1836,126454038126616),(1838,75264524642109965081100456),(1839,98967590600807),(1840,12482723887),(1841,126456320319546),(1842,1139536065151566024),(1843,564568365803622983227350941789),(1844,1008905284121591904),(1845,702645114417979425),(1846,66498447197157976588845200),(1847,711654509138894875),(1848,6862891406993494630427),(1849,963870386016215063),(1850,1008885483583037465),(1851,1085473625149341743),(1852,477896845173195353846318374943),(1853,1035926881885814886),(1854,86871083139119),(1855,1139543209829400623),(1856,11437373169657520111647),(1857,10551803352778528759833),(1858,1135043461982658745),(1859,11806208974138932191257),(1860,9187311814154826997899),(1861,131956428595296),(1862,16107962464),(1863,710595718614070529746301829142),(1864,5111721883152100232445456947511441),(1865,10671562899),(1866,16711983320),(1867,8302030247994227081244),(1868,8486213926217247629345),(1869,963870936242241560),(1870,9150404801458388541468),(1871,11409891374),(1872,963857191340261423),(1873,963865988373282902),(1874,122408351372412926619615298),(1875,111830250545370408986271794),(1876,963873135131279390),(1877,123315045737123898500644930),(1878,6863017558368784269427),(1879,226503757856800),(1880,123617129618052973334986786),(1881,12765583798204147130397),(1882,7896048723000072126550),(1883,6936682921528617214091),(1884,170978420654112),(1885,64685206095739516358090918),(1886,9298276025712023183453),(1887,1040433780249149575),(1888,614091408353112912568786419863),(1889,14698545291),(1890,64684431147823790384267350),(1891,8357145076113027251948350610014240),(1892,1121530463808970936),(1893,1121530462734844057),(1894,136354877866091),(1895,1085485170021490774),(1896,1044962122311000235),(1897,1134993977180651567),(1898,132506990543049),(1899,15101264017),(1900,126453636219014),(1901,1026944424595398801),(1902,132506252435661),(1903,11677196305),(1904,16107405340),(1905,119857975738503),(1906,1035947773277888682),(1907,7896075762190894997590),(1908,1396207697397170198),(1909,15436791894),(1910,393702715667657787947958591520),(1911,16912449583),(1912,7896075754493575372886),(1913,14362222678),(1914,11437733493362508881970),(1915,188022327369750),(1916,1026944424662933657),(1917,131956025942106),(1918,1441187618577784864),(1919,1425511),(1920,1425515),(1921,8006323827735697784864),(1922,14020088509750865256508),(1923,131954281111616),(1924,15033311328),(1925,1080950781652107311),(1926,12987052816778924843040),(1927,131956966441126),(1928,1116971880478531615),(1929,12885426223),(1930,309519770017737215563647942678),(1931,131951596265496),(1932,6715326495140123959319),(1933,127005875322926),(1934,1121530462130839705),(1935,9150404794861318774800),(1936,828762946549137542),(1937,9298140877039728304144),(1938,9298239962829606625341),(1939,8855419025868774957083),(1940,41376846236095309287021411958709633158),(1942,2398346977998631338010),(1943,1121528813870317752),(1944,8043744286519219970071),(1945,936861432972189832),(1946,26296534905579585044480031),(1947,29319661151888348744564767),(1948,127008962789574),(1949,20771215915288153484462613428554760226),(1950,981886983952621703),(1951,936859233680498828),(1952,1094492919233421465),(1953,8264983604474263158880),(1954,702640713217089569),(1955,55314186107630342338822174),(1956,1121529912375025817),(1957,64684505060910222651138134),(1958,74960116241692341310070841),(1959,810742502202245148),(1960,1080962878159519856),(1961,111829881506892948957519927),(1962,1135026959979126877),(1963,9187573055923462537397),(1964,126456722620463),(1965,1121529913448792245),(1966,156546505898354161178027518096747805097990),(1967,7084252339176946802719),(1968,7084252339178893434944),(1969,9335174030110903369933),(1970,58035339130936131205513280),(1971,125356406562984),(1972,9664061471),(1973,1085492317719527592),(1974,10200932376),(1975,1080944184179867755),(1976,139101174407321),(1977,16108003435),(1978,10551974491763392094230),(1979,8264843959342521901073),(1980,1080944184179867695),(1981,131956428505135),(1982,8855301930079440609313),(1983,864774697848676383),(1984,711652310518341665),(1985,711654513232846881),(1986,7895891089862395871265),(1987,810742502202146832),(1988,9298275989428407902297),(1989,9298275991627162722397),(1990,9298239962829606887517),(1991,9298122867041077305433),(1992,869293695404482672),(1993,711652313672720417),(1994,8486186877131357364311),(1995,8855139800492855271457),(1996,8929075414271926919334),(1997,6789212565475876470904),(1998,12953305135),(1999,284753715345052498618726211606),(2000,1966127),(2001,16643981425),(2002,8117553796212875042955),(2004,132506655056022),(2005,16108011567),(2006,127008090284182),(2007,1121531010343166133),(2008,623997044361412295407449866423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10546d6c3e51e41 0x186c6d88c3c9cb7 0x155c279861104d6 0x3dc6ef82d88c23) (w 0x3e743398c670c22 0x234a279ce5309e6 0x2342308c7cd0976 0x12ec443461b9b6e)) (q (w 0x13cc42f4c3d8f76 0x9bc7d044f3848a 0x7e469244f389e6 0x2edc2794d259e42) (w 0x16434944f39f3a 0x39de17c8e769e57 0x3e842798fa785fe 0x3ece0a78ab289e7))) (q (q (w 0x63a7dac0ed0319 0xcd60fc82db066a 0x592282c3fb0a09 0x3946854fb78cce) (w 0x391e0718e469a17 0x3e4278cc2bf1e31 0xe546c64f9184d2 0x380e17e8e029b1b)) (q (w 0x39026bdc1db1af5 0x16dc3794e418622 0x15ee2bd87528de7 0x102169c2b105a5) (w 0xc0c5e54041832e 0x218e1c988628ea7 0x2dea5e5c3951b7d 0x3ec471d4b7b835e)))) (q (q (q (w 0x30c3924dbf8606 0x298c69f882d0d36 0xd6c1ab81891cd6 0x9bc33885570662) (w 0x36fc6d88fa70706 0x155c7ce866f04d6 0x36fe2798265048a 0x62419a8151141d)) (q (w 0xe0a19ac0f7155e 0x38c18081890662 0x3e7427983351b7e 0xcc6122885f1ca6) (w 0xe144608b5b1169 0x305c1ab8dc2866b 0x8fc13944f38706 0x4fc1ad8de5017e))) (q (q (w 0x2fe18082f905fe 0x3d42557c12d1979 0x6cc3dd4c178bda 0xbe460b4cbd8f2e) (w 0x3e847d38e7e982f 0x38ba198c3311b7f 0x1a9c19345018a02 0x1d742e34dc38e6a)) (q (w 0xcc452f45c7943e 0x39fe1cf8b7e9c77 0x23ca7d3c0c91699 0x37dc6924fb18bd6) (w 0x15ac5dd84ee9a4b 0x16fc5fa859a9bef 0x13cc17f80bf1afe 0x9145418fab0ae2))))) (q (q (q (q (w 0x54c7bc40bf9c76 0x19cc7d98c670316 0x249205fc0bf1f56 0x17b47c842ff8bda) (w 0x305c1c1835709e7 0x2fd605f826304d2 0x305e1ba8bc71a49 0x32a46bf84331bed)) (q (w 0x2edc5fa8fab182e 0x38ec1c1823d017e 0x2c647d98f7897eb 0x13ca5facc0b17ea) (w 0x2fe05f8bf505f2 0x4fc27c851f1e9d 0x38c40618189024e 0x11343b689eb0e5a))) (q (q (w 0x382c416869b1612 0x34fc4148e491222 0x13e25fac2dd05f2 0x27ac3968e3108aa) (w 0x147c22686f70efa 0x3924705882d0d36 0xd5c7a78d3f1052 0x2fd41c1833b06b6)) (q (w 0x2edc13582651506 0x1db4218898c9507 0x20b434d84c11612 0x34fc72489111c16) (w 0xe0c16e82f904ca 0x38ec05f8bb704d6 0x70c2ce8716931b 0x218c1ea83c90016)))) (q (q (q (w 0x26942188df7072a 0x38741ba8de50be6 0xe5611e8bb704d6 0x32a46bf84311bed) (w 0x2a0c4c68bb7072a 0x26321cace3b017e 0x396a1c0c3950702 0x143a1cacfb30862)) (q (w 0x302c1ca486388fe 0x26364318566872b 0x9ac1c08e770729 0x1e3205fce3b017e) (w 0x2d443d943818332 0x203c0c887ee872b 0xd641ab8e0a9507 0xd641ab8d3e96a3))) (q (q (w 0x305e5a2856a97eb 0xe061ca81910701 0x159c654c4df18a9 0x38ee5888df69a4b) (w 0xcc452f89a50862 0xd5c7254e5b9f42 0xc041c1823d04d6 0xe7c3bf867c9f23)) (q (w 0x10c42b48a370a22 0x77c19d8ed30c42 0x49426f84b10186 0x2f2c16980e70076) (w 0x29847c88375056e 0x3a841228331047a 0x9bc13585f10706 0x2fc7d08e5b0602)))))) (q (q (q (q (q (w 0x20b2169c5f1123e 0x1444299867d197e 0x269421884b10ad2 0x3b9c69f88291222) (w 0x3c421bac33b1972 0x8f4530837505a6 0xc041378383101a 0x3e8413585f11cb6)) (q (w 0x2fe1988245017e 0x3e6c003800b1e51 0x2954323835718ba 0x1d4a169c23d0606) (w 0x1972180c1d7042e 0xc0c15582b90de6 0x1d4c2d581fc86eb 0xb4c1808fa106ea))) (q (q (w 0x91405f83030ef6 0x38ec2b540bf9b7e 0x3e8473b838283fb 0x3bdc45a43019642) (w 0x234426087ca86eb 0x15d456b8e4a89bf 0x2eec5a48a37047a 0x24046c684310ad2)) (q (w 0x9ac2f88a5f1ca6 0x199c19883011f42 0x95c04940bf817e 0x15d67d189268603) (w 0x1d4e47985eb11dd 0x1dfe44384b91115 0x24a000c0010f21 0x3e9c3f747919c3e)))) (q (q (q (w 0x246a416c7cd101e 0x2032443c9230bde 0x17bc48b49119b0a 0x97c049491b923e) (w 0x261c17c8382946f 0x95c70f857f1c3a 0x3ddc40342f984a2 0x22524c3cce10f42)) (q (w 0x2362416c8d3105a 0x2452590c8f90972 0x317605f809305f2 0x1fb265fce631125) (w 0x238a6c2c7eb0bde 0x28da6dfc8e10bde 0x1f3205fcc5d017e 0x6443f34a839506))) (q (q (w 0x35666ac87e698bb 0x3b02225c1d70895 0x327c68686130422 0x184e09483268423) (w 0x6443f84e3b869a 0xbe442f4e5b8f9e 0x2c6c68742f9922a 0x10c45124d0f895a)) (q (w 0x39541988a611cc7 0x2fe04982f9017e 0x3872702c51f1c09 0x36341ce4e7786ca) (w 0x2fa296c52d0a5e 0x2e3205fc2f904be 0x6943c742f997d6 0xe061c083950faa))))) (q (q (q (q (w 0x1a6c70584b91cd1 0x234c25c88f2872b 0x1dfc44c4b8d924e 0x2fae28c88e88eff) (w 0x2012750c1e31545 0x3952760ce6f1cae 0x3c4648a8ed384be 0x154a794c28f1c6d)) (q (w 0x89472645538342 0x3e461498e369eef 0x1ffa506c0f11419 0x1e627d3cf7f1f02) (w 0x17ac4564fb38366 0x6d43dd4fb99152 0x3c458b4fbb9106 0x16c20a4b17851e))) (q (q (w 0x3efe0758a0e9f7b 0x2dce28b8b731e09 0x3c1616d80ab18c9 0x65c3ef81431ec9) (w 0x1d2a6a7cd4f0ffe 0x38c7a3474b81d6 0x53409f87389e8f 0x3d967d987bc8e73)) (q (w 0x1ef27e0c0b10235 0x6343ef80e30352 0x3d7c3ff4fc3827a 0x12e425584409ebf) (w 0x1d2c3da4fc58962 0x38c3d8474b8142 0x3d1c3da4fc7827a 0x3efc3da4fc98142)))) (q (q (q (w 0xe7c396894e9f7f 0xf6c4a7c9bb09fa 0x17e45ea4fcb8d26 0xc7a2fccc950ac2) (w 0x3c840e781d3020e 0x3d844504bd59f7e 0x6bc0d187d49ec3 0x68c4054f5f9ebe)) (q (w 0x6d43d84fcd9152 0x2edc7e1813d035e 0x3f3e0d186f89f87 0x3f467af8d4f0286) (w 0x16927e7cfcf1049 0x13ec32880130092 0x1b043968945127e 0x1cec39f833f067a))) (q (q (w 0x4dc2ae8c9d0e8a 0xf8c5ba45a585ea 0xe8c27c839d0e5a 0x12ac256844708b6) (w 0xacc08c831e96eb 0x30d416d80ad03d6 0x3c414984691f22 0x18743338e849fa7)) (q (w 0x5340a887429d0b 0x22a42f788aa9fab 0x3f660c58d949faf 0x27ac3968c5116b5) (w 0x3f6e226855d0e76 0x3f6c28b866b110d 0x3f7648d8eeb0972 0x1ca7efcdbf0cde))))))) (q (q (q (q (q (q (w 0x98412a8073884e 0x13ec1ed841500ba 0x8a42ae873b0e5a 0x248a7f0c12b0a32) (w 0x3f8e2f7866b136e 0x98401d84850239 0x12ac5ab8c3b08e2 0x3f5c7f1893b01d6)) (q (w 0x246c6c28fe10962 0x155c05f8e550452 0x3f7c7ec8009122a 0x2d5c12a800a9877) (w 0x3f6611485ef1202 0x3f645ab82551cf5 0x245472a822900be 0x17e6df866f1876))) (q (q (w 0x2d6c304858d1225 0x1cf44f5875b0b8e 0x1884226855d0e76 0x3bac443891b0a2e) (w 0x30ee25c8eea8b1b 0x145c6b0458d8b1a 0x30126b0c8871236 0x171c2af88ff117a)) (q (w 0x221c48d85170c42 0x1bf438089fd1356 0x12ac2238fd706fe 0x358425884c3098a) (w 0x3ca416e80f10bea 0x2fc7ee8bd50cd6 0x36fc337805f122a 0x20346fd87ca80bf)))) (q (q (q (w 0x202c6fd87c88987 0x24fc5a384c30bde 0x297439487030d82 0x280c4a744c38972) (w 0x203406a80cf026e 0x171e01f85ef106e 0x202c4a7c1371f95 0x30c0c785c7168f)) (q (w 0x3f6c22685150986 0x12e465f8fd71236 0xbcc1bf44c38882 0x3016609893e8b8f) (w 0x1f226fdc80d0f96 0x37ec2f7880b180a 0x30167eb80c301d6 0xdb405e854902fd))) (q (q (w 0x31dc0058d85110e 0xf8c12a839d1962 0x33026fdc41500aa 0x1f2a660c9231eaa) (w 0x114425585a51296 0x20dc09b8b5d088e 0x114645e890111fe 0x14646c2836d076d)) (q (w 0x18f422883b78a22 0x27f466082550016 0x109c55685610e7a 0x17bc4808dfb0836) (w 0x188434045a59326 0x2902340c3430a2e 0xca4245833b02f6 0x111c2e784ab1c5e))))) (q (q (q (q (w 0x23f409b8b5d1752 0x954005863d076e 0x1a9c3968681110e 0x15843a2873b0e7a) (w 0x37ec20d8427155a 0x4dc2d288fd1226 0x31944c981eb1222 0x130c4c48009180a)) (q (w 0x17c65f8e55122a 0xede48d80bf1fae 0x95409082fb0015 0x7ac2d2c2610076) (w 0x3f146328471090a 0x1f2c340c0eb1326 0x12c400485ef1202 0x1a0449d4911898e))) (q (q (w 0xedc258891111fa 0x242ab80bf0986 0xede48a8e5500be 0x3f5a261cb610739) (w 0x2d86443868198ee 0x17bc3e54cc18972 0x4dc5ba493b9276 0x17bc47e880b16eb)) (q (w 0x24045ba880c9bf7 0x145c49d80eb1bf6 0x131c25889890aae 0x33042208b61110e) (w 0x17c33380bf197e 0xd0c5b943b7876e 0x2ab476a4b618c42 0x2d865b0888696e7)))) (q (q (q (w 0x17bc559894f1019 0xedc76c8cbf0972 0x17c05f8441089a 0x253c5598b46929f) (w 0x32fc48d8ed9089a 0x2fc22084b9076e 0xb7456e494f80be 0x2514325864f0b12)) (q (w 0x157439d873f0eb6 0x225c44d85170c42 0x2d847eb45899122 0x246c07880bf0b12) (w 0xe5c21384c28b13 0x2d5c144884095bb 0x11746c280b5015a 0x2b74228839d0a32))) (q (q (w 0x24045598993101a 0x3f5c12a80f10bde 0x84c2254451817e 0x2b41448e7b168f) (w 0xe7422e84ab0916 0x114447e899315ba 0x9541158cbf1236 0x3c448a805f0b12)) (q (w 0x2fc72a83b717aa 0x95469f4451929e 0x162672f8e7a88bb 0x7ac12a893b05f6) (w 0x3f140558f051c6e 0x2f540788451098e 0x17c2ab80bf129e 0x114648a8e55076e)))))) (q (q (q (q (q (w 0x11024a7c2f51611 0x199c02f8cbf1982 0x2f5202fc0bf08a2 0x3954228805f1fa6) (w 0x1a3a02fc0bf076e 0xede14d82af0556 0x221a02fc05f1b7d 0x17a228c91b1346)) (q (w 0x11645564b618ce2 0x24045bac693082a 0x23f45ba4cc18bde 0x392a5bac50f1982) (w 0x1f2c6d68b3304aa 0x9540064cc18bde 0x23f43e48dad1666 0xbd42258b751982))) (q (q (w 0x11442d7851105ba 0x3f5c65f891b0686 0x245402f8b611caa 0x2dd2660c887017e) (w 0x3ac7e283e509fe 0x11045068bd51276 0x330425884b9098e 0x17c48a8557017e)) (q (w 0x2ab420b44ff96c2 0x2dd61a0832896c3 0x19b402f866909fd 0x2ab4207405f80be) (w 0x3f5c1aa8d8489ff 0x51c6a98451110e 0x36fa228c05f017e 0x35846df458d8b1a)))) (q (q (q (w 0x16345ea8f2905ba 0x1ef2228c0bf08a2 0x3e243e78d59136e 0x30ec25580eb0f86) (w 0x17c2ab80bf028e 0x30ee22884c70962 0x30ec2c6874b0955 0x131c25c84b100be)) (q (w 0x26dc6c2458d88a2 0x3f5c6df891b110e 0x2a42398fbf028e 0x2fc22884c70b1a) (w 0x3b62228c67300be 0x2c2a2c6c15702b2 0x320c6c2474b8836 0x30ee0a488871fae))) (q (q (w 0x36143108a3f1829 0x246c4438cbf1fae 0x163461d8ed9028a 0x29d416e8a48982b) (w 0x24ec31083430a52 0x221c65f8fd71b0a 0x131c2ab81491236 0x12c405f84b90882)) (q (w 0x12e42208a0d1db2 0x11442c68c150962 0x3f2a228c05f017e 0xd344d1458d889a) (w 0x29263358450941b 0x36fc65f8cb11b09 0x305652480bf1fae 0x17c60a813d1db1))))) (q (q (q (q (w 0xedc0ef8500982b 0xdfc16e82d70536 0x30142b087450e06 0x1a4c20d84270e92) (w 0x36fc65f8fd71616 0x2fc60a8d9b02c2 0x292448a845100be 0x12e450a84408a03)) (q (w 0x39ec05b85a4980b 0x95412d891111fa 0x24ec049893301d6 0x56c6cd81611ca6) (w 0x12e42638441180a 0x155c05f85010962 0x1406524805f122a 0x16960048495144d))) (q (q (w 0x246c65f8d451b09 0x4ec2d284411b7e 0x140405080a91f8a 0x169605f8a4900be) (w 0x11046df858d1235 0x29240548fc5024e 0x17c28080a1017e 0x1a1c1308e6c8b1b)) (q (w 0x1a1e5eb85db0d0a 0x244620d8c950ac1 0x95471b82dd0d0e 0x16347298fd70126) (w 0x2a47e285a502b6 0x140405380a1013a 0x114402f8915017e 0x27622886691492)))) (q (q (q (w 0x3cac76c44518cde 0xe4c1cb87d68a03 0x161416e899112a2 0x2a430e82d70c3e) (w 0x199c28080a70142 0x245405f84410972 0x11442b9809d00be 0x221c3408cbe8a03)) (q (w 0x3d047c4458d9b7e 0x1d2c4d745a59052 0x16946df8cbf1fae 0x2f5412d82550b1a) (w 0x3954333850100be 0x2fc2288915013a 0x16367428e3688a3 0x114405380a9186a))) (q (q (w 0x15cc04e805f0a02 0x1e2a02fc09d0cda 0x352a04ec1b7036a 0x17cc7e644518346) (w 0x2fc049818b0a03 0x6bc39c45a580be 0x632340cd4f02a2 0x60c41281b51f92)) (q (w 0x17c343cb1f1f86 0x3f422d2c5a5017e 0x24a39ccf5f028e 0x17c05f85a50a02) (w 0x16961f0850e8a03 0x36523a5c0bf1fad 0x17c0c5874b0346 0x1f7c0d687988e97)))))))) (q (q (q (q (q (q (q (w 0x9844c047d79e8a 0x155c05f874b0d0e 0x17e48a850100be 0x140640481a3114d) (w 0x17c343c6b11231 0x113e2278f5c8d63 0xc9a3a5c4351d85 0x1c0437a837b12b6)) (q (w 0x256e1f08afe9277 0x264612782131eed 0x2b8a4d7c28b1c2d 0x2926212815d08b6) (w 0x2b8e5728d6b15c5 0x3c8416d80e3063d 0x74c0e781c3038e 0x132c26884c295cb))) (q (q (w 0xe842c082948987 0x10c426984c28743 0x16042c186028987 0x3016353832897ab) (w 0x343260acf391871 0xeb45ee8ce70392 0x30e622d8bbc97bb 0x19ea61dc8cb1c55)) (q (w 0xf8457c4a7394e6 0x2a1678c8a849983 0x1e2a6a9c0c316a5 0x6c43c64d598356) (w 0x3bc64c4d61834e 0x35666ac87b09933 0x35ae3d481b10f99 0x366e0e181cf1be5)))) (q (q (q (w 0x36b653481c914d2 0x1c6044823f00e1 0x196c16e861f14e9 0x8342cd4dfb8cc6) (w 0x187270bce5d0b56 0x272a246c481091a 0x8a46674e2b95f2 0x397e1f384189c5f)) (q (w 0x238a742c9050739 0x17a47a84ed59df6 0x35666b08d589df7 0x22aa6b0cadf10d1) (w 0x17a43e64f059e0e 0x24a7a2c7cb1e73 0x6543c64f5d9546 0x4dc27c4f77833e))) (q (q (w 0x3efe49f872f1f13 0x201a7e1c5e91201 0x39d67c987c51cea 0x24a7c9ce791cd1) (w 0x68c4554fc584c2 0x2f1c4124fc991e2 0x3f460db87a69f97 0x1ffa7e9cfc91019)) (q (w 0x3f663ef87bd0322 0x22827edc19b0f61 0x6d43e54d059a0a 0xbac54f4fdd9156) (w 0x3a1c06389389fbf 0xe441c9854c9273 0x3f467e888f09fc3 0x1e827f1c6331745))))) (q (q (q (q (w 0x27604e87c50362 0x15aa7f2c5b71b1d 0x28c41a4fe7887e 0x2c3674a8b0c906b) (w 0x2ea2602cc050f0d 0x3f6a5d4c1a3171e 0x16046314fdb832a 0x23c2631c57f03b2)) (q (w 0x6544034fdd9fba 0x3d7e7af88a30fce 0x4724f1c9e30309 0x2d327f4c0b101be) (w 0x228a7f5c34117f6 0x39d27b2c09d1eca 0x13444e94fed84ba 0x3fc61738bd69fdf))) (q (q (w 0xdfa4b8c9711159 0x9bc73a4ff3990a 0x224c2f488949feb 0x1ecc0d387d49fef) (w 0x372a7eccfd91fb6 0x2f545f34dcb8256 0x381e0038e069ff3 0x15aa537c13f14dd)) (q (w 0x7dc2d04ffb89aa 0x8a40e243b38766 0x1f540d5878e9ffb 0x1fbc0d788f29fff) (w 0x23dc0d18812a003 0x21c40d187faa007 0xb5e27882d6a00b 0x110c7bbcf771ffd)))) (q (q (q (w 0x2ad43fb44438ad6 0x3c40e247f79c0a 0x2a1a55ac2db1aca 0x33dc16d82dd04ee) (w 0x2a143fd4a8783ea 0x2f544ad4a859ce6 0x3e6a4adc431082a 0xb5c30e4d658516)) (q (w 0x16dc1328d6505af 0x19b432383030cba 0x10540018d309c0b 0x4b44324e7397ee) (w 0x279e4f3849e90cb 0x39c27cdcae90ac9 0x2732738c185127e 0x12046874fff87c2))) (q (q (w 0x3cbc15a86429a1f 0x18c0bc46439746 0x402615a8318a00f 0x402e2d5820d1b01) (w 0x31ea21bc4371ec5 0x36d432f4f638df6 0x15c42d0500d85fa 0x7e60fc83b1201f)) (q (w 0x13542b38d0f0955 0xa2471b4d0f81d6 0x293e0788a4e9c6f 0x105453483e50e31) (w 0x31be07c8c6ea023 0x198c32f85b51835 0x404e04282749837 0x36d617e8db51d91)))))) (q (q (q (q (q (w 0x4056001800901f9 0x25e23b80970e0d 0x2e8a23bc46716a5 0x9045df47078c6e) (w 0x42c04781848483 0x4ec38c408f818a 0x1fc4681897b0312 0x20440da87cf035e)) (q (w 0x2f1c38c40c58346 0x31406d80e10217 0x6bc40887cf0fe2 0x1c62062c1a3036a) (w 0x34fa80bc0e101b6 0x17b4430426984d2 0x4066137892504ba 0x6cc3d580c5115e))) (q (q (w 0x406e5e390170f9e 0x1fc40d690190f55 0x406606288af2036 0x406e188830b1a7d) (w 0x1eac12e8f9d10c1 0x22bc80c88110342 0x2dc1344f9d818a 0xd465c8d3e84d3)) (q (w 0x98c134901b0236 0x6840cb87ab0fe2 0x3167ce80c5115e 0x314134c18d1021) (w 0x67413440c59f3a 0x3167ce80c50f9e 0x6020b8c1710111 0x2fa447a4269810a)))) (q (q (q (w 0xf244c24f9d818a 0x23d476d8f9d195a 0x32b27cec909018a 0x23d448485691622) (w 0xd947045019818a 0x10940ae848b1cda 0x23d42f6809304a2 0x40644988f9d018a)) (q (w 0x2f2449250199212 0x2f2606288f52032 0x35ec1d38ca70e31 0x32b41e4826b1a7e) (w 0x406449282651792 0x204406288f51212 0x1f3c7ce87ab0332 0x2f266968566874f))) (q (q (w 0x31447a8909074e 0x30bc6908dac874f 0x242405f85eb122e 0x102420849178bea) (w 0x2eec48b8aff07f6 0x3b5c5f48977031a 0x31447a89090866 0x6943d58e5b1022)) (q (w 0x10263e783a70fe2 0x1eac204826f1249 0x1f3c1d387f1034a 0x15a44ba8414874f) (w 0x23d45e589090ad6 0x23d421883a7018a 0xe7c3bc43a7818a 0x24942f4891e8813))))) (q (q (q (q (w 0x26821d3c3a70823 0x6ac3f88cad0856 0x22bc06288f51212 0x3b5a48bc7ab074e) (w 0x63480b8051022a 0x31447a84330316 0x33243f84115922e 0x242408a8811032a)) (q (w 0xe9c45780c511ea 0x24242644115922e 0x45608a80c511ea 0x1eac0cf818b1021) (w 0x245e1d388af022a 0x4ec09e897b0e31 0x20440d587f1122e 0x22bc08a87ab033e))) (q (q (w 0x2c447f34115874e 0x150465689178872 0x1eac06288f51212 0x1f3c0d387f10362) (w 0x2c461d388af022a 0x23d4588876905fd 0x1f3c0d887ab018a 0xbfe1d388af022a)) (q (w 0x1c645ddc0251545 0x6345b1818b0142 0x69c3f882ff0126 0x4543e7819b1022) (w 0x5e217fc3a7115e 0xbfc6d6c063027a 0x2c442b484390916 0x20443d587f11db6)))) (q (q (q (w 0x1f3c0cd81b1034e 0x23d41d388af022a 0x34fa062c909018a 0x2b844e9411585f6) (w 0xe9e1e4841285ff 0x2282588c51709ed 0x6643de4e5b94ba 0x1054039805c9f3b)) (q (w 0x18844f68b0880e7 0x27ec24e4b099c62 0x406e0fa85a0a033 0x90280ecd75031d) (w 0x3bc412501f8862 0x4a45b4502181ea 0x9fc5b4502384fe 0x409e4f0849ca04b))) (q (q (w 0x13f2814c72716b5 0x96c049502b889a 0x1cbe39784fca05b 0x3932817ccff1545) (w 0x197c1588b2b0472 0x8ac0018dec8473 0xc5c1878e4c9bdb 0x1954739868e862f)) (q (w 0x19562da85ab0bfa 0x12fe25f870b0a55 0x14ae095872f169d 0x24a385cfbd00b9) (w 0x32c4344e73849e 0x8cc19450318f7a 0x32146b04235846a 0x40ce2a385669ac3))))))) (q (q (q (q (q (q (w 0x24a81ac27f0591 0x3f9c73250378e6e 0x26ce4d98e64a073 0x16dc51785711735) (w 0x2de65bc868e9737 0x1c2ed883d1061 0x2efc70e800d0016 0x161431c8aad0482)) (q (w 0x1c1e5d187071736 0x3400580071db1 0x177410986391063 0x2f5430186630cb6) (w 0x16dc5ea88309ccb 0x95472a48319cca 0x3952418c8312077 0x195453681ff205e))) (q (q (w 0xac433482fd0b6e 0x399441886390cbe 0x23c232ac7070cd6 0x157c418c8ef0bde) (w 0x1622732c7011356 0x19ac1b8502f86de 0xdc6383902f047a 0x40f67eb83411b09)) (q (w 0x32fc81e837b1fad 0x19ac32f8e6505ba 0x106c0ee8aad0c6e 0x162421a84311302) (w 0x30ac31b8b788b13 0x3a54732c42d155a 0x1c1c32a83710b12 0x16dc109866486e3)))) (q (q (q (w 0xdc40ec8aad0c6e 0x39c444443718caa 0x18e4158865e8b13 0x162661085888b6f) (w 0x157c3a286c10cd6 0x2bbc542503d8836 0x19ac4454aef8186 0x1f1452589390682)) (q (w 0x40f445187e710e2 0x120418782fd15de 0x39943348b790cbe 0x18e41078aad0b6e) (w 0x26041b881db03be 0xdc632a84350862 0x24e22c2c5851b2d 0x228c43887c51496))) (q (q (w 0x40bc11e8e668b6f 0x10c433482b11656 0x14442c28b790cbe 0x195438383711d2a) (w 0x1614300865a86e3 0x2bbe0018e5e8e0f 0x2cae00280f318c9 0x277a32ac7070ca9)) (q (w 0x24e2383c0c70336 0x2af419549398336 0xf7c38d8222957b 0x8bc02783ed0e37) (w 0xcac1938f8909fa 0x1d8c3b086a70e66 0x2cc2117c1370c1e 0x32d43e04b798336))))) (q (q (q (q (w 0x32d60d581a5113e 0x1f8a6cbc51b1d51 0x9bc2204e659d52 0x3aa637489a89ccf) (w 0x40be4018a0912f6 0x9bc44f8e67032a 0x9bc6cb889ea07b 0x40f43e04d979cce)) (q (w 0x227c6cb87e3034e 0x9740494d9784de 0x21446cb87809ccf 0x40bc3e0478184ba) (w 0x227c22081a7032a 0x2d8c22048518f02 0x214642887e30f02 0x200a6cbc02d0111))) (q (q (w 0x1e0444f88510a36 0x200c5038bc28a37 0x1e740d687e30342 0x25ec28d88c91f0a) (w 0x23247c281a11006 0x1e223c0c51b0f3a 0x2fc00c835b1886 0x2d1474b8569080a)) (q (w 0x58c3c088cd09ce 0x227c7788ea290a3 0x1e744bd8803033e 0x25ec40148c98a36) (w 0x1e7446487e30326 0x289c00c48c98a36 0x6643f1880316c6 0xc46487c1034a)))) (q (q (q (w 0x1f8a464c51b0f3a 0x5b43e081a51a12 0x23243c0851b0f3a 0x2144720416d842a) (w 0x64c0cc87e30f82 0x146c3ce816d1006 0x3a6c401416d8f02 0x3b9c3f18193034a)) (q (w 0x5b628d879d02da 0x5b60b6877b017d 0x200c09f8d710311 0x3d9c0d281990fc6) (w 0x233418a830d0f82 0x5b400c851b0f3a 0x351a3c0c3830426 0x232450489a902a2))) (q (q (w 0x27c6a348518032 0x1f8c75a833908a6 0x3d9c42888030326 0x1e74466831d0d36) (w 0x5b400c88c90a36 0x1e063c083830426 0x200c0c48d7b0201 0x1f043f181991d6a)) (q (w 0xe0c3c0830b196a 0x64464851b0f3a 0x2824754478182da 0x64c0d288030f82) (w 0x643c0835b0fc6 0x232428d879d02da 0x2f2c6568d2482db 0x6ac0cf8e648f03)))))) (q (q (q (q (q (w 0x1e740b68441113e 0x145c2ae416d8a36 0x1e2618887888a37 0x302428c3631e95) (w 0xac470040c1891e 0x289e1868f5a9193 0x2d8e32d90090cc5 0x33725e1c1ed1b75)) (q (w 0x259420a841707c2 0x32d62728fe69887 0x6266ec4c913a6 0x146427d4d098cd6) (w 0x200c0a88ec49a4b 0x227c12687070672 0x78c464830d0552 0x1974767830f0f82))) (q (q (w 0x16ac2cd85990052 0xad476747c191ae 0x35ee5568bf09ae3 0x1f046b88f2f0912) (w 0x3424466886d0032 0x3bcc46988d70b56 0x360413b8ef48f83 0x193475a85a30672)) (q (w 0x21444eb89451aee 0xdfc3f186fb0dfe 0x1e7444f89f517fe 0x231c130825b04be) (w 0x234c436816d0ce2 0x236432380191de6 0x19342d18d808f3b 0x27d41bf86ff128a)))) (q (q (q (w 0x6412f824d113e 0x191c77988d302da 0x23543e08e0f0f3a 0x1e762b88eeb1a12) (w 0x1f0630185a31291 0x1f8e7648b971e5d 0x64337879d0c59 0x18b638486dc8033)) (q (w 0x1b7633f85c309f5 0x34e472286491a25 0x279439a86e701ae 0x1c2622687310ebe) (w 0x1c4625984b70e21 0x1e761c182131ecd 0x2972428caf915b1 0x21b625d856113f6))) (q (q (w 0x159a466c12d1a49 0x32040c448d98506 0x27d639d855a9293 0x2e5e20e84210d95) (w 0x105420b83c912e9 0x307660e84f897ff 0x93c684c1f51229 0x35c667b89149a4b)) (q (w 0x35c41438d091321 0x27dc48a4d71920a 0x24144c84d719ae2 0x24524c8cd71059e) (w 0x35c4167866f1c1a 0x3d426b8c99103ae 0x35c66b882fd060e 0x26466b881db1321))))) (q (q (q (q (w 0xb5471081f11229 0x19bc2b88225120a 0x26466848d251322 0x3e607880f90e55) (w 0x1fb25ccc44d1731 0x2012684c9230a3e 0x35c65ad849d1e62 0x36ee44c82e71105)) (q (w 0x2fa2700cbff0ad1 0x367c76b84e512ea 0x239409b88949c1b 0x39967bf88a29c1f) (w 0x3dc67f8601193d 0x27f466883249d2f 0xb4c3bd4cd18de2 0x3a6e4df8e3a85a7))) (q (q (w 0x3912751c27f1d06 0x3ad624e8ea993c2 0x3b3e2608ec58196 0x37b2773c5bb1615) (w 0x3b9c4c48da30452 0x75c17e8c530006 0x18047de4c5383b6 0x8ac077901c9dcf)) (q (w 0x71430084171a66 0x8aa66ccee719b2 0x105c36f8ddb203a 0x33667738cd90c02) (w 0x93c2dd8ddb082d 0x75c2d58c5319b2 0x158455b4c5383b6 0x1b944eb89ab0df6)))) (q (q (q (w 0x127c23a8456956f 0x257c46a4475893a 0x34ce19e81cc99b3 0x1f3c4958c6d1e5d) (w 0x242416e82e505ce 0x30c06b8cd89de3 0x38044d24cd99212 0x211e42383829c03)) (q (w 0x46c08f83d715d9 0xbe017808895db 0x3f2779c39f1685 0x210277ac4d31d96) (w 0xa1c7a5c25b04aa 0x71e14781c69eb7 0x126a7bfc333049d 0x66c7324c419882))) (q (q (w 0x39967d387c5100e 0x1e2a7c2c9550a35 0x403c4894fa78976 0x9c16885f30be2) (w 0x24a0e3c1c70522 0x71e16881c71efe 0x1c52697cd2f1395 0x227a38ac15d14f2)) (q (w 0x31b407e4e5b9cb6 0x1f8c72a500998d2 0x3d6c14882870cd6 0x23ca143c2cd14aa) (w 0xa1c42f42918c22 0x71e0e382d10d9e 0xdf2143c48308e1 0x197a238c8ad1e4a))))))))) (q (q (q (q (q (q (q (q (w 0x300440346119dea 0x300628088ec8fc7 0xed277ac5711a19 0x1f6442a4f5b8946) (w 0x113428b8fbe8fb3 0x7746f1824090ab 0x3d5e17e8f569bc7 0xa2c31982d718fd)) (q (w 0x32c24e42d785fa 0xb4a817c4bb18ff 0x3caa169c77b06ba 0x28e4795435d8006) (w 0x128c69a4f2b80ae 0x346c7d78ba6a07b 0x2e9e05f830303ea 0x2e9c3bdcf990ef5))) (q (q (w 0x1dea5d3c0bf0606 0x38223bdc0bf0606 0x2e9c3bd8d1b0c72 0x1dee05f830314aa) (w 0x369468d86331c11 0x95c128877b1aca 0x2fc1818a550c8e 0x258e4b184188ef7)) (q (w 0x25825d3ce9b1699 0x2f0430884dd004e 0x2fc1818a5514a6 0x1dec42f46118146) (w 0x346e4b1839c8ef7 0x2cae5958f5b082d 0x2f0414d86191c09 0xa6e05f80a314a6)))) (q (q (q (w 0x18045958611158d 0x16d414d828b04de 0x294c7648bc10cba 0xc0c6d282d90146) (w 0xa6e3bd80bf0662 0x380c76486011a21 0xb44144828b055e 0x18ec6bd42d18606)) (q (w 0xb4417c86f31d92 0x388a168c30314aa 0xb441818a5504ca 0x10c45ea8e0085a3) (w 0xa6c16880be85f3 0x1dec135877b0126 0xa6c18980be8537 0x32ec4e9429b8ef6))) (q (q (w 0x10c45ea89cb0ad2 0x1dec12f829a85a3 0xa6c16980be8537 0xa6e2ca8a7e817f) (w 0x2f52169c1c705b1 0x3c425743038862 0xb52198c3ad08d2 0x7bc18382d385a6)) (q (w 0x12be634865483df 0x1f7c3ff81930f31 0x2c643a346119eee 0x39c7a346f392f6) (w 0x294e2158ae08ef7 0x2c5a53fc2fb1665 0x3f1c7234ae1800a 0x2cae2a38568962f))))) (q (q (q (q (w 0x2d22423c35b108d 0x2f5457a4b3397aa 0x20b6541882c95eb 0x1b5a296c5310a59) (w 0x2ac25541bd837a 0x2d261758ece8daf 0x35c204bc389012d 0xe242274bc1892a)) (q (w 0x3446013903c889f 0x8e202fc64700bd 0x28c36b42399d2a 0x35960018f2a8daf) (w 0x35c6188830b000d 0xa820a0c1410311 0x2afc3fd4d7b8972 0x1e7665c879c957f))) (q (q (w 0x215e49988570829 0x203a6d2c12d0fcd 0x3a9c4094e019c7a 0xf2c14d4e03900a) (w 0x174e2e987408537 0x1d0600490091835 0x12ec7c785170f85 0x381624a85610abe)) (q (w 0x1f1271ecfbb1115 0x19fa62ecf8318ba 0x1440c04c05980a 0x24a0adc16102b6) (w 0x8345c94e9b84a6 0x3b3e0be8f5e9727 0x204a795d0031161 0x36ec4334f47957e)))) (q (q (q (w 0x22b417389269b77 0xb9c63a4f5b90f6 0x3ebe1a189389f07 0x3fa27ddc0df1f81) (w 0xd5444d4fc19296 0x5ea7e3ca3f0fba 0x32e44c3415b82b6 0x26d2801ce751fd3)) (q (w 0x10cc6fa49b58686 0x10c47de4d7f9afe 0x54c0a788249beb 0x40fe336846ea07b) (w 0x55481e81531775 0x127a81ec18b031a 0x39ca820c2c913c2 0x26a0f3c1e303ce))) (q (q (w 0x24c420340398072 0x2fc00c409b890e 0x6ac3d044078882 0x11063eb87e71146) (w 0x204a3ebc2571301 0x2d82821c7b305ea 0x34454543a38746 0x3522068c2e901b2)) (q (w 0x27ca545c25304b2 0x10cc6eb504584c2 0xd342e45047966e 0x14443ea8e6f0b93) (w 0x32be4048565195e 0x1ff27cdc95b1f35 0x1a145994caf995e 0x195c30e50498c06)))))) (q (q (q (q (q (w 0x163461a82931f22 0xa4c23483310ae6 0x3f6459f458d986a 0x352261ac7ff0faa) (w 0x16ac6f1809b1b1e 0x363e40489f31eae 0x31c62d5809b18e1 0x20244e98d8f13e6)) (q (w 0x1ecc17a8c349b1f 0x20246874f918ffe 0x78431682809a1f 0x13dc30480950b96) (w 0x11347018bef09f2 0x200a04ac813100a 0x161c17780951a1e 0x1df43ad872d057e))) (q (q (w 0x1ffc1aa88130dee 0x1c0c7c88379017e 0xd5454886f70f0e 0x20543ea80bf0ffe) (w 0xa2c6c140959026 0xb7478081e19c72 0x254408880d13e6 0x2ba44e98cad1b1e)) (q (w 0x360a140c5111012 0x17c404981e105f6 0x254408880d13e6 0x2ba44e98cad1b1e) (w 0x1ff20f0c5111012 0x170c2e2866f10ca 0x30d437e89fd0cfe 0x2044406828103c2)))) (q (q (q (w 0x1ffc1aa8d8f012a 0x2ba44028511017e 0x32b43ea89d3102a 0x27f465740959012) (w 0x2f320f0c6ef0e5a 0x1bf2140c9f30862 0x2cfc33786fb03c2 0xa041ce84870886)) (q (w 0x20142188be71e8e 0x274c40a8cad0faa 0x254406837713e6 0x28da0f0c80915d2) (w 0x1ffc40682818be2 0x7864f981e105df 0x1fda221c9bd1595 0x12c44d2462d84fe))) (q (q (w 0x1e0c4a28a910c9e 0x204c28888110dee 0x20544f981e118e2 0x37023c1c80913a6) (w 0xb747a3838306ae 0x21962268a3c8fef 0x1fdc3c1835505dd 0x31c4409862d0ffa)) (q (w 0x1fec0f0881113e6 0x20545748805012a 0x202465687d513a6 0x7861848eca812b) (w 0x3a1204ac0951b29 0x150c29f89d31a7a 0x274c34283c685df 0x18b648a843117aa))))) (q (q (q (q (w 0x10ac20b478396fe 0xbbe3c1862d05de 0xc445a2803913a5 0x14fc2a381d703b2) (w 0x2ae449040398a86 0x196a316c8ab10f2 0xb9c3e0465b8d06 0x48c159811c8d07)) (q (w 0x1fde0ca837e8f07 0x26f60958e6f0fb9 0x274a5e6c8a713a5 0x22225eac5470fd2) (w 0x1fb24dece57137a 0x6125f3c7a70326 0x139c7974bf397e6 0x2fc1b5831c986b))) (q (q (w 0x21a40cf8794995f 0x22840cf879e9a1f 0x23a44a787c29a7b 0x1fba463c8c71142) (w 0x316a4a7c80f032a 0x13043d94c5b95f2 0x337c0494d839026 0x146a6c7c21b19bf)) (q (w 0xeb451a4e578962 0x29745108c569cdf 0x337447b4e85889a 0x6ac0d787d10f5a) (w 0x1eb27c8c90d034e 0x2c12825c8f7036e 0xc346b94b058c0a 0x275c2ef849a9ae7)))) (q (q (q (w 0x2844fb45df93d6 0x133c255504d8526 0x9ac7b5504f88b6 0x1f140d787bc9ed7) (w 0x69c3f350518f62 0x21c45b48806a0a7 0x415e12582c6a0ab 0x416606f80e91049)) (q (w 0x63a82dccad0ad1 0x353c0c5505d9616 0xbec6a54d4f9106 0x418665a8ae8a0bf) (w 0x418e2208b651301 0x41960c4813b1049 0x1d9e05f87670f71 0x22b43d4819f101d))) (q (q (w 0x343e68787faa0cf 0x229c3cc87811f39 0x1e2c3d187809f3b 0x3e767ce819b033e) (w 0x1c2622687091f11 0x13f27c4c0e1030d 0x2fc7895069826e 0x41ac67a8092a0d7)) (q (w 0x3d9a835c0bf104a 0x216c7eb506d85f6 0x41ac33780bf0ae2 0x1f22835c0bf104a) (w 0x2dda837c7cb0bde 0x19bc0fc43a18742 0x16f41ea89a483f3 0x12e424b45b98b72))))))) (q (q (q (q (q (q (w 0x1eb475387aea0e3 0x34f44024ea78f3e 0x209c53c85669a7b 0x24c0fc8e52a0e7) (w 0x9c7bf82da83f3 0xc0fc81f319e2 0x86471041f98ce2 0xb6e2c082d905b6)) (q (w 0x3dfe3e8819b1025 0x15c283ac965082d 0x2140bb50778cde 0x7cc0fc8aa2a0f3) (w 0x2de43e641f38006 0x284283dc80f1c1e 0x7cc42f507d8b56 0x24dc49f507da0fa))) (q (q (w 0x256424f493798ea 0x4206226907fa056 0x33d2841c3db16ed 0x41f47294cf58006) (w 0x238283ec1f30126 0x12ec72c46918d22 0x7cc72a4e59880e 0x38be0018e2ea10b)) (q (w 0x229c40481950fd1 0x3d7c7068610a10f 0x1c2a843d0871fb2 0x19658583e300ca) (w 0x3f6c3f48e0d1eed 0x1c2e3ea83771ebe 0x2bca58bc1b5162d 0x8646f94af383ae)))) (q (q (q (w 0x1c0c76342198b36 0x159a763c72913d6 0x31d277cc5691df2 0x6cc00749ad935a) (w 0x342e07780f51a16 0x38767118e1d159d 0x3434680802515f9 0x2ab44988c3895fb)) (q (w 0x134c2b54c39944a 0xeb468c8d1a9fb7 0x422675987ec9a37 0x422e1b283690019) (w 0x21227cacf9511dd 0x78c686508d8976 0x42461d68cf0a11f 0x204a849c5e9124d))) (q (q (w 0x425e09390958316 0x42660c280770e25 0x3cac7bf8cc90f59 0x3dfe2f489249e57) (w 0x1c6284dc5f1123d 0x19ac496509d8762 0x42865ff856aa13f 0x367a430d09b10c1)) (q (w 0x3eb446a4ca5994a 0x428e0b98124a137 0x42e4bd8a070215 0x33c428d839f2031) (w 0x314338909f11ce 0x406646a8db90186 0x427e80b855701ea 0x155c80b80ef2031))))) (q (q (q (q (w 0x405e374909f0e32 0x28e44928c8f0209 0x15c4430891b0bd2 0x240019019923e) (w 0x405e80b88610452 0x325284fc37d115d 0x235443e8f0d05ce 0x32743e780df01ba)) (q (w 0x22bc28b8bcf1256 0xcec5fa892d11ce 0x28419c866b0ce2 0x249438c8ced04b6) (w 0x218448d85e91aee 0xe7c6784bf5923e 0x3c3439d89eb093a 0x9345674c9d8972))) (q (q (w 0x235464e892b214b 0x19c447390910a2e 0x17a4492866b125a 0x247c2b880c31236) (w 0x405c43080c517ea 0x1674300892497eb 0x15c448d85e90dbe 0x32760128027123e)) (q (w 0x218411480092031 0x62c80c501782a2 0x405c43082290012 0x10542ca8294a02f) (w 0xe5c1fd8c54a033 0x2494218841507ce 0x2fd447a89090bd2 0x32743389017123e)))) (q (q (q (w 0x315617582c697eb 0x17a4492825b08b9 0x104222ec861123e 0x1b643ab501784be) (w 0x105a111c2230bb2 0x10c448d86d9a032 0x1fc4496852911ea 0x406612f909e8eaf)) (q (w 0x8c402180610e35 0x287c0b4832909f6 0x31fa021c6b30de2 0xc3c15e40618982) (w 0x8c666c818482d3 0x22ba359d01710c1 0x218238dc6b31956 0xca437786fb2032))) (q (q (w 0x32ae06588d498ff 0x1a3a66cc66911cd 0x10b45568c2b0c7a 0x95469f89090bfe) (w 0x21f2216c86104b6 0xabc71c892b0d06 0x246c30f82b50c72 0x246a2ffc8610d1e)) (q (w 0x24242ff8c2b15a6 0x95469f825f115e 0x1f3a2ffc86104b6 0x42c47a839f205e) (w 0x8c44088b2b082e 0xdfc37d86b913d6 0x327c43e88d51de2 0x176c2b8891b0e6e)))))) (q (q (q (q (q (w 0x290c21685ff0bfa 0x31fc19d825f115e 0x1c6c496832110c2 0x10b6615868e8463) (w 0x452118c2310821 0x1f3c43e8cf7060a 0x218406180c901ae 0xc161738f36822b)) (q (w 0x12e4495830f1e5d 0x17fe2ab84b11b72 0x33c231ec2a913ed 0x3722341c41900b6) (w 0x1c6e1da869300b6 0x308c6588cd90ead 0x22bc46a8a430bfe 0x2494127825f191e))) (q (q (w 0x247c48d85e908ba 0xc8443081630ae2 0x22bc65589de8eaf 0x97c0f1887d191e) (w 0x17a4492824f1472 0x21842b8891f1236 0x42c3e7c7cf018a 0x8c410d87570fe2)) (q (w 0x42746784231818a 0x246c0c78155029a 0x34823abcbf51426 0x4b43f8810b1c86) (w 0x8c4093818f1d2e 0x15c44308757112e 0x246c48f85e9124a 0x106c77984188217)))) (q (q (q (w 0x42c473901107ca 0x1c6474b88d50bfe 0x246c22e8571018a 0x30c48f85e9124a) (w 0x8c4093818f193a 0x42e4308757112e 0x2406d8aa10f9d 0x8c4093818f0216)) (q (w 0x4c2085c757112e 0x21f477e81cd00ee 0x1c0c1bf82dd19ee 0x146c4ea874506a6) (w 0x31448388c1107e 0x117414f810b1022 0x1eac12f88af1236 0x247c2f4892504c2))) (q (q (w 0x426a098c51710c2 0x246c22e84b10bfe 0x8c648f85e9124a 0x1ae44f2873b17b1) (w 0x4c449643538d7a 0x614338866b11ce 0x257c46a811506a6 0x3144848bf50462)) (q (w 0x11740ed810b1022 0x2e5c2b041319236 0x1c044ea89ab0a42 0x24b2118cc7b0686) (w 0x426447382310cd2 0x230441f8353127e 0x97c45780c5120e 0x225c43082610f56))))) (q (q (q (q (w 0x17a449285ff0262 0x11740ed8115123e 0x42e48d810b1022 0x42c08acc8f11a9) (w 0x247c48d85e9124a 0x15c408a410b8ae2 0xfbc11141158822 0x26d427d8233009e)) (q (w 0x4c663d86fb0e5a 0x3dfc2188acf1bed 0x45424a810b11ea 0x15c40fa8c4b123e) (w 0x1d6438c422390c2 0x11744928a7f0862 0x312c42d82230bd2 0x218408588f503ea))) (q (q (w 0x247c2b88115092a 0x179c7f8892a822b 0x15a42588c9318e2 0x76c21889a505a2) (w 0x24242f4845d124a 0x247c08588f5018a 0x45443e86b3115e 0x176c57a40c59236)) (q (w 0x25a4450410b8722 0x191c2f4899e822b 0x15c44558587057e 0x38446f94223817e) (w 0x30ec551805b0446 0x21342b8873703ea 0x22ca111c333017e 0x19ac33884c1022a)))) (q (q (q (w 0xbec44f88b10f7a 0x8a46a68ab505fa 0x2c0208ac2dd017e 0x2fc11581d101ba) (w 0x45439b82191dce 0x27dc71c80271196 0x15c480d839f0446 0x2fc42681f5018a)) (q (w 0x229c17e8f66822b 0x15c41118e391196 0x28e408a80bf109a 0x3d2a08ac0bf109a) (w 0x3f210cce390516 0x240018ae70316 0x2a8a111c05b00ae 0x84c82f42338cde))) (q (q (w 0x8647834333817e 0x22ac45380fd0666 0x8cc0048003046e 0x213451c81f5022a) (w 0x38c1114333817e 0x7d408a82330666 0xcce05f884d1472 0x4544fb8b931bd1)) (q (w 0xccc05f884d1472 0x7d408a82330006 0x39ba119c0bf109a 0x88c55a4333842e) (w 0x352c1458f4113ee 0x28e411b82330666 0x45405f884d03ea 0x8ce11e83728447)))))))) (q (q (q (q (q (q (q (w 0x1f1c2658c2f20dd 0x147c09689da846f 0xe4c1d143338686 0x10462b9848c8747) (w 0x1f2a22ece6320dd 0x11747a2448d8bd2 0xd0c60f8c7488bb 0x17fe7b687b68bcf)) (q (w 0x28409f8bbb0f69 0x17fc5e3818b031a 0x1c661b68fe08d67 0x1d5e28985150d95) (w 0x3e041bb86b320a1 0x35743da46b38f8a 0x8a3d5cbc717a6 0x8e214896300d6))) (q (q (w 0x312333c6670189 0x9bc7a2466d8cda 0x2eca3dbc6b30f7a 0x21ea3e7c64f12ae) (w 0x21da3f8c7cd0196 0x130447448118be6 0x127424f844d0f86 0x26cc7f78c588983)) (q (w 0x26cc4e98ca8907f 0x284080484d9796 0x2fc0c58be3031a 0x21f633780c490c3) (w 0x15c244bc0c708b9 0x2fc2d58e17144e 0x22be06387ba913f 0x16f41c983cb16c1)))) (q (q (q (w 0x25dc0af818a8b7b 0x2306226904082bf 0x9ee1a2827b064d 0x14aa1a2c89717b5) (w 0xe6c2aa452b889a 0xe666bf8be90732 0x1d0a1cdc25f0ae9 0x155661283ad1652)) (q (w 0x33c46e483b50d0e 0x161c0ab8009000a 0x23dc70687ac912f 0x6440cb81930fa2) (w 0x23da465c7f3121a 0x2fcc1ed851916ee 0x249c43e844d2056 0x1aec50f89210bd2))) (q (q (w 0x235c43f80d71722 0x225c48c8c2513ee 0x204c3f988e91196 0x29c0a6814302ae) (w 0xa1244bc1270142 0xb7c226809906a2 0xb2424f837d05c6 0x1a8c4f286fb1162)) (q (w 0x278c35e86b90736 0x78c1cf80d71722 0x1fcc127841910fe 0x359446b88cb11d2) (w 0x204c0ac814700b2 0x35dc7ea87430aaa 0xc8409388431216 0x181c2e184f68133))))) (q (q (q (q (w 0x1cb44fe867d0cfe 0xd7c37d86fd1c4e 0xcec11e8f4d06fa 0x3144748b511162) (w 0xb1c49086710cde 0x1bec49789d70592 0x78c705837d06c2 0x22c419d824f047a)) (q (w 0x1a1a142c87f16a2 0xa1614283519472 0x2d4c1cf88c111ad 0x93c6678cf103c6) (w 0x21fc00480ab0146 0x9dc33780c506a2 0xa1433888e90672 0x19dc2e584f68147))) (q (q (w 0xdf4226860d0c1e 0x97c64788b111ae 0x1d7437d85e9124e 0x1b9437089d70e66) (w 0x93c71781e30592 0xd4443f80a30e86 0x19bc06285711242 0x19ac497833904ee)) (q (w 0x28e142867111d2 0xc142cee3049d 0x1a1a051c6710146 0xd4404c8ccf1aee) (w 0x28e0518099912e 0x161c0028e33199d 0x382c71b83b486a3 0x8f46678cf11b92)))) (q (q (q (w 0x145ab858706a2 0x28a1a8c6710012 0xd7c46b88cb01ae 0x8f46788e0b075a) (w 0x38e443f867116ae 0xd4448c8009065a 0x67c79588ca86c3 0x94406b88b10146)) (q (w 0xa345a98e0b11ae 0xce443f8ced0156 0xd4448c83611c66 0x240028b57121a) (w 0xc6a1a8c183112e 0xa3c1468e0b04a2 0xac411e8e0a851f 0x2d5c1a8828f0672))) (q (q (w 0xa3e44b9095112e 0x36aa142c2850e85 0xd462cc84170c02 0x30c06b8a131025) (w 0x22c447b81b70146 0x21412f84310f5a 0x10342f4805d124e 0xeb446b81f510fe)) (q (w 0x3b345ab857106a2 0xa3c142824f0132 0x216338866f1242 0x21420a82952125) (w 0x3b340fa83511bb6 0x19bc4908571049e 0x334a042cb570cd6 0xd7c05981771af2)))))) (q (q (q (q (q (w 0x3b5a04cc1db0286 0x3f8c70e40a389aa 0x27f436e42858482 0x1acc818428f943e) (w 0x1acc3de43518196 0xe6e77d8e4a86c3 0x155671c828b1515 0x2a2a303ce791a91)) (q (w 0x1146129825908a2 0x19be3d2819f1151 0x1ffc40a898f0ff9 0x225e83d88ac8dbb) (w 0xac40c084051cd9 0x66c3c544058566 0x67c3d9478b8f1e 0x26e23c5c78b0362))) (q (q (w 0xd0c193478f889a 0x317c7d248cb826e 0x119406248d587ca 0xa2e14580c488cb) (w 0x312319c6330189 0x187406246358c6a 0x190630286408c3b 0x3122b8c6050ae1)) (q (w 0x186406246178c2e 0xa6630282988c33 0x31222dc45b0189 0x118c062445f88be) (w 0x11ae302846a88c7 0x11ca237c60508dd 0x11a406244738c0a 0x19ce302867288d3)))) (q (q (q (w 0xa5a31fc6050c7d 0x18c406242978c0a 0xa4e14980c48c63 0x14e2473c6051599) (w 0x181461945398c0a 0x241e5e280c491eb 0x312484cbed0189 0x1814633490d97ca)) (q (w 0x40e30281029233 0x2df248dcfb70189 0x1814632491f8c0a 0x24ae3028e24924b) (w 0x312317c62f0189 0x1814108492d9416 0x255e3028f988423 0x112a19ac6050669))) (q (q (w 0x2924062444b8c0a 0xede30283b692d3 0x3124c7c6051875 0x3264062499f935e) (w 0x190e3028642935f 0x3124edc605168d 0x181467149e3945e 0x284e51380c49417)) (q (w 0x38fa513cf570189 0x378c0624a2f8c0a 0x29263028b809487 0xa1a53fc6051de9) (w 0xb5c06242878c0a 0xcc619880c485af 0x312545c60518b5 0x30e4062458d8b1a))))) (q (q (q (q (w 0x2b363028c709543 0x312569d04f0189 0x379c0624af5a09a 0x45630281149603) (w 0x31210cc2190189 0x181480744118822 0xa1614280c48c0b 0x312595cf490189)) (q (w 0x3c7c3cc40c58aaa 0x132683084c88aab 0x3eca4b8c9711129 0xa46744b47836a) (w 0x2d4607a8005203a 0x33ea5becbeb11ed 0x62c0a68b5102a2 0x2d466b1881c829b))) (q (q (w 0x3fcc3e58ec91e71 0x147c2e44b8193be 0xeb465345c9825a 0x964129800a9727) (w 0x2e4c810895e978b 0x269c22e4bcb914e 0x1bec4eb8e4497b3 0xecc5c98cfa97b7)) (q (w 0x12e44744b9381de 0x2cc0bf4be391b6 0x2fae2fe859a97cb 0xb5a5f6c0bd02fd) (w 0x2db25faca270ae6 0x2a0611d8a81084e 0x12e478689fb16b5 0x1d247de4b6d8a32)))) (q (q (q (w 0x8ec540866b0456 0x19ac7de822a9503 0x2a046e385e30806 0x3acc3f9423b8476) (w 0x19a476a440391ee 0x1b4400a81e88bc7 0x24c434746d18d32 0x33b442f87590e92)) (q (w 0xb6416a89571712 0x199c2b885a11896 0x2aec19242d98cd6 0x3fdc333827f10be) (w 0x8ec12747498cd6 0x14d43a4833b0d1e 0x1a9c16c885f0506 0x194c1cf8b5b0e52))) (q (q (w 0x15c42cd85a11896 0x178c33584070962 0x24543238d150cce 0xb6432c8f0e85b3) (w 0x361a16cc6670ae2 0x6d435945358bc2 0x2f4429a87da8bc3 0x194e68689148a6b)) (q (w 0xb66333857105b2 0x97432cc26f10bd 0x6b43a4c7950d67 0x217a540c7db12af) (w 0x336c6e88abb84a2 0x1d2260fccb91713 0x307c3dc8c238366 0x2a06540836b0706))))))) (q (q (q (q (q (w 0x2f1c4bd8d3b1291 0x6bc80287db1293 0x155c54088690bc2 0x2e665cc8b309503) (w 0x2072617c54317bd 0x1ee44bd8cc71632 0x33743ca4c338ff6 0x2c4e589868e9873)) (q (w 0x21c261dc4910c81 0x30ac4e987db0352 0x9bc6624c5b90ea 0x6cc3a4886898cb) (w 0xa0c7f34749836a 0x151c3ed81a50f2a 0x1ee462d874910e2 0xe0c1b38dd28e93))) (q (q (w 0x21c262dc26319b6 0x316c3ca81ad13a2 0x21c2633c74910ea 0x21d40d781ab1872) (w 0x30e463388689873 0x307c5b84c678e92 0x21c43a481b710d2 0x307e63387db0a8e)) (q (w 0x340c6c580b11039 0x31fe5e38d3a98e3 0x31c643a8c2b18e2 0x3e24070816f1b15) (w 0x31c643a8c2b18e2 0x34ea0b8c1711f11 0x324e0c3808900c6 0x31c449881711902)))) (q (q (q (w 0x5c643a8c2b006e 0xe0c638c30b1ba5 0x3266802886906d6 0x151c60f879502e2) (w 0x5c63a48c670fb6 0x1d2643a8cdd1931 0x1d2260fcd3b0319 0x316c43447499292)) (q (w 0x1d263a487db1872 0x6a443882832071 0x1d243dc88750fb6 0x60420585e49873) (w 0x374c15a82b30d1e 0xdac1318b7104de 0x21c414190328817 0x5c42058869036a))) (q (q (w 0x102e61c87490f72 0x195c15a8119195d 0xdac2b383bd1abe 0x14d432086668bcb) (w 0x58c3dc87671972 0xe5c1c8821306d6 0x6cc2f288708723 0x102c3ca81710722)) (q (w 0x2bdc1de439196e2 0xef61b58b250ace 0xe441de8a8110e1 0x1ee21c8c17110ea) (w 0x6dc0d888711402 0x1e5433a839110d2 0x236443843918816 0x1e541c887db035a))))) (q (q (q (q (w 0x2c6a0b8c1710816 0x255c43843918506 0x21c21c8c7db0722 0x6940d687b908fa) (w 0x1f6c43a8c650f2a 0x65c61943918722 0x5c443885510352 0xe621dec7db0722)) (q (w 0xc2c5c4440b8992 0x24c4720803b02ea 0x54c6be80e110ea 0x6943dc818d1a76) (w 0xef40c58c650f2a 0x5d63ed839102e2 0xef40ba82830ad5 0x64c76b879482eb))) (q (q (w 0x5d43fd87db077a 0x102c3dc41758506 0x6ac3ca8171034e 0x5d443481af10e2) (w 0x15b20bac8750fb6 0x374a1c8cb452146 0x34ec80288691972 0x21a21dec1750236)) (q (w 0x5ac6e98c93200a 0x18c1c883bd016e 0x5d443a808900d6 0xef61b28dd28723) (w 0x21a48028dad1a75 0x46c4988269077a 0x9a60ba8875024a 0x374c43489492009)))) (q (q (q (w 0xe446648269016e 0x4012134c17510ea 0xac45e84391831a 0xef653881810426) (w 0x5d443a87650a8a 0x9a408c81170722 0x2d141c8411990d2 0x45c43a81190817)) (q (w 0x102a08cc86904d2 0x21d4434811900d6 0x31c4134811702ea 0x3e2440e411784d2) (w 0x34ec08e80b102d6 0x4660ba8063022e 0x21a408c8cc92009 0x5d443a806919b6))) (q (q (w 0x15041de411984d2 0x5ae0ba88750eca 0x5ac1decc7f2009 0x44408c817506ee) (w 0x10e41de416b84d2 0x31c4434816b0112 0x464134817510ea 0x22421c839082d7)) (q (w 0x47405c811910ea 0x4660ba811702d6 0x1e0c08c8dd310d1 0x5d208bc11702d6) (w 0x62a08cc8751992 0x335443490051902 0x45c01a802d02ea 0x358232)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,14362787926),(13,103375185313602399407587400),(17,112710479184017),(23,936859233143586951),(25,7969898747490334834823),(26,6973688999116762693665),(28,9335065932722179743897),(32,2535548817783202240660741470543901),(33,567608602161276513951392656056229189337105),(38,703177750375228977241928114187),(47,1035928528602734689),(48,12618117929805699014681),(50,114362967793803),(56,7674764354758795935880),(57,596748156035889490339682189451),(63,19948973277228446670471174),(66,1116995523670524024),(70,309514329630138465305336471574),(71,708186330525489717430808944659),(72,156547503123621811077211596800598703620128),(73,1425454),(74,1013431425616298014),(75,2028471242300489109506482273075206),(76,6899897521421455327370),(77,8892375604000712237256),(78,1008889889078911009),(81,123709487784081),(95,1581239),(96,995394484165582994),(98,571983915489844507729067917342),(102,117570471175457090184601610),(104,164713282704414588596787910232872816140298),(124,8855405529915917942896),(127,963870386419859607),(129,1121516168412733555),(133,9335169526511208890573),(138,1040432126954569774),(139,6715303973296984735777),(140,8301854572423850410017),(152,170159794802573447013674270623783740243994),(154,12765628834200420605963),(156,1825580289944514897476308764278790),(160,120407194837142),(165,707150362641645626),(166,118210050777247),(173,544759510679549846363074363538),(174,125359426797777),(175,981886984019738762),(178,16913408201),(180,75264635128894884081246356),(182,14362001441),(184,139100435169313),(186,100066027552801),(222,262473513392659557448776220682),(223,282280554095039643588122443794),(224,11843327642267988451354),(225,91819019944070),(226,94018043199622),(227,1121499123834839191),(228,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,1121530462734835865),(243,93465401024551),(244,10847144907794660253702),(247,1121499123834757255),(248,127008761110697),(249,12282355847),(252,12550856839),(253,819750800968704134),(254,1117016417009008792),(255,1035927981128999046),(256,1035927981531652230),(260,1026942225236975816),(263,9335174030106943537182),(264,9150666051479267893363),(268,72846304054465343981478002),(273,127005874454574),(277,102266125508746),(279,2332739577330310856679650824142879),(280,64470093344386203849763575853694058513),(281,1135012671898730676),(282,1414190210337841178),(283,1013429227599626264),(284,1121530462130905259),(285,1941675),(288,1121528813870252205),(289,66498447057536491931697290),(291,86742604520875811462660118),(292,37782289463144991374442527),(317,11585073224685896048666),(320,16174817387),(321,14564114486),(322,616566985868173859837609050226),(323,1103501769634365555),(325,100617462112370),(327,126035128862779262621941786),(328,8855446079355061403737),(329,100617327632498),(330,1135039612819472587),(331,837769598330101875),(332,819754100241612915),(333,131957033328807),(334,1080987070703943824),(336,36574286124867380446691360),(339,14020088496554242416693),(353,11437499272096421175334),(357,1116998273120755879),(360,16980517089),(361,1121499123901980838),(363,9187496482082192269426),(364,1139547611030298790),(365,8597025012095827361942),(375,139103657795805),(380,1974497),(383,9335092958170382573776),(384,12953395246),(385,16175112417),(386,36573585103541737588310047),(393,139104932995265),(395,9187505471138766872729),(398,9150454358654328406168),(408,1040449723704696946),(409,37782289503680687360966685),(410,12618536779965616816195),(418,1013393482733314071),(423,123617277192009961460531234),(424,554655172754491303161277718551),(425,10588867995857487921174),(430,126458199761035),(432,1008911879848075288),(440,9335174030109896605854),(442,188030850195478),(448,711654513233231905),(454,1121515068766748853),(455,14794739153262386675778),(458,74961665921321318558793817),(460,1135030815786500241),(461,131953476337832),(464,76171477306276167078772936),(465,132506453729481),(467,119310971912393),(473,1040455773166362759),(475,76473265944722270825103475),(482,127243279833567804797796360),(483,132506990485703),(492,65289669010057027776749704),(495,1486246156249423882),(501,1121528813669064924),(506,576930535424586147048366473271),(508,119860392149130),(513,856729468851143229779579912251),(514,66498631651092863611281552),(515,14362820694),(516,15101173831),(520,1035949424625729650),(534,76473561164708135369670813),(539,9335174030110903509197),(540,1026944424327389329),(541,1085492868750647441),(542,1085492869623087313),(544,1008911880117420065),(545,12802558334100885135386),(549,6863017558368448749683),(551,2332724718724998253256490438705158),(552,58035080957585541764489249),(553,869289846375661716),(554,10670530583),(555,12470512453668838203410),(557,118211795902578),(558,123709487775768),(559,120410819158130),(561,117112149532786),(562,120410953375858),(564,118211661160562),(565,981902380739747955),(567,963886882650996851),(568,96723363809152957745594400),(569,981902380672106611),(570,846853145309220564801958363154),(571,1040451924875460755),(572,4125806661722910743014263376384913609589063714),(582,10201473048),(599,9335174030110702100684),(607,168796671290074395025922142542957067337753),(608,846825948315481241548315213846),(609,76473450457222097026097367),(612,1026944424796692625),(623,963853891262038105),(629,1044962122311000233),(632,119861331779735),(633,106114952863791),(639,1085492868750590150),(640,1031429878388105249),(642,14832722075),(653,12987070831177367224352),(657,123314123386407213708361757),(659,837748699420811295),(661,284753715308100461477128036381),(662,8892371100401353335003),(668,1117027412326383731),(680,1135030266232520860),(681,12987016787981636984849),(682,9150449851753615007760),(695,15385102504420222361626),(696,1859699),(697,1884387),(698,16644964472),(700,1621353595046060072),(701,277331515939561726010775109666),(706,1139547611366039761),(708,86446239720617418101612566),(710,118209782112370),(711,9187564041576979865757),(712,16174858385),(722,990912328639291546),(724,13282160193960348811304),(726,1135039612752363721),(727,309521584070535900715876286496),(731,37222805922695227471906260298668179487),(732,1117020816129401000),(733,128108541386920),(734,9150670556178675433640),(735,1117024664621220008),(736,4685689757393031021134186086137887),(739,1441218405574451232),(740,940939013525403961419945697309),(745,309519165923789306921090285597),(748,13429734148749316948012),(751,1022573837773095336522956595222),(752,1008889885924794401),(753,16980508762),(755,7708108006276379231926934898696224),(764,36574175444400737622622240),(765,1121530463137489065),(767,11678187544),(770,127006881923187),(771,3914950763908924189811467533164577),(774,13651113095329869389874),(776,864778000343892001),(777,11584825526706189361181),(778,66497856833785376934101131),(779,15235440754),(780,15235178610),(781,1008923974476578905),(782,1099002567986659442),(785,13872496542212319518776),(787,16175030477),(788,297140974714950986839901093940),(789,2515308503280075497729613917339700),(790,11807033205447031865376),(791,1139547610493157490),(792,136905641074802),(793,136905640812658),(794,134704470073458),(798,8523229028602338467990),(799,1135043461982355571),(800,1117027411990839411),(801,76171514199764863649734771),(802,125359426863316),(809,131956563697830),(810,139104932995288),(812,12953436305),(813,1139547610493460696),(819,2072690),(822,1794162),(823,8486367044206531452959),(825,138553096355955),(832,58035339139943329654644769),(833,14631354539),(835,16644882552),(837,1103505618395398300),(840,38219726899727173986832741933296910367),(841,126458200146054),(842,14499438098204019736582),(843,16643981359),(844,14315123789751604543522),(845,963869287847886934),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,3449143),(850,3514655),(851,3547451),(852,11843201539279130345503),(853,837768498281513018),(855,3547417),(856,1117019163707097185),(857,1581201),(858,3514653),(859,3547421),(860,3383583),(863,1121530462063755417),(864,3547423),(866,14647165183078376472610),(867,2434136759790973803798492227059736),(868,14499591248083033849922),(869,14315123807345938333762),(870,1085497268072161446),(871,102816082608267),(872,252569993078376515249381892130),(875,118761685672083),(876,1135039612752363687),(877,124829265238709666251997271),(878,96723363592976877230686238),(879,13959880839),(881,29319845686869884500394006),(883,3547447),(884,12550660235),(886,3350841),(887,3383611),(888,3416379),(889,986375739837399146),(891,14020088512500852293692),(892,711649014735487006),(897,3547457),(898,3187015),(899,292764214899236889),(900,299616249518986732075724759071),(901,711654507393851420),(902,3318091),(903,14942313105852063088706),(904,123314123386405015691821122),(905,117570471193471488694116358),(906,76473745650164372365648081),(907,1035908187906162790),(908,67708000341195045775777949),(909,8486484176286260748422),(910,3187027),(912,1860035030454681622),(914,284755528881373903497283764246),(915,3514711),(917,1080944184179867760),(918,3383643),(919,1292583126337929242),(921,3514715),(923,1044962122311065775),(924,58035339135439730027274273),(928,41377109994084422874921574358238453894),(929,1116972981198831736),(931,80273610948714),(933,132505849176203),(935,15503802503),(937,131956832206944),(939,117269494288334069109948482),(940,7896143322233626288267),(941,3383667),(942,3416435),(943,3449203),(946,1121521666641600657),(948,132506252443793),(949,26296350451642499535708185),(952,12987548277609457188896),(953,1589821252104241226),(954,309519768837001462063827255318),(956,15101173958),(957,824242854582894622),(959,9150593984536695742522),(960,1085492869622636697),(961,972877035583225992),(964,869297543762387097),(965,711652313672458273),(967,309520072913274905323253260317),(968,74962256293718160435380270),(969,1139547609419415733),(974,8412584595705207955609),(981,968361341596401688),(986,684627416971264024),(987,1008889889145757720),(992,596758433233301089616807788576),(999,299616551602849651702133833759),(1003,8264929567876005888033),(1004,8264925057129149480993),(1009,9298167939323516395550),(1016,8855256894083166822423),(1019,1441187618644811805),(1032,126456051449903),(1035,1121530463137759433),(1036,13959946379),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1043,1121521666642124957),(1044,1135006073687965820),(1046,708174245916458614943049252976),(1047,1008886590141939808),(1048,15436873824),(1050,102266997989527),(1052,136904298659993),(1054,136904701657289),(1055,1139543212178546903),(1056,1026919683100868776),(1058,13960323211),(1059,7121285480150742540412),(1060,29319845736440270149992480),(1061,1121523315305160857),(1062,1139543212178546841),(1064,8892357587952868188364),(1065,27808651550416138681237526),(1066,2535585955985303265378411156332566),(1067,130307430449354),(1068,1139547610225058000),(1069,127008761110663),(1070,2332704912893443004169322554933273),(1071,1966254),(1072,65894353244757831045054616),(1073,8117553800061904306330),(1074,36574286205931623916429337),(1078,284755528844462396549617623062),(1086,1532018),(1091,16913318012),(1099,5801363423756776280258862247706711),(1103,9187564043224099496110),(1111,6862873374452841963543),(1120,284753715308082447079826571286),(1123,931005870987166365753912754266),(1124,136904768463029),(1125,94905288935630121780789279),(1126,12765583798203610259485),(1130,8412701701392093651083),(1132,123709823565878),(1139,1103499570611110003),(1146,8043753311868605218931),(1155,9187564043225643262066),(1156,9187564043226247241842),(1158,828762947421626482),(1160,7711175920357321670688),(1162,1966310),(1163,1026944424327323793),(1164,8523233532200489115763),(1165,16174882930),(1167,76171514109684623221391475),(1170,6863013045421294633075),(1173,9298239943588489093232),(1174,1139547609419415666),(1176,125359158403281),(1177,1654985),(1178,16108011694),(1179,309512515282083774287235506198),(1180,2398346975798534291481),(1181,1059731987518848873676346228762),(1182,12214255663),(1183,10551947470165694996502),(1184,13758972049),(1185,238048629948448),(1186,3449209),(1187,3088705),(1188,819742553893183542),(1189,1026940026482163865),(1190,29319698112917294823981078),(1191,8855148809891133005857),(1192,36574286124865180886564896),(1193,8486484160886587252763),(1194,2892063),(1196,614471),(1197,1121528813467689177),(1198,74962256293719262832951494),(1199,127008895590550),(1200,125358889926854),(1201,1679558),(1202,125358554357905),(1203,1026937276897755275),(1204,8412728725739240865906),(1205,127558852329607),(1206,86441553801713007995387935),(1207,708131022280062442320593084447),(1208,8855301948774091194429),(1209,1704007),(1210,1026942225639629000),(1211,1302675),(1212,1121523314298642585),(1213,10671562887),(1214,12987016787981636935697),(1215,14698463371),(1216,1008911880251637793),(1217,896295497529737232),(1218,15101116561),(1219,1008893188419747873),(1220,118209782210714),(1221,11437526296992653131814),(1222,8302025745498138820762),(1223,8523413677836462268531),(1224,1080966727188471920),(1225,14430052502),(1226,11806208973589243494429),(1227,2629947),(1228,1445688469694595114),(1229,309514328670813196232205615135),(1230,8154325639884241059904),(1231,8338887703498350567538),(1232,123709018415257),(1233,309521584070576447957808676896),(1234,16175079640),(1235,14429708441),(1236,963850593868234838),(1237,3514721),(1238,13023964301730452537376),(1239,972895727683526770),(1240,1031448022679232632),(1241,1139543212178546904),(1242,4612172457769041354784),(1243,37783396492986988710068253),(1244,37783211917454912755327005),(1245,27506309415048039130251290),(1246,8043618172539943247899),(1247,2580767),(1248,3579082725450198769693),(1249,1134987379708313724),(1250,6862904954082770862138),(1251,1026944424931451089),(1252,1139536065151606993),(1253,139103523578072),(1254,127008023118026),(1255,34758831188952051053969430),(1256,139103523578009),(1257,1139536065151606984),(1258,3579082729848245288992),(1259,3383607),(1260,1121528813870399686),(1261,837770147750289523),(1262,11843201539279130247199),(1263,2398324448454615703574),(1264,2810167),(1265,1139547610493419634),(1266,3449175),(1267,1292580927314640918),(1268,26599578080260235488083990),(1269,3383639),(1270,3088727),(1271,2547999),(1272,1292563332980850710),(1273,16107421726),(1274,1855536378965327952),(1275,1040432131183337622),(1276,9150593984536427307062),(1277,2892119),(1278,3416445),(1279,9150593972441799458873),(1280,1013409981985161270),(1281,32039338462675541940060166),(1282,9334975834338937225364),(1283,87421711753363),(1284,102815008759955),(1285,1103481976277581939),(1286,2535600816706162261670368614023197),(1287,824241204979908742),(1288,127558852468871),(1289,1121523863517569138),(1290,14429905055),(1291,1121521666642018461),(1292,50478224155869445255217178),(1293,120407194779795),(1294,74959267578856266007511130),(1295,3416411),(1296,2842967),(1297,1544785255830536218),(1298,15503909072),(1299,9187564043223428407410),(1300,12765664863547799822362),(1301,1135030815182258288),(1302,1135013217291862062),(1303,9298280537012527595635),(1304,213862125977699),(1305,1843405),(1306,1044962120432017583),(1307,16174817326),(1308,127005875364010),(1309,1666430276136091730),(1310,4464634531228745654297),(1311,1134992872366907451),(1312,8486340029205837258813),(1313,9187564043226246914162),(1314,864793938631483456),(1315,95667310641286),(1316,981904029939548275),(1317,8265123215508995563547),(1318,1085494518286459016),(1319,972895731307700371),(1320,1966183),(1321,15503990985),(1322,16711983288),(1323,842274297670213779),(1324,1080987070435475600),(1325,1425521),(1326,12618090910408166268950),(1327,15033172015),(1328,15033811040),(1329,1135030266030686301),(1330,14698545357),(1331,1080987070167130256),(1332,15503851655),(1333,94905289007702009469853725),(1334,14430109831),(1335,968376734893449369),(1337,37783211994006760236449824),(1338,37783211921949166198521888),(1339,309520072027714081350872203293),(1340,1121521666642092241),(1341,3039543),(1342,87421711728787),(1343,127008022773875),(1345,8855148809893817745441),(1346,963870386419859479),(1347,4685689757393953241241532473016346),(1348,869296994879168658),(1349,571997215223580456965610479731),(1350,1693481561117065272),(1351,13872496542762679066649),(1352,9298275992726473170974),(1353,3088755),(1354,1026944424864317652),(1355,1116998267818156087),(1356,13651153631026661179442),(1357,8265127720761850642528),(1358,123709823778905),(1359,571996609764109550677930729494),(1360,8892371100401084850290),(1361,102266326794378),(1362,1116976274834137143),(1363,2398346977998295793690),(1364,1139543211977171160),(1365,6863008486290155315225),(1366,132506453704913),(1367,29319808829438023770046493),(1368,10671570967),(1369,100615985512595),(1370,64986515114354248252702858),(1371,94002247481121952548454432),(1372,1441218405574565920),(1373,16107708589),(1374,11585343440663337033754),(1375,7084369466306188484638),(1376,11476918411),(1377,19647258430258388293386262),(1378,68916704763853643288092819),(1379,1008893187614048303),(1380,102266326794395),(1381,11585073225236054728730),(1382,623997044324473769616368795763),(1383,1121528813870399654),(1384,1302555),(1385,968391028141899890),(1386,16107618358),(1387,103916131229862),(1388,132506252443864),(1389,1396207697464320022),(1390,76473708761179824573751496),(1391,1116998270905163831),(1392,8486470650642897944723),(1393,8412728725738905321619),(1394,74960485190077466081837190),(1395,15503909066),(1396,1026944424931451080),(1397,7084252354570109820987),(1398,68916926097749931902288020),(1399,119860459257991),(1400,132505581207753),(1401,131954281717904),(1402,8523220017003292156018),(1404,1026944424662982860),(1405,864795044787683484),(1406,8523422707028097155246),(1407,1121521666642092236),(1408,824250001945419890),(1409,12987052816778589241376),(1410,9298280541962477576307),(1411,6789090952341408063623),(1412,309521584070549423609117614102),(1413,13959913611),(1414,9187577558973267247304),(1415,616566683083154481839636349067),(1416,12765709902292852555850),(1417,626472924403067043765989015740),(1418,132506252296390),(1419,453134114898949621847144275996),(1420,14698143883),(1422,1117016417008984216),(1423,10671579283),(1424,9298167937122211668057),(1425,12953518253),(1427,596755108909013901132481028262),(1428,13288824971),(1429,1121515066619011186),(1430,1121528813870399703),(1431,819750800297426998),(1432,10551929440923711389721),(1433,1135039612819579088),(1434,27808651491856696322809878),(1435,123708816728209),(1436,127007620407462),(1437,1292599620488855608),(1438,1121520016703504534),(1439,11806479192865420607517),(1440,1544788004408262688),(1441,29319698144468883111936022),(1442,1026944424662892697),(1443,864770299802165273),(1444,36574249186331140179812377),(1445,26599578080272879938953242),(1446,10551803340134145040406),(1447,86441553801710807428620317),(1448,7932816104309470052406),(1449,127008023134358),(1450,12765709902292852490266),(1451,11745444009),(1452,1558359826454241362),(1453,12618090910408166268998),(1454,29319845736440270149648410),(1455,35063091961364546388115530),(1456,132506453704902),(1457,75264192533143952200892568),(1458,14698143901),(1459,1544765462205054998),(1460,26296202859679909463449626),(1461,16926990841650492131721238),(1462,299616249703454172813558284317),(1463,1085494518957400233),(1464,139101174431901),(1465,1085497267870925001),(1466,11584848044703789326362),(1467,16175079626),(1468,10551929459065653248025),(1469,4612122915974116999197),(1470,9150593986731289845789),(1471,16175079622),(1472,435601975798364908556968846929229838024726),(1473,1121530462130856089),(1474,14905428604010761609222),(1475,1135039612819472588),(1477,1121520017039089872),(1478,9150666047630171045977),(1479,1562802403186180128),(1480,10551929453568162258970),(1481,8523413693778843918487),(1482,1585320401054523424),(1483,117269494288329120636485649),(1484,299616249482075199291347124249),(1485,9335174030110903435433),(1486,123709756670109),(1487,1121523315976364201),(1488,127008761045127),(1489,1121530463808970968),(1490,663627),(1491,37781108803955435071840278),(1492,240188176272882659873069162527),(1493,29319845722928921377816598),(1494,36574286156395326617550880),(1495,111611101757579),(1496,1121530461929537689),(1497,11437373169657520209951),(1498,73752592536779443454320793),(1499,12282224793),(1500,1697892797673570336),(1501,837765748092911751),(1502,127008090284242),(1503,1121528814205984976),(1504,846816880043695580120248672326),(1505,127008761045161),(1506,1026919682832212107),(1507,10671595659),(1508,125359426830493),(1509,1040449724308774976),(1510,9335065932722649694272),(1511,5050916748228279694518374927663136),(1513,14429708423),(1514,1139534415615557660),(1515,596758433233301074223644999712),(1516,123709487833112),(1517,11843327641718031310870),(1518,1040450275607920774),(1519,1117015867454570701),(1520,127000640020519),(1521,9150593986729276547159),(1522,66497856869814173953056908),(1523,702640713820807199),(1524,15101296785),(1525,1085497817828180134),(1526,66498779238556251163148428),(1527,37783396492986989851140125),(1528,138554640236752),(1529,27808651527870649867649046),(1530,9187564036076602826866),(1531,1035945575999668358),(1532,1035945575999668363),(1533,1292568831210225696),(1534,284744042757759830836367278102),(1535,125359158403280),(1536,1031447472856350753),(1537,1302551),(1538,37782916774041237999403034),(1539,14462751814677760114728),(1540,13651113095330674655303),(1541,12282224775),(1542,7626953570371634206016490371997718),(1543,10551929440373620023313),(1544,1855549571292463129),(1545,1292599617871151129),(1546,9150666051479267909830),(1547,1026944424058912921),(1548,15101206702),(1549,75264524628593670587252920),(1550,104580053358461655569883162),(1551,87421443194934),(1552,86446239585456102966550550),(1553,7121262920914006450201),(1554,127008022683795),(1555,127008760471591),(1556,931039717331005828323848421448),(1557,1139536064882999453),(1558,9187577545775973195927),(1559,9335169515515220246733),(1560,1878069771875745884),(1562,9187564043226247004313),(1563,1085494518957547718),(1565,1117027409843101811),(1566,7896044216647773003834),(1567,111838699131638170830815282),(1568,35063091916325800731099158),(1569,1040456872946729105),(1570,8412584596254762442891),(1571,111611974123661),(1572,299610809352780439751368302624),(1573,127008761258150),(1574,981904030141407378),(1575,132506989699153),(1576,1558296054712647751),(1577,9187564044322805768351),(1578,11437526291493953937430),(1579,12765561280206010277917),(1580,1085492869623152855),(1582,8264852999535111446559),(1583,1026942225773822109),(1584,116009685147786),(1585,127008962429102),(1588,1121521666105204940),(1589,12215238710),(1590,1121521666105114777),(1591,118761685704839),(1593,1121523865061171353),(1594,11806479192865622130720),(1595,37782510941183410327478304),(1596,708167595791243854139286085654),(1597,1441220604597854240),(1598,1139547610493149365),(1599,716158662683582518),(1600,6715331001493094449206),(1601,563003285641371677),(1602,1116992773347090489),(1603,9297978754048064987190),(1604,1121528813870309581),(1605,981899631020613770),(1606,9298280541963282972876),(1607,132506655146199),(1608,5050916748228279694518374927654944),(1610,194068164837408),(1611,86441553675610017862246425),(1613,14020088505352482938909),(1615,127558852821207),(1616,123615100291544634567647238),(1617,114859759342597481028821024),(1618,123705729622155),(1619,13288857739),(1622,1026944424931295389),(1624,3579078226248617910301),(1625,15436529718),(1626,123708548259985),(1627,13651153631026661310546),(1628,106115020071065),(1629,1777865),(1630,6862873421734660751393),(1631,15436562490),(1632,8412728727938801524939),(1633,470969905621178990970151087914569603039238),(1635,120407194804371),(1636,1026944420635943057),(1637,11585037204685372932122),(1638,41875225666765077449196669880588877850),(1639,1035927981598785670),(1640,126035128903319903525101618),(1642,7121294492848293650486),(1643,990895282651816076),(1645,869296444452053046),(1646,1139536065151049873),(1647,11408883751),(1648,711654512695975969),(1650,5050894460773731803735194545209366),(1651,972895730300936330),(1653,67707778714526292569571424),(1654,98416425255046),(1655,8486340043504388104326),(1656,14631354506),(1657,120410952949907),(1658,102266863739015),(1659,1040432681274695830),(1660,8080619775119255486618),(1661,96217066455174),(1662,125358755274887),(1663,968388281309192331),(1664,8523413693779313803398),(1665,87421711728779),(1666,8043645190835213647905),(1667,8265109706362737213536),(1668,1134992875118633051),(1669,64985629549024475609833505),(1670,127008761372838),(1671,7084369466307731963937),(1672,126458401448087),(1673,111829918476942290041921591),(1675,11806461178467179749408),(1676,15369691238),(1677,1040449725651288166),(1678,127558852731046),(1679,8892272001414918930600),(1680,963870386017198219),(1681,72544072581561033482879120),(1682,131953677689002),(1683,1085493968396435590),(1684,11585118260682304167978),(1685,1026944424931369117),(1686,1026944424931426461),(1687,139104932888801),(1688,121510666264714),(1689,1000285777286429109445917474850),(1690,1035947225669755014),(1691,136905372827849),(1692,12617969311018801094687),(1693,716156463526002742),(1694,8043645194136902647841),(1696,1026926829993582727),(1697,11208482951),(1698,284755528844466903999347687453),(1699,56826413423925238221193362),(1700,810742502202261534),(1701,864790096045736000),(1703,58034306009653320700346401),(1704,995415378779332754),(1705,127008023134231),(1706,8264857502583775559738),(1707,9150593986187641815192),(1708,702645114417717281),(1709,8265123232005697019962),(1710,118208171581587),(1712,1116998272919207993),(1714,963870937316548747),(1715,37782510941183411468107802),(1716,9187519004480523149459),(1717,8855121781696299016225),(1718,9187577554024525258919),(1719,1121523315976298665),(1720,8412584594056007590023),(1721,136902151200949),(1722,102816082608283),(1723,127005338452103),(1725,36574286124867380379582496),(1726,1135028616763613340),(1728,127558852501670),(1729,9150296712869919252510),(1730,15436316700),(1731,9335151509361906786461),(1732,1085466476847177758),(1734,1135039612752502985),(1735,3087360039),(1736,10603585566),(1737,136905372663977),(1738,15436333086),(1739,936832844864520327),(1740,8892357587952868196564),(1741,74962256293718157952106630),(1742,11678236702),(1743,15101149329),(1744,9335174027362191507637),(1745,8597218683922435883142),(1746,8264843959346414444571),(1747,34760011924705551143452694),(1748,9150404799260976144438),(1750,8117283551094550700171),(1751,1117015863091470423),(1752,1117015867252736089),(1753,986380138286637190),(1754,9187564043223428407462),(1755,1008889886528970839),(1757,9150449853955188408377),(1758,7121294485151041167390),(1759,15436824666),(1760,1085473625149259806),(1761,1562782060006227994),(1762,34760233285634986286137366),(1765,10551947467966604615705),(1766,1121502422637977753),(1767,896308694488260742),(1768,1085473625283657782),(1769,869294795721416758),(1770,1026944424864325847),(1771,1026944424528707788),(1772,7969822201690302128264),(1773,128106460790951),(1774,1008925627905581208),(1775,986380138286596230),(1776,139104396050625),(1778,100615985537171),(1781,1035947775425069190),(1782,1035945574523044011),(1783,62871484833978003927744538),(1784,7084252339176946802713),(1785,9150666051479267508390),(1786,132506252042379),(1788,120407731724422),(1789,616564265231213465769741877280),(1790,846818694760842776950768074774),(1791,824254949747777674),(1792,131956831666206),(1793,7505105637502890508614596360028190),(1794,871585958027008451779867836448),(1795,1026919682832433320),(1796,125357279051951),(1798,125359426314385),(1799,8855419042361449373723),(1800,16175145162),(1801,8892371099299224150191),(1802,1135039612819472525),(1803,9187564043226314096814),(1804,9298023757610624966720),(1805,8412728729038313152669),(1806,75264524642111064458494120),(1807,74962256293718160435437736),(1808,8412557571359201657000),(1809,1026919682631073959),(1811,9150566931049000927325),(1812,9150404784419448447030),(1813,1139536065151557836),(1814,68915671629080378624761991),(1815,1035930730847658123),(1816,103367622207080622914215958),(1818,1117024664487215270),(1819,968375087236817043),(1820,1040432681274720431),(1821,11585118260681968443421),(1822,8265006138415116664865),(1826,11437499272096421175318),(1827,824246153117777944),(1828,810742502202212376),(1829,98967590600810),(1830,1026919682631098536),(1831,80273610948655),(1832,828762948898177171),(1833,1884207),(1834,1884334),(1835,12987485177736650776608),(1836,69521130672057825318608943),(1837,846816881224440323224990384150),(1838,75264524642109965081100456),(1839,119860459257994),(1840,12482723887),(1841,132506655138007),(1842,1008911880251703329),(1843,12953198638),(1844,1008905284121591904),(1845,702645114417979425),(1846,66498447197157976588845200),(1848,86445058993852977741291542),(1849,11409866798),(1850,1008893188151312417),(1851,8375691108107611865245),(1853,1035926881885814886),(1854,86871083139119),(1855,16175079495),(1856,11437373169657520111647),(1857,10551803352778528759833),(1858,284754017687192385712879280150),(1859,11806208974138932191257),(1860,9187311814154826997899),(1861,131956428595296),(1862,16107962464),(1863,710595718614070529746301829142),(1864,5111721883152100232445456947511441),(1865,10671562899),(1866,16711983320),(1868,8486213926217247629345),(1869,11611021358),(1870,9150404801458388541468),(1871,11409891374),(1872,102266326564903),(1873,37783174879836731571675161),(1874,122408351372412926619615298),(1875,7505115550092362133623752429551632),(1876,12654984380961251581974),(1877,123315045737123898500644930),(1878,6863017558368784269427),(1879,226503757856800),(1880,123617129618052973334986786),(1881,12765583798204147130397),(1882,284752808613717738307371589654),(1883,6936682921528617214091),(1884,170978420654112),(1885,64685206095739516358090918),(1886,9298276025712023183453),(1887,1040433780249149575),(1888,981871590654828571),(1889,14698545291),(1890,284752808613717738307371589657),(1891,849264650346164774728439889952),(1892,1121530463808970936),(1893,1121530462734844057),(1895,554663635604325655665584472097),(1896,1044962122311000235),(1897,16175120577),(1898,16107913306),(1899,15101264017),(1900,126453636219014),(1901,1026944424595398801),(1902,132506252435661),(1903,11677196305),(1904,16107405340),(1906,1035947773277888682),(1908,1396207697397170198),(1909,15436791894),(1910,393702715667657787947958591520),(1911,16912449583),(1915,188022327369750),(1916,125359426863257),(1918,1441187618577784864),(1919,1425511),(1920,1425515),(1921,8006323827735697784864),(1922,16107700288),(1923,131954281111616),(1924,15033311328),(1925,1080950781652107311),(1926,12987052816778924843040),(1928,1884353),(1929,12885426223),(1930,309519770017737215563647942678),(1931,131951596265496),(1932,711652309847171095),(1933,127005875322926),(1934,1121530462130839705),(1936,828762946549137542),(1937,9298140877039728304144),(1938,9298239962829606625341),(1939,8855419025868774957083),(1940,968376736571383955),(1942,2398346977998631338010),(1943,1121528813870317752),(1944,8043744286519219970071),(1945,936861432972189832),(1946,26296534905579585044480031),(1949,20771215915288153484462613428554760226),(1950,981886983952621703),(1951,936859233680498828),(1953,8264983604474263158880),(1954,16107372568),(1955,9150449851754554531870),(1957,1085492866602918063),(1958,74960116241692341310070841),(1959,810742502202245148),(1960,1080962878159519856),(1961,111829881506892948957519927),(1962,1135026959979126877),(1964,126456722620463),(1965,9150666030035837517881),(1966,102265722585134),(1967,1008911880251736097),(1968,8043645193034236928064),(1969,1855551770315939872),(1970,1008911879848984609),(1971,125356406562984),(1972,9664061471),(1973,132506386440372),(1974,10200932376),(1975,1080944184179867755),(1976,139101174407321),(1977,16108003435),(1978,10551974491763392094230),(1979,711654512695713825),(1980,1080944184179867695),(1981,131956428505135),(1982,8855301930079440609313),(1985,96718677800160054364004384),(1986,10588994101595125514272),(1987,810742502202146832),(1989,9298275991627162722397),(1990,9298239962829606887517),(1991,9298122867041077305433),(1992,9335169459979681013789),(1993,4543737650481146651058823999266847),(1994,8486511163792654278743),(1995,8855139800492855271457),(1997,75264524628598618926481608),(1998,72846082531392026856136735),(1999,284753715345052498618726211606),(2000,1966127),(2001,16643981425),(2003,5608458770086332391440),(2004,132506655056022),(2005,16108011567),(2006,127008090284182),(2007,37781330205429360616488985),(2008,131956428562528),(2010,12282224787),(2012,131956831944768),(2013,7932928700348475007112),(2014,13960044683),(2015,27808651527885493341773846),(2016,68916704736806203980669064),(2017,1876081),(2018,16174424110),(2019,1135009371148263485),(2020,1008911876761067551),(2021,7084265882966681501760),(2022,8486367051903113371681),(2023,58034269170230913495998497),(2024,1008885488482263073),(2025,1008911880251326497),(2027,15436611648),(2028,864778000343957537),(2029,136904298914000),(2030,1008911879848673313),(2031,571996609764109550677863374870),(2032,1135030266232520905),(2034,1121528812863414441),(2035,123709555286161),(2036,67706967156870089911959585),(2037,19647221536757595215470614),(2038,8265010635967833505825),(2042,8892339555958011396129),(2043,16107651130),(2044,9298280541963484373200),(2045,123709488234649),(2046,842269349062525062),(2047,1040451924875935949),(2048,8855446047466539458593),(2049,8265010639266368323617),(2050,8264961087019841667105),(2051,8117274542246028517515),(2052,616563056342643159948204327046),(2053,1121528813870080169),(2054,1121515066753458342),(2057,8855378513267365576845),(2058,963857191877664907),(2061,1040455772025577647),(2063,1121528813870391469),(2064,7932964730244871307328),(2065,284752505349182113926925770781),(2066,284752505349182113926925770778),(2067,1400667868462891030),(2068,15827824379233628250182),(2069,12765664862997775466522),(2070,16174620718),(2071,12618009843414642122777),(2072,7084369463005371957271),(2073,139103322177693),(2074,11437499272096353927190),(2075,1044962122311065646),(2076,1139536065151565969),(2077,16175120557),(2078,986393883255758912),(2079,986405980367118482),(2080,26297162157928486757777430),(2081,9150296712868308394014),(2082,96217871818782),(2083,1026944424528289937),(2084,132506722214096),(2085,9150593946049359388705),(2089,8264843959344669401113),(2090,4543710409148386094868209466605594),(2091,1396146674501804054),(2092,7932964726946336424000),(2093,1026944424058880157),(2094,114359880827019),(2097,1008926725940314145),(2098,58034306113265254154682432),(2099,8855301933380123099169),(2100,12765556771658043711519),(2101,100615112966208),(2102,8412548564159410012313),(2103,15436283928),(2104,12618117935304398225478),(2105,1121521666642026653),(2106,125358554267793),(2107,1859771),(2108,7711585785862536986769),(2110,16711606407),(2111,856757874586221213378177875990),(2112,104584701487575831710744598),(2113,16175079499),(2114,15436537991),(2115,105563720744993),(2116,104577839258251313914986555),(2117,8412584596254762442899),(2118,240188176272914189469111025689),(2119,127008761372711),(2123,136347495153691),(2124,7890565457472423925014783756255249),(2128,125359426871504),(2130,9187564043226314039467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c0878eb71a75 0x45c01681751902 0x44c1c1410f806a 0x464087900510d2) (w 0x336a01ac117006a 0x21a4141811f04c6 0xd408c810f200a 0x5d405b8dd2806b)) (q (w 0x43c8028869006a 0x34ec08d40358232 0x95c5978bc7042a 0xd40ba838319aa) (w 0xda411f8180821f 0x43e0ba810f19b6 0x21a40db8ef910e1 0xd43ca8875021e))) (q (q (w 0xf4c63f811c821f 0x21c465684e51342 0x21d44348d0f036e 0x43c01a879502ea) (w 0x5d465c8dd08227 0x3f845b287fa822f 0x5c443884450342 0x1e5408b840102ea)) (q (w 0xd40ba88751a56 0x305a089c113021e 0x2f1c3fd41178a8a 0x44c08b88710342) (w 0x1e5443a8175021e 0x6843fd8c1f006a 0x43c089811710e2 0xd43ca817510ea)))) (q (q (q (w 0x2e443a8644821f 0x57408b8175021e 0x5d408780b910ea 0x6844a487fa821f) (w 0xd43ca810f10e2 0x139c595403582ea 0x5d443a8bc8821f 0xa0c76d41138506)) (q (w 0x6c40da879510e2 0xd43dc817510ea 0x44c6118870822f 0xd43dc811710d2) (w 0x44e6ea8566806b 0x32b42a2842b1bad 0x21d469641138226 0x285a08bc8d90506))) (q (q (w 0xb741bf4119a0e6 0x7c133803a82d7 0x76c18d811f024a 0x231a00fc1d5057e) (w 0x275c393876d14ba 0x36c41a88e450dca 0xafc00c801f1c7a 0x5dc28284fe82eb)) (q (w 0x8f411f84410d1e 0x17740ee83c704ce 0x1904131c39304ca 0x19a40ed81750726) (w 0x5d60ee89b304ca 0x2604347816f0315 0x5be133823d0882 0x17740ed83930c82))))) (q (q (q (q (w 0x99c220426984ca 0x19041a8cd870637 0xe4613285dd03b6 0xef64588f910fe5) (w 0x1244200c23d0d1d 0x5d41348391091e 0x5d60ee89b30bba 0x26cc13285dd06a1)) (q (w 0x9a60ba861f03ba 0x187c134816f04c5 0x17740ee89b302ea 0x4124347416f84ca) (w 0x361c1b783d5079e 0x5d60ed85390bba 0x30bc1ce83d52091 0x10040ee8931090e))) (q (q (w 0x17740ed816f0a72 0x412c458416f8cd6 0x9a62a1839c84c7 0x20fa0b7c16f0ccd) (w 0x23d21a8c16f03ba 0xe462a48c2b078e 0xe443478c3b0301 0x99c11f844102ea)) (q (w 0x177433381dd03b6 0x8f41a882650723 0xe420b7c66902de 0xef21a8c1dd107e) (w 0x3d8474243919a06 0x340c6a781b90cce 0x60c08382650102 0x1b0c68188a10882)))) (q (q (q (w 0x227441186c501a2 0xba417084b9114a 0x74401f839105ce 0xd4400c8adf045a) (w 0x9940b789ff0cd2 0x2bb40bd403f857e 0x1104058813b140a 0x2b7c16e81dd04ce)) (q (w 0x2b7a068c26502de 0xfc0b7826512f6 0x1b347ac403f81a2 0x4f4033817d1856) (w 0x99c2aa8441036e 0x74412a809303f6 0x75401f80e101b6 0x27fc56f85dd03ba))) (q (q (w 0xfe15f826502de 0xfc13282671301 0x7741328adf109a 0x222a01fc23d02de) (w 0x19e44187dd035e 0xfac42c853f0879 0xfc189831a81a3 0x4f44bd81d082df)) (q (w 0x5f611f8cd702fa 0x6e618982671302 0x7ee2a58c6d0ca9 0x7740fd41b98372) (w 0x5bc1338b4706c2 0xd840be803f0626 0x5bc1338981168e 0x5f601f8313047a)))))) (q (q (q (q (q (w 0x5f445181b90139 0xc4c0ee816f04ce 0xfc068803f047a 0x2ab458940d183ba) (w 0x1774347863703ba 0x75412a8e5c82df 0xdbc0b7865482fb 0x5bc69b8c2a82df)) (q (w 0x5d40b7c5dd03ba 0x6e61e38c3682eb 0x15c40dc81dd1855 0x1dfc4a841fb8bba) (w 0x1f043c0841b1116 0x8b64418dbb0f76 0x12e42b08c4f0c95 0x1d6c3b687611356))) (q (q (w 0x2b6400f87c48637 0x21941168d130636 0x19ac06881dd057e 0x15c40dc817504ca) (w 0x76c32084910c3e 0xdbc0fd868f02de 0x254200fc4950bba 0x106c56c88db0972)) (q (w 0x7c45082e70f82 0x5d4132866901a2 0xdbc0fd868f0c3e 0x2ef400c401f8bba) (w 0x120c0ba82bf003e 0x1a3c0b781db0c82 0x7e2ee836f03f6 0x24840bac2551e01)))) (q (q (q (w 0x7e81d816f003e 0x199a0b7c2550125 0x100c474401f803e 0x26541a081c083f7) (w 0x1fb44558893025a 0x19a40ba8a9711c6 0x19ac132801f01a2 0x5f481d401f8cce)) (q (w 0xafc3338571003e 0x3466d288da803f 0x19320bac12d11d1 0x1fca0bec2e71772) (w 0x175c33f417582ea 0x25dc5e38716845b 0x23bc0d78fcd0fd6 0x1f2218dc8a905a2))) (q (q (w 0x23bc7e681b512f6 0xc6e1bb831b05a2 0x2ac21a8c9731d69 0x644058cfd19de) (w 0xafc47e80cb018e 0xdbc722866686df 0xdbe44889131e02 0xe46334833b0d21)) (q (w 0x17f4629868f1016 0xdbc43b8c7d05fa 0x1574288866b1122 0x1bec38089d71356) (w 0xc6c32a84b106fe 0x95412d8e7b0c72 0x244c78083131152 0xe461c8868e86df))))) (q (q (q (q (w 0x30ac4778a4113a9 0x22441c8851105de 0x16d4629866b1016 0xb9443b8c7d0bfa) (w 0x195425888fd05ba 0x96c73d86390636 0x245418988a904aa 0x23ba18dc9131e02)) (q (w 0x245418d836f05a2 0x1fac1b6842c8637 0x299444888e11962 0x19ac55688ef0bb6) (w 0x138427384e918da 0x39ec31c831b0f92 0x22a4258825b04aa 0x245447e83130caa))) (q (q (w 0x260218dc9131e02 0xdb4767436fa006 0x2dcc615436d9ebe 0x3d7c2a4868503be) (w 0x1a4a1c8c36f04de 0x141f383a7149a 0x152421d853d0012 0x30ac2a580371f82)) (q (w 0xe9e73289811802 0x2bb418583110019 0xef42c08de0877b 0x1bc05881770142) (w 0x5c401f826f1cea 0xe9c05f831306d6 0x261a1d3c0090a96 0xe9c1decf5f04de)))) (q (q (q (w 0xc2c188800a874f 0x20bc0d0800e878f 0xf3c1358006879f 0x9bc0378177016e) (w 0x152c29e83a702c2 0x19d41de884706d6 0x2fc0b88313007e 0x1bc1e3838280df)) (q (w 0xc4c01f83bd06d6 0xfe7fa80bf02e2 0x68c13683911a95 0x39a2037c98104ce) (w 0x1bc133826d0722 0x362201fc03f1302 0x1be01f89810722 0x1bc7fa8cb91b81))) (q (q (w 0x140201fc3bd007e 0xfc2c088ed1bc2 0x24c2f88900807f 0x58678087a680df) (w 0x944189c2571a91 0x17b43fc825d06de 0x296a1c8c03f101e 0xfc73288f31fda)) (q (w 0x1fca1d3c1830a8e 0xef63f287dd0e12 0x6443dd8e850f85 0x3f9c42c84b1077a) (w 0x5c41a28381087e 0x19ac0b68c5d017e 0x14444e981831fb2 0xef60c18c5d0a62))))))) (q (q (q (q (q (q (w 0x6463e381910fd1 0x6441de84391bad 0xe0462e853f0a86 0x6741d341918306) (w 0x24c01f8f170322 0x6442a38e651fda 0x97c2ff403f8306 0x1e9a0c8c3611e8a)) (q (w 0x97c7808a610366 0x6762a3819104de 0x9fc52e82dd16cd 0x2254472829116e2) (w 0x25f43cf43a78cd6 0x1c9c4d58dfd14ba 0x100665e888a877b 0x12ec6d8830d1cd1))) (q (q (w 0x100472286e5077a 0x9741c1821305ba 0xe9c2f6809304a2 0x5c4065866b06d6) (w 0x6440ce816d017e 0x37f20cec5470a7a 0x13e21d3ce5b036a 0x23b483a43bd95a2)) (q (w 0x10041e5865a8803 0x23b4451839d013a 0x64425884bb1b62 0x6742a4854b02da) (w 0x11341de43cb8a8e 0x287c73288db077b 0xef468244018e46 0xe9c3918a1f0802)))) (q (q (q (w 0x14f40b681910796 0x151c0ce8e650a22 0x151c0ce8e651806 0x2f1c5e988248323) (w 0x6442a38e651aba 0x9bc7bc8092833b 0x357412e8bc717a6 0x634685882e874f)) (q (w 0xe9c6ae854717a6 0xfc1c88bc70322 0x3bc67543918a8e 0xe9c53e8d06874f) (w 0x6740da83a7978e 0x6441c88e6506c2 0x6d482941918a8e 0x6746f888a2833b))) (q (q (w 0x245c3cc419d86c2 0x1f7c3de8bcd034a 0x6440ce853f114e 0x348402881868723) (w 0x1fa20c3c0710112 0x62a1dec7c7034e 0x10e4038808900a2 0x3f641de903907ae)) (q (w 0xef44e98d59033a 0x67429f85430722 0x2be40c340718322 0x274c81c843907ae) (w 0x14fc03880bf0322 0x42474241878a86 0x42609680cb10ba 0x2fc177825d18c5))))) (q (q (q (q (w 0x1f0a0c3c18700e2 0xe463cf87e5034a 0x5b433581090f2d 0xef60d280bf02e2) (w 0xef41e5ca8b05dd 0x14440d287a313a6 0x14c41c8854300e2 0x150c1e543bd8322)) (q (w 0x2f540c887e90a62 0x16c432e43cb877a 0xbac1c187f30d1a 0x187c40b43d785ba) (w 0x297430687f30962 0x1b84393875d1c62 0xbbc1eb8e450dca 0x19ac06587dd04fe))) (q (q (w 0xef45ea83cb02da 0xe4403880bf02e2 0x61e0c88531030e 0x61e0c382d11e89) (w 0x5b433581090ff9 0xe043ea843f1bae 0x25440487b3100a 0x14442988543030e)) (q (w 0x2fc0b88191007e 0x17b43ec403f80e2 0x9bc12e8f970213 0x61e0388191007e) (w 0x9bc12e810911e5 0x64401f818700e2 0x1f140d287e680e3 0xfc0388e6b0f42)))) (q (q (q (w 0x25ec54d403f8322 0x173447840718316 0x1a9c3af832b1ea6 0x113462b87350e62) (w 0x9fc568807111b6 0x14440b6866b1116 0x1f9c05f8171007e 0x3d3a038c03f134e)) (q (w 0xe0a084cf87035a 0x1e9a0c3c4410d12 0x24c2f887ed035a 0xc2c08482510323) (w 0x261c03881870622 0x2aea038c03f0882 0xe4139410984ca 0x1c4084824505a2))) (q (q (w 0x97c1cd4187807e 0x4240c3809304ae 0x3d3a084c03f1ee2 0x61e6a58f870356) (w 0x9a613484e51395 0x14fc01f818703b2 0x9a2084c10900e2 0x1c4084853f03be)) (q (w 0x7741344109807e 0x1c429f803f0212 0x1c24051816c80e3 0x26c446f866b0d56) (w 0xe466e81df03ba 0x2fc0b885310a22 0x32d45ea8195179a 0xfc65a8095007e)))))) (q (q (q (q (q (w 0x288c52e403980e2 0x1d44614403f889a 0x21ac4398ea51c52 0x381a038c94510fe) (w 0x11fc2354109842e 0x61e155829682e3 0x11aa134c6211479 0x2abc3f742738902)) (q (w 0xc408d42ab912a 0x5e438c803a8063 0x2c05b8dd902ee 0x1e821c8c053044e) (w 0xad470e43bd9f4e 0x96c12a8f2f1746 0xf2e5cd8b62856b 0xa421ebcebd11ed))) (q (q (w 0x27ac24e861b0bd2 0x33ea200c37d0df6 0x15c45d044038dd2 0x33ea201c9770806) (w 0x1884546440b92ee 0x10e62018092885b 0x10fe7e38aeb1165 0x2412222c51f1451)) (q (w 0xc0c7b9447d84be 0x17bc48043039202 0x3d32248ce7b091f 0x192a274c2dd14aa) (w 0x3f0c48245018962 0x124639b84908a0b 0x1a6c6a481e31d01 0x327c20189d70b36)))) (q (q (q (w 0xdfc24786fb11fa 0x160413087a3036e 0x7740ef81d91a96 0x13a42bf830311da) (w 0x77c0ec8d4b057e 0x124443a440383ba 0x7642c0857f0806 0x21f403781df03ba)) (q (w 0x13a667a805e8807 0x3a541ca848f1a31 0x1c044d585610962 0x9843d181b718f6) (w 0x160c2c086030836 0x20a418188ed1a96 0x223c0ef81dd03b2 0x347c30143038806))) (q (q (w 0x160c2c081dd03b2 0x124403743038606 0x7740ec857f03be 0x634404406f8b02) (w 0x113482080c301ae 0x78c1cf866911be 0x34642cd85990d36 0x9fc48085ef11fa)) (q (w 0x77c0ec857f111e 0x21d4181858103ba 0xc0c201866700de 0xb9c25c85f880df) (w 0x1be037850483b3 0x24042f4847d1e01 0x305c1c0406f80de 0x3f3c41741dd80de))))) (q (q (q (q (w 0x1dec83e8d8283bf 0x19c423943038df2 0x1d04533440390fa 0xc24062806f072e) (w 0x1142062c77b01ce 0x2d0c3f1898106da 0x31440984b91756 0x106c3418053073e)) (q (w 0x30c6b287591472 0x201c3bd8803017e 0x11cc23683931aa2 0x3166ce8d95014a) (w 0x166c2f48601101d 0x3ef4406866d0ae2 0x7d451c877b018a 0x7cc07e40c59b2a))) (q (q (w 0x1942062c0a5018a 0x410c2d1849b13da 0xc0c83e8a111026 0x111c061901501fa) (w 0x200c05f87ff014a 0x37d44f941f39b2a 0x36546ce83039472 0x36720f9c1f30ef6)) (q (w 0x3662062c1f3018a 0x27cc03783a3012a 0x24a0f9c0c50942 0x203c70085ed0606) (w 0x1be40f9848115b2 0x29406284a118de 0x2c346168a7e83e7 0xdb63b9855e8607)))) (q (q (q (w 0x106c0bc87d50a32 0x105c1ed805500b2 0x1be425284470832 0x201c05284a118de) (w 0x3ac05f81f31cca 0x11644028481090a 0x259c27f40eb818a 0x27cc0f9c06f0746)) (q (w 0x128463786f901d6 0x31606284a5014a 0x1cba075c9650825 0x1e40b04413826e) (w 0x11467b480c482c3 0x20c2209c413127d 0x10c460d847d8d62 0x93c51c82cf122a))) (q (q (w 0x11440498cfb00b6 0x31bc20c841712c6 0x114603780a50942 0x842247c56b1cc9) (w 0x120c25089150606 0x10d4217845b0ae2 0x1bc228841712ca 0x10be67a8e548607)) (q (w 0xc0c052908501f9 0x11440738ed888a3 0xe5c72f40e7814a 0x117c1ce445188da) (w 0x1b7c4b185711672 0x724228806f0b42 0xc0c05280e70b42 0x2ca40bc40e798c2)))))))) (q (q (q (q (q (q (q (w 0x2fc843898100c6 0x15402c817888a3 0x12142b384508923 0x25fc6268d5108da) (w 0x236c209888a88a3 0x13fc56c891489ff 0x16ec16786610d62 0x1d6451c824f16ae)) (q (w 0x114400184470186 0xe4c6a88c4d018a 0xc0c201846d0906 0x39c02d83db014a) (w 0x1f9410f8b748a0b 0x13f445088e31112 0x26f435d86f1143e 0x141404984910b12))) (q (q (w 0x2fc22380c307b6 0x12146a880c508a2 0xc0c073840308da 0x3aa10fc419014a) (w 0x25fc10f40eb80de 0x58404940e781ce 0x1cdc3008e1e82c3 0x15c45c1898f02c2)) (q (w 0x387a10fc3e5082a 0x217c5c18303931e 0xed410f874b0ae2 0x11bc473839308fe) (w 0x3f406284030cda 0x39c25280a5004e 0x401c43e8588843f 0x101a228c185024e)))) (q (q (q (w 0x10cc2b6446f90fa 0x28e47808fc88a0b 0x1144843900700ae 0x2fc24f87290d82) (w 0xe7c2428c4d0a0a 0xe4c1da846f088e 0x11466a8847308da 0x1e9a237c1a31159)) (q (w 0x1e411145058bd2 0x2fc8338505033e 0x5e40298a388a63 0x31e42c481270126) (w 0x101c29889e7030a 0x31342238ad90806 0x5e623684851aa2 0x24a298c75914b5))) (q (q (w 0x1d6429885359e16 0x31e2298c39314ce 0x14e6203809313ce 0x28e412d906d0431) (w 0xe7c22385310a72 0x21f403780bf1302 0xe4c1da845102f2 0x30c10f846d08e6)) (q (w 0x9c07e839f018a 0x5e607384a5014a 0xe5484383530b11 0x37cc56c815b105e) (w 0xed43338b8306e6 0xe4c242848310fa 0x31346a8846d08e6 0x3f406280bf0186))))) (q (q (q (q (w 0x26a40e481cf18c2 0x5e40e981d1094a 0x31605280e7004e 0x1d0c02f8a39148d) (w 0x3c820adc82f038a 0x3be20adc15b0612 0x3b6403783a515d2 0x3f40bc80c502b6)) (q (w 0x29407384a5004e 0x39e590892e818b 0x3f621f8fc71105 0x41401385090831) (w 0x126a0adc0c5014a 0x9c57741799682 0x11b41cb80c5020a 0x157a0adc0a502b6))) (q (q (w 0x1b8a0e2c7a11e46 0x1dd20e7c4ff137a 0xf3c37c41d185ca 0xdce6308652843f) (w 0xe560ad84a50831 0x15c41ca83e506e5 0x12945b0815b08ca 0xdce037815b08b2)) (q (w 0x27ca1cac683049d 0x129420b845b155a 0x27ca1e7c06f02b6 0x36541e78571191e) (w 0x15c464743cf82b6 0x8043418cce887f 0x104c76a4451887e 0x8020e7c1cf1ab6)))) (q (q (q (w 0x3a2435f42019a02 0x7b412982110016 0x1bc01282011c5e 0x73c12e8f5e88cb) (w 0x164803820108ca 0x1144533841907b6 0x9407d84170836 0x31422380c319ce)) (q (w 0x15c40528287079e 0x129447a8481090a 0x73e1b9815b0942 0xdcc25283951ca9) (w 0x15c40ad81cf1a1a 0x822100c87d039f 0x259407580631e7e 0x289448a428780de))) (q (q (w 0x3b542098ff688a3 0x7cc223841907b6 0xdcc061820108b6 0x56c25281cf079e) (w 0x124405b8e088403 0x261c0b0806f0832 0x116c1e789651302 0x3ec0ad84a5039e)) (q (w 0x31410080a50006 0x116c0f9845100de 0x7ce0ad84a5039e 0x3ac14383e30a9d) (w 0x5dc088838281d7 0x15402c854d06d6 0x10644c3898107c6 0x116c1b981f301d6)))))) (q (q (q (q (q (w 0x3ec0ad84a5039e 0x80405280c50006 0xdcc2528cf0818b 0x105a062c15b018a) (w 0x8242b340eb894a 0x31420c84170856 0x1bc0ad84a1094a 0x120423f8566818b)) (q (w 0x329a088c06f02ba 0x2ba4626415b894a 0x4044d0856b0ad2 0x3aa0e7c06f014a) (w 0x1b7c0e740eb8222 0x3542075c11101d6 0x2942b28481207e 0x44606280eb01ee))) (q (q (w 0x444626847f207d 0x31407580f7014a 0x29420184068223 0x185a0e7c0c501ee) (w 0x2c3c13a8e3513b6 0x245451c81f5044e 0x11fc60c8cfb0806 0x444219815d0862)) (q (w 0x3ac05f80f301ee 0x3ae03780c5014a 0x62a088d03f08d9 0x3cc0528cfb1aca) (w 0x22ca0f9c0c501ee 0x22ac45688830ba6 0x217a100c7df1146 0x27ec24c41f383e6)))) (q (q (q (w 0xb7416a42098ac2 0xb564a18728850f 0x111c061839f0932 0xa1c0da81cf0976) (w 0x3184723906b19da 0x105c05280c501e6 0x12ec0da82871222 0x3184723906b19da)) (q (w 0x73c06280f3014a 0x36c45d18e58850f 0x2ab42b0847f0906 0xdae03781b70836) (w 0x36c461e85591921 0x12647028f8f17f2 0x11b41cf86670726 0xdac761841708e6))) (q (q (w 0x1bec38089eb1356 0xdce0db8403088e 0x111c60d8daf0935 0x1cec4f5806f05ba) (w 0x2ab4213836b08fe 0x6dc1b9837f1032 0x5e21b5c06f0806 0x106c21a8f65077a)) (q (w 0x3ac0618819088e 0x7cc0e780e3017e 0xb5a0bcc0c5050e 0xf942b986b108e6) (w 0x36c216bc419146a 0xe7c1da82091746 0x1d6420d860105ae 0x4441c9847f0906))))) (q (q (q (q (w 0x24c12d82551c0e 0x111c06181b706d6 0x73c07980e301d6 0x31407b828703e6) (w 0xb5e0378179014a 0x22843338e192119 0x111c1ed83e508e6 0xe7c104436b817e)) (q (w 0xdac20a84190836 0xb5c7b287bd0976 0x30c14381790102 0x2fc07580a5088e) (w 0x73c06280f701c6 0x5e617a82d48103 0x2e8c6d788f70932 0x1a4c556847f0906))) (q (q (w 0x73c22380c3082a 0x1f1405f88a303e6 0x3ac079808101c6 0x73e03780c501ee) (w 0x11b41c9875914c1 0x20bc07b840d07ca 0x31407980a50102 0x10d47b2420981d6)) (q (w 0xe7c1048415039e 0x3140f980e3017e 0x2044178ca701d6 0x3ac06280a501e6) (w 0xf9c285818a8103 0x7ec44c40f392c6 0x7ce67d8a46839f 0xe7c252849f0031)))) (q (q (q (w 0x3d520fdc4470186 0x199c53142098cce 0x222c068828789f2 0x2940f942d591b6) (w 0x9c079841883e7 0x3482079c0c503e6 0x314079808102b6 0x49c1438ed482b7)) (q (w 0x7ce21a8dad0316 0x298c0e784b90ab5 0x21f43338bc705aa 0x1cec0f98a67120e) (w 0xed439189eb143e 0xe4c2428ca703f6 0x13c4239846d1aa2 0xc07580a5088e))) (q (q (w 0x56c072801901e6 0x20620d8081018a 0x2062075cb190189 0x31407980eb0102) (w 0x97412b83908103 0x333c02b8227078e 0x20400180bf177a 0x2582062c06f0226)) (q (w 0x3ae03784a3099e 0x16c49988d50189 0x2fc0758bbd199e 0x31603780810006) (w 0x3952079c5730c39 0x2045de80fb018a 0x3ac05f8003020a 0x2fc00180fb020a))))))) (q (q (q (q (q (q (w 0x3ae0378c44818b 0x39a0adc06f208d 0x73e32686510c42 0x22f441b8f550121) (w 0x1bc1ce41f391c6 0xa1e03789d083f7 0x252a16ac06f13a5 0x1bc56242d780de)) (q (w 0x576037815c86d7 0x25721b9c06f15f1 0x1bc21e439180de 0xef60378960873b) (w 0x2d121e7c06f15fd 0x1bc006440380de 0x2e037800a801b 0x3232003c06f000d))) (q (q (w 0x1bc634443d80de 0x11960378c5888a3 0x317a236c06f1261 0x1bc636448180de) (w 0x12160378a788907 0x257a24cc06f1855 0x1bc42044a180de 0x12960378d408947)) (q (w 0x271a278c06f1b31 0x1bc55644f980de 0x142e037897489ff 0x3882298c06f1c11) (w 0x1bc716453980de 0x14fe03788268a7b 0x39322a0c06f1991 0x1bc296454980de)))) (q (q (q (w 0x130e03784c28a5b 0x25a22a5c06f15b9 0x1bc571454d80de 0x15fe0378cc08a9f) (w 0x386a2c0c06f15d1 0x1bc715458380de 0x16ee0378cac8b13 0x10ea18bc06f062d)) (q (w 0x1bc703443b80de 0x174e03787808b9b 0x375a2ebc06f17fd 0x1bc70645e580de) (w 0x17fe0378cdc8bfb 0x2bb2306c06f1ecd 0x1bc4b2461780de 0x19160378e228c83))) (q (q (w 0x1e72326c06f0e29 0x1bc804465380de 0x196e0378d2e8caf 0x215a257c06f095d) (w 0x1bc6b8466180de 0x1a360378f9a8d13 0x1d9204dc06f0135 0x1bc7a5469180de)) (q (w 0x1aae0378c428d37 0x4282358c06f1541 0x1bc56646bf80de 0x1b160378afc8d87) (w 0x2a52366c06f1c39 0x1bc84546df80de 0x1c56037905a8e13 0xfaa38cc06f1df1))))) (q (q (q (q (w 0x1bc26443eb80de 0x16f603785bc8993 0xa1210cc06f0431 0x1bc2c7428580de) (w 0x1cbe03788d48b1f 0xe8a17fc06f05fd 0x1bc5e243a380de 0x1d0603789c88e63)) (q (w 0x44a3a4c06f1db5 0x1bc5e4411380de 0x46603781188ebf 0x3f023b2c06f10a1) (w 0x1bc1e3476780de 0x4260378108878f 0x5da037c06f0569 0x32c62a42b5816e))) (q (q (w 0x1e0612f89148ee7 0x236a3cec25f1d19 0x35c7f547a38cda 0x32e418947b3832a) (w 0xd34021431384a2 0x1f1e28f85c91d82 0x3dda3ecc25f13e5 0x14f416947e3a08a)) (q (w 0x32da29ec1db05fa 0x3eb23f4c3890716 0x11443f5cbbd0102 0x1efa401cc890ff3) (w 0x18242e986771d0e 0x1c0c3ae87e11172 0x1ca4391851f0a2e 0xe1406b8ef710a6)))) (q (q (q (w 0x19de1c4838b070e 0x227433b84391001 0x2314122887d0502 0x19de33888b70cd6) (w 0xb9c3f48a930ca1 0x2cb425885a31186 0x19dc45a87eb193e 0xa0444e866b118a)) (q (w 0x19de780887d0ae2 0x30c06b818d1001 0x183c3b087271dee 0x20261c4838b04fe) (w 0x13f40fb8db3116d 0xe241c381271592 0x3bdc3918a1f0316 0x202e33b8f011806))) (q (q (w 0x3a1c5bc83231765 0xc8c1bd481785ca 0x174c45c81a31722 0x1efc3d98bb30fc2) (w 0x31ea191c89d102e 0x18bc45c88c50346 0xb9c46185ab186a 0x205c3df832305ba)) (q (w 0x1ca438186c10dce 0x202c40080d71dee 0x2214140889d1012 0x258c16b43238cee) (w 0x1f82317c7eb075a 0x253409381290486 0x121c245841b086a 0xef44b1841712fe)))))) (q (q (q (q (q (w 0x1fac25883ad1172 0xe1c0638413116e 0x18bc3df819b0712 0x19dc4428323116a) (w 0x2c52404c281113a 0x104c45b88090afe 0x18bc3df819b018e 0xa0444e8389070e)) (q (w 0x1fac1d68677110a 0x277a2bfc323116a 0x34743df867783c6 0x30c0728431013a) (w 0x128420b82610c02 0x22d41d6857f1002 0xa0444e8f010646 0x12040a2817a813b))) (q (q (w 0xe241c390688647 0xcd625883348aff 0x2c4204ec09d1179 0x2272404c389070e) (w 0x1ca4381825f06fe 0xe241c284b9092e 0x205e0bc80609017 0x22ec40cc5ef1179)) (q (w 0x1faa04ec09d104f 0xe14838482989a6 0x17b4427483f8712 0xebc1de4841917e) (w 0x22fc2f488bc908f 0x13f45688800909b 0x15fe1c483870afe 0x22fa04ec09d1099)))) (q (q (q (w 0x3c0445e48518bd2 0x202428b8b8e90af 0x99c20d88b91eca 0xc2436682851486) (w 0x278c7978fe5118a 0x21ac05f85ab144e 0x99e33688b7013a 0xdb61c4838706d9)) (q (w 0x216628b86671189 0x22e43cd81b706da 0x2fc44e839d0876 0x19b445b809d10d6) (w 0x216445b443b8836 0x12e445a479b8cda 0x2004071855b15a6 0x1cb40d185e10e76))) (q (q (w 0x155c3cd84f706da 0x2fc44e8389070e 0x19b445b809d10d6 0xdb421888b886db) (w 0x99c461843b06db 0x288441f455b8836 0x15ac45c479b9012 0x19b445b88c50f36)) (q (w 0x22d42ad82671186 0xbfc2b242678fd6 0x99e33382668ab7 0x172445c87150fc1) (w 0x1bbc39689fd1012 0xb741bc86fb0dfa 0x22141a188570432 0x2fc44e887d0b5a))))) (q (q (q (q (w 0x22dc462809d10d6 0xdb23cdc8bd0cda 0xdb63cd843b0836 0x202428b872d13e9) (w 0x22e4484839c8877 0x106c1b688c30876 0x19b445b88c50f36 0x209c33382670962)) (q (w 0xdb672b85e684cf 0x1282133c2671099 0xe7604e886b01ee 0x27dc51c8ac11bfd) (w 0x22ec04e886b10ae 0x3cbc420443b9032 0x230c3df830919ee 0x20fc06184b10976))) (q (q (w 0xe1445a8375092e 0xdd604e886b0712 0x1d843938827073a 0xe2c21d82770c1e) (w 0xe1645c82670712 0x215a1cec3410c25 0x28ec71c443b848a 0x202c39182dd0eba)) (q (w 0x343446188b506ea 0x1cdc2f488bf0b56 0x99c1c4838b0ae2 0x22741c288010346) (w 0x213c0fa88b9017e 0x27443588270876 0x132c1de4375917a 0x2b621c2c3ad0fd6)))) (q (q (q (w 0xcd456c443b8b02 0x22fc2888727075a 0x1fa42f48b5f0ec2 0x22dc462901b0c42) (w 0x19c433588bd0ae2 0xdd41c4838b070e 0x27443582671186 0x2b6219ac82710ae)) (q (w 0x1cdc45f85a30a02 0x144445e85710bd2 0x1d6c3b6877d0cfa 0x227431087e90686) (w 0x215c1338375017e 0x15fa1c3c09d10d6 0x19a445b87610e66 0xc7c2e98afa8997))) (q (q (w 0x9dc3478e3915ae 0x132c304860f0c3e 0x263c16a8e1f17d6 0xe1c46285711896) (w 0x209c0fa8335110a 0x2fc1c4838b1186 0x21ac42b837504ce 0x2b3c4284335813a)) (q (w 0x7d413388bd0ae2 0xcd404e886b10ae 0x7bc2a4409d904e 0xe940fd41ef8a7a) (w 0x37946058fca84cf 0xdd65fd8184866b 0x3be07a80ef1385 0x1ef43cc81990ffd))))))))) (q (q (q (q (q (q (q (q (w 0x2aac3dd40f58f16 0x1d143818c7706fe 0x144c31543878a36 0x327a1c4c09d0a2a) (w 0x11da1c5c7eb07aa 0x69c4ca40f181e2 0x228c6b388a0834f 0x132e333892887ab)) (q (w 0x2832280cf95119d 0x3944756453d8a52 0xfe61fc8ae68aff 0x14d22f3c3ad1829) (w 0x1e2465c8f5104a2 0x1504479460994de 0x22b440790670346 0x1fac26d82108c27))) (q (q (w 0x19f612e88ac8c57 0x2452399c9f70125 0x25c449c476188ee 0x19a44944789915a) (w 0x1fbc4078ea30f37 0x11dc46947bf912a 0x13243d481931722 0x38ec47986f50d4a)) (q (w 0x20ec33489290082 0x1fbc40780a11206 0x1efc3e6889504fe 0x49c0a78157028a) (w 0x3cb23f0c87b013a 0x55c4b88895024e 0x5140a788ad129e 0x13243d447e98126)))) (q (q (q (w 0x2a0c0cb819311e6 0x1f82264c7ef101e 0x245405380a113ee 0x35c1238b90814f) (w 0x11dc43d88d304fe 0x29c04987e9017e 0x53c40780a1024e 0x19b448a8157112a)) (q (w 0x29e0a781450992 0x91e04e9099172d 0x5da3f0c9551e19 0x13245d347e980d6) (w 0x46c01b83230fde 0x24676809f04ee 0x1d8201bc80f000a 0x27e002800919da))) (q (q (w 0x243b0c1f51545 0x17c40498801922a 0xdc3e64809923a 0x2a8c0f182750e0e) (w 0x35c0eb81db0552 0x202443d8187052e 0x17c4049818f101e 0x24676866d115a)) (q (w 0x29c48e8895000a 0x178c494809f11a6 0xaa41c1403789ea 0x2fc0c38297013f) (w 0x410201bc66d006e 0x19c41cf8aa303c6 0x21ec13f80d70832 0x1a4c33889f7112a))))) (q (q (q (q (w 0x19b400480050a12 0x119c46980ab088e 0x294053818f101e 0x29c0c540a590be) (w 0x1b8475082c8830f 0x225413f885f0012 0x197a0ebc0c30cda 0x120428783e10906)) (q (w 0x2454668883d0c3e 0xafc48e82dd1eb6 0x19a449488ad0686 0x184c3ba4297912a) (w 0x22b413f8571052e 0xa5e44a86691252 0xa5c3e6819b03a1 0x203c33680c303ae))) (q (q (w 0x19a449488ad030e 0x74644a80a7014a 0xb94063819b0ee9 0x74405680b10f9a) (w 0x203c44a866d115a 0x19a44948037030e 0x3d420e8c0a7014a 0x2b4059825104ae)) (q (w 0x74401b80a5014e 0x95c384403790be 0x217c16e81d78706 0x14cc38c429783a2) (w 0x2e34495864e8a13 0xc540eb4613924e 0x19b406f85090c26 0x169422841d78cd2)))) (q (q (q (w 0xe2c5ee82110902 0x24543b681d701fe 0x30c14b8e4513ae 0x2400281d1006e) (w 0x19b405380a50ae2 0x61c15f885f112a 0x35c5d3879a806f 0x15c448a862b11a6)) (q (w 0x1f343f7889504fe 0x203c01b84c90f7e 0x21ea01bc66d030e 0x19c442f80371002) (w 0x3dd44df839c806f 0x29e5ed8994814b 0x29a0c3c9ab1275 0x172448e41d185ca))) (q (q (w 0x69e17281a683af 0x75e33381d71251 0x37c23484d50955 0x17f4833429791a6) (w 0x3aba234c7cd0717 0x225464b84c98d72 0x14263e682e511ca 0x14c43b98a13124d)) (q (w 0x2a8c67881e30536 0x1af408986a311a6 0x242848c97115a 0x21f444a885f11ca) (w 0x25dc40787cd006e 0x10cc2eb8be88537 0x6643d487490a13 0x25dc40787cd0536)))))) (q (q (q (q (q (w 0x1d7c23686be8537 0xa6e14d85a58e32 0x90c0798af510bd 0x57423180b50912) (w 0xa4c0048569084a 0xdd2244c29b10f6 0x234c1a182f50192 0x14fc2c18929124e)) (q (w 0x22b40cd84890a8e 0x21f47078895017e 0x25dc407829b10f6 0xd0c4944489806e) (w 0x32417a854706ea 0x10cc46989270ad2 0x1d7c244815b0d22 0xdc43e88951c1e))) (q (q (w 0x22b44bb880f0336 0x1f3414d887b017e 0x383c7d7429b8b4a 0x264476f4489912a) (w 0x132e1a184ca8b07 0xa6a309ca5103d1 0x1a4633a80370ce6 0x1a46348899110bd)) (q (w 0xa241098b3d063d 0x2fc29a89f70156 0x2ae00480f912ee 0x25dc0558cf70a69) (w 0x2ae48a800901f2 0xfb424d84b5097d 0x1af47df841313ca 0x240c22688970192)))) (q (q (q (w 0x1f3444a880f11ca 0x56c0554289813a 0x25dc01b828911a6 0x2fc14d81630aae) (w 0xa1c34889290cd6 0x419a055c6911252 0x2ac0cd87cd0a82 0x2fc4568977101e)) (q (w 0xa263ae8d128157 0x1dc03a85cb1405 0x22547078f532056 0x193a18fc8e51076) (w 0x5ec495835b1eb6 0x1db418f8143050e 0x1c8c4f58a1f0eba 0xfa42a2844d1a72))) (q (q (w 0x139c20188d3124e 0x239404584b109aa 0x21ec4bb880f006e 0x1ea4058829b0156) (w 0x249a18fc75f0a82 0x151c49482690a7e 0xc7c3e680ab10f6 0xa6c08988d3089a)) (q (w 0x90a1f4c03711ca 0x57409380b5816a 0x1b042b48c0f084a 0x159c2588a5d0e52) (w 0x1ea408988d307d2 0xa6c01b88e50012 0x203c18f83450f9a 0x2ae055887b12ee))))) (q (q (q (q (w 0x2ae0558ed70a12 0x90e44a8e0f17f9 0xa6e0f1839f0c09 0x1aec50f908111c9) (w 0x3c9c0c286bd13ca 0x25dc40780370156 0x2e2c5ee864c863f 0xfa6004800509a6)) (q (w 0xd242e7804f0379 0x9ec56582e90656 0x240c44a824304fe 0x61435d86f10fde) (w 0xfa4493866b1e4e 0x23945f984fd0a22 0x3c9c0c286bb143e 0x25dc40780370156))) (q (q (w 0x13e122831f11a6 0xb747ad833b0705 0x19ac44a82431596 0x1aec37882bf0c8e) (w 0xdc0558f27030a 0xb5213dc977101e 0xfa425382ef0752 0x111c13d892709a6)) (q (w 0x13e18f88d3009e 0x2400284d317b9 0xea62e1891c84f7 0x24ac493827b1229) (w 0x147c27d83a90cf2 0x1fbc472804f1252 0x61435d89fd143e 0x203c01b80ab1e4e)))) (q (q (q (w 0x13e18f88d312ee 0x234c02783851269 0xfc469404f863e 0x147c76b84b109aa) (w 0x64c3d485ff1252 0x1fbc472804f1506 0x25dc40780ab1e4e 0x2f7448a403f806e)) (q (w 0x234c004834509aa 0x25dc407803f01ae 0x35a4108403f800a 0x26447948ae10ae2) (w 0x13c01b8672809f 0x249a027c03f10f6 0x187c49587cd03c2 0x11345f989b90192))) (q (q (w 0x24a428f804f11a6 0x203c79387ef11ca 0x2fc456894f006e 0x25dc055803f10f6) (w 0x24c5438914809f 0x253c44a897100f2 0xfc43d80bf115a 0x30c01b80ab1e4e)) (q (w 0x3243e685ff0f52 0x160c0278977101e 0x3243e685ff0f52 0x25dc01f887b101e) (w 0x279483f41e1809e 0x61435d86bd143e 0x3c9c472844d03c2 0x22b44a78037101e))))))) (q (q (q (q (q (q (w 0x2ac01f887b017e 0x179c48a41e192ee 0x234c269857104f7 0x150c2a7431f83c2) (w 0x784469800901f2 0x159c027803f10f6 0xa3c35d404f863e 0xa3c37e847081f3)) (q (w 0x22b47928929123a 0x421c4078f2711ca 0xbbc3a082fe83c3 0x1c6401b851103c2) (w 0xdd20f0c0ab12ee 0x75c44a42ff81ae 0x21f43788a1f13fa 0x64c5a781d78d76))) (q (q (w 0x21ec3f788e50f52 0x13c14b81e1017e 0xdc4bb880f0156 0x2d2a18fc56b0866) (w 0x17f43d443a98812 0x12c420183a90326 0x78405f887b063e 0x2ac79387ef052e)) (q (w 0x13c01b8977101e 0x21ec0eb8dca83c3 0x75e3e688e5017e 0x3c9c43d887d0f11) (w 0xbb40df839c852f 0xdd410e86f105e2 0x20b4064876b0d76 0xcc444a897111a6)))) (q (q (q (w 0x247414b82bf10fa 0x2a0c0eb88ad122a 0x240c04581e10f9a 0x203c0558f270fde) (w 0x13e027803712ee 0x22b443d8f5b05fd 0x146c15183888157 0x251439d864f0aba)) (q (w 0x2da435e86b90772 0x35c5c88b4b129a 0x240c4568f5b0346 0xe220dfc92710f6) (w 0x157428d82a3077e 0x251439d864f0ca2 0x25345b586bd0d72 0x27434e41d7830a))) (q (q (w 0xa5e04e869e83c3 0x1c3a151c09d071d 0x27436542ed813a 0xbfe04e86c885e3) (w 0x18a218fc09d0d29 0x2740484331813a 0xe3e04e8ca08123 0x3aaa1cec09d1d49)) (q (w 0x27402043a9813a 0x33604e80cc8083 0x148a1f4c09d0e25 0x27409c43ed813a) (w 0x102604e87108273 0x203fc09d00fd 0x27484c4001813a 0x8c604e8230884b))))) (q (q (q (q (w 0x1d5a238c09d1e75 0x13341de409d813a 0x1fba253c7eb075a 0xc8420344b58356) (w 0x13f60c18c5c897f 0x312284c1831379 0x155c2f040c58012 0x14d605f8a888a47)) (q (w 0x1ce204cc0090131 0x2fc19a45438d02 0xc7605f831c866b 0xfaa202c1db0809) (w 0x2fc57245458b1e 0x153e218864c8a8f 0x2e0227ec4fd0b6d 0x29245a94583857e))) (q (q (w 0x384439b458f8fd6 0x16dc78088928b6f 0x17861f2866d0ae2 0x16de1f285b71e01) (w 0x18a649083091e5d 0x158425884b90c36 0x101c63d87011356 0x2b9c7e888f10836)) (q (w 0x2fc4558b77082a 0x15c43a585b71246 0x19c42f083e50cda 0xc24a86928b6f) (w 0x3e7430845e187ca 0x14a44e0464d9302 0x3f5c4438d851062 0x13fc22c872f197e)))) (q (q (q (w 0x2fc5bb84150836 0x16dc2f0840715e2 0x34942dbc67107ca 0x16dc42f45e180ae) (w 0x9d22f0c5e10d03 0x7d471a8b9f044e 0x9d2348c0bf1472 0x245234ac0bf13b6)) (q (w 0x217c33685710d22 0x62c32b46918b6e 0x89c2a48925201a 0x245451c81f51c3e) (w 0x1a44340894104b2 0x2400185e10ae2 0x19c42db866d07ca 0x7540ff45b78cd2))) (q (q (w 0xc02b8cce83ff 0x17862db83e515ce 0x3f5c6c289c11061 0x1cbc2878511197e) (w 0x24cc27f825f08b2 0x178471784150836 0x24541f28ae70b6e 0x143a32bc3e515ce)) (q (w 0x24cc2c0815d08b2 0x178432b83e5082a 0x35c4f38b9088b3 0x195e4f488068bc3) (w 0x2a44403852914e9 0x3d1c3ff88150faa 0x195e5a186568d03 0x3fdc56a80d7139d)))))) (q (q (q (q (q (w 0x12c43c18dae8d23 0x2a1414187828d3b 0x2c34e89e91696 0x1a443a582550076) (w 0x10641cf89330d02 0xc004810507ca 0x15c12781e316ae 0x116400c866901fa)) (q (w 0x54c843866d024e 0x1a062db81590292 0x195a348c69113e5 0x1bc2588483150a) (w 0x106c20c839f0d02 0x1a4421380030d26 0x19a40a480fd210e 0x19b402b824f03c6))) (q (q (w 0x64093815902a6 0xf9420a85b708b2 0xf9407e869116ee 0x54c0ac8149024e) (w 0x116400c866d0cd2 0x15c12781e30b6e 0x9fc4f881848caf 0x6167fb89f315aa)) (q (w 0x1a064f980d715a9 0xe020c2c019030a 0x14c40c2836f0e32 0x78c32b825f04ba) (w 0x54c283866d049e 0x49c02b814902b2 0x5720acc4590b6e 0x10544998581131a)))) (q (q (q (w 0x143a0c2c3e502b2 0x24533829d0222 0x56422c83e5082a 0x44612f818504ba) (w 0xdfc36e8e8110d1 0x204a0c2c7030dce 0x39c06b827f1532 0x125c24f89f90efe)) (q (w 0xa7600c87290ec6 0x61416e81211ac1 0x11fc0c78643053a 0x1cbc05e84470102) (w 0x3b442cd807303c6 0x10641cf800b0c02 0x19c433485b70032 0x105427f866d0ae2))) (q (q (w 0x1164349825b0076 0x2ddc83180031266 0xf940ac874b0222 0x8fc02e407384aa) (w 0x2d5c80940bd844e 0x218a02ec0bd00ba 0x1004100418588da 0x2a140bb8fd901fa)) (q (w 0x8e432f87830566 0x18ec0c58105030a 0x9d46cf8641010e 0x166c71a85b30212) (w 0x2f402e8053049a 0x106c20c839f0012 0x19a40018693082a 0x16dc22c80190ce2))))) (q (q (q (q (w 0x5641f2866d0ae2 0x2032029c0730222 0x14c02ecf0102c2 0x1d2c42f40738316) (w 0x772039c05300e6 0x2f629984f90a5e 0x14c42f874b00b9 0x1ce039810582a6)) (q (w 0x15aa084c1f51b69 0x3032088c56709f2 0x1afc2b4415985ce 0x23e453189c083bb) (w 0x28b420d8a2b1166 0x54c12285e91616 0x4f43fa81511136 0x266463d42019246))) (q (q (w 0xc9402583268473 0x23cc2a087cc8097 0x253c83381a30336 0xdf212ac8ad101e) (w 0x1bc466541c18382 0x113412dc6bb0826 0x18ac00c80d71722 0x9fc15f891d0ae2)) (q (w 0x30c2508406853b 0x9fc1218b690567 0x6f2193ce0f112a 0x1d40664047808e) (w 0xd2c11a867e837b 0x23c0088138846b 0x33ea008c045021a 0x25dc5e3808f9a86)))) (q (q (q (w 0xf960838e6b0273 0x1f7a200c2610cf9 0x4e40da81a904ba 0x17a47ee413987ca) (w 0x2b220d4c25d0802 0x6a4735818b027e 0x41c2ab81b50272 0x4e47f68e648273)) (q (w 0x196409cc1070aae 0x4e478081071fba 0x4e478087a70aae 0x281c3a341398366) (w 0x3c045e381390f96 0x6a44bd87ca8353 0x2eea0d4c1391e02 0x62c0c68cfb027e))) (q (q (w 0x6a65e381a912ee 0x99465c826b0c0d 0x203a0d9c5571cea 0x3e1a0dac7a90342) (w 0x68465c825104ae 0x17b404985571cea 0xc4c0d481b3036a 0x6cc0da85ed0126)) (q (w 0x6862ab81a91cea 0x6a61b483651f0d 0x6420dac39f1755 0x1ea20c8c1a104be) (w 0x3b82189c1910a0a 0x6840c88313035a 0x2f1c4bd840a8323 0x3a4c00741a18126)))))))) (q (q (q (q (q (q (w 0x11044c08bc712f6 0x155c0c8813906c2 0xc4e4bd9064835b 0x3f2a1f2c18d1301) (w 0x6dc1f280e101b6 0xd844c08441035a 0x6b609c85570322 0x1ff20dbc46f101d)) (q (w 0x22ca1b0c8830346 0x1d1a1f2c8150346 0x7fc55144019ede 0x309c32841ff8456) (w 0x27ac373876d0ee6 0x3f7c1cf849d0e52 0x8ae17580cb0ae2 0x8ac00c83ad1fbd))) (q (q (w 0x70a205c571017e 0x30c0298d0d08ee 0x642b883b30816 0x2daa029c0bf0456) (w 0x33da115c2eb018e 0x2af44c5440b8c7a 0x11be13f822a88b3 0x125e56589971a2d)) (q (w 0x220a27cc0cd0139 0x2602282c8a1026e 0x1f5a129c25304a2 0xb43c1425984b2) (w 0x78c68e450781d2 0x97452d452f858e 0x155c73a8ff50f9a 0x1edc73545418272)))) (q (q (q (w 0x4e42a087ab0aae 0x150622e87c48273 0x3dea2d9c139074d 0x1e843ce809304de) (w 0x15042d987e7034a 0x33cc72745b38272 0x16dc0ad815e8b6f 0xe620afcbd30b66)) (q (w 0x62c09f86710cd6 0x16cc65285b302be 0x10c43bc85e482bf 0x1fb40d287a91306) (w 0x17b478085f30226 0x16e21ccc245092a 0x26c285826b139a 0x269423284d109a6))) (q (q (w 0xe642a044658862 0x57e0af85b30272 0x1fac5e98cef0315 0x57c049814d017e) (w 0x57c519837282bf 0x95c0d4415f8b66 0xe6608983808353 0x4e43ce815f04ba)) (q (w 0x17cc68e88ee892b 0x9bc0ad8f7a8b67 0x4e624a80930272 0x2a0a24ac49514b5) (w 0x57c09c849504de 0x4e41cc8e748273 0x17a45f3413982be 0x3b840c9815f8f52))))) (q (q (q (q (w 0xe46be80950733 0x4e408984d50ace 0x4e426a8567017a 0x21f429a403988ca) (w 0x5743f580df0822 0x13542b585670a9a 0x4e405181390072 0x2f60748b068073)) (q (w 0x20c04385d719ad 0x2dc06f8fbb023e 0x6042368b0a8107 0x314031811f02ee) (w 0x2dc05e808303a6 0x24c09c84f30616 0xd94279408384ba 0x20e12e80930106))) (q (q (w 0x23cc40781970fdd 0xe4041826f0bda 0x3fa4041c25d0126 0x1a05ec1390072) (w 0xc607486890062 0x4e406f80c5043d 0x31601c8083130e 0xda41888f931b79)) (q (w 0x8fc0184411930e 0xc4410a811a88cb 0x1d9c6e7836a88db 0x2a4236800d00da) (w 0x14423280c5043e 0x261c09c817b0302 0x14605e80390106 0x1c22036c1ad0b65)))) (q (q (q (w 0x20c4c38051042a 0x85407540a98072 0xda401880a9043e 0xe4041898700a2) (w 0x46a054c139017a 0xc406280a90822 0x261c09c805106d2 0x14605e80390106)) (q (w 0x261c0a48145043d 0x136407480328153 0x87c22983c68067 0x4741e684a908ce) (w 0xcc06280a90c2e 0x4e4240853b09b2 0x14401c8083130e 0x13641e684ac80a3))) (q (q (w 0x2a410a803a8153 0x2a606280830272 0x261c13281b31cd1 0x23cc1298a5a81d7) (w 0x46c18880eb1cd2 0x2f409c80c50152 0x20c0c880390106 0x3cf42f686088153)) (q (w 0x129413281770126 0xc41b48051047e 0xe40418987017a 0x3aa018c1390152) (w 0x2c10f405184d6 0x2c459180a9800e 0x20c4c380bd0062 0x1b2062c1390072)))))) (q (q (q (q (w 0x95c0498217041a 0x1b606280390106 0x3b7a062c0830321 0x3143d0880704a2) (w 0x2f405883110152 0x1b401c8083130e 0x4e44d381390062 0x1e640d287de8063)) (q (w 0xeac1ec40399ab2 0x1ac03481fb000e 0x365c2b58980800f 0x16ea034cbd30062) (w 0x399407a856d005e 0xbe5e9803100d2 0x1a65e98031091d 0x15b42dd81730065))) (q (q (w 0x47405c80068067 0x260401685070246 0xbc03480e90066 0x3d7a003cbd30062) (w 0x2f4c01880070ad6 0xbe7e688ee800f 0x3cca019c3611115 0xb5c7af8981005a)) (q (w 0x1c5e9803109aa 0x3f640ad80f4800f 0xc40038e6500d3 0x16ec2b3400797a6) (w 0x3d44c0861109aa 0x1c1e98bd30062 0x39940ad8fd880db 0xc4036802d0107)))) (q (q (w 0xc4034402d97a6 0x84c306406997a6 0x2e40ae406d849e 0x1354074811d000e) (w 0x159a05ec02d00d2 0x1e0c08e80bd0182 0x1403480e909aa 0x2e43204005805a)) (q (w 0x399401680e9023a 0x2f4c00289811ebe 0x1902016c0070062 0x39944c0802d099e) (w 0xc45e98007000a 0x1e2f48fd2800b 0x16c5e904a9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(2,14429511713),(3,1008911880251383841),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,26127463994133958726140578880025575451838367604758),(12,14362787926),(13,103375185313602399407587400),(15,139104395567159),(17,112710479184017),(22,1080969474289262625),(23,8486511185786645037089),(24,14429986849),(25,8265006138415519318049),(26,12214255649),(27,131956093378672),(28,7084252369418885275673),(31,8855450546118566215735),(32,309515236545769524621889232925),(33,567608602161276513951392656056229189337105),(35,32040223802814887383883816),(37,1414163272303001611),(38,703177750375228977241928114187),(39,131956496031856),(40,72846045642420124388556833),(41,4685778894517870566322659622576153),(46,11678236816),(47,1035928528602734689),(48,12618117929805699014681),(50,114362967793803),(51,8265006138415385100321),(54,101716906598566),(55,1121528813870317743),(56,4694644454641154232316379653527020616353906742),(57,1794187),(63,1697253587065287819270),(64,1728663),(65,7932964729695182659617),(66,1116995523670524024),(70,309514329630138465305336471574),(71,788221754682261642),(72,19109802627395240610011181250072821792),(73,1425454),(74,1013431425616298014),(75,2028471242300489109506482273075206),(76,842272646657892496),(77,1085495068377948360),(78,14315123814493904920648),(79,106115490029747),(81,123709487784081),(82,29318849468124207614500886),(83,284745856257174233466464870422),(84,554651545608169674432371097633),(85,41210936123061253803760776063729524762),(90,544758000112440531846423511178),(95,1581239),(102,14351814606019314769930),(104,8265123215508995792923),(115,9298276029016866521177),(119,9298127374490807648380),(120,1040451924875731091),(121,1099004767009914994),(122,864778000075456545),(124,86745039725303814443991066),(126,1135012671697158205),(127,963870386419859607),(129,1121516168412733555),(130,14698111115),(132,9187564043223428407471),(133,9335169526511208890573),(135,1121520014421336178),(136,15101288664),(137,15101255837),(138,1040432126954569774),(139,123707273224246),(140,16711950493),(152,170159794802573447013674270623783740243994),(154,12765628834200420605963),(160,120407194837142),(165,707150362641645626),(166,118210050777247),(172,7626953570371634206016490975977494),(174,15101231313),(175,8855139796089506619408),(176,11678122015),(178,16913408201),(180,75264635128894884081246356),(181,175934276116512),(182,14362001441),(183,16174653486),(184,981904030141407347),(186,9150566931048664883227),(188,1544801197003898905),(190,36574286156377732552253472),(194,8080651302515938771098),(195,874040981626041832441477595162),(206,1008911880117485601),(208,87421711753262),(211,11806208973589176360985),(212,7121294488999264649232),(214,9664471073),(218,60147638608557651163480086),(219,8855301933377975492641),(220,1085497268072366281),(222,14351814606019314769937),(223,2765619107595204950145381918234197714673066010),(224,34759015660898587941011482),(225,91819019944070),(226,871585958248666644077842006032),(227,1121499123834839191),(228,124804368777350),(230,14905419600110310195234),(231,7626810007714493832351594782195768),(232,284745856257169717222252421142),(233,99515601338502),(235,1349350269887736214376938461898709597021224982),(236,36574175444400187866800160),(238,1843408),(239,67706930159792552986853409),(240,1823976541990764550),(243,93465401024551),(244,10847144907794660253702),(247,9187320822454533054599),(248,127008761110697),(249,5111706996737877855719272752013344),(252,12550856839),(253,14228750536),(254,1117016417009008792),(255,69520097636387948424413318),(256,9297947230505981272188),(260,981847398043885661),(263,9335174030106943537182),(264,9150666051479267893363),(268,8892371076209278574706),(273,127005874454574),(277,36572035410388216220696601),(278,14020088496555383291949),(279,2332739577330310856679650824142879),(280,7869884441453394024628792596889617),(281,1135012671898730676),(282,114859537981668596111482906),(283,1013429227599626264),(284,37781330209935160542314528),(285,1941675),(288,1121528813870252205),(289,39881261899389527615064919489227513878),(291,389299645075102643614248539636182877913105),(292,37782289463144991374442527),(298,1080969474289303585),(300,1008902535141113889),(301,47688224791941319975341748846529298454),(305,9150593972439249518625),(307,127007821758663),(308,37783396492984790827851801),(313,995415378779332723),(317,1117024664151597271),(320,16174817387),(321,14564114486),(322,75264524642104469267742834),(323,16980385945),(324,126034796857414182844719159),(325,100617462112370),(327,126035128862779262621941786),(328,8855446079355061403737),(329,100617327632498),(330,1135039612819472587),(331,1841990940500246534),(332,819754100241612915),(333,127001311109159),(334,326709456805972643791691455264168085807130),(336,36574286124867380446691360),(337,1805998431794724936),(339,14020088496554242416693),(341,4868238865723254535751849076211744),(345,127006075961367),(346,6936791009569344266380),(353,11437499272096421175334),(357,1116998273120755879),(360,16980517089),(361,1121499123901980838),(362,139103322218696),(363,119311441690777),(364,1139547611030298790),(365,8597025012095827361942),(374,1824012830304206920),(375,139103657795805),(376,1747451636638908488),(380,1974497),(383,1769969634775760968),(384,12953395246),(385,614090803558139171936910303347),(386,36573585103541737588310047),(393,58034306113266904227463232),(395,1121498023584948377),(397,139104932905062),(398,1116998823077904536),(399,1769933346462318598),(401,8080574727574888022163),(403,39881525649963996145275594637578600479),(408,36272091640008665385730100),(409,37782289503680687360966685),(410,100615985537088),(418,1013393482733314071),(423,123617277192009961460531234),(424,515017816207050917526622363670),(425,10588867995857487921174),(430,126458199761035),(438,517287690242628605853346771535619414253600),(439,1008905832937685025),(440,9335174030109896605854),(441,123709622509772),(442,19647258430245742634549270),(448,711654513233231905),(450,15503990999),(451,3772978842397303845547785587269664),(452,2515308503280075556285756197109812),(453,72543851076488919922901025),(454,1121515068766748853),(455,15089702383366206349318),(456,9150666051479267770566),(458,119860056416422),(460,1080949682139832351),(461,131953476337832),(462,14942425704640249831496),(464,76171477306276167078772936),(465,16174997705),(467,1008924524702572640),(468,15053106169082507141192),(473,1040455773166362759),(475,76473265944722270825103475),(478,14564360390),(482,127243279833567804797796360),(483,869296444452053131),(485,5132066196709777698117437411999896),(487,136904298930380),(490,4543799551108154024646519560601626),(491,9298276029017134923869),(495,1486246156249423882),(498,9298023791147810037793),(500,14351832620417824284678),(501,136905372737756),(502,15052993577442286829597),(506,576930535424586147048366473271),(508,1040451375120040074),(512,131951194357894),(513,123709622419609),(514,8117508746471296704656),(515,14362820694),(516,15052993577442018517068),(517,1040432131384664214),(521,27506087995559712257204246),(530,963203790936997240536834424849),(534,13873000950870357991480),(535,126456320942215),(539,9335174030110903509197),(540,1040434328931033134),(541,1085491219953025224),(542,1135044011469996236),(543,132506655055987),(544,1008911880117420065),(545,12802558334100885135386),(546,104576695600647841765367834),(549,6863017558368448749683),(551,2332724718724998253256490438705158),(552,136903762043084),(554,10670530583),(555,12470512453668838203410),(556,6369444191265950461862153529212954),(557,118211795902578),(558,123709487775768),(559,120410819158130),(561,117112149532786),(564,72543851076488917170790424),(565,981902380739747955),(567,299616248301339463385859964953),(568,2535548817784198423395765091368994),(569,981902380672106611),(570,846853145309220564801958363154),(571,1040451924875460755),(572,4125806661722910743014263376384913609589063714),(574,1117019166458962054),(577,136903761952921),(578,136904298930385),(580,4868318102953192130084776423186457),(582,10201473048),(584,990903528989032587),(587,299616248522722925113529073690),(588,139103053611165),(592,15503909014),(593,98968060395688),(595,16711999703),(599,1139547611097391308),(602,8855139778499468075025),(607,14362001467),(608,846825948315481241548315213846),(609,9335137995266167873751),(612,157784281120800),(613,8854950627315118743611),(623,963853891262038105),(628,8486340044054143639649),(629,1044962122311000233),(632,1085491220020134100),(636,16617317571327355649384538369299767306),(638,4543799551110257259754182165364767),(639,16174973137),(640,8486511197880870289497),(642,8043645209524696244251),(644,981886983817388059),(645,121510599155912),(653,12987070831177367224352),(657,83569393803297),(659,837748699420811295),(661,284753715308100461477128036381),(662,1085494518890602715),(663,93700311349833677452795926),(664,12953485487),(666,106115355795602),(668,842273747646120104),(670,309521584070576445756839034909),(671,136904298963101),(672,118207701319704),(673,7084391982655930638369),(674,136905372737693),(675,9150409306712719835270),(676,98967590625448),(677,9335169526511208865992),(679,1139547610359275729),(680,1135030266232520860),(681,12987016787981636984849),(682,9150449851753615007760),(685,1139537714419007696),(695,15385102504420222361626),(696,1859699),(697,1884387),(698,16644964472),(700,1621353595046060072),(701,277331515939561726010775109666),(703,6863017558367844589683),(704,123709890977992),(705,53174069311323840269386648108562382870),(706,1139547611366039761),(708,139103322169548),(710,118209782112370),(711,8523377664980147126387),(712,16174858385),(722,15100780697),(724,13282160193960348811304),(726,1135039612752363721),(727,309521584070535900715876286496),(733,123709890822301),(734,1117025214377279656),(735,1117024664621220008),(736,4685689757393031021134186086137887),(739,1441218405574451232),(740,940939013525403961419945697309),(742,98967791960232),(745,132506251927705),(748,13429734148749316948012),(751,1022573837773095336522956595222),(752,26297162157928485549760538),(753,16980508762),(755,9150666051479267909847),(764,36574175444400737622622240),(765,1121530463137489065),(766,15100747921),(767,139103321661585),(770,127006881923187),(774,12080996520),(776,864778000343892001),(777,10847766404543237382150),(778,66497856833785376934101131),(780,15235178610),(781,1008923974476578905),(782,1099002567986659442),(785,13872496542212319518776),(787,16175030477),(788,72846304000421596683501674),(789,8855477611153750958195),(790,11807033205447031865376),(791,15503909017),(792,136905641074802),(793,136905640812658),(794,134704470073458),(799,1135043461982355571),(800,14228791441),(802,98967590600871),(806,8892195421527541555231),(809,869298093652418713),(810,139104932995288),(813,16980582625),(816,15906537674),(819,2072690),(822,1794162),(823,8486367044206531452959),(825,138553096355955),(827,6161505284833486774294),(832,1080963976730959895),(833,14631354539),(835,16644882552),(837,1103505618395398300),(838,9187564039927309664456),(841,126458200146054),(842,72542412189928121055707251),(843,16643981359),(844,14315123789751604543522),(845,132503232209071),(848,15089887040847405711394),(849,3449143),(850,3514655),(851,3547451),(852,11843201539279130345503),(853,127008291586193),(855,3547417),(856,1085494518622118002),(857,1581201),(858,3514653),(859,3547421),(860,3383583),(863,15101305040),(864,3547423),(865,76171514199764863985188979),(866,1040455773166420142),(867,2434136759790973803798492227059736),(870,9187564043223227007144),(871,102816082608267),(872,252569993078376515249381892130),(875,118761685672083),(876,1135039612752363687),(877,124829265238709666251997271),(879,123709823844564),(881,29319845686869884500394006),(883,3547447),(884,12550660235),(886,3350841),(887,3383611),(888,3416379),(889,986375739837399146),(891,14020088512500852293692),(892,711649014735487006),(897,3547457),(898,3187015),(901,711654507393851420),(902,3318091),(906,123709018407069),(907,1035908187906162790),(908,15101296793),(909,8486484176286260748422),(910,3187027),(912,1860035030454681622),(914,284755528881373903497283764246),(915,3514711),(917,1080944184179867760),(918,3383643),(920,98967791739019),(921,1040432131183132718),(923,1044962122311065775),(924,58035339135439730027274273),(929,1116972981198831736),(931,80273610948714),(935,15503802503),(937,131956832206944),(940,7896143322233626288267),(941,3383667),(942,3416435),(943,15101264029),(944,1040433780786323594),(946,1085491220020125900),(948,132506252443793),(952,12987548277609457188896),(953,11437526309087280939033),(954,309519768837001462063827255318),(957,824242854582894622),(959,9150593984536695742522),(960,15436619951),(961,972877035583225992),(965,711652313672458273),(967,309520072913274905323253260317),(968,74962256293718160435380270),(969,1139547609419415733),(974,123158255755360),(977,123152953507930),(985,26296534919090934823247901),(986,684627416971264024),(992,596758433233301089616807788576),(995,312071160099040055815785258366232608255925964108963857),(999,299616551602849651702133833759),(1004,106114617425950),(1008,10588976087196683132960),(1009,6457072080305736917022),(1012,7564011833272860573841),(1013,15503917271),(1016,8855256894083166822423),(1019,1441187618644811805),(1020,136904701567180),(1025,136905372786903),(1032,126456051449903),(1035,36573216092099069731930137),(1038,819735405792378934),(1040,837749804301860922),(1042,864771402066083904),(1044,136904701649111),(1047,1008886590141939808),(1048,15436873824),(1050,102266997989527),(1052,136904298659993),(1054,136904701657289),(1058,13960323211),(1059,119311441756295),(1060,29319845736440270149992480),(1061,1121523315305160857),(1065,27808651550416138681237526),(1066,2535585955985303265378411156332566),(1069,127008761110663),(1071,1966254),(1072,65894353244757831045054616),(1078,284755528844462396549617623062),(1086,1532018),(1091,16913318012),(1103,9187564043224099496110),(1111,6862873374452841963543),(1120,284753715308082447079826571286),(1124,136904768463029),(1125,94905288935630121780789279),(1126,12765583798203610259485),(1155,9187564043225643262066),(1156,9187564043226247241842),(1158,828762947421626482),(1162,1966310),(1164,8523233532200489115763),(1165,16174882930),(1167,76171514109684623221391475),(1174,1139547609419415666),(1179,309512515282083774287235506198),(1180,2398346975798534291481),(1182,12214255663),(1183,10551947470165694996502),(1184,13758972049),(1185,238048629948448),(1186,3449209),(1187,3088705),(1190,29319698112917294823981078),(1192,36574286124865180886564896),(1193,8486484160886587252763),(1196,614471),(1197,1121528813467689177),(1201,1679558),(1205,127558852329607),(1206,86441553801713007995387935),(1207,708131022280062442320593084447),(1208,8855301948774091194429),(1209,1704007),(1211,1302675),(1212,1121523314298642585),(1213,10671562887),(1214,12987016787981636935697),(1216,1008911880251637793),(1217,896295497529737232),(1218,15101116561),(1220,118209782210714),(1221,11437526296992653131814),(1225,14430052502),(1229,309514328670813196232205615135),(1230,8154325639884241059904),(1231,8338887703498350567538),(1233,309521584070576447957808676896),(1234,16175079640),(1235,14429708441),(1237,3514721),(1238,13023964301730452537376),(1239,972895727683526770),(1242,4612172457769041354784),(1243,37783396492986988710068253),(1244,37783211917454912755327005),(1245,27506309415048039130251290),(1247,2580767),(1248,3579082725450198769693),(1249,1134987379708313724),(1250,6862904954082770862138),(1258,3579082729848245288992),(1259,3383607),(1260,1121528813870399686),(1262,11843201539279130247199),(1263,2398324448454615703574),(1264,2810167),(1266,3449175),(1268,26599578080260235488083990),(1269,3383639),(1271,2547999),(1273,16107421726),(1276,9150593984536427307062),(1278,3416445),(1279,9150593972441799458873),(1280,1013409981985161270),(1281,32039338462675541940060166),(1283,87421711753363),(1284,102815008759955),(1285,1103481976277581939),(1287,824241204979908742),(1289,1121523863517569138),(1290,14429905055),(1292,50478224155869445255217178),(1293,120407194779795),(1294,74959267578856266007511130),(1295,3416411),(1298,15503909072),(1300,12765664863547799822362),(1303,9298280537012527595635),(1304,213862125977699),(1305,1843405),(1307,16174817326),(1308,127005875364010),(1311,1134992872366907451),(1313,9187564043226246914162),(1314,864793938631483456),(1317,8265123215508995563547),(1319,972895731307700371),(1320,1966183),(1321,15503990985),(1323,842274297670213779),(1324,1080987070435475600),(1326,12618090910408166268950),(1327,15033172015),(1328,15033811040),(1329,1135030266030686301),(1332,15503851655),(1333,94905289007702009469853725),(1334,14430109831),(1337,37783211994006760236449824),(1338,37783211921949166198521888),(1339,309520072027714081350872203293),(1341,3039543),(1346,963870386419859479),(1351,13872496542762679066649),(1352,9298275992726473170974),(1355,1116998267818156087),(1356,13651153631026661179442),(1358,123709823778905),(1359,571996609764109550677930729494),(1361,102266326794378),(1362,1116976274834137143),(1363,2398346977998295793690),(1364,1139543211977171160),(1367,29319808829438023770046493),(1369,100615985512595),(1370,64986515114354248252702858),(1371,94002247481121952548454432),(1372,1441218405574565920),(1375,7084369466306188484638),(1377,19647258430258388293386262),(1379,1008893187614048303),(1380,102266326794395),(1381,11585073225236054728730),(1383,1121528813870399654),(1386,16107618358),(1387,103916131229862),(1388,132506252443864),(1389,1396207697464320022),(1395,15503909066),(1401,131954281717904),(1408,824250001945419890),(1409,12987052816778589241376),(1410,9298280541962477576307),(1412,309521584070549423609117614102),(1413,13959913611),(1418,132506252296390),(1419,453134114898949621847144275996),(1422,1117016417008984216),(1423,10671579283),(1427,596755108909013901132481028262),(1432,10551929440923711389721),(1433,1135039612819579088),(1434,27808651491856696322809878),(1435,123708816728209),(1437,1292599620488855608),(1439,11806479192865420607517),(1441,29319698144468883111936022),(1444,36574249186331140179812377),(1445,26599578080272879938953242),(1446,10551803340134145040406),(1447,86441553801710807428620317),(1448,7932816104309470052406),(1449,127008023134358),(1450,12765709902292852490266),(1452,1558359826454241362),(1453,12618090910408166268998),(1454,29319845736440270149648410),(1457,75264192533143952200892568),(1458,14698143901),(1460,26296202859679909463449626),(1461,16926990841650492131721238),(1462,299616249703454172813558284317),(1463,1085494518957400233),(1464,139101174431901),(1467,16175079626),(1469,4612122915974116999197),(1470,9150593986731289845789),(1471,16175079622),(1474,14905428604010761609222),(1475,1135039612819472588),(1478,9150666047630171045977),(1480,10551929453568162258970),(1481,8523413693778843918487),(1482,1585320401054523424),(1484,299616249482075199291347124249),(1486,123709756670109),(1487,1121523315976364201),(1488,127008761045127),(1489,1121530463808970968),(1490,663627),(1491,37781108803955435071840278),(1492,240188176272882659873069162527),(1494,36574286156395326617550880),(1495,111611101757579),(1496,1121530461929537689),(1497,11437373169657520209951),(1498,73752592536779443454320793),(1499,12282224793),(1503,1121528814205984976),(1504,846816880043695580120248672326),(1505,127008761045161),(1507,10671595659),(1509,1040449724308774976),(1511,5050916748228279694518374927663136),(1513,14429708423),(1515,596758433233301074223644999712),(1516,123709487833112),(1519,1117015867454570701),(1520,127000640020519),(1521,9150593986729276547159),(1522,66497856869814173953056908),(1523,702640713820807199),(1524,15101296785),(1525,1085497817828180134),(1526,66498779238556251163148428),(1527,37783396492986989851140125),(1528,138554640236752),(1529,27808651527870649867649046),(1530,9187564036076602826866),(1531,1035945575999668358),(1532,1035945575999668363),(1534,284744042757759830836367278102),(1538,37782916774041237999403034),(1539,14462751814677760114728),(1540,13651113095330674655303),(1541,12282224775),(1544,1855549571292463129),(1545,1292599617871151129),(1546,9150666051479267909830),(1550,104580053358461655569883162),(1552,86446239585456102966550550),(1554,127008022683795),(1560,1878069771875745884),(1567,111838699131638170830815282),(1568,35063091916325800731099158),(1571,111611974123661),(1572,299610809352780439751368302624),(1573,127008761258150),(1576,1558296054712647751),(1577,9187564044322805768351),(1589,12215238710),(1593,1121523865061171353),(1594,11806479192865622130720),(1595,37782510941183410327478304),(1597,1441220604597854240),(1598,1139547610493149365),(1600,6715331001493094449206),(1601,563003285641371677),(1602,1116992773347090489),(1603,9297978754048064987190),(1605,981899631020613770),(1607,132506655146199),(1608,5050916748228279694518374927654944),(1610,194068164837408),(1611,86441553675610017862246425),(1613,14020088505352482938909),(1615,127558852821207),(1617,114859759342597481028821024),(1618,123705729622155),(1619,13288857739),(1625,15436529718),(1629,1777865),(1631,15436562490),(1633,470969905621178990970151087914569603039238),(1635,120407194804371),(1638,41875225666765077449196669880588877850),(1639,1035927981598785670),(1640,126035128903319903525101618),(1647,11408883751),(1648,711654512695975969),(1650,5050894460773731803735194545209366),(1655,8486340043504388104326),(1656,14631354506),(1658,102266863739015),(1659,1040432681274695830),(1660,8080619775119255486618),(1661,96217066455174),(1663,968388281309192331),(1664,8523413693779313803398),(1665,87421711728779),(1668,1134992875118633051),(1670,127008761372838),(1672,126458401448087),(1675,11806461178467179749408),(1677,1040449725651288166),(1678,127558852731046),(1680,963870386017198219),(1681,72544072581561033482879120),(1683,1085493968396435590),(1684,11585118260682304167978),(1688,121510666264714),(1689,1000285777286429109445917474850),(1690,1035947225669755014),(1692,12617969311018801094687),(1694,8043645194136902647841),(1698,284755528844466903999347687453),(1699,56826413423925238221193362),(1705,127008023134231),(1706,8264857502583775559738),(1707,9150593986187641815192),(1709,8265123232005697019962),(1710,118208171581587),(1712,1116998272919207993),(1714,963870937316548747),(1717,8855121781696299016225),(1718,9187577554024525258919),(1719,1121523315976298665),(1721,136902151200949),(1722,102816082608283),(1723,127005338452103),(1725,36574286124867380379582496),(1728,127558852501670),(1729,9150296712869919252510),(1730,15436316700),(1734,1135039612752502985),(1735,3087360039),(1736,10603585566),(1737,136905372663977),(1738,15436333086),(1741,74962256293718157952106630),(1743,15101149329),(1744,9335174027362191507637),(1745,8597218683922435883142),(1747,34760011924705551143452694),(1748,9150404799260976144438),(1752,1117015867252736089),(1753,986380138286637190),(1755,1008889886528970839),(1757,9150449853955188408377),(1759,15436824666),(1761,1562782060006227994),(1762,34760233285634986286137366),(1765,10551947467966604615705),(1766,1121502422637977753),(1773,128106460790951),(1774,1008925627905581208),(1775,986380138286596230),(1778,100615985537171),(1781,1035947775425069190),(1782,1035945574523044011),(1783,62871484833978003927744538),(1785,9150666051479267508390),(1786,132506252042379),(1788,120407731724422),(1789,616564265231213465769741877280),(1791,824254949747777674),(1793,7505105637502890508614596360028190),(1794,871585958027008451779867836448),(1799,8855419042361449373723),(1801,8892371099299224150191),(1802,1135039612819472525),(1803,9187564043226314096814),(1811,9150566931049000927325),(1812,9150404784419448447030),(1815,1035930730847658123),(1819,968375087236817043),(1820,1040432681274720431),(1822,8265006138415116664865),(1826,11437499272096421175318),(1828,810742502202212376),(1829,98967590600810),(1831,80273610948655),(1832,828762948898177171),(1833,1884207),(1834,1884334),(1837,846816881224440323224990384150),(1838,75264524642109965081100456),(1839,119860459257994),(1840,12482723887),(1841,132506655138007),(1842,1008911880251703329),(1843,12953198638),(1846,66498447197157976588845200),(1848,86445058993852977741291542),(1849,11409866798),(1851,8375691108107611865245),(1853,1035926881885814886),(1854,86871083139119),(1855,16175079495),(1856,11437373169657520111647),(1857,10551803352778528759833),(1861,131956428595296),(1862,16107962464),(1863,710595718614070529746301829142),(1864,5111721883152100232445456947511441),(1868,8486213926217247629345),(1869,11611021358),(1870,9150404801458388541468),(1871,11409891374),(1875,7505115550092362133623752429551632),(1876,12654984380961251581974),(1878,6863017558368784269427),(1879,226503757856800),(1880,123617129618052973334986786),(1881,12765583798204147130397),(1882,284752808613717738307371589654),(1884,170978420654112),(1885,64685206095739516358090918),(1887,1040433780249149575),(1888,981871590654828571),(1889,14698545291),(1890,284752808613717738307371589657),(1891,849264650346164774728439889952),(1892,1121530463808970936),(1893,1121530462734844057),(1897,16175120577),(1898,16107913306),(1900,126453636219014),(1902,132506252435661),(1904,16107405340),(1906,1035947773277888682),(1908,1396207697397170198),(1909,15436791894),(1910,393702715667657787947958591520),(1911,16912449583),(1918,1441187618577784864),(1919,1425511),(1920,1425515),(1921,8006323827735697784864),(1922,16107700288),(1923,131954281111616),(1924,15033311328),(1926,12987052816778924843040),(1928,1884353),(1929,12885426223),(1930,309519770017737215563647942678),(1932,711652309847171095),(1933,127005875322926),(1934,1121530462130839705),(1936,828762946549137542),(1943,1121528813870317752),(1944,8043744286519219970071),(1946,26296534905579585044480031),(1953,8264983604474263158880),(1955,9150449851754554531870),(1960,1080962878159519856),(1962,1135026959979126877),(1965,9150666030035837517881),(1966,102265722585134),(1967,1008911880251736097),(1969,1855551770315939872),(1972,9664061471),(1973,132506386440372),(1974,10200932376),(1976,139101174407321),(1978,10551974491763392094230),(1982,8855301930079440609313),(1985,96718677800160054364004384),(1986,10588994101595125514272),(1989,9298275991627162722397),(1990,9298239962829606887517),(1999,284753715345052498618726211606),(2000,1966127),(2001,16643981425),(2004,132506655056022),(2005,16108011567),(2006,127008090284182),(2008,131956428562528),(2010,12282224787),(2012,131956831944768),(2014,13960044683),(2015,27808651527885493341773846),(2018,16174424110),(2025,1008911880251326497),(2027,15436611648),(2028,864778000343957537),(2029,136904298914000),(2030,1008911879848673313),(2038,8265010635967833505825),(2043,16107651130),(2044,9298280541963484373200),(2045,123709488234649),(2046,842269349062525062),(2047,1040451924875935949),(2048,8855446047466539458593),(2053,1121528813870080169),(2058,963857191877664907),(2061,1040455772025577647),(2063,1121528813870391469),(2064,7932964730244871307328),(2065,284752505349182113926925770781),(2066,284752505349182113926925770778),(2067,1400667868462891030),(2068,15827824379233628250182),(2069,12765664862997775466522),(2070,16174620718),(2071,12618009843414642122777),(2072,7084369463005371957271),(2073,139103322177693),(2074,11437499272096353927190),(2075,1044962122311065646),(2078,986393883255758912),(2080,26297162157928486757777430),(2082,96217871818782),(2084,132506722214096),(2090,4543710409148386094868209466605594),(2091,1396146674501804054),(2092,7932964726946336424000),(2094,114359880827019),(2103,15436283928),(2107,1859771),(2108,7711585785862536986769),(2110,16711606407),(2113,16175079499),(2115,105563720744993),(2116,104577839258251313914986555),(2119,127008761372711),(2123,136347495153691),(2130,9187564043226314039467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x672034c3e511f1 0x1faa05ec031134e 0xe9c05e40c18962 0x3942919020818b) (w 0x2f1c062818d0062 0x85401e40bd817a 0xe422e403d8112 0x2f6201cc9a70062)) (q (w 0xc4412800f0362 0xe45e38d5d000a 0xffc01e400f817a 0x15ac00284d106e6) (w 0x2f421980a31b3e 0x814363400f801e 0xbc2f581b68073 0x3ca044c0310fd6))) (q (q (w 0x3ec2051c45b0c62 0xb5c3f5802f0112 0x39944c08429086a 0x1842044c00f0062) (w 0x10cc05ec0f50b4a 0x22600780310112 0xc407a8ffb1301 0x3a6044856a818b)) (q (w 0x17ac2f98fc504a9 0x3a40178089018a 0xba075c031001e 0x3ac26a80311dfe) (w 0x98401640f3801e 0x22406280f31fa6 0x3c01880eb09aa 0x3ae2f78fd2805b)))) (q (q (q (w 0xc4062802d0105 0xf2016c089001e 0x20e268837300d6 0xb2062c0eb005d) (w 0x136468d40eb8fd6 0xb42c380eb099e 0x3d404180e8805b 0x2240168e651fb2)) (q (w 0x160028031001e 0x3e05b835f02ed 0xb62aa819f1e8d 0x62c09e813b0e8d) (w 0xec4645403192f6 0x1fb2041c00314d2 0x3f4c7ee81af0062 0x1acc018c5571156))) (q (q (w 0x1ba43a34089835a 0x3d540da40b79412 0x1064061838306ce 0xf1c7258df900b2) (w 0x2b243a3818d11a2 0x25dc4bd862f04a2 0x247421189150316 0xc8412b86b30f4e)) (q (w 0x3dc400f8e4a81d3 0x3ae13580bf10f2 0xe7c061849d11a1 0x1d1c653818d134e) (w 0x146c39d89eb12f6 0x3ce04486f311c6 0xf7c2ec870d0ea9 0x233411a804d07de))))) (q (q (q (q (w 0x1fb4093834d1936 0x1e9c0448a070312 0x331c47180db0d66 0x1adc353872d13fa) (w 0x146c3a2873b0e7a 0x3cc66388e31eaa 0x13649180890bea 0x132074c0e910bd)) (q (w 0x3cba026c0e901d6 0x234425c8921062a 0x28dc2588e530fd6 0x31cc49040e9809a) (w 0x234465385950972 0x62c3f587471592 0x217c48a897b12ee 0xc8402684b101d2))) (q (q (w 0x3a6040818c809b 0x134449897b016d 0x2de26d87ea809b 0x18bc4898ed314a1) (w 0x1cec104855c81d7 0x21f4449896d0d72 0x21e407588d10112 0x238c026880d017e)) (q (w 0x1aec2fb8c3081e7 0x46e06b896d011a 0x46c08ec87d1125 0x24b430f891d1246) (w 0xc5432f82091e5e 0x3cc25884b91242 0x203405f88790112 0x238c07588d1009a)))) (q (q (q (w 0x37343f640f39e22 0x2fcc25c812b1242 0x2243358f550e4a 0x203405f887901ae) (w 0x238c079844d009a 0x1fb208dc0eb11a2 0x3d5428c82dd16e2 0x9fc09b8fbf16d2)) (q (w 0x3cc226811b1126 0x234406b808911c6 0x203405f887901d6 0x46e33480f3809a) (w 0xb2478683470071 0x1a8c39d8acb046a 0x1af435c86f113fa 0x35c5c88b690d76))) (q (q (w 0x8b4151403984fe 0xbdc36386eb0696 0x48c15282a68247 0x81425984b70247) (w 0x39141648f0d0aba 0x1ae44fe86a30e76 0x4e613f86bb0d7a 0x112431284b31881)) (q (w 0x78c1258f5c8293 0x1d1403986e70592 0x35c04484b70aba 0x2fc43c80eb11a2) (w 0x56e079804d101a 0x92c00a824700fd 0x1b9c4d582c90abe 0x39520b9c7870f0a)))))) (q (q (q (q (q (w 0x1e9c12e885f1cba 0x1b944d5855f048e 0x48c10182050592 0x5cc0ad85711242) (w 0xe409781330272 0x248c0a48377020e 0x35c449827f0236 0x13440680eb11a2)) (q (w 0x23fc04480bf10f2 0x540f04123906e 0xd2c37381cd0592 0xba417086f70e8a) (w 0x4e40b981231e1a 0x41c01c812f0266 0x46c491814906ee 0x234406b889304fe))) (q (q (w 0x21e4026880d01d6 0x20dc47f8089017e 0x217c70b8e548247 0x248412387a704ba) (w 0x1b944d58f0d0abe 0x20dc09c81231766 0x41c1bb808911fe 0x46c49181490ae2)) (q (w 0x21e406b889304fe 0x2344026880d017e 0x15641a8412381d6 0x399c3d341398836) (w 0xbc41c7842500fa 0x23fc41b84b70812 0x3ac46880d70112 0x13440680bf10f2)))) (q (q (q (w 0xee400b809680fb 0x3ad469c815b8ac2 0x1c9c5b4804501ae 0x9fc5d986e51356) (w 0x2da437286a500fa 0x22447f88371766 0x35c449827f0292 0x13440680bf10f2)) (q (w 0x48c29280eb11a2 0x2e42022c11b1246 0x2fc43c808900fa 0x3ac468804d101a) (w 0x24c14f853080fb 0xb24102824b05ee 0x1bb403e86bd0d46 0xddc47f84b90812))) (q (q (w 0x224c13f8149020e 0x203405f887901ae 0x149407588d1009a 0x11408d89230246) (w 0x41e044835280fb 0xc7c12f86d30c25 0x81412580150126 0x12720a4c6e50592)) (q (w 0x1c9c4d58d3902b6 0x2e4409781330292 0x35c044807d020e 0x13440680eb11a2) (w 0x224c13f88ff106e 0x48c29280bf10f2 0x116022811b1246 0x35c4eb80150591))))) (q (q (q (q (w 0x3cc3388044809b 0x1e02022c0f30cda 0x11403ec61b0fd6 0x1812075c4b10aae) (w 0x1d141cf86e71dd2 0x1e9c211897d1686 0x1e0412f891d04ba 0x224338889304fe)) (q (w 0x1f2c46880cb01d6 0x19b405f8879008a 0x119c6128cf881e7 0x1fe43a38fff07c2) (w 0x15c403989151742 0x3ce12f80f30cda 0x3ac33680530f01 0x1143e580f31242))) (q (q (w 0x2eba029c0bf10f2 0x3ae67884191a42 0x3ac4068c970239 0x1b044f5902f073e) (w 0x146c0f987450e76 0x2fc43c80890cea 0x14c47180450f96 0x3ae468825f14a2)) (q (w 0x107c6e28a310139 0x199c436827f0e4a 0x3ac491866b1126 0x23fc12f891d14a2) (w 0x32c02988e30112 0x21e402287cb11a2 0x124467840eb817e 0x2b9c1de84870916)))) (q (q (q (w 0x97c48a87eb075a 0x1e02079c0eb00a6 0x224c46683db15ce 0x1cb46e5880d029a) (w 0x15743a2873b0d82 0x22407987ed0a32 0x1143e580bf10f2 0x14e075805311c6)) (q (w 0x155c02984b100f9 0xebc3a34053808a 0x1cc25584ad08ce 0x385c44f8f6a80fb) (w 0x14c049885f1ca6 0x1d442bc40eb817e 0x11ec10582ed01e7 0x2a3c32883c107e2))) (q (q (w 0x1db408685610aba 0x131c17586ad0e76 0x41c4eb9056820f 0x14c049808911fe) (w 0x1f2c075892105d6 0x41e05f8879008a 0x62409e8bd30e8d 0x31c468880d1aba)) (q (w 0x1fb408380c30196 0x1143e580bf10f2 0x2d4c4c98d56820f 0x24c2ab8e531f5a) (w 0x234406180eb00a6 0x21e402287cb0196 0x19b4471410d817e 0x47608385190237))))))) (q (q (q (q (q (q (w 0x167c468839f00c1 0x19440f185a31a3a 0x1b9c4f58945058e 0x394c3a2873b0e7e) (w 0x14c049811d0aba 0x248408684c705d6 0x21e402287cb01d6 0x234208ec089017e)) (q (w 0x1b9c2ef82c7211e 0xa8472987450e76 0xbac02980930aba 0x3ac490810d098e) (w 0x2fc43c80450f96 0x11608e85710112 0x238c029c6691245 0x41c02285190a52))) (q (q (w 0x275c37d862c808b 0x22432382bf1c8a 0x162c2d44107808a 0x19ac44982c3040e) (w 0xfc449182ed0ea2 0x188c2b08621077e 0x25144d5864f0ca2 0x1bec37f870113ae)) (q (w 0x22ac04485f911fe 0x191c15f862d008a 0x236a086c0450112 0x1f9445088eb1906) (w 0x48e1128092823b 0x16ba0a4ca5d11d1 0x14145cc415b8686 0x3aa452e41739142)))) (q (q (q (w 0x460088b9082ef 0x1ffa0c4c9ad0a35 0x3b045cc417382e6 0x45c43787fb10ce) (w 0x2cea0b9c173017e 0x30245ad41918b46 0x145c22686210122 0x146c39d875b13d6)) (q (w 0x27940ac849a834b 0x226a0acc9450d46 0xdfa0d7c8891e2a 0x219c441870305ca) (w 0x32452e8f9f0e52 0xb9475c8e448363 0x6c4450886f1112 0x3ac47840c98192))) (q (q (w 0x33dc205806c81d7 0x78436a41b183ea 0x4ac5f941b383d2 0x27940ac8148836b) (w 0x3e8a0a4c9e51cb6 0x2fca0f4cb8d0972 0x113409b890b013a 0x2f8c25c84b701ae)) (q (w 0x23920f9c4bf13f2 0x1c0c63d420783b2 0x82e06b90348413 0x3e7a106c0370e55) (w 0x25bc449421381ae 0x85647188791156 0x23ac440896d1135 0x8962dd856c843f))))) (q (q (q (q (w 0x2fbc24b81170fb5 0x34054422d8686 0x35c17381d68153 0x145c3f0896c83af) (w 0xee400e8096847f 0x127469c82c70ac2 0x149409989d71356 0xdd437d87011d8e)) (q (w 0xb9c1a18f831892 0x24a42f48922803b 0x7625c801c849f 0x125a129c39f153d) (w 0xd0c56542558682 0x996458887f125e 0xeda14fc343092d 0x7d471c8ead1ca2))) (q (q (w 0x1e5c2fe87ba8547 0x3060608406854b 0x1db415182dd0ca1 0x2d6c3ee89eb0932) (w 0x168c203877f16da 0x3434625839f17d6 0x3c040fa901b0e6e 0x15c444c88931116)) (q (w 0x5862c881608547 0x384a153c3ad2036 0xe7c4dd42ed8ae2 0x145403d81611406) (w 0x3e7c5ae80cf01aa 0x3c0449088370972 0x1134176809314c2 0xa8c09b82a7080e)))) (q (q (q (w 0x17f473e407b8ae2 0x101c09b8b990f96 0x3c041c288931242 0x60c03d82ed0126) (w 0xa8e2e98e7080f7 0x31c21382d70f75 0xeb42588a9f144a 0xa9e43388990fd6)) (q (w 0x1dfc0ac86ff06fd 0xbde20380d71132 0x32435e82a30f75 0x10c42ad84b102b2) (w 0xa9c20380d705ee 0x220c44c88671b76 0x96a064c57100f6 0x24844b7827f01ae))) (q (q (w 0x4dc47b88b110fe 0xb9c82a425b889a 0xa8e4fc84b904fe 0x34ca153cdef082d) (w 0x7841be85c7067e 0x1e543a280750e06 0xa9c20d84351606 0x21cc40d80cf01aa)) (q (w 0xa8c1098f9f10e2 0xbde22681370306 0x228c18fc4b90425 0x96e12d82f710d2) (w 0x156c25882130505 0x10fc203825b0862 0x1ee339807b0192 0x32612485c10125)))))) (q (q (q (q (q (w 0xaca124c8ab1246 0x1bd4352893f12da 0x96e09b887f04ca 0x21e447884b91695) (w 0x1ec33342659242 0xd1e3418a3885ef 0xd1c04985910a4d 0x1dfc28d4351875a)) (q (w 0x363459343619116 0x250c3a2836106cf 0x226c0fa821905ba 0x220c44983511e02) (w 0x2b1a1a8c07b05ee 0x116c5a980c3129a 0x289420d843509fe 0x1fac25881370306))) (q (q (w 0xeb41a38093070a 0x301a1b4c35100f6 0x10841c482ff0396 0x157458185130a2a) (w 0x39c47c864f0ca2 0x1ddc1b3890f125e 0x17044a187af0e8a 0x7d410c822305ba)) (q (w 0x17d42c3824504c2 0x3c0412441cb880e 0xbdc1a883690396 0x325428d41cb80f6) (w 0xff45eb42ff8962 0x222c2188765162a 0x226444d8dbb05fe 0x23e217fc4b11106)))) (q (q (q (w 0x2d4c061894d126e 0x13fc16b845b1ac2 0x12c4512841b084e 0xd461c281370fd6) (w 0x111c20d8d530dc5 0x228c1ea8a250a2e 0x22cc09b87eb0962 0xa540c88c9686d3)) (q (w 0x135458a85411ac2 0x22c41b485570862 0x12c417f835110d2 0x1ec3f583ad0d62) (w 0xd820c8c1cb05ee 0x3f41ba42ff992a 0x205c3dd43518a12 0x2dfc1cf83510ba6))) (q (q (w 0x219c6dd80d705fe 0xbdc44188991136 0x220217fc1cb080e 0x243c07388f903ae) (w 0x3e44b640e7925e 0x75e09b887f07ae 0x145c28d828f0e79 0xd8609b89f910e2)) (q (w 0xd8417380d7126d 0x994073834303ae 0x75e09b8417073e 0x22cc458823f1145) (w 0x1f4a0ebc1d710d2 0x35c60883510ba6 0x87c44086b905ce 0x173c602421f925e))))) (q (q (q (q (w 0x1f6c28f83330b86 0x8fe1a18879022e 0x321414785a51c4d 0x1aec49b8a9705ce) (w 0xd0c11f896d01ae 0x18210fc137043e 0x174c3de823f92e6 0x27f44f285c90fbe)) (q (w 0x1aec35e86f1143e 0x22cc45888ab12da 0xbdc0eb821f10d2 0x64417f81cb080e) (w 0xd8443c41d780f6 0x24dc04689fe843f 0x39c1a1821f01ae 0x12e44a640e7826e))) (q (q (w 0x21a445888a301ae 0x75c20d843101ce 0x64420382ff026e 0x1ee0e582f700f6) (w 0x1ec1768f0111c5 0x251c32540e78cce 0x188430185a318f6 0x72e10487868323)) (q (w 0xd0c0c885d10cf6 0xeb41a341918c42 0x33c22b801a83af 0xbc412387050e3a) (w 0x3c3420e84210a42 0x20ac46d8be31606 0x101c1b388e911ba 0x1d1437d86b903ae)))) (q (q (q (w 0xb744a1837b0e52 0x9840fa82190f3e 0x222447583430b0e 0x39c4718f010ce6) (w 0xfd200dc07b1142 0x1fac6868c9f0962 0x101c75c8bb281cf 0x23a4173857101ce)) (q (w 0x6c437827f1142 0x199c10fc07b1112 0x2dfc3b888da848f 0x9963f583ad0962) (w 0x2dfc38f839f08e9 0x4bc00a88db071e 0x3cc45c88e81003a 0x27ac4d58265080e))) (q (q (w 0x1bec38086b913ae 0x87c12388eb1f06 0x23a400d886f05ce 0x20ac46e88891142) (w 0x984530401b80f6 0x1ee2e981fc803b 0x87e21a85fd03f9 0x193410f81a30039)) (q (w 0x7600d8183000a 0xc4123c2611e01 0x193410f801d1146 0x6e0c1801b000a) (w 0x1dfa00ec07509f1 0xc0a018c4b10fd6 0x6c7fb421f8ae2 0xbb610f885e84cb)))))))) (q (q (q (q (q (q (q (w 0x12c425c87eb080d 0x24a17bc5f905e3 0xbb210fc5ed043e 0x3d6c19342ff8036) (w 0xc9e17f801b10f6 0x22646dd85f91115 0x6f449f43478062 0x1a6423c87630d82)) (q (w 0xacc5b5435184fe 0xcf41a882e316d2 0x4dc2c381c1067e 0x28c40f942b384fe) (w 0x101c2268213045e 0x7ce43f827f11ee 0x330a117cfa3064d 0x1d406785150e5a))) (q (q (w 0x3e7c048873b00ee 0x1fac20389f91606 0x155440d82830846 0x4dc2c382e713fe) (w 0x3042fc4351868e 0x1e543d081d90183 0x35c2a9887086c3 0x30c25084070546)) (q (w 0x1c0435c89ab127e 0xd441b0837f0df6 0xd461a381370306 0x19043ed80b9023d) (w 0x3e7c1538aaf0186 0x18bc20389f9089a 0xb9c64289ff0506 0x2ff21b0c13705ba)))) (q (q (q (w 0x1fac25082830186 0x84c2fc887086cf 0xd841b384070546 0xd1c09b822f06a2) (w 0xbfc0c183270bd2 0x76417380c0845f 0x23a447288db10de 0x30617f801b045e)) (q (w 0x210c48585e90565 0x2daa117c87f1132 0x17fc6b082a3868a 0x9fc33a822f0f5a) (w 0x226443f825b026e 0x96e1738ad4845f 0x9fc1514347845e 0xa8e3f5828309aa))) (q (q (w 0x10c815851d1405 0x1bec37e80cf0e5a 0x1fdc1ba807700ea 0x45c3ca87db0682) (w 0x101c81281371036 0x17b42f483470546 0x17fc4404077826e 0xa9c2f0822d1b52)) (q (w 0x2614203839f089a 0x4dc03b8433070a 0x6c193822f04ca 0x6c76a80c105fe) (w 0x23cc0c1800680ef 0x1dc003c01b0346 0x60c10f84688183 0x1dc060819b0036))))) (q (q (q (q (w 0x391453d8ea6843f 0x5b407a802d050e 0xb601a827f000a 0x105c25883a50449) (w 0x4dc0168433054e 0xd406b870b054a 0x5b40c1844d043e 0x140cd8195033e)) (q (w 0x1f0a016c0c100ee 0x3040168d3d0bfa 0xb60c180770336 0x2da435d86490511) (w 0x1de203821312da 0xb600d802d1e09 0x1faa060c1b10125 0x199c127419f8bce))) (q (q (w 0xb400d82650192 0x3ea064c01b1daa 0x128431783f90012 0x1a8420440838106) (w 0x21c44fc85f8843f 0xeb40418a58844b 0x8b60c180838fd6 0x8b42038b8d037d)) (q (w 0x324016801b11e6 0x32120dfc265026e 0x17e4784422d8c5e 0x8b63f584b1045a) (w 0x894117c1d91e11 0x3e8c116840704b6 0x6fe064801b037e 0xe1420384cb0155)))) (q (q (q (w 0x4dc064802d0036 0x25b2016c1bf04ca 0x101c12d8ad50992 0x6fc0168fa3070a) (w 0x3b54064801b04ca 0xb600d8f050036 0x18c80a8ad70569 0x28e40d8873100ae)) (q (w 0xb2055c1f51546 0x60c05e4007800e 0xf402a83e6817b 0x17f40118415074a) (w 0x2f42198a69130a 0xb40c19087000e 0x1092003c01b1e0a 0xa5c1d4401b819a))) (q (q (w 0x268c62488808047 0x35c3ba402d8972 0x56205ec8f9007b 0xf43fa40c981ae) (w 0x1f7a01ec7db1d3a 0x13d4299899d174e 0x1da432641b18aae 0x406c04941bf8306)) (q (w 0x23fc41b8022844b 0x343407881c28047 0x1d82078c85b00e6 0xb9c073422d80e6) (w 0x11c212dc7eb0506 0x1ddc21087030b8e 0x192c5d685af1af6 0x226c2bf862105ba)))))) (q (q (q (q (q (w 0x7d433487970b46 0x208478082610e6e 0x226444588930062 0x216c039888d103e) (w 0x1d8478042658ae2 0x3c82144c0731242 0x3ca14bc1f50afe 0x2c0c32583bf073a)) (q (w 0x82425c87450eee 0x248c1a186211346 0xa5c0498f010cd2 0x216c03982dd05e6) (w 0x15c407884070972 0x8b4780805281e7 0x12e413280f302b6 0xa242b880f1080e))) (q (q (w 0x243c16e815a80a7 0x23fc7808669052e 0x216c03984b900a6 0x15c4078840704ca) (w 0x1d8453040538512 0x217a029c07300a6 0x15c402980f38606 0x35843ba892e80a7)) (q (w 0x11dc06180df0cd2 0x1cc68683b30386 0x2e1410540df90fe 0x4cc4eb804d03c2) (w 0x9fc1be81c10df6 0xfcc2ea821e845b 0x1e1c3a2855f0cfe 0x704097822c843f)))) (q (q (q (w 0xd0c43f884305c6 0x19a44978775125e 0x3c0406f840701ae 0x2264490887f0be2) (w 0x1c02985710b0e 0xb5c4578a9e81bf 0x9967ff87eb075a 0xa2632789430eed)) (q (w 0x36ec334889b0c42 0x37c00380530062 0x7840098f74852f 0x87411086b9039a) (w 0x4a41be8aa70df6 0x21e406b81068027 0x4e4581410791e2 0x35c064873f1e1a))) (q (q (w 0x7863348006839b 0x2eb439f83bb00e1 0x64420d8b031686 0x1c625c86210bea) (w 0x2c403880c3023d 0xa0c0398587103a 0x14f43ed8343005a 0x3c0475f84b91102)) (q (w 0x32144ff82e710f2 0x96c203807305ba 0x37c0038053052e 0x2202016c1e10ae2) (w 0x1c625c815b039a 0xb403880bd10e1 0xa5c12d840703c2 0x1c029857101be))))) (q (q (q (q (w 0x1c62f4820c805b 0x3afc2ba82e7020e 0x8447fb885f080e 0x15c4029802d15aa) (w 0x2602016c00700e6 0x2f67e98053848e 0x68c745802d0306 0xb60c1802d1fa6)) (q (w 0x37e45585f10229 0x39c23b90591ac1 0x41e43488b100e6 0x3c341a48eb107d9) (w 0xee4378873b1596 0x2d2c4a686bb0d72 0x12e409490231eea 0x1341f4411581ae))) (q (q (w 0x9fc2ae80390e76 0xe4288817a8073 0x12e419d834b0d32 0xbac17082e9028a) (w 0x229408a87df0162 0xefc22740399046 0x34e424e8133002e 0x14943258b911606)) (q (w 0x1dbc35d873d0e46 0x12e413f8cd11346 0x3582026c62101ae 0x1f3c43488b10072) (w 0x19a44598621009a 0x209408384070972 0x21a413f8f011d7e 0x1c039857101be)))) (q (q (q (w 0x22c444188a51046 0x14c01688a31156 0x3c1c01688ab0306 0x1a016c02d1156) (w 0x4a016c02d0cda 0x1ecc13e827905c6 0x4e06b8341014a 0xe645585f10445)) (q (w 0x1360df8d8d0b01 0x3aea029cb9d0fd9 0x36342b880f103ea 0xb4218800703c2) (w 0x248c17a815a8163 0x17c47b688931242 0x2c40498edd0806 0x36342c08ad90962))) (q (q (w 0xe4016800703c2 0x134079403985da 0xb42b880390cd2 0xe6003866d000e) (w 0x1af43dd86af0021 0x32406b85d30eee 0x101c07e83550c9e 0x226c13285af0c42)) (q (w 0x13d440f88991b76 0xa0c25884310ae2 0x7846c6858115b2 0x4601c802d000e) (w 0x2c66b083451585 0xf41cf81291695 0x13541f08407081e 0x10c407e80b10806))))))) (q (q (q (q (q (q (w 0xa0c008827f0962 0x7846c6858115b2 0xf601c802d000e 0x275c4978c110fa5) (w 0x35841a282c50eea 0x4413f803d0ba6 0x36342c08ad90506 0xe40f0802d000e)) (q (w 0x4401c8ad48023 0x2c60088ff6807b 0x3267ad82e71f45 0x2c40648775049d) (w 0x844203803d01ae 0x78401c85710022 0x3b82008c0070cda 0x3f41ba8ff70252))) (q (q (w 0x35841298eb4807b 0x15c456c85d30962 0x2e9c3ef8f0701ae 0x41c20380d70362) (w 0x17c40498ebf104a 0x15c413f81e11166 0x220c0038073005a 0x4443488ab1162)) (q (w 0x46003866d0072 0x275c1a186fb06f1 0x3247fb8e45049e 0xd4002816d01ae) (w 0x44334804d0072 0x1347828007005a 0x4401680070cd2 0x16945f480f48023)))) (q (q (q (w 0x1c008866c805b 0x238c84488f0800f 0xe60038cbe8023 0x17a026c0070d0d) (w 0x1c026805f885e 0x2c600388311966 0x1e9c08684c50039 0x105420d84351752)) (q (w 0x23fc13f82e716d6 0x11a00ec137106e 0x1bbc4c5832b03ca 0x2e40bf404793ae) (w 0xf9c0fd805500b2 0x2e61d1854b0932 0xcec23787cb003a 0x1bfa00ec137092e))) (q (q (w 0xac2e385a7078a 0x33404e8699098a 0xe7c5d4898300ea 0x105420c841b086a) (w 0x1f2447d88330172 0x11bc18f801d0bde 0xcec13f82e716d6 0xd046c2833f067a)) (q (w 0x766df8137092e 0x1bec06685c70d31 0x20dc48980470092 0xcfc19e827f11fe) (w 0x171a015c137092e 0x33437786990df6 0xf7447d88330656 0x7401585ef0b9e))))) (q (q (q (q (w 0x2dac203833d067e 0x394c09b831f092e 0x1c02682e71b7e 0x20c401c80b104fe) (w 0x116200ec669000e 0x24a015c9d70dde 0x7448a4047872a 0x12c460e401d800e)) (q (w 0x1c00e88868093 0x1d62748092803b 0xf0c0698cd10045 0x29d437e8133025e) (w 0xa7c0be815b0eea 0x32cc13f82e71f06 0xd0c026862100be 0x20c40038cbf003a))) (q (q (w 0x19a46df401d800e 0x41bc6098b31026e 0x42c2618403080e 0x32fc177843115b2) (w 0x221c026801d000e 0x8e0038915000e 0x1bda04eca9d0321 0x10c404e85110396)) (q (w 0x1c0268cbf0686 0x1c48a8023003a 0x24a00ec0071fae 0xf6c6cf402399ea) (w 0x10c40b283a0809b 0x221c00e86668163 0x30c02440b9800e 0x1bec49b81890e5a)))) (q (q (q (w 0x17c6598f8305ce 0x36fc41881370a2e 0xe405c80070d0e 0x17c6248cb28093) (w 0x1a1c6df88310a2e 0xd0c0038049080e 0xcca01cc0390172 0x2c401c4049a106)) (q (w 0x245400380b90cea 0x7600e866d000e 0x145c0468ba51669 0x1c00e8fd68073) (w 0x17cc7e28752803b 0x1c0c1802f1302 0x3a62017c01d0346 0x17e0c1866f0bfa))) (q (q (w 0x23607a82610f99 0x2e60c185fd0c99 0x17cc049808d0716 0x60c017805f0bd6) (w 0xbe00e819b000e 0x3ee42f98fc50c99 0x1c00e802f1152 0x364c142401d8306)) (q (w 0x18cc187865c805f 0x23631b81fa80bf 0x61a066c2fd1c6d 0x2c12069c55f0186) (w 0xc1c22540df89ae 0x3ce141806e81e3 0x6ca083c5e9106d 0x24a08ac2050376)))))) (q (q (q (q (q (w 0x454164411f8f3a 0x45613f8e45025e 0x5ee09485290dc5 0x4420bec3ff02fd) (w 0x133468d41878962 0x2ec20c8c5870fd6 0x97c01b419b8c62 0x3c042f48ebf19f6)) (q (w 0x10ea0d8c073008a 0xa0c56a8aa91b1a 0x29820d9c0bf10e2 0x10c402941bf8f3a) (w 0xe42029c85f1e02 0xe7c20b842b0862 0x82c3728727093a 0x2d340298aa303c6))) (q (q (w 0x15c40d980d700e6 0xa6c24e4053837e 0x1af435189e50416 0x101c0d980d700a6) (w 0x6c40df81870362 0xa047fb40538cda 0x9ea029c0531126 0x14c3f58571191e)) (q (w 0x26ac2a940538cda 0x4cc08a807f0dca 0x409c164407f825e 0x2b5200ac015002e) (w 0xc7c4934017817e 0x1fc5c8411591ca 0x84c00a882b06a6 0x7ca00ac27f01ae)))) (q (q (q (w 0x17b400a8be30972 0x101c00b81150bd2 0x84200ac557017e 0x14c2c380150ae2) (w 0x3e144b640159fee 0x155c76a824f03d2 0x14c20380170cce 0x60c05f8083002a)) (q (w 0x567fb855700a6 0x5412f8f010089 0xa0c4d28870802b 0x17f402e4017817e) (w 0x9fc09b822b1eda 0x2984449892111c6 0x5c0c18f010126 0x5e00a805310be))) (q (q (w 0x15ea02ec43100f5 0x9e474783ef05d2 0xd3464d8b35046a 0x20dc4918d09174e) (w 0x1aec4fe86f1026e 0x17406b896d0fda 0x238c4908893080e 0x1ec1d6816080f7)) (q (w 0x24c2f68a610cce 0x3c0400b887910be 0x5e05f8053002a 0x11343dc8bef1401) (w 0x45c20381730fb6 0x21fc438886f0fd6 0x2fc1bb828310ce 0x84413f807680f7))))) (q (q (q (q (w 0x15c47fb8575026e 0x14c00a807b1daa 0x1de00b825f0306 0x305203dc015037d) (w 0x122c1cf8e6d1cee 0x95c0ae85631696 0x94412e81fd0962 0x2b542d2875f163a)) (q (w 0x1fe00b8407017e 0x2cd4026c04d0f4d 0x3b843e3851f0b92 0x1bc476a82450306) (w 0x1aec041c9fd143e 0x4dc4b6807f022b 0x1ec06b8ed5049e 0x2b5400b8667080e))) (q (q (w 0x1ee03b80bf00a6 0xd1411b81151d05 0x93c08984d51dc2 0x199c03d87eb0f3a) (w 0x14c00a8ad5002e 0x97c7fb8077017e 0x3afc0384015802e 0x1cc00a885f01d6)) (q (w 0x1c641a28ba6802f 0x9fc08c85811dc2 0x19a47fb8ad5049e 0x5405f801714a6) (w 0x1e4c0f182d8802f 0x9443518f510592 0x325c12186bd05ba 0x9fc14e87cd018e)))) (q (q (q (w 0x19cc09b8d6f0bd2 0x15c40758ff715aa 0x2fc00b885f1daa 0x19142d04053802a) (w 0xb74128839f0f26 0x84c5b485e10962 0x9fc6b78137089a 0x3b542b88ad50ce6)) (q (w 0x101c42f8017017e 0x3fdc00a80531052 0x15c412f8e16802f 0x5e00a8017017e) (w 0x20a029c0390f39 0x25b435d80530232 0x19b476a81830d02 0x93c05f8ad51fee))) (q (q (w 0x5c00a885f0cce 0x14c253840680a7 0x290c7254053802a 0x284c78080eb04d6) (w 0x14c00b825f0b56 0x12142b44015802a 0x2a200bc1110b02 0x95c12e825106de)) (q (w 0x217c00a80538306 0x2fa421986be80e3 0x3c040448a6080ef 0x1fe12f801500f7) (w 0x1c2044c08911e1 0x664724407180fe 0x1fe12883650352 0x7f418e85630809))))))))) (q (q (q (q (q (q (q (q (w 0x95c03f83830232 0x1dc1cc85a50ebe 0x1c442f8015000a 0x16ec7808be680ff) (w 0xb442b485ad04de 0x54038807f0862 0x23c200ac07f04be 0x5448a4045808a)) (q (w 0x1fe0f1877280e3 0x1762a2811300b9 0x5603880151da5 0x62c4bb808f1591) (w 0x62c772805700e3 0x1c4780804480af 0x11414089f2811f 0x1cc04780a9802a))) (q (q (w 0x44e25c81a481d7 0x14c45738f710201 0x62c02c8057031a 0x23c78080030012) (w 0x2a407580bf008a 0x25ec5e3872a80b3 0x25ec50387168203 0x1cf41a6828e822b)) (q (w 0x157c76a8ff71dc2 0x298c093825f0836 0x2f1c0c582011616 0x6fc022808f1e02) (w 0x16605480eb00b2 0x27ca047c25f18d5 0x3afc3954015802a 0x44427180168153)))) (q (q (q (w 0x15942da8b32802f 0x3ae218895b0d1a 0x24a088c1c91b35 0x7dc049412f83d6) (w 0x60e122827082e7 0x24a0c3c2290125 0x7b4049419983ea 0x6a61268092834b)) (q (w 0x24a0d8c2510125 0x1d6404941b3844e 0x7266678092837f 0x24a0e5ccff0125) (w 0x33bc04941cd99f6 0x7961228d0083c3 0x24a0f5cd750125 0x368c04941ed9bfe))) (q (q (w 0x7d61228e1683e7 0x24a0fbcfed0125 0x2ad404942059ade 0x8862e68092841b) (w 0x24a113cd770125 0x13ac049422998a6 0x8d66b280928457 0x24a11bc6cf0125)) (q (w 0x411404942439c72 0x93681e8092848f 0x24a128c69b0125 0x91436242539786) (w 0x976772809284af 0x24a12fce2f0125 0x8640494085810a 0x9867fe80928433))))) (q (q (q (q (w 0x24a037c06f0125 0x2e4c04942659742 0x9c6852809284d7 0x24a0a6c14d0125) (w 0x1f6404942799592 0x9f63f1809284f7 0x24a140c6950125 0x42404942018402)) (q (w 0x1b603680928213 0x24a0ffc1ff0125 0x91403d425984b2 0x3c6078809280f7) (w 0x24a0b0c24502c1 0x2a4049407180e2 0x91675f80928153 0x24a029c0530125))) (q (q (w 0x75c049405780ae 0x3ce079809283af 0x24a055c0ab0125 0x20c049402b8056) (w 0x24e002816c8107 0x15e02b807300e1 0x16408f8e670359 0x16c4046865e82db)) (q (w 0x16403d816c811b 0x1845f0877280b3 0x62c100807080c3 0xa1c5e3886082db) (w 0x19a451980710b12 0x80602c80151f42 0x78c76a839f1181 0x329c00c82858186)))) (q (q (q (w 0x8440c6827902a6 0x3e842b8818b00e2 0x24547fb80bf04fe 0x18d430e4153802a) (w 0x694322859702ba 0x6c429a8ca71616 0x25dc074807104f2 0x245402c8fa10316)) (q (w 0x54c00b867282bb 0x16400a820102ba 0x5417c8058802b 0x23c05f8ad5002b) (w 0xaa00ac0bf002a 0x125a00bce4508aa 0x1fd451f80a708aa 0x298c781402b85ce))) (q (q (w 0x4ec0a789af147e 0x3bc5e9818f039a 0x23e819908680b3 0x25ec18980db1049) (w 0x15f42bb860a81df 0x3d459b8fd8829f 0x23e04784e7079e 0x19c4bd89c50315)) (q (w 0xb2033c0151c7a 0xb940c441538a7e 0x127a0aec2910f9a 0x1cec4f5872d18a2) (w 0x228c42a88a0834b 0x25b44df88ca8403 0x1ffc06b8200852f 0x1bec3be836c8403)))))) (q (q (q (q (q (w 0xa6e37a86ef1356 0x12c42418a850e49 0x12ec392429f8032 0x1f7c0d087bd2062) (w 0xb9406587748547 0xa9e354837a854b 0x1ffa15ac0d7174d 0x81c474424d849a)) (q (w 0xb666908d02840f 0x702103c20711b5 0xbc43f981750682 0x2abc0ec87f285c3) (w 0x81c22682e10556 0x9520ecc2bf0032 0x76447b87e701a2 0x3be5e380ee81a3))) (q (q (w 0x2f1c4bd8a071385 0x81e4f082c683b3 0x198a12acefd08f1 0x1592046c483011a) (w 0x19c01942ab85aa 0x19e2418f1c8067 0x1b32163c5171921 0x120c797884b061e)) (q (w 0xce00a803285ab 0x540a9c153210d 0x1f2c0d387ec85c3 0xbae00a8f0485d3) (w 0xb62176c3db1281 0x1cc06882f38342 0x3fdc11789770152 0x5400389f30aea)))) (q (q (q (w 0x24542b882110032 0x2d9476a40d1857e 0x32c0e881771dc2 0x6417387cb09be) (w 0xb6477042f5857e 0x1f343f880a903a2 0xa1c17a85e9007e 0x8444f9801901a2)) (q (w 0xafc00a80070aea 0x3fdc17589150ae2 0x15c441e8190800f 0x1d7437d8254807f) (w 0x1b844eb833d067e 0x34613f8bb3054e 0xacc20982ed0f4d 0x19d43348ed5089a))) (q (q (w 0x6434089f30c8e 0xbac7fb8007007e 0x20dc47f82bf122a 0x2343e541918bd2) (w 0x34416e819105ca 0x161c2f488ff106e 0xfc00c86470cea 0x24541758ff7000e)) (q (w 0xa42046c9f3057e 0x3b547078213053a 0x644f9808d0cd2 0x24547fb8007007e) (w 0x4b4221408d857e 0x3b84008834101a3 0xb9406581768023 0x440d087cb0c36))))) (q (q (q (q (w 0x4615f8019089a 0x3b844b880d11d65 0xbcc068cff7002a 0x17a447989770152) (w 0x178c334844d0022 0x1c01f8019011a 0xafc48a82eb1fee 0x3a32003c0070cb6)) (q (w 0x27cc00e81a3011e 0xa146534011802a 0x1c40c6827900e6 0x3fdc13f80110316) (w 0x1e17580070126 0x17a43a3808b0459 0xd0c15382e3020e 0xdc054401184fe))) (q (q (w 0x16943e5408b80e6 0x1cc008808a811b 0xfc00c82971daa 0xafc4f9801d04ca) (w 0x93c48a85870ae2 0x3c147fb827f000e 0x17dc4da4011802a 0x3b84047c5291382)) (q (w 0x17a447887cb0342 0x342054ceed05ca 0x22c0d08ed5089a 0xb9405488f30f9a) (w 0x3bb4064803f0032 0x3c14003824f0022 0xafc48a8ff7002a 0x20e4246808a807f)))) (q (q (q (w 0x324172803f0ce6 0x3c140088eed05ba 0xafc00a824f1fee 0x6da008c007122a) (w 0x23cc8008f7d0342 0xfe78280890bd2 0xfc4f981530039 0x286413c40a9802a)) (q (w 0x2a40c5818d024e 0x3fdc782834304fe 0x540038011049e 0xe1c44440079f42) (w 0x30c56d82788023 0x41e003866681a3 0x2220c8c3fd0cc1 0x25dc08041a38bd2))) (q (q (w 0x3e8c17b8f088203 0x19b40c48ed4836f 0x24a4479892705e2 0xafc17580c9036e) (w 0x540838ff7000e 0x3440c541b7922a 0x5401f40d1831a 0x2ed20dbcfa1036e)) (q (w 0x18c429b84e108be 0x41c12741d18d56 0x85435c8f62845b 0x19b42f482bf002a) (w 0x245411684a70032 0x1c7fb81b705d6 0xbcc0384215857e 0x854406808f1dc2))))))) (q (q (q (q (q (q (w 0x3fdc15f85e9094e 0x8b448a82eb036e 0x7441f08d22811f 0x3b843a7817314d2) (w 0xdc03980130e56 0x6448e89031076 0x3e2009c2bf016e 0x3b54707896d0a2e)) (q (w 0xafc05b80190026 0xd0c48a81b7000e 0x24741758ff7045a 0x22c2444013811e) (w 0x245417580130f9a 0x31ea009c08f045a 0x3e34096828f0dfa 0x57205bc3430fde))) (q (q (w 0x22c76a80b70342 0x2474009880f094e 0x41c7fb822d011e 0x3a3448a82eb036e) (w 0x3e8401f40139f42 0x1c2009c0150026 0x275c068408b978e 0x93c2ba8f830df6)) (q (w 0x5400e80c913e6 0x41c1758ff7057e 0x20c2c086de811f 0x2d3416e86bb0336) (w 0x139c2d28ee1007a 0x2454529824f002a 0x24dc3368ed4807b 0x93c2f487cb05ca)))) (q (q (q (w 0x1f3433684888107 0x1a0401e824f0106 0xafc48a88290032 0xbac083808f13e6) (w 0xf60038ff70026 0x1b441a85930c39 0x6346fd80e90d16 0x19b408784e71072)) (q (w 0x10c02684fa8107 0xba437d86fd0e5a 0x1bf40d34043825a 0x10c2f4828f0f9a) (w 0x3b84096851f0106 0x19b404583431daa 0x3fdc01e8915049e 0x23c003810705d6))) (q (q (w 0x2a4003cfa10026 0x1e9c0d587ec807b 0x17a40458071194a 0xbac01e80070026) (w 0x1ea408084b48087 0x3294038404d9ad6 0x4c1758043009a 0x1e7d0803d000e)) (q (w 0x62009c279031d 0x3bc31787df1a8a 0x648188176807b 0x228401e8d6101ce) (w 0xafc7eb82f1049a 0x743ff88b11106 0x396a01ec571002a 0x946fc82c913c2))))) (q (q (q (q (w 0x12e4061827903c6 0x14049818d0316 0x22c4441827f007a 0x54451801d0ffe) (w 0xe7c5a4403d8cce 0x39c21884170032 0xa1c6b087bd1fae 0x220c00382bf0ae2)) (q (w 0x199c01e80151162 0xf600a88ab0be2 0x1cc66382450399 0x2db44ac88488087) (w 0x10c4448d5b089a 0x68431787dd0032 0x136019888b057e 0x3d72041c26b0941))) (q (q (w 0x1cc6ad408b8cee 0x1cfc045855d05e6 0x20c00c80cb02b2 0x32fc018804d0f76) (w 0xf415f888b0066 0x743fe88990ae2 0x23e00382d1002a 0x27ac4d58b951781)) (q (w 0x19a41bf86fb0e02 0xbc400c8fc51302 0x3d1c4098d9504b6 0x5400e82bf100e) (w 0x23c2b88007007a 0x9fc4eb80168127 0xb9c757801785ce 0x23c01e86870153)))) (q (q (q (w 0x2a401e40b78126 0x28a2054c093011e 0x23a40ba83411b86 0x68402187f316fa) (w 0x22c17987f28193 0x35843e880cb014e 0x2a404180190192 0xf415f8015016e)) (q (w 0x24c047827f0ae2 0x2f1c7e284408117 0x9e4012808f8386 0x22c0c6818b0142) (w 0x9600380150126 0x199c01282d1000d 0x24433488e2804b 0x15c4086825b0032))) (q (q (w 0x2a5c3338837057e 0x224c49082f11242 0x394c2f885f314be 0x1ec012803d002a) (w 0x9600382d1004a 0x3b2201ecbc70229 0x78c31c82c305ba 0x15c4102859b0d9a)) (q (w 0x1f2a045c5ab003e 0x2ecc063801909b6 0x3ae413f82bf1c8a 0x195465f80151fae) (w 0x9418d85ef0cce 0x30c0094093800e 0x3ae41618e4503c6 0x3f5c00f8093041e)))))) (q (q (q (q (q (w 0x199c65f8e53002a 0x83a049c007004a 0x238c72582130452 0x109c334902d0c06) (w 0x136c24180190bb6 0x199c04982e50f96 0x32fc2f786550962 0x547eb8e530636)) (q (w 0x94003801f057e 0x32c103902e8127 0x1f0a053c88b0f76 0x22c76286e52052) (w 0x176c2288019014e 0xc3c334809b1b42 0x3b2425883c905ba 0xe7c36686391746))) (q (q (w 0x7d42cc822b03c6 0x7c15f85710b36 0x22e00380250b56 0xf2a053c0930cce) (w 0x16ac21b83cf05aa 0xafc00a80a70126 0x7e0128007003e 0x9404485ef0635)) (q (w 0xbbc1f5401f803e 0x7e0128007003e 0x1c00f82d10115 0x363c161401f8cce) (w 0x1bec6ca89d71336 0x221c7298c751dda 0x9fc00a8fd7003e 0x12c403e4025997e)))) (q (q (q (w 0xb2411880190186 0x275c00d8dbf0416 0x1bec09981370d72 0xd0c15f8c7b0382) (w 0x6e41b88ff04fe 0x1bbc192821b03cd 0x1e9c63d801b0df6 0x6e13f83431226)) (q (w 0x1f61a1821d0471 0x6f416489ef0849 0x1e9403e86990da2 0x6c2f7883311f6) (w 0xb8c16f827f1ca6 0x3d747618dbe8037 0xf6c14a8ddb0666 0x270420d8415082e))) (q (q (w 0x1f2c0d08d850a52 0x9400d8d9505ca 0x32fc00382bf1f8a 0x7c44380151fae) (w 0x5bc6f6407d9ca6 0x1c0098e7301ca 0x1ad405781668113 0x8425886f50242)) (q (w 0x49c0f089d51596 0x8604482bf031e 0x349c0e4805b0e2d 0x8407280e101b6) (w 0x1f2401e8d850a52 0x6c6ca807d0bde 0x3f1401282dd05ca 0x3f5c7298cbf0686))))) (q (q (q (q (w 0xafc00a88871062 0x6b200dc01f000e 0x1ec41880219f8a 0x1c17c80070036) (w 0xb9c7e282628037 0x6c336402581a2 0x7402b8d94807b 0x15e7298015057e)) (q (w 0xa6c09b81310651 0x17d401e8dbf1eaa 0x32fc00f88870686 0x394c02b80151fae) (w 0xb0449f407d800e 0x1bf435d88cb18ea 0x254c28b828f0536 0x1f42f7803d1b7e))) (q (q (w 0x32fc00f88870686 0xf602b80151fae 0x43c03ec16f1c95 0x39ea044d02d0f96) (w 0x1f24087808b82de 0x4dc49c80890bde 0x20c4075902d1b7e 0x221c1a18e53007a)) (q (w 0x547eb8cbf003e 0xf600d8057000e 0x7fc05184ff0395 0x9dc0c780270e36) (w 0xd0c1948325024e 0x3f5c65f801f110e 0x974341821b002a 0x1c729866d057e)))) (q (q (q (w 0x3d8a00dc01b00ae 0xf46ca801b0dde 0x3f5c65f801f110e 0xbe4418401b802a) (w 0x394c7e2801b035a 0x174c308401b800e 0x1c00a8024807b 0x6428b82a2804b)) (q (w 0x9345e5853d1142 0x1ffc45185f105e2 0x220c45588b31162 0x7400d801f057e) (w 0x106c11f4057802a 0x254400c87bb1d8e 0x20c02686210542 0x222c3fe85f10062))) (q (q (w 0x224c44d88991b76 0x7400d801f057e 0x13602b8571002a 0x3c343e980cb0271) (w 0x640d0873b1606 0x20c01582e7002e 0xafc47c892f102a 0x10b42cd40178ae2)) (q (w 0xb0c56581e3212e 0x1bfc4eb86ef128a 0x7400d8c750df6 0xae1a18571002a) (w 0xafc01580831e8d 0x15c400a801d0036 0xfdc25e80968057 0x1bdc0ad8a9914e6)))))))) (q (q (q (q (q (w 0x53c0dd90970c42 0x27f41618acb0096 0x3644eb86ef0eb6 0x31d43ba86fb0dfa) (w 0xd0c13f8015003a 0xb9c0648aa48097 0xac00c804b1e8e 0x6c00f82bf002e)) (q (w 0x9fc02b8015003a 0xbc40ad4017809a 0x297c4918921152e 0x15c02680170be2) (w 0x5e00d801f002a 0x1a2010c0211145 0x1ec00f801502da 0x12e7e289808057))) (q (q (w 0x62c37081270add 0xac1a180bd004a 0x5c03d80330042 0x3d7200bc015000e) (w 0x68417987bd00fe 0x1cb44fe85c90fbe 0x1cec39e86e70d4e 0x228400c851b0e8a)) (q (w 0x228c178824d1796 0x22ac45988b10ffe 0x6c00f82bf1106 0x42010c015003a) (w 0x7c44d82bf0cda 0xc45bd87dd0342 0x226c6dd888b0ffa 0x7400d801f057e)))) (q (q (q (w 0x460108017002a 0x30c3e986771ce5 0x1284573862f00b6 0x298a012c8f900b2) (w 0x76407e8c490cda 0xae00f88f9002a 0x3d72018c0cb13bd 0xc40f180131a42)) (q (w 0x9400c802b0fa6 0x7c15f892f102a 0x5c00a801d0036 0x2012012c0110042) (w 0x201c17881890cda 0x6c15f8f471026 0x9400b8015003a 0x14ba015c0210022))) (q (q (w 0x358420d8601156e 0x18bc06184170962 0xafc25083ad0fd6 0xcc42e28d288063) (w 0x157c53a867f083a 0x12dc49087ad1f16 0x1bbc1a184b90966 0x26ac37e89fd0df6)) (q (w 0x1f92019cc750e02 0xcc0c48b7b0cda 0xd0c104821e8067 0x242c4218f8b1906) (w 0xb7c1718a971d3a 0x6847e2803305ce 0x377c0094033857e 0x127481780c30f86))))) (q (q (q (q (w 0x106c20b8a69073e 0x1c044f589ab0ac2 0x36c463a81890df6 0xc400c80331ac2) (w 0x5c0108011004a 0x54003801f0036 0x1e8a019c02b057e 0x23c40d087e70b92)) (q (w 0x1f140308650809b 0x27f44a2804d1b62 0x275c37789eb0e5a 0x31d437d86fd0dfe) (w 0x6401989ff11ee 0x44012802b0062 0x1c00d80170042 0x46a008c2bf002a))) (q (q (w 0x248454b82f10312 0x297c45588931246 0x5400f80110be2 0x23a008c01b002e) (w 0x63413c80a102e6 0x4403d80bd0316 0x4600a80070036 0x4400bc2f9000d)) (q (w 0x86206850e8023 0x41043138447170e 0xe7c36187df028a 0x10403981e30386) (w 0x2b3c1328599107a 0x16ac2b8827f0402 0x228c45988a51046 0x200c00c87ff01ae)))) (w 0x25857e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(2,1761313),(3,16107651127),(5,98967590600843),(6,98967590600851),(7,6899897521421925163148),(8,16644522039),(9,837760800827555886),(10,1581242),(11,15101018167),(12,14362787926),(13,15436562487),(14,136352328269855),(15,16980066359),(16,8117553796213345149082),(17,102266863411246),(18,23021427558809525738187293486602296441045168537632),(22,8302025730651040489505),(23,9187564043225643221106),(26,12214255649),(27,131956093378672),(28,37782510941167465194053654),(30,72846082531392577216839713),(31,1080987068756508705),(33,8523382152637459931182),(34,15033966698),(35,119860056342574),(36,596755105625002497124021305373),(37,8892339555408254713889),(39,131956496031856),(40,72846045642420124388556833),(41,1008912422490349599),(46,16175079581),(47,1121523862712033394),(50,114362967793803),(51,1121530461325533337),(54,101716906524718),(55,1121528813870317614),(56,102265252823086),(57,1794187),(58,8486340044050519564334),(59,1843345),(61,15032770593),(62,1085466477517946926),(64,1728663),(66,1116995523334570030),(69,8892366570409620717614),(70,123705595084824),(72,19109802627395240610011181250072821792),(74,1013431425616298014),(76,842272646657892496),(77,1085495068377948360),(78,40047557459937898337490874703765004320),(79,106115490029747),(81,9187514494833447551090),(82,29318849468124207614500886),(85,571992982544208110687960047662),(88,1135043461714329825),(90,544758000112440531846423511178),(92,8892344059007546433567),(95,1581239),(96,127005875159086),(98,1035951072483721249),(102,1121514516997644435),(105,30408058025116652947954950549845262359),(111,9298280541962410467443),(117,1135044011470102747),(120,9187316318854703898670),(121,9187564043223360258094),(122,864778000075456545),(126,1135012671697158205),(127,963870386419859607),(129,1121516168412733555),(130,14698111115),(132,9187564043223428407342),(133,9335169526511208890573),(134,299616250035522591037837475895),(136,9150666051473898553478),(137,2535600816706494325583344669311008),(139,123707273224246),(140,16711950493),(141,7651278938),(142,76170591758956942238367832),(143,123158255108142),(145,102815948431406),(151,100616656707630),(154,12765628834200420605963),(160,120407194837142),(164,69955653855569445169670854628402978838),(165,707150362641645626),(166,118210050646062),(169,1121520015159574561),(173,309521584070535900715809177632),(175,8855139796089506619408),(176,132504439087135),(178,16913408201),(180,75264635128894884081246356),(181,175934276116512),(183,16174653486),(184,981904030141407347),(185,127004801294382),(188,1544801197003898905),(189,309514329224215505248077455382),(190,66498484158208914511577236),(193,864785697730592815),(194,8080651302515938771098),(195,102815813951534),(200,15906537677),(204,127005875298350),(206,1008911880117485601),(207,1117024664487215319),(208,87421711753262),(209,15033311265),(210,13023815697238279733270),(212,11476983854),(215,41875103893066900871162440650368221206),(216,12953428014),(217,95119232557102),(218,27808651527870649867673622),(220,1085497268072366281),(223,7896143322233625993262),(225,91819019944070),(226,871585958248666644077842006032),(227,1121499123834839191),(228,1035927981262946350),(230,80273610948654),(231,7626810007714493832351594782195768),(233,99515601338502),(235,1040451375119917102),(238,1843408),(239,67706930159792552986853409),(242,8523413693779313475631),(244,74962256262186360202010711),(245,102815478538286),(246,824246153117777966),(247,9187320822454533054599),(248,127008761110697),(249,8597218683922100043822),(250,9187564043226314096687),(251,8265010626621581148193),(252,12550856839),(253,14228750536),(254,1117016417009008792),(258,1121523315976249390),(261,93695994163116321102151711),(262,64986515114352048893673518),(264,9150666051479267893363),(268,8892371076209278074926),(272,98967590600750),(273,127005874454574),(274,1040455772025577518),(275,127005002620974),(279,67704310519439662506237984),(281,1135012671898730676),(282,963870935974240302),(283,102815478407214),(285,1941675),(288,1121528813870252205),(289,1040432681274720302),(291,86871149756446),(292,5111739206453562119786481041276959),(295,16913399932),(296,132503232208942),(297,127008760995886),(299,1040455773166420015),(300,1008899235867115553),(303,1035930730847363118),(304,842267148361449518),(306,127008760717358),(307,127007821758663),(308,37783396492984790827851801),(312,9187564043226314006574),(313,995415378779332723),(316,102265722724398),(317,106113475657758),(318,5829873724571303288862),(320,72542412189926469908979758),(321,14564114486),(323,16980385945),(324,4464634531777360625696),(325,100617462112370),(329,100617327632498),(330,1135039612819472587),(332,819754100241612915),(335,338957297103581165182014012205631164604448),(338,309519769648685224554079191065),(339,215421214094086426220741001247),(341,1139534415280079048),(346,309511306134885213076501815325),(355,5050916748228279694517825171841056),(357,1116998273120755879),(360,16980517089),(361,1121499123901980838),(362,9187564043224837619865),(363,119311441690777),(365,8597025012095827361942),(368,1121520014756921377),(376,1040433776624935001),(377,7896026206101581160494),(380,1974497),(384,12953395246),(386,36573585103541737588310047),(395,1121498023584948377),(401,8080574727574888022163),(409,37782289503680687360966685),(410,100615985537088),(423,123617277192009961460531234),(430,126458199761035),(439,1008905832937685025),(440,9335174030109896605854),(448,711654513233231905),(454,1121515068766748853),(456,9150666051479267770566),(461,131953476337832),(478,14564360390),(487,136904298930380),(491,9298276029017134923869),(501,136905372737756),(512,131951194357894),(514,8117508746471296704656),(515,14362820694),(539,9335174030110903509197),(540,1040434328931033134),(542,1135044011469996236),(546,104576695600647841765367834),(552,136903762043084),(557,118211795902578),(561,117112149532786),(565,981902380739747955),(569,981902380672106611),(574,1117019166458962054),(577,136903761952921),(593,98968060395688),(595,16711999703),(599,1139547611097391308),(608,846825948315481241548315213846),(632,1085491220020134100),(638,4543799551110257259754182165364767),(639,16174973137),(640,8486511197880870289497),(645,121510599155912),(653,12987070831177367224352),(661,284753715308100461477128036381),(662,1085494518890602715),(668,842273747646120104),(670,309521584070576445756839034909),(673,7084391982655930638369),(675,9150409306712719835270),(676,98967590625448),(679,1139547610359275729),(680,1135030266232520860),(685,1139537714419007696),(696,1859699),(697,1884387),(698,16644964472),(705,53174069311323840269386648108562382870),(706,1139547611366039761),(710,118209782112370),(711,8523377664980147126387),(722,15100780697),(733,123709890822301),(734,1117025214377279656),(735,1117024664621220008),(765,1121530463137489065),(774,12080996520),(778,66497856833785376934101131),(780,15235178610),(781,1008923974476578905),(782,1099002567986659442),(787,16175030477),(788,72846304000421596683501674),(789,8855477611153750958195),(792,136905641074802),(799,1135043461982355571),(800,14228791441),(802,98967590600871),(809,869298093652418713),(810,139104932995288),(819,2072690),(822,1794162),(825,138553096355955),(832,1080963976730959895),(833,14631354539),(835,16644882552),(837,1103505618395398300),(838,9187564039927309664456),(841,126458200146054),(843,16643981359),(850,3514655),(851,3547451),(860,3383583),(865,76171514199764863985188979),(870,9187564043223227007144),(875,118761685672083),(876,1135039612752363687),(877,124829265238709666251997271),(892,711649014735487006),(897,3547457),(906,123709018407069),(908,15101296793),(912,1860035030454681622),(914,284755528881373903497283764246),(915,3514711),(918,3383643),(921,1040432131183132718),(924,58035339135439730027274273),(929,1116972981198831736),(931,80273610948714),(941,3383667),(942,3416435),(943,15101264029),(948,132506252443793),(957,824242854582894622),(961,972877035583225992),(965,711652313672458273),(967,309520072913274905323253260317),(968,74962256293718160435380270),(986,684627416971264024),(992,596758433233301089616807788576),(1012,7564011833272860573841),(1013,15503917271),(1025,136905372786903),(1032,126456051449903),(1040,837749804301860922),(1042,864771402066083904),(1047,1008886590141939808),(1048,15436873824),(1054,136904701657289),(1058,13960323211),(1059,119311441756295),(1060,29319845736440270149992480),(1065,27808651550416138681237526),(1086,1532018),(1091,16913318012),(1120,284753715308082447079826571286),(1124,136904768463029),(1155,9187564043225643262066),(1156,9187564043226247241842),(1158,828762947421626482),(1162,1966310),(1164,8523233532200489115763),(1165,16174882930),(1167,76171514109684623221391475),(1182,12214255663),(1185,238048629948448),(1186,3449209),(1197,1121528813467689177),(1201,1679558),(1205,127558852329607),(1212,1121523314298642585),(1213,10671562887),(1216,1008911880251637793),(1218,15101116561),(1220,118209782210714),(1231,8338887703498350567538),(1234,16175079640),(1237,3514721),(1243,37783396492986988710068253),(1244,37783211917454912755327005),(1259,3383607),(1260,1121528813870399686),(1262,11843201539279130247199),(1268,26599578080260235488083990),(1269,3383639),(1273,16107421726),(1276,9150593984536427307062),(1278,3416445),(1285,1103481976277581939),(1287,824241204979908742),(1290,14429905055),(1293,120407194779795),(1294,74959267578856266007511130),(1295,3416411),(1298,15503909072),(1300,12765664863547799822362),(1303,9298280537012527595635),(1307,16174817326),(1314,864793938631483456),(1317,8265123215508995563547),(1319,972895731307700371),(1321,15503990985),(1323,842274297670213779),(1327,15033172015),(1329,1135030266030686301),(1332,15503851655),(1333,94905289007702009469853725),(1334,14430109831),(1339,309520072027714081350872203293),(1346,963870386419859479),(1352,9298275992726473170974),(1355,1116998267818156087),(1356,13651153631026661179442),(1359,571996609764109550677930729494),(1367,29319808829438023770046493),(1369,100615985512595),(1372,1441218405574565920),(1375,7084369466306188484638),(1383,1121528813870399654),(1386,16107618358),(1388,132506252443864),(1401,131954281717904),(1408,824250001945419890),(1410,9298280541962477576307),(1412,309521584070549423609117614102),(1419,453134114898949621847144275996),(1423,10671579283),(1439,11806479192865420607517),(1447,86441553801710807428620317),(1448,7932816104309470052406),(1450,12765709902292852490266),(1452,1558359826454241362),(1453,12618090910408166268998),(1457,75264192533143952200892568),(1463,1085494518957400233),(1467,16175079626),(1475,1135039612819472588),(1478,9150666047630171045977),(1480,10551929453568162258970),(1487,1121523315976364201),(1499,12282224793),(1503,1121528814205984976),(1504,846816880043695580120248672326),(1507,10671595659),(1511,5050916748228279694518374927663136),(1519,1117015867454570701),(1521,9150593986729276547159),(1522,66497856869814173953056908),(1526,66498779238556251163148428),(1528,138554640236752),(1529,27808651527870649867649046),(1530,9187564036076602826866),(1531,1035945575999668358),(1532,1035945575999668363),(1541,12282224775),(1552,86446239585456102966550550),(1554,127008022683795),(1567,111838699131638170830815282),(1571,111611974123661),(1573,127008761258150),(1594,11806479192865622130720),(1595,37782510941183410327478304),(1598,1139547610493149365),(1600,6715331001493094449206),(1601,563003285641371677),(1603,9297978754048064987190),(1607,132506655146199),(1608,5050916748228279694518374927654944),(1617,114859759342597481028821024),(1625,15436529718),(1629,1777865),(1631,15436562490),(1638,41875225666765077449196669880588877850),(1647,11408883751),(1648,711654512695975969),(1650,5050894460773731803735194545209366),(1656,14631354506),(1670,127008761372838),(1672,126458401448087),(1675,11806461178467179749408),(1680,963870386017198219),(1688,121510666264714),(1690,1035947225669755014),(1699,56826413423925238221193362),(1706,8264857502583775559738),(1712,1116998272919207993),(1718,9187577554024525258919),(1721,136902151200949),(1725,36574286124867380379582496),(1728,127558852501670),(1729,9150296712869919252510),(1730,15436316700),(1734,1135039612752502985),(1736,10603585566),(1738,15436333086),(1747,34760011924705551143452694),(1752,1117015867252736089),(1753,986380138286637190),(1755,1008889886528970839),(1759,15436824666),(1766,1121502422637977753),(1774,1008925627905581208),(1778,100615985537171),(1781,1035947775425069190),(1785,9150666051479267508390),(1786,132506252042379),(1793,7505105637502890508614596360028190),(1794,871585958027008451779867836448),(1802,1135039612819472525),(1812,9150404784419448447030),(1828,810742502202212376),(1831,80273610948655),(1833,1884207),(1839,119860459257994),(1840,12482723887),(1841,132506655138007),(1842,1008911880251703329),(1846,66498447197157976588845200),(1849,11409866798),(1855,16175079495),(1856,11437373169657520111647),(1864,5111721883152100232445456947511441),(1869,11611021358),(1871,11409891374),(1884,170978420654112),(1892,1121530463808970936),(1893,1121530462734844057),(1898,16107913306),(1900,126453636219014),(1904,16107405340),(1909,15436791894),(1911,16912449583),(1921,8006323827735697784864),(1922,16107700288),(1929,12885426223),(1930,309519770017737215563647942678),(1932,711652309847171095),(1933,127005875322926),(1936,828762946549137542),(1943,1121528813870317752),(1946,26296534905579585044480031),(1953,8264983604474263158880),(1955,9150449851754554531870),(1962,1135026959979126877),(1966,102265722585134),(1967,1008911880251736097),(1972,9664061471),(2000,1966127),(2004,132506655056022),(2005,16108011567),(2010,12282224787),(2014,13960044683),(2018,16174424110),(2027,15436611648),(2028,864778000343957537),(2029,136904298914000),(2044,9298280541963484373200),(2053,1121528813870080169),(2058,963857191877664907),(2063,1121528813870391469),(2070,16174620718),(2075,1044962122311065646),(2084,132506722214096),(2094,114359880827019),(2107,1859771),(2108,7711585785862536986769),(2110,16711606407),(2115,105563720744993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574522 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2282015c17312d5 0x35c01280390cda 0x220c45987ff1146 0x200c00c801f002a) (w 0x6c0038011057e 0x862308020804b 0x2084313843d170e 0x166427a80730296)) (q (w 0x15c441e86c30b56 0x6c0038011003e 0x369c2e58ce48063 0x22242588517089a) (w 0x1ff406b8031035e 0x7c449889b1116 0x78c15f88030032 0x15c42cc839f159e))) (q (q (w 0x1c00d80110b56 0x1274258806e8063 0x35c10586e50e4e 0x16641cf8acf03c6) (w 0x13fa019c5ab0ae2 0x16ac5f840218042 0x1be40a280208073 0x2054163880500e6)) (q (w 0x640188033100e 0x1664012802b1006 0xe441e86c30b56 0x7c00d80110ae2) (w 0x2f3a018c2bf000e 0x226c44587dd0a52 0x3f4008801b000e 0x292019c015003e)))) (q (q (q (w 0x23e440a87f501ae 0xb742418f2e8083 0x13615a82a70f62 0x201c3ea85291921) (w 0x9fc02082a5009a 0x109c01880fd0066 0x6400f80150072 0x6c00380111006)) (q (w 0x241a018c025057e 0x106c27f8e0509c2 0x1b3402f8ddc8083 0x904017902d170e) (w 0x754736404d8b56 0xafc20282330632 0x201a02bc015003e 0x26ac33680411842))) (q (q (w 0xdec37d87010d72 0xb7402b80fd0066 0x13842458ec91e32 0x13fc4838631090e) (w 0x94018804d084e 0x544018fc50032 0x1c008801f057e 0x10340c240258036)) (q (w 0x36cc01c8b6309da 0x19cc56785990086 0x200c15f80150ae2 0x6c81685ab0056) (w 0x7c003801102ca 0x33c42cb8f5c8057 0x34840c640318036 0xc64154861d0062))))) (q (q (q (q (w 0x18c4270847f1d92 0x19b402684ff120e 0x54401902d0056 0x44003801f057e) (w 0x96012802b8036 0x547e2802b1301 0x46a012c025000e 0x224c49182c70ae2)) (q (w 0x297c03d81f51156 0xafc00a80250be2 0x6c0038011003e 0x4614a8b76800f) (w 0x201a003c017000d 0x1c3fd881300ea 0x27ca00bc015003a 0x2b5200dc015003a))) (q (q (w 0x9e40c5401f800e 0xae00f8199004b 0x73200dc9150036 0xc603981ed1436) (w 0x2ec04384e10249 0x183414086410612 0x3d740d98fbd202a 0x343407880c11e36)) (q (w 0x245400f81990ae2 0xae48a802b0036 0xa2c25186190409 0x6cc80a83090486) (w 0x75c0608f1b1eba 0x245400f81990cda 0x664012801b0056 0x62a00dc915003e)))) (q (q (q (w 0x7e002807106ba 0x144c080ab1ebd 0xae00a8007006a 0xce7ae8073008d) (w 0x134c081854f0555 0x1360038cb2808f 0xe7c0618179093d 0x32043dc8cf1031e)) (q (w 0x2abc3ed81a105e6 0x56a02bc86f089a 0x19a402188811ac2 0x101c43889f900ae) (w 0x99443f82830fd6 0x219c079801d0ff6 0x1c00a801b10d2 0x19ca021c571009a))) (q (q (w 0x2ddc56c855b0a06 0x6c14180430862 0x21ba021c04d000e 0x31da02bc2c70cda) (w 0x54434887105e2 0x1c43f888110ce 0x1f6c1ed833280b3 0x16202fc11716ee)) (q (w 0x220402f8871058e 0x10c336866710de 0x544348867009a 0x7ea021c01b000e) (w 0x16606f8451071a 0x37c2288a4f03f5 0x5400e8d9480bf 0x7cc63e864480c3)))))) (q (q (q (q (q (w 0x34d402d803302de 0x19a401186931bd6 0x334507405b8036 0x1054688822107c6) (w 0x12bc213896302de 0x16e011801b00b6 0x541b8804301e2 0x5ea034c0610036)) (q (w 0x3614094852901a6 0x365441888871fae 0x10d465f80b501fa 0x140c28684170836) (w 0x10f402f8693076a 0x1cc0e68165002a 0x6c03080690ce6 0x19cc31380430046))) (q (q (w 0x19cc075801b00d2 0x17e00d806100d2 0x2b62030c02308f9 0x16f468886030d0a) (w 0x42c1f3902d20ba 0x1842188b77082e 0x10c00d80230062 0xc4339406180be)) (q (w 0x17c02180610046 0x19cc02d865480c3 0x18483e80f10062 0x16e021801b00be) (w 0x16c33380b1002d 0x5bc005405f8036 0x732030c01b205a 0x32034cdeb0b1a)))) (q (q (q (w 0x19b45fa816f205a 0x2fd4030806880eb 0x16c02f907d0cda 0x7ea02fc0430036) (w 0xf8c48d8081133e 0x28541ae8693031e 0x15cc018806900c2 0x16c02f801b0046)) (q (w 0x18040df40318086 0x343402dcc4b1eba 0x66400d8571206e 0x2b3a02fc0430062) (w 0x39fc40340698ae2 0x1dec6c1851b093a 0x1be414987330186 0x1fe3338815100a))) (q (q (w 0x18406082fb2029 0x1c044f589ab00fe 0x1ff440a8c750df6 0x8c10c82dd0446) (w 0x199c33681d7080e 0x6c02f8015003a 0x1bea011c0310086 0xe7c6d8837f0e42)) (q (w 0x3d746fa80c301c6 0x8c73980130066 0x88c33681d7080e 0x17c10c82dd0332) (w 0x4e021801b0062 0x864009810900d9 0x10c018819900be 0x139404a40138036))))) (q (q (q (q (w 0x3f144d285690f16 0x7c00b87ff0862 0x5400e80130036 0x8e04a8568802f) (w 0x6642b8805b206d 0xd4002801b002e 0x312018c0070026 0xc400a801f02a6)) (q (w 0x664034401f8026 0xd400d8031003e 0x8a00fc0070026 0x199c01584311b1a) (w 0x5c00f8015003a 0x664012801b0026 0x1c0098035002e 0x54c03a81de802f))) (q (q (w 0x19b45fa806100e2 0xd400f801720fa 0x1c00a801b0026 0x1d0a00bcfab0027) (w 0x4a00dca1d1566 0x3ed4417401f9ca6 0x364400940239816 0x4a00ec015003a)) (q (w 0x9600388790be2 0x3b429e81410fd9 0x17c444987471246 0x246400982f10cd2) (w 0x1cc012801d003e 0x246427a80730036 0x6e012801d003e 0x3c4a015cfa10025)))) (q (q (q (w 0x3ea2018c013002a 0x37942a3403381ee 0x14643f68043978e 0x161c01984070122) (w 0xac178801d1232 0x238c41b801f004a 0x1a5c00985f10036 0x6e0098a5f0026)) (q (w 0x31dc49140338cda 0xbc4789889311c6 0x199c2f880150026 0xcc00d801f0026) (w 0x6e0098a5f0d2e 0x3bba019ce610025 0x4c334852d013a 0xcc018801f0862))) (q (q (w 0x2d6a019c01b0056 0x17c447187cb02f2 0x398c2038417073e 0x19cc143855b0962) (w 0xac21880310066 0xc600f801b0026 0x238c3f680491245 0x1c547308f130be2)) (q (w 0xac218866d1b1a 0x4c00a80310cce 0x4c34b801b003e 0xc65db819c8037) (w 0x10c0184033866a 0xbe401540439816 0x7400d80350086 0x7d200dc007002a))))))) (q (q (q (q (q (q (w 0x194133401d8ae2 0x1a3a021c641082e 0x1774120823d0b0a 0x2b3c5cf80498c8a) (w 0x31f465d809b0ae2 0x2fc202dc5ab06e2 0x1e43cb805f886a 0x23245f240618026)) (q (w 0x841208e150d9a 0x324429487ed028a 0x17c452f88ab1246 0x16640e186c300c2) (w 0x15c45678b9f107a 0x16c2d5907d00e6 0x940158013003e 0x238a010c0150036))) (q (q (w 0x18603085f10492 0x7c2d5805b0042 0x4c012801b002a 0xb3425540218056) (w 0x18c432f80a308b6 0x2112032c43d08a2 0x199c0304069884e 0x84012866d002a)) (q (w 0x6c00f85ab0026 0x860098d910056 0x256c34686551609 0x16c00840618862) (w 0x9400a801f0b56 0xac01084310036 0x24240c883ce8023 0x4400f802f177e)))) (q (q (q (w 0xac01084310036 0x1ac46481808023 0x26c16a86cd0576 0x9044bc8f2f1d92) (w 0x10d413680c50b56 0x39947af89810612 0x6c0158025002a 0x6c00882e10022)) (q (w 0x6c14186548023 0x7402b4021800e 0x21c401088811022 0x1c00a886910ce) (w 0x8600d802b0026 0x2e7c63e809b0091 0x15c400f85ab159e 0xac32a86671976))) (q (q (w 0x70a012c01b0042 0x7c5678db31566 0x41f42b8867300e6 0x6c008802b0042) (w 0x109c82e402f804a 0x3dc2c68b5100ca 0x4f430a4049a0fa 0x1a9c0058a6b0fbe)) (q (w 0x122c3a285fb090e 0x13fc0208631120e 0x2fc433688a11166 0x4c44188ab104a) (w 0x5411985ab20fa 0x443368bf5004a 0x200c2038021005e 0x2e00d802b003e))))) (q (q (q (q (w 0x1d14764870302d5 0x2fc427f80410c62 0xbc33680250016 0x7c40184070b56) (w 0x1f7a005c01b0056 0x22ac45988a114d6 0x4ec07e837b1106 0x1d1405687030d4e)) (q (w 0x10423189070916 0xc1c322824109fe 0x2434580829305ba 0x200c203800b01da) (w 0xbc3368bf5003e 0xac0098015004a 0x297c00d80210022 0x34d41de400b8026))) (q (q (w 0x19cc32a804709ba 0x6c026806120fa 0x2fda00fc00b002e 0x41f4333891b0092) (w 0x5c218801f009a 0x6c0058011000e 0x60c8248768802f 0x542b8801d173e)) (q (w 0x10c480f85ab0026 0xac00d80170016 0x7ec21b8bf08027 0x10c42d580131212) (w 0x2c00b8a530056 0x2c5c0c5400b8036 0x58c5e38023031a 0x2fda009c0310066)))) (q (q (q (w 0x26941f584e31ff2 0x4c015843105a2 0x2c00280351816 0x1c00a801b0022) (w 0x2e17e806c800f 0x91a008c321000d 0x1a009cce1032e 0x19ac00340158ce2)) (q (w 0x6e1468006802f 0x1a00ec357000d 0x55c003401f86be 0x8e0aa80068043) (w 0x1a012c151000d 0x4fc003402b828e 0xc619b8006805f 0x1a019c35b000d))) (q (q (w 0xce400340358286 0x11e43e80068083 0x1a024c32f000d 0x61c003404d8246) (w 0x16e1ac800680af 0x1a032c32d000d 0x295c003406b86c6 0x1c6522800680db)) (q (w 0x1a039c0111aa9 0x351c003407583d6 0x2066c0800680ff 0x1a041c539000d) (w 0x41dc00340879b9a 0x23e7a180068113 0x1a049c739000d 0x8dc0034095a016)))))) (q (q (q (q (q (w 0x26e1698006812f 0x1a04ec1c7000d 0x97c00340a185b6 0x600880008147) (w 0x1a008c1f9000d 0x35cc00340998132 0x2160428006814b 0x1a053c543000d)) (q (w 0x53400340a984c2 0x2be21c80068157 0x1a05ac1ef000d 0x3a7c1104007801e) (w 0x2de0b18012801f 0x26a029c05304f5 0x260205dc307025e 0x4423e40bd80a6))) (q (q (w 0xc2c18885488183 0x31e1d78ed8818b 0x157c2e8841b0f81 0x1c044fe89ab0cf2) (w 0x3f5c173837f0dfa 0x221c51b86210a2e 0x5c48a86871b7e 0x3260238cb3002a)) (q (w 0x31a065c0350081 0x3614775801f17ca 0xfec093812b089a 0xf9c6238b5509ee) (w 0x1524678841507b6 0x722063cdbf0a2e 0x2d62068ceeb14da 0x145c02380d1089a)))) (q (q (q (w 0x1b5c06540d18836 0x342065ca6d1db2 0x26ac2af841b018e 0xdfc37d87010e5a) (w 0x11c7e280a3205a 0x145c0b78a371fae 0x1992069cdbf110e 0x31c27f86010c76)) (q (w 0x36681680470a92 0x6406b844d0349 0x36433186010196 0xdf419d83551b0a) (w 0x1d1439d87030e5a 0x11c0b78fc50146 0x3666df85171966 0xebc03a8be51db1))) (q (q (w 0x6406b8da681b7 0xcec1aa8d8501b6 0x311c38183fb06fa 0x1cd41cf83db07ce) (w 0x6a40638cf1082a 0x145c65980a30a92 0x1cb406840c79b7e 0x942068c37d0df6)) (q (w 0x49c020817f055a 0xf9c6238bf307f6 0x6420a80d7089a 0xcec1aa8d850196) (w 0x157c20d80c701a2 0x34c16e902d01b2 0x11c7e280a30962 0x5bc51b8fd71966))))) (q (q (q (q (w 0x31e6df88870a2e 0x1ed2065c451053d 0x136c4238e490132 0xe5c21386db1dd6) (w 0xb946c280d90196 0x40b41bf8c8305ba 0x146c3a2873b0e06 0x221c7eb8517018e)) (q (w 0x11c6ca8cb31b7e 0x3f1405180c9146e 0x5400b891502de 0x28dc4c040999062) (w 0x26648a8fc50132 0x262008c0111bd5 0xd40e940c78182 0x7cc46440c98056))) (q (q (w 0x20c02b82350082 0x2ec74d82211bd6 0x2fc002898120fa 0x2ec066807c8197) (w 0xbf4034805880fb 0x2ec739816f0c8a 0x16676c80a9002e 0x186a034d07d00fa)) (q (w 0x2124322863b00ce 0xf8c739816f09fe 0x59402b8bf907b6 0x41f405d8deb0d26) (w 0x5c7aa80cb122a 0x31c47188d1089a 0x245403480150132 0x162034c099018e)))) (q (q (q (w 0x3340454059a0fa 0x245405d85ef00b2 0x42e5860e80b3 0x354651813509ee) (w 0x1cb43ad89fd019e 0x1cec39e81a50e06 0x3c82000c44d0e8a 0x2c1418481bf00da)) (q (w 0x157c25885010836 0x145c41980010a36 0x221c7eb85ef1dd6 0x1a402c8d951b7e) (w 0x5c83e80bf057e 0x26406380cb122a 0x2a202cc831002a 0x11a034c04d016a))) (q (q (w 0x1d40c7405980b2 0x33c46f58029004e 0x16405580150146 0x1b605380728053) (w 0x28ba039c0c10051 0x7cc02082cf1192 0x7b4034809d012e 0x41f4559818f002e)) (q (w 0x2ac0148073008e 0x41f46f5406980b2 0x5403480250156 0xa602c80730052) (w 0x245402cc0170161 0x2cfc3ea40698052 0x204c55f87ff102a 0x16942b181fc80e7)))))))) (q (q (q (q (q (q (q (w 0x16002802d0ebe 0xb67e2803d01e9 0x29401ec3010a91 0x10c47ed4075809a) (w 0x34c420a407d8052 0xfaa045c43115b2 0x22c1e7841507f6 0x10c403480a3002a)) (q (w 0xa2034c9150052 0x184008405980b2 0x4603480470052 0x1f40088165037d) (w 0x24542188059002e 0x3c12008c0690052 0x15d411785e9008a 0x44108801915aa))) (q (q (w 0xa601b81a30ae2 0x3b5412781e91e29 0x6400b811f0d02 0x93a01bc5710422) (w 0x2e343928517002e 0x3b54782822f11e6 0xdc56a85750d02 0xde2b882110032)) (q (w 0x3b84019865303ed 0xdc01f811f016e 0x1522014c0110052 0x3141808383003a) (w 0x93c22682690f96 0x2b542ba8ed50bd2 0x640268017002a 0x13c2b880110422)))) (q (q (q (w 0x345c47440338052 0xde56a8f05169e 0x1664348b4f1141 0xd544408b4f11d5) (w 0x3b84039803700b2 0x2c240468ee0806f 0x5c12786211372 0x3c142f482e7089a)) (q (w 0x15d44f986811daa 0x64019801515aa 0x13c2b880110422 0x1484340298052) (w 0xf4410b85be8067 0x5cc1d884170b3a 0x442b880290152 0x16c3224029808e))) (q (q (w 0x3a044f9401d803a 0xb9c00c86fb13ae 0x78c042819f1a2e 0x191202cc2531be6) (w 0x9f202dc06b003e 0x16402d8ee1032a 0x2b546f9801d1e0a 0x104044833b04a6)) (q (w 0x2a2014c0110052 0x1662b8801104ca 0xa402c801b0079 0xa2201ec047009a) (w 0x8bc1738621171a 0x2b542ba8f05049e 0x1862b882110032 0xd3c3b1874d187d))))) (q (q (q (q (w 0x20dc47f82a71286 0x93c2f482e70c42 0x2b542ba89f31e0a 0x80c00b8061009e) (w 0x16400c801b0a92 0x9dc00885870422 0x15c401e8029009a 0x15240198258809f)) (q (w 0x13c02680590036 0xf6023803d0052 0x1a041278f151da9 0x27c14c404f8972) (w 0x3202cc02900ca 0xc0402c801b0362 0x26dc43740598052 0x3b52030c8691102))) (q (q (w 0xe7c56a86811182 0x10c1c9839100cb 0x9dc088829915e6 0x15c400882110032) (w 0x23cc117887080d3 0x16942c1406b9146 0x1a9437d80371e0a 0x35c16486e513ae)) (q (w 0x644f9804f00d6 0x1f6a01bc5710422 0x1ac01b811700c2 0x1a400d863f009e) (w 0x94c6f981e30596 0x84400c8017002a 0x9dc0088227010a 0x15c402c803d0052)))) (q (q (q (w 0x164019803e8053 0x28dc014c0470052 0xf64ee837a806f 0x47201fc3ad0d05) (w 0x1e0c542404f97c6 0x298c0278da70186 0x2f940ee801917be 0xf6c1f383ff07f6)) (q (w 0x2041cf8601082a 0xfc01d81a90d06 0x5411d80490372 0x3f1401b8057002e) (w 0x2a4026902d0a92 0x44014857104ca 0x30c6b08a9e8077 0x742138fa905ae))) (q (q (w 0x343451284b10506 0x40b404283ad0fd6 0x39ca00ec0110ae2 0x147c0da403f80b6) (w 0x22cc3ef88a100e2 0x337c01e404f802a 0xf606b804f05ce 0x21bc3ed8e290f1d)) (q (w 0x5401e88691102 0x2a4453b87d4807b 0x1ffc7a38805102a 0x16401e808480b3) (w 0x28dc00e8019007e 0x5c02080150676 0x7601d8029205a 0xa42b88c8f0021)))))) (q (q (q (q (q (w 0x146c28b800080b7 0x2a62000c9f910e2 0x1bec55c88b300e2 0xb2437089d70eba) (w 0x400c406181ae 0x21bc08b80019036 0x18443488791102 0x6413b8e7303c6)) (q (w 0x250c3b14061810a 0x1ffc7a388151c06 0x18600c827700c2 0x13e43480d7009d) (w 0x35c1738eb90589 0xf601e804f190e 0x20543ea835500b1 0x214030803d0ffe))) (q (q (w 0x5402d801904ee 0xec00b801d006e 0x28dc016804a803b 0x11c014801d006f) (w 0x3b5450f8444803b 0xa65c886bb049e 0xee77089f315aa 0x28a45f1403d802e)) (q (w 0x1aec35e8149143e 0x21a2025cb9101ae 0x21e4440886f0002 0x600c8a630096) (w 0x1002025c0310039 0x840828059844e 0x16e025801d0022 0xf401a802b00b1)))) (q (q (q (w 0x49c00882110032 0x16c2b8804b003a 0xd40158110807b 0x89c0e640598022) (w 0x860088021020a 0x201c5488f471af5 0x600c800114c6 0x421886d91ce5)) (q (w 0x5bc0078c8f0192 0x2140108017146e 0xf400e8127044e 0x62b880110096) (w 0x47c0c9807702bd 0x164770801313e6 0x40258011044e 0xcc0474013803a))) (q (q (w 0x89c00990870126 0x4025801d0022 0x7601689808027 0x11c00080370025) (w 0x2240f887908003 0x235a009c0110002 0x130427784f1039e 0x27ac4a2839707f6)) (q (w 0x105437d86ff07ce 0x5400e860106fe 0x30c06e82dd1f8a 0x9c0e98243041a) (w 0x20c2d180a1073e 0x166c1128c4b0a92 0x13402b857116de 0x5c0cc8223017e))))) (q (q (q (q (w 0x3c6c00880010026 0x602380110002 0xaf4056863b08d5 0x292c4f440138036) (w 0x30c39d855d13e6 0x5c45e080ad13d6 0x2bca00ec0190962 0x18ec04381fb0fd2)) (q (w 0x6c00982bd01fe 0x5f41f340138166 0x41e4056841504e6 0xc3418b8af301fe) (w 0x5400d80b30026 0x4ac01440138092 0x2b5476a80219dc2 0x4c4f980150032))) (q (q (w 0x1524054801700ae 0x6a4625804d040a 0x4400084a70ae2 0x15c413280108027) (w 0x3a4431d81688053 0x2604059801f0646 0x54c41e8f5f1cca 0x6c0088001002e)) (q (w 0x2a40098075005b 0x15c410285490052 0xc402680110002 0x163c31580fa8027) (w 0x1fc11e839a8053 0x44009808904a6 0x1542858bec8063 0x197c2ca8419077a)))) (q (q (q (w 0x10450582a90cba 0x22441e8253007e 0x3c0c24940339ce6 0xde19d82b709fa) (w 0x12c414180210239 0xdc02082ad0926 0x154453189f3009e 0x35b2010c63b0032)) (q (w 0x19c0108985079e 0x9d402183970c76 0x74c7398033014a 0xa4239803103b6) (w 0x400b808904a6 0x8600a80130022 0xc600884a70001 0x39cc67881e300c9))) (q (q (w 0x6411e804104ee 0x15c4129800d0062 0x2400a80130022 0xe7c1de40098042) (w 0x139c2708a63003a 0xc40b880ad01fe 0xadc15882b90cbe 0x2400d8041003e)) (q (w 0x4c00080170042 0xac0e64009802a 0xa2006c009006a 0xec00c401b984a) (w 0x15c400a800d0036 0x240938011002e 0x3674d800e8013 0xc5438c84e7123d))))))) (q (q (q (q (q (w 0x2f40a981190702 0x360008017001a 0x22007c0531ebd 0x440098227001a) (w 0x26040318006801b 0x54c84381df1cca 0x3400080a5005a 0x4400982270012)) (q (w 0x1a2c76540078ae2 0x3c7ec830f09ce 0x29400380150192 0x4c1138009001a) (w 0x1e02380110002 0x4404a816f0d99 0xabc1548ec88013 0x64666811c801b))) (q (q (w 0x32440180390862 0x12c40068041024e 0x244648a3700de 0x204138839f02e6) (w 0x16ac2b8801513b2 0x400b8007008e 0x2c04d40078022 0x4400080070332)) (q (w 0x60238011015e 0x10d40e240079ca6 0x2004c41b0862 0xc14497400b9f42) (w 0x22c2006c8b311f2 0x208c45088a30226 0x236c18288e8801f 0xf6c1cf88528023)))) (q (q (q (w 0x6940048415082e 0xb9c79a400980f2 0x44226800907ae 0x92c06b800d001e) (w 0x5417c80190be2 0x95c00b800b03ea 0x2600080070ae2 0x1e7a006c5f10089)) (q (w 0x1dc3c683db0a56 0x3402e807916ee 0x95c00c8009002a 0x1c000800b0ae2) (w 0x449e80011b22 0x16ac02f8f68800f 0x394c00b80010016 0xeb40b040098002))) (q (q (w 0x3e00580011ca6 0x36342dd87691ed1 0x44c4dc8a5f0fda 0x188400a88e3089a) (w 0x22ac46880171246 0x3c7298921106e 0x400485f10016 0x46c88007017e)) (q (w 0x9bc1b78050800f 0x1c03d80008013 0x54c0028fd8801f 0x2c003800f0172) (w 0x1417c8008800b 0x46c880070016 0x1e00a8cf0800b 0x1a004c1f50001))))) (q (q (q (q (w 0x109c72f4007804e 0x394a007ca690762 0x46000857103ca 0x434048801511c5) (w 0x2454b89210972 0x394c52f8879106e 0x2c00880190ae2 0x4600085f10be6)) (q (w 0x44c25886291b6d 0x5c7aa89230122 0x5441b88d111c6 0x444c48e5314be) (w 0x17c42f9800b000a 0x1c0c740118002 0xe00280110006 0x1458f80250e8d))) (q (q (w 0x1c0078e52800f 0x17c400180250046 0xe00580050002 0xbc0ce897b00d9) (w 0xe00280030316 0xe001800d0001 0x394a003c18b0009 0x15c400580010012)) (q (w 0x2483e8e4e8013 0x1c58f80250002 0x29a40584009800a 0x40058e4f0862) (w 0x1c58f80250006 0x11c0048017000a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h88 h95 h97 h103 h117 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3967,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z969,(R u98 Z1942 98),(R u88 Z2904 88)⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1256,(R u98 Z2148 98),(R Z3202 u61 61)⟩,⟨⟨Z562,(R Z4144 u117 117),Z562,Z562⟩,Z1426,Z2309,Z3618⟩,⟨(R Z723 u80 80),(R u88 Z1643 88),(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,Z2029,Z2966⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2200,Z3328⟩,⟨⟨Z615,(R Z4160 u117 117),Z615,Z615⟩,Z1447,Z2341,Z3716⟩,⟨Z786,(R Z1769 u39 39),(R (R Z2646 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4012,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u88 (R u82 Z1115 82) 88),Z2056,Z3015⟩,⟨⟨(R Z510 u66 66),Z4097,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1344,Z2233,Z3467⟩,⟨Z648,Z1503,Z2368,Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1812 34),(R u55 Z2701 55),Z3929⟩⟩,⟨⟨⟨Z262,Z4031,Z262,Z262⟩,(R u88 Z1218 88),Z2097,(R Z3121 u123 123)⟩,⟨⟨Z543,Z4127,Z543,Z543⟩,Z1398,Z2265,Z3574⟩,⟨Z670,Z1533,(R (R Z2460 u47 47) u64 64),Z3840⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1880 103),Z2799,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z4055,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,Z1264,(R u98 Z2157 98),(R u125 Z3213 125)⟩,⟨⟨Z584,Z4148,Z584,Z584⟩,Z1430,(R u125 Z2319 125),Z3633⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u55 Z2595 55),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,(R u103 Z2041 103),Z2989⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1316 82),(R Z2218 u111 111),Z3341⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,(R (R Z1471 u31 31) u61 61),Z2345,Z3724⟩,⟨Z790,Z1780,Z2670,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4017,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u55 (R u7 Z1145 7) 55),Z2067,Z3087⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,(R (R Z1367 u31 31) u59 59),Z2247,Z3491⟩,⟨Z653,Z1508,Z2374,Z3771⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2710,Z3934⟩⟩,⟨⟨⟨Z287,Z4035,Z287,Z287⟩,(R u88 Z1225 88),Z2106,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,Z1403,Z2269,Z3582⟩,⟨Z695,Z1540,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3849⟩,⟨Z940,Z1905,(R u63 (R u55 Z2808 55) 63),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3978,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1000 82),(R (R u103 (R Z2006 u71 71) 103) u111 111),(R u125 Z2943 125)⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R u98 Z2163 98),Z3317⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,Z1437,Z2329,Z3641⟩,⟨Z778,(R u98 Z1735 98),Z2623,Z3899⟩⟩,⟨⟨⟨Z175,Z4004,Z175,Z175⟩,(R u18 Z1082 18),(R u103 Z2045 103),Z2994⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,(R u82 Z1325 82),Z2223,Z3445⟩,⟨Z631,(R u125 Z1483 125),Z2358,Z3737⟩,⟨Z794,(R u103 Z1791 103),Z2681,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4023,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1210 88),Z2083,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z528,(R Z4119 u117 117),Z528,Z528⟩,Z1381,Z2254,Z3498⟩,⟨Z658,Z1514,Z2378,Z3799⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2753,Z3938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4041,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u88 Z1229 88),(R Z2115 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z554,(R Z4136 u117 117),Z554,Z554⟩,Z1411,Z2274,Z3591⟩,⟨Z706,Z1547,Z2511,Z3860⟩,⟨Z952,(R u34 Z1916 34),(R u63 (R u55 Z2821 55) 63),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,(R Z2192 u47 47),Z3323⟩,⟨⟨Z607,Z4156,Z607,Z607⟩,Z1441,Z2333,Z3668⟩,⟨Z782,(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨Z187,(R Z4008 u117 117),Z187,Z187⟩,(R u82 Z1107 82),Z2052,Z3004⟩,⟨⟨Z498,Z4085,Z498,Z498⟩,(R u82 Z1332 82),Z2229,Z3460⟩,⟨Z643,(R Z1494 u95 95),Z2363,Z3756⟩,⟨Z798,(R u34 Z1800 34),Z2695,Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4027,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1214 88),Z2091,Z3117⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,(R (R Z1392 u95 95) u123 123),Z2258,Z3525⟩,⟨Z664,Z1528,Z2446,Z3823⟩,⟨(R u82 Z909 82),Z1850,Z2776,Z3943⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4045 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1236,(R u34 Z2125 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z558,Z4140,Z558,Z558⟩,Z1421,(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨(R Z719 u80 80),(R (R (R Z1628 u24 24) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z963,(R u98 Z1932 98),(R u55 Z2865 55),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3970,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u88 Z391 88),Z4050,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1259,(R u98 Z2151 98),(R u125 Z3209 125)⟩,⟨⟨Z563,Z4145,Z563,Z563⟩,Z1427,(R u125 Z2310 125),Z3619⟩,⟨Z724,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1046,Z2031,Z2968⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),Z2205,Z3333⟩,⟨⟨(R Z616 u80 80),(R Z4161 u117 117),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1453,Z2342,Z3718⟩,⟨Z787,(R u103 Z1777 103),Z2647,Z3911⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4013,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1119 82),Z2057,Z3016⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3471⟩,⟨Z650,Z1504,Z2369,Z3763⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),(R u55 Z2703 55),Z3930⟩⟩,⟨⟨⟨Z275,Z4032,Z275,Z275⟩,(R u88 Z1222 88),Z2100,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z544,(R Z4128 u117 117),Z544,Z544⟩,Z1399,Z2266,Z3575⟩,⟨Z671,Z1534,Z2472,Z3841⟩,⟨Z917,(R u103 Z1882 103),(R Z2801 u117 117),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3975,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z986 18),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,Z1265,(R u98 Z2158 98),Z3220⟩,⟨⟨Z588,Z4149,Z588,Z588⟩,Z1432,Z2320,Z3635⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R u55 Z2601 55),Z3895⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,(R Z1074 u117 117),(R u103 Z2042 103),Z2990⟩,⟨⟨(R u65 Z452 65),(R Z4074 u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3385⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,(R (R Z1473 u31 31) u61 61),Z2355,Z3730⟩,⟨Z791,Z1781,Z2678,Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4018,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 (R u7 Z1148 7) 55),Z2070,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,Z1369,Z2250,Z3493⟩,⟨Z654,Z1509,Z2375,Z3773⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),(R u55 Z2712 55),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z288,Z4036,Z288,Z288⟩,(R u88 Z1226 88),(R Z2111 u97 97),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z548,Z4132,Z548,Z548⟩,Z1404,Z2270,Z3585⟩,⟨Z702,Z1542,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3854⟩,⟨Z948,(R u34 Z1906 34),(R u63 (R u55 Z2811 55) 63),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3979,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u88 (R u82 Z1007 82) 88),(R (R u103 (R Z2007 u71 71) 103) u119 119),(R u125 Z2944 125)⟩,⟨⟨(R u1 Z421 1),(R Z4060 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,Z2166,Z3318⟩,⟨⟨Z599,(R Z4153 u117 117),Z599,Z599⟩,Z1438,Z2330,Z3642⟩,⟨Z779,(R u98 Z1736 98),Z2624,Z3900⟩⟩,⟨⟨⟨Z176,Z4005,Z176,Z176⟩,(R u18 Z1083 18),(R u103 Z2046 103),Z2995⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,(R u82 Z1328 82),Z2224,Z3452⟩,⟨Z632,(R u125 Z1491 125),Z2359,Z3739⟩,⟨Z795,Z1792,Z2682,Z3919⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4024,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1211 88),Z2086,Z3111⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,(R Z1388 u95 95),Z2255,Z3500⟩,⟨Z659,Z1515,Z2379,Z3813⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),Z2755,Z3939⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4042,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u88 Z1231 88),(R Z2116 u97 97),(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z555,Z4137,Z555,Z555⟩,Z1412,Z2275,Z3593⟩,⟨Z715,Z1548,(R (R Z2537 u97 97) u117 117),Z3861⟩,⟨Z960,(R u34 Z1917 34),(R u63 (R u55 Z2824 55) 63),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z2011,(R u125 Z2957 125)⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1286,(R (R Z2193 u47 47) u59 59),Z3324⟩,⟨⟨(R Z612 u80 80),Z4157,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1442,Z2335,Z3670⟩,⟨Z783,(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123),Z3904⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4009,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),Z2053,Z3007⟩,⟨⟨Z501,Z4091,Z501,Z501⟩,(R u82 Z1334 82),Z2230,Z3462⟩,⟨Z645,Z1500,Z2364,Z3758⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2696,Z3924⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4028,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1215 88),Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z539,Z4124,Z539,Z539⟩,(R (R Z1393 u95 95) u123 123),Z2259,Z3553⟩,⟨Z667,Z1529,(R (R Z2456 u47 47) u64 64),Z3833⟩,⟨(R u82 Z910 82),Z1852,Z2793,Z3944⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4046,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1242,(R u34 Z2134 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z559,Z4141,Z559,Z559⟩,Z1423,(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨(R Z720 u80 80),(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z964,(R u98 Z1936 98),Z2897,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u98 Z1944 98),Z2912⟩,⟨⟨(R u88 Z395 88),Z4051,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1260,(R u98 Z2152 98),(R u125 Z3211 125)⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,Z1428,Z2311,Z3620⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3988,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,(R u103 Z2039 103),Z2971⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),Z2211,Z3337⟩,⟨⟨(R Z617 u80 80),Z4162,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1469 u31 31) u61 61),Z2343,Z3719⟩,⟨Z788,(R u103 Z1778 103),Z2656,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1129,Z2063,Z3017⟩,⟨⟨Z513,Z4101,Z513,Z513⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3488⟩,⟨Z651,Z1506,Z2370,Z3764⟩,⟨(R u82 (R u65 Z862 65) 82),Z1824,(R u55 Z2704 55),Z3931⟩⟩,⟨⟨⟨Z277,Z4033,Z277,Z277⟩,(R u88 Z1223 88),Z2102,(R Z3123 u128 128)⟩,⟨⟨Z545,Z4129,Z545,Z545⟩,Z1400,Z2267,Z3578⟩,⟨Z674,Z1538,(R (R Z2482 u111 111) u128 128),Z3842⟩,⟨Z926,(R u103 Z1893 103),(R Z2802 u117 117),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3976 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 (R u82 Z997 82) 88),(R u103 Z1985 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4057,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1267,(R u98 Z2160 98),Z3222⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,Z1433,(R u125 Z2322 125),Z3637⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R u34 Z1719 34),(R u55 Z2606 55),Z3896⟩⟩,⟨⟨⟨Z172,Z3998,Z172,Z172⟩,Z1076,(R u103 Z2043 103),Z2991⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3432⟩,⟨⟨Z628,Z4166,Z628,Z628⟩,(R u125 Z1480 125),Z2356,Z3733⟩,⟨Z792,(R u103 Z1789 103),Z2679,Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4019,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1156 88),Z2076,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z524,Z4117,Z524,Z524⟩,Z1370,Z2252,Z3495⟩,⟨Z656,Z1510,Z2376,Z3774⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),(R u55 Z2713 55),Z3936⟩⟩,⟨⟨⟨Z293,Z4039,Z293,Z293⟩,(R u88 Z1227 88),(R Z2112 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z550,Z4134,Z550,Z550⟩,Z1406,Z2271,Z3587⟩,⟨Z703,Z1545,(R (R Z2487 u80 80) u128 128),Z3858⟩,⟨Z950,(R u34 Z1910 34),(R u63 (R u55 Z2815 55) 63),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u88 (R u82 Z1008 82) 88),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R u125 Z2945 125)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1282,Z2170,Z3319⟩,⟨⟨Z600,Z4154,Z600,Z600⟩,Z1439,Z2331,Z3651⟩,⟨Z780,(R u98 Z1737 98),Z2630,Z3901⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,(R u18 Z1094 18),(R u103 Z2047 103),Z3001⟩,⟨⟨Z492,Z4081,Z492,Z492⟩,(R u82 Z1329 82),Z2227,Z3456⟩,⟨Z633,(R u125 Z1492 125),Z2361,Z3741⟩,⟨Z796,(R Z1796 u97 97),Z2690,Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4025,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1212 88),Z2088,Z3112⟩,⟨⟨Z530,Z4121,Z530,Z530⟩,(R (R Z1389 u95 95) u123 123),Z2256,Z3505⟩,⟨Z660,Z1516,Z2380,Z3816⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2762,Z3940⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4043,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u88 Z1234 88),(R u34 Z2119 34),Z3177⟩,⟨⟨Z556,Z4138,Z556,Z556⟩,Z1413,Z2276,Z3595⟩,⟨Z716,Z1551,(R (R Z2539 u97 97) u117 117),Z3863⟩,⟨Z961,(R u34 Z1918 34),Z2859,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,Z2026,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1287,(R (R Z2195 u47 47) u59 59),Z3325⟩,⟨⟨(R Z613 u80 80),(R Z4158 u117 117),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1444,Z2338,Z3697⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2643 u119 119),Z3907⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4010,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u88 (R u82 Z1113 82) 88),Z2054,Z3010⟩,⟨⟨Z504,(R Z4093 u117 117),Z504,Z504⟩,Z1337,Z2231,Z3463⟩,⟨Z646,Z1501,Z2365,Z3759⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),Z2697,Z3925⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4029 u117 117),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u88 Z1216 88),Z2094,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,Z1394,Z2261,Z3559⟩,⟨Z668,Z1530,(R (R Z2458 u47 47) u64 64),Z3835⟩,⟨(R u82 Z912 82),Z1872,Z2794,Z3945⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4047,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1247,(R u34 Z2137 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z560,Z4142,Z560,Z560⟩,Z1424,(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨(R Z721 u80 80),(R (R (R Z1630 u24 24) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z966,(R u98 Z1937 98),(R u88 Z2898 88),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R u98 Z1948 98),Z2922⟩,⟨⟨(R u88 Z398 88),Z4054,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1262,(R u98 Z2154 98),(R u125 Z3212 125)⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,Z1429,(R u125 Z2312 125),Z3632⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u34 (R u1 Z1666 1) 34),Z2594,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3995,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,(R u103 Z2040 103),Z2978⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,(R (R Z1470 u31 31) u61 61),Z2344,Z3722⟩,⟨Z789,(R u103 Z1779 103),Z2667,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4016,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u55 Z1142 55),Z2064,Z3071⟩,⟨⟨Z518,Z4114,Z518,Z518⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3489⟩,⟨Z652,Z1507,Z2371,Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2706,Z3933⟩⟩,⟨⟨⟨Z281,Z4034,Z281,Z281⟩,(R u88 Z1224 88),Z2103,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,Z1401,Z2268,Z3579⟩,⟨Z694,Z1539,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3848⟩,⟨Z935,(R (R Z1903 u97 97) u117 117),(R Z2804 u117 117),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3977,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4058,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1273,(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨⟨Z593,Z4151,Z593,Z593⟩,Z1436,(R Z2324 u111 111),Z3639⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u55 Z2607 55),Z3897⟩⟩,⟨⟨⟨Z174,Z4000,Z174,Z174⟩,(R u18 Z1081 18),(R u103 Z2044 103),Z2992⟩,⟨⟨Z459,Z4076,Z459,Z459⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨⟨Z630,Z4167,Z630,Z630⟩,(R u125 Z1482 125),Z2357,Z3735⟩,⟨Z793,(R u103 Z1790 103),Z2680,Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4020,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2080,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,Z1375,Z2253,Z3496⟩,⟨Z657,Z1513,Z2377,Z3794⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),(R u55 Z2716 55),Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4040,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1228 88),(R Z2114 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,Z1407,Z2273,Z3589⟩,⟨Z704,Z1546,Z2488,Z3859⟩,⟨Z951,(R u34 Z1911 34),(R u63 (R u55 Z2817 55) 63),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u88 (R u82 Z1009 82) 88),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R u125 Z2955 125)⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1283,(R (R Z2191 u47 47) u59 59),Z3321⟩,⟨⟨Z601,Z4155,Z601,Z601⟩,Z1440,Z2332,Z3654⟩,⟨Z781,(R u98 Z1739 98),Z2636,Z3902⟩⟩,⟨⟨⟨Z185,(R Z4007 u117 117),Z185,Z185⟩,(R u88 (R u82 Z1103 82) 88),Z2051,Z3003⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,(R u82 Z1331 82),Z2228,Z3458⟩,⟨Z634,(R u125 Z1493 125),Z2362,Z3745⟩,⟨Z797,Z1799,Z2691,Z3922⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1213 88),Z2089,Z3113⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3521⟩,⟨Z663,Z1527,Z2435,Z3817⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2773,Z3942⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4044,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1235,(R u34 Z2122 34),Z3196⟩,⟨⟨Z557,Z4139,Z557,Z557⟩,Z1420,(R (R Z2297 u47 47) u61 61),Z3596⟩,⟨(R Z718 u80 80),Z1606,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z962,(R u34 Z1922 34),(R u55 Z2862 55),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,Z2028,Z2965⟩,⟨⟨(R u65 Z440 65),Z4068,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R (R Z2196 u47 47) u59 59),Z3327⟩,⟨⟨(R Z614 u80 80),(R Z4159 u117 117),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1446,Z2339,Z3706⟩,⟨Z785,Z1746,(R (R Z2645 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,(R u88 (R u82 Z1114 82) 88),Z2055,Z3013⟩,⟨⟨(R Z509 u66 66),Z4095,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2232,Z3465⟩,⟨Z647,Z1502,Z2367,Z3760⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2699,Z3926⟩⟩,⟨⟨⟨Z249,Z4030,Z249,Z249⟩,(R u88 Z1217 88),Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z542,Z4126,Z542,Z542⟩,Z1395,Z2262,Z3572⟩,⟨Z669,Z1532,(R (R Z2459 u47 47) u64 64),Z3837⟩,⟨(R u82 Z914 82),(R Z1875 u39 39),Z2795,Z3946⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),Z4048,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1248,(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z561,(R Z4143 u117 117),Z561,Z561⟩,Z1425,(R u125 Z2308 125),Z3616⟩,⟨Z722,(R (R (R Z1631 u24 24) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z967,(R u98 Z1938 98),(R u88 Z2901 88),Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
