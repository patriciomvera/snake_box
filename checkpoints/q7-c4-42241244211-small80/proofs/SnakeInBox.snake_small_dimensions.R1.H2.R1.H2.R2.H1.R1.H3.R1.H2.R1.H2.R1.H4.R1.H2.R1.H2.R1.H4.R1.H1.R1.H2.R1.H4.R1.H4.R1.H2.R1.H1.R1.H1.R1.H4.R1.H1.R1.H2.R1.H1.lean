import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577744 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (lf 811043) (lf 127007083520135) (lf 7181459499)) (node (node (lf 5301985291) (lf 15369420854) (lf 5301985291) (lf 5301985291)) (lf 1417261) (lf 62128917192781) (lf 1121530463204868280)) (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (lf 8929061900174174208146) (lf 972895731106496662) (lf 3522881)) (node (lf 720662262378037388) (lf 9150449853405433594024) (lf 1843297) (lf 3383707))) (node (node (node (lf 581639) (lf 12215148598) (lf 581639) (lf 581639)) (lf 1026919682631073954) (lf 7047028745) (lf 1657386792527921200)) (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 132505178579089) (lf 3285391)) (node (node (lf 101715094462613) (lf 16242221170) (lf 101715094462613) (lf 101715094462613)) (lf 1098979476296319124) (lf 123709622509769) (lf 3211601)) (node (lf 18144022470673) (lf 35738222026797) (lf 1035953273856082082) (lf 15369109520))) (node (node (node (lf 110511187370119) (lf 15436374118) (lf 110511187370119) (lf 110511187370119)) (lf 8486322024707362447522) (lf 113813212455051) (lf 134706483716307)) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (lf 97318524526737) (lf 16309199059) (lf 3490079)) (node (lf 7969822190145161560200) (lf 1515577) (lf 9150562459341049888920) (lf 3539297)) (node (lf 53328528744465) (lf 106115221553312) (lf 15638257891) (lf 113259898847256))) (node (node (node (lf 86321394720907) (lf 123156980039726) (lf 86321394720907) (lf 86321394720907)) (lf 11879653513) (lf 15906611405) (lf 16712114389)) (node (node (lf 47830836371475) (lf 16643981379) (lf 47830836371475) (lf 47830836371475)) (lf 8855234388183685070992) (lf 14295916693) (lf 3522863)) (node (lf 12550643867) (lf 101717107974297) (lf 1567303803253391388) (lf 3482023)) (node (lf 106113677893777) (lf 1745097) (lf 108807456308923179341512744) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (lf 1859747) (lf 8486466157489772093634) (lf 16175177901)) (node (node (lf 5436219409) (lf 133053121708086) (lf 5436219409) (lf 5436219409)) (lf 7315365933) (lf 62128917192721) (lf 16443613405)) (node (node (lf 118209782210711) (lf 15369764960) (lf 118209782210711) (lf 118209782210711)) (lf 7852171315) (lf 1777753) (lf 3227973)) (node (lf 990879889489035404) (lf 4094124083) (lf 1585320401054597152) (lf 9663963152))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 56628003266567) (lf 13490512009) (lf 16175177937)) (node (node (lf 3422773267) (lf 13087801408) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 132506252353681) (lf 3449251)) (node (node (lf 119307817394327) (lf 131956831289446) (lf 119307817394327) (lf 119307817394327)) (lf 1396146674501730326) (lf 119311441666201) (lf 3359063)) (node (lf 35736342749209) (lf 11658617006051033448476) (lf 893029) (lf 133050571571216))) (node (node (node (lf 110512261243017) (lf 16107462768) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 1679437) (lf 134156727894194)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 16309182611) (lf 3227941)) (node (lf 32437673631771) (lf 35737953558569) (lf 14832787611) (lf 3424615)) (node (lf 88521357631633) (lf 680003) (lf 15638257831) (lf 15369175064))) (node (node (node (lf 112711552835723) (lf 11677810734) (lf 112711552835723) (lf 112711552835723)) (lf 15637749897) (lf 1695823) (lf 1693419988130267224)) (node (node (lf 47832447049751) (lf 13825253454) (lf 47832447049751) (lf 47832447049751)) (lf 63225610002451) (lf 16443482325) (lf 3326259)) (node (lf 10671579275) (lf 136902151184567) (lf 15101304989) (lf 3277173)) (node (lf 123705863905425) (lf 1026937276964864194) (lf 136905372803273) (lf 123155772080156)))) (node (node (node (node (lf 1597579) (lf 126454441230366) (lf 1597579) (lf 1597579)) (lf 1417379) (lf 8486466157489704943750) (lf 1974479)) (node (node (lf 114910844690577) (lf 13087752250) (lf 114910844690577) (lf 114910844690577)) (lf 11879686285) (lf 123709085573321) (lf 1933532)) (node (node (lf 7896026205551489900690) (lf 133055940280416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 7852236853) (lf 66526963769431) (lf 3162439)) (node (lf 88521357615255) (lf 102816351084699) (lf 123709890896033) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 13825064995) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 15638143177) (lf 132507057856689)) (node (node (lf 10403094675) (lf 12885729344) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 8855446076609906933904) (lf 3293449)) (node (node (lf 119309428007061) (lf 16241279082) (lf 119309428007061) (lf 119309428007061)) (lf 101717107859607) (lf 136903762026649) (lf 3539287)) (node (lf 53330676293663) (lf 1441187618913452064) (lf 1941733) (lf 10200834072))) (node (node (node (lf 221195) (lf 16644333688) (lf 221195) (lf 221195)) (lf 3288670217) (lf 7315628109) (lf 66528306159669)) (node (node (lf 954862087250813074) (lf 15435874371) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751766673) (lf 6241853525) (lf 3162407)) (node (lf 87421711769747) (lf 66524279136297) (lf 120960373571738) (lf 3211625)) (node (lf 106113677910169) (lf 1728707) (lf 15503777959) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 102266795671606) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827026554891) (lf 13893198023) (lf 136905641238745)) (node (node (lf 118207768879251) (lf 131955220676686) (lf 118207768879251) (lf 118207768879251)) (lf 102816485367955) (lf 1540279456911474758) (lf 3506487)) (node (lf 6862900449933387776138) (lf 106115288703129) (lf 1810589) (lf 3375481)) (node (lf 8264866511433774596240) (lf 47834057990151) (lf 9150666052579048063144) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 4899528713) (lf 1695919)) (node (node (lf 936845490254913676) (lf 12483076154) (lf 936845490254913676) (lf 936845490254913676)) (lf 1433647) (lf 123709085573265) (lf 3187075)) (node (node (lf 1253401) (lf 1876074) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 66526963769369) (lf 3342667)) (node (lf 10738720918) (lf 12550750362) (lf 123709555343520) (lf 113259361976336))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 1663051) (lf 7852679267)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 12470512450370236071954) (lf 3244315)) (node (node (lf 7969714099905612644488) (lf 136355683172466) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352135830) (lf 136903761928345) (lf 3440993)) (node (lf 35736342732817) (lf 106115221553312) (lf 1612345848116297798) (lf 102264782405656))) (node (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (lf 12416524455) (lf 13758980237) (lf 136905641320661)) (node (node (lf 30238650343447) (lf 16107044931) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 7852433429) (lf 3359023)) (node (lf 102814874558611) (lf 35737953443865) (lf 14094516378) (lf 3285391)) (node (lf 123708011454623) (lf 11953940565911115726914) (lf 62129454243913) (lf 95667980976156))) (node (node (node (lf 5301854225) (lf 113261912113206) (lf 5301854225) (lf 5301854225)) (lf 837765199746654370) (lf 53331750412361) (lf 136905574121688)) (node (node (lf 100615582834823) (lf 14362124374) (lf 100615582834823) (lf 100615582834823)) (lf 133602945163411) (lf 119311441748119) (lf 3375425)) (node (lf 121506840682651) (lf 136902151184553) (lf 123709890863261) (lf 3506553)) (node (lf 1335331) (lf 118211393167559) (lf 7315742819) (lf 10940039198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603749406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368227) (lf 127008023109831) (lf 1941613)) (node (node (lf 3154370567) (lf 126456051843126) (lf 3154370567) (lf 3154370567)) (lf 7315234859) (lf 53331750395921) (lf 942187)) (node (node (lf 118209782145171) (lf 133055269191766) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 118761685926038) (lf 3547567)) (node (lf 990879889489084564) (lf 9150418326558640242840) (lf 1585320401323098192) (lf 83572547584016))) (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 14027399367) (lf 1657386792527724592)) (node (node (lf 3422724115) (lf 133053390143546) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 132506252353737) (lf 3293443)) (node (node (lf 119307280507029) (lf 16643981413) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 136904298930391) (lf 3162451)) (node (lf 35736342749213) (lf 35738222026781) (lf 1089996469384528034) (lf 126453501706256))) (node (node (node (lf 92919001391241) (lf 868387) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 13758980235) (lf 134706483716275)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 16309215443) (lf 3522847)) (node (lf 1269787) (lf 35737953558581) (lf 9150593986187843141784) (lf 3309923)) (node (lf 53330676293657) (lf 1597507) (lf 128108608643271) (lf 117657945423896))) (node (node (node (lf 95117487743115) (lf 11677769774) (lf 95117487743115) (lf 95117487743115)) (lf 15637815465) (lf 14832738445) (lf 16712114357)) (node (node (lf 47832446984211) (lf 16644595832) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497320592) (lf 14832836821) (lf 3162419)) (node (lf 102815008776339) (lf 136901614297269) (lf 15101305045) (lf 3506545)) (node (lf 123705863938193) (lf 1876169) (lf 136905372803303) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 123155906297886) (lf 1597575) (lf 1597575)) (lf 434211) (lf 7896134315035445444742) (lf 15906480301)) (node (node (lf 44533509398537) (lf 136351656640566) (lf 44533509398537) (lf 44533509398537)) (lf 11879686315) (lf 101553901283135817486237712) (lf 16376496348)) (node (node (lf 118209782145159) (lf 126458870415456) (lf 118209782145159) (lf 118209782145159)) (lf 4094107701) (lf 53332287348821) (lf 3260741)) (node (lf 1302559) (lf 4094124075) (lf 12986944727638820388896) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 1597475) (lf 13355786375) (lf 13355786375)) (lf 88858040197222780681601030) (lf 14564335817) (lf 16175177905)) (node (node (lf 5570256915) (lf 113262583201856) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 8855446076609906966728) (lf 3482023)) (node (node (lf 101715094462601) (lf 133056342933606) (lf 101715094462601) (lf 101715094462601)) (lf 1396146124410372118) (lf 136903762043033) (lf 3424599)) (node (lf 53328528793625) (lf 1581121) (lf 958565) (lf 136349106503696))) (node (node (node (lf 900803498022609030) (lf 16241279011) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288670247) (lf 6241755211) (lf 134156727763122)) (node (node (lf 99516339658901) (lf 1876035) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783057) (lf 8929188018558074372242) (lf 3260709)) (node (lf 32437673615379) (lf 35737953558553) (lf 14832722075) (lf 3457383)) (node (lf 106113677910173) (lf 811075) (lf 15504007367) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 131953073193006) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 5436465223) (lf 1693419988130267192)) (node (node (lf 47832446984199) (lf 15369617486) (lf 47832446984199) (lf 47832446984199)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3359031)) (node (lf 12550660251) (lf 101717107875993) (lf 1810645) (lf 3309941)) (node (lf 123708011454617) (lf 1630279) (lf 136905372803241) (lf 15369207836)))) (node (node (node (node (lf 1335443) (lf 10604068894) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 1646665) (lf 1974447)) (node (node (lf 792721505079361672) (lf 113262180548666) (lf 792721505079361672) (lf 792721505079361672)) (lf 15906250925) (lf 132505178595529) (lf 16376496348)) (node (node (lf 7896026202252887867526) (lf 136354475212896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7852171285) (lf 53332287348761) (lf 3211591)) (node (lf 87971601793174) (lf 102816283967642) (lf 123709823844560) (lf 105562780467216))) (node (node (node (lf 891803995751907463) (lf 13825761358) (lf 891803995751907463) (lf 891803995751907463)) (lf 96218610196615) (lf 14564270217) (lf 132507057660081)) (node (node (lf 12013707411) (lf 15369502784) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 8855446076609772716176) (lf 3424537)) (node (node (lf 101715631349897) (lf 16643981418) (lf 101715631349897) (lf 101715631349897)) (lf 100617327796375) (lf 136904298930377) (lf 3244381)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 2007269) (lf 10939990040))) (node (node (node (lf 614411) (lf 100067235512366) (lf 614411) (lf 614411)) (lf 7046832169) (lf 14027432139) (lf 66528305913909)) (node (node (lf 954862087519248530) (lf 15436636262) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607917) (lf 7852466261) (lf 3211559)) (node (lf 87421711769739) (lf 66524279136281) (lf 14765670554) (lf 3342697)) (node (lf 123705863954585) (lf 1859779) (lf 1044962122311188646) (lf 136349643374616))) (node (node (node (lf 918828892453707914) (lf 105565330604086) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816082665643) (lf 114363102478534) (lf 136905641238713)) (node (node (lf 87421443301511) (lf 133054732320846) (lf 87421443301511) (lf 87421443301511)) (lf 133603213615283) (lf 1540279456911474710) (lf 3522871)) (node (lf 1286173) (lf 136902151184565) (lf 15101305045) (lf 3424633)) (node (lf 8265006124671624773784) (lf 98530627489893313900199942) (lf 8855486620552901755048) (lf 133051376877596)))) (node (node (node (node (lf 73735) (lf 11677319203) (lf 73735) (lf 73735)) (lf 1482925) (lf 7047094345) (lf 131956832059566)) (node (node (lf 936845490254913672) (lf 15369453626) (lf 936845490254913672) (lf 936845490254913672)) (lf 3288719399) (lf 132505178595473) (lf 3195139)) (node (node (lf 84628054252200188107210772) (lf 16107044965) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622741) (lf 123709622509781) (lf 3359055)) (node (lf 10671571094) (lf 102816283967642) (lf 1013430876934635680) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 15033720928) (lf 92918464454791) (lf 92918464454791)) (lf 127005875364007) (lf 58829174317131) (lf 7852679251)) (node (node (lf 14161207443) (lf 133053792796736) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 14430150867) (lf 3359007)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3473761)) (node (lf 53328528777233) (lf 12953518256) (lf 1612345848116297766) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 13087653934) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 14832771277) (lf 136905641320629)) (node (node (lf 47830836387863) (lf 16107724912) (lf 47830836387863) (lf 47830836387863)) (lf 132503030800529) (lf 14564368595) (lf 3440943)) (node (lf 10537361555) (lf 66524816023593) (lf 1810525) (lf 3375473)) (node (lf 88521223381137) (lf 1646787) (lf 66527500755017) (lf 100066027552796))) (node (node (node (lf 5301985297) (lf 117659958689846) (lf 5301985297) (lf 5301985297)) (lf 783720904639398026) (lf 62128917192783) (lf 136905574121656)) (node (node (lf 118207768879239) (lf 15369683030) (lf 118207768879239) (lf 118207768879239)) (lf 133603213598867) (lf 119311441649815) (lf 3440961)) (node (lf 121506572230805) (lf 136902151184537) (lf 15101304989) (lf 3539321)) (node (lf 319523) (lf 113812943986823) (lf 7315742795) (lf 95668115193886))))) (node (node (node (node (node (lf 1138823) (lf 13087522846) (lf 1138823) (lf 1138823)) (lf 1400995) (lf 118211393151111) (lf 13429720636300764741676)) (node (node (lf 5301985311) (lf 12214681654) (lf 5301985311) (lf 5301985311)) (lf 4094042157) (lf 62128917192777) (lf 942139)) (node (node (lf 100615985488007) (lf 136353804124246) (lf 100615985488007) (lf 100615985488007)) (lf 3825639475) (lf 118761685827734) (lf 3178821)) (node (lf 990879889489084556) (lf 9150449853405299277976) (lf 1585320401323098144) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 56628003282983) (lf 14564270279) (lf 1657386792259289136)) (node (node (lf 3422740499) (lf 136351925076026) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 123709085524113) (lf 3326211)) (node (node (lf 88520954929289) (lf 16644874360) (lf 88520954929289) (lf 88520954929289)) (lf 1396146674501828646) (lf 123709622509721) (lf 3277139)) (node (lf 53328528793629) (lf 35738221977629) (lf 827491) (lf 9664544784))) (node (node (node (lf 110511187435657) (lf 1335402) (lf 110511187435657) (lf 110511187435657)) (lf 8486322021408760414342) (lf 13893197963) (lf 134706483585203)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 14430134419) (lf 3178789)) (node (lf 17044376608787) (lf 31339772813337) (lf 9150593986187708924056) (lf 3342691)) (node (lf 53330676293649) (lf 581699) (lf 128108608643239) (lf 123155503644696))) (node (node (node (lf 95118293049483) (lf 15369355310) (lf 95118293049483) (lf 95118293049483)) (lf 12416524425) (lf 15906480269) (lf 9150688575524852891828)) (node (node (lf 30238650327047) (lf 117661569302606) (lf 30238650327047) (lf 30238650327047)) (lf 8855301943827497287824) (lf 16443449557) (lf 3277107)) (node (lf 10671579283) (lf 106115288719529) (lf 15101305037) (lf 3539313)) (node (lf 123708011454621) (lf 1745101) (lf 136904835915977) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 10604027934) (lf 1204363) (lf 1204363)) (lf 10773348927599370633250) (lf 8486430125394151096454) (lf 1080994217999302828)) (node (node (lf 114909770817677) (lf 105565599039546) (lf 114909770817677) (lf 114909770817677)) (lf 11611234445) (lf 123709085573325) (lf 1999084)) (node (node (lf 6715326495144419672198) (lf 15033253984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7852204085) (lf 66526426882133) (lf 3293509)) (node (lf 2080595991) (lf 4094124059) (lf 123709890961617) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 88859811084653856798556166) (lf 15638077641) (lf 16174948529)) (node (node (lf 5570453523) (lf 117660629778496) (lf 5570453523) (lf 5570453523)) (lf 62125695688749) (lf 8855378520966094717072) (lf 3514795)) (node (node (lf 119307280507017) (lf 136354877866086) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957927) (lf 136904298930389) (lf 3473751)) (node (lf 35736342749201) (lf 35738222010417) (lf 1876195) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 16241680498) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 6241787981) (lf 133605831098546)) (node (node (lf 117108525703317) (lf 1597541) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607919) (lf 6241820755) (lf 3309861)) (node (lf 32437673615371) (lf 66524816023607) (lf 14161633435) (lf 3506535)) (node (lf 123705863954589) (lf 1630403) (lf 15504007335) (lf 10201415704))) (node (node (node (lf 112710479126669) (lf 133052584837166) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 1504246261309063238) (lf 1693419988130136120)) (node (node (lf 87421443301523) (lf 126457662455886) (lf 87421443301523) (lf 87421443301523)) (lf 102816619602099) (lf 16443416725) (lf 3424567)) (node (lf 12550627475) (lf 136901614297257) (lf 1810637) (lf 3342709)) (node (lf 123708011454609) (lf 56630687899719) (lf 132506789159081) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 131951999451166) (lf 1597587) (lf 1597587)) (lf 1417385) (lf 5436416071) (lf 1892559)) (node (node (lf 936836693155217544) (lf 117660227125306) (lf 936836693155217544) (lf 936836693155217544)) (lf 15906218125) (lf 114912858284177) (lf 16376496348)) (node (node (lf 7896026205551489900678) (lf 15436914790) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416622771) (lf 66526426882121) (lf 3293511)) (node (lf 87971601793174) (lf 12550815914) (lf 123709823844512) (lf 9664225296))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (lf 100616656707719) (lf 15638012041) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 1728595) (lf 3490073)) (node (node (lf 119309428072601) (lf 133057014022256) (lf 119309428072601) (lf 119309428072601)) (lf 828762948696850582) (lf 123709622395033) (lf 3318163)) (node (lf 35736342732825) (lf 1441187618644951072) (lf 1892455) (lf 95667712540696))) (node (node (node (lf 10403029131) (lf 102266258800686) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 14832738507) (lf 13724904574675183108148)) (node (node (lf 1237015) (lf 868419) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 7852499029) (lf 3309863)) (node (lf 102815008792731) (lf 35737953542169) (lf 14765605018) (lf 3244397)) (node (lf 106113677910161) (lf 696393) (lf 1908841) (lf 86871887822876))) (node (node (node (lf 2080514055) (lf 12214362166) (lf 2080514055) (lf 2080514055)) (lf 102815948431499) (lf 1712209) (lf 136905641107641)) (node (node (lf 100615985504407) (lf 136353267253326) (lf 100615985504407) (lf 100615985504407)) (lf 102816619585683) (lf 1540279456911376406) (lf 3277117)) (node (lf 33537051025429) (lf 136901614280857) (lf 123709890928797) (lf 3449251)) (node (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 9150634525732254580904) (lf 136349911810076)))) (node (node (node (node (lf 188423) (lf 11678277678) (lf 188423) (lf 188423)) (lf 1876141) (lf 5436416009) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360113478899417126) (lf 132506252353741) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 16108003440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443187381) (lf 136903762043093) (lf 3440975)) (node (lf 1318945) (lf 102816283967642) (lf 1859683) (lf 123154966773776))) (node (node (node (lf 110510650499207) (lf 1335397) (lf 110510650499207) (lf 110510650499207)) (lf 127005338427527) (lf 12175328511995280900106) (lf 7852679219)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 133605092925651) (lf 3440927)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 8265118743802991411352) (lf 3490145)) (node (lf 53330676293661) (lf 12953518240) (lf 1612345848116068390) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 113261375242286) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 15906513101) (lf 16443662549)) (node (node (lf 47832447000599) (lf 16241279043) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 14832804051) (lf 3457327)) (node (lf 102814874558603) (lf 66524816023577) (lf 53332555767837) (lf 3441009)) (node (lf 106113677893785) (lf 1745091) (lf 66528037642313) (lf 102265050841116))) (node (node (node (lf 3154370571) (lf 123157516910646) (lf 3154370571) (lf 3154370571)) (lf 837764100167843978) (lf 53331750412305) (lf 136905573990584)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3473729)) (node (lf 121506572230797) (lf 136901614182553) (lf 14832803997) (lf 3187075)) (node (lf 352291) (lf 127008023060679) (lf 7315742763) (lf 100066161770526))))) (node (node (node (node (node (lf 1204359) (lf 113260301500446) (lf 1204359) (lf 1204359)) (lf 1466531) (lf 127008023044231) (lf 16175177933)) (node (node (lf 5435957257) (lf 131953610063926) (lf 5435957257) (lf 5435957257)) (lf 7315267629) (lf 53331750363153) (lf 876603)) (node (node (lf 118208171532423) (lf 15033213024) (lf 118208171532423) (lf 118208171532423)) (lf 4094074931) (lf 118211594469526) (lf 3195205)) (node (lf 990878240020267148) (lf 1531963) (lf 1585320401323032608) (lf 86871082516496))) (node (node (node (lf 10134560903) (lf 12885426211) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 15638012103) (lf 16175177961)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 132505178546321) (lf 3350935)) (node (node (lf 101715631349911) (lf 15435907174) (lf 101715631349911) (lf 101715631349911)) (lf 1396146674501828630) (lf 136903762043081) (lf 3342675)) (node (lf 18144022437905) (lf 35738221912093) (lf 860261) (lf 131951059927056))) (node (node (node (lf 110512261177481) (lf 16107044899) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 927853687049044106) (lf 134156727894226)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 97318524493969) (lf 133605092909203) (lf 3195173)) (node (lf 17044376608779) (lf 66524279136309) (lf 14832787659) (lf 3359079)) (node (lf 88521357631641) (lf 614467) (lf 15638257863) (lf 10201374744))) (node (node (node (lf 112710479093899) (lf 126455514972206) (lf 112710479093899) (lf 112710479093899)) (lf 15637881001) (lf 8707854109071898132620) (lf 2039929)) (node (node (lf 47830836371463) (lf 123159127523406) (lf 47830836371463) (lf 47830836371463)) (lf 1466419) (lf 14564368533) (lf 3309875)) (node (lf 102815008776331) (lf 106115288719513) (lf 1843421) (lf 3195253)) (node (lf 106113677861009) (lf 1876181) (lf 136904835915945) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 15369224222) (lf 1335435) (lf 1335435)) (lf 1384611) (lf 8486466154191170060422) (lf 1974503)) (node (node (lf 114910844559501) (lf 12482797626) (lf 114910844559501) (lf 114910844559501)) (lf 15906218155) (lf 114912858316945) (lf 1999068)) (node (node (lf 7895918115861830975622) (lf 131956428636256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094074901) (lf 53332287348809) (lf 3342661)) (node (lf 1288047087694594070) (lf 3959840795) (lf 123709890961569) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 88859811120682653817520134) (lf 14027399305) (lf 132507057856721)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 8855446076609906966672) (lf 3547567)) (node (node (lf 101715094446217) (lf 16107044970) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957911) (lf 123709622493337) (lf 3490135)) (node (lf 53328528793617) (lf 35737953509409) (lf 1908965) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 16643981347) (lf 1138699) (lf 1138699)) (lf 3825606697) (lf 7315529805) (lf 2007157)) (node (node (lf 954848893111279762) (lf 1876163) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849681) (lf 7852433491) (lf 3326245)) (node (lf 10404224881745549475850) (lf 31339772715033) (lf 14765670602) (lf 3539303)) (node (lf 88521357598865) (lf 1663171) (lf 127008828350631) (lf 131951596797976))) (node (node (node (lf 918820095555379338) (lf 136351119769646) (lf 918820095555379338) (lf 918820095555379338)) (lf 58827026571307) (lf 14027448523) (lf 1693419987324829752)) (node (node (lf 100615582834835) (lf 13825294414) (lf 100615582834835) (lf 100615582834835)) (lf 133602945179827) (lf 1761367) (lf 3473719)) (node (lf 12550627467) (lf 136901614297241) (lf 14832738461) (lf 3252619)) (node (lf 7084274890716363292816) (lf 56630687948871) (lf 136904835670185) (lf 10469851164)))) (node (node (node (node (lf 873787397950750854) (lf 133051511095326) (lf 873787397950750854) (lf 873787397950750854)) (lf 1482921) (lf 7047028807) (lf 1892527)) (node (node (lf 936845489248239752) (lf 123157785346106) (lf 936845489248239752) (lf 936845489248239752)) (lf 1062946280693907596) (lf 132506252353743) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 868453) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170901) (lf 66526426882073) (lf 3342663)) (node (lf 10738720922) (lf 12550815898) (lf 123709823778976) (lf 13087408144))) (node (node (node (lf 9740205152083120300038) (lf 14362632278) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127005875314855) (lf 8560262142083443769480) (lf 1990771)) (node (node (lf 10403111059) (lf 12885770304) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 47834460741651) (lf 3522841)) (node (node (lf 6789122479188201341064) (lf 136355548954736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352135846) (lf 136904298930329) (lf 3375457)) (node (lf 53328528777241) (lf 106115288670369) (lf 57731273252903) (lf 100065759117336))) (node (node (node (lf 11476770955) (lf 105564793733166) (lf 11476770955) (lf 11476770955)) (lf 11879653543) (lf 15906480331) (lf 16712114419)) (node (node (lf 17044108140563) (lf 1597546) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 6241820693) (lf 3326247)) (node (lf 10671595675) (lf 66524816023605) (lf 120960373571738) (lf 3342701)) (node (lf 123705863954577) (lf 696397) (lf 66528037642343) (lf 10940022812))) (node (node (node (lf 3154370577) (lf 13087719478) (lf 3154370577) (lf 3154370577)) (lf 102816082649227) (lf 53331750412365) (lf 136904835801273)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 133603213631667) (lf 1540278906820018198) (lf 3350935)) (node (lf 51131384569877) (lf 106115288604825) (lf 15101305037) (lf 3473785)) (node (lf 8265006124671490523280) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 10603487262)))) (node (node (node (node (lf 319495) (lf 12214255651) (lf 319495) (lf 319495)) (lf 1876149) (lf 7047159881) (lf 1657386792527921232)) (node (node (lf 1204243) (lf 12483117114) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 123709085556881) (lf 3260675)) (node (node (lf 84628054252200188107194376) (lf 16241279077) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16443154581) (lf 119311441764505) (lf 3457359)) (node (lf 18144022470681) (lf 35738222026805) (lf 106994141370980030466244642) (lf 9664503824))) (node (node (node (lf 92919001325703) (lf 1876131) (lf 92919001325703) (lf 92919001325703)) (lf 127005875298439) (lf 13893214411) (lf 7718330451)) (node (node (lf 14161240211) (lf 13825065027) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 118211795902611) (lf 3473695)) (node (lf 7969822190145161576584) (lf 100617260679318) (lf 9150593986187843240088) (lf 3514795)) (node (lf 35736342700049) (lf 12953452704) (lf 1612345298024710182) (lf 13087473688))) (node (node (node (lf 13624500363) (lf 117659421818926) (lf 13624500363) (lf 13624500363)) (lf 12416589993) (lf 14027432077) (lf 16443662517)) (node (node (lf 30238650327059) (lf 16241942642) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827497320616) (lf 16443416787) (lf 3506479)) (node (lf 10537361547) (lf 106115288719541) (lf 53332555702301) (lf 3457393)) (node (lf 123705863938201) (lf 1679561) (lf 66528037642281) (lf 105563585773596))) (node (node (node (lf 5301854219) (lf 12214640694) (lf 5301854219) (lf 5301854219)) (lf 837765199679471754) (lf 62127843434513) (lf 136904768684216)) (node (node (lf 100615985488019) (lf 14362165334) (lf 100615985488019) (lf 100615985488019)) (lf 8929043885775664726162) (lf 118761685926086) (lf 3506497)) (node (lf 121506572181645) (lf 7084382990303170461848) (lf 14832738461) (lf 3219847)) (node (lf 417827) (lf 118210990497927) (lf 7181459531) (lf 102265185058846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181249dc4c309fd 0xaf442b493d8b52 0xacc3c9493f856a 0x11b249fc93f0f1a) (w 0xf2c2dc494188f6 0x8042dd4943878a 0x10ac1f4494583f6 0x252603b87a2928f)) (q (w 0x1aea3a3c7810e8d 0x63c37c86bb8f02 0x25363ba86da9297 0x253e48585d71225) (w 0x1f3a4a8c7810df1 0x254e49b890f0a32 0x1d2c33586ab0eed 0x1c06357870092ab))) (q (q (w 0x50c1cb4957876a 0x256e3ba877292b3 0x1dd43ae495d8df6 0x257e312875d8ee6) (w 0x1dea4b0c42b0a89 0x258e361866d0d5e 0x1b624b2c52907d1 0x1aec3b849678f02)) (q (w 0x1dcc3ba873892d3 0x19b44b6c58912d7 0x25c60d8858892df 0x1cda4b9c5d70cd1) (w 0x1e043b849758d76 0x1aa43b9866c92ef 0x25e63c087368ee7 0x16e44bdc7470ee1)))) (q (q (q (w 0x1e1a4bec5d712e6 0x1b324bfc8150912 0xf64106870d0e6a 0x1d2e355874a9303) (w 0x1b624a4c9491021 0x25dc37546d992a2 0x25564aa85ba92a3 0x251a4bbc3410671)) (q (w 0x1e043ad498388a6 0x123c24a83e8930b 0x262617c8338930f 0x1b0a4c5c96b0cd9) (w 0x1dbc3aa46c38d5e 0x181610686050d92 0x25ca364c2270539 0x175c15e848912be))) (q (q (w 0x257e15983b48eab 0x6624c6c0d50671 0x3ec282498f81e6 0x6c40d6879c9323) (w 0x81c17d80169327 0x265e0eb8198932b 0xc92371c77d0dc5 0x10ac2824999869a)) (q (w 0x1d74310499b8846 0xc5417e499d8cde 0x2686147868c933f 0x260a4d1c567115d) (w 0x154c2ca859709b6 0x195c32549a58aaa 0x26a61b88220934f 0x6624d5c5350b31))))) (q (q (q (q (w 0x20dc00b49ad81ee 0xdac09b49af918a 0x26ce39f873c9363 0x1d8438f49b58dfe) (w 0x1d8616c83c08e3f 0x1bb24dbc4a30b31 0x25d42c346a98d52 0x22a441480169373)) (q (w 0x20ec46480169053 0x224441280169377 0x26f60a88153104b 0x15dc2b9849107d1) (w 0x165a4dfc5950b32 0x14bc1f48577091a 0xfa24e0c9bf0a6a 0xefa4e1c5770ae6))) (q (q (w 0x271e34889c58526 0x15524d4c3771351 0x25924e4c56d087e 0x1aac36e49658a3e) (w 0x272e2d9868c8dbb 0x186442b49cd8b62 0x12341f449cf9156 0x4400a817093a3)) (q (w 0x20fe41f801693a7 0x27561e783d10a9d 0xca24ebc7810dd5 0x257433649d992a2) (w 0x27764eb86f893b7 0x1ab437849df8652 0x278e360832913c3 0x27962d885b30d15)))) (q (q (q (w 0x159c2cb854f1306 0x1cae3ba872a93cf 0x27ae27a89e98d7a 0x1dc4394c7810e51) (w 0x1af24f7c4f513db 0x208400b49f18d52 0x1abc370482190ee 0x1b8615f83be8d5f)) (q (w 0x22b443d834d1209 0x27d611d833e93e7 0x222a4fbc56d07d1 0x27e643e887b0a22) (w 0x1b024fdc7290e6d 0xd3448946ad8d5a 0x65a360c87d115e 0xafc11049fd82ce))) (q (q (w 0xbac35086e493ff 0x20dc11046a18d96 0x1c141ec483791f6 0x81410383949403) (w 0x280c4e689a89407 0x83435386ce9353 0x1b3e22285548d4f 0x58c501c0ed0329)) (q (w 0x281e32b867c940b 0x27fa504c16f0731 0xa2c1ca49ff858a 0x16cc3244a0b8776) (w 0x26d41d94a0d8b5a 0x28460b5819a941f 0xcfa509c4c50a05 0x141a50ac203040e)))))) (q (q (q (q (q (w 0x66250bc3cd07a2 0xb341dd4a198212 0x287632b86489437 0x1c6a50fc1650329) (w 0x288639b87818f02 0x203c40a84a31385 0xfa424e85929447 0x19fc33085e91386)) (q (w 0x195c33c4a258cfa 0x21844ff83be944f 0x1cb241dc83b1212 0x253437649ff8e96) (w 0x253616983be8ddb 0x103a514c1eb0779 0x1dd438e440f879a 0x28b6222854e9457))) (q (q (w 0x28be44e83a30fd9 0x5a518c5d70b79 0x5a519c81d10b6 0x34a50aca17142a) (w 0x5ee05884eb02f6 0x20ce4608833002d 0x191a51ac31701a5 0x140a51bc5ad0b66)) (q (w 0x90a25fc51f097e 0x5243f642438406 0xe5251cc89d1022 0x16cc33d4a3b85da) (w 0xbd419c4a3d8b5e 0x1aac3af4a3f81de 0x217c288886e9483 0x85410d83829487)))) (q (q (q (w 0x291e15883b4948b 0x652524c16103e1 0x293607b8a4b838e 0x293e10a821b0701) (w 0x1402528c2590481 0xb9c1ca4a5392ca 0x25ac2c54a5584da 0x295e13384368b17)) (q (w 0x29660838101002d 0x65a52dc315072d 0x97c41b4a5d82d6 0x1b143be869694bf) (w 0x9c4530c20d0006 0x1464336427184de 0x299627380d294c7 0x1a5e34c86970005))) (q (q (w 0x26ea34cc6dd0539 0x25443374a6782ca 0xd343e94a698652 0x80c1204a6b8696) (w 0x214c1a688568483 0x29be0b5855294db 0x19b2538c05f0ab1 0xd4c5314a7386a6)) (q (w 0x162e28c858b14c7 0xed253ac2270b7d 0x175c3374a77869a 0x1c6e4c2871a94f3) (w 0x1a2a355c6ab0df9 0x1aac3af49858c9e 0x1d7e327868e8d57 0x238a53dc34d1001))))) (q (q (q (q (w 0x27da53ec8a9069a 0x29fe2a789f78ad6 0x1992540c0bb0329 0x27741934a8389ca) (w 0x2612543c3b1150b 0x15241cc49858c06 0x2a2e03b879c9513 0x156c3af4a8d9016)) (q (w 0x2a460b68552951f 0x1f0a549c3f913ed 0xc8c4f9835303a2 0x2a5e26f84ca952b) (w 0x183254cc3650775 0x5ac1ce46338c66 0x2a7627486909537 0x2a7e1e783d10ab1))) (q (q (w 0x1c14391c77d0e45 0x2a86327866c8e0b 0x164a551c1d90329 0x19843474497892e) (w 0x21ac15887a6954b 0x2aa614c82b3154f 0x22f2553c93f154d 0xb40cd4aab86a6)) (q (w 0xfe428d83e8955b 0x1412557c5070a06 0x1562558c52107f2 0x1dd43a44ab38986) (w 0x2ade2b283e8956b 0x175c4ecc9d90cd5 0xc42834ab986a6 0x138c1f44abb805a)))) (q (q (q (w 0x2afe0188472957b 0x22aa560c1650335 0x13941f44ac380f6 0x139421983e8958b) (w 0x2b262378592958f 0x2b2e28d852107d1 0xa72566c4050a0d 0x14cc1f446ed8dda)) (q (w 0x2b4610a8384959f 0xb8a569c5170cd9 0xe72171c2e5042a 0x99c2f942e585ce) (w 0x19aa56ac6790cfa 0x12444e84ad78c9e 0x2b6612c824293a3 0x2b7619f8adb8672))) (q (q (w 0x1ece3df87b3002d 0x85c10d82e1077d 0x2b864cf83bc95bf 0x602571c6170b41) (w 0x83c00b406580ca 0xef412f8382841f 0x128c1f44ae5877e 0x2ba621683e895cf)) (q (w 0x1922575c169032d 0xbdc19f4aed8b3a 0x166422d859495df 0xf7c1f2854115e3) (w 0xd042ea867a95e7 0x165c4c1859495eb 0x165c215859495ef 0x1bb6376832a95f3))))))) (q (q (q (q (q (q (w 0x65a57dc5ef0cf1 0x16b42d04afd83ae 0x86402383e88b43 0x102e212840a808f) (w 0x1622507ca0f0b09 0x1cfc3b14aff8912 0x2c0e26185029603 0x191a4c8c9651321)) (q (w 0x13042a98b0589d2 0x2c260e98a04960f 0x1a3a585c5130b09 0x99c33e4b0d8ace) (w 0x10942814b0f8cf2 0x27741da4b118a0e 0x29b458ac3271627 0x2c5e429885710de))) (q (q (w 0x214c58cc0770f1d 0x1a86350820c9637 0x25a58ec3090c7a 0x13ca58fc45b08c6) (w 0x1612590c18f13d2 0x156c0c78b2392ea 0x2acc592c54f0286 0x11542a94b278986)) (q (w 0x36c0c74b298ab2 0x2cb617b864c9657 0x2cbe0f6849f0b2d 0x154c2a7805d088d) (w 0xc6432286649663 0x2cd64ed83b09667 0x164c2ca81e30959 0xe5a59bc3e507c2)))) (q (q (q (w 0x28842c14b3982d6 0x2cf64fd85889677 0x7741de4b3f89ea 0x14d429783e89683) (w 0x2b3e2968ace9687 0xe52573c49d15cd 0x25d42c44b458632 0x2d260a4818e968f)) (q (w 0x175c28c896d0cdd 0x36c28989ea92db 0x6843d64b4b9656 0x73c0cc4b4d8f06) (w 0x1cf6580873c969f 0x17662ec84850c3d 0x65a580c155032d 0x2d4e0e48b5182ae))) (q (q (w 0x11b25aac1cf0325 0x2d5e2c48a219442 0x278619389e10e5d 0xb9c1934b5989ea) (w 0x27c64f8832696b7 0x193c5314b5d831e 0x2d1e5a3818e96bf 0x63a5b0c47b0c3d)) (q (w 0x2d8e07489eb93d6 0x6dc3fd81530fb1 0x14642c24b658356 0x2da616b83c096cf) (w 0x1f625b5c2570485 0x6ac3da4b6d834a 0x2dc61a08b3496df 0x2dce11a836b0679))))) (q (q (q (q (w 0x4da387c70f07b1 0x2db40c74b758072 0x1baa5b6c14302c2 0x1cfc39746eb92f2) (w 0x25e60f485988e5f 0x1e345bbc0790ff5 0x21742ca81e903a6 0x2dee0ce819696f3)) (q (w 0x1c0c3794b7d8ff6 0x2de65bc87b48de7 0x2dfe27f802f0a05 0x2e0630f873d0b05) (w 0x25a5c1c2670781 0x270c347403b8076 0x215c5538b16970b 0x142428b8b78962f))) (q (q (w 0x2e1e16c83ba96f3 0x19fa5c4c6f30655 0x103427f4b8b8a12 0xdb433f4b8d96fe) (w 0x2e4623d8622971f 0x90a5c9c5230b25 0x2e5619b8339005a 0x63a5cbc1d30ff5)) (q (w 0x11742c94b9981d2 0x2e5c3da4b9b88c2 0x1cd43b54b9780f2 0x2e761ec86550e1a) (w 0x13ca5cfc5d70b71 0xcda5d0c7390e56 0x26b43da4ba386ca 0x6740d881c30ff6)))) (q (q (q (w 0x1c2638483d8974b 0x1ed25d3c5e30cf1 0x214c536835303d6 0x2eae32b868a9753) (w 0x3c45b7cb6f0ff5 0x216c40e801714b2 0x296612e85f2903b 0x15125d6c0db0f69)) (q (w 0x2ebe27f850701fa 0x19a2386c70d07b1 0x3c43da4bb192d6 0x2ece28485190a06) (w 0x1c1625c870507b1 0x25025dac16f0ab1 0x3a41934b3b9676 0x2ee62b5868a976f))) (q (q (w 0x21aa5ddc0f50331 0xec25dec867173e 0x1d225dfc66f12ba 0x21ac5de89411456) (w 0x19742b9868a8e93 0x165c27185989457 0x2f060aa8396977b 0x65259dc47b1675)) (q (w 0x1a2a5e1c0bd0172 0xfbc4a04bc59386 0x2f2620184fe978f 0x2cd25e5c9ed09e1) (w 0xd2c1da4bcd86ba 0x2f460b58b76979f 0x168251ac0b31469 0x81c18045a18412)))))) (q (q (q (q (q (w 0x91e10182468603 0x168a332c5b30cc9 0xf3420845a38412 0x10261e684088823) (w 0x9e217fc20705fd 0x81413e4279840a 0x9ee102827a84fb 0x912265c3d10995)) (q (w 0xf3420642458406 0xbf610382fc881b 0x183213fc20504fd 0xf3c223460d8b62) (w 0x260e1e78982888f 0x17ca2f8c5af0be1 0x16bc2fb45f38b5e 0x17d62d785f48bef))) (q (q (w 0x2a9a4cfc207133d 0x80c5284aa78756 0x2b1e2d98ac694a3 0x2a0a54bc3d1152d) (w 0x8245714a838b66 0x102e1e6840a95c7 0x1782599c5b31665 0x16ac32a45e18b4e)) (q (w 0xfde1e283f68cab 0xbaa21ec3c70879 0x7ec11542eb83fe 0x12e61e484b88457) (w 0x8b2117c1fb045d 0xf141fa422d83f6 0xfce1e283f287eb 0x12fa100c2010b3d)))) (q (q (q (w 0x16c431944bf81e2 0x18ce07c8b728b3f 0x2412511c8051445 0x81c5704a95952a) (w 0x2bde1e78af695c3 0x2c7259bc575166d 0x285c5574b1d8b56 0x9c60fe8270955f)) (q (w 0xa512ca3d1449 0x1a9400146a38d46 0x1a6e34d80028d4b 0xa34ec69d0005) (w 0x1b1410640038d3e 0x1b16363820c8d3f 0x832363c6cb0419 0x1c1c1ec420d8d9a))) (q (q (w 0xf6638583d88d97 0x1ad2359c7750d65 0x1c0c35b46b58e7e 0x1b363be87108d6f) (w 0x1d9a368c77d0da1 0x1dfc34d47038efe 0x1b163bf86c48d37 0x1a72365c77f0d95)) (q (w 0x1dbc384469d8ede 0xe3ac80028e0f 0xf62363c7590d8d 0x1cd435843d98eb2) (w 0x1c2639a87148d63 0x1c32351c7350d45 0x1bdc36b470b8e6a 0x1ba637b86e88daf))))) (q (q (q (q (w 0x5a352c6f70d49 0x84c00b42038406 0x82610480168427 0x5a0fcc1f9002d) (w 0x81c00b4205840a 0x8461088016840f 0x5a37bc82d002d 0x1fe400b470d907a)) (q (w 0x1c5642080168e23 0x5a39ac84d002d 0x1f5c00b473f9092 0x1d9e42880168eb3) (w 0x5a3b7c845002d 0x2411040178f16 0x3e00782208013 0x882009c0130441))) (q (q (w 0xf2c1004221905e 0x233c41f42018b4a 0x1df61e985a08eeb 0x2b8a2d1c5ad0b45) (w 0x137c599477f8b5a 0x8261e982088f17 0x1bda0fcc82b03f1 0x233438646f78786)) (q (w 0x88646782208e1b 0x1c422cfc45d0b3d 0x234c38a4711900a 0x1cd646f87348e2b) (w 0x1d6239fc8db0e7d 0x238c3b347598fc6 0x1dbe46b876e8ecf 0x2c7200bc797002d)))) (q (q (q (w 0x6ac5a547d783fe 0x20ae5e589728ff3 0x19aa416c32f133d 0x1394564482f875a) (w 0x158c323854f1662 0x168443283e90982 0xa4121483d90b6 0x3c0048206907f)) (q (w 0x21161d183b09083 0x186a424c07910b9 0x9ea426c49d091a 0x2ec56e485180b6) (w 0x2fc1cb48cd800e 0x267e38083b2919f 0x1a42564c6a30dcd 0x2c762a78ae388ae))) (q (q (w 0x110c2aa4b338aca 0x3a44f084f29697 0x14242a081d30ff6 0x21342cb85931752) (w 0xf9417382f710a6 0x217c25a883d0aca 0x20aa426c86f0986 0x21ac42e83ef16f2)) (q (w 0x2dce433849d091a 0x2de633689ed09e5 0xce44298ba901d2 0x4d40e981290ff6) (w 0x165c2c985090a82 0x2134324864f16e6 0x15941f2885b0b42 0x2ccc261885f096a)))))))) (q (q (q (q (q (q (q (w 0x215241ec86f107a 0x21a441e884d8d0e 0x2dce0e98540907b 0x20f45d4c6571619) (w 0x2f2e3798326907b 0x1932582c4dd1609 0x21725e9c64909be 0x11a45984bd58c2a)) (q (w 0x216c43283e90ac6 0xfa4260883d17aa 0x65a5ebc85b10ca 0x78c2cb4bd982a6) (w 0x2f762bc849f17b7 0x19ba5efc1070331 0x28ca4aec3b512ba 0x2f8600780130012))) (q (q (w 0xefc1bb837105a6 0x2bb25f1c865077a 0x3fc19c4aed85ce 0x171419b4be585f2) (w 0x21a45e8884c8b8b 0x12342aa885d0f1a 0x2f5c2b2849f08a6 0x2f9e303869097a3)) (q (w 0x1fec3c686151091 0x20f42a081d303d2 0x15942c9859707ca 0x28ca41ecbd717a2) (w 0x2c72424c1030216 0x2f5c2b2883d0986 0x2f4612b8336907b 0x50c5f4c4b50aa5)))) (q (q (q (w 0xe5a5f5cb2b09e6 0x114c2a74bed85ee 0x2fbe2b28b930986 0x21325f8c0db1641) (w 0x21a45f887fb02d6 0x14dc3da819d0286 0x165c2c984b50a12 0x115c22e854f0aaa)) (q (w 0x20f45f7885f1756 0x2de241ecbd70aca 0x1c6c236484d81ba 0x137c347471b8c3e) (w 0x2f5e06e84f296f3 0x6625f7c6030c3d 0xd4c4264bf381aa 0x2fd63af866c909b))) (q (q (w 0x2fe63948bf78ee2 0x17825fdc1d916ed 0x6623a8c6c50ea2 0x1a0c4344bfd820a) (w 0x2dfc05b8a3297ff 0x153c2a9805d0a06 0x1af431d87729803 0x154a3b9cb2b17e2)) (q (w 0x2ffc4364c038286 0x1892602c83d17ff 0x2332603c3b50d56 0xb9c1cb48cd8182) (w 0x2d02605c1431813 0x19743234c0d86ce 0x2f864328be0981f 0xfda608c9fb09e1))))) (q (q (q (q (w 0x9542f043f78042 0x304e07b85028bc3 0x15fe2be857f07d1 0x19aa60ac1c30761) (w 0x177e2ef8625049e 0x1e3460bc2dd077d 0x6740e181c110ae 0xddc1b88be09833)) (q (w 0x307618f813c9837 0x13d21fbc3f708d9 0x19521f8c3f1003a 0x191a60fc66f061a) (w 0x19a2610c65d097a 0x197c3244c1f983e 0x1c3c03f86a49847 0x1134225846c984b))) (q (q (w 0x14c00e86a48897 0x29c25c401d88da 0x215a613c4f109ea 0x1ed40ce81bd17c6) (w 0x743934be39832 0x13c427a80a70972 0x30a622b8446814f 0x178633485e10cd9)) (q (w 0x6f4615c3bd10ad 0x1ccc2b04c2d833a 0x3ec28345618e0e 0xb741e04707880e) (w 0x11b4029843c8e67 0x10f622c809480a7 0x30b442b8c1b0f69 0x2dba616c1bd036e)))) (q (q (q (w 0x207640e810701f6 0x2525b7c4c31801 0x26d42c24c0188c6 0x13c34b4c2f8762) (w 0x30ce11f833e9863 0x14e029801d0e31 0x1fea38cca350279 0x28443fd4c359732)) (q (w 0x2b8c5984c3781d2 0x11a442d8c398a9e 0x30f657184469877 0x35461fc6c3031d) (w 0x310e02f83989883 0x3a442982f71865 0x1fec0d28b2101aa 0x50c0b0816b0fb2))) (q (q (w 0x21545198c3d0aaa 0x132425a88690d0e 0x183c1738b169867 0x44c0ce81d1039e) (w 0x66c0cb839d01aa 0x5bc6218554962f 0x2154521885f1866 0x30ec23488690d0e)) (q (w 0x262c2c14c3397fe 0xcdc23d83411317 0x192c2e6886b0c9e 0x30ee17b8b2d0c1e) (w 0x1fec0d28b231731 0xcaa622c14302d6 0x177c1a3822d05d6 0x12e426785e10cda)))))) (q (q (q (q (q (w 0x1c9c3a986e50daa 0x11ac35280030d46 0x13cc1f884f5028a 0x1ca4520895b031e) (w 0x1cec39c86c30de6 0x3a42c287410e6e 0x13c58b87fb034a 0x111c02f8005001a)) (q (w 0x30ec4298c450ab2 0x21bc234881b10b2 0x16d431b8a4310be 0x156c343885517fe) (w 0x21944fb84130ada 0x30cc2b887d910b6 0x17c22343f190d2 0x177e5d0858488d7))) (q (q (w 0x215c5368aa70769 0x6540ce81d1039e 0x37407487b50ff6 0x1c0439484f301aa) (w 0x11ec2c187410e6e 0x2fb4307885310d6 0x156c1f884b50a92 0x21a434388551866)) (q (w 0x2ffc521885f10de 0x1786343886887e3 0x1684596475390aa 0x2d8c4294b1790b6) (w 0x1f643fd81a5162e 0x154c0a1816102d6 0xfc43a9886707de 0x2e8642f8a4317fe)))) (q (q (q (w 0x9ea3a9cb170ea5 0x133c4b94b1780be 0x1ca44ad80a709e2 0x160c39b87390f02) (w 0xe5a619c3ef08f6 0x310c2234c4782c2 0x215462285591893 0x15b42b887d90bc2)) (q (w 0x156c234875310a6 0x290c5ff83f11742 0x310c61e475390be 0x30925d0c4690aaa) (w 0x1624225855d08f2 0x2db40d280e10b0a 0x28cc3ec87fb0032 0x2e840b7816102d6))) (q (q (w 0x218c434868710aa 0x1b0c264881b10b2 0x1ce4396871f0e62 0xfbc25a84f10e56) (w 0x290c3a98bff10ce 0x1f62225c85f07e2 0x1614435857117c6 0x1ce4225855b1866)) (q (w 0x1d4c25a84f10e56 0x18dc1f8886707de 0x21bc40d885917fe 0x14121f8ca4310be) (w 0xffc282444b880e 0x2ffc2618c388ea7 0x2db61f8846910b6 0x1db449e83d7183d))))) (q (q (q (q (w 0x93c18686a70eae 0x18944b9866f050e 0x1cec39c8a4112b6 0x93e2eb85831702) (w 0x2d6a143c9b9031d 0xd4c193430d8de6 0x1d5e17382f710a6 0x1d5c326860f0b41)) (q (w 0x30642c287410de6 0x141c29480d50f6a 0x24f62ad885b09fe 0x5bc4dccc431565) (w 0xff42d0864d132a 0x24f25adc4c307fe 0x27dc5ad84ff0a12 0x130c437886510b6))) (q (q (w 0x219c61d8852927b 0x192c32789730b16 0x6dc379895b0eae 0x160c3da87410e72) (w 0x141c284852901aa 0x162e23d855b09fe 0x2e042fd85f90e91 0x11ec40d8863049e)) (q (w 0x93e43588670bae 0x1d2438d85f910d1 0x28cc0b78ab30872 0x219c2eb824f1766) (w 0x162c1f583ff07fa 0x11ec4fb85710fb2 0x18dc261893d10d6 0x156c2f0885517fe)))) (q (q (q (w 0x21bc432885b16da 0xbcc324424f87e2 0x5741cc43f18cbe 0x155405f84ca8b17) (w 0x1d2657385968bc3 0x13c23abc3ef09e1 0x304467481b896a 0x2142467c4cb10c7)) (q (w 0x2d6e1cb893d8516 0x128e2c984a31809 0x21842b38af91809 0x30144304b6d849e) (w 0xd745cb4ba1849e 0x188c3b28701076a 0x21844378857127e 0x2fec3c6819d049e))) (q (q (w 0x2ece2238554972f 0x2cc4265800d017e 0xf7c234885b17c7 0x2e5a5fdcba107c2) (w 0x11d45b686910c06 0x12943c684a310d6 0x2e845fd85210b26 0x21842b3824f10c2)) (q (w 0x2eb42794b97849e 0xcda5d0c5090a6a 0x2bc0694bad85ee 0x2c32057c13f0282) (w 0x11ac1ce4bfb8c8a 0x30660b5846b8aaa 0x2fc4235c14308d5 0x12d45fd8c190ff6))))))) (q (q (q (q (q (q (w 0x21a434388551662 0x148429a885f0f6a 0x11a442d84a30a12 0x21845cb883d07be) (w 0x128e5b6819d049e 0xf7c5988bfb1831 0x21545bb885b107a 0x12943c688690d0e)) (q (w 0x2e5c41e84690b26 0x188a5bbc24f10c2 0x256c520866d130a 0xd741da86fb0dfa) (w 0x1e3442b893f08fe 0x26160ce81d703b2 0x12d45f88bfb08d5 0x6741ef885b1662))) (q (q (w 0x1ed4290885f0a12 0x1a1c42a883d0a6a 0x1ed44c287fb10d2 0x21ac5bb85090a6a) (w 0x20f443784690946 0x2db41278861172e 0x93e12788610ace 0x2982235c6a70ed9)) (q (w 0xda41dd407f80fe 0x26160e481968947 0x2db63ec815716f9 0xc025bbc6070d15) (w 0x2e5e19f833d062a 0x30b40de89c710ad 0x149c28e83e897f7 0x112e085844a8a3b)))) (q (q (q (w 0x14c629c853107d1 0x12d4601cc031731 0x30961bd83c09833 0x251e271845b128d) (w 0x19fa2f0c5e10a9d 0x56c2a94c2d86f6 0x198c1b1867a9867 0x30ee331868e9873)) (q (w 0xbfa61ec073012d 0x31161ca8399017a 0xcfa625cac71879 0x179c5c74c4d85ea) (w 0x3146021813e989f 0x214a602c3e11809 0xdb41be87b501ba 0x31560ce809498a7))) (q (q (w 0x193262bc42709fd 0x26d42c44c598992 0x317639e858698b7 0x153a62fc0d9031d) (w 0x2eaa630c46108ae 0x180c5c04c638ada 0x27dc4358bab08f6 0x216c2ea84310bc6)) (q (w 0x1472632c50910ca 0xfa2633c4c318c2 0x315c4fb4c6988b6 0x219442d8b6f0986) (w 0x14746338c6298af 0x319e0b5839898c7 0x3a45f087fb1342 0xbdc429832718a6))))) (q (q (q (q (w 0xd0432b82e7062a 0x30ec3058be098d7 0x216c4fb83e91756 0x17345774c6d90ca) (w 0x14e43da80dd10a6 0x13cc06a8c5318da 0x192432584b509b6 0x1cdc379872918d6)) (q (w 0x217c32b85090e82 0x314e42d886518c6 0x160c23d860f10d5 0x19ec343885518a6) (w 0x195c284886118ca 0x314e434824f17fe 0x314c632c55b0d1d 0x314e1278bff0cae))) (q (q (w 0x2eac303894110d5 0x16e44fb83e90bfe 0x31ac33d85d50862 0x1c7c3a5868710aa) (w 0x13c4398872d0de6 0x191c32484b509b6 0x314c43385a107de 0x195c4348c6310be)) (q (w 0x2ffc432885b0a12 0x24a629c861049e 0x2c043fd4c6d80d6 0x6740de81b10fb2) (w 0x31c6301868c98df 0x6f462e4b819702 0x15c430187d90c3e 0xdec42b868f0d1a)))) (q (q (q (w 0x217c5c085130f6a 0x19f4430847b18ae 0x314c32b86790baa 0x1a325c0c24f17fe) (w 0x181c5d54c578c12 0x317626089f707d2 0x178c2f485a10c8e 0x219442d8b8110d6)) (q (w 0x2ffc62986570cf2 0x2ffc32b8c65049e 0xbdc5ca4b81849e 0x3196002810c98a7) (w 0x19e421685670b25 0x2ffc41e85330cae 0x17ca127cb81049e 0x2db43fd4b8184c6))) (q (q (w 0x6625b6c1ab036e 0x1fec5be8b65103a 0x178240ec19d0356 0x198456a4b65887e) (w 0x137c1f44b7d87c2 0x2f5e2898bd698e7 0xfa25eac24f17a9 0xf945b24c75954a)) (q (w 0xbc015813c98ef 0x1cf43114c79881e 0x31f62bf855498f7 0x13cc278802307e9) (w 0x31fe3c586928047 0xef24b5c96b0b09 0xaec3534c8183ce 0x32161da8c83856e)))))) (q (q (q (q (q (w 0x29b260dcc1b1901 0xef2643c341077a 0xda41de4c8983c2 0x323626186469917) (w 0x217442d86150b42 0x2ffc4378657049e 0xbdc61b8852991f 0x1a1c279885501aa)) (q (w 0x16843238649096a 0x216c39b872917aa 0x2af261bc8690cae 0x151c347445588aa) (w 0x30aa649c6571923 0x1a1c42a8c6b18de 0xfac27887310de6 0x192425a8c9308e6))) (q (q (w 0x11d45ea85a10c8e 0x30dc2c28583033a 0x195c4348c8f10be 0x93c42e885b10de) (w 0x2c9a615cbff10c2 0x1ed422287fb103a 0x217407e88490212 0x160a424c0d5049e)) (q (w 0x2f42a94b2788ea 0xefc16889a8986f 0x215c3c68c6b877a 0x20745d284890f6a) (w 0x26cc2c28583033a 0x25cc343877910aa 0x21a42d086470c9e 0x219c435885b0986)))) (q (q (q (w 0x1ed40e887fa903b 0x29b464380dd01d2 0x12d417b84f310a6 0x215432786470c92) (w 0x256c34389730cde 0x175c39b87390e52 0x31bc635885694db 0x1ed43c6868710aa)) (q (w 0x160c0ce8b6d0912 0x21a42d08a6d0b0a 0x2f54433881d10be 0x2ffc430885b1856) (w 0x40c281481d90d6 0x19643234ba5898e 0x2154544868e9857 0xc545f089a10d0e))) (q (q (w 0x2f542d086470c92 0x195c33e8b0f10d2 0x14245ff885b10de 0x2a4c5b74a89903a) (w 0x290c432885b1276 0x20742848a890cce 0x2ffc430824f10ba 0x2076127885d0c22)) (q (w 0x2a2634f80a90d2d 0x2a4e1ef83e50a75 0x1daa5f0c65d0d1d 0x1cf42c44c6f8e16) (w 0x1622647c61f190f 0x13246194c958a22 0x2ec65d885889867 0x183264bc45d07d1))))) (q (q (q (q (w 0x25a45314c9987ca 0x21243fd8853031e 0x28cc283810701aa 0x151432780bd07f2) (w 0x168461086470c9a 0x50c4b287b50c2a 0x28b42a9886f087e 0x130c2848c630a9e)) (q (w 0x2184432885b16de 0x21745ff881d0ab6 0x1cf43124849849e 0x2dbe2448aff14c7) (w 0x290c64dc6570d1d 0x5ac61a88529487 0x30d62a98b2d0286 0xfac239854d072d))) (q (q (w 0x30d425a86451056 0x16243bd84750d86 0x1a1c536897310aa 0x1a3c327865710de) (w 0x21a42d0861110d6 0x217c5ea88671486 0x217442d8bff1092 0x20742ad8861049e)) (q (w 0xefc1bb82e09057 0x1ed442b89c71682 0x1e363c681c1038a 0x6c442b89c71835) (w 0x21260ce8b530ff6 0x1ed2521c19d17f5 0x290c3ec8b6d1092 0x184452187d90f1a)))) (q (q (q (w 0x20742ad882b033a 0x1e36127885d10c2 0x6523dac995072d 0x37419447d981fe) (w 0x130c1fc84fe903b 0x212606a8a109057 0x12d45d084f30ff6 0x21543618729186a)) (q (w 0x25cc343877b0ee2 0x1684435868f0c9e 0x217c30a861110ce 0x20f4299852110de) (w 0x14240ce886917fe 0x27442b385930b2e 0x93c42e878d180a 0x19f2127c86510b6))) (q (q (w 0x30426545a18cc6 0x20f62468ace8f1b 0x1a3224bc567092d 0x31ec57f48558526) (w 0x1164038485d8912 0xb405d820290c3 0x219e083819a90cb 0x802434c4050a09)) (q (w 0xe62521c6390bf2 0x5444104a6d84ee 0x2e861ae888a96db 0x214a5eac42513ed) (w 0x16c1024bfb80f6 0x2db60a98b6c97ff 0x1ff2602c08510f1 0xd746174c1b810a))))))))) (q (q (q (q (q (q (q (q (w 0x2144294c2f8a32 0x52c0a686a4986b 0x15e42ba83e898f7 0xe7c1aa83b0993b) (w 0xaac157820c993f 0x328e0b585589943 0x2082652c0790f1d 0x329e4408013001e)) (q (w 0x329a654c1610731 0x2d0c0f74ca78012 0x139426d86469957 0x32be03c8878995b) (w 0x2ada4fdc9fb12e1 0x7340cb4ab789c6 0x1612659c1551963 0xbcc1ca4cb58ab6))) (q (q (w 0x11ae2358654996f 0x14fe29f83e10a85 0x329a2a1cc6f183d 0x12642cb4c1f9102) (w 0xb5c1bb83c098df 0x32e61b883bc994f 0xe5a65dc2d1077d 0x175c4ae4cbd85f6)) (q (w 0x25ec2de495d8566 0x32fe2eb897b8cde 0x3162660c95b12e5 0x330e43b8821132a) (w 0x3316179865b0c91 0xe52663c1d50781 0x307a664c399017a 0x1952665c37106ee)))) (q (q (q (w 0x1f52666c3090ed6 0x10142394ccf8376 0x334e4fb855299a3 0x2b0266ac31905fd) (w 0x277c1da4ac18202 0x335e05c820693bf 0x15642aa84dd18d1 0x191c18c82fc98d3)) (q (w 0x40450f4cd98c9a 0x140c212840c943f 0x33762628cdb8a0e 0x193266fc4c30c99) (w 0x338626186470632 0x130c67082fd0c99 0x277e1a589de99c7 0x33961d181b90765))) (q (q (w 0x101456684db0a09 0x299e0b48a6699cf 0xc9a674c1010329 0x4043d94ceb92a2) (w 0x1aa41954ced8f86 0x33c62b8818499df 0xce2679c3fd07d1 0x90c10b82590602)) (q (w 0x8945304cf5972e 0x9b417242258452 0x2492114c29d0656 0xc6434642e5947a) (w 0x2f3e1598bce99ef 0xeea36cc6d90539 0x109c2824cf985a6 0x275c1924cfb8862))))) (q (q (q (q (w 0x1ec3ce4cfd8df2 0x55c2b8855499ff 0x132c26e85549a03 0x34162228d03976a) (w 0x341e002800d0225 0x1832684c64f12e5 0xeec3468d0b8526 0xcdc0828cd69a1b)) (q (w 0x89c4854d0f867a 0xfa42608cd29a23 0x15ac5bc8cd29a27 0x66a5bcca9f07c2) (w 0x15d44e84d1581ea 0x182c3484d178b32 0x346e213840e9a33 0x1ffa68ec425081d))) (q (q (w 0x347e449879100f2 0x1e1a690c07b0f4d 0x1e62691c07b010a 0x3496691880700ee) (w 0x11fc3124d27812e 0x323e23d8c8e9a53 0x21f2695c0851015 0x3a42794d119a22)) (q (w 0x20040d787929a5b 0x5243f24d2f915e 0x1fc2698c893100e 0x34ce45088150292) (w 0x200269acd25049d 0x16e269bc8ab010a 0x1ca43a384f10c7e 0xb2c45d45b987de)))) (q (q (q (w 0x2439a463f8f52 0x1a4269cc921001e 0x2269dc6030ab6 0x210269ec2c5057e) (w 0x209269fc2c5057e 0x350644d800f0012 0x912501c1651405 0x2cc2122c2a70c2e)) (q (w 0x4c6a04d438c32 0x35160b383989a83 0x203c004800f0e21 0xcfa6a3c80f0026) (w 0x66a6a4c23901f2 0x6626a5c0ed02c6 0x19b2609cc13026a 0x59c4144d4d92d6))) (q (q (w 0x3042ac4d4f82c6 0x22d41f788ac9aa3 0x2a7654e86649aa7 0x18326aac0410271) (w 0x1a3413d84610c26 0x9ea6abc9a10d1e 0x1a44147860d0c26 0x35666ab83e509d2)) (q (w 0x23c26adc3150729 0x26ea6aec47d0912 0x357e44b816702c6 0x304a6b0c1d30331) (w 0xc042618c1381ea 0x35261b080071a92 0x17d26b1c77f0c91 0x12244b64d6599f6)))))) (q (q (q (q (q (w 0x35a603d88929acf 0x336a6b5c1c11acd 0x5446744d6d8c2e 0x165c22f81889adf) (w 0x58c6744d718af2 0x1564594844699d3 0x219c56082049ae7 0x2b0613b816b153e)) (q (w 0x226bac239067d 0x66a6bbc37306f2 0x1ec3c74d798212 0x296c17f83969af7) (w 0x35fe03d87a49afb 0x1df26c0c28f0d21 0x195c3464d838c1e 0x26c22f80729b0b))) (q (q (w 0x299409b445f8126 0x2996079803f027e 0x1a3c34684610c19 0x1c26c4c31d1b0f) (w 0x362e0c0818308c6 0x2a060068a811ae5 0xef26c6c3790781 0x70442e4d8f9b12)) (q (w 0x2dfc0864d918a32 0x8cc1534d938a06 0xfa26cbc2c71b2b 0x12aa24fc49f094a) (w 0x18be22e842d0c5e 0x29626ccc9f70d21 0x296633d867d0862 0x12be25783df0961)))) (q (q (q (w 0x161a258cd250ff5 0x20144e14d9b88f6 0x175c3104d9d901e 0x12c26d0c2b31b3f) (w 0x124e24984a70c26 0x36626d1c05d02e1 0x182440788050926 0x18d430785f48927)) (q (w 0x3696331868c8beb 0x369e6ad885114b5 0x27da6d4c6130cf6 0x203c4028da90bd2) (w 0x205a6d4cc3b0cc6 0x97c31a4dab8d06 0x14cc57d867f0d12 0x203c40289c31446))) (q (q (w 0x36aa511c5eb0c3a 0x36b64098afb8cae 0x1bcc40e4daf961e 0x20443a08809044e) (w 0x183c2c2851d0ff6 0x18d40e186070c26 0x97c40087af0ffa 0xd041bc837d06da)) (q (w 0x288c405855b0bd6 0x201440789470a12 0x1fec57d867a8ff7 0x1fee2f58daf1026) (w 0xeea40ec6831025 0x2b9c2c94a2386f2 0x207640e881695f7 0x351c3fd8dad0d1d))))) (q (q (q (q (w 0x1a1440b47fb9b52 0x36b634388129b53 0x1fee3fd8daf8ffe 0x255a6d8c4a707d1) (w 0x5842a949578552 0x99c21885f69b67 0x145c42645f78cee 0x144433f88188cef)) (q (w 0x15c039484d8a12 0x10a404d809703c2 0xda419b405787be 0x184430a85f29b6b) (w 0x229428b87b89b6f 0x222c28b87b69b73 0x1ecc28b87669b77 0x36fe1b4867e9b7b))) (q (q (w 0x1f126e0c2390065 0x244a6e1c5110a2e 0x37166e187d30a26 0x371e47b85190f85) (w 0xf026e4c5190f5d 0x37361628dcb86ca 0x19146e7c0c10601 0x5a41014dd18632)) (q (w 0x371c4824dd382ca 0x144c4724dd59b8a 0x28544d74dd78f82 0x159422185509bb3) (w 0x13fc2138b8c8aa3 0x243428987cc9bb7 0x1f4428989109bbb 0x37863be864c9bbf)))) (q (q (q (w 0xc026f1c2bf0775 0x379619e83370172 0x1c2026c42f0099 0x624348805508ca) (w 0x2d0c4db4de78306 0xdcc6a34de987be 0x67c62f4deb86f2 0x3c009876e98bf)) (q (w 0xde41b989191aee 0x37be17883969bdb 0xe5c1cc827719ad 0x37ce2ad85529be3) (w 0x264c3c381c51015 0x221c23d88789327 0x37de02c80729beb 0x37e616882d7183d))) (q (q (w 0x27426fdc5691349 0x16626fec5970a36 0x32c0a04dff9596 0x32be657878e9c03) (w 0x33c2701c47b0b11 0xdd47004cf182ae 0x148455b43758a62 0x3b40798820956f)) (q (w 0xf7c1f2853c9c0b 0x168e1e985a29c0f 0x167a3bfc3d30efd 0xf44432459f8526) (w 0x218602c886090cb 0x34ba665c3671995 0x77465c49939326 0x34be0f38ca69973))))))) (q (q (q (q (q (q (w 0x11526e1cdc31b8d 0x3d47024455879e 0x2ee632e8bb89b8f 0x3332420c0131081) (w 0x3cc5a74ccd8c7a 0x35d60858d749c0b 0x2cc24c8c00b1321 0xf9c5be4e0993aa)) (q (w 0x31761e88c5c96fb 0x2de2634ca9f18d1 0x86c6c74b7987ce 0x296651e8a589b1f) (w 0x2a02532c21714c9 0x87c1ba4a8182ca 0x382e2b58be086eb 0x2f8a112c1fb0449))) (q (q (w 0x1c08a4be393aa 0x88442041118222 0x210630c8d6c822b 0x30ba532c00714c9) (w 0xa3c3064c2f8386 0x383652283ba9adb 0x5c26a0c89b1a81 0x362a707c005000e)) (q (w 0x32600680c902a2 0x9f26c5cabb054d 0xd7c1dd4e1180be 0x38561f785bc9c27) (w 0x90a6e9cdd30335 0x1f6270bc301000e 0x8841014e1982a2 0x6dc3ef4e1b801e)))) (q (q (q (w 0x344c4fb8b4a9c3b 0x3d40ca4e1f8022 0x388e0e58b509c43 0x1922712c1cb0779) (w 0x8e41014e278b9a 0x11fc4734e299a1e 0x175c49c4e2b8f3a 0x175c4994e2d9256)) (q (w 0x4c3b34e2f924e 0x38c64928009001e 0x432719c4df0a05 0x11940394e35816e) (w 0x38de05b839688cb 0x28ec428c851072d 0x159c3484e398436 0x38f616c8a989c77))) (q (q (w 0x1a4271fc0fd0671 0x2a7462b4e418c12 0x95c5d64e438c12 0x1bc14b4c5398a6) (w 0xa9c196839480df 0x3c00982089c8b 0x452723c5ad0012 0x4c1014e4985da)) (q (w 0x3936110800f1c97 0xa7e51d829f0775 0xe5a37ac6c70de9 0xb141dd4e4f8182) (w 0x36ec43d4e5186f2 0x39562eb866a9ca7 0x35460b68d51072d 0x1a9272bc4c316fd))))) (q (q (q (q (w 0x155272cc147028a 0xb5c7244e5b82c2 0xbdc1ca4e5d85a2 0x2eb401683389cbf) (w 0xc743244e6185ee 0x399610d8d889cc7 0x1a3a54eca9d0d19 0x2af2733c78b0a92)) (q (w 0x140c2838a17084a 0x2a7464c8664957b 0x12244b74c999b0e 0x39ae630860c9cd3) (w 0x19fa736c0f90279 0x43a737c42d0856 0x2a72738c5230a6e 0x1e1a739cc990526))) (q (q (w 0x1ec4034e75856a 0x39e630a8d249cef 0x12d46f94e7b9022 0xcf411b8e489be7) (w 0x3413d4e7d8672 0x3a061f788069cff 0xf02053c3ef014d 0x3745344e8383d6)) (q (w 0x9ea534c3530a2e 0x2aca742c28f0c2e 0x11ca743c05b00be 0x41c6764e898a8e) (w 0x4c3d94ced89de 0x1f2400487c9001e 0x3c004876e9d17 0x812746c9190026)))) (q (q (q (w 0x20ca747c0130012 0x23ac009800f0012 0x23b411388789d23 0x3a5634388ee9d27) (w 0x18c433d4e979126 0x1a1c74646318d1a 0x244274dcd411d33 0xeea74ec6830b0a)) (q (w 0x1a0c74646318c62 0x198c74fc0131a72 0x2e1c31885b30cae 0x3502318c3bb05a6) (w 0x7446924b878d0a 0x3a8632b867a9a83 0x3a8e34386851261 0x3a8c44f86831145))) (q (q (w 0x35a66b487909147 0x3a8e343807b0f21 0x2092752c3ef0ff1 0x1a32753c7350d0a) (w 0x18b42cc4ea98ce6 0x164431a43b7876e 0x19d434883b7077e 0xede3188ea90d1a)) (q (w 0x19e4330868915f5 0x8842d88607159e 0xdcc1bc83b70c12 0x17a45c24ea98c62) (w 0x18241108ea90ce6 0xde41b983b70b62 0x287474f43b78c62 0x182472385b1022a)))))) (q (q (q (q (q (w 0x2e16318837306f2 0x287469c86831bd9 0xde41108e47040e 0x226f6c63106e6) (w 0xde41b98ded1396 0x3a6f6cb850c62 0xde45c28ded1396 0x24824e5c63106e6)) (q (w 0x391c7468683191a 0x16bc33c83e70a7a 0x16cc1bd83b707c6 0xdcc1bc89cb0026) (w 0x184c12749cb8c62 0x50c75289ae9bdb 0x26ec41987151b26 0xf4400a87bf153e))) (q (q (w 0xa5c4fb82750016 0x7c4249808d094e 0x8741db837b06d2 0x183c31a8675129a) (w 0x18c434686730c22 0x15c44e582d3170a 0x124e0608d72876f 0x5ac13a83971afa)) (q (w 0xda430883b718ce 0x2e144e58d850c62 0x20ce13f806e876f 0x3a7e3d4807b11e5) (w 0x3a7c3428683113d 0x3aae342892a9d53 0xefc0ea86111d51 0x3643e14ea985a6)))) (q (q (q (w 0x4413f4ead81d2 0x234253829713ee 0x18441df8ea91a4a 0x18c434686730c6a) (w 0x272c6c282d3043a 0xedc6f68299170a 0x26ea046cb850d22 0x9fe00780130012)) (q (w 0xede0dd81b70f05 0x6240c1805500e1 0x1edc06d887a80e3 0x6ac3ce49cb9d5a) (w 0x3c00b4b85834e 0x9fe484827e9d53 0x204a69cc0131a71 0x24b2756c7a500ee))) (q (q (w 0x2062757c88b044e 0x3ace3d58eb180ee 0x130c5948abd0aa5 0x109c218893a9d6b) (w 0x108c215893a9d6f 0x81c2228dda9d73 0x24ec32585c30172 0x11542748b051cae)) (q (w 0x3ad45598eb707d2 0x130c2a98b29153e 0x170e074832889d3 0x16ea582c1d5077d) (w 0x193c57646398c72 0x2ad433589990b76 0x239a576c95b0d52 0x33fc4734ebb810a))))) (q (q (q (q (w 0x3af6136829c99ff 0xeca75fcd2b11cd 0x3cc0cd4ec18566 0xd2c0d483b09d87) (w 0x3c407d82049d8b 0x33fe0ea8cfe9d8f 0x19e2374c6e90ed9 0x22e2764c5b30b5e)) (q (w 0xb7a49fcaa9127e 0xb2c1df4aa984be 0x3b3613a8e5e9d97 0x2f3e1a58a85179d) (w 0x9ea767c0b90a05 0x74c4d54ed18efe 0x2b4610d8ad09357 0x3b4e14a82930131))) (q (q (w 0x202276ac1d9032d 0x217c76bc79b00ee 0x65c0a989ae9db3 0x3b76641876c9db7) (w 0x8be14e801f045d 0x26ba76fc0851011 0x5641cb4ee182b2 0x3b9606a8aee9dc7)) (q (w 0x8be34f86d1045d 0x19f2368c4c91521 0x1e44724ee78a6e 0x16542ba849e9dd3) (w 0x2f745a18eeb8b32 0x23dc3cd87e71ddb 0x6740d881ad0346 0x6a43e188c511f6)))) (q (q (q (w 0x34a615e8d289ddf 0x64e07681510325 0xefa778c377106d 0xafc41b4ef383ba) (w 0x3bce7798cb9058a 0x2d961f2856516c9 0x2d0a77ac3731c49 0x34ec2c34ef7891a)) (q (w 0x29044d98ef98c46 0x23fa77dc6fd0dfe 0x26a77ec8950d0e 0x11745a14eff808a) (w 0x3c0e4e885929e03 0x195c33e856d0a61 0x1d2429685949e0b 0x64c4c78eda8a5b))) (q (q (w 0x3c260ce8b509e0f 0x622783c1c71e0d 0x14bc24f4f0b89ce 0x2392786c5950b2e) (w 0xdc45144f0f8c32 0x3c4618e868e9453 0x2fba789c47b12d9 0x193c2c9868b08ea)) (q (w 0x2144724bef8a12 0x3c5e03b879a9e2b 0x26da78cc3730779 0x15e456749b7959e) (w 0x195278dc5970b32 0x2c143cd47698ed2 0x3c7e0f3809a9e3b 0x3c86041807d0d45)))))))) (q (q (q (q (q (q (q (w 0x20225edc4a917b5 0x7b46374f239396 0x3c9e03d879a9e4b 0x165c2ca8f010d21) (w 0x270c2ca4f018ace 0x3b9e1bd8ee69e53 0x2eea795c5a30ba5 0x12846d84f2d833a)) (q (w 0xb6c16a88369b63 0x3cc618e868c9e5f 0x2e02799c0ef135d 0x2e065038ea10862) (w 0x198c2f984310cf9 0xbbc6114f359872 0x3ce606a813c9e6f 0x19ac33784d30ca9))) (q (q (w 0x179429c867e89a7 0x2d0c2c94f3b86de 0x316617c8c589e7b 0x20be2eb882f1b3d) (w 0x1f9a79fcacf0b29 0x184478a4f4183c6 0x3c360f48f0c9e87 0xec27a2c06b0311)) (q (w 0xd343ed4f47869a 0x2b2656482ea9e93 0x93a7a5c2b114ed 0x9dc2c54f4d80ee) (w 0x3d3e03b88008b17 0x53a605cc0b064d 0x2a40a7c69d0d72 0x1ae60b7839c8d3b)))) (q (q (q (w 0x13da7a8c28f0731 0x2b227a9c3c50792 0xed2054c1ff0152 0x155a564c3490572) (w 0x1cdc21c87291036 0x2e627aac58916ae 0x1a727abc0e913e2 0x1bd41d4469d80a2)) (q (w 0x1bd604288ee8753 0x2141274f59849e 0x3d761f78a749eb7 0x34b27afc0430279) (w 0xe47364f618e52 0x3d8e69b824e9cdb 0x2c6a7b2c0770f4d 0x1dc3c24f679732))) (q (q (w 0x3dae28887aa9ed3 0x35743cc847b0f4d 0xeec14583989abb 0x122428889369edb) (w 0x23ca7b7c5870b0a 0x3745434f71810a 0x10c429e4f738696 0x3dd633e867b09c6)) (q (w 0x9ea7bbc06d07d1 0x30143fe4f798022 0x29ac5d087b69ef7 0x29ac55587ba9743) (w 0x272c06e87ae9557 0x2b0c3c94f7d89de 0x3dfe04287c09587 0x3a3a7c0c085102d))))) (q (q (q (q (w 0x1a32747c221001e 0x1aac3104f838b62 0x19b454785849f0b 0xd5c1d3820c9f0f) (w 0xacc4af83b306b6 0xb5416d81149f13 0x3e3603b87a49f17 0x35327c7c3090151)) (q (w 0x3e46348864f0ab6 0x23ca7c9c9f71935 0xe527cac8ef0d06 0x2147ca485190a2) (w 0x34e64908d389f2f 0x1e3a7ccc0851d21 0x3d2a7cdc7ab069a 0x2c5c2ab4f9d936a))) (q (q (w 0xe5c348878b1ea2 0x32a42b881610d1e 0x11ec77d895e8aaf 0x21440a4f518566) (w 0x30a602f8c289f3f 0x24d27d0ce4910a1 0x3e964978fa38d06 0x2e427d3c0851039)) (q (w 0x80c19b4fa98566 0x3eb601c80969f57 0x1dba7d7c6831231 0x24ca7d8c7350d06) (w 0x366a7d9c9390d06 0x34a39ecfa90e7a 0x28d27dac0b109da 0x26d44af4fb789da)))) (q (q (q (w 0x157438749b59b36 0x2143ff4fb98abe 0x21474a4fbb9126 0x36b67dd8dad1d2b) (w 0x224a7dec0770f21 0x8dc6f24fbf810a 0x1e243cf8980846f 0x16ac2d386688f13)) (q (w 0x3a5674a8fbe9f83 0x1e43ce4fc3849e 0x3f1e4ee85c29f8b 0x252531ca630b0d) (w 0x14c42478fc980da 0x6c47e383b4891f 0x3f3613a83989f97 0x3b827e7ce491729))) (q (q (w 0x39241cb4ee182ba 0x240098ea89fa3 0x3f4e06581369d53 0x3eaa7eac077002d) (w 0x96c19e4fab840e 0x3f660708f209faf 0x32d2628c36b18a1 0xbd47714fdb9366)) (q (w 0x5740ac89ba9dc7 0x3f7e18380a89fbb 0x1e127f0c0610129 0x8427f1c1bd038a) (w 0x3bc3884fe5847e 0x1df411f82089fcf 0x295652a89989fd3 0x3fae3c08729014d)))))) (q (q (q (q (q (w 0x19ba70ac2271c29 0xe527f6c34d0a22 0x1fd27f7ce8f022a 0xd3447a47f59e92) (w 0x4c3ac4f4990f2 0x2d527f8c00f0012 0x15c43484ff382a6 0x24009873e9feb)) (q (w 0x6f43f24ff7801e 0x246c46c89809ff3 0x96c41f4981908e 0x3fee2f58ea0907f) (w 0xcaa7ebcfd7027d 0x190c33d4ffd85ce 0x40060d287de9fff 0x400e45b86831175))) (q (q (w 0x3a3a802c15d1051 0x3e646a350078516 0x40260d287dc9f33 0x4526a0c1e71a81) (w 0x402e4e68c9905b2 0x240c806c68311fd 0x40460428812a01f 0x2442809c0851021)) (q (w 0x3a6a80ac90d0d06 0x3a8c6bf5017929a 0x229434389329aff 0x6940d787849d47) (w 0x406e10d8d86a033 0x21427cfcf9f11e1 0x39d440a501d822a 0x407e0f383be9ceb)))) (q (q (q (w 0x2212810c5e30ef9 0x225a811c8710d0e 0x409e48690258d0e 0x1c6607e87191c7d) (w 0x40a610b821b05c1 0x1e1a399c1e70e65 0x2d22667d019199e 0x3f14405502b834a)) (q (w 0x40b60d087e89f8b 0x2052817c65f1b0d 0x4a419e4f659eca 0x40ce7ba868ea063) (w 0x40d60d881ab0f75 0x40de0d881c30f5d 0x1e0a81cc15514b5 0xb44745503b80ee))) (q (q (w 0x40f60d781ab0f06 0x40fe0d581a50f59 0x40fc3d781b70fa9 0xeec16e81f0a07f) (w 0x1cdc65a5041877a 0x247648e8ff6a087 0x23d27fbc3ef1251 0x214822c7c10a32)) (q (w 0x36a66d487fea08f 0x1682824c1e11975 0xb4458245a186c6 0x39247478394a097) (w 0x7043cd504d939a 0x1e84754504f8f86 0x1eb40e08784a0a3 0x175c45a43b7876e))))) (q (q (q (q (w 0x415600084b8a0a7 0x161c822847b12a5 0x1eba4a9c5810b0a 0x1e0a82bc1af0382) (w 0x415e82b87870356 0xe6282cc3650ec1 0x214455505b82aa 0x417e1728114a0bb)) (q (w 0x36da830c1151439 0x36de7508a070862 0x326a831c08511d9 0x3efa832c6571eea) (w 0x16048328f710d0a 0x3dc61b484ef0232 0x228c7b883691b6d 0x24bc34388a09b6f))) (q (q (w 0x419e67c8e9a9ee3 0x7c24b5c55b12d5 0xeec16882931fea 0x1ca45f55069877a) (w 0x2b4c3bd87710d86 0x2fae06d868f0c9e 0x19bc69985d71471 0x1ce4361895b1656)) (q (w 0x156c2b885850e82 0x3a6c834834117d6 0x6ac08c85811d46 0x18543be8f370a26) (w 0x34ce6db8e950c22 0x228a6dbc21b1c85 0x18543be4d339a66 0x3b442ad8d809c87)))) (q (q (q (w 0x12d439b8b2d0b0a 0x16c5958bf10d76 0xbdc72f83970286 0x41026c0c5130356) (w 0xe5c747816106be 0x2346db8e49072a 0x36047cb5041939a 0x39741704f979a66)) (q (w 0xda42519069172a 0x41a47e7506b939a 0xd404b506d939a 0x1af423a86b3023a) (w 0x7c40a18b2b168e 0x35b41df83991952 0x326473982950c16 0x41b41a0835f153a))) (q (q (w 0x36c28981ab20d6 0x18542c081192082 0x34cc6c082991f2e 0x2346db8fa0806b) (w 0x13240874d33939a 0x2e8c19c864d046a 0x1a1c4934f9786ca 0x39ac3484fa1913a)) (q (w 0x37440f885712083 0xef41dd8d8705ae 0x1df47cb906b842a 0x160474a86150c22) (w 0xd41b284ef0232 0x2de43c64e959146 0x5842b88db3072e 0xef416b81f10f1b))))))) (q (q (q (q (q (q (w 0xd9474a8d810776 0x4642c084ef006a 0x141c0188cda806b 0x25d44a94d81867a) (w 0x153c0a1855b031e 0x3a562e6864c92eb 0x17047ff4f979b6a 0x36fc2e3893a9fff)) (q (w 0xcf42e885068b8f 0xccc27d85d2a0db 0x3ffc64685c70ce2 0xcda2e3c4c31f2e) (w 0x25d42ac4e959d2a 0x63c0428d3092eb 0x3ffe0a182869f2f 0x15122e7c5cf0a0d))) (q (q (w 0x17343be506f87ca 0x40c0858208a0e3 0x2ca42218b24a0e7 0x23cc23e87a8964b) (w 0x2e5c0188cf4a0eb 0x85c11b48cd919a 0x33d61768e38846f 0x386a71cce5d0775)) (q (w 0x386e71c83371416 0x14122fbc5f70ba5 0x337c77e4e398806 0x3cdc833832f20ef) (w 0x266c6cc50799b06 0x266e30482d30c6a 0x24144718e311aca 0x315a718c08d124a)))) (q (q (q (w 0x3a6c1a086091f22 0x193c62b4f91a0ce 0x4540048adca0cf 0x360c79b899b20f7) (w 0x183c0468d65142e 0x41e47c88e309337 0x38f46c18f370c1e 0x38c62a486909acb)) (q (w 0xe5c02d827b0c12 0x359417b8b2d072a 0x392a6b2c2991b06 0x392e00782210012) (w 0x6ac01a8d651145 0x3e4471e8d329f23 0xd40d582991aca 0x34cc30890469a67))) (q (q (w 0xcf2699c119011a 0x3a842e490650b8e 0x154c02e8cd68b8f 0x27542618e9512ea) (w 0x16142ad810b01aa 0x32247cb86bb0e6e 0x185406a8f151a4a 0x34326b2c5810b8e)) (q (w 0x30846e8854507be 0x173478a850520da 0x359419c833d0ba2 0x174630a85810b8e) (w 0x344c5638eb9012d 0x192c168806300ba 0x391c4ba8b2509fe 0xf4c2d685cb20e6))))) (q (q (q (q (w 0x35430a8cdf0986 0x2c9623d8e9680c7 0xcbc78a80631a49 0xd941b4835f0c2a) (w 0x30842a240638ba2 0x140c28384250b96 0x16041b48d0d8986 0x18542e880631e2a)) (q (w 0x34cc01a81ab0232 0x174614c861a80c7 0x28dc834906b0229 0x361a6b2c4c319be) (w 0x359477e485590aa 0x35962c0877d1e6e 0x3594197877d20ed 0x18c69980350232))) (q (q (w 0x141c21285449acb 0x308432b8dd18a06 0x1df477e8c8d0986 0x3e4632b8a589d2b) (w 0xd408c85811d29 0x1e42031cd6500c6 0x229444e88a11ad6 0x3a562618dd09acb)) (q (w 0x281c751506b9842 0xda4751506d8a12 0x228c031851920da 0x2e1e5c38d3880c7) (w 0x80a836c5d711d9 0x199283bca2d13aa 0x60a719ca831c66 0x218c6e8507983c2)))) (q (q (q (w 0x2394460823f0406 0x63c06a808515de 0x156c2c287410d86 0x3a146ac86911b0a) (w 0xe5c02d81430b02 0x1d9a83ece5f05ee 0x14646ea8ba50896 0x3a1483e8d850a12)) (q (w 0x4642c082990c36 0xbdc1cb805b0356 0xa3c718507d9cbe 0x1df413d8b2d20ff) (w 0xe5c02d907d0c2a 0xd414c82f71cbe 0x386a83ec0631a66 0x42c0818d2505ae))) (q (q (w 0x39f2840c29919ea 0x128c78a908120d2 0x39f64e6858106d2 0x38cc840cabd0d1d) (w 0xcbc733900f2107 0x182c14783950732 0x39cc64c8a9d0776 0x33d44e68e7d210b)) (q (w 0x5e43484e7d8532 0x7c414582930732 0x39f42e850879c92 0xcf412b8e489cfb) (w 0x42264e683bb0672 0x39f2845c36520f5 0x18c69980350232 0x386c8434e7da0fa)))))) (q (q (q (q (q (w 0x128c1b489cd172a 0x3de41cc4e1b9916 0x3de64e681790afe 0x18342cf845708e5) (w 0x149c27d8f790d22 0xb5c13181f11b7e 0x42c0818e1b042a 0x322c67a86150b02)) (q (w 0x41a48444e1b8946 0x16041b4900f1c36 0xa644e68cf5210a 0xd408c8d3320fa) (w 0x36bc01ace7d00c6 0xce405b8bfe80c7 0xbdc7308397072a 0x18c5ffc81d100a))) (q (q (w 0x16e439b4d33806a 0x25ba2dcc47b0b12 0xa2c32783bf033a 0x20647668e5f1aae) (w 0x205430a880708f6 0x386e4098dab0c1e 0x397c596907f072d 0x1df46d58e7d85ee)) (q (w 0x351c28c88131c36 0xd7c1b483651032 0xd40318d330682 0xbc27d840a806b) (w 0x102e30a8f7e80c7 0x40643d08cb91d51 0xa4c1704d33835e 0x386e01a903a9b57)))) (q (q (q (w 0x175c24482b50c49 0x3b3620282429d53 0x1c627bcc0310485 0x140c19e84bd04b6) (w 0x385c6f24f7f81fa 0x412481d4e17972a 0x40661af83651d16 0x32243c180770f5d)) (q (w 0x1ebc80c8c0d006a 0x1f32606c035181a 0xd480cc7b90d0e 0x3e448188c24a0d3) (w 0x30961b38a071702 0x40c647a80790f55 0x170432383d11f25 0x3a8432b8c250bca))) (q (q (w 0x18446924c2586ce 0x3a8a399c7331f27 0xd9c1728733184a 0xd9c399507da0d2) (w 0x18546d64733a0d2 0x1a1c64087a49b5b 0x41fe834836700ee 0x1e42842c2b516dd)) (q (w 0x175c28890851902 0x41fc450889d112a 0x1ccc83e906906ce 0x2f5483b4c819b5a) (w 0x130c56685070a06 0x2f5650b86871232 0xcf47bf8ecd0a09 0x2b3483b4ecd81fa))))) (q (q (q (q (w 0x2f5444d84c313ee 0xcf417c8ecd0a52 0x320407e8a171c7e 0x303414c8dad0c36) (w 0x1cce399906906ce 0x1ccc44dc19d0779 0x1cce451906906ce 0x18c61b386311849)) (q (w 0x2062399c7331b5d 0x1fac7f84bd59d52 0x308c5058e8e981b 0x2eb472f8c530b9a) (w 0x32061dd89cd05ee 0x36b64e68cf91f9d 0xa1c00b84890e7d 0x366271fc0d501f2))) (q (q (w 0x90c55f800b1cde 0x186c0b78e3f067a 0xe642ad81430a96 0xa2c3488a9d05ea) (w 0x40a41708dab1416 0xa646408e791b5a 0xef40ce83bb139a 0x39ca640c7331c36)) (q (w 0xef484481291b7e 0x2eb41318215042e 0x320416c8e1b04ae 0x3a2a640c7330776) (w 0x79c16882d719ea 0xa641dd83bd1902 0x1df2640c733006a 0x1f42205ce7d0816)))) (q (q (q (w 0x3a2c3e6840b0d06 0x32041af836706ca 0x2ffa205c733006a 0x1ccc01a87af06ce) (w 0x11147d540358816 0x377447f440b879e 0x3eac11f8d0e8e67 0x32066b287b897ff)) (q (w 0x130c0b48a371d69 0x37760b287d89acb 0x386e3d5807b11e9 0x3ed2232c29508c9) (w 0xa6449f431f863e 0x33b607b8cec927f 0x3df2274c5af09d1 0x71c0c945af8646))) (q (q (w 0x38fe0468db68327 0x38da766c1c917b1 0x86c0644f7d8172 0x37a61ed8de88193) (w 0x1a3a7bfd03d2069 0x108c02b4fb58ae6 0x3bb60ed8eec80af 0xe6263eca9f18f9)) (q (w 0x3f042a14fcf8a96 0x3260e580c88a87 0x3ed26f4c3e31bd1 0xd7c14f4fb58cba) (w 0x41407f8204853f 0x13741f28bb29fe3 0x402a81ecd730996 0xe641cb828b05da)))))))))) (q (q (q (q (q (q (w 0x9ec8058394a0d3 0x41de67a8a9d0526 0xeec01a816b20d1 0xf6c5388d0ea0d3) (w 0x19fc54b86610a7a 0xbd412b82630cf6 0xe641cb8f6d1d1e 0x5ac1dd81d1139a)) (q (w 0xeec834808d2052 0xd40ea85810532 0x343e1478e8e8a7b 0xd7c1b48a9d18ce) (w 0x273401a853d06ca 0xefc64590768a7b 0xd414c853d13fa 0x2dbe2eb8b6e8a7b))) (q (q (w 0x22943c89069856a 0x228a83bc8a1113a 0x2eec6ea453d8a7a 0x41fe8148e12a0fb) (w 0x1552843c2f71671 0x41a4493440b8816 0x1a1c75187a5125e 0x7540ce9069a0ee)) (q (w 0x7446ea853d210e 0x23ba846c581006a 0x35a434387a500f6 0x4234847c6151ad3) (w 0x14f401a908703aa 0x1f346b58926a11b 0x3a8c34387a5125e 0x7543088d68a123)))) (q (q (q (w 0x423401a853d210e 0x35a41b490649ad3 0x14f401a858103a2 0x4236145827a9ad3) (w 0x424e72f83bf13fa 0xd429e8d6920d2 0x35a4849908f0532 0x41a614c80350a7a)) (q (w 0xef26e5c2d71b95 0xa44678508f86be 0xd9c1db83bf05c2 0x41f483483bd06ca) (w 0xa6401a8d690b02 0x253482c8e9a876f 0x35a4849908f076e 0xede14c80350a7a))) (q (q (w 0xedc8258dcb1d35 0x14f401a82992126 0x2e021dbcd69211e 0x28f41e08c250b8e) (w 0x35a41db8369011a 0x2af21dbc5810a7a 0x11846bc853d8a92 0x4247198a9d0d1e)) (q (w 0x75484389cd20fe 0xa6401a83b71146 0x4243be906a984b 0x30942c0803503a2) (w 0x7440848d0d076e 0xedc6128581006a 0x27348459088984b 0x8544cd8db69a1b))))) (q (q (q (q (w 0x273467a860f1a1a 0xce46e78d809337 0xd947c1907a9a1b 0x33da686ce331a1a) (w 0xd7c70983390c56 0x266c3088e3f1a1a 0x7442c0877d20d6 0xedc01a8109184a)) (q (w 0x266e612860f0532 0x424844816b1ed9 0xc0405e8d78984b 0x4241b48339184a) (w 0xc060ea808d20fe 0xcf418085c71f21 0x7444cd8369011a 0xedc08485810532))) (q (q (w 0xd41db8a19006a 0xd40ec9014806b 0xede343890c8603 0x7641809087204d) (w 0x3a044084301806a 0x266e73c877c8b8f 0x39f2612c3011039 0xe5c02d827b1336)) (q (w 0x36bc14c82f71cbe 0xd440581ed184a 0xd480a499b8602 0xa3c8058a98984b) (w 0x27341cc83971a1e 0x11bc7044a99953a 0x2a5c5cd85930a9e 0x159c0b68b0d1506)))) (q (q (q (w 0xa6467a8a99153a 0x5247de4cf7984a 0x33dc4514d0d9ed2 0x19b44b48b2a99ef) (w 0xd041b38dd50f8a 0x50c13d864f1416 0x397c1cb805b1aae 0x409447b891305ee)) (q (w 0x266c0ce8299121a 0x38ea6b4c03519ee 0xe5c02d827b051e 0x368a6e7c2f71cbe) (w 0x19342a9854f05f2 0x145c6868bf09d03 0x2f405b833e9a1b 0x1743be85cd0412))) (q (q (w 0x154c2a78e811c1e 0x159c80c8d0d096a 0xa646e78ed71d46 0x35a40f281ed03d6) (w 0xc040ce899b19ee 0x309431890648603 0x18c61808369147a 0x1a424cdc0771021)) (q (w 0x186c2b38b651a16 0x18c404683bb0532 0x39e2612c30106d2 0x309431881d903da) (w 0x342e1e88646984b 0x3094503858f1935 0xc06318830106d2 0x1502318cecd1375)))))) (q (q (q (q (w 0x12b45dec599177a 0x36e444a4c2595e6 0x15d478585949a1b 0x35a60d387848aeb) (w 0x1fc25a6cb4d0f5d 0x17826dcc815033e 0x35a26e7c5971306 0x1d226b4cb4d033e)) (q (w 0x2012785c5950a5e 0x2c00880151faa 0xc046458cf69ed3 0x3d4e7a988c299ef) (w 0x3db647f85170f99 0x3e0e18083650779 0x397c1df828b2099 0x159c4e34fbda11e))) (q (q (w 0x3ef48138e9b1fab 0xd467b908f1f06 0x159c2cb43018602 0x367c3ae897299ef) (w 0x3e0e17a82068ebb 0x225644a8511112d 0x3ef647e85170f95 0x333c3ce902d1015)) (q (w 0x40b6180824ea017 0x34926dccdb90f9d 0x67c3f4506583da 0x24a415a87a2a0d3) (w 0xf341ee8baea0d7 0x41f603c87a2975f 0x4192843c0790f49 0x7b4691506583b2)))) (q (q (q (w 0xd9411b508b83b2 0x424e261854e846f 0xe541978e672105 0x8541dd860b1a1e) (w 0x2a6464c8a9d1ce6 0x2a6681689cd19ea 0x16c3be8e7d04f5 0x39f617b8e5f072e)) (q (w 0xd7c6d64a999532 0x39f471e8db7209a 0xa8451d4a999532 0x343c7224a3b9ce6) (w 0xeec7098365153a 0x28ee54c89cd1476 0xa941398ba32099 0xbdc72f877d1846))) (w 0xa9654c86131476 0xa3b9146 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,8296332496021207130562548075782162),(17,846849518089030855946956030024),(26,106115153797167),(29,7674638261116055158919),(35,7822338328240803946633),(38,941344690761965702),(41,55497418957532510145617503549334413330),(43,60755865109067949080404113),(49,119310837670039),(50,6383294111765882896523),(55,584369360253532965990552436874),(56,66498447125093785481150608),(63,16616952421093939738079907717625036806),(70,16712081601),(83,465561775529117575319551556915063255744546),(84,282270278373146871828672757766),(87,534854176828936409132123234440),(100,7121258451406152687760),(136,963870386419859607),(138,1026919683100868776),(167,163425615864559321056148537350),(189,121508115734677),(201,87421711753363),(252,80273610948643),(256,194621209395299),(257,873790146729820294),(258,873792345753075846),(259,873796743799586950),(260,124804368777350),(262,14905419600110310195234),(263,873791246241448070),(264,873793445264703622),(265,873797843311214726),(272,107214464712872),(274,2089335797133173826439968242941962),(276,6288294749438710112992674367979542),(277,10846928735012546469894),(278,10847144907794660253702),(279,411078048925814595148352666896638757109794),(283,8929264569304701395113),(288,1035927981531660455),(289,1035923583082487942),(290,6715407572583371309190),(291,1035927981531652230),(295,1425454),(312,2170465435547780508135207559380998),(316,102266259734699),(317,95669055742090),(318,102266125508746),(319,1008905284121591904),(323,29319845686869884500394006),(335,7121285486199667286183),(338,1117019164378620087),(369,1080969475564880016),(370,15369437304),(373,11289920815357093109778),(382,837769598330101906),(383,1089971177462849682),(384,117660697681967),(390,1950157048700657686),(399,134700644655253),(442,616555801939071663091001532552),(468,247606446115881701997610811420),(475,15033172027),(492,14794739153262386675778),(504,133605830910133),(505,12027664488512367419398),(506,12027736546106405347334),(507,827042477460455760500823244872),(516,1035945575865450695),(517,66498557859614067449282694),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(542,7674768884197953249416),(547,113263389532298),(549,1040450275608289415),(554,1026942225639629000),(559,53199082463666751790989448),(562,130302598029450),(565,289712427268365146958739079202),(583,41376846295523685244065113952146825352),(585,927839939864977546),(587,132506252411087),(591,8412728724089973784721),(593,136902151168176),(599,1080987069898670224),(600,927837191354318878),(604,1522279351851835410),(607,118211795427475),(613,1089988771796639890),(617,113652751966364216383176756),(628,133606300901530),(654,9187505488733838868674),(662,75264524628598618993475744),(664,9187505488733100589209),(670,8412710711340395880598),(671,1117015867454570648),(673,7626485626920758319577906935300162),(680,1013425378637856907),(683,136351992627357),(688,30226576963107594317611036),(698,1013427024885424268),(703,1026942224498704541),(709,102816082534539),(719,15906513073),(720,136903694672053),(721,1982691),(727,711652309847171095),(732,2332756910304692370853152015638560),(737,11437373169657520111647),(738,8597223194669492920498),(739,8486430102296889712670),(743,8523418197380820164758),(744,131956832059439),(748,13577312604388663763017),(751,29319845722928921511723030),(752,1089992070465749194),(760,1117024664621465768),(761,1080992019110232232),(762,74962293209714411527602344),(763,72544072590572630381633702),(770,269902968788123804504984715298),(774,131957301805228),(791,1067481219825541326),(792,67705712670180088998838368),(793,100616656593031),(796,13208395741161340067878),(799,8929021365024385925136),(810,1675403390463148084),(818,1117027414004367540),(827,4464634531228745654297),(843,14351864145614343323654),(844,1914056233065988134),(845,14499438098204019736582),(846,19949416075656206263476230),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,3023169),(854,3514655),(855,3547439),(856,3318025),(857,3449113),(858,3514649),(859,3547417),(860,102816283967627),(861,3383583),(864,9150593972441799458873),(865,3547423),(866,14499591230488700059682),(867,14794739135668052885538),(868,11142297321521979711530),(869,14499591248083033849922),(870,3187015),(871,120960171851915),(872,133605428256915),(875,3350823),(876,1445681871819456550),(878,3481903),(880,106114617548960),(881,3186995),(884,3055923),(885,2892087),(886,16624574910307145563291670),(889,3547447),(890,113256811585567),(891,80273610948675),(896,3547457),(897,3219829),(898,282280555201983913344918634514),(899,1040449725516685447),(900,3318087),(901,14942313105852063088706),(902,80273610948709),(903,15052993570294320398402),(904,711649014735487006),(906,1035908187906162790),(908,534855084556336815274632355976),(909,34156139369251542462447686),(911,3481935),(913,3187027),(916,3383639),(917,3449175),(919,3514711),(921,1008923974476578905),(922,1089951383434608754),(926,279807093454708262015361998880),(927,1080944184179867760),(931,3383655),(932,72846193360509895997669536),(933,3481959),(936,2271889873848535090615370251567138),(937,972895730502123655),(938,299616552525258935523852427281),(939,12618036865563303231567),(940,702641815480746012),(942,36574286196933771584536624),(943,1802357),(944,1085473625417785504),(947,1116972981198831736),(948,1801504180029521972),(951,80273610948714),(953,2454456314850465775970684909076505),(954,125903880405126),(958,1884387),(959,1859759),(960,3383631),(964,2920874979824687686025321394798608),(965,136355885244595),(966,133055269789853),(985,684627416971264024),(986,8965991420965225054342),(1003,4316799350066922192914),(1004,824246703410593939),(1018,9150404801458388541468),(1020,3579060201952221806617),(1021,1121528809910419486),(1037,1540347076943732806),(1038,16241639454),(1040,819735405792378934),(1042,837749804301860922),(1044,864771402066083904),(1045,1094493471136932041),(1046,837771247530205330),(1047,7627097171416228316220263823319101),(1049,4787153802219367304919365920620682),(1051,963869287847886934),(1053,8265010638716746334254),(1054,75264044999737504878420162),(1055,126455515504777),(1056,968389380350853254),(1058,11806208973589243494429),(1060,12550660119),(1062,70124486651089690659840030),(1064,102816284000428),(1066,16376529073),(1070,34156139337730741036646417),(1072,111611974123661),(1073,14161502355),(1074,116009685147786),(1075,118208171556999),(1076,972895730904776839),(1098,8265105217604838694970),(1101,12953518113),(1105,1982650),(1126,599232500034174211926862971030),(1127,1089988771796639931),(1166,1080962878159519856),(1181,133605160050886),(1182,97318457401499),(1183,1080969473349263407),(1184,12322934001327489499206),(1185,196819561537603),(1186,196819561537571),(1187,1026942225639678146),(1188,1035914785378320431),(1189,1445673074652561430),(1190,132504104575136),(1191,9150621011627119288416),(1192,3088695),(1193,871584749913088801011032358944),(1194,36574286156398625823326246),(1195,1950155949793017888),(1196,12550815771),(1197,3449209),(1198,299615645461891771489036132384),(1199,11806425149669892284448),(1200,9150593986187708997784),(1201,1292599621294161976),(1202,8412692696941886718105),(1203,3383599),(1204,3088671),(1205,1697978562063826976),(1206,299615645461932312132019552281),(1207,36574286124865180886564896),(1208,12986944725439260139551),(1209,13872496542763753201752),(1210,41210936167634352093658841319609720854),(1211,100617260548153),(1212,1013428677374058641),(1213,36573843430029008950460454),(1214,36574286196931022469922886),(1215,8855148803293056737310),(1216,594245071879327059109264850984),(1217,1026940026280878283),(1218,87421711761553),(1219,8412670175645416308881),(1220,1094475876802936979),(1221,36574286124867380446887992),(1222,101167352135703),(1223,87971601784967),(1224,8412683683694915035271),(1225,1008911880251637793),(1226,8965991420966902775942),(1227,123705729663121),(1228,11437526296992653131814),(1229,1035914782559297553),(1230,36574175493949131160223792),(1231,1950094376806252576),(1232,16375980203),(1233,121508920557632),(1234,8412728728487013384346),(1235,136905506832562),(1236,869297544836251801),(1237,1013424278857834649),(1238,118208238706841),(1239,963850593868234838),(1240,55314591967526261657600136),(1241,3514721),(1242,279803768724178326555694850080),(1243,616566985757479877998930313376),(1244,1094492919501635723),(1245,1008886590141939808),(1246,6862904954082770862138),(1247,8412728726288862822560),(1248,8412728721340187803801),(1249,1026944424931295426),(1250,130305081319584),(1251,120959232483488),(1252,13893214362),(1253,963870386016215063),(1254,229),(1255,105558351282222),(1256,8412728724089973891266),(1257,878304192523108507),(1258,1802435),(1259,3383607),(1260,36574286156372784414244886),(1261,1445722008624758840),(1262,2629943),(1263,19647073926779507122053142),(1264,1544765462205054998),(1265,1292563883072208918),(1266,1876188),(1267,8302012230850764619936),(1268,2810143),(1269,26599578080260235488083990),(1270,3088727),(1271,1697905443869343766),(1272,1292563883072307222),(1273,9150548936445525671993),(1274,1040432131183337622),(1275,125359158264002),(1276,9150593984536427307062),(1277,12654903332112488210463),(1278,102815075917963),(1279,2941271),(1280,14315123807345938333762),(1281,87971601784979),(1282,842261101920067731),(1283,136905506881720),(1284,12550750347),(1285,869297544769192109),(1286,16309330098),(1287,29319845722916825407553568),(1288,12550660246),(1289,118761685434515),(1290,7932924192900087103622),(1291,14430003350),(1292,118209782218911),(1293,132504104665263),(1294,136905506963634),(1295,118208238706835),(1296,1589814654229102662),(1297,136902151110825),(1298,9187564039927108223160),(1299,136905507012824),(1300,123708011618457),(1301,133606502310101),(1302,120960373612683),(1303,8486340029205837258813),(1304,13208413754460270542886),(1305,783706608773414958),(1306,116560246309013),(1307,16309330130),(1308,8486340030308973068315),(1309,1117025763931463863),(1310,16711983288),(1311,842274297670213779),(1312,3481969),(1313,194621410746467),(1314,1116994424628682904),(1315,11806208971939372072977),(1316,67706745705869212984213648),(1317,716158662750707862),(1318,968361341596418201),(1319,1116998273120780461),(1320,1035929631336022183),(1321,564565645425489045818807885974),(1322,93698650647388621143105574),(1323,65289669010057027776749704),(1324,9187577558973266985127),(1325,102816753819802),(1326,12550668447),(1327,7896039728446677811286),(1328,2028404384168011861222355525255174),(1329,34155991763780352531103776),(1330,55616823422433217888854151),(1331,1008893738108371040),(1332,4464580488031405129753),(1333,1116976274834137143),(1334,102816082509963),(1335,120960373448863),(1336,115460197793931),(1337,13872496542762075086873),(1338,13208332681418425950255),(1339,11806461178466844147744),(1340,13872496541113814548536),(1341,7084261359569871495198),(1342,1116999922856960055),(1343,1026936177319018690),(1344,113260436381843),(1345,1117027414004408500),(1346,1445686270402904086),(1347,19647258430258388293386262),(1348,16616688715106468934918845048620662790),(1349,1008885487811026975),(1350,1008893187614048303),(1351,958557),(1352,120960373448851),(1353,1117015867454570701),(1354,74961296747737513472761911),(1355,1103514963975757970),(1357,102816283967647),(1358,136355684122804),(1359,1597594),(1360,1693488158186602552),(1361,1013416029702013078),(1362,16711909589),(1363,1080959577744744497),(1364,8855301948225745174700),(1365,1116998270905163831),(1366,91819892490375),(1367,68917073721256414755258518),(1368,1013428127551529110),(1369,133605092835482),(1370,3449191),(1371,8412728729038313152706),(1372,299616552525258912430752473110),(1373,118211594215559),(1374,8412710711340798935190),(1375,936862535503896711),(1376,968376735967305887),(1377,927847086018789423),(1378,9039931536143424225474),(1379,1103501219409182857),(1380,11806208971389213605905),(1381,8412728726839155589314),(1382,968389382498336903),(1383,9187505493132019597506),(1384,1116998273120706712),(1385,13872496542762007986201),(1386,75264635363109006095352008),(1387,1693488158186733624),(1388,1035929630799093894),(1389,69519986937908557633470598),(1390,8486326530506415587462),(1391,8855306449626147848336),(1392,7121280982050149761170),(1393,14765629643),(1394,9150454355355659141272),(1395,8892357587952331268290),(1396,8597209675625951494338),(1397,10738720907),(1398,8539496118570289373311757392994342),(1399,1094477526070509718),(1400,123709555318944),(1401,9150598488137598763160),(1402,136905573081145),(1403,8412728728488221696160),(1404,123709823721632),(1405,72846193360509896266252482),(1406,123705729695889),(1407,12987016787981636993041),(1408,102815075917981),(1409,133605160050838),(1410,106114684543121),(1411,133605831123098),(1412,1013412731167121555),(1413,12986944727638752886809),(1414,1999073),(1415,136905573990569),(1416,118211594494102),(1417,1400655221998616608),(1418,19647110851799450076315670),(1419,111612108570795),(1420,819734300642893855),(1421,819750799357165599),(1422,14765670605),(1423,995408229403074696),(1424,26599578134303431016529942),(1425,1292586425544015904),(1426,927843785403801681),(1427,1585381974309830744),(1428,14094540954),(1429,10551929440923711389721),(1430,1094498968359362743),(1431,1013430876196315281),(1432,990907380568522946),(1433,15101214925),(1434,36574286084320138514333728),(1435,8855450584058294812829),(1436,12550815903),(1437,34155733486843123370377286),(1438,1544788004408262688),(1439,29319698144468883111936022),(1440,106115221397657),(1441,8412728726838417309849),(1442,134702725243050),(1443,29319698112917294823981078),(1444,10551803340134145040406),(1445,120960037634187),(1446,5829873772406635765784),(1447,87421443293329),(1448,10738720925),(1449,10671595665),(1450,716157013416132753),(1451,29319698112943136233275424),(1452,26599578080273431238426646),(1453,842270998732849323),(1454,16926990841650492131721238),(1455,13873054991865252077593),(1456,13577312604388730871887),(1457,26599578080272879938953242),(1458,1089994819244777677),(1459,12987052816778924392473),(1460,869295894494970001),(1461,1035925232752582790),(1462,6715331001493094449206),(1463,299615645461932316529529192465),(1464,55917283791708376690819104),(1465,614086269569752754112901161119),(1466,55616491349509745386070151),(1467,134156593627341),(1468,1745050),(1469,10671570977),(1470,1121528264047395029),(1471,118761685926023),(1472,9187573055373639614641),(1473,1049444827861950624),(1474,1008885483583037465),(1475,1089973376486047912),(1476,1950088878576943126),(1477,136904768421977),(1478,69521204589670402503540930),(1479,1121523865061089449),(1480,13577312604388260962352),(1481,1121520017039089872),(1482,8486331036855090659496),(1483,8929061901822569136274),(1484,10551929453568162258970),(1485,130307229155533),(1486,289712427268365160154757873716),(1487,13208413754460270772294),(1488,1116992773347090489),(1490,1094493471136735379),(1491,1121530463808970968),(1492,16712098017),(1493,136905507045596),(1494,1094477526137757862),(1495,74961665925841412739850423),(1496,36574286156395326617550880),(1497,990905181410640010),(1498,115462278439051),(1499,11437373169657520209951),(1500,16309387477),(1501,100616052662425),(1502,74961702814824861019668632),(1503,36573843362462369485094944),(1504,102816283877533),(1505,98417029406867),(1506,9003074082841747325122),(1507,100949475365906288218857546),(1508,1040450275608510671),(1509,1950089428668399638),(1510,36574286084320138514137113),(1511,279794095952431733781381193750),(1512,828762948696940713),(1513,133605831123122),(1514,7464540800160039567491540285898769),(1515,12618009843415447429145),(1516,87971601817739),(1517,1085491220019650705),(1518,123708816728209),(1519,118208238706823),(1520,16309256405),(1521,8929215041255417430220),(1522,1094475876803010707),(1523,16175038669),(1524,14765211731),(1525,544730190538629464417085153305),(1526,133603213631642),(1527,111229477430235300407083097),(1528,26599578134303431016529945),(1529,10738720791),(1530,1693474414291255352),(1531,1855604000876593208),(1532,1544855626588028984),(1533,819750794995089425),(1534,100616052662407),(1535,69822624248208381566926986),(1536,8154397742012795330696),(1537,86446313615642172389064735),(1538,927841582420713503),(1539,34155991687204313848217632),(1540,12550619187),(1541,11437823529620257071126),(1542,810742502202245148),(1543,133605831123154),(1544,1589819052812550214),(1545,7933045809333962793113),(1546,11806353092076122865689),(1547,132504104468625),(1548,86446313061697219199238175),(1549,819741998902067247),(1550,74054676273597726984421512),(1551,819754099772031030),(1552,133605831139541),(1553,133605830860978),(1554,5030631860934444735308793803636880),(1555,103375628089503363965288518),(1556,130305953980587),(1557,1121529913046376658),(1558,1121523865061171353),(1559,4464548965583463874585),(1560,14352192925980401221638),(1561,133605428011155),(1562,819750794995089439),(1563,120960373383315),(1564,136904768413877),(1565,16711909557),(1566,515044718053547159299254468744),(1567,1950076232918056982),(1568,1950141653927059482),(1569,111612980838539),(1570,1089973926376145066),(1571,12550815901),(1572,927853687048986778),(1573,40712009168841759737809056922753704074),(1574,842273746773524627),(1575,1121523315305275561),(1576,65288746528717261354746001),(1577,73450729886136926427553966),(1578,936828446482432033),(1579,16376537261),(1580,133605830877331),(1581,1445708812606111776),(1582,9187573055923261432008),(1583,10551785325185745502233),(1584,15906521293),(1585,9187573048775697686722),(1586,6715326495144419672203),(1587,12550750367),(1588,1026935627563204762),(1589,869297543158374545),(1590,6494033124652764766344),(1591,1013430876330262673),(1592,1998957),(1593,9039931532844889342146),(1594,9187505490382368080066),(1595,1089992070465708237),(1596,569517707961641409315949715604),(1597,123615100291544634567647238),(1598,1026931779137937562),(1599,1117022464725639347),(1600,5030631862444568748933782104916024),(1601,123616834470152191827386402),(1602,8296297843674519892463142905856032),(1603,1661881594719895584),(1604,106115221397649),(1605,136902151168160),(1606,134156727894231),(1607,34156139369260888915304480),(1608,16376291531),(1609,136905506840779),(1610,12987052816778589241376),(1611,8744783628215627874498),(1612,1117025764602445996),(1613,16712098012),(1614,8412728729037172129949),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,115462278439071),(1618,819734302320672799),(1619,869287647553724561),(1620,12550750365),(1621,37887561959358563428460754992710779024),(1622,133605831155925),(1623,927841588460568607),(1624,123705729720474),(1625,123707608785053),(1626,1585388571379564576),(1627,133603213615274),(1628,106115020071065),(1629,106114483224721),(1630,133603213394067),(1631,36574175471422335722389542),(1632,15532703509397612847192),(1633,73450582312183234219262006),(1634,1121529913046163637),(1635,869295894964723857),(1636,12550750355),(1637,869296444452053046),(1638,222109201236019),(1639,711654512695975969),(1640,968388282987135111),(1641,1026936177184751770),(1642,1103514961828012178),(1643,873796744135131270),(1644,8966135548799832473746),(1645,8486470663288824971398),(1646,8486470661086043594886),(1647,133605831139506),(1648,133605831139509),(1649,8966135551548611543186),(1650,11806208973588706598929),(1651,968391031765778567),(1652,968376734960574611),(1653,1697887849535651862),(1654,968361341193633816),(1655,1896045683048497174),(1656,87971601817740),(1657,69823878766432928203858114),(1658,102816619602094),(1659,15101198496),(1660,132504104665261),(1661,128107534688406),(1662,1445686270402904102),(1663,67707446826260851558449199),(1664,13557293213),(1665,73147908202978552159813771),(1666,73147908225496550296666251),(1667,963870386017198219),(1668,13873054991866326212696),(1669,134156727894211),(1670,9150548933144977547322),(1671,1067478468093370536),(1672,8486511180284925698087),(1673,8966144552701491953818),(1674,100615985512601),(1675,564568668145920500156685615261),(1676,14765629613),(1677,1049465171377447046),(1678,1035947225669755014),(1679,927843788424085562),(1680,1080943082922958895),(1681,86871082917935),(1682,113260302041135),(1683,62871743471239490652143663),(1684,13577312602188029632529),(1685,1008893184392683567),(1686,12617969311018801094687),(1687,106114214731921),(1688,7600896314770914394139),(1689,477896845173195353846318374943),(1690,113261375897744),(1691,927847086958313519),(1692,1089970077414260850),(1693,893021),(1694,8412584591307564245127),(1695,564559297937638673671957897362),(1696,927847636916183087),(1697,990907380434223279),(1698,102815747006603),(1699,810742502202261534),(1700,532370438769445160685529145479),(1701,102815008759955),(1702,36574286124867380446691360),(1703,7084391984856363483200),(1704,13557522579),(1705,8486466149785069477952),(1706,65289410570967669760229511),(1707,16375963786),(1708,14295589002),(1709,102816753819818),(1710,1080977169931051089),(1711,8264857502583775559738),(1712,123705729687702),(1713,1099011912761753775),(1714,1094492917622554763),(1715,299615645461932298936269348881),(1716,5829873772406635765791),(1717,36574175471427282584936465),(1718,131957301805227),(1719,968361891486474387),(1720,1013422626838913172),(1721,115462546604170),(1722,968374537145409671),(1723,9187505475537685807239),(1724,118209782210714),(1725,819734302320672815),(1726,8929066406522781909138),(1727,102264245706799),(1728,69521167673662056447795350),(1729,1974499),(1730,16712098028),(1731,16376529068),(1732,131953811955884),(1733,7933045804385623687303),(1734,1121502421899878560),(1735,131954348826784),(1736,36574175493945280184918033),(1737,65289927304997658451706002),(1738,792729753094529159),(1739,788223404620783751),(1740,129757674537154),(1741,12987016787981905813536),(1742,1013431425616298014),(1743,13577348635934797389872),(1744,111225640025577860217970735),(1745,7490215850328657715346),(1746,16712040629),(1747,842274847291981996),(1748,133053390503966),(1749,8855504605810728960144),(1751,12483543070),(1752,8892357580805304238225),(1753,120960373448861),(1754,1121502422369714342),(1755,136355684163757),(1756,8855148809893817745441),(1757,9150404799260976144438),(1758,74959009283906837427200087),(1759,1121523865061171383),(1760,7305734908138126114951),(1761,1008923974476701785),(1762,1117015863091470423),(1763,716156463526002742),(1764,5829855740962542395422),(1765,869295344739156113),(1766,869295345141883040),(1767,599231896087867831312828760224),(1768,74961665925842512922214550),(1769,873790147602333830),(1770,1117015867252736089),(1771,7896134288640320413774),(1772,6752183951195412414550),(1773,70428415467721786926940354),(1774,100616052662419),(1775,8929233021562488823895),(1776,133606099534002),(1777,106115221545133),(1778,8929061902373466046630),(1779,8117342099539577962640),(1780,1085491218744606873),(1781,9187347845151808798750),(1782,1974318),(1783,102816485163155),(1784,7158178969947227742342),(1785,10335526995),(1786,8855364996965891448886),(1787,918845935957803149),(1788,7121262966551994310710),(1789,8412728714191080497306),(1790,564568668109031520007813087392),(1791,68917073721255315042222240),(1792,65288783476248604570755208),(1793,12987016787981637378080),(1794,87421443252359),(1795,1008925627905581208),(1796,120960373604556),(1797,1990869),(1798,9150454355355390812312),(1799,837756402579759239),(1800,111612913877163),(1802,108202698242195238399959087),(1803,599232499111769452597506064552),(1804,824246703410618515),(1805,1117005966950203439),(1806,7084252339176946802713),(1807,1094500067199631499),(1808,824246703410593945),(1809,12953313437),(1810,106115221414045),(1811,1099011915244781735),(1812,58639691477383589835980938),(1813,8265069165717538734161),(1814,9150675058121249792105),(1815,1117019159009247337),(1816,15839420571),(1817,9150688575523980214422),(1818,6715326496793754263686),(1819,102816283811987),(1820,1040450275608486038),(1821,1933537),(1823,133057081778349),(1824,16175038637),(1825,1859791),(1827,124806650757288),(1828,8412557571359201657000),(1829,1026919682631073959),(1830,8412526040113757872262),(1831,116011027349651),(1832,136902151102633),(1833,9150548930945954291766),(1834,13872496542763753201720),(1835,133605160050823),(1836,123615100178952994481725446),(1837,120959836577949),(1838,68915893003520062491336849),(1839,133603213631658),(1840,1094477526137757831),(1841,1094498966681591986),(1842,16107643061),(1843,136353603281051),(1844,299616552525231908976138125329),(1845,131957301854380),(1846,65288783485251954930753671),(1847,136903225057464),(1848,75263934283211826116313222),(1850,8855148803289835233310),(1851,927828387811278865),(1852,127004197388335),(1853,711647912807227422),(1855,95669055742099),(1856,601707171519016290770159386780),(1857,1013416031379914905),(1858,130307631440010),(1859,133605092581515),(1860,995411530085949638),(1861,810742502202212376),(1862,98967590600810),(1863,1026919682631098536),(1864,927840490828922958),(1865,8486430115490425069607),(1866,74962366942651359933169814),(1867,13825949774),(1868,98967590600763),(1869,102266662387880),(1870,106394401359084189374939168),(1871,1089984369185931311),(1872,136905507012792),(1873,16644522104),(1874,31133418915283601272815641),(1875,1089973374204067974),(1876,111225640025575111036100625),(1877,133056342835259),(1878,86871083139119),(1879,9150620988537844391975),(1880,1116979577059926033),(1881,1116979578671136815),(1882,1094500068206264470),(1883,133606300901577),(1884,133605092892873),(1885,1008919572671488031),(1886,1360181098931675174),(1887,1008919576832639023),(1888,11806425149670160719904),(1889,87421510426759),(1890,11806208974138932191257),(1891,7932973744041330139274),(1892,16711983320),(1893,106114617442449),(1894,87421711687819),(1895,972895731106341011),(1896,124806113878154),(1897,1067467472507240593),(1898,123708011438234),(1899,963857191340261423),(1900,963865988373282902),(1901,64683435023644910116978774),(1902,112736502093620529255030818),(1903,963857187447889967),(1904,7896048723000072126550),(1905,102816619405459),(1906,1094477526070509591),(1907,1121530462734917785),(1908,963883575726563345),(1909,68917073725751215135105169),(1910,8412728714190879137937),(1911,963817603619627039),(1912,64684652625860011387723862),(1913,7896075754493575372886),(1914,1121502422235340957),(1915,68917073730263064254103705),(1916,111234162421333865173221408),(1917,11843318655411108053024),(1918,14362820694),(1919,7674750854956036858001),(1920,1026944423119028377),(1921,68917073743777711762563266),(1922,75264598415572713063514265),(1923,963857741969039446),(1924,10671595553),(1925,72846193360509894789431449),(1926,8412728728487013326993),(1927,117659488927822),(1928,14765465781),(1929,299615645461932311582263738393),(1930,963883575726694431),(1931,963849490866233375),(1932,136902151151776),(1933,75264044999732556069077149),(1934,7896075755043464855568),(1935,7674714826158548066440),(1936,14942159963120948469778),(1937,7896026205551489368087),(1938,1013430876330533009),(1939,963849490866495535),(1940,8412728726288393060512),(1941,1089998668676251814),(1942,100615985504289),(1943,8892294512816187121750),(1944,15839207605),(1945,64684283546847403920375894),(1946,75264487744095128357609640),(1947,133605830877365),(1948,7969822186296535220247),(1949,1121523314298642585),(1950,68917073743773313179074713),(1951,75264044999739153810210976),(1952,8301998692009973039132),(1953,1085485163712208927),(1954,8117346603139205333137),(1955,11806461178467179749408),(1956,9150512902143969075257),(1957,96718529974000387191210001),(1958,11677196305),(1959,864777994169081873),(1960,34155733428283682287116320),(1961,188030850195478),(1962,4462511427655165534861947929411616),(1963,26296202859679909463449626),(1964,113261375471647),(1965,11677589535),(1966,108202661326189092844003375),(1967,65288783422201560281809041),(1968,15237406969485557424159),(1969,927847088032825408),(1970,1080950781652107311),(1971,708156715016145486697917046810),(1972,107212988088367),(1973,9150233632238566301712),(1974,963853891262038105),(1975,871584749912597875665628561425),(1976,16107651184),(1977,26296534923593984359268377),(1978,75264635291046463315312792),(1979,68916594038347704447410317),(1980,1035937327380496551),(1981,927841589400092719),(1982,12550594707),(1983,54408192786748712834834463),(1984,1089957978893312047),(1985,7158178974346951868550),(1986,1445717610041507888),(1987,113652014096591921078534176),(1988,67132504457827065467285634022837059613),(1989,8892357563211104788625),(1990,79171951124511),(1991,289712426013869455805281026054),(1992,9187573055373639614631),(1993,132501755527215),(1994,16242032718),(1995,5801279234161443803717103689916438),(1996,7600869300870537527343),(1997,9150404794861318774800),(1998,106692167985821077882535953),(1999,1080977170870698031),(2000,15436562534),(2001,133057014005867),(2002,16242311280),(2003,133051510808623),(2004,111225344855148633803726895),(2005,7158165463545855164550),(2006,7674638252319962136711),(2007,1876083),(2008,133050705985670),(2009,16644980856),(2010,16309297365),(2011,134702188167317),(2012,123314123386407213708361757),(2013,927843788423381039),(2014,8486466127797655748697),(2015,927843781712404511),(2016,206716307021912),(2017,113262181335071),(2018,1008893187614048335),(2019,11843201539279130247199),(2020,7674768860558251925640),(2021,240186664156269352916145717279),(2022,102815948292235),(2023,121509659500714),(2024,8412557571358731862170),(2025,55617266144289887205113992),(2026,123708011552928),(2027,65288783485260751829147798),(2028,122406949266713445612642327),(2029,1932165742687092768),(2030,8264983604474263158880),(2031,282270278483854357868694290438),(2032,7674566196924947456136),(2033,702640713217089569),(2034,69822624243699284918288522),(2035,55314186107630342338822174),(2036,1022417731935420554),(2037,68623707732133345900019043124610875426),(2038,113643491624268673533354039),(2039,1026923531458674856),(2040,7158160953350030549130),(2041,5866771764703841624203),(2042,1933469),(2043,8855473044873370263623),(2044,7600761173241754034209),(2045,1121529914052772009),(2046,1396214294466838550),(2047,46849454592792328503812118),(2048,7084252339176946802719),(2049,16241918016),(2050,58035339130936131205513280),(2051,1026919682966642856),(2052,6862891410292029530143),(2053,1008893188419747873),(2054,14362239062),(2055,16242098262),(2056,86868532781103),(2057,1035914782559559727),(2058,16242180192),(2059,8892199940522748739744),(2060,12483493912),(2061,16376529077),(2062,8412557569709598671016),(2063,106114684493969),(2064,136905372803299),(2065,12483739702),(2066,123157785436256),(2067,15033909344),(2068,1080963428250927248),(2069,10551974491763392094230),(2071,133606770385068),(2072,1117005966950203423),(2073,9187577550176100221080),(2074,864774697848676383),(2075,711652310518341665),(2076,842274847291859101),(2077,684626311351885848),(2078,8929188015255713890442),(2079,711654513232846881),(2080,131956161003692),(2081,1855604549021794336),(2082,9150512885652569923662),(2083,74961001559265852814385183),(2084,106114483200145),(2085,106114483216529),(2087,7895891089862395871265),(2088,810742502202146832),(2089,8486367031562886520896),(2090,1522279351851835399),(2091,711652313672720417),(2092,1085473625350676640),(2093,102815747006621),(2094,927847080649941023),(2095,6789212565475876470904),(2096,75264598415575460902961320),(2097,1035941170838364191),(2098,1013423178809352239),(2099,16174653557),(2100,8264843959342521901081),(2101,8855473062466562695215),(2102,8486430081957669707854),(2103,9150593986187239162008),(2104,1859751),(2105,1022435325195247754),(2106,8929151952371149709393),(2107,41210936217145906895905963693830430752),(2108,8117436673482283974801),(2109,569521333595312034896233693334),(2110,1035907085978165279),(2111,8855306450726129352848),(2112,9003038046896896180374),(2114,34155991763778151293124625),(2115,79171951386655),(2116,7121285486749557293206),(2117,1013416029835616303),(2118,97318457401482),(2119,106115154485408),(2120,5030631862444568748933782104924216),(2121,133605428486346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577744,get4 s2577744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df454cc5671d01 0x93c01a8a3b204e 0x2f445ca4ba3854a 0x2f443228ba297a3) (w 0x215481381e503b2 0xa9412780350776 0x76474a4ba39476 0x36b63be8c210212)) (q (w 0xcbc10e8ab11385 0x19246c3868f07a2 0x130c54c4e138c8e 0x119a71ec77d1533) (w 0x2854238860b00d2 0x141c55789d11386 0x45450b8ab1159a 0x16cc19782f90c8a))) (q (q (w 0x409c0f28e3c80d3 0xd45d183671b5a 0x28ec152824f0602 0x11c64e1859688cf) (w 0xf444df89d10a42 0x30842d980690c9a 0xef41b290271c26 0xc0401a877d0c36)) (q (w 0x423c51d82a5049e 0x6cc3c3406988ce 0x119e6b48b4d0faa 0x3a2c606819f1a8d) (w 0x29c24dfc46705a2 0x2a7c1538fab096a 0x3540c8810509e6 0xb141188729067a)))) (q (q (q (w 0x162477e8e9b0e6e 0x409c0ea819d1aba 0xa940ec81d11baa 0x3cdc30c8be51bc6) (w 0x29c651d80690efa 0x8840cb81691c51 0x3cdc53883c1058a 0x378c51d8be50efa)) (q (w 0x42446404a7180d2 0xa940ec81d5204e 0x2abe53883670682 0xd9455786e11d35) (w 0x1a41528a7106be 0x202c5b7878686bf 0x144448743659032 0x2faa538c9371202))) (q (q (w 0x2cfa557c19d0682 0x224c558c3ef08f6 0x2ac44864b4d912e 0x2d365a6868711de) (w 0x378c19e82311d35 0x35406d901906ce 0x3bf46d78fa1169a 0x3dc43be8f37033a)) (q (w 0x2e8e44a88a496df 0x3bf434385111219 0x2dbe5b78ba31d46 0x50c2aa8e11054d) (w 0x3a6c59082c50462 0x36c7408de3096a 0x36bc80c8567155e 0x3cdc0ce8ea31dfa))))) (q (q (q (q (w 0x2dbc3be81eb03ca 0x1a41af8a3b0c32 0x1e43c14aaf854a 0x3a8c3438f6c97cb) (w 0x7ac5578beb9a1a 0xa9451d861916de 0xf021afc35f00d2 0xa9474d4aaf858a)) (q (w 0x423c03486e11b9a 0x754740435f86be 0x16146ae855b03c2 0x26cc813819d0b12) (w 0x175c32786690ef2 0x3a8c7d084c3191a 0x18641af877d054a 0xa947b880691476))) (q (q (w 0x1b846e68e9a96df 0xa945b78c81a11e 0x9ac08a4b6f80d2 0x378c75b84291a7e) (w 0xcbc199840d079a 0x395c49d8a370a06 0x2e9479b84c319be 0xd7c3be8a3b0c32)) (q (w 0x10365b7850900d2 0x1df41528a991475 0x10340f281d906be 0x1a603482a51902) (w 0xa941278035204d 0x7640f68f9286bf 0xd7e1af824f00d2 0xd7c82c908f202d)))) (q (q (q (w 0x1a43098069054a 0x34ac30a8cfe80d3 0x93c01a861511ce 0x185475d42a580d2) (w 0xd41808a191016 0xa9603482a5049e 0x7640f68e79049d 0x3492152c2a500d2)) (q (w 0xa9412783011432 0x3e621afc0690c2a 0x28641af8dcb1976 0x423c12783010c2a) (w 0x1a430b8069054a 0xa960d78afe80d3 0x2eba180c2731d1d 0x284a1afc3db07a2))) (q (q (w 0xd744ae440d8206 0x20a439f87b31427 0x40dc4004a198e2a 0x96c1214a3ba06a) (w 0x96e0e087928487 0x19ba54cc1630fb1 0x1c044ad895f20a6 0x2dbe2c487410e72)) (q (w 0x353c5d7c1c30f65 0x28ec0ce819702ce 0x2a660ce8a3b1532 0x320644681c30f71) (w 0x2b6e17b8adb15dd 0x2b720e4c1c90fb1 0x313267fc2f50206 0x28fe0778a3f15b2)))))) (q (q (q (q (q (w 0x376256cc1cf1409 0x3d45a74c4d81fa 0x162c77188289a1b 0x1ae613b86b89ad3) (w 0x353c6d6cbed2005 0x27dc24a84729b97 0x11142ac855509fa 0x22a44598f631b9b)) (q (w 0x93c2eb90850f26 0x1464414810f02de 0xbd471b4e118f76 0x372e45a8dcb1c22) (w 0x372c708cadb2005 0xbd40b683969b97 0x28ec6a781969c27 0x36b26e5cdcb033a))) (q (q (w 0x3844077882902de 0x38461b58f5e9b5b 0x38de1cc82751fa1 0xbdc10382751931) (w 0xe641cb82f505da 0x1f7c0ac90049c7b 0x353e6a78801034a 0x36b60348dad1b95)) (q (w 0x2574842835d0f05 0x34143e04dcb8bae 0x1f0c00687d10b72 0x16e62eb895d06ba) (w 0x3416681844511d9 0x1f2c1ae8b6f08f6 0x1a40848bed0b72 0x36b4127819b001a)))) (q (q (q (w 0x25266e589488b73 0x1f045b7c0111b99 0xd743e487af010a 0x2dbc4764dcb92ba) (w 0x372c48a8811010a 0x3408789159292 0x372e30186929293 0x37363e886830f99)) (q (w 0x249a722c95d06ba 0x3914739c92b0d06 0x93c2dc894915b6 0xbd41cb45b99b5a) (w 0x1a42dc8a191293 0x5b450c45b9849e 0x93c03485b902de 0x286628c903a8b73))) (q (q (w 0x21482287c916dd 0x42450cc7af1432 0x5bc28c85811baa 0xfe44e483e89c8b) (w 0x1ebc25d904707f3 0x14643e487bf0336 0x16046ea85050a06 0x1ecc722816f0a12)) (q (w 0x16e428c8dd519fe 0x1eb22dcc24f0b02 0x6f40e18a3b1602 0x36b403485b9033a) (w 0x11ec1f78b568b73 0x10e4222900f1f2a 0x3f45f6800d1a06 0x2146824b018b72))))) (q (q (q (q (w 0x3f45f68b011022 0x342dc8d15049e 0x15547ed86de9603 0xe64136805f053a) (w 0x25741a0833d0446 0x36b4580824f0566 0x2c065808adb1ce6 0xe641cb82f50409)) (q (w 0x2c04682ca9f19ff 0x1c2a68ac16f1603 0x25cc7c4858509aa 0x12144ad86f90e6e) (w 0x2d1c35e86bb0902 0x2b6c7d84e45831e 0x1c443ac8e4501aa 0x1c5438681f90dee))) (q (q (w 0x34540b6816b02c2 0x93c6d68b010286 0x21422288e483f3 0x3d45f688091a06) (w 0x248237bc00d01fa 0x12438c470d9f5e 0x1c3471b89f706d6 0x2ed42aa84bb0ae2)) (q (w 0x34008805f1a06 0x3f5c70881f48e33 0x1c3471b4b0186d6 0x140c25d8a351602) (w 0x1c641ce8ca9201e 0x1a437b8adb0336 0x14242dc824f0b02 0x3cca37bc1f90a22)))) (q (q (q (w 0x5467f471981fa 0x1bdc38c8dd915b7 0x1bde0fc85110b72 0x5bc38c816d1bb1) (w 0x16e40fc85110dee 0x38844028e3c83f3 0x7e40d8819d0b72 0x5743ea45b99b5a)) (q (w 0x3d47f346f782ce 0x58c0aa87589603 0x1f540ac87109a2b 0x6c42dc86f71a2a) (w 0x7e66d681f9037a 0x16e60fc8bed1f49 0x1cfa36cc6d90765 0x5b439f46f79292))) (q (q (w 0x16e46d6c16f1293 0x1a1c45b41f983f2 0xd7480c45b9911a 0x16e47d0895d1c23) (w 0x160403481091baa 0x34da71ec1f9049e 0x1464842879316de 0x22cc45a87bb0bae)) (q (w 0x245428c8a1896df 0x1a471e810f16de 0x177a48ac00d049e 0x15542efc4b50ab6) (w 0x16045a64a198ab2 0x28642228fa10a22 0x245407e8efd0a22 0x189248ac1f901aa))))))) (q (q (q (q (q (q (w 0x304477e4b6f990e 0x156c1f58ab30b0a 0x155423988a3096a 0x11ec74b84450ab2) (w 0x175c1598b6f08ea 0x141426188cc9823 0x144477e88cd8a06 0x30461278c110a12)) (q (w 0x156c2b88a2f141d 0x15542229062990f 0x3aaa71ec2b3190e 0x144477e85030986) (w 0x22744088e3d0a12 0x24540cd85b91822 0x24560fc824f00d2 0x36ba12dc25b0f75))) (q (q (w 0x6742dc81b1032e 0x24560fc8069122a 0x7e4608c0690b71 0x31c0ed81369c7b) (w 0x8441098e989cfb 0x2a7c0778825041e 0x81c101833a81df 0xcec4c488a28677)) (q (w 0xd7454f901901de 0x3be127895d0682 0x84c38c8eb5170d 0x1ecc3ba820f0422) (w 0x146477e835f081a 0x160407785090a22 0x14445d28efc81df 0x13242a98c870a12)))) (q (q (q (w 0x227438a86851256 0xacc48a81f901de 0x652077c24f1c7a 0x10363d987111602) (w 0x1f646d485711865 0x10343ec87d50e2b 0x6740de81b10386 0x7e448a8e3d01de)) (q (w 0x14442818efc81df 0x6dc3dd47758a12 0x54c0cc87df01ea 0x400440047d9833a) (w 0x1ebc72287ac922b 0xd743e387b10f7a 0x410c2a7498992ba 0x2c840c784b50d76))) (q (q (w 0x262407e8efd1b5e 0x1a1c3d2498981aa 0x25a5c3d0771603 0xcf4121cb6b0486) (w 0xd0423a8989170e 0x175c4ae908516de 0x15402e82b30286 0x7e42dc815f02d2)) (q (w 0x3e840778069049e 0x3f480c405583f2 0x144428c8efd119a 0x1560fc80550a12) (w 0x233641286870edd 0x1a1c46b4989816e 0x2e1e0b288250676 0x2f405f8de11145))))) (q (q (q (q (w 0x275419d417182e2 0x2e1c0b8815b0ae2 0x3e844ae83411312 0x1c643d94171849e) (w 0x130c753433b816e 0x3bf419d8775017e 0x1540b885110a32 0x1a40fc80ef0b72)) (q (w 0x54c07a87ac80ab 0xcee0af87d482e3 0x5c619d81710331 0xcee0ab81650eb1) (w 0xcec388815b0fa9 0x6f40d881c302e2 0x3bc2dc8055033a 0x3dc202ac1f900d2))) (q (q (w 0x37c202ac05503f2 0x2d347d040ef8022 0x3bc77e8a19088a 0x35e406a80f51baa) (w 0x3be02a85810336 0xed41888edd09a5 0xd040b8c66b0762 0x16945cb833d0c6e)) (q (w 0x25145188b9f0446 0x11145a641f98bae 0x367a19dc5811432 0x8ac15b85bb1486) (w 0xd5c34f86d30e8a 0x1a5c34d86a506b6 0x25147e089730cde 0x1d1c520895b1286)))) (q (q (q (w 0x175c39b873b0e72 0x15542228e968b4b 0x16242c2847b0ab6 0x39c07085a48e33) (w 0xcee38c804f0676 0x141c4a1c4c31145 0x406407e81f907d6 0x19bc1ae833b1dfa)) (q (w 0x3414c83230bae 0x1cdc3a387410e02 0x3e8438c873912b6 0x1dd20fcc5b91b5e) (w 0x3bf480c80fd1286 0x29b40fc85110a32 0x3be02a806901de 0x16e20fcc4bd0c95))) (q (q (w 0x18645a6433b82de 0x169459285888e33 0x1c646d780e701c2 0x3bf414c85810c32) (w 0x3f44ba40e78646 0x228c261884101aa 0x5a402e86191b5e 0x1696077805502de)) (q (w 0x169477e851101cd 0x13c034833b02d2 0x3e8402a80ef02de 0x1eca073c0ef02de) (w 0x8141ce40ef989a 0x169654f833b840e 0x83c10981190709 0x13bc1af80ef1f56)))))) (q (q (q (q (q (w 0xd7e2d288cc81df 0x16963be8c591145 0x1c66073835f15b6 0x12d41018ee51641) (w 0x250e1048b2d07a2 0x14440b587111f62 0x3bc4668143135e 0x16744aa49458b02)) (q (w 0x193432782230682 0x228c325833f0672 0x193c5b8459d8bae 0x24ac517864b0672) (w 0x22d444e868502b6 0x2fc0b687750b3a 0x1c644a280bd016e 0x1f52073c06901ce))) (q (q (w 0x167648a81bd0362 0x35a42c581b10819 0x2a6479681190b3a 0x15c42a9440d833a) (w 0x6f40e187ac8b17 0x54e79687d902a6 0x56438cc1b10e21 0x20a23bac59d1a9e)) (q (w 0x3cb45d747198e32 0x65c0a981651052 0x6c46d74153833a 0x3420687d98b72) (w 0x1c540d885b8881b 0x10341af801519fe 0x1c621afc59d033a 0xd7c206c15f02b6)))) (q (q (q (w 0x1a407381530b3a 0xbdc7d240e780aa 0x3dc413b839d06bf 0x1c5437b8f708e2b) (w 0x3dc202ac0e700aa 0x15607380551b5a 0x3eca073c317030d 0x61e02a8ea317da)) (q (w 0x1540b6816f0ecd 0x15602a8ea3030e 0x61e02f800d1a05 0xc5e54f8c6719fe) (w 0xe6237bca6d19fd 0x61e54f8cff030e 0x1a3a38ac4750c69 0x10a409e49158632))) (q (q (w 0x354c4554945884a 0x1ea434187a492ab 0x26266218d0492eb 0x26242aa4a438ab2) (w 0x3e546bc8fa69313 0x34144318d030c22 0x26242a3824f00aa 0x15430988a31486)) (q (w 0x13d406a833c9313 0x35fc1f784a70486 0x1ca44ad866d0682 0x14442c287370e72) (w 0x2c8a121cfa1049e 0x36bc80c8f970a32 0x3ad46bc80d501fa 0x111474b82431dfa))))) (q (q (q (q (w 0x344c103864f00b2 0x1934323855b0ae2 0x154c5948a370ab2 0x1694127877d153e) (w 0x184474b424397da 0x1cdc39484f107de 0x28de2aa855b0b0a 0x290e2f68047086d)) (q (w 0xe145ca860918fd 0x3d429f8a431d36 0x35fc0428daf0336 0x10441f78f5508ea) (w 0x11142218e1f1d2e 0x93c79b8a9f0b02 0x3bf451b854713ca 0x2fb47d084b50986))) (q (q (w 0x1df4583805500d2 0x8441078e9a946f 0x3bf42888a370423 0x2fb42d282430986) (w 0x262479b8a9f00aa 0x90e02a86130efa 0x3ec2077c0ef135d 0x2626121816d02de)) (q (w 0x103a4abc9570e81 0x26244514a37928a 0x2f405f864c9313 0x1c442888942817f) (w 0x1a40b5816f01de 0x262412181430b02 0x250e0428dae81df 0x184474b88cd02d2)))) (q (q (q (w 0x3bc127824300aa 0x90c4c4877d017e 0x1e0a077c0550c26 0x3452121c1c50386) (w 0x26266a78167037a 0x1dd62ce815d0ee9 0x31f2521c1bd0eb1 0x4429489650886)) (q (w 0x31447e6907a9533 0x3f456e82ed1532 0x2a6645980fd830e 0x2a640d8880f01f9) (w 0x28ec2c089930e32 0x3f60a9859d033a 0x1a1644686851175 0x2a6603480ef01fa))) (q (q (w 0x2a6456dc1b11b51 0x1a4077815301fa 0x54c51f8a3a81fb 0x3bc07e8685147f) (w 0x3f451f8adb00d2 0x3f603480ef02a6 0x54c07e8bed0fb1 0x1674206806901de)) (q (w 0x3be077806902a6 0x3f8c3ef81bb0f25 0x203c0d888b281fb 0x15430980ee82a7) (w 0x1036082819a81df 0x11ca342c43f159d 0x6a43e047d9887e 0x2a662228472947f)))))))) (q (q (q (q (q (q (q (w 0xe7256dc1690335 0x19740fc4b2384ee 0x2c9654b868e83f3 0x2d36006816f1a05) (w 0x13fa5b8c4430a9d 0x1b3a5c3c3d1079a 0x115c2f046cf82d2 0x3d41c245e187ca)) (q (w 0x80c1038fab067e 0x2d2a5cbc213041e 0x40c66e4b4b82d2 0x110c0b78554975f) (w 0x1a161e786849887 0x3822626c4c51521 0xacc3104b7196e2 0x321e22e869098fb))) (q (q (w 0x10fc5654cdd9596 0x11145a64cff879e 0x341615e8c069a07 0x27426a7c5af1e45) (w 0xb4c7474d539f6a 0x35e60dc87829ad3 0x38226d4c0f7169d 0x1e126f0c3e50982)) (q (w 0x1eb271ec1b5037e 0x341c0cd4d799af2 0x3a0614880729c8b 0x33ca74ace890b25) (w 0x1cfa679c93b170e 0x13fa0b1c16302ce 0x5466c44ff8846 0x34274cc3d307a2)))) (q (q (q (w 0x59c57e40b5816a 0x4fc18d80d281a3 0x38f46bc4ea78272 0x38f655588729af3) (w 0x1e12755c0791f35 0x202a3c2c1ad0346 0x2e1682b87c5170a 0x3aee48681b1116d)) (q (w 0x67c4004ee39026 0x1eb2772c7df0f76 0x70c3e64f238352 0x41c66b4f33916e) (w 0x3d7e0d488a89eab 0x252a7b1c0851bd9 0x1e4a4a5cec501b2 0x6fc3ce4ec580f2))) (q (q (w 0x2e3a121c2430f8a 0x12942cc4f978bd6 0x20b605c882c9f33 0x3c8a56acec915a9) (w 0xb146c64f238346 0x2abe1bb8aae9b1b 0x1e624bcc4a512f1 0x3eae4558807035a)) (q (w 0x24327d7c3ff1321 0x68c4054f339e66 0x3f462ce88af0fd2 0x4e24f1c9e3031d) (w 0x20527ebc0c701e2 0x1d4a7f1c80708f6 0x96c45747538216 0x68400b42438486))))) (q (q (q (q (w 0x3f9e169863484b7 0x22aa7ccc1ed1f31 0x2e841da4ff99ff2 0x3f9e3048fe6a003) (w 0x3c8c3d781b50fa9 0x11fc6034ee59dca 0x17d45c186349e47 0x1e8c113878e8beb)) (q (w 0xbcc13981149707 0x3b3e7678d92a00b 0x40161cc9005072d 0x405e030806b04f5) (w 0x3492526c1551499 0x9dc1024b1f963e 0x2bb61a68aeca05b 0x221a75ec2a91d79))) (q (q (w 0x166281dc929044e 0x3c8a821c4a503ae 0x17e46cf4f23857a 0x411e35986fa8bf3) (w 0x41363ea81b90f0d 0x93a7fccff911cd 0x1f32829c6132022 0x1ff282bc92712da)) (q (w 0x383282cc87d0362 0x2b92831cd8710aa 0x32943fe4adf95be 0x35a616c8d68a0ef) (w 0x418283dc25f1701 0x16c72f50619c8e 0x764692508397da 0x1e163c2904ca123)))) (q (q (q (w 0xcfc6ba81030409 0x4136042886c8207 0x13d2685c3d31a15 0x353c3fe50958e5e) (w 0x4440194d4f9396 0x27a64f484f6a12f 0x2a7a84cc0851009 0x4264460509b93a6)) (q (w 0xeec1b98c44a133 0xdcc4e68300a13b 0xc061dd8a23213a 0x66408381010e69) (w 0x1a9a84ec1cb17b2 0x1e431f509f86b2 0x1e404b87a88c7f 0x428e21a867ea143))) (q (q (w 0x429604b806b03e5 0x24a434c10b10d1 0x17a463950a783e6 0x38da639c67f0cfa) (w 0x3bec1da50a982de 0xd64144822e9df7 0x1abc1da83b30616 0x93414e50ab8e02)) (q (w 0x257c823811a849b 0x4296852809aa08f 0x63a117c24d045d 0x28606b811b0142) (w 0x21b206bc43f19a1 0x54439a424d9f02 0x1ea47f98e05032a 0x1f440de87f3038a)))))) (q (q (q (q (q (w 0x6740d888170386 0x3cc76687349f03 0x1fcc3d48f8101da 0x6f40e288170fa2) (w 0x1cd27c0c1b10386 0x3b657580f301da 0x3c243f981b70fa2 0x4846444ff3833a)) (q (w 0x42be1b88d38a15b 0x251c16882d70282 0x42b404a80930312 0x3222858c8df1242) (w 0x1ac16b8d3906e2 0xddc85750b38fe6 0x42cc85ac3b9215f 0x1cd401390b100d6))) (q (q (w 0x1f4445d80b702be 0x42d2858c7f30f52 0x15c483c50b380d6 0x42cc16b8d390196) (w 0x602859c7f300d6 0x42c43f990b3215a 0x6bc0d287d10f52 0x6747f988170356)) (q (w 0x34e27f9cf811176 0x34e25b4c0cb16d2 0x42bc09b80431972 0x1fcc82490af16d2) (w 0x6740d781a50f52 0x2da67f98f811176 0x2da47c0c199102d 0x3e025b4cff3033a)))) (q (q (q (w 0x3fcc5b487d10356 0x388c40b4b69833a 0x16547cc8c9c9f03 0x16340be80949fe7) (w 0x23e047818882fb 0x10cc0be458d8b2e 0x3b2c826417d993a 0x2da44888f2511e6)) (q (w 0x24447f9817d033a 0x248446f819d16d2 0x127c2739078a09b 0x237c0ce8ff30b2e) (w 0x15a45b489111242 0x2da44888f81209a 0x24442b485969f03 0x1c2826c19d16d2))) (q (q (w 0x251c24689d109ce 0x363469c448d8dc2 0x30926c6c6e11dea 0x363484e842b091a) (w 0x205c5b48911033a 0x1f447c087a9034e 0x248446f904d0c3a 0x69c84e8816891b)) (q (w 0x30967c087a90fa2 0x363627381570305 0x69c40b819d0a82 0x248446f89470fa2) (w 0x3e043d4904d0856 0x20f474f4c25984a 0x237c8268b691222 0x3e04246886d1242))))) (q (q (q (q (w 0x36343a4448d984a 0x123449a88df1242 0x69c40b8b691222 0x6743e88f810f52) (w 0x12365b489110ad2 0x1d265b485691221 0x1652612cdbf00d1 0x24440ce848d0e92)) (q (w 0x1394347448d96d2 0x248424f85730b2a 0x2da4488819d11be 0x1f443f981b30f52) (w 0x24440ce8cf7091a 0x2484780448d96d2 0x2da4488819d11be 0x1fca246c48d0e93))) (q (q (w 0x6745754d8d8ad2 0x16548218c9c9b7f 0x1f440da8d8c9deb 0x244424688bb0e92) (w 0x55c2c54d8d96d2 0x36342cb849f09b6 0x205c3d487f31dea 0x1f440d481bf036a)) (q (w 0x244424688bb0e92 0x237c490819d16d2 0x1d2623d8c5a891b 0x36cc0b08e4f0995) (w 0x256c3af8ad296d3 0x2fd262dc35d0d7a 0x2d3a5fac6bd12b6 0x34343e84d8d99da)))) (q (q (q (w 0x24aa77ac88906ba 0x73c3e88a130c2a 0x2e72495c48d0332 0x177426a83130902) (w 0x19bc33685890b0a 0x1bec37f895b1366 0xc4e1ae895f208e 0xc4c3e881cf01d9)) (q (w 0x237448f892b01aa 0x3bd2076c86d091a 0x1d04380895f069a 0x3b4479847b0b12) (w 0x3b64368939091a 0x240c240cda90fa1 0x24e407685110a32 0x29046e58fa881db))) (q (q (w 0x177623d85890e76 0x1ba632a86e905d5 0x13ca495c16b0aa9 0x372e3b884b50e52) (w 0x3bd617a80b70739 0x40f2780c1a70f75 0x35ca7c0c2f50722 0x80a823c16d0176)) (q (w 0xcf419c823905ea 0x42764f68ad2a09b 0xce2856c1d71585 0x152c23950af86da) (w 0x20622c8c5912163 0x356c62250b38ff6 0x42d66a7818e9ab7 0x9ec85bc05f1699))))))) (q (q (q (q (q (q (w 0x42de85b8d56a173 0x42ee3dd80dd10e5 0x2f8a5d0cba11c79 0x127c2cb4e3d8ace) (w 0x50c59050bd83ae 0x115c6308555096a 0x430630b8f5aa17f 0x430e2bd81e30b29)) (q (w 0x3ca2862c617049d 0x1652821c1d72086 0x2312863c57b039a 0x376c33c50c9970e) (w 0x19cc21b50cb974e 0x433e3038e08a19b 0x1564633805f1ae5 0x1d4c10350d182d6))) (q (q (w 0x35f41cb8f971c6e 0x289c33f8863119e 0x4400a80169afb 0x27945528ae6a1a7) (w 0x2a962b3859313aa 0x1fa213cd0b904f1 0x42e64578897108a 0x2e527f7c9cd1fdd)) (q (w 0x433c34546738ce6 0x3640d489dea19f 0x435e2898a18a1ab 0x22aa4a5c1a91295) (w 0x36c27950d99e92 0x6a459550db8a2e 0x23dc51487c2a1bb 0x6e40dd81b3115a)))) (q (q (q (w 0x26bc7708deea1bf 0x1f9c6598808a1c3 0x3b3456c89aea1c7 0x3444d74ad99c0a) (w 0x23dc4048b091c0a 0x67452e8efc81a3 0x16340be8ff29613 0x1f9c52d88fb118a)) (q (w 0xc6c5848809033e 0xef41b887c3077e 0x20220bec19d1dfa 0x6dc0d587e72072) (w 0xdc43e1817d11ee 0x5f677e819d077a 0x5f441b82d7077d 0x1f0a0bec19d1976))) (q (q (w 0x6d40de81a301a2 0x3460be88ad1dfa 0x1f9c2c6ccb31df9 0x3bbc4044b0981a2) (w 0x2c260be88ad1612 0x202262ac03918a9 0x70c0d887c315b2 0x3443f38b0911ee)) (q (w 0x3460be8efd115a 0x20240ce81931db5 0x1e6c0dd87e7035e 0x263c06888f7209e) (w 0x23dc82781af1012 0x5f6068879b033a 0x3b620c9c19d131d 0x20240d688ad1de6))))) (q (q (q (q (w 0x64e068879b0326 0x1f9c0d0898f1011 0x3443cd819d0326 0x1f9c2c688088327) (w 0x64c3e181b3034e 0x64e0be80d10f36 0x16360ce8c8b00d1 0x69c3f3905b1011)) (q (w 0xdcc3e190070366 0x3443cd88fb06f6 0xefc1de825f1dfa 0x35144d74b09833a) (w 0x3bf40c9819d140a 0x1f9c77083989967 0x401c65988090342 0x3443cd88fb15ca))) (q (q (w 0x97c2c68efd0326 0x2c240ce83bf077a 0x65406481129613 0x1f9c0d38ee11012) (w 0x2c241b890df0f86 0x3443cd819d077a 0x3262c68efd0326 0x3c2a0c9c9fd135d)) (q (w 0x438a2c6cde9193a 0x3bf445681b9035a 0x3443cd817d0192 0xfc07c89b08193) (w 0x5f60b08efc81a3 0x26a4d8c3771681 0x23147764b09893e 0x10dc7bb4cb391f6)))) (q (q (q (w 0x257430a88fc9a8b 0x1b4298890513e6 0x11d423d809511ca 0x32447d88c50b12) (w 0x10c65988f703b6 0xb1c42f89b1115a 0x27cc24788e49db3 0x1d04380895f010a)) (q (w 0x32447d88c51db2 0x26c4456804303b6 0x123e163885f1012 0x3244af867f13e5) (w 0x351404a4ed9915a 0x1bfc4d9858908ea 0x31c08b802f1db2 0x123c0a0813f019a))) (q (q (w 0xb1c12f826310be 0x76c06488fb118a 0x26c40218cb311ee 0xd042ea8ed8891f) (w 0x324159895f0c4a 0x4841354d45915a 0x10b421182330066 0x33406383e9041e)) (q (w 0xc4431e80a89db3 0xc9c1948051003e 0xec44828b4712de 0x4e41a0837d01aa) (w 0x35141278ed90282 0x32447d88c3118a 0x1bcc380838710f6 0x25c439d8a410e82)))))) (q (q (q (q (q (w 0x3bf44d888ad08ea 0xfa4066818286fb 0x1b41be89470856 0x123c04d809300c2) (w 0x23dc0ed88fb118a 0x20240be80431966 0x126c7b188e486fb 0xdf44808f2f0136)) (q (w 0x2024021821703b6 0x1441838a8886fb 0x1bcc1938329003e 0x156c2c382870e82) (w 0xed41d882850306 0xca400f869c891f 0x1aec4eb818f064e 0x26c23a848f0df2))) (q (q (w 0x4e41a0825f01aa 0x230c41a88f90282 0x5cc1c3887b0192 0x92465988f703b6) (w 0x3bf44d888ad0086 0xdf4284880902fa 0xfa4211803282e7 0x24c030806d041e)) (q (w 0x76c090825f04b2 0x92606380cd0086 0x24c135806d15d1 0x123e4c38f148847) (w 0xb421182c710be 0x2314124813f022e 0x202402181db11f6 0x31c066837d0a12)))) (q (q (q (w 0xbc21b424982e6 0x1b409f820f07d2 0x25412f826300c2 0x33406382490136) (w 0x23141be850902e6 0x3c1c02181db11f6 0x23ec802900e8087 0x10c77e81611dfa)) (q (w 0x31c7e689ae82e7 0x5f477e806b0302 0x255c04d424983b6 0x156c28489470b0a) (w 0x60403090e086fb 0x76c0be88370196 0x9261248efd0086 0x6040358a5b106d))) (q (q (w 0x3bf402181db02fa 0x22b44f9837c8847 0xdd42118e011682 0x604231806b106e) (w 0x32447d88c50306 0x32cc0be804311ee 0x5f6124803903b6 0x20dc035848f0129)) (q (w 0x23140be80cd0196 0x10c56c880911f6 0x76c0b9885f1dfa 0x34a021c2490072) (w 0x180c6c2417389d6 0x5f47c283b482fb 0x19e433e85d50682 0x391413d417d8192))))) (q (q (q (q (w 0x15dc567817c8493 0x23ec4628c9b0cae 0xd045c543759202 0x1c044d983b512e2) (w 0x23921bec7650ec6 0x361a211c0850c2a 0x118e32d821b0c3a 0x1874247c6571b0d)) (q (w 0x27c462f449b842a 0x1f0c43d88091a9e 0xb9c3f3816b0c7b 0xd041bd81790286) (w 0xeec1df8399072a 0x195c64d88551342 0x126c41b861d1dfa 0x14c47ba465b88c6))) (q (q (w 0x195c47d88c5140e 0x5f4298837e8d3b 0x36141ba84610d3a 0x22b415986571936) (w 0x23ec462885f0cb6 0x185c231849b0c3a 0x2024211885e82fb 0x1e6c3278e6886eb)) (q (w 0x2a5447b8dd520c6 0xdd40ec81d103aa 0x241443d80c90c2e 0x3b5a0bec61d02fa) (w 0x32ec370885f18ce 0x97c18e8837200e 0x5f41df83bd10aa 0x5f630e8efd11f6)))) (q (q (q (w 0x202430a90c111c9 0x118e0e78f2686eb 0x66c06a8c09179d 0x23940cb84630f86) (w 0x185c42f861502d6 0x3240be88ad06ea 0x43520becefd10f6 0x21244ef43758566)) (q (w 0x118e15980c90f86 0x352c0e78e050325 0x1c044f9895e8327 0x156c2c38741140e) (w 0x4a44d78d030d9e 0x5ac0cd819701e6 0x1e6c244807b11ca 0xeac2318d4b0326))) (q (q (w 0x217c43d82270192 0x1bcc11444639dfa 0x34ec31142298d5e 0x1d043b28ef88937) (w 0x1e6c15a84890452 0x66c0cb80d503aa 0x118c45680c902d6 0x217c43d82271dfa)) (q (w 0x196e2988a0688c7 0xfce2df85d907e5 0x1c4c47f86010bfa 0xa7419480df0d36) (w 0x259c4eb87471482 0x20d44af86f90dfa 0x1f411380c91186 0x176615980850106))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c520820107e5 0x1be437e826f0506 0x1c4c1d38ec10db2 0x3c8434d8743041a) (w 0xacc041807d010a 0xfce3be8a1c8507 0x1af4354832b05ce 0xa0c0a280df031e)) (q (w 0xd241a1900d1206 0x10c3f385d913e6 0x23e445683750f86 0x16d406488c3106a) (w 0x202476b887b044e 0x240a021c85f08c6 0xcac17382e907e6 0x51462f86bd0d52))) (q (q (w 0x9c434c428381be 0xbac19588ff0dde 0xab480688c311f2 0xa0c79086e7041a) (w 0xd4c1a2834f120a 0xe1c461883511f2 0x1f9c04182270b6a 0xef40f387c303c2)) (q (w 0xeec75e83988507 0xca40a186ef0dba 0x79c6a7828313c6 0x202476b8043077a) (w 0x89c0648efd08c6 0xef2021c85f10f6 0x5ac76a428383da 0xa0e42f82831dae)))) (q (q (q (w 0x3540e989df0f85 0xab6064819b032e 0xab2174c1d31381 0x22b41598ed702d6) (w 0x1f0c06a89de855b 0x3240eb81930332 0x24144f9895c868b 0x7a42cc85090a6e)) (q (w 0xdd447287c30932 0xab41a28809010a 0x23dc14188ad0566 0x89c0648efd0086) (w 0x3642021c85f10f6 0xa0e4828a9d0c06 0xd1647e817d201d 0x196c3e140438086))) (q (q (w 0x21ec46289f30696 0x31d21a7c8ad11f6 0xfce2b583e507c2 0x156c2b38d9b11ed) (w 0x30417f44638192 0x1a7624485868d33 0x5f447e82270559 0x217c1d5887b201e)) (q (w 0x122477d42ad9dfa 0xacc3cd82ad11ee 0x32442f80430682 0x9b41738a9a855b) (w 0xd14113829d064a 0x275c4b382b310f6 0x10c1a0895f0df2 0x1b3e77e80c910be))))) (q (q (q (q (w 0x239436cc1e91381 0x89c19480851a9e 0x275c47d887b118a 0x10c1a0895f0df2) (w 0x202415680c910be 0x14d44bc42ad8d9e 0x1d0e78689c30dcf 0x21ea156c2ad0689)) (q (w 0x217c02183410bb2 0xd1421188fc868b 0x1b3c40482ad11ee 0x79c65d42ad90be) (w 0x3c5c42f43459352 0x356c1478a9c8847 0x1b3e1a28ed68bb3 0x156c6ea858511ed))) (q (q (w 0xefc3488d8503da 0x9b414e82a91ada 0x1b744d983991392 0x239437786f10286) (w 0x108c042832913c6 0x23f411386cf1a9e 0x187443d80c902fa 0x22b4021834110be)) (q (w 0x403c0c58efd055a 0x1b3e0e88a5c8847 0x202477e82ad115a 0x359c3cd47638846) (w 0x3240ec81d511ee 0x255c7328ae492af 0xd0430e817d11fa 0x3c724b8c9050f86)))) (q (q (q (w 0x3cc24bcc2a9056a 0x23dc1418d910c06 0x2c141df879b03b2 0x5ac52d4283920a) (w 0x356c141825f200e 0x1f0c02188fb12e2 0x108c40489790ec6 0x217c15688ad1dfa)) (q (w 0xa4c6c28d5a8507 0x361480747638516 0x25c41478c6692e3 0xa0c1bc8373106e) (w 0xab445684231012 0x1f9a021c0431dfa 0xdc477842838c7a 0xec418386a0855b))) (q (q (w 0x1f5c335877b0e02 0x16ea211c2bb056e 0x1bf43a38a410bf2 0x175c21183b50df2) (w 0xb9c0528a1d120a 0x240c064883511f2 0x175c56b8d86814b 0x1dc430e8905149e)) (q (w 0x118c78744238682 0x275c4d984231936 0x10c0be88fd0de2 0xc9405283288847) (w 0xd0447f877d0846 0x23f4456838710f6 0x108e77e890302fa 0x23f447f877d0149)))))) (q (q (q (q (q (w 0x2961c383250652 0x180c327882f1209 0x118c348868f1936 0x17e61d8861911ca) (w 0x29044d986f90ee2 0x29437786f113ae 0x29647e89030192 0x142429b8e0311ed)) (q (w 0x180c647463d8192 0x14dc2ea8bab11ee 0x281c750856d0a12 0x1f0c30c88e5069e) (w 0x108c05289f30696 0x21ec064890302fa 0x2964568efd0086 0x108e021863d1e1d))) (q (q (w 0x2742052d00d0149 0x18f62c9868f0cc2 0x1f9e244849b0d39 0x401234ec9b30d39) (w 0x20be47d8e5102d6 0x7443e18a9512ad 0x20be4178a5d120a 0xefc3708d8f14bd)) (q (w 0x18647744957877a 0x29e24b8c82f1012 0x1dc41bc89051baa 0xca40a189d7200a) (w 0x79c1a08d4f13c6 0x2c1476583bb1012 0x23ec43d80c90596 0x10c481817d11fa)))) (q (q (q (w 0x1604052900d1dfa 0x25e44b8879a92f3 0x240c0be88fd10f6 0x2948068efd0086) (w 0x378457c83e892e3 0x25e679281ed165e 0x418c482864f1571 0x1f0c0be88fd0c3a)) (q (w 0x23dc0ec81eb1a9e 0x403448180a512e2 0x40344818ba910f6 0x18744ab897111ee) (w 0x1dea052c0a50086 0xab43358d4f187e 0x3a3c16283bb0682 0x2414327865f0bae))) (q (q (w 0x23ec0648a1d1b0e 0x1df447e88090c3a 0x3bf41ca827302fa 0x34fc15349038086) (w 0x240c1c880bd05e6 0x3bf402188fb118a 0x403c0a180a50446 0x240c0b58efc9207)) (q (w 0x5f441788fc9207 0x403c77e804310f6 0x1dc456b8d56905f 0x175c6a7832713ae) (w 0xeec4828341055a 0x401447e82c51ca2 0xb9c47d887b02fa 0xe6413b8273072e))))) (q (q (q (q (w 0x20bc77e80431206 0x32647288e8e855b 0x20be1398d870632 0x361a156c2ad201d) (w 0x1d0a481c21b0cc6 0x2c224abc8fb118a 0x44c0138d071ab2 0x75c0cb82a7016e)) (q (w 0x10c47d88c5132e 0x317a052c0a50446 0x2944048d4f1816 0x1f0c1548efd10f6) (w 0x108c3e140a592ae 0xd044f9834b140e 0x17e415688ad10f6 0x1dc4807817d11fa))) (q (q (w 0x32437c87370eb6 0x108e15688ad0086 0x1aec0528f410b2d 0xaf43cd842313ae) (w 0xab445680c9076a 0x187c5b0847511ee 0x239423186910c06 0x1ddc52080430c32)) (q (w 0x118c347864f0cd6 0x23f42eb861911ca 0x296021900f02fa 0x193c78784630d1d) (w 0x29437d895b0cd6 0x403c0be88fd0bae 0x256c0b840a58086 0x2943a087390e02)))) (q (q (q (w 0x32441a88f90bae 0x5f447e8683115a 0x4012052c2ad201e 0x326c2a48d87042a) (w 0x29448286570c8e 0x5f43be861d11f6 0x10e77e8043201e 0x27cc1a7856d1935)) (q (w 0xab480780430682 0x2d14346404391fe 0x5c67988a9c814b 0x16320bec2530ea1) (w 0x16c12442ad83be 0x3d0c404434f84f6 0xddc42f834f0847 0x10c48082d90776))) (q (q (w 0x32a46338282869f 0xe5417383990286 0xddc309834f1dfa 0x20dc16c83bb0682) (w 0x108a141c0431202 0x33e4522885f03a2 0x24040468613129a 0x1524325434f8086)) (q (w 0x197c211c3970d1e 0xd3c141858d85e6 0x2402141cefd201e 0x27ca1a7c0430c26) (w 0x10c48083411ff6 0x9222fcc283201e 0xe4404288090326 0x3b7a0c9c85f1dfa))))))) (q (q (q (q (q (q (w 0x291c3cd819318ce 0xb9c19289d70df2 0x3bf443d80c910a2 0x20dc2fc885f115a) (w 0x23f447283f1044e 0x217c30786111b06 0x10c480887b069e 0x64e1418efd201e)) (q (w 0xd3e1cb85490c99 0x1e6c2ea8db10c69 0xed4523866b0552 0xc944eb86f90ee2) (w 0x23f4113834f05ce 0x24144f9860f1b06 0x1a44327865d10be 0x182462b86131b0a))) (q (q (w 0x21ec06488c50326 0x403c021890111f6 0x10e14188ad1dfa 0x64e179821b10a1) (w 0xa0e285850f0e1d 0x142e4458a791105 0x13c4267863b184d 0x130c17f450f8e4e)) (q (w 0x97c80345f9898a 0x162230fc3bf077a 0x28ac4e847278a26 0x1dde5b681948ea3) (w 0x13c41eb84b700a5 0x1a1c3c087291fd6 0x14e1f785890e6e 0x6c142830f14c1)))) (q (q (q (w 0xed4050811b04a2 0x121c500430f823a 0x186447843d78906 0x1e9c03b807910d6) (w 0x120e0ec81ed102a 0x121e2a78da30aa5 0x332425bc16f0e7d 0x1f0e11c88db0dee)) (q (w 0x1bdc3e182771291 0x3e923e1c23911b6 0x24723e1c7c315de 0x326241ac36106d6) (w 0xc3c1d848379cca 0x1cfc0b18b22861f 0x217e3e180ff020a 0x193c480909d21b5))) (q (q (w 0x19343248cdf096a 0xd043bf8683126a 0x217c40a892f126e 0x20d43e787c3065e) (w 0xd8c1b6891c906b 0x9cc1ca4835906a 0x20d63e1832f106a 0x8e425b485f866e)) (q (w 0x1f0c77a839d10be 0x1df4596435f86be 0x9dc5d6823b10ca 0x24bc3e188351f46) (w 0xd34446435f86be 0xd344af44b7914a 0x1f0e44488bb1272 0x202a41ad035115d))))) (q (q (q (q (w 0xeec360485f976e 0xacc14e486b8682 0x1e0c1a987aa90f7 0xde128803691f3) (w 0x17ca128c42b0965 0xa5434844b38862 0x25c02281f291f7 0x15c44fb80730132)) (q (w 0x114c21e49058ace 0x23cc30b824c887b 0x185474f48f38c2a 0x1cd46bb83bc9293) (w 0x7548258aeb1502 0x21b449088f31292 0x35ca436c6150c2e 0x2486006816d10c6))) (q (q (w 0xe5c84684a305fd 0x2cf427949498732 0x25c62b88e5a92af 0x43724d7c0410279) (w 0x2cdc25549b198b6 0x277e1ef8fae8957 0x33524f8c1cd15f1 0x165a4f9c68d006a)) (q (w 0x2662515c57b03be 0x205a52fc34d1626 0xc5430f40ed81da 0x193c6a64a79877a) (w 0x2a262ad8b0a9503 0x23a54ac0d9179d 0xd2c194408f8122 0x25255cc0d90123)))) (q (q (q (w 0x79c04e4ad7807a 0xbd417b8fb095b3 0x2c2603c8f9495d3 0x25246458e5d1491) (w 0xbb417a82f70776 0x292672e83c09293 0x1f1440581a91069 0x2e145248a3b9476)) (q (w 0x3a947ca4a49833a 0x2074739900f1b9a 0x1844307903d0286 0x260415287889627) (w 0x24fc1da835906aa 0x1a443068ed30502 0x10fc2ad84cd089a 0x1be439b84731616))) (q (q (w 0x1aec1e283ed08ea 0x63c3fc8bf1168e 0x8921acc5132006 0x1f43cf80ab0616) (w 0x13cc50783b5053a 0x1ca449f80771ea6 0x26c14087010d5e 0x423413d87410e6e)) (q (w 0x3f3c237858504da 0x50c2a985590ab6 0x3734801851306b2 0x1e340f98e73201e) (w 0xfcc26582990c36 0x17843484225947a 0x17944fb8c7506b3 0x20723c4c5a30ba6)))))) (q (q (q (q (q (w 0x2c4c4a48789044a 0xbd417b8a3d1492 0xcbc005833301aa 0xbc013810b01f2) (w 0x89657481050532 0x89611282f72029 0x3e541f787f92029 0x50c739900f1b9a)) (q (w 0x186430b903d103a 0x42c07c82f505ee 0x2ba41128105049e 0x2f740f18f3e844b) (w 0x11646fb4789993a 0x25c146827a8f3f 0x274441e8b7c9293 0x164c5b28ace907b))) (q (q (w 0x28f430d883d0ace 0x270c68c8c74907b 0x3cac2f385e50012 0x15dc68c49818016) (w 0xf942658b32941f 0x2b3c5be8e3c9493 0x260441e86191492 0xccc17682f505ee)) (q (w 0x28f4017810b0016 0x20f6574832f044a 0x14cc56789c317cd 0x89441e8a3d144a) (w 0x8961978ae90016 0x1fec41ec2152151 0x26061978a3d044a 0x25d241eca3d1079)))) (q (q (q (w 0x18d216dc2db00ee 0x2b1c02586070942 0x12e1358433025a 0x12c16482db049d) (w 0x4542f58f970cf6 0xccc17682f7107a 0x28f41128011000a 0x43a025c981065e)) (q (w 0xc5a087c51d0a62 0x12c096c10902ce 0x12e112800505ee 0x89400282f70259) (w 0x140b786f6825b 0xb2612782250022 0x186a16dcc4f0c35 0x15b434786711e56))) (q (q (w 0x44002810f00c6 0x182c16d811480c7 0xb2414c8a3d05da 0x349a16dc32f0096) (w 0xfa41498295086a 0x198400882db0c1a 0x18c33f862f0cfa 0x4b451e82c90532)) (q (w 0xbd419982250096 0xb6e348832f05ee 0xfa218bca090449 0x98c2f78269163e) (w 0xb6c18b83911c6e 0x18c33e867f0cc2 0x4419982f505ee 0xa641978a3d044a))))) (q (q (q (q (w 0x12e02582c9025a 0x8941c8805f0aa9 0x12c2b382251412 0x18e0a989088097) (w 0x54e6ae8e2b121d 0x24e0ce80931325 0x17bc21390b11c6d 0x444fb8a3d1cde)) (q (w 0x102a164c67f147a 0xcbc164800502de 0xb2617a82250096 0x366216dc4fb081d) (w 0x110416d847308ba 0x1854164810f07be 0x12c51e8011000a 0xbd41978225025a))) (q (q (w 0x43e2ab81f08097 0x4b64dd80351465 0x47a112c3192035 0x41ec6f2411f8d6e) (w 0xb441e042c984ae 0x257c0c7881485b7 0x63a18bc7010d86 0x37427a432f81c2)) (q (w 0xcf2220c5130817 0x8c472444a1957e 0x155e19e83391bc6 0xe647bc85910d21) (w 0x164610a8c8b0c2a 0x39c22f5c6191d2d 0x309481381d90b4a 0x2dac5ca83c104ba)))) (q (q (q (w 0xd403483690c2a 0xcce199802d049e 0xd464581ed204d 0x195c42a462f80d2) (w 0x128c8148de50ce3 0xccc317806906d2 0x18547c84333849e 0xccc19e83691146)) (q (w 0x239a199c06906d2 0xccc01a862fa122 0x1a464585eb049e 0x19ec0f68c8a8cf7) (w 0x93c01a833311ce 0x128a199c0690bd6 0x240c74845eb85a2 0xcca33dc3691bc6))) (q (q (w 0x419464546f78c22 0x20f637b824f00d2 0x1bdc41e803511cd 0xcce1998613049e) (w 0x18640348e510cf5 0x185462990148cf7 0xd41b484a311ce 0x19ec127833300d2)) (q (w 0x8e414f8e4c8cf7 0x155c02583370462 0x1a41b48a3d1bc6 0x12c19e42318666) (w 0x155e1b48db5053f 0xa4c14585910c5d 0x160402590890776 0x7b41b48231049e)))))))) (q (q (q (q (q (q (w 0x1a42ab867b1916 0x282c42845918666 0x1a41b482310b22 0x8c6034808d0666) (w 0x2cb2199ca3f100d 0x3df4102820907a2 0x41c419f45919cbe 0x38c4596462f85ee)) (q (w 0x9645f68e5f1a1e 0x192418e85b3067e 0x18be31782f70672 0x20043dd8bf11159) (w 0xdb462d88f48cf7 0xd3c18e8e8f21ba 0x23ac40387c111ca 0x18643bf8d63139e))) (q (q (w 0xbdc118829904e6 0x2c5f681431cbe 0x41408580f91cc2 0x1bde31790830b22) (w 0x20f617b821510a1 0x2b441c28ed11cc5 0x21441478d84915b 0x3e437b883d115a)) (q (w 0x420c72f85911cc2 0x18be11882f70c5e 0x1bde56e80b71f61 0x24c78d857513a1) (w 0x2002049c19d1dca 0xc5e3618317031e 0x159c58584950f39 0x1a442ad89f72162)))) (q (q (q (w 0x20746e6900f00ee 0x24c18b84958e82 0x354013802f020a 0x15d600586110286) (w 0x20543e78b2b1201 0x125438086c312be 0x24c80186110286 0xcfc014803102d6)) (q (w 0xdbc37b800b0aea 0x3e5430a8b950682 0x16c145828f051a 0x18bc1188397072a) (w 0xc610e8215049e 0x1aec37c895f1f49 0x373480781a921ba 0x262049c143103a))) (q (q (w 0x15640f987a508de 0x1a4454b856700ee 0x207434190b71fea 0x159c01e90a4892b) (w 0x356434883e9130e 0x205c03b87a91392 0x2c002821d092a 0xe64146828f0516)) (q (w 0x284480186110126 0x12c118834106de 0x1f3224ac62f05ea 0x68c0da88131c42) (w 0x3e3440e4575833a 0xcf40148aad012e 0x423424a828d1cde 0xfa4681818704f2))))) (q (q (q (q (w 0x93c5bc891911ae 0xbb454e804b0c32 0x18441cc89c91ada 0x141237bc2f711de) (w 0x12c37b83f90a3a 0x18444e48d6d153a 0xbb446b891911de 0xfe617b8b790732)) (q (w 0x1d4c5c78e371bb1 0x13bc1f4851d19f6 0x15b457185548a0b 0xbd402585048def) (w 0x3ecc07790148a0b 0x2c346b680050c1e 0xe643328a9d1aae 0x1bdc5bc839705da))) (q (q (w 0x1a743d4483d97da 0x244443d80970dbe 0x1a0c1118029126a 0x125414683f9067a) (w 0x9e484690031fa2 0x18640cd8231049e 0x159c2ad84690c22 0x15642a98f8108de)) (q (w 0x61c3c684cb000a 0x1bdc41e804b0a0a 0x1c3417a8a9f16f2 0xe645f6839704da) (w 0xfec73790b08053 0xd041b78092830f 0x3e5430c824f030e 0x5bc0b6820702d6)))) (q (q (q (w 0x41341b787d08127 0x11a41f7861b0ff2 0x1ea401e8096830f 0x119430680770526) (w 0x24c2a7869108de 0x8c430c9003049e 0x5840a181871f2a 0x132c807816b103a)) (q (w 0x81c025870d07d2 0x39cc014816f02da 0x2b3c31e8e3c8127 0x23cc04941878ace) (w 0x61c488802902d6 0x14c44d740938e1a 0x184404943f986de 0x936451824d1f2a))) (q (q (w 0xcf451a883f0279 0x12c1b785310f1a 0x12c508824c892b 0x184c049424d9146) (w 0x42aa049c24d1146 0x366c39e87410bfa 0x2f8c49a855b0566 0xd480181c30c1e)) (q (w 0x185c7ca8dcd049e 0x212c2da86151e76 0x24441f48931123e 0x936191870d030e) (w 0x411c10282730011 0xcdc19f82a706da 0x188c2df82a90446 0x10e42fd85ff169a)))))) (q (q (q (q (w 0x1e043a38a41178e 0x11ec6cd87370e76 0x24c438689350c36 0x3e541f7848d1146) (w 0x3732282d00f1ce6 0x20741b781430ff2 0x8548688b950052 0x141430988cf10a2)) (q (w 0x3e541f788a31872 0x18f62ad900f1ce6 0x17a421885a10a09 0xfa45f1855b0c7a) (w 0x24c38681871222 0x17bc3394505849a 0x7cc5e8809a8b43 0x168421b85310cea))) (q (q (w 0x261c01e90b10d1e 0x20741fd80770f52 0xe5c0b6816b0e6a 0x18646818231049e) (w 0xfa43c6850508d2 0x24c451870d030e 0x2d1480e4093849a 0x2154168908d05ae)) (q (w 0x2a24348424d85ba 0x2444378828f1366 0x356c0f6832904f2 0x9341dd83bf0682) (w 0x13bc24688a30e1a 0x2a947d945059112 0xc3c2848ddf0a2e 0x24d435a86ad0df2)))) (q (q (q (w 0x2ae41ba86f113ae 0x89c28290030696 0x247c46e884b1112 0x1dc3d4807d091a) (w 0x13bc6818dcd01b6 0x20740428f951146 0x15b463b45a1849e 0xf842b58c748bdf)) (q (w 0x17bc46f870d0126 0x1ea41a08e6c8bdf 0x284c3aa895d0fa2 0x93c2c989110a22) (w 0x1cd4246861908de 0x137c2728a7f1522 0x24d4347864f09da 0x400c68188df0e1a))) (q (w 0x17bc49c84690462 0x185473983e109de 0x137c5f144ed9146 0x317a2f7cbe71c12) (w 0x2fd45cc463d97ea 0x3e9a339c511069a 0x34ed03d02d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,8296332496021207130562548075782162),(17,846849518089030855946956030024),(20,12550856858),(24,616558823995375299728004980814),(26,106115153797167),(27,9740205157030922625030),(29,7674638261116055158919),(33,14362787926),(35,7822338328240803946633),(37,1121499123834839191),(38,941344690761965702),(41,1271282688770091462077457424766480533688680471),(42,9150666050926625734753),(43,60755865109067949080404113),(49,1031447472856350753),(50,6383294111765882896523),(52,16644579511),(55,584369360253532965990552436874),(56,66498447125093785481150608),(63,16616952421093939738079907717625036806),(70,16712081601),(71,8117508742071639507089),(72,11437274089914821189654),(73,616567287472367400796730876018),(80,708186330525489717430808944659),(82,129754922918058),(83,465561775529117575319551556915063255744546),(84,282270278373146871828672757766),(87,534854176828936409132123234440),(90,954879131560116373),(95,133605830647955),(100,14362001441),(104,6752269527285920596103),(107,968388282987159687),(115,8117382642381584810124),(118,5030636797278251611682200802041886),(119,9150620989088540336225),(126,864776900026572833),(129,532372856547274895651708911754),(135,614085966231313034007574413456),(136,963870386419859607),(138,1026919683100868776),(143,130869466852459754039705608),(150,67706967165886084789911686),(167,163425615864559321056148537350),(169,1080987069696835665),(177,8855279415932480438384),(184,136355684122809),(185,995394484165582994),(189,121508115734677),(190,2271889873848535090615370587144226),(195,616567287988934787154520408258),(201,133603213615278),(228,6752224489640446550161),(252,133605092925618),(256,194621209395299),(257,873790146729820294),(258,873792345753075846),(259,873796743799586950),(260,124804368777350),(262,14905419600110310195234),(263,873791246241448070),(264,7158174469095842463878),(265,873797843311214726),(272,107214464712872),(274,16107610291),(276,1072112596985051201050039861270),(277,10846928735012546469894),(278,10847144907794660253702),(279,411078048925822023393198867443441444667426),(280,12953509966),(283,8929264569304701395113),(288,1035927981531660455),(289,1008911879848984609),(290,6715407572583371309190),(291,1035927981531652230),(292,529893349359176874090021732504),(294,68915893003516763620647050),(295,1425454),(296,8855446081008154804368),(301,44131105699797611298676765),(312,2170465435547780508135207559380998),(316,1089988769246183595),(317,95669055742090),(318,102266125508746),(319,1008905284121591904),(321,123314123386405015691821122),(323,29319845686869884500394006),(335,9187320823005027131558),(338,12987016787981636984849),(342,8892357587951122882713),(356,5050914272048220563494363479810217),(365,869295894763405457),(369,1080969475564880016),(370,15369437304),(372,8412728721340187795609),(373,11289920815357093109778),(382,837769598330101906),(383,1089971177462849682),(384,75264561364439886183399599),(390,1950157048700657686),(391,239478555724302879372056982676053456799775627191435274),(393,1349350272047792569611518550783156927389179926),(395,8782877627634299040958023794376726),(399,134700644655253),(407,10551929440923711389715),(409,7600770210677578539041),(413,7158178958401818673286),(418,869297544836096145),(423,1094498969097560242),(428,133055672664269),(431,1080966727188471920),(434,41210611520316187947307356373102362654),(442,34154552728566677006180377),(446,7484825708008307072135934813405215),(468,247606446115881701997610811420),(475,15033172027),(491,117269494288329120636485649),(492,14794739153262386675778),(504,133605830910133),(505,136904500224194),(506,12027736546106405347334),(507,827042477460455760500823244872),(508,41376846263335430834019385453212500103),(516,1035945575865450695),(517,12617969311017995788313),(518,100615985512583),(519,1035945575462789254),(520,1035945575865442438),(529,134156727574706),(542,923349534779777160),(544,12618009843414642122777),(547,113263389532298),(549,1040450275608289415),(554,1026942225639629000),(559,53199082463666751790989448),(561,12987503241064501395535),(562,130302598029450),(563,711654513233231905),(565,289712427268365146958739079202),(568,8412728721890346549408),(576,8929192493016213766168),(577,1080987618580373616),(579,8117513250619136376978),(582,16241279009),(583,136905507078316),(585,927839939864977546),(586,22747317934228863776048830940229993565286284247193),(587,132506252411087),(589,1657386791521091632),(591,8412728724089973784721),(592,62871780481835524919836807),(593,136902151168176),(597,594276508710496062912792690845),(599,1080987069898670224),(600,927837191354318878),(601,1080992019110371496),(603,9150449853946866901047),(604,1522279351851835410),(607,118211795427475),(613,1089988771796639890),(617,113652751966364216383176756),(628,133606300901530),(630,599235522680827703766226452567),(639,972895731106586825),(642,329425402496696138554908529686185767018518),(645,931005871429744064899861381174),(647,15054083459546891345990),(654,9187505488733838868674),(662,75264524628598618993475744),(664,9187505488733100589209),(670,8412710711340395880598),(671,1117015867454570648),(673,7626485626920758319577906935300162),(680,1013425378637856907),(683,1121502422638190758),(688,30226576963107594317611036),(698,6752201943598789566493),(703,1026942224498704541),(709,14094147738),(710,16308986037),(712,8965959893568608878726),(718,864778000343506977),(719,15906513073),(720,599217991559095108641208721495),(721,1982691),(722,126456320942227),(727,711652309847171095),(732,12886425664),(737,11437373169657520111647),(738,8597223194669492920498),(739,8486430102296889712670),(743,8523418197380820164758),(744,131956832059439),(748,74962329882513531613905069),(750,4949452671064026619587861047271456),(751,66800936496604915538591766),(752,1090001416717254861),(757,1121502422369673361),(759,9039994599733420802254),(760,1117024664621465768),(761,1080992019110232232),(762,614091105973980459235259318432),(763,72544072590572630381633702),(764,968389930576674995),(770,269902968788123804504984715298),(774,131957301805228),(783,1026926829993549984),(791,133603213631566),(792,67705712670180088998838368),(793,100616656593031),(796,13208395741161340067878),(798,4462429720891308869868042066280473),(799,73146543022279770505740319),(810,1675403390463148084),(813,75264598415563367214678169),(818,1117027414004367540),(824,136905507078321),(825,4462429723612535707182718316175386),(827,4464634531228745654297),(829,4340911071914721138088384624066586),(834,9187505493132019622091),(843,14351864145614343323654),(844,1089987120515678387),(845,14499438098204019736582),(846,599227664146374247484286951471),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,3023169),(854,3514655),(855,3547439),(856,3318025),(857,3449113),(858,3514649),(859,3547417),(860,102816284008587),(861,3383583),(864,9150593972441799458873),(865,3547423),(866,14499591230488700059682),(867,14794739135668052885538),(868,11142297321521979711530),(869,14499591248083033849922),(870,3187015),(871,106115422740633),(872,133605428256915),(875,3350823),(876,8412728721340187746449),(878,3481903),(880,106114617548960),(881,3186995),(883,123708548259985),(884,35365286459710967164330002),(885,2892087),(886,16624574910307145563291670),(889,3547447),(890,113256811585567),(896,3547457),(897,3219829),(898,282280555201983913344918634514),(899,1040449725516685447),(900,3318087),(901,14942313105852063088706),(902,1982693),(903,15052993570294320398402),(904,711649014735487006),(906,1085497268139065425),(908,58034269170230913495998497),(909,34156139369251542462447686),(911,3481935),(913,3187027),(915,12986944724889504055321),(916,3383639),(917,3449175),(919,3514711),(921,1008923974476578905),(922,1089951383434608754),(926,279807093454708262015361998880),(927,1080944184179867760),(929,1026944423118971025),(931,3383655),(932,11843318655411645177888),(933,3481959),(936,73450951431735937397809346),(937,972895730502393991),(939,12618036865563303231567),(940,702641815480746012),(942,36574286196933771584536624),(943,1802357),(944,1085473625417785504),(945,9187320823554715820205),(947,1116972981198831736),(948,1801504180029521972),(951,80273610948714),(953,2454456314850465775970684909076505),(954,58035339135439730027274273),(955,55012028466727876987764790),(958,1884387),(959,1859759),(960,3383631),(962,711654512695713825),(964,75264044999728158022541457),(965,136355885244595),(966,133055269789853),(975,111611974221965),(985,684627416971264024),(986,8965991420965225054342),(993,6490985164575116540406651842584608),(1003,4316799350066922192914),(1004,114363102503110),(1011,111234162421333863025606673),(1018,9150404801458388541468),(1020,3579060201952221806617),(1021,1121528809910419486),(1037,1540347076943732806),(1038,16241639454),(1040,819735405792378934),(1042,837749804301860922),(1044,864771402066083904),(1045,1094493471136932041),(1046,102266997989527),(1047,599235522975885525957647655083),(1049,4787153802219367304919365920620682),(1050,8265006119717513207839),(1051,1117025764602486956),(1053,8265010638716746334254),(1056,968389380350853254),(1058,11806208973589243494429),(1060,12550660119),(1062,70124486651089690659840030),(1064,102816284000428),(1066,16376529073),(1070,34156139337730741036646417),(1071,767590530032437710360200798258),(1072,111611974123661),(1073,14161502355),(1074,116009685147786),(1075,118208171556999),(1076,972895730905047175),(1077,9150593966943838666809),(1078,1121529363625943154),(1085,11142342363015744405542),(1098,8265105217604838694970),(1101,12953518113),(1105,1982650),(1126,102264380407942),(1127,1089988771796639931),(1148,9150269686871960772624),(1149,14765367437),(1153,16712073397),(1154,310374242774525772715149086742922426196106),(1162,14765433011),(1166,1080962878159519856),(1168,13825958035),(1173,120959836577951),(1181,133605160050886),(1182,97318457401499),(1183,1080969473349263407),(1184,12322934001327489499206),(1185,102265185230895),(1186,7416487435122425118868),(1187,1026942225639678146),(1188,62870636657595015985447048),(1189,2398346975798534291481),(1190,132504104575136),(1191,9150621011627119288416),(1192,3088695),(1193,871584749913088801011032358944),(1194,8486466157489234174016),(1195,29319698144469983294652438),(1196,12550815771),(1197,3449209),(1198,299615645461891771489036132384),(1199,11806425149669892284448),(1200,9150593986187708997784),(1201,1292599621294161976),(1202,8412692696941886718105),(1203,3383599),(1204,3088671),(1205,1697978562063826976),(1206,299615645461932312132019552281),(1207,36574286124865180886564896),(1208,13557522589),(1209,13872496542763753201752),(1211,100617260548153),(1212,73450656270317209377054865),(1213,36573843430029008950460454),(1214,36574286196931022469922886),(1215,8855148803293056737310),(1217,1026940026280878283),(1218,87421711761553),(1219,8412670175645416308881),(1220,58035339139943329654644769),(1221,36574286124867380446887992),(1222,101167352135703),(1223,87971601784967),(1224,8412683683694915035271),(1225,1008911880251637793),(1226,8965991420966902775942),(1227,123705729663121),(1228,11437526296992653131814),(1229,1035914782559297553),(1230,36574175493949131160223792),(1231,1950094376806252576),(1232,16375980203),(1233,121508920557632),(1234,8412728728487013384346),(1235,136905506832562),(1236,869297544836251801),(1237,1013424278857834649),(1238,118208238706841),(1239,65289410679054060817121415),(1240,66495384582719346110054425),(1241,3514721),(1242,279803768724178326555694850080),(1243,616566985757479877998930313376),(1244,1094492919501635723),(1245,1008886590141939808),(1246,6862904954082770862138),(1247,477899263356943538126392066081),(1248,8412728721340187803801),(1249,1026944424931295426),(1250,130305081319584),(1251,120959232483488),(1252,13893214362),(1253,963870386016215063),(1254,229),(1256,8412728724089973891266),(1257,878304192523108507),(1258,1802435),(1259,3383607),(1260,36574286156372784414244886),(1261,1445722008624758840),(1262,2629943),(1263,1026938926030594183),(1264,1544765462205054998),(1265,16926990787607296603275286),(1266,1876188),(1267,8302012230850764619936),(1268,1292580927314640918),(1269,26599578080260235488083990),(1270,3088727),(1271,1697905443869343766),(1272,1013430875927601309),(1273,73148719819181000149966895),(1274,1040432131183337622),(1275,125359158264002),(1276,9150593984536427307062),(1277,12654903332112488210463),(1278,102815075917963),(1279,2941271),(1280,14315123807345938333762),(1281,87971601784979),(1282,842261101920067731),(1283,136905506881720),(1284,12550750347),(1285,869297544769192109),(1286,16309330098),(1287,15101173933),(1288,12550660246),(1289,299615645461891771488432029721),(1290,7932924192900087103622),(1291,14430003350),(1292,61056435924611024069853206),(1293,132504104665263),(1294,136905506963634),(1295,118208238706835),(1296,1589814654229102662),(1297,136902151110825),(1299,136905507012824),(1300,123708011618457),(1301,123709018054809),(1302,120960373612683),(1303,8486340029205837258813),(1304,13208413754460270542886),(1306,116560246309013),(1307,569517102945257196904988704902),(1308,8486340030308973068315),(1309,1008911880251703329),(1312,3481969),(1313,47153494035810483368894497),(1314,1116994424628682904),(1315,11806208971939372072977),(1317,716158662750707862),(1318,968376734893449369),(1319,1116998273120780461),(1320,1035929631336022183),(1321,564565645425489045818807885974),(1322,93698650647388621143105574),(1323,65289669010057027776749704),(1324,9187577558973266985127),(1325,102816753819802),(1326,12550668447),(1327,36572404367797585294180384),(1328,2028404384168011861222355525255174),(1329,34155991763780352531103776),(1330,55616823422433217888854151),(1331,1008893738108371040),(1332,4464580488031405129753),(1333,1116976274834137143),(1334,102816082509963),(1335,120960373448863),(1336,9150666047630171045977),(1337,13872496542762075086873),(1338,13208332681418425950255),(1339,11806461178466844147744),(1340,1026926829926441120),(1341,7084261359569871495198),(1342,1116999922856960055),(1343,1026936177319018690),(1344,74051171000361621958098976),(1345,1117027414004408500),(1346,1445686270402904086),(1347,19647258430258388293386262),(1349,1008885487811026975),(1350,1008893187614048303),(1351,958557),(1352,120960373448851),(1353,1117015867454570701),(1354,279794095952431733781381242905),(1355,1103514963975757970),(1356,114363102445707),(1357,102816283967647),(1358,136355684122804),(1359,1597594),(1360,1693488158186602552),(1361,1013416029702013078),(1363,1080959577744744497),(1364,8855301948225745174700),(1365,1116998270905163831),(1367,869290946692645017),(1368,279805582297415733729370046486),(1369,133605092835482),(1370,3449191),(1371,8412728729038313152706),(1373,118211594215559),(1374,8412710711340798935190),(1375,936862535503896711),(1376,968376735967305887),(1377,927847086018789423),(1378,9039931536143424225474),(1379,1103501219409182857),(1380,11806208971389213605905),(1381,8412728726839155589314),(1382,968389382498336903),(1383,9187505493132019597506),(1384,1116998273120706712),(1385,13872496542762007986201),(1386,9187577558973267247304),(1387,7674750846158937096327),(1388,62871263855890825760309384),(1389,10671538315),(1391,614090802155988457352766619792),(1392,7121280982050149761170),(1393,14765629643),(1394,9150454355355659141272),(1395,8892357587952331268290),(1397,10738720907),(1398,1042418959786412277015595376678),(1399,1094477526070509718),(1400,123709555318944),(1401,9150598488137598763160),(1402,136905573081145),(1403,8412728728488221696160),(1404,123709823721632),(1405,72846193360509896266252482),(1406,123705729695889),(1407,12987016787981636993041),(1408,9664159760),(1409,133605160050838),(1410,106114684543121),(1411,133605831123098),(1412,133054731640849),(1413,12986944727638752886809),(1414,1999073),(1415,136905573990569),(1416,118211594494102),(1418,19647110851799450076315670),(1419,111612108570795),(1420,819734300642893855),(1421,819750799357165599),(1422,14765670605),(1424,26599578134303431016529942),(1426,1089992070465740946),(1427,1585381974309830744),(1428,14094540954),(1429,10551929440923711389721),(1430,1094498968359362743),(1431,1013430876196315281),(1432,990907380568522946),(1433,15101214925),(1434,36574286084320138514333728),(1436,12550815903),(1437,34155733486843123370377286),(1439,29319698144468883111936022),(1440,106115221397657),(1441,8412728726838417309849),(1443,29319698112917294823981078),(1444,10551803340134145040406),(1445,120960037675147),(1446,1089988771125354635),(1447,87421443293329),(1448,10738720925),(1449,10671595665),(1450,716157013416132753),(1451,29319698112943136233275424),(1452,26599578080273431238426646),(1453,842270998732849323),(1454,16926990841650492131721238),(1455,13873054991865252077593),(1457,26599578080272879938953242),(1459,12987052816778924392473),(1460,8929215041255417274525),(1463,34155991763778153507848224),(1464,120960373604491),(1465,614086269569752754112901161119),(1466,55616491349509745386070151),(1467,134156593627341),(1468,1745050),(1469,10671570977),(1471,118761685926023),(1472,9187573055373639614641),(1473,8486322008206566809616),(1474,1008893188151312417),(1475,14497276099),(1476,1950088878576943126),(1478,69521204589670402503540930),(1480,13577312604388260962352),(1481,1121520017039089872),(1483,614076899472173896322188918918),(1484,10551929453568162258970),(1485,130307229155533),(1486,289712427268365160154757873716),(1487,13208413754460270772294),(1488,1116998272919207993),(1489,9150593984536695742522),(1490,1094493471136735379),(1491,1121530463808970968),(1495,8486470661088258187398),(1496,36574286156395326617550880),(1497,990905181410640010),(1498,115462278439051),(1499,11437373169657520209951),(1500,16309387477),(1501,100616052662425),(1502,74961702814824861019668632),(1503,36573843362462369485094944),(1504,102816283877533),(1505,98417029406867),(1506,9003074082841747325122),(1507,100949475365906288218857546),(1508,1040450275608510671),(1509,1950089428668399638),(1510,36574286084320138514137113),(1511,279794095952431733781381193750),(1513,133605831123122),(1514,7464540800160039567491540285898769),(1515,12618009843415447429145),(1516,87971601817739),(1517,1085491220019650705),(1518,123708816728209),(1519,118208238706823),(1520,16309256405),(1521,8929215041255417430220),(1522,684626313499369496),(1524,14765211731),(1525,1117010367815549017),(1526,133603213631642),(1527,111229477430235300407083097),(1528,26599578134303431016529945),(1529,10738720791),(1530,1292654047455281208),(1531,1855604000876593208),(1532,1544855626588028984),(1533,819750794995089425),(1534,100616052662407),(1535,69822624248208381566926986),(1536,8154397742012795330696),(1537,86446313615642172389064735),(1538,927841582420713503),(1539,34155991687204313848217632),(1542,810742502202245148),(1543,133605831123154),(1544,136351925592128),(1545,7933045809333962793113),(1546,11806353092076122865689),(1547,132504104468625),(1548,86446313061697219199238175),(1549,819741998902067247),(1550,74054676273597726984421512),(1551,819754099772031030),(1552,133605831139541),(1553,133605830860978),(1555,103375628089503363965288518),(1556,130305953980587),(1557,1121529913046376658),(1558,1121523865061171353),(1559,4464548965583463874585),(1560,14352192925980401221638),(1561,133605428011155),(1562,819750794995089439),(1563,120960373383315),(1565,16711909557),(1566,515044718053547159299254468744),(1568,1950141653927059482),(1569,120960037904523),(1570,1089973926376145066),(1571,12550815901),(1572,927853687048986778),(1573,40712009168841759737809056922753704074),(1574,120960708993171),(1576,65288746528717261354746001),(1578,7674534665130150518817),(1579,16376537261),(1580,133605830877331),(1582,9187573055923261432008),(1583,10551785325185745502233),(1584,15906521293),(1585,9187573048775697686722),(1586,6715326495144419672203),(1587,12550750367),(1588,1026935627563204762),(1589,869297543158374545),(1590,6494033124652764766344),(1591,1013430876330262673),(1592,1998957),(1593,616566985757439349450776002744),(1594,9187505490382368080066),(1595,1089992070465708237),(1596,569517707961641409315949715604),(1597,123615100291544634567647238),(1598,13577312604388730609711),(1599,1117022464725639347),(1600,7084387477404552478753),(1601,123616834470152191827386402),(1602,8296297843674519892463142905856032),(1603,14765662413),(1604,106115221397649),(1605,136902151168160),(1606,134156727894231),(1607,34156139369260888915304480),(1608,16376291531),(1609,136905506840779),(1610,12987052816778589241376),(1611,8744783628215627874498),(1612,1117025764602445996),(1613,16712098012),(1614,8412728729037172129949),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,115462278439071),(1618,819734302320672799),(1619,869287647553724561),(1620,12550750365),(1621,37887561959358563428460754992710779024),(1622,133605831155925),(1623,927841588460568607),(1624,123705729720474),(1626,1585388571379564576),(1627,133603213615274),(1628,106115020071065),(1629,106114483224721),(1630,133603213394067),(1631,36574175471422335722389542),(1632,15532703509397612847192),(1633,73450582312183234219262006),(1634,1121529913046163637),(1635,869295894964723857),(1636,12550750355),(1637,869296444452053046),(1638,222109201236019),(1639,711654512695975969),(1640,968388282987135111),(1641,1026936177184751770),(1642,1103514961828012178),(1643,873796744135131270),(1644,8966135548799832473746),(1645,8486470663288824971398),(1646,68917073743778261719720130),(1647,133605831139506),(1648,133605831139509),(1649,8966135551548611543186),(1650,11806208973588706598929),(1651,968391031765778567),(1652,968376734960574611),(1653,1697887849535651862),(1654,968361341193633816),(1655,1896045683048497174),(1656,87971601817740),(1657,73450766964290252902662348),(1658,102816619602094),(1659,15101198496),(1660,132504104665261),(1661,128107534688406),(1662,1445686270402904102),(1663,8412728726839155613899),(1664,13557293213),(1665,1089988771460898955),(1666,34155991687204313848086545),(1667,963870386017198219),(1668,13873054991866326212696),(1669,16376553667),(1670,100615985504401),(1671,1067478468093370536),(1672,8486511180284925698087),(1673,8966144552701491953818),(1674,6899798441129537486876),(1675,564568668145920500156685615261),(1676,14765629613),(1677,1049465171377447046),(1678,1035947225669755014),(1679,927843788424085562),(1680,1080943082922958895),(1681,86871082917935),(1682,113260302041135),(1684,13577312602188029632529),(1685,1008893184392683567),(1686,12617969311018801094687),(1687,106114214731921),(1688,7600896314770914394139),(1689,477896845173195353846318374943),(1690,113261375897744),(1691,927847086958313519),(1692,1089970077414260850),(1694,8412584591307564245127),(1695,564559297937638673671957897362),(1696,927847636916183087),(1697,990907380434223279),(1699,810742502202261534),(1700,532370438769445160685529145479),(1701,102815008759955),(1702,36574286124867380446691360),(1703,963870386419859479),(1704,13557522579),(1705,8966144564246968131778),(1706,65289410570967669760229511),(1707,16375963786),(1709,1089973926577488042),(1711,8264857502583775559738),(1712,123705729687702),(1713,1099011912761753775),(1714,1094492917622554763),(1716,8892357570357997478059),(1717,36574175471427282584936465),(1718,131957301805227),(1719,968361891486474387),(1720,1013422626838913172),(1721,115462546604170),(1722,968374537145409671),(1724,702645114417717281),(1725,819734302320672815),(1726,338961285152711324195110636998111981428890),(1727,102264245706799),(1728,69521167673662056447795350),(1729,1974499),(1730,16712098028),(1731,16376529068),(1732,131953811955884),(1733,7933045804385623687303),(1734,7932816108158230544408),(1737,65289927304997658451706002),(1738,792729753094529159),(1739,788223404620783751),(1740,129757674537154),(1741,12987016787981905813536),(1742,1013431425616298014),(1743,13577348635934797389872),(1744,111225640025577860217970735),(1746,16712040629),(1747,842274847291981996),(1748,118208171548817),(1749,8855504605810728960144),(1750,1080966725309087856),(1751,12483543070),(1752,8892357580805304238225),(1753,120960373448861),(1754,1121502422369714342),(1755,136355684163757),(1756,8855148809893817745441),(1757,9150404799260976144438),(1758,74959009283906837427200087),(1759,10671448097),(1760,7305734908138126114951),(1761,1008923974476701785),(1762,1117015863091470423),(1763,716156463526002742),(1764,5829855740962542395422),(1765,1697973063901700118),(1766,16241590296),(1767,599231896087867831312828760224),(1768,74961665925842512922214550),(1769,873790147602333830),(1770,1117015867252736089),(1771,7896134288640320413774),(1773,70428415467721786926940354),(1774,100616052662419),(1776,133605428469966),(1777,106115221545133),(1779,8117342099539577962640),(1780,1085491218744606873),(1781,9187347845151808798750),(1782,1974318),(1783,102816485163155),(1784,7158178969947227742342),(1785,10335526995),(1786,8855364996965891448886),(1788,7121262966551994310710),(1789,8412728714191080497306),(1790,564568668109031520007813087392),(1791,68917073721255315042222240),(1793,12987016787981637378080),(1794,87421443252359),(1795,1008925627905581208),(1796,120960373604556),(1797,1990869),(1798,9150454355355390812312),(1799,837756402579759239),(1800,837753101695328313),(1801,12550856851),(1802,108202698242195238399959087),(1803,599232499111769452597506064552),(1804,824246703410618515),(1805,1117005966950203439),(1806,7084252339176946802713),(1807,1094500067199631499),(1808,824246703410593945),(1809,12953313437),(1810,106115221414045),(1811,1099011915244781735),(1812,58639691477383589835980938),(1814,9150675058121249792105),(1815,1117019159009247337),(1817,9150688575523980214422),(1818,6715326496793754263686),(1820,1040450275608486038),(1821,1933537),(1822,8929237559253554282700),(1823,133057081778349),(1824,16175038637),(1825,1859791),(1827,124806650757288),(1829,1026919682631073959),(1831,116011027349651),(1832,136902151102633),(1833,9150548930945954291766),(1834,13872496542763753201720),(1835,133605160050823),(1836,123615100178952994481725446),(1839,133603213631658),(1840,1094477526137757831),(1843,136353603281051),(1845,131957301854380),(1847,136903225057464),(1849,16242229350),(1850,8855148803289835233310),(1851,927828387811278865),(1852,127004197388335),(1853,711647912807227422),(1854,55616380669045303061651592),(1855,95669055742099),(1856,918831641232777354),(1857,1013416031379914905),(1858,130307631440010),(1859,133605092581515),(1860,995411530085949638),(1861,810742502202212376),(1862,98967590600810),(1863,1026919682631098536),(1865,8486430115490425069607),(1866,8302007726701247324358),(1867,13825949774),(1868,133603750527158),(1869,102266662387880),(1870,106394401359084189374939168),(1871,1089984369185931311),(1872,136905507012792),(1873,16644522104),(1875,534854175943384603354314457224),(1876,111225640025575111036100625),(1877,74960116079511620521762847),(1878,86871083139119),(1879,9150620988537844391975),(1880,1116979577059926033),(1881,1116979578671136815),(1882,1094500068206264470),(1883,133606300901577),(1884,133605092892873),(1885,1008911876761067551),(1887,1008919576832639023),(1888,11806425149670160719904),(1889,87421510426759),(1890,864770298594459679),(1891,7932973744041330139274),(1892,16711983320),(1893,106114617442449),(1894,87421711687819),(1895,65289927304997659861041304),(1896,124806113878154),(1898,123708011438234),(1902,112736502093620529255030818),(1905,1008911880251326497),(1906,864778000343957537),(1907,1121530462734917785),(1909,68917073725751215135105169),(1910,8412728714190879137937),(1915,68917073730263064254103705),(1917,34155733432787281914495008),(1918,14362820694),(1919,7674750854956036858001),(1920,7084234306634415071249),(1921,68917073743777711762563266),(1922,75264598415572713063514265),(1924,10671595553),(1925,72846193360509894789431449),(1926,8412728728487013326993),(1928,14765465781),(1929,299615645461932311582263738393),(1932,136902151151776),(1933,75264044999732556069077149),(1935,7674714826158548066440),(1936,14942159963120948469778),(1937,34155991682700714220716049),(1940,8412728726288393060512),(1942,100615985504289),(1945,1008911879848673313),(1946,75264487744095128357609640),(1947,133605830877365),(1948,7969822186296535220247),(1950,68917073743773313179074713),(1954,8117346603139205333137),(1955,11806461178467179749408),(1956,9150512902143969075257),(1957,96718529974000387191210001),(1958,11677196305),(1959,864777994169081873),(1960,34155733428283682287116320),(1961,188030850195478),(1962,7932973748439779303562),(1963,26296202859679909463449626),(1964,113261375471647),(1965,11677589535),(1966,108202661326189092844003375),(1967,878307482668359705),(1968,15237406969485557424159),(1969,16173883423),(1970,1080950781652107311),(1971,708156715016145486697917046810),(1972,107212988088367),(1973,9150233632238566301712),(1974,963853891262038105),(1975,871584749912597875665628561425),(1976,16107651184),(1977,26296534923593984359268377),(1978,75264635291046463315312792),(1981,927841589400092719),(1982,12550594707),(1983,54408192786748712834834463),(1985,7158178974346951868550),(1987,113652014096591921078534176),(1988,67132504457827065467285634022837059613),(1989,8892357563211104788625),(1991,289712426013869455805281026054),(1993,132501755527215),(1994,16242032718),(1996,1013428676904624273),(1997,9150404794861318774800),(1998,106692167985821077882535953),(1999,1080977170870698031),(2000,15436562534),(2003,133051510808623),(2004,111225344855148633803726895),(2005,7600923336367873310753),(2006,7674638252319962136711),(2007,8412683683695116361863),(2010,16309297365),(2011,134702188167317),(2012,123314123386407213708361757),(2013,927843788423381039),(2014,8486466127797655748697),(2015,927843781712404511),(2016,206716307021912),(2017,113262181335071),(2018,1008893187614048335),(2019,11843201539279130247199),(2020,7674768860558251925640),(2021,240186664156269352916145717279),(2024,1008911880251736097),(2025,55617266144289887205113992),(2026,123708011552928),(2027,65289927079803932852248712),(2028,122406949266713445612642327),(2029,1932165742687092768),(2030,8264983604474263158880),(2031,282270278483854357868694290438),(2032,7674566196924947456136),(2033,8855364983771751915550),(2034,69822624243699284918288522),(2035,1085495067505336493),(2036,1022417731935420554),(2038,113643491624268673533354039),(2039,102816418201768),(2040,7158160953350030549130),(2042,1933469),(2043,8855473044873370263623),(2044,8265069192108703334433),(2046,1396214294466838550),(2047,46849454592792328503812118),(2048,96723215973969593341706272),(2049,16241918016),(2050,8966144543353965183130),(2051,1026919682966642856),(2052,6862891410292029530143),(2053,1008893188419747873),(2055,16242098262),(2056,86868532781103),(2057,1035914782559559727),(2059,783720353943920781),(2060,12483493912),(2061,16376529077),(2063,106114684493969),(2064,136905372803299),(2065,12483739702),(2066,123157785436256),(2067,15033909344),(2068,1080963428250927248),(2069,10551974491763392094230),(2070,7158178969948368552070),(2071,133606770385068),(2072,1117005966950203423),(2073,9187577550176100221080),(2075,711652310518341665),(2077,8855473083357954695207),(2078,8929188015255713890442),(2079,711654513232846881),(2080,131956161003692),(2081,8412728726287990120593),(2082,9150512885652569923662),(2083,927844337710162058),(2084,106114483200145),(2085,106114483216529),(2086,58639802162356030840946826),(2088,810742502202146832),(2089,132501755215951),(2090,1522279351851835399),(2091,4665330579186002438049520207462432),(2092,8264961087019841667105),(2094,927847080649941023),(2095,6789212565475876470904),(2096,9187573048773214306472),(2097,9150684070823364837528),(2099,16174653557),(2100,8264843959342521901081),(2101,8855473062466562695215),(2102,8486430081957669707854),(2103,9150593986187239162008),(2104,1859751),(2105,1022435325195247754),(2106,8929151952371149709393),(2107,819742003264348214),(2108,8117436673482283974801),(2110,1035907085978165279),(2111,8855306450726129352848),(2112,9003038046896896180374),(2113,133603213631627),(2114,34155991763778151293124625),(2115,79171951386655),(2117,1013416029835616303),(2118,97318457401482),(2119,106115154485408),(2121,133605428486346),(2122,1932092624492609558),(2123,529898185357576209041013670023),(2124,113262785183791),(2125,107214867251356),(2127,1012665177679264893948108488729),(2128,599225849650628506436296630303),(2129,1121515067961442441),(2131,4543735173391625697805835942592648),(2134,68009678276660909224493103),(2135,1121496924475957398),(2136,995409880751325339),(2137,1085462078800461854),(2138,708166386717913395039578611738),(2140,792349332072929274772731658272),(2141,7084369463005371957271),(2142,68917073743775511530954897),(2143,586850077104910489725822033942),(2144,15502794783),(2145,123709554925713),(2146,1892398),(2147,123709554942109),(2148,14497112150),(2149,616567892931419408538531381442),(2150,616568194240501072015941640328),(2151,1099010814995218638),(2153,107212048482320),(2154,2398324453952576544793),(2155,61056435924610470622994454),(2156,9150512907648506642489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c1cb891505fd 0x1d56537816b0def 0x311237bc6f70aa5 0x1444488483d8436) (w 0x20fe2ad85671d3a 0x35f2456d08d18cd 0x41d2472c5e90a3a 0x3a742c385190902)) (q (w 0xca2240c911091a 0x36a40ea80d51556 0x1bcc74f819b032e 0x239449c84810e82) (w 0x159c6248ca3119e 0x156c2b689f70ad6 0x1c344448755044e 0x39cc127893111be))) (q (q (w 0x5ac30986110c1e 0x228c0b580291146 0x1d560b787348903 0x18447ca84811f4d) (w 0x10a240c613049e 0x36407487d11f5e 0x25ca472c32307be 0x180443d48eb8a22)) (q (w 0x17540f385bb2006 0x24e429c867f0282 0x193c18f86dd11d6 0x152c5cc868f0d7e) (w 0xb9c18283970152 0x2ad4194832b0682 0x237445183870d52 0x6424089351262)))) (q (q (q (w 0x24e22a5c227007a 0x20fc6b682ff1b4a 0x228c2a98399072e 0x1c24684811262) (w 0x152e4ad854a8b77 0x1ce45cc81430b75 0x1d0c488854b0d7a 0x13bc2d088cf0f1a)) (q (w 0xc8c0c583df091a 0x1f4451829911ca 0x261c30a8e7308e6 0x237c38680770f52) (w 0x2147ca83fb07c2 0x78414680728a97 0xeec1df80971ab6 0x37341ba88bb049a))) (q (q (w 0x89c2a580431f5e 0x261c01e86151ce6 0x21403b8f950f52 0x237c451870d0532) (w 0xf7c0028481126a 0x30f2146c32307c2 0x2922a5c2730542 0x365c41e8d390c1a)) (q (w 0xc040b883ba8b43 0x1cc25290a68b77 0xa8413983df0a96 0xa846b685bb12e2) (w 0x1e43d4803d0b42 0x120430c8f95088e 0xc8c0c583df000a 0x3ebc451828d049e))))) (q (q (q (q (w 0x18322a5c3df0e1a 0x1a322d0cd6d107a 0x18060b88a9d183a 0x152e191854b0085) (w 0x50c488847b050d 0x3e5481e8e3d0ab6 0x24d446f86191a86 0xf7c002848d0902)) (q (w 0x132c074828d049e 0xf84003854b09de 0x11ec7ff903c851b 0x152e003800508d2) (w 0x2d5c73985ff173d 0x10401983eb0802 0x36c12787d10472 0x11ec2a5808501aa))) (q (q (w 0x156c24089351f2a 0x1d1c2b389110a22 0x24e4807883f0e6e 0xf8446f83df0126) (w 0x24c4246828d1112 0x3c840a2832e8803 0x100430c824f1f12 0x1fcc3a087010d86)) (q (w 0x23744258571107e 0x120449a8931123e 0x400c49c900f091a 0x237c1ef809300d2) (w 0xcbe146888907c2 0x21ec73985fd1b41 0x24d44988223047e 0x100636e8a410902)))) (q (q (q (w 0xd743e880f90679 0xca2a5c9390682 0x63c3e880d50082 0x257c37c86bb1656) (w 0x152e24089350a96 0x1afc7c48fd9031d 0x212c2a584010dfa 0x120449a891f11ba)) (q (w 0x186412744019272 0x1fcc0a184010a97 0x2f8c5b4855307f6 0x24c0349003065e) (w 0x123446f900f0996 0x22241f083df000e 0x3702049c8a3051a 0x8fc2e9432f8216))) (q (q (w 0xcbc1278a131ce6 0x10cc49c80692006 0x33ec6e685090a3a 0xffc0858faf0ea6) (w 0x168c14688890126 0x120449a88df0e1a 0x1032049c3df091a 0x86c17f428d82d6)) (q (w 0x1c002839704f6 0x2b0430c903c865f 0x5ac1468399065e 0x144518093102e) (w 0x16843484093800e 0x1c3404989f70902 0x3662200c8a311be 0x178446f870d0126)))))) (q (q (q (q (q (w 0x1c3404989f70802 0xcbc1cc440d91be 0x261c06b432f82d6 0x21403b8f950f52) (w 0x35e1f288df0e1a 0x2074127840d0802 0x1ea2200c8a3065e 0x33541cb403b8076)) (q (w 0x155422b868b000e 0x237c386809313ee 0x37c03f44579146 0xed40c782bb056e) (w 0x19ac3bd87010d86 0x185c3478e2d0c9e 0xc0c61d8939069a 0x24d448f88dd1096))) (q (q (w 0x27dc00c848d0902 0x222446f870d0126 0x5ac40e81430802 0x1fe7ca90031146) (w 0xaee4fb86650d1d 0xf9446f870d0126 0x42823d4c45700fe 0x9a4348846508ba)) (q (w 0x185c00285f304c6 0xdf61be862284d3 0x11ec1be82bd0075 0x11746878b931222) (w 0x1a44150860308ca 0x1ea41348005188a 0x120449a8f9500fe 0x1c3404989f7091a)))) (q (q (q (w 0x584200840d11be 0x228c22b816b103a 0xa84180403ba006 0xc7431f83ba80ff) (w 0x33541ca807f0cca 0x3e5401d83ab0d1e 0x115c0b5881d0c32 0x27dc00388a307ca)) (q (w 0x100446f870d0126 0xec2d08d988077 0x1c3404984811146 0x42c673403b91be) (w 0x1fc276900e80ff 0x237c1f282ba80ff 0x34e2134cd7505da 0xbb4134836d1a32))) (q (q (w 0x140858d75209a 0x237c386809313ee 0x27dc1ac88a30076 0x9a646f870d0126) (w 0xfa470484bb1649 0x1c3404989f7000e 0x9a6134861911be 0x8fc20385f70679)) (q (w 0x1a74085861b0896 0x1424085a31f2a 0x93c451803b000e 0x35c40e42bb84d2) (w 0xaec63b89c902d6 0x237c386809313ee 0x35e134824f1146 0x35c1f4807f0575))))) (q (q (q (q (w 0x1c3404989f70076 0xa7201dc48111be 0x384c39a407f8bfa 0x1a3c3c5839c8127) (w 0x159c2a9855500be 0x5bc01440d782de 0x228c01d809304d3 0x369417f8850853b)) (q (w 0x9d437b856d0b42 0x4f215dc00d0732 0x1f441a085392146 0x66c40e8a951f96) (w 0x2af41138911201e 0x2a446698e730ace 0x218c17389c90c2a 0xe5c49080b30172))) (q (q (w 0x228c38682bb0e6a 0xa6401d848d11be 0x222424089350566 0x5b43aa40b3853a) (w 0xc0667e895e8577 0xec45182bb0165 0x36842fe86c88167 0x3b448843598566)) (q (w 0xa6406b80851d3e 0xd6473986151f2a 0x1be44b386fd1482 0x24e41d5848d0f86) (w 0x24c449a829d1112 0x35e45184810166 0x1cd4076c6151241 0x29041ac8e7301ae)))) (q (q (q (w 0x1f0c37c86fd12ce 0xa7444480b31272 0x120449a89310756 0x2ce451803b091a) (w 0x374282819b03e1 0x39cc6e6900f044e 0x19d4436837b0a06 0xefc2c585670bb2)) (q (w 0x222437b83bb1342 0x423466b886305e2 0x237c39a809304f6 0x22ec1cb83990532) (w 0x228c01d82bb0166 0x1a244f989108127 0x9d42aa8d870ace 0xe5c049800d00be))) (q (q (w 0x120405988bb0732 0x17e451803b0576 0x29b2049c78b0d1d 0x17c127803b0576) (w 0x393c2a940b39146 0xec15d80b30e6a 0x7414140d79146 0x11b427884f70876)) (q (w 0x12d439b87810e52 0x35cc1f7847b1b36 0x185c30c8e731f2a 0x24c448f88dd1096) (w 0xaec2468481126a 0x27c02f824f1146 0x156c01d80b30e6a 0x35c80785671222))))))) (q (q (q (q (q (q (w 0x35e30c8d72803b 0x93c15d801d098a 0x2cc39a88a300be 0x20bc1cb401d8076) (w 0x17840c3403b8732 0x366a02fc5670d22 0x17c486847b0936 0x1c344978d870cc2)) (q (w 0x13bc00e868311ae 0x2ce7b187650e82 0x17e586866100bd 0x315c2ad8d9b125d) (w 0xb543d241878d1e 0x11d423e85e90c6a 0x1a246cd8587125e 0xa0e46b855b13ee))) (q (q (w 0x180c3048b91125d 0x24340c382830d22 0x1a0c46b870d00be 0x1d943a084ef003a) (w 0x14442c240b38166 0x243414ec55b030f 0x743418b0d0d1e 0x156c2f7892e8577)) (q (w 0x14442c4858508f6 0x24cc3a0846909de 0x18321acc01d0d06 0x159c34885ef0bc2) (w 0x13bc15d8359121a 0x1a0c499874108d2 0x137c704437d803a 0x24343328567141e)))) (q (q (q (w 0xaec1be83590436 0x7434180b31266 0xcda059c74108d2 0x12ec669429f853e) (w 0xfbc40d437d87c2 0x5ac07b8b54873b 0x10364ad8ad28803 0x63c6e686bd06ba)) (q (w 0xc7419a80d501f2 0x240c6c389330c9e 0x8e40b5881d0286 0x86c4288d75201e) (w 0xe5c0b7816d0ede 0x10ee00e86831146 0x1dca206c40d0d79 0x1a0c6e68f6d06ba))) (q (q (w 0x5ac40e8143003a 0x10ea225d00f1146 0x228c10d88510c26 0x8d41b583348877) (w 0xfe44fb433581f2 0x1a4454e831f0ada 0xcd47468d0f1342 0x5841ca88d701f2)) (q (w 0xe5c0b7816d0ede 0x2af40428030866b 0x2a74127856d0a92 0x3a3468782730d22) (w 0xe5c0b5881d072a 0x1c34451801d0d06 0x40c22589328063 0x85411a90af10a2))))) (q (q (q (q (w 0x1dbc1ca88d70062 0xcd41cb816f02da 0x228c00e86830876 0x5dc1d840318e1a) (w 0xd0458581038236 0x17c14f890d0e66 0x24cc35986f90e6e 0x403c22586bd0d76)) (q (w 0x354085802d031e 0x10ec19a8dcd0062 0x5bc3b7881d0fde 0x50c0b6816b02c2) (w 0x1a0c46b870d072e 0xa2018c8a3003a 0x42c02589330896 0xc400e86831146))) (q (q (w 0xfe601488a2866b 0x399c7198c612101 0x24cc54e83f90896 0xbb400e86830e1a) (w 0x10ee19a88a30062 0x1d4a22bc56d0a79 0xa7a240c3e90a3a 0x12021b6c23506da)) (q (w 0x12061f984571a32 0x40c7dc8355213d 0x1be439b84151616 0x1aec3fc8b470d66) (w 0x2cac48687330d7a 0x1204807805f01b6 0x1fbc1b68e8d0502 0x50c0b58161103a)))) (q (q (q (w 0x373419a843b0052 0x235442189170e1a 0xbb400e868311ae 0x346219ac8a30062) (w 0x3a3411f84950ada 0xfcc1b6829f209a 0x3e400282ed11ae 0x25cc2eb863886ab)) (q (w 0x8fc6db8e73125e 0x18cc19e8e8d0446 0x74341893301f2 0xd041aa8ab512b6) (w 0x1c3400e8683066a 0xfce451803105da 0x4f409d803903e9 0x1ce415d8fb71506))) (q (q (w 0xd041aa893307e6 0xeac00e86830e1a 0xcd407c803105da 0xfce451878d201e) (w 0x22423a8fad0f49 0x1ce41da85890552 0x8e412740898df6 0x94c10680331e42)) (q (w 0x1c041da83b1050a 0x1d041f580e10082 0xaec2788b2113ee 0x193c31d86510d1e) (w 0x256c395866d0cde 0x24cc54e84650112 0x235442189170e1a 0x1400e868311ae)))))) (q (q (q (q (q (w 0xdbc1aa408981f2 0x24341f9808901c3 0xbb400e86830e1a 0xc41fc8143066a) (w 0x62c451878d201e 0x39cc15e875c8113 0x2cc424b8615125e 0x1e2c54189330f4a)) (q (w 0x1d0c2f086030c9e 0x159c3488b0d00be 0x1a0c46b870d0112 0x228c01882ed003a) (w 0x11bc2a74089866a 0x2e6c2c9878b1662 0x159c3488b0d00be 0x7434188d70e1a))) (q (q (w 0xaee04485090062 0x243428880e11265 0x228c38680890576 0xcd4018801d0d06) (w 0x12047194089a01e 0x115c319868f1d1a 0xfe40b5881d0112 0x235c386833501f2)) (q (w 0xc4176801d0d06 0x9a43b740899146 0x228c01882f50112 0x3f92018c01d0d06) (w 0x384c30d8e8d02de 0x240c15182570052 0x155c234808d0946 0x235c451823100d2)))) (q (q (q (w 0x1fba044c01d0d06 0x68c2b389a502c2 0x67452e881d1d76 0x1c3404490030062) (w 0x7434188d71146 0x139466e8dce8063 0x24ca044c59519ee 0x148c6e68ba10c7a)) (q (w 0xc444285090a4a 0x5843f781430756 0x5ac40e801d0d06 0x12ec59840e19146) (w 0x2cc2134c49f0932 0x168215dc501080a 0x3ec15d84bb15f6 0x2e6c2c9826903de))) (q (q (w 0x5ac1d5803101c2 0x5b40b7876f02c2 0x1a3c04488a30d22 0x1c3400e868311ae) (w 0x125c15e892e8113 0x1d0c5a183b50f4a 0x1aec225834d0df2 0x17845cc89331662)) (q (w 0x224807805f152e 0xc444288d70e1a 0x1fbc0d1816d0286 0x207400e868302c2) (w 0x1a3c451869102d6 0x74341905280bf 0x228c0b586111f2a 0x228c34880310b42))))) (q (q (q (q (w 0x25c01c81f28113 0x1e9415080998132 0x214430c8f9500f2 0x224305845d072a) (w 0x1a3c2328cd500be 0x1dbc1d580310d22 0x1a0c0b0816d02de 0x228c0b5881d003a)) (q (w 0xc430e85a080bf 0x22602f856d1146 0x3e5448282cf1eb5 0x24bc62b8db10c22) (w 0x20740b783ab0112 0x1c342b688a302d6 0x74341856b11ae 0x1682044c05f0d12))) (q (q (w 0x1e9403c88ef0c22 0x5ac40e80310112 0x1a0c02f856d1146 0x261c8584089803a) (w 0xffc52940e187f6 0x36407487cd0086 0x7be44288d701aa 0x10430090cd0279)) (q (w 0x142434685010e66 0x24cc1a6866a84d3 0x3e5423d892f0bd2 0x9c21b90b10baa) (w 0xc7c327888504d2 0xa1c23a80890d1a 0x161428486bd12b6 0x7bc0c786bb0e6e)))) (q (q (q (w 0x15b446b89f70a92 0xc40b6816f0ede 0x1fbc0d181430e1a 0x228c0b5881d02c2) (w 0x17c2b3890d0ab6 0x7d2134c01d0d06 0x4e41548283120a 0x1ccc7ca80b306b2)) (q (w 0xffc1fd802b201e 0x16142848269005e 0x1aec36184750e6e 0xc7c0f7818f050e) (w 0x152448680890d1a 0x156c2b689f70ace 0x1fbc3b781a300be 0x5ac0b0816f103a))) (q (q (w 0x228c386814302da 0xc400e868311ae 0x2b04633405f8756 0x361a059c32f0113) (w 0xe5c1398cd50c26 0xc402f80070732 0x20747ca8f5b1146 0x14003903d0166)) (q (w 0x2ce451803100be 0xe5c2d08cd50d19 0x1c059861104d3 0x15b402f80311146) (w 0xa0413d83988167 0x352c40e8f21041a 0xd2c1a483430f9a 0x221446a8843122e)))))))) (q (q (q (q (q (q (q (w 0x1dbc04f805f0062 0x1a0c05988a31a06 0x39ca04fc24f003a 0x228c7e5822701da) (w 0x159c4868031110a 0x3b6127801d0d06 0x3b41598611125d 0x340c3b7900f103a)) (q (w 0x7434180b31146 0x66a04fc09f049e 0x186404f40ed9efa 0x228c681876f01da) (w 0x2cc00e868300be 0x2af44318268813f 0x9a2141c56d0c22 0x27c14186111efa))) (q (q (w 0x15b402f80311146 0x124c3b7409f8e1a 0x3e9a141ca6d072e 0xa0c1278f9501da) (w 0x1a0c02f80b3013e 0xe5a076c8a3003a 0x373215dc8a300be 0x26cc20085850a32)) (q (w 0x21437887a5103a 0x156c52f89990562 0x1fbc2b3890d037a 0x89c1738f950ae2) (w 0x31245a6860f1ce6 0x33546c3876f0ada 0x3b415d82ff0436 0x2cc04f8283049e)))) (q (q (q (w 0xc444288a300be 0x31ca141c01d0d06 0x2ed414189330a3a 0xc546c38c49169a) (w 0xaec17f8cd50436 0x2cc04f80ed0ede 0x235c451870d0ada 0x17c018801d0d06)) (q (w 0xc4451805f0dee 0xe5c34c855280bf 0x39443098c98813f 0x343c04f816f04f6) (w 0x27e3488c45051e 0x207430c8b090f49 0x21441dd816b0596 0x86c18c831d072e))) (q (q (w 0xc4386868f013e 0x74341805f116e 0x1a246ab409f9146 0x27c451816f0167) (w 0x3b415085ba81db 0x17c45b839510a2 0x7434188a30062 0x406c31583ba81db)) (q (w 0x3b466a83150d1a 0x22dc01888a302da 0x86c00e868300be 0x9a4315868c8507) (w 0x296c17883190776 0x22dc0188283072e 0x27c2b688a300be 0x2c2a134c01d0d06))))) (q (q (q (q (w 0x2af4378900f1366 0xd041bd83251b9a 0x93c84682270776 0x184430a803b1ce6) (w 0x30422380b3153a 0xbfc05c800d1aa2 0x156c442839705ce 0x27c2b3890d0ada)) (q (w 0xc4622861f033a 0x17c45b82690e1a 0xee451801d0d06 0x11ec0f880e111dd) (w 0xa1c497817106f6 0x7bc71f8a0b051e 0xe4440e876f01da 0x5b40b5816f0a92))) (q (q (w 0x187c0ce803b0286 0x15c44868269188a 0x15b44fb856b0ace 0x17c45b809f0ab6) (w 0x235c451870d0062 0x1dba00ec01d0d06 0x420c2c8403182de 0x7473083390077)) (q (w 0x27e72f801c80bf 0x308a059c36900d1 0x74002821b1da2 0x1e6c5f8878281c3) (w 0x3bec40540ed8f0e 0x3b423f82bd00f2 0x164c04c8dd50cf6 0x18341ef845d0a82)))) (q (q (q (w 0xd7c3488ee508ca 0x1a425a854902c2 0x2cb45e986130c5e 0xd0413d82a10efe) (w 0x3e400e800500be 0x27c0858143020a 0x3b40598ad081db 0x343a076c0f900be)) (q (w 0xdb46c281718b62 0x27c00e80e101da 0x240204fc01d17da 0x1ca44d984f308c6) (w 0xea070c6f90dfe 0x1a4201dc01d013e 0x15242d98e5f1a1e 0x3fa4596864907e2))) (q (q (w 0x9645f6816f02da 0x17c00e803b15de 0x9742e484b28077 0x36d45038ea1011a) (w 0x287202fc06906d2 0x2b4a04fc01d20e2 0x3b6327864d1b96 0xc4a0f7ce270b9a)) (q (w 0x226445088970386 0x3540f7425d911e 0xd740848beb1dfa 0x3d480c805f0b72) (w 0xcdc04f8ea30672 0x19220f7c03b003a 0x7bc3be80ed81da 0x27c7518beb06ba)))))) (q (q (q (q (q (w 0x42407a8efd2032 0x16e419b833901aa 0x7be01d801d00be 0x1df4134c23f1ba5) (w 0xe1432f8c231a16 0x17c198828384b2 0x46433381ef003a 0x1fbc2bd89f08543)) (q (w 0x5f215dc5751e66 0xb3e26c86551dba 0xed408d8c9f0742 0x227c42182bb0762) (w 0x4642dc801d0c6e 0xc4416742bb8826 0xec41da811b050a 0xaec343882316f6))) (q (q (w 0x1dc43368fc10cde 0x1cc439487010d6e 0x5a42dc801d0c6e 0x35341db42bb8826) (w 0x65c127819d04ba 0x156c2b3860f0c2e 0x12d432585530c9e 0x5a470f82bb09e6)) (q (w 0x16e431b85ad0412 0x3fc08281ef0682 0xa8419f81091dfa 0x16d401d801d00be) (w 0x42477e80ed0efa 0x7401d82a1067e 0xcfa076c1ef0682 0x7bc00e805f0506)))) (q (q (q (w 0x4245f580ec81ff 0xec08c80ff01aa 0xedc5d140ed8cce 0x74c2b3859481ff) (w 0x3bf428880fe84bb 0x2dfc50a40ff8cce 0x3fc6b284c3174a 0x3d400e850904ba)) (q (w 0x130c2e7877c8507 0x41c432642a199be 0x2b6c7f442bb803a 0x1dc4336864f0c92) (w 0xa0c0f783410e52 0x3d419f82bb0992 0x7401d80ed2032 0x3d4134833e859f))) (q (q (w 0xed43088aa684d3 0x6740e787010472 0x2b6c0cc877b0406 0xfbc3278e970cda) (w 0x9a43be8fa10c92 0x12d426482cf09e2 0xa8477e82bb07a2 0x406407a833f0506)) (q (w 0x7402f85b901da 0x3b60f783410076 0x1cdc5bd8b0b2171 0x142407084f30e52) (w 0x35474b8a271dfa 0x156c2a485670ae2 0x183c2e084b50986 0x192c347833f0c2a))))) (q (q (q (q (w 0x195c04f90190efa 0x3b4751836f143a 0x7402f81ef0682 0x223c0a7405f8076) (w 0x27e00d81751046 0x47408d838d00a2 0x1b0c35b83b10142 0x2c8427987310e02)) (q (w 0x53a070c0db0352 0x14400d81751046 0x28408e811b071a 0x1dec36186b7031e) (w 0x195c751866d166a 0x12d41e4864b0c9e 0x6a400e80db01c2 0x6e01d805f1b5e))) (q (q (w 0x46c027838d013d 0x354839818f023a 0x1b0c35b80a1067e 0x9643368b350ef6) (w 0xc7432b83851d46 0x337c261864b0c9e 0x16e40d4801b1dfa 0x406402f8daf003a)) (q (w 0x2dc204fc3410076 0x82420183fd13ee 0x24ec5c385ad0efa 0x337c2618ba51cae) (w 0x17944fb40ed803a 0xf4c3be814f8d1e 0x287432b8a271d92 0x27c28480ed17d6)))) (q (q (q (w 0x27e01d801d0166 0x3a8450e85c50ef9 0x7be04f801d0167 0x2fac00dc35d0035) (w 0x16e475190191dfa 0x80e01d81ef00d2 0x185c127895f1ee1 0x193c336877b0e02)) (q (w 0x3b43be864b0a12 0xd741018cdf0986 0x3a8c03485b90352 0x17c6d7801d03de) (w 0x337a0f7c03b2032 0x7400d8efd1b06 0x6e01d901903de 0xec28480ed17d5))) (q (q (w 0x80c00d8c108407 0x287200dc03b1d46 0x7bc00d8ea12042 0x2ca00dc01d013e) (w 0x27e00d801d06de 0x2ce32e84c10c95 0x7be3be85cd066d 0x16e475d81b12049)) (q (w 0x9a658087908407 0x1904141c9d11661 0xf7c29a868f0b26 0x159c2d683d3003a) (w 0xaee68c83e88543 0xa842b385ad07a6 0xf4c4fb82ba8543 0x3b407f42bb8b5a))))))) (q (q (q (q (q (q (w 0xd8474d82a10a12 0x7405981ef06d6 0xec00d809f1d46 0xc44423817c81db) (w 0xed41d8866f12be 0x27d4380895b049e 0x161406a87410e72 0x151c2ad8efd1432)) (q (w 0x192c34784c30a92 0xa042da85ab0c9e 0x104c3be860f01da 0xa8410190270576) (w 0xdac1b08e9b1b5e 0xd0400d83670b72 0x27c75180b303de 0xb3e00e803b00be))) (q (q (w 0x1904176c6151c11 0xb3c6a6855b0d1e 0x409c10182bb07be 0x3a8c1a083670542) (w 0x3b402f8daf013e 0x6c1b583611d36 0xec059877d03de 0xfbc51840ed803a)) (q (w 0x18643b88e970e8e 0xd0411185d70cd6 0xce419f8f711f42 0x27c751861313ea) (w 0x337c77e86490c9e 0x7be01d801d01da 0x93c01d805f1285 0x183c7b842a183de)))) (q (q (q (w 0xa8215dc7371c06 0x4d419c42cf81aa 0x159c4e889c10b26 0xc4e3048f7085eb) (w 0x1dec380869112be 0xd041b5866d1d36 0xcbe03b8268863f 0x193c79b831f1319)) (q (w 0x3fc0f7824f0b72 0x3541678e9705ea 0x19242d9864d07a2 0x337c751801b0166) (w 0x27c034801d01da 0x25dc6a641ef8076 0x409c07f81ef0ab6 0x3541678e9705ea))) (q (q (w 0x337c0598ea30036 0x19242d9864f0076 0x74076864d07a2 0x25dc33641ef813e) (w 0x3fc27987290ee2 0x6c1508e9705ea 0x16cc32780b31d46 0x193425a83d10c92)) (q (w 0x740768cdf1dfa 0xa860f7809f0076 0x3a8c813861501dd 0x27040948592859f) (w 0xb3e07c82cf0ace 0x159c2c9812919ed 0x13cc39482ba85eb 0xbd481380ff01de))))) (q (q (q (q (w 0x3bf475182cf1d2e 0x3fc4ab42bb81f2 0x9a2167cefd204e 0x274424f8e9700f2) (w 0xa8415d8475059e 0x6c02f8daf03de 0x337c059809f1d46 0xf4432485b30076)) (q (w 0x74076864d096a 0x9a40d685b88037 0x80a0f7c49f00d2 0x7bc67b42a180d2) (w 0xf4400d819d0542 0x3b4324864d0b66 0x17c6d7809f0166 0x7200dc01d0076))) (q (q (w 0x321c1f4403b8166 0x27944ea8af90076 0x326c00e405f8ace 0x70c0579018813f) (w 0x33c44e385b9149e 0x12d47b040b3833a 0x19b4704877101db 0xee41348341130e)) (q (w 0x2cc6d78203035e 0x197c314860d052a 0x10c288868f0c9e 0xfa4215842f1d72) (w 0x67400e845d0b3e 0x279475190272046 0x2bac46640b38d22 0xec05941ef9c0a)))) (q (q (q (w 0x67402f801b013e 0x1f7434387ee8167 0x406450181ee8543 0x36bc0dd8269036e) (w 0x2ca0f7c19d034a 0x7bc150857113aa 0x2ce0ce805f204e 0x322456c812f0311)) (q (w 0x329c74d82d1052a 0x74348868f0cbe 0x2d4c6d741898ae2 0x16040ce81890406) (w 0x6520c4c1ef0542 0x271c0ab8de70242 0x6bc2dc8daf1c4a 0x6740c48269038a))) (q (q (w 0x6260f782a10ae2 0x1a3c64d831d15c9 0x6ac2dc8daf1c4a 0x15c40c490190386) (w 0x67400e81ef0542 0x62467b90268313 0x2ce0ce801b0166 0x3f447658cbb10a1)) (q (w 0x33dc6238a5d2016 0x9341df4189833a 0x5ac8058fd11d96 0x27340ce839702de) (w 0x6260c480b28407 0x1f7c40081a10f25 0x197464b424d8f0a 0x2be4586869113aa)))))) (q (q (q (q (q (w 0x311c4e682030ace 0x2cc0c4819d003a 0x6260b38d148167 0x64a101c6570c8d) (w 0x15945a541938c26 0x5460a881c8852b 0x2dc20e4c007175d 0x28b470442bb945a)) (q (w 0xcc64df8ee4863f 0x297219ac00d208d 0xf9c1be4339839e 0xd665c38b8c86ab) (w 0x5f21afcb871bb5 0x86c6d3417d8b4e 0xdae1f084aa86cf 0x19ca081c1b50205))) (q (q (w 0x118485f436d8362 0x3be33380ee86fb 0x3cd21c2c3e313bd 0xf941b5436386c6) (w 0xede2928e5686d7 0x337c28384070ef9 0x63c02180d50986 0x2cc00d801d1732)) (q (w 0xf962958e5687c3 0x395c32585091541 0x2141fa43e78986 0x2b419585b7045a) (w 0x1b5c39286cd0972 0x13347dc83d91402 0xfce20b85850abe 0xfe61bb83710011)))) (q (q (q (w 0x2edc336801f1f1d 0xfa2200c0510b86 0x28c374440387f6 0x46c193830909b2) (w 0x145c06e835314e6 0x1dc439886f30d6e 0x144450c443b8e52 0x115e0ab8a4a8897)) (q (w 0x2c343478cb5204d 0x1196336864f08c7 0x1c069813d0a12 0x2614430447f81e6) (w 0x15c40e38d01030a 0x26cc10a847f02ae 0xed437d86ff12b6 0x11fe75182a904be))) (q (q (w 0x33dc29d84250065 0x1096532825901e6 0x109402f842b0a75 0x109601d80f30272) (w 0x1bfc4ad89b308c9 0x36541278f4b0df6 0x74c0e780ff04d2 0x11fc22b80d3084a)) (q (w 0x14059821504fa 0xd3401d80f3000e 0x9f600d90231d46 0x26cc4198aff0625) (w 0x3d2c09e86ff1526 0x409c07f826901a6 0x140e981cf038e 0xa6475180f3000e))))) (q (q (q (q (w 0x15c447d8cf08627 0x1c189813701a6 0x32fc7b8431381e6 0x3a5c7d0861307de) (w 0xcc30c8223047a 0x3fc09e853b128a 0x13bc22b8d6101a6 0x8f675180f3000e)) (q (w 0x142417190670cd9 0x4de09b813d039e 0x4dc06981c719e1 0xa441da86fb12b6) (w 0x8f412783130552 0x2cc13e83811d36 0x3cc00383ab09de 0x408c751834d0076))) (q (q (w 0x3dc209bc01b1672 0x2f145bb902715fe 0x256c4fb866d0c9e 0x8f637f89b30df6) (w 0x9f6284825d01fd 0x93c15e86131ee1 0x182c11e8f4b076a 0x9a474d821d07d2)) (q (w 0x4dc0208039007e 0xd34005803b0166 0x3a8c13e801b2046 0x1a4a01fc4ef1672) (w 0x2c4fb801d0cbe 0x74c67b4137843e 0x3e8430a8e96847b 0x93a189c95d0bba)))) (q (q (q (w 0x8f481383131ac6 0x2ddc7b8813708ba 0x2c05989f707d2 0x87c00d9023069a) (w 0x5f209bc01d0cbe 0x19bc1d3882307de 0xec41da884509e2 0x1ce4380872912b6)) (q (w 0xa8423187410e6e 0x184474b84471a02 0x9f4002860d0c3a 0x197c181821b09de) (w 0x87e20983df003a 0xc0e00e865f0d19 0xc0a189c70b1999 0x192c25a8137043e))) (q (q (w 0xd3413e803f0cbe 0x2cc00e8ea30076 0x2ce400d902309de 0x380c7218e96807f) (w 0x4de4af86ff1366 0x195c62e8539174d 0x9f62b6809e843f 0x2cc09b83410cb6)) (q (w 0x3dc430b824f0016 0x192c50e877d043e 0x4de00e8a0d0cae 0x289a10fc53704b9) (w 0x4dc0a7c509029e 0x28343be821f204e 0x7401f8a1d0cae 0x118a01fc00b1672))))))))) (q (q (q (q (q (q (q (w 0x2f5c09bc7290e6e 0x195c81190190a26 0x409a10fc01d096a 0x195c325821f161a) (w 0x2ce401f80b3003a 0x2b24363421f8036 0x226417587010dca 0xe941d383a30ef6)) (q (w 0x193c1508ad3166a 0x192c0fd80ad02ae 0x12d419483270aa6 0x42f427989d704d2) (w 0x159c4f28bf917ee 0x374059801d0c6e 0x6c81190190696 0x2fac005803b1d46))) (q (q (w 0x13bc01f8b39043e 0x40c0ab82a08607 0x156c38086b70aa6 0x19dc6a6877b096a) (w 0x40e1a580dd15a6 0x1bcc1d88389064d 0x13cc398843b0e02 0x40c327864b096a)) (q (w 0x3a8c5f58303204e 0x406406e834b043e 0x2cc00e8637007e 0x6c59c902309de) (w 0x834447870a807f 0xc1c22684d50836 0x19bc0fd824b0712 0xc9c2c28fc10cda)))) (q (q (q (w 0x1bcc39b87710652 0xb3c27987310e52 0xa14288858109de 0x87e618869e8207) (w 0x1dba167c823104a 0xb3c3438843043e 0xb3e5a78268843f 0x57c52542b98572)) (q (w 0xe7c1d288250542 0x245c34388988607 0xec408183b48713 0xd3427987310e02) (w 0x1a1c44741038a22 0x2e72209c8d5073f 0x162420a844d09aa 0x26cc278866d0b0a))) (q (q (w 0x1bec37f872912b6 0x87a212c5110df2 0xec41da82850572 0xe2400e8637084a) (w 0x13c104421f8826 0x3e8438785d30d4a 0xfac20a85d5089a 0x16142c482230b6e)) (q (w 0x26cc19284f10cde 0xc244eb872912b6 0x1be437d86ff0ca6 0x82c18183b1166a) (w 0x38c0759019043e 0x132408180d501ba 0x104c1c4801d096a 0x2092105c511069a))))) (q (q (q (q (w 0x55c0b282a10746 0x35342ad82bb0aa6 0x82c325864f166a 0xfc059801d0a22) (w 0x2ce48118ea3069a 0x594108420b8036 0x192c2a982bb0cbe 0x8462b389d5003a)) (q (w 0x87e0e9805f0479 0x37411ecbf909e5 0x12d410f901917d6 0x82c81385670422) (w 0x408c2778ea3069a 0x82e01f8b390036 0x406406e8c931431 0x14242998531204e))) (q (q (w 0x387c1ef85e5144e 0x1df4264820902d2 0x195c74c8a0d0c96 0x7401f820b143a) (w 0x2ce400d90230166 0x135420d8312807f 0xd4c33b866f064e 0x156c226809f1d46)) (q (w 0x1cdc3b885850b12 0x2f5c39887290de6 0x37420983890166 0x144c00d8b392046) (w 0x106405187048417 0x47408d83270882 0x1dc435b86f30e52 0x19b422684cd0ef6)))) (q (q (q (w 0xd4c327896f1a9a 0x7431b8ea30c96 0x37420983890166 0x12d4289801b2046) (w 0x82c25a89a70423 0x3c12105cb39003a 0xdec04f8e99141a 0xef210fc01b003a)) (q (w 0x16e4105901903a2 0x1a3215ccb39007e 0x353474d864f138a 0xae41a0837706e2) (w 0x14440e880b30ab6 0x82c80c821f1d46 0xae659c803f0b72 0xc0e1bb83711d35))) (q (q (w 0x74415c89c7077a 0x82c80c803f0b72 0x17c67b420b9672 0x82c81381d900bf) (w 0xfe59c803f0b72 0x89c105c5d714d1 0xe3c3798bb68573 0x34b45f887310876)) (q (w 0x2cc00e86370422 0xfc6d7801b2046 0x2a0442a43138cce 0x271c4a683bf0ab6) (w 0x2cc18990190606 0xc0e1a0805f204e 0x740468671077d 0x3a8c28883028833)))))) (q (q (q (q (q (w 0xc0e02f90270832 0x7432585df0d1d 0x3dd220cc5110166 0x7432b809f043e) (w 0xc4e1a98312843f 0x406a181c3030779 0x187c428865f059a 0xe544e683bf0516)) (q (w 0x3532181c01d0606 0x10dc4fb44258a22 0x79c09a8133095e 0x17042e58a4503d6) (w 0xeec30b88510c2a 0xf4c32b83030036 0x742118d830efa 0xa2c7684133939a))) (q (q (w 0x4cc74286908857 0xe5c02d877d0856 0x102484b4133872a 0xeec1ef83f904ca) (w 0x186469e82330c1a 0x5c474288510c26 0xf443488205051e 0x4cc326834f017e)) (q (w 0x16c4e6803f0036 0x108c32f8395072e 0x1062099c01d09de 0x2cc75184250c9e) (w 0x408c01f8daf01d2 0x159c813855b0036 0x435a0b8c3410266 0x192c80c85490a8e)))) (q (q (q (w 0x740b8865706f6 0xfc6d780e90166 0x159c813801b2046 0x1dc11641718266) (w 0xcac33482690b6e 0x2a432781e70daa 0xd4432590190d46 0x12d41088021068e)) (q (w 0x51c0a284011046 0x2e645a48d2d09ea 0x1b0c379872912b6 0x16143a087370e72) (w 0x5c410f8ea30a22 0x159c2b890270542 0x2cc00e86370ab6 0x3a4209830309de))) (q (q (w 0x4cc811803f1b5e 0x41541f941718036 0xf5c391866d04aa 0x13d42c285890aba) (w 0x1cac39b86691a5a 0x1af435d895b0d52 0x77413482a11806 0xe2400e863703ce)) (q (w 0x84628880e90826 0x144400d83132045 0x4cc0b8809f1d46 0x157434b83d6843f) (w 0x1cdc2c2858900ea 0x51c0a287291046 0x3a459084f30292 0x192c327821080eb))))) (q (q (q (q (w 0x9a41508075096a 0x87c80c81e703ba 0xc0c059801d0a22 0x104c1c4801b2046) (w 0x27c751803f1b5e 0x103203ac13302e2 0x743258c030c9e 0xd4c01f8daf0166)) (q (w 0x1d481381eb2032 0x5c404f8ea30606 0x51e00d81332046 0x2c8427981490875) (w 0x2fac1508147096a 0x409c0f581e52032 0x5c404f8ea300ea 0x4cc8118daf01d2))) (q (q (w 0x7431b801b0606 0x1d601f84ef0166 0x3a5a070c51701c1 0x14242c989d100f2) (w 0x40640f48269047a 0x159c02f89e501c2 0x12d42608103204e 0x3a4059801d07a2)) (q (w 0x408c1a6803f1b5e 0x38603a85b90036 0x153c2c984530505 0x159c02f81df2136) (w 0xfc28480ff17d6 0x384325865d0b66 0x17e00e866709de 0x840fd830714c1)))) (q (q (q (w 0xa1412580ab00a2 0xca41938d2d09ea 0x1bcc39483b51732 0x1dec3b887010d86) (w 0x193c02f8b350cda 0x741a680e10c96 0x16e420983890166 0xfc6d780e900ea)) (q (w 0x13ca02fc01b2046 0x7432b80e9026e 0x192c3be84b5029e 0x287432b8e99141a) (w 0x408c6d7805f1d46 0xfc059801b003a 0x11846b6839a80bf 0x178c3478d850a92))) (q (q (w 0x287432b8a270efa 0xe5a070c05f003a 0x17c081c68f0a92 0x4de4ac8b988267) (w 0x13dc39881478d86 0x185c49683ef029f 0x23d20b8c0e9096a 0x11ca0b8c1710c32)) (q (w 0xe5c09e854d005e 0x28dc54c42118072 0xd0410881170ece 0x1d0c4c389131f96) (w 0xdd403b87d30f56 0x3abc30889370566 0x24941e884ef0c2a 0x1d445e8171049e))))))) (q (q (q (q (q (q (w 0xfc40c801b1116 0x17c62380d30166 0x142407084c10992 0x23d400e81330cbe) (w 0x206444581711eb6 0x2cc00d850901c2 0x2c82070c05f007e 0x5c6074813392b2)) (q (w 0x2cc00d88191116 0x38425a805f007e 0x8460b88c0481c3 0x7402f86570205) (w 0x185447a40e181c2 0x269c30b824f010a 0x40e00e864d0efa 0x87e32e8b1d07d1))) (q (q (w 0x269c01f90c11031 0x74070864d0efa 0x956721864c8467 0x269c11988f5003a) (w 0x202a070c01d01c2 0x8ce2ad8567084a 0xf4c32585b3043d 0x1ff210fc01d0c9a)) (q (w 0x51c3bd428394f6 0x87c1ef8e08828f 0x214141421f88d2 0xc0c04282328607) (w 0x1df410f8617049e 0x74325864f0c9a 0x1d401f80b30036 0xe5c02f421f81c2)))) (q (q (q (w 0xc0e10f85490467 0x1eec4578f0d1d89 0xc4e45985170a22 0x1ca437987710801) (w 0xc4c2798b210e62 0xe1c00e8637114e 0x169c269431381d2 0x8b436987030d96)) (q (w 0x27941f48449010a 0x941f7824b060e 0x2edc27b83b50762 0x1aa439586f90b86) (w 0x4dc35e86bb12b6 0x5c428a850d01d2 0x1e47868794804b 0x9446587bd118e))) (q (q (w 0xc4c0b885170a22 0x17c03a80b30c6e 0x130425a83d101c2 0x96181801d043e) (w 0x27e46dd8f0d20ed 0x13c2189c88109de 0xc4e333831317f2 0xdd623d875f12dd)) (q (w 0x84630b8211049d 0x1d0c652439b88d2 0xe6c1ebc9f91b76 0x220c440866709de) (w 0x6c012831307de 0x38402f803f0166 0xc0c10f84b507a2 0xfbc1088882804b))))) (q (q (q (q (w 0x17c0598bf909e2 0x87c25a846901c2 0x6c1eb801b0606 0xf44070866709de) (w 0x84601283e3043e 0x2e6422381430aa9 0x1cc412786c30d72 0x17c05984f7010a)) (q (w 0xc0c10f84b508d2 0x844074802507be 0x29c4860894e8627 0xe6e288866709de) (w 0x164c25290c120f9 0xe6e1f785090736 0xc4c1cd81470cd5 0x17c059868f0c9e))) (q (q (w 0x844012830301c2 0xfbc307890a828f 0x2cc0a38afb029e 0x130425a83d100be) (w 0xf8c181801d043e 0x142410880e9004a 0x8440b880e10a22 0x87c25a805f0166)) (q (w 0x51e30b8d34804b 0x20541ba880b0e86 0x171c307880f08d2 0x16bc5fb872909e2) (w 0x12d41e88469047a 0x175c0a38810829f 0x1e1c23a82bd180e 0x2bec3a18593102a)))) (q (q (q (w 0x145c28887af1016 0x203c400814f0a12 0x2cc00d80250ffa 0x11a40708075007e) (w 0x7410f84c107a2 0x199c75540258606 0xfbc8608882828f 0x380c39b872909e2)) (q (w 0x1d0c43e8f63110e 0x12d401f8283028e 0x199c5d088810166 0xd3410f83d100ea) (w 0x27e400d80e1004a 0xd3444081470e86 0x2e8410f83d109de 0x38401282830cce))) (q (q (w 0x51e00d803f00ea 0x1d0c45785110265 0x21cc76280e91166 0x945d08283028e) (w 0x6c10f83d1096a 0x17c03a803f0166 0x164a012c0e10cce 0x27245a141479aa6)) (q (w 0x2c8421d81430f76 0x3a445488b31a5a 0x32ac4f3414f8a12 0x192c2a7865d087e) (w 0x311c0a3814f096a 0x2cc00e86370ace 0x38402f8387007e 0x22a4459801b10e6)))))) (q (q (q (q (q (w 0x53e03a80251156 0x19b4334835107e5 0x1aec4ad86a90e6e 0x2e645b180190d7a) (w 0x193c3ef81431052 0x192c6d985530576 0x229c0598637096a 0x6c43980e91162)) (q (w 0x17c36880e10a22 0x22e2108c01d00ea 0x1ca439b82a50c22 0x6c43982111a5a) (w 0x14443c980251156 0x38403a814f115e 0x34b425a8254843f 0x61c12ac7370e52))) (q (q (w 0x22bc288821f0ab6 0x384059801d029e 0x94455801b10e6 0x144412a414f80ea) (w 0x742ad89a3030e 0x6c43980e10166 0x87e03a80251156 0x2e645d0850912c5)) (q (w 0x193c0a18743028e 0x8443258553115e 0x199c059801d096a 0x22cc00d887301c2) (w 0x1d401288ab1152 0x4ca0a7c21f029e 0x6c43980e90166 0x4ce0a7807500be)))) (q (q (q (w 0x14242888147115d 0x22a4455821f0266 0x38403a801d1166 0x16dc1fa4133804a) (w 0x53c05684f6829f 0x1b8c26982eb015b 0x1a9c34f87090eda 0xc1c1d3824b041a)) (q (w 0x1cac37c83b1076a 0x1af435d801912b6 0x3d5c4f189bb0fd2 0x50c0b781611732) (w 0x27e436080e90466 0x6c0a389071072 0x1d427780b30c6e 0x4cc0128667070e))) (q (q (w 0x38428a85110a12 0x7402f86d113aa 0x301c30b906c829f 0x23c403b82bd049e) (w 0x378423a8ae70f32 0x1f047a485930e86 0x27940a788c111ce 0x7428485170a22)) (q (w 0x38433380b30036 0x30620a7c133004a 0x846074823d17ea 0x193c05483071669) (w 0x2edc010864b00a2 0x8f44eb84f5096a 0x18dc1b68bf717f2 0x17c1c380b3003a))))) (q (q (q (q (w 0x84210fc0e901c2 0x2cc00d88791e92 0x4cc01280e10cce 0x25a45cc4211829e) (w 0x154c32781430cda 0x740b884b50c96 0x53c070805f0166 0x3ee43808c8482e3)) (q (w 0x10943bd83a5090a 0x8ce3368b3512de 0x267a12acd090c91 0x320c353877b074e) (w 0x1574242870f0a86 0xa960c38589089a 0xa9439c895b04a9 0x18dc3be88830bae))) (q (q (w 0xd6c1ab80b3003a 0x199c02f8c470fea 0x221c43f881f10ea 0x1854070834d0036) (w 0xa960998211029e 0xa94347864f0465 0x21fc3ed8611110e 0x2cc00d8875103e)) (q (w 0x311c0a7813301c2 0x87a119c21100be 0x3a41a6823d0792 0x53c09980e10466) (w 0x3841a68170843f 0x2d0c85a41718266 0x153c2a9843f0286 0x1f645a1423393aa)))) (q (q (w 0x13c427983eb1396 0x2fe45fa8233096a 0x2142119c9d509de 0x2e845a18a0f0c32) (w 0x21f40a389d10466 0x275410f89e502e2 0x6c00e814f0422 0x17c03a803f0166)) (w 0xee01d80e10cce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1499314),(14,242),(17,846849518089030855946956030024),(18,11946090575),(20,12550856858),(24,842258352268427370),(26,106115153797167),(27,9740205157030922625030),(29,120958225145887),(31,11946680407),(33,14362787926),(35,7822338328240803946633),(37,1121499123834839191),(38,941344690761965702),(41,1271282688770091462077457424766480533688680471),(42,9150666050926625734753),(43,60755865109067949080404113),(47,12483706967),(49,1031447472856350753),(50,6383294111765882896523),(52,16644579511),(55,584369360253532965990552436874),(56,66498447125093785481150608),(58,12953469015),(63,11142324371707046256678),(68,118210050777247),(70,16712081601),(71,8117508742071639507089),(72,11437274089914821189654),(73,136354207522995),(76,4543774792309250200229201235247239),(79,2040028),(80,708186330525489717430808944659),(82,129754922918058),(83,465561775529117575319551556915063255744546),(84,282270278373146871828672757766),(86,465560446118540486866688387123565201350662),(87,534854176828936409132123234440),(89,1458209),(90,954879131560116373),(95,133605830647955),(100,14362001441),(104,6752269527285920596103),(107,115460466229386),(112,11946360919),(115,8117382642381584810124),(118,15237960912789815353375),(119,1035928528602734689),(126,864776900026572833),(127,1008923976758403161),(129,115460667277343),(135,614085966231313034007574413456),(136,963870386419859607),(138,1026919683100868776),(143,130869466852459754039705608),(150,67706967165886084789911686),(153,97862373867551),(155,86445095986418119482802207),(163,73450656270317210853564610),(168,824246153520504977),(169,1080987069696835665),(177,8855279415932480438384),(185,995394484165582994),(189,121508115734677),(190,277330306866150144393750085666),(195,12987052816778924843040),(196,842260551895662620),(201,133606837543093),(228,1035946125621125267),(247,102261091213341),(252,133605092925618),(256,194621209395299),(257,136905506963666),(258,873792345753075846),(259,873796743799586950),(260,124804368777350),(261,36574175471421784959795225),(262,14905419600110310195234),(263,873791246241448070),(265,873797843311214726),(272,107214464712872),(274,16107610291),(276,1072112596985051201050039861270),(277,10846928735012546469894),(278,10847144907794660253702),(279,411078048925822023393198867443441444667426),(280,12953509966),(283,8929264569304701395113),(288,1035927981531660455),(289,1008911879848984609),(290,6715407572583371309190),(291,1035927981531652230),(292,529893349359176874090021732504),(294,864778000343892001),(295,1425454),(296,8855446081008154804368),(298,931004360124877584024931721304),(301,44131105699797611298676765),(302,123709554942105),(308,12483428368),(312,2170465435547780508135207559380998),(316,1089988769246183595),(317,95669055742090),(318,2040013),(319,1008905284121591904),(321,7084369466306188484638),(323,29319845686869884500394006),(326,102816619421831),(330,123708816744587),(334,12987503189936136970272),(335,1121499123901980838),(336,12483526684),(342,8892357587951122882713),(348,36574175471421784959868953),(349,14765670539),(356,5050914272048220563494363479810217),(359,837756952134205456),(365,869295894763405457),(369,1080969475564880016),(370,15369437304),(372,8412728721340187795609),(373,11289920815357093109778),(374,127008358678732),(378,123709018022039),(382,837769598330101906),(383,1089971177462849682),(384,279794095989347741577211330592),(390,1950157048700657686),(391,239478555724302879372056982676053456799775627191435274),(395,8782877627634299040958023794376726),(399,120960373588107),(407,102264245444639),(408,54408192786752015330115617),(409,7600770210677578539041),(410,113262248255635),(412,102815008759953),(413,7158178958401818673286),(418,869297544836096145),(423,1094498969097560242),(426,118211795763354),(428,8486475169637500305608),(431,8597218685024632193230),(433,9187559539074045223080),(434,41210611520316187947307356373102362654),(435,102816753819822),(437,8855410050012112601245),(446,71636418373601597629653014),(450,118210990121095),(452,1523813),(462,12618523262569463603279),(463,12483125315),(468,247606446115881701997610811420),(475,1094498418938814599),(492,14794739153262386675778),(496,10552339325116261589018),(498,1121529912307687559),(499,113647993129766750744682552),(504,133605830910133),(506,12027736546106405347334),(507,827042477460455760500823244872),(508,8412584594056007590023),(512,4192962067565624963148821973904522993954185243),(513,68916594069878402216116359),(516,1035945575865450695),(517,12617969311017995788313),(519,1035945575462789254),(520,1035945575865442438),(521,1523779),(529,134156727574706),(530,36574286124867380379582496),(541,849263441162063704976221536281),(542,923349534779777160),(544,12618009843414642122777),(547,113263389532298),(549,61056436032702362929070102),(554,1026942225639629000),(555,87421711753366),(559,53199082463666751790989448),(563,711654513233231905),(565,289712427268365146958739079202),(568,8412728721890346549408),(577,1080987618580373616),(579,8117513250619136376978),(583,136905507078316),(591,8412728724089973784721),(592,62871780481835524919836807),(593,136902151168176),(600,927837191354318878),(603,9150449853946866901047),(604,1522279351851835410),(607,118211795427475),(613,1089988771796639890),(617,113652751966364216383176756),(628,133606300901530),(639,972895731106586825),(645,931005871429744064899861381174),(647,15054083459546891345990),(654,9187505488733838868674),(662,75264524628598618993475744),(664,9187505488733100589209),(671,1117015867454570648),(677,1695790),(680,1013425378637856907),(688,30226576963107594317611036),(703,1026942224498704541),(709,14094147738),(710,16308986037),(718,864778000343506977),(722,126456320942227),(732,12886425664),(737,11437373169657520111647),(739,8486430102296889712670),(744,131956832059439),(757,1121502422369673361),(760,1117024664621465768),(762,614091105973980459235259318432),(764,968389930576674995),(770,269902968788123804504984715298),(774,131957301805228),(783,1026926829993549984),(791,133603213631566),(792,67705712670180088998838368),(793,100616656593031),(810,1675403390463148084),(813,75264598415563367214678169),(834,9187505493132019622091),(845,14499438098204019736582),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(851,15089887040847405711394),(852,3449143),(853,3023169),(854,3514655),(855,3547439),(856,3318025),(857,3449113),(858,3514649),(859,3547417),(861,3383583),(864,9150593972441799458873),(865,3547423),(866,14499591230488700059682),(868,11142297321521979711530),(869,14499591248083033849922),(870,3187015),(871,106115422740633),(876,8412728721340187746449),(878,3481903),(880,106114617548960),(881,3186995),(883,123708548259985),(885,2892087),(886,16624574910307145563291670),(889,3547447),(890,113256811585567),(896,3547457),(899,1040449725516685447),(900,3318087),(901,14942313105852063088706),(903,15052993570294320398402),(904,711649014735487006),(906,1085497268139065425),(908,58034269170230913495998497),(909,34156139369251542462447686),(911,3481935),(913,3187027),(915,12986944724889504055321),(916,3383639),(917,3449175),(919,3514711),(921,1008923974476578905),(926,279807093454708262015361998880),(927,1080944184179867760),(929,1026944423118971025),(931,3383655),(932,11843318655411645177888),(933,3481959),(936,73450951431735937397809346),(939,12618036865563303231567),(940,702641815480746012),(944,1085473625417785504),(945,9187320823554715820205),(947,1116972981198831736),(948,1801504180029521972),(951,80273610948714),(954,58035339135439730027274273),(955,55012028466727876987764790),(958,1884387),(959,1859759),(960,3383631),(964,75264044999728158022541457),(965,136355885244595),(975,111611974221965),(985,684627416971264024),(986,8965991420965225054342),(1003,4316799350066922192914),(1011,111234162421333863025606673),(1018,9150404801458388541468),(1021,1121528809910419486),(1040,819735405792378934),(1044,864771402066083904),(1045,1094493471136932041),(1046,102266997989527),(1050,8265006119717513207839),(1051,1117025764602486956),(1053,8265010638716746334254),(1056,968389380350853254),(1058,11806208973589243494429),(1060,12550660119),(1062,70124486651089690659840030),(1064,102816284000428),(1066,16376529073),(1070,34156139337730741036646417),(1071,767590530032437710360200798258),(1072,111611974123661),(1074,116009685147786),(1075,118208171556999),(1076,972895730905047175),(1077,9150593966943838666809),(1085,11142342363015744405542),(1098,8265105217604838694970),(1101,12953518113),(1110,842270448775585930),(1126,102264380407942),(1141,113643491678320666228826199),(1148,9150269686871960772624),(1153,16712073397),(1162,14765433011),(1166,1080962878159519856),(1168,13825958035),(1173,120959836577951),(1181,133605160050886),(1182,97318457401499),(1183,1080969473349263407),(1184,12322934001327489499206),(1187,1026942225639678146),(1188,62870636657595015985447048),(1189,2398346975798534291481),(1190,132504104575136),(1191,9150621011627119288416),(1192,3088695),(1193,871584749913088801011032358944),(1194,8486466157489234174016),(1197,3449209),(1198,299615645461891771489036132384),(1199,11806425149669892284448),(1200,9150593986187708997784),(1202,8412692696941886718105),(1203,3383599),(1205,1697978562063826976),(1206,299615645461932312132019552281),(1207,36574286124865180886564896),(1208,13557522589),(1209,13872496542763753201752),(1212,73450656270317209377054865),(1213,36573843430029008950460454),(1214,36574286196931022469922886),(1215,8855148803293056737310),(1217,1026940026280878283),(1218,87421711761553),(1219,8412670175645416308881),(1220,58035339139943329654644769),(1221,36574286124867380446887992),(1223,87971601784967),(1224,8412683683694915035271),(1225,1008911880251637793),(1226,8965991420966902775942),(1227,123705729663121),(1228,11437526296992653131814),(1229,1035914782559297553),(1230,36574175493949131160223792),(1232,16375980203),(1235,136905506832562),(1236,869297544836251801),(1237,1013424278857834649),(1238,118208238706841),(1239,65289410679054060817121415),(1240,66495384582719346110054425),(1241,3514721),(1242,279803768724178326555694850080),(1243,616566985757479877998930313376),(1244,1094492919501635723),(1245,1008886590141939808),(1246,6862904954082770862138),(1248,8412728721340187803801),(1249,1026944424931295426),(1251,120959232483488),(1252,13893214362),(1254,229),(1256,8412728724089973891266),(1257,878304192523108507),(1258,1802435),(1259,3383607),(1260,36574286156372784414244886),(1261,1445722008624758840),(1262,2629943),(1264,1544765462205054998),(1265,16926990787607296603275286),(1268,1292580927314640918),(1269,26599578080260235488083990),(1270,3088727),(1271,1697905443869343766),(1275,125359158264002),(1276,9150593984536427307062),(1277,12654903332112488210463),(1278,102815075917963),(1279,2941271),(1280,14315123807345938333762),(1281,87971601784979),(1282,842261101920067731),(1283,136905506881720),(1284,12550750347),(1285,869297544769192109),(1286,16309330098),(1288,12550660246),(1289,299615645461891771488432029721),(1291,14430003350),(1292,61056435924611024069853206),(1293,132504104665263),(1294,136905506963634),(1295,118208238706835),(1296,1589814654229102662),(1297,136902151110825),(1299,136905507012824),(1300,123708011618457),(1301,123709018054809),(1303,8486340029205837258813),(1306,116560246309013),(1307,569517102945257196904988704902),(1308,8486340030308973068315),(1309,1008911880251703329),(1312,3481969),(1313,47153494035810483368894497),(1314,1116994424628682904),(1315,11806208971939372072977),(1318,968376734893449369),(1319,1116998273120780461),(1320,1035929631336022183),(1322,93698650647388621143105574),(1323,65289669010057027776749704),(1324,9187577558973266985127),(1325,102816753819802),(1326,12550668447),(1327,36572404367797585294180384),(1328,2028404384168011861222355525255174),(1329,34155991763780352531103776),(1331,1008893738108371040),(1332,4464580488031405129753),(1333,1116976274834137143),(1335,120960373448863),(1337,13872496542762075086873),(1338,13208332681418425950255),(1339,11806461178466844147744),(1340,1026926829926441120),(1342,1116999922856960055),(1343,1026936177319018690),(1346,1445686270402904086),(1347,19647258430258388293386262),(1349,1008885487811026975),(1350,1008893187614048303),(1351,958557),(1353,1117015867454570701),(1357,102816283967647),(1359,1597594),(1361,1013416029702013078),(1364,8855301948225745174700),(1367,869290946692645017),(1368,279805582297415733729370046486),(1369,133605092835482),(1370,3449191),(1371,8412728729038313152706),(1373,118211594215559),(1374,8412710711340798935190),(1375,936862535503896711),(1377,927847086018789423),(1378,9039931536143424225474),(1379,1103501219409182857),(1380,11806208971389213605905),(1381,8412728726839155589314),(1382,968389382498336903),(1383,9187505493132019597506),(1386,9187577558973267247304),(1387,7674750846158937096327),(1388,62871263855890825760309384),(1389,10671538315),(1391,614090802155988457352766619792),(1392,7121280982050149761170),(1393,14765629643),(1394,9150454355355659141272),(1397,10738720907),(1398,1042418959786412277015595376678),(1400,123709555318944),(1401,9150598488137598763160),(1402,136905573081145),(1403,8412728728488221696160),(1404,123709823721632),(1405,72846193360509896266252482),(1406,123705729695889),(1407,12987016787981636993041),(1409,133605160050838),(1410,106114684543121),(1411,133605831123098),(1413,12986944727638752886809),(1414,1999073),(1415,136905573990569),(1416,118211594494102),(1418,19647110851799450076315670),(1419,111612108570795),(1420,819734300642893855),(1421,819750799357165599),(1422,14765670605),(1424,26599578134303431016529942),(1427,1585381974309830744),(1428,14094540954),(1431,1013430876196315281),(1433,15101214925),(1434,36574286084320138514333728),(1436,12550815903),(1437,34155733486843123370377286),(1439,29319698144468883111936022),(1440,106115221397657),(1441,8412728726838417309849),(1443,29319698112917294823981078),(1447,87421443293329),(1448,10738720925),(1449,10671595665),(1451,29319698112943136233275424),(1452,26599578080273431238426646),(1453,842270998732849323),(1454,16926990841650492131721238),(1455,13873054991865252077593),(1457,26599578080272879938953242),(1459,12987052816778924392473),(1463,34155991763778153507848224),(1465,614086269569752754112901161119),(1466,55616491349509745386070151),(1467,134156593627341),(1468,1745050),(1469,10671570977),(1471,118761685926023),(1472,9187573055373639614641),(1473,8486322008206566809616),(1474,1008893188151312417),(1475,14497276099),(1476,1950088878576943126),(1483,614076899472173896322188918918),(1484,10551929453568162258970),(1485,130307229155533),(1487,13208413754460270772294),(1488,1116998272919207993),(1489,9150593984536695742522),(1496,36574286156395326617550880),(1497,990905181410640010),(1499,11437373169657520209951),(1500,16309387477),(1501,100616052662425),(1502,74961702814824861019668632),(1503,36573843362462369485094944),(1504,102816283877533),(1505,98417029406867),(1507,100949475365906288218857546),(1508,1040450275608510671),(1509,1950089428668399638),(1510,36574286084320138514137113),(1511,279794095952431733781381193750),(1514,7464540800160039567491540285898769),(1515,12618009843415447429145),(1516,87971601817739),(1517,1085491220019650705),(1518,123708816728209),(1519,118208238706823),(1520,16309256405),(1522,684626313499369496),(1524,14765211731),(1525,1117010367815549017),(1527,111229477430235300407083097),(1529,10738720791),(1531,1855604000876593208),(1532,1544855626588028984),(1533,819750794995089425),(1534,100616052662407),(1535,69822624248208381566926986),(1536,8154397742012795330696),(1538,927841582420713503),(1539,34155991687204313848217632),(1542,810742502202245148),(1543,133605831123154),(1545,7933045809333962793113),(1546,11806353092076122865689),(1547,132504104468625),(1549,819741998902067247),(1551,819754099772031030),(1552,133605831139541),(1555,103375628089503363965288518),(1556,130305953980587),(1557,1121529913046376658),(1558,1121523865061171353),(1559,4464548965583463874585),(1561,133605428011155),(1562,819750794995089439),(1563,120960373383315),(1565,16711909557),(1568,1950141653927059482),(1569,120960037904523),(1570,1089973926376145066),(1571,12550815901),(1573,40712009168841759737809056922753704074),(1574,120960708993171),(1576,65288746528717261354746001),(1578,7674534665130150518817),(1579,16376537261),(1580,133605830877331),(1582,9187573055923261432008),(1583,10551785325185745502233),(1584,15906521293),(1585,9187573048775697686722),(1586,6715326495144419672203),(1587,12550750367),(1588,1026935627563204762),(1589,869297543158374545),(1590,6494033124652764766344),(1591,1013430876330262673),(1592,1998957),(1594,9187505490382368080066),(1596,569517707961641409315949715604),(1597,123615100291544634567647238),(1598,13577312604388730609711),(1599,1117022464725639347),(1600,7084387477404552478753),(1601,123616834470152191827386402),(1603,14765662413),(1604,106115221397649),(1605,136902151168160),(1606,134156727894231),(1607,34156139369260888915304480),(1608,16376291531),(1610,12987052816778589241376),(1613,16712098012),(1614,8412728729037172129949),(1616,122105197422654854925770786),(1617,115462278439071),(1620,12550750365),(1622,133605831155925),(1623,927841588460568607),(1624,123705729720474),(1627,133603213615274),(1628,106115020071065),(1629,106114483224721),(1630,133603213394067),(1632,15532703509397612847192),(1633,73450582312183234219262006),(1634,1121529913046163637),(1635,869295894964723857),(1636,12550750355),(1637,869296444452053046),(1638,222109201236019),(1639,711654512695975969),(1640,968388282987135111),(1641,1026936177184751770),(1642,1103514961828012178),(1643,873796744135131270),(1644,8966135548799832473746),(1645,8486470663288824971398),(1647,133605831139506),(1648,133605831139509),(1649,8966135551548611543186),(1650,11806208973588706598929),(1651,968391031765778567),(1652,968376734960574611),(1653,1697887849535651862),(1654,968361341193633816),(1655,1896045683048497174),(1657,73450766964290252902662348),(1658,102816619602094),(1659,15101198496),(1660,132504104665261),(1663,8412728726839155613899),(1664,13557293213),(1666,34155991687204313848086545),(1667,963870386017198219),(1669,16376553667),(1670,100615985504401),(1672,8486511180284925698087),(1673,8966144552701491953818),(1675,564568668145920500156685615261),(1677,1049465171377447046),(1678,1035947225669755014),(1679,927843788424085562),(1680,1080943082922958895),(1681,86871082917935),(1682,113260302041135),(1684,13577312602188029632529),(1685,1008893184392683567),(1686,12617969311018801094687),(1687,106114214731921),(1688,7600896314770914394139),(1689,477896845173195353846318374943),(1690,113261375897744),(1691,927847086958313519),(1694,8412584591307564245127),(1695,564559297937638673671957897362),(1696,927847636916183087),(1699,810742502202261534),(1700,532370438769445160685529145479),(1702,36574286124867380446691360),(1703,963870386419859479),(1705,8966144564246968131778),(1706,65289410570967669760229511),(1711,8264857502583775559738),(1714,1094492917622554763),(1716,8892357570357997478059),(1717,36574175471427282584936465),(1718,131957301805227),(1719,968361891486474387),(1720,1013422626838913172),(1721,115462546604170),(1724,702645114417717281),(1725,819734302320672815),(1727,102264245706799),(1728,69521167673662056447795350),(1729,1974499),(1730,16712098028),(1731,16376529068),(1732,131953811955884),(1733,7933045804385623687303),(1734,7932816108158230544408),(1737,65289927304997658451706002),(1739,788223404620783751),(1741,12987016787981905813536),(1742,1013431425616298014),(1743,13577348635934797389872),(1748,118208171548817),(1749,8855504605810728960144),(1750,1080966725309087856),(1751,12483543070),(1752,8892357580805304238225),(1753,120960373448861),(1756,8855148809893817745441),(1758,74959009283906837427200087),(1759,10671448097),(1761,1008923974476701785),(1762,1117015863091470423),(1763,716156463526002742),(1764,5829855740962542395422),(1768,74961665925842512922214550),(1770,1117015867252736089),(1771,7896134288640320413774),(1774,100616052662419),(1776,133605428469966),(1777,106115221545133),(1780,1085491218744606873),(1781,9187347845151808798750),(1782,1974318),(1783,102816485163155),(1784,7158178969947227742342),(1785,10335526995),(1786,8855364996965891448886),(1788,7121262966551994310710),(1789,8412728714191080497306),(1790,564568668109031520007813087392),(1791,68917073721255315042222240),(1793,12987016787981637378080),(1794,87421443252359),(1795,1008925627905581208),(1796,120960373604556),(1797,1990869),(1798,9150454355355390812312),(1799,837756402579759239),(1800,837753101695328313),(1802,108202698242195238399959087),(1803,599232499111769452597506064552),(1804,824246703410618515),(1805,1117005966950203439),(1806,7084252339176946802713),(1808,824246703410593945),(1809,12953313437),(1810,106115221414045),(1812,58639691477383589835980938),(1815,1117019159009247337),(1818,6715326496793754263686),(1820,1040450275608486038),(1821,1933537),(1824,16175038637),(1825,1859791),(1827,124806650757288),(1829,1026919682631073959),(1832,136902151102633),(1833,9150548930945954291766),(1834,13872496542763753201720),(1835,133605160050823),(1836,123615100178952994481725446),(1839,133603213631658),(1845,131957301854380),(1847,136903225057464),(1850,8855148803289835233310),(1851,927828387811278865),(1852,127004197388335),(1853,711647912807227422),(1854,55616380669045303061651592),(1855,95669055742099),(1856,918831641232777354),(1857,1013416031379914905),(1859,133605092581515),(1860,995411530085949638),(1861,810742502202212376),(1862,98967590600810),(1863,1026919682631098536),(1865,8486430115490425069607),(1866,8302007726701247324358),(1867,13825949774),(1868,133603750527158),(1869,102266662387880),(1872,136905507012792),(1873,16644522104),(1875,534854175943384603354314457224),(1876,111225640025575111036100625),(1878,86871083139119),(1879,9150620988537844391975),(1880,1116979577059926033),(1881,1116979578671136815),(1882,1094500068206264470),(1883,133606300901577),(1884,133605092892873),(1887,1008919576832639023),(1888,11806425149670160719904),(1889,87421510426759),(1890,864770298594459679),(1891,7932973744041330139274),(1893,106114617442449),(1894,87421711687819),(1895,65289927304997659861041304),(1898,123708011438234),(1905,1008911880251326497),(1906,864778000343957537),(1907,1121530462734917785),(1909,68917073725751215135105169),(1910,8412728714190879137937),(1915,68917073730263064254103705),(1918,14362820694),(1919,7674750854956036858001),(1920,7084234306634415071249),(1921,68917073743777711762563266),(1924,10671595553),(1925,72846193360509894789431449),(1928,14765465781),(1929,299615645461932311582263738393),(1932,136902151151776),(1933,75264044999732556069077149),(1935,7674714826158548066440),(1936,14942159963120948469778),(1937,34155991682700714220716049),(1940,8412728726288393060512),(1942,100615985504289),(1948,7969822186296535220247),(1950,68917073743773313179074713),(1954,8117346603139205333137),(1955,11806461178467179749408),(1958,11677196305),(1959,864777994169081873),(1960,34155733428283682287116320),(1961,188030850195478),(1962,7932973748439779303562),(1963,26296202859679909463449626),(1964,113261375471647),(1966,108202661326189092844003375),(1967,878307482668359705),(1969,16173883423),(1970,1080950781652107311),(1971,708156715016145486697917046810),(1972,107212988088367),(1973,9150233632238566301712),(1974,963853891262038105),(1975,871584749912597875665628561425),(1976,16107651184),(1977,26296534923593984359268377),(1978,75264635291046463315312792),(1981,927841589400092719),(1983,54408192786748712834834463),(1985,7158178974346951868550),(1987,113652014096591921078534176),(1989,8892357563211104788625),(1993,132501755527215),(1996,1013428676904624273),(1997,9150404794861318774800),(1998,106692167985821077882535953),(1999,1080977170870698031),(2000,15436562534),(2004,111225344855148633803726895),(2005,7600923336367873310753),(2010,16309297365),(2012,123314123386407213708361757),(2013,927843788423381039),(2014,8486466127797655748697),(2015,927843781712404511),(2016,206716307021912),(2017,113262181335071),(2018,1008893187614048335),(2019,11843201539279130247199),(2020,7674768860558251925640),(2024,1008911880251736097),(2025,55617266144289887205113992),(2026,123708011552928),(2027,65289927079803932852248712),(2029,1932165742687092768),(2030,8264983604474263158880),(2031,282270278483854357868694290438),(2032,7674566196924947456136),(2033,8855364983771751915550),(2035,1085495067505336493),(2038,113643491624268673533354039),(2039,102816418201768),(2040,7158160953350030549130),(2042,1933469),(2043,8855473044873370263623),(2044,8265069192108703334433),(2046,1396214294466838550),(2048,96723215973969593341706272),(2050,8966144543353965183130),(2051,1026919682966642856),(2052,6862891410292029530143),(2053,1008893188419747873),(2056,86868532781103),(2057,1035914782559559727),(2059,783720353943920781),(2060,12483493912),(2063,106114684493969),(2065,12483739702),(2067,15033909344),(2068,1080963428250927248),(2069,10551974491763392094230),(2070,7158178969948368552070),(2071,133606770385068),(2072,1117005966950203423),(2073,9187577550176100221080),(2075,711652310518341665),(2077,8855473083357954695207),(2079,711654513232846881),(2080,131956161003692),(2081,8412728726287990120593),(2082,9150512885652569923662),(2084,106114483200145),(2085,106114483216529),(2088,810742502202146832),(2091,4665330579186002438049520207462432),(2092,8264961087019841667105),(2094,927847080649941023),(2095,6789212565475876470904),(2096,9187573048773214306472),(2097,9150684070823364837528),(2099,16174653557),(2100,8264843959342521901081),(2101,8855473062466562695215),(2103,9150593986187239162008),(2108,8117436673482283974801),(2111,8855306450726129352848),(2114,34155991763778151293124625),(2115,79171951386655),(2117,1013416029835616303),(2118,97318457401482),(2119,106115154485408),(2121,133605428486346),(2122,1932092624492609558),(2124,113262785183791),(2125,107214867251356),(2134,68009678276660909224493103),(2136,995409880751325339),(2137,1085462078800461854),(2141,7084369463005371957271),(2142,68917073743775511530954897),(2145,123709554925713),(2146,1892398),(2147,123709554942109),(2148,14497112150),(2149,616567892931419408538531381442),(2151,1099010814995218638),(2153,107212048482320),(2154,2398324453952576544793),(2155,61056435924610470622994454),(2156,9150512907648506642489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df44418255110d 0x6c00e86150c22 0x21f40c3873912b6 0x2cc00d887913f2) (w 0x94070866709de 0x53e01d85670ab6 0x1cc446386f30801 0x151c6968b211432)) (q (w 0x193c32584b50a92 0x2cc00e86370cda 0xec2b3805f070e 0x4cc0a7834d01d2) (w 0x847ef417181c2 0x2edc7a984f500a2 0x1bcc39483b11732 0x1dec3b887010d86))) (q (q (w 0x2cc00e863702e2 0x3a402f838709de 0x384099814f069a 0x14400f80a882e3) (w 0x2e642e18bb7074a 0x1c0436186f30762 0x17c0598136803f 0x40564137829e)) (q (w 0x1db437184d305d6 0x834353869f0e12 0xed41258307074e 0x1be42e18bb70762) (w 0x3a435e86bb0d52 0x1cc43bd8137069a 0x231c41c87e9003e 0x5c42888515120e)))) (q (q (q (w 0xe1c059801d0c6e 0x15c42b3802500be 0x4cc0a7834d0076 0x27744cc401f81c2) (w 0xe9418485b70762 0x12d461386550046 0x192c36687230ed6 0x193c500870b0ac2)) (q (w 0x19b422684d50836 0x1dec0c385890cde 0x7431b87310e82 0x20043fe80250166) (w 0x7c141880d1006 0x144400d803f00ea 0x2b24245403b81c2 0x1b2c64186a70e42))) (q (q (w 0x2b62ae844d1f72 0x2b424286111029 0x200c3fb81870b12 0x2b62888807101a) (w 0x38c2db87d71331 0x12d420b84f30046 0x1a9c32587170a1e 0x19bc33682530c9e)) (q (w 0x1cdc39c872912b6 0xe1c00e83a5015a 0x20343fb87fd00be 0xa143798511004a) (w 0xec38083b1076a 0x38400f82831002 0x2cc00d803f00ea 0x93c4ae88148047))))) (q (q (q (q (w 0x185440886190c22 0x202c2b381470a12 0x201c62387d50046 0x203c40288010506) (w 0x6c00e8025003e 0x17c03a803f0166 0x130c325401f81c2 0x9633680238c9e)) (q (w 0x6c00f80430ee2 0x1df466f403b803a 0xa6c11685b5007f 0x1b1435086d3064a) (w 0x6c00f80430c6e 0xfc00e405f803a 0x185c00d801f0086 0x39402f82af049e))) (q (q (w 0x1aec4eb818f01be 0xed41d283a70076 0x9201dc0b30762 0x10c01d86fb12b6) (w 0x9600e801b003e 0x3ad40b7816d0411 0xee1f0818f01aa 0x3f043bd86c319be)) (q (w 0x283405980251132 0x7400d801f0086 0xe8c0118b34804b 0x6c00f80430166) (w 0x101c1044023803a 0x141c0b7816d007f 0x1b0c0c780d51d6a 0x1df4327866d0ef6)))) (q (q (q (w 0x21c42618cdf0c96 0x28340598023004a 0x7400d801f0086 0x110c05b8208804b) (w 0xff46798cd314fe 0x24ec5c385030efa 0x7e42618cdf1cae 0x6c00f8043141a)) (q (w 0x94284805f803a 0x5b41f08208804b 0x3ad43568cdf02de 0x1a1c06a86f11046) (w 0x207c42189e31332 0x2cc01281ff03f6 0x6c00f8043141a 0x1c1c1044025803a))) (q (q (w 0x25944fb8c43189a 0x337c02f877d0a52 0xd3481188770986 0x7c0218a0d1742) (w 0xeac333801d0036 0x5bc203871080eb 0x2b62618eb50a0e 0x1b4c1168d83062d)) (q (w 0x92c35086c50002 0x1bcc1d58329064e 0x2b2000c80d0fee 0x406a8eb502da) (w 0x337c31b8b390ffa 0x59401f40018b6a 0x130c6b28eb50a0e 0x46c05186a0807f)))))) (q (q (q (q (q (w 0xca419390190496 0x208c01f80d501ee 0x481183891b5e 0x1c0435b86f3076a) (w 0x2cd43bd83a5074e 0x142432780230cda 0x337c02f864b0efa 0x283405986370986)) (q (w 0x7400d801f0086 0xa82000c075004a 0x82459c81690b16 0x1df401f81070202) (w 0x10c50684c319be 0x8e00e801b003e 0x15c461982bb0411 0x408c6d782a107c2))) (q (q (w 0x7c0218cdf0986 0x1f6a012c01d0036 0x9462387d50076 0x193c336877b0d86) (w 0x337c02f864b0a12 0x10c50680b30986 0x1d400e801b003e 0x187a000c0010046)) (q (w 0x282a011ccb903ba 0x187c2838129148a 0x185c1ca85cb10a2 0x337c3be805f141a) (w 0x10c261864b0cbe 0x9600e801b003e 0x256c7638ba107cd 0xf8420386bd0a0e)))) (q (q (q (w 0x20040b7816d1052 0x130c59c8397072a 0x10c66f877d07a6 0x94439801d003e) (w 0x6000801b0cce 0x130c8498ae305d9 0x40641a98d4c8077 0x15b42b38965204e)) (q (w 0x4811803b0ab6 0xf4c3be85090c9e 0x130c66f805f0c96 0x7c0218a0d0166) (w 0x2062000c01d0036 0x269c7518b390206 0x6c00f80430986 0x60008075803a))) (q (q (w 0x46c45781750761 0x1f1438086b7004a 0x35343bd90270fd2 0x269c03a80b30cda) (w 0x3ad406a85090b16 0x25942a985670ab6 0x50c5948a0d153e 0x192c327805f0002)) (q (w 0x6c00f80430986 0xd4c80c4025803a 0x259401283972046 0x17c03a8b29153e) (w 0x283400081430986 0x7400d801f0086 0x6e0f285948003 0x85c03483690591))))) (q (q (q (q (w 0x179c7508236804b 0xcda02fc06906d2 0x199c172905f1c96 0x9203ac06906d2) (w 0x7643ce402580be 0x17ac127807b1a46 0x1a41b482311bc6 0x85c30b836280bf)) (q (w 0x128c03440a380d2 0x1d46f18e16815b 0xda45c0802506c6 0xa4c71d40b380d2) (w 0x296412b866300ea 0xda405680b3053e 0x172433f40b380d2 0x7b46d586910b1e))) (q (q (w 0xa7c64582570476 0x2ce059806906d2 0xef4118908b049d 0x1d206fc06906d2) (w 0x37c051cde30146 0x1a41b480b3004a 0x28a059c0690946 0x2b4012806906d2)) (q (w 0x41fc0ea8d2a8147 0x93c01a8231211e 0x322a06fc0b30146 0xd406f807500be) (w 0x1a401280a3049e 0x401c5044025815a 0x199c17282a319ea 0x1a41b4829f04ae)))) (q (q (q (w 0x8fc0968025015a 0xa8c67a90071992 0x95c33382e50166 0x2b40348369053e) (w 0xa7c151861b004a 0x8c423480ad004a 0x1a4046806906d2 0xd66408896804b)) (q (w 0x17e81f90690f89 0x1a64058b671031 0x1d63dc835d1149 0x1932051c1dd0dc1) (w 0x2a2056c4c705f6 0x2ce1958329060a 0x37e0ce81851fa1 0x21c2070c2831031))) (q (q (w 0xd3449b40e5896e 0x34d2081c8871172 0xd744b6412d858a 0x1eec78988b88267) (w 0x22bc45588b5117a 0x53e1a98d6a826f 0x39f20b6c2650065 0x4114509417181e2)) (q (w 0x23b447887c111ea 0xd344eb8bf682eb 0x32e480541859332 0x20a2108cb8503ff) (w 0x7210fc16902ca 0xfac84a422d8982 0x3fdc47842318de2 0x2be02480ae8467))))))) (q (q (q (q (q (q (w 0x224c44e839d0c8d 0x2114308860f1b06 0x1d0439b87010e52 0x15c40e18b0b0542) (w 0x16e481390191dfa 0xd0428485390a4e 0x195c0468567144e 0x17a42ad801d1d42)) (q (w 0x8f64e689f6846f 0x8dc11fc6571a16 0x8fc00e4237803a 0x220c06e87ca847f) (w 0x93a125c75709e6 0x16e44af8253854e 0x2f5c8118025065a 0x1d0439b87010e52))) (q (q (w 0x9561a080011616 0x95477e84c31579 0x41f1855b105a 0x35b432b88551ee2) (w 0x7bc11b823f07be 0x36142b390270542 0x3adc7ba4255803a 0xa0e2b386571d42)) (q (w 0x16e415a904b04d1 0x2147a886231b5e 0x185c74b824f08f6 0x746c286030c2a) (w 0x3bf4585873b1482 0x12d41018abd0efa 0xa0c1a0882d04aa 0x3dc41f1855b2032)))) (q (q (q (w 0x8fc1ef82370c1a 0x409c15081ef0002 0x7be00e8d850ace 0x1794264877d0405) (w 0x196c1b78a2705fa 0x448181ef0a72 0xf7c32b8d0b046e 0x15c400e823f07c6)) (q (w 0x22bc0dc879c83df 0x22aa07ec0fd0fd2 0x228211bc8b908f6 0x2454000423f88f6) (w 0x740f78c9a84ab 0x23b46cf88f483df 0x2982141c62308f6 0x38e1a880eb01c6))) (q (q (w 0x14242888e571df9 0x2c343228db281d7 0x740008ee50ace 0x28ea142c19d1d96) (w 0x37ea142c2851d96 0x12943c4429b82c2 0x674142429f9e36 0xa8e179801c850b)) (q (w 0x2152c6e708e1 0xad610d8d870632 0xb2624f84a906d5 0x15ec8618af91589) (w 0x2b2c24c82c885cb 0x1d62164cbdd1bfe 0x4400a880504b6 0x2bc4e1425b8016))))) (q (q (q (q (w 0x85c10c83771686 0x2be2bb85730af6 0x24ca175ce530a15 0xbb645b888514ee) (w 0xc0e09f831b0271 0x26a110cd2f0441 0x13d2023c2d7008e 0x1ebc40485170876)) (q (w 0x2c3a183c7fd1a9e 0xb9c00043098cae 0x1f8c0d188a88627 0xc660128ae4862f) (w 0xcb643981ad0f1d 0x93a19bc30920c1 0x68c3f84351a026 0x2541714363902a))) (q (q (w 0x29742ce42e38522 0xccc4554369833a 0xe64179861e8667 0x2d0c12e42f3872e) (w 0xdb62c6801c86d7 0x1eea1b7c57d17c1 0xdd63d687c5037a 0x202a1cdc1b50fd1)) (q (w 0x20a21cec87d1eae 0x2eca1ebc0f101f6 0x2d444c943e196ee 0x3dd21f1c19d01fa) (w 0x195c32d8a07159e 0x1e9c0d6881487cf 0xcb43fe43f39172 0x1e4c1568f00865b)))) (q (q (q (w 0xab2200c8b31152 0x6b43c187970f42 0x28ea200c4010352 0x1036012819d17fa) (w 0x11a420bc62f0039 0x106e84689488833 0x10ae239802f0941 0x940ce8bfd1325)) (q (w 0x24b464a890a8893 0x6a440c446191fa 0x86416f44638fa6 0x7a404d86d905c6) (w 0x139c20141e98932 0x34462880331526 0xb8c16f821904ae 0xe40f480f90136))) (q (q (w 0x7ba0f4c0250016 0xaa414b42df8832 0x130c00e4297876a 0x261c21e8cd085c7) (w 0xe4202800b1322 0x6740128bfd00c6 0x3f4a201c0f919ce 0x138c047436186c2)) (q (w 0x2544c380cd0272 0x14ea047cc6d00d6 0x314401980cd07f6 0x23c004823501a2) (w 0x2ff47e8806306c2 0x67422480390806 0x3e416f80250016 0x3fc4ae8fa080c7)))))) (q (q (q (q (q (w 0x303a047cf711d46 0x34668983e90a9a 0xb7c284886917d5 0x3e600e800105ee) (w 0x674206875119ed 0x3e44ce895d0c06 0xacc005901906ba 0x3a8c2eb80250b72)) (q (w 0x417b8f7105be 0x152c07cc611003a 0x86430a8fa10c66 0x417b82ef1d36) (w 0x18547d04219803a 0x93c10c821d01f2 0x7400082f70c32 0x27440318c0681f3))) (q (q (w 0x10da11ac00b08ea 0x23a177c3fb0082 0xbbc4fb814700c6 0x942dc800b10d2) (w 0xbdc30c824f043a 0x17c407c801d0002 0x184410c82150c2a 0x2704031408f85be)) (q (w 0x142409a895d06c3 0x18a09ac3410016 0x11d411a8c071f6a 0x8741a08135011e) (w 0x186412782b30432 0x175c07c80250b72 0xb7c75186151f42 0x7400082f71ee2)))) (q (q (q (w 0x6741b040638c22 0x3fc5b7408f8016 0x7423a8d53204e 0x4d67b885b90566) (w 0xbbc215843f01a1 0x2c0128869026a 0x17c43be8619049e 0x18547d085d7042a)) (q (w 0x18447b882df1d46 0x87407c808f00c6 0x7400082f70432 0x4d6648864681a3) (w 0x1e2c475896b0aa5 0x76c70781350c9e 0x421413481e9039e 0x2d0c4b290271dfa))) (q (q (w 0x93c005842b087e 0x3a8c7d085d70c32 0x18c3088f7105be 0x86410e80f9011e) (w 0x344284800105ee 0x18e30a877d003a 0x11d46a98b6f204d 0x23c068850900c6)) (q (w 0x3e430a8fa10bae 0x87430c824f0566 0x16e47518f710432 0x9400e800105ee) (w 0x18e30882df0016 0x2f32047c2b316dd 0xbe400040d19b86 0x3e60318419119a))))) (q (q (q (q (w 0x7209ac9b3030d 0x24c00040f981f2 0x10640f7854f0127 0x185407741e9888a) (w 0x18c7518567204e 0x3e40f4841903de 0x203c0d187ea80c7 0x68c3ac40f99166)) (q (w 0x1b9c79441e99052 0x8d657587588433 0x165216fc74912bd 0x338a1b0c5971dee) (w 0x3ad401f816502d6 0x130c1cc8cd882cb 0x1e9415e88b68807 0x103627f8358857b))) (q (q (w 0x41c08081690411 0x16b426181651652 0x39e07382fc8203 0x244a20cc1cd1c31) (w 0x10ae43e87c514d2 0x66a164c1e30591 0x8c1c944498172 0x16545978ace8047)) (q (w 0x119678c861e8727 0x11fe6f489c31e15 0x14b42b289b71385 0xfbc28884f48903) (w 0x113e2278604890b 0xca2245cc290d21 0x145c205448d86a6 0x124e0f583608817)))) (q (q (q (w 0x3ba24ac38703dd 0x215a11cc2390476 0x418a11dc0250c2e 0x17e458e4497804a) (w 0x480c836d05ee 0x1f243df89c31596 0x1eca24dc01d0a42 0xc7c2818b7f016e)) (q (w 0x2bec24e84bb06aa 0x1efc3e485670b26 0x33b450840b78936 0xd56743801c863f) (w 0x12860b3849d8732 0x270a18fd019063e 0x15ec2ca44a39d72 0x19ac1d78624894b))) (q (q (w 0x12ae24f8be4875f 0x18bc0fc84bd1d9d 0x1efc3e4846913a2 0x159c2c99019063e) (w 0x7e425544af8936 0x1ebc3df87c91d9e 0x12bc3e08593063e 0x326c049849b0ace)) (q (w 0x2e6c6b641f98ace 0x2dc0fc8e5f0d22 0x742b3849b2032 0x2f7c6b787b2816f) (w 0x3c2481b41f99d9a 0xc7e1d583750f8a 0x3dfa1baccdf0039 0xefc347831d05ae)))))))) (q (q (q (q (q (q (q (w 0x1ebc0ce85711912 0xc7c3dd819d03f2 0x388c5c241f98f8a 0x7e618f87bb03f2) (w 0x2bac5ef8a1f0f65 0x1f140ce81f9207e 0x1d6c39b87e683f3 0x18341ef84088937)) (q (w 0xd3c10786910066 0xfc47f78391017e 0x120c72a8fbc841f 0x1dc427a8dd52062) (w 0x2edc37889d70e5e 0x946a78043195e 0xd3c1838818869f 0xcc1f5840900ae))) (q (q (w 0x83c1cb82e7132a 0xd0431b83870222 0x26a401283bf033a 0x9646c386570c9e) (w 0xeec1f88fef04ca 0x83e107819a80af 0x6441cb878b1ae5 0xa9c13b8057041e)) (q (w 0x3fbc32b825904ca 0x18641df83bb1b0e 0x185c3bf83f10c26 0x326c2a4820280af) (w 0x1524322868e8323 0x1a443058e08841f 0x1a242b6806e860f 0x83c323816f060e)))) (q (q (q (w 0x644522834503ba 0x15c1398399072a 0xeec01286190efe 0x3d5c4024057877e) (w 0xe540e8814305ce 0x8541398a45200a 0x9443b819d0682 0xfbc4f7897280df)) (q (w 0x234c46088db0c9e 0x186430980dd1a16 0x26a43df8dbd0c2e 0x21dc10188e300de) (w 0x2c1e88011002a 0xeec1df805707a6 0x15e4e680250086 0xb1415f902f1fdd))) (q (q (w 0x15e00e8057059a 0x268414586571c19 0x1d8c572406f804a 0x86c01283bd077e) (w 0x326c6d58e0c859b 0xc1e10a80250d22 0x15c16681ed0ace 0x7ac7ea4345803a)) (q (w 0x2345228cf8869f 0xd16012834f068a 0x10944458f571031 0x6bc489434f873a) (w 0x2eda204c8190f56 0x14443c7866d12a2 0x262a241ca8b035e 0x120c405897f0a22))))) (q (q (q (q (w 0xb9c327834f0812 0x50c2ad83950d1a 0x187c1a0837b0526 0x25341798cbb138e) (w 0x273402183bd077e 0x93c1a2801d0436 0x10263678057004a 0x25fc241cf571635)) (q (w 0x14442ad896f1c82 0x10c189839d069e 0x674367834500ae 0xdec1a0840903ce) (w 0x1094546434f804a 0xe6414786910ab6 0xd14021834f0286 0x6743678057049e))) (q (q (w 0x941a0840903ce 0x1e1c42e8814851f 0xe7428884831cea 0x180c17383990286) (w 0x1a3462b84231342 0x74021828f0c9e 0x15c012824f068a 0x10240f3819d0d9e)) (q (w 0x93c1bd8eb30682 0x10240f386cf00ae 0x1eac7b78912851f 0xd3c0c38a8a869f) (w 0x947b386bb0e6e 0x175c73d4423849e 0x202c40c897f14c6 0x50c2ad8423102a)))) (q (q (q (w 0xa4c1cc86911b0a 0xeec67c82a90516 0x10240ce81e7051e 0x94021824f0d9e) (w 0xa2e1a2801d00ae 0xc1c0bc8c6703e1 0x15c1dd8cf905a2 0x1bc1cc82cd068a)) (q (w 0xca147c01d0516 0x8242e585cd007a 0x33244e6816f13ee 0x5e40f881111a16) (w 0x80c32b877d18ce 0x86c1c18c9b041e 0xa3c1a28399042a 0xa2c0378395059a))) (q (q (w 0x123c01ec025003a 0x15c40f8406f811a 0x3fbc51182d70ace 0x94622861f007a) (w 0x198c145c9cd00de 0x36ac0f68f74851f 0x85c18a83bb077a 0xa3c34680570516)) (q (w 0x2c40674217811a 0xdcc19040b189d6 0x1a042c781f0819f 0x288c12f826305ae) (w 0x5e405880cf1fde 0x85c1cb839508ca 0x2c601e89cd051e 0x1122067c08d1b0d)))))) (q (q (q (q (q (w 0x311459c8cd50722 0x9405880cf0cc6 0x2142058c06f007a 0x3352067c03d00ae) (w 0x30ec62280cf1cfe 0x9403780b10d1e 0x2b7a058c03d00ae 0x82c3d140cf804a)) (q (w 0x1dc3c187ab1706 0xae440841799eca 0x1ebc3fe88151032 0x5e60128179042f) (w 0x2c6a145c64f18e1 0x764127821702f2 0x2c402b8043019e 0x15c1278f93004a))) (q (q (w 0xd9c57240cf83b2 0x33c147c3bd02f3 0x33e0588057004a 0x305c1de8d8915c9) (w 0xf401280cf03da 0x9414740cf8162 0x82a147c0b100ae 0x23b447a87c11d26)) (q (w 0x10aa105c8f110f2 0x3444485890f0bae 0x2c5c2ac42939226 0x1b0c0c781430732) (w 0x4102166c5850e82 0x361c3c582cd0ab6 0xf4147819d1baa 0x85c6a780cf0526)))) (q (q (q (w 0x10c0588057049e 0x15c01e8851004a 0x2864222827a842f 0x375401e816b18ce) (w 0x93c149828f033a 0x10c05880cf00ae 0x221a166c217004a 0x1f2a183c7cf01ba)) (q (w 0xc863e987831d52 0x222c4418ea90f1d 0xb321a2c32101ba 0xc1a166c2171092) (w 0xa2c1414345868a 0x220c496906b14e6 0x2cfc11983ef0642 0x1ce4520895b068a))) (q (q (w 0x82c0a985890e76 0xa4c10b81d5059a 0x37540128043049e 0x33c058828f033a) (w 0x21246a7420b80ae 0x18444734217804a 0x1bc439784f507de 0x21f43e283530652)) (q (w 0x93c4898d111216 0x33c0588dd50416 0x85c02b80250086 0xa2e308820a8507) (w 0x39644d98fb90b09 0x176c19489e30de2 0x29a41a980830fca 0x22fc41888e903c2))))) (q (q (q (q (w 0x3a4c3cc88ed11ea 0x93c0ce828b100e 0x33c0588dd5051e 0x85c02b80250086) (w 0x21c2c442cd8506 0x1bc435a89b3023a 0x1dc85983530652 0xf4166899b044e)) (q (w 0xa3c105824f033a 0x15c06780b11baa 0x42ca043c283042e 0x1bcc042832906a6) (w 0x89c1f784f50e62 0x93c01e808706a2 0x33c0588dd50416 0x85c02b80250086))) (q (q (w 0xca403d88f8810f 0xfbc27a87310de6 0x184447a42cd844e 0x3e1c47a432186a6) (w 0x275c4d987710c22 0xb3419083290de2 0x82c127819d044e 0x10c06780b11baa)) (q (w 0xa0c10b8057004a 0xc86147808703aa 0x1624428830d0e81 0xd4c30888ed08fa) (w 0x754190892d0f46 0x82c0ce803d010e 0x33c0588dd5051e 0x21e141821700ae)))) (q (q (q (w 0xb34190c6110f81 0x21c3e5821703aa 0x3754147820b049e 0x9402180cf0162) (w 0x21419042cd80ae 0x93c04382cd0f5e 0x3012043c0570416 0x15c12787fd0516)) (q (w 0x2cfa145c025010e 0x21e2166c3ef08fa 0x7543c782cd0c22 0xa0c04388830516) (w 0xa3c0ce820b042e 0x2c402180cf1baa 0x21e430a8087804a 0x945fd40cf804a))) (q (q (w 0x943c780cf00ae 0x296c0b58c1a8417 0x33c05883bd15ca 0x85e02b802510a6) (w 0x82c10b81d51835 0x15c0128853019e 0xc9c11885d2819f 0x361c41b82e70c86)) (q (w 0x99c307834110a2 0x82e16b83bb04b2 0x353c105836d1fdd 0x33c0f681d51baa) (w 0x10c02b80b1010e 0x21a067c03d004a 0x93c0ec80cf1cf2 0x92463341d980ae))))))) (q (q (q (q (q (q (w 0x15c30a84b102d6 0x33c0438025007a 0x21c0c5810e810f 0x2c402b80cf03b2) (w 0x2c40128178810f 0x21e02b8087077a 0x93c12b8f9305c1 0xef40e881e70776)) (q (w 0x21c02b803d1352 0x202c42683648163 0x33ba067c811102a 0xa1c35e887d1a22) (w 0x3548588475031e 0x42c2087c55b0286 0x33c087813d128e 0x5ec32185d30c36))) (q (q (w 0x10c73586910d1a 0x674154824f139a 0x98413180b103a2 0xe5410782e705c2) (w 0x40a40128c4500de 0x7ac0f383bb00ae 0x21c01e89a9077a 0x1dc7b58b628163)) (q (w 0x940678a8b1636 0x6741dd82a9049e 0x2c41f58e79077a 0x93c0218c4500de) (w 0x50c0e881eb004a 0x79c17082632052 0x26a41dd8057077a 0x15c49e803d010e)))) (q (q (q (w 0x21c01e89a90776 0x21441c880a480df 0x29616c862b1fde 0x93c0528f6900dd) (w 0xef40e881e70776 0x21c02b803d1352 0x18545c186ec80df 0x1dc3c780e91a4a)) (q (w 0x1b2473d40a5804a 0x2054405849b12ce 0x9405287fd0f0e 0xe6413682a9049e) (w 0x9e2052c39705ce 0xe640528d690b1a 0x7ac0f381d100de 0x26a41dd83bd033a))) (q (q (w 0x273402b803d010e 0x154a01ec0250086 0x245417e80bd0182 0x4232037c0010ace) (w 0x159c2a94087801a 0x2c6326801c814b 0xe52060c56713a9 0xb9c5c440cf96b6)) (q (w 0x4f616e8cc6821f 0x9443c8df91af5 0x5ee4ca801c82f3 0x76600680070002) (w 0x13bc86485250431 0x3f4418b82188417 0x67407c824d1dca 0x83c4028218841f))))) (q (q (q (q (w 0x3b9412680f9033a 0x127c152420f9fa2 0x3e40ce8805042f 0x3f44107852f049a) (w 0xc5c10b42199dca 0x674107852f0432 0x3f44772824d01f2 0x674370883481f3)) (q (w 0x85e18f87ba841f 0x351a10cc2851709 0x6a43c142319a66 0x6b43d742498f0e) (w 0x24ba124c249037e 0x21c17f42599c5e 0x59c4dc4087988a 0x33c04388ad007a))) (q (q (w 0x3fba043c299004a 0x21c69282d105ae 0x1ec0ea8790810f 0x21a067c8931f76) (w 0xb4403d82690436 0x59c0438e9682cf 0x372440c40878436 0x986323801c82cf)) (q (w 0x72133c64b0039 0x195c00e426d8c86 0xa0e32e801c84f3 0x72142c6370995) (w 0x191400e428b8992 0xa9617b801c851f 0x72166c6590039 0xbe400e42d985f6)))) (q (q (q (w 0xbde559801c85c3 0x7217ccb070039 0x308400e42fb9f6a 0xc5e5dc801c85ff) (w 0x7218fc93b0039 0x317400e432198c6 0xd46656801c868b 0x721b2c82b0039)) (q (w 0x30cc00e43679c16 0x108e671801c8813 0x72215cce10039 0x344c00e4449998a) (w 0x120e661801c88cb 0x72247ccbd0039 0x395c00e449b943a 0x12be646801c8957))) (q (q (w 0x72258cd850039 0x13a400e44b399b2 0x12f675c801c896f 0x72260ceb50039) (w 0x3adc00e43f187e2 0x1316503801c8987 0x72263cd650039 0x2fc00e44c998b2)) (q (w 0x132e6f0801c817f 0x72269d0930039 0x2bb400e44d599e6 0x139674c801c89bf) (w 0x72273c7b50039 0x289c00e42038406 0x13b64bc801c89d3 0x720c9c1930039)))))) (q (q (q (q (q (w 0x51c00e403b8076 0x13fe31b801c828f 0x721f2c3e50039 0x30ac00e403f807e) (w 0xcde19b801c8a03 0x72179c2f30039 0x3ac00e43098612 0x2b6056801c81d7)) (q (w 0x721b7c36f0039 0x32dc00e43e787ce 0x5960b2801c8a0b 0x721dbc3b70039) (w 0x354c00e450b9606 0x406080801c8a1b 0x72201c4030039 0x64400e44a38946))) (q (q (w 0x6467cd8792803b 0xe62289c16b10cd 0x35ca247c48f205a 0x540ec451585c6) (w 0x6660ce81988a5b 0x2054405897f0c45 0x150e5ef86308a7b 0x204a2abc47b16ad)) (q (w 0x1dda2aec7ef034a 0x157e7668e051b8e 0x41ba2b2cf451995 0x1d0c3c7457387be) (w 0x15de0ab8cb08aeb 0x22042b589871631 0x15f67bd87fd10ee 0x134c17184531c11)))) (q (q (q (w 0x163e2b887da8b1b 0x159c43e4591836e 0x16463db85910b3b 0x167e8258ccb0779) (w 0x1b841df808710a5 0xba40578a29183e 0x167c3c781bb10fa 0x16440ce88771102)) (q (w 0x2be2ba887c810f 0x21dc44081bd0372 0x6940d080ae85d3 0x1ff2057c8771102) (w 0xba443980af010e 0x31b2043c58f0b22 0x15946658df9025e 0x416443983bd06e2))) (q (q (w 0x22043a18087033a 0x4be0ce855f10ee 0x2bc439859f0ff9 0x67409787db05d2) (w 0x21f417d90bc815f 0x1f6c0cf81b70ffa 0x1edc04388771102 0x3c446fc412f815e)) (q (w 0x21f2174ce25160a 0xba443981c30aee 0x4bc05787b7010e 0x2f74172868e85d3) (w 0xba43fe81ab10fa 0x220405787b7025e 0x2be043819d10ee 0xef45a181311ae1))))) (q (q (q (q (w 0x6bc3db887d0b2a 0x22043fe832d034e 0x1e3c043819d10ee 0x4c418c412f815e) (w 0x1a3c6b88675063a 0x271c66541318036 0x4c443e42e58f6e 0x21c0ce82e50382)) (q (w 0x4bc71280af0f1e 0x6c562868e8263 0x70417242e995f2 0x389409882e910fa) (w 0x21c0ce88771102 0x4c609780af0f1e 0x431c29789831a01 0x6fc43e87b70b2e))) (q (q (w 0x4bc0988873038a 0x1e3c043819d1102 0x5e4429412f815e 0x332c60f8e83155e) (w 0x21cc2498a29138e 0x6ec0dc87b710fa 0x1e3c09787db0366 0x21dc4408087015e)) (q (w 0x55c6fd4087833a 0x4be0f18eea815f 0x6e0f28dfd0035 0x32742bc84911bfd) (w 0x2ba00dc1e50036 0x345c2ca40af839a 0x5e66438a2a8263 0x217a0ddc1e105e5)))) (q (q (q (w 0x409c4eb82e718ce 0x1b0414b86f9003e 0x3d3a0e0c323115e 0xd340c885b918ce) (w 0xc8c12781c1084a 0x22946338eb08383 0x7043d589330d0e 0x3f4127868d0c9e)) (q (w 0xb4c16190070522 0x87410a821b05aa 0x159c2b8855b0c12 0x28d479c832a8383) (w 0x110400f87d305ce 0x1d3c3a686f30e5e 0x175421884351c2a 0xe0470d84a70c6a))) (q (q (w 0x78647a83ef0646 0x253467c8d410705 0x21bc4968eaf03c2 0x10c10a821b1226) (w 0x183c30986110646 0x74475f41e18c12 0xd041c1864f084a 0x33e4127819d0d1a)) (q (w 0x182410a821b129a 0x11b20f2c3230086 0x16f42ff85d50e2a 0x1bbc38f874b1eba) (w 0xfbc00f82e7064a 0x24344738d111216 0x18d214bc3230d82 0x1bc42ea89b3164e))))))))) (q (q (q (q (q (q (q (q (w 0xb0e1a6899912f6 0xd1c195808101c5 0x193c3a084250de6 0x16e41b4868d030e) (w 0xb0c45888a7104e 0x156c140801f05ce 0x93c11385110ae2 0x2061f786090c26)) (q (w 0x3fe4071d0670849 0x6f40714281a1b2 0x2043f688b5069a 0x79412782970502) (w 0x1844309860f03c2 0xc5c19180430382 0x159c2b8855b0c12 0x4002040c21d13ee))) (q (q (w 0x81c1c28a6b150a 0x3f4633816f1a6e 0xaa416a90070732 0x184c17384b3049e) (w 0x2e47f386350c22 0x130c25e837501aa 0x360c04082e3157a 0x85410d832313ee)) (q (w 0x159c2b88609043a 0x29f44f140818ada 0x216c40280f9044e 0x328c0a188d3129a) (w 0x151430781290c26 0x2e1c21182f701aa 0xc5c10e8323157a 0x15b42b385710c12)))) (q (q (q (w 0x541e883db07a6 0x2242071c081079e 0x10920e0c8d70d0e 0xf46518a7d01f2) (w 0x10c62b864f0382 0xf3c47188c901c6 0x15c42b3808107a2 0x182434883230ab6)) (q (w 0x225a040c6090962 0x38e44687dd037a 0x22a43f181b50f7d 0x79639b858683c3) (w 0x264a10ec0890079 0x1c6446442118422 0x1faa140c00b0022 0xa5e484880f034a))) (q (q (w 0x36c41f4804515b1 0x1cc161c56b05ba 0x17d2169c00d002a 0x2341ef860708b6) (w 0xb4c02f42d585ba 0x67480582d5052e 0x3f4401280870102 0xb0c81f42d38ae2)) (q (w 0xb5403982d31016 0x940438081052e 0x342b88fd12016 0x502161c19d002a) (w 0x3a169c3f90072 0xee4172c37106ee 0x13ac169871105d3 0x3bfc1f442f389c6))))) (q (q (q (q (w 0x202c81f82f31b62 0xb7414b82c3100a 0x2040ce900b05aa 0xb567e88025010e) (w 0xbce4dd81a50eb1 0xba4179803908bd 0x21c04082d500be 0x402c14b802505ba)) (q (w 0xa5e161819d1fa2 0xb0e4dd81af002d 0x351a14bc571052d 0xc6c00742d5955e) (w 0xb761df83bd04be 0x35bc7668bdf1051 0xc5e0e1839a85d3 0x85c18b8e1d115d))) (q (q (w 0xc7681f880a862f 0x2f7c5758a1f1375 0x2fc05c84c0865b 0x423205cc42306ea) (w 0xeec1cc8d3f06aa 0x21f46a683411742 0x259428e8acb1116 0x10ac43b80870a12)) (q (w 0xdd416c84af0c9e 0x2ca43be88810172 0xd1e17185530ab6 0x221c3c78f8b012d) (w 0xda6440847b08fa 0x21c1b48a210b0d 0x10a443c80590b3a 0xc7c1b2882107d6)))) (q (q (q (w 0x10e425e83470956 0xbdc59483e90ab6 0xb8c43b82f90aa6 0x2e41ba82d90856) (w 0x2b2a02cc8810efa 0x221a17cc2e31666 0x63c30886bd1982 0x130c2e988831c12)) (q (w 0x80c44585730a8a 0x142406a864f010e 0x21dc18f82f906a2 0x29bc3fe8143095e) (w 0x5bc24180fb005a 0x141c44080b90aa6 0x310455e402d85c6 0x21f42c2856d0e82))) (q (q (w 0x1ff4255850905f2 0x21c0b7816b0906 0x220405c82e310ee 0x174c02c43478ab6) (w 0x130425b8abb005e 0x100a02cc2e31102 0xb6402c882106aa 0x16644080b906ea)) (q (w 0x16602c8143068d 0x21f422c836916ad 0xbe44c183e910f2 0x1014015850906a2) (w 0xfac24184ab07fe 0x154c016843902de 0x10ac05c805909a6 0x220443b808706ea)))))) (q (q (q (q (q (w 0x1dfc61a402d85c6 0x145202cc16b0ffa 0x21e40168059093a 0xb60168e432046) (w 0x20a202cc4cd0ead 0x375c47343479486 0xd96044824e86a3 0x27521b4c5691b65)) (q (w 0x1d0a1c0c9d30ad2 0x26ea1c1c9cd0182 0x27b4337439b8e32 0x100e4c3847287f3) (w 0x100a211c5991475 0x8b44e84403939a 0x3cf221ac9cd07a2 0x10d42398547087e))) (q (q (w 0x45c017811107a2 0x117e4e680630176 0x60a23ec22d130d 0x4841de44918ae2) (w 0x58457080008927 0xf8c80584930922 0x18c05d845f0222 0xf4423e43e3833a)) (q (w 0xb4c5544491939a 0x136c27082d38282 0x27341694493939a 0xb4c29c809285a7) (w 0x9c0ce849307d2 0xf4405d81170222 0x98c17742d3939a 0xb4c06581230012)))) (q (q (q (w 0x3a04148849307d2 0x25404d8547087e 0x6741f1849108e6 0x9c002811107a2) (w 0x184405d8117005e 0x2564e680630c32 0x4131c28f0d1d 0x11cc169c5470523)) (q (w 0xbc1e8847d05df 0x273403180bb022e 0x11f6147800087c7 0x1df42a4801d0125) (w 0xad417e80008127 0x15542b881f5007a 0x1854308846f0126 0x2ec08b802f05de))) (q (q (w 0x24e1f1806308be 0x1d042888eaf0451 0x15f42c38a19065e 0xa3c347855b0a92) (w 0x94421684e90002 0xfa4169847308ea 0x18540218a8b07a2 0x184430c824f127e)) (q (w 0x1a2a0fac9cd045a 0x11cc22e845b08fa 0x2b820fac1f5087e 0x7d60fa8001007a) (w 0x290436e807f0a79 0x4173832b0dde 0x204c4088e75044e 0xf8c04981f50ffa))))) (q (q (q (q (w 0x1854308824f012a 0xbc06a845f0c32 0x1fe03180bb022e 0x1c42049c9fb09e5) (w 0xb8c03f40958586 0x1e545c180b280ff 0x93c58d80770106 0x13e1c3804f0c32)) (q (w 0xf4425d89d11d29 0x2ce27e84f9139a 0x44c0e989ab08e1 0x7d64e680bb07a2) (w 0x1eec439843b1179 0x24fc17690010d0e 0x1cc476a819d0e02 0x153485e828515ee))) (q (q (w 0x136c34284f30a8e 0x93c3088e950a12 0xbc079861908e6 0x354059804303ea) (w 0x1fc05d84b507a2 0x2ce03189cd086a 0x23320fac313064d 0x94603f80bb01e6)) (q (w 0x4062142c0bb1199 0x41c021902721ae 0x2cc06a8251050a 0x946169807f00c6) (w 0x19e46ea8a190525 0x11cc6348947085a 0xa3c021802f01e6 0x9441cb82e309ce)))) (q (q (q (w 0x1fc2aa80b301aa 0x185430c824f0c22 0x273403183d105a6 0xd3c1148740805f) (w 0x28644fc85111d5e 0x8a602185550ab6 0x1b044878301115d 0x19f4114887d1a22)) (q (w 0x49c173828f127e 0x2ce40e881cf0252 0x2cc05d80d50226 0x93c308807f032e) (w 0x18c16986150c32 0xbe171802f000a 0x409c0f7844b1d45 0x35401782e30086))) (q (q (w 0xbe16980630166 0x2ce000891505f9 0x5ac2a480630176 0xbe017807f0177) (w 0x65a089c5490165 0x1fc017819d0176 0x412465c800e805f 0x57c2ac407f939a)) (q (w 0x60205dc02f088a 0x2594033815f82be 0x77408b80110246 0x27340128005021a) (w 0x4340958b4080cf 0xb9208bc025000a 0x77408b814100ca 0x19c0128005021a))))))) (q (q (q (q (q (q (w 0x322469a4065939a 0x19e0ee83b9057e 0x19c0078d2f0259 0x48405d81dd0772) (w 0x1408680650196 0xee2032c9cd004a 0x7741bb8d2f025a 0xafc1728b4080cf)) (q (w 0x27340028025048a 0x16c05d80671a6a 0x94002810d00ca 0x1964e682c880b7) (w 0x2ec033807f00b5 0x16e0128005021a 0x364a033c3770ec1 0xfa203fc9cd0a3a))) (q (q (w 0x27344c140bb939a 0x4864e689c0822f 0x2742091c9cd12c9 0x2734565412b939a) (w 0x5064e68af6825b 0x4a114c9cd1685 0x27340074013939a 0x264e68008801f)) (q (w 0x31d2122c9cd0a39 0x27341904251939a 0xb0e4e68946850b 0x15fa164c9cd0689) (w 0x273429842d3939a 0xbb64e68c6885cb 0x119208ac9cd0229 0x273453f42ef939a)))) (q (q (q (w 0xd164e68d3e8643 0x127a1dcc9cd1a79 0x273422a43e3939a 0x10d64e68abc87d3) (w 0x3bb2225c9cd0981 0x27347474455939a 0x117e4e68cfe88bb 0x3e2a232c9cd156d)) (q (w 0x273426a446f939a 0x11f64e689c288e3 0x36c2248c9cd1939 0x27348214493939a) (w 0x129e4e690bc893f 0x13b2156c9cd0559 0x27343a144bb939a 0x130e4e690068983))) (q (q (w 0xfa0a3c9cd028d 0x273457d403f939a 0xdae4e6836a89ab 0xa6a19bc9cd066d) (w 0x273414f429b939a 0xf9e4e683e6853f 0x8a0b2c9cd02c9 0x27347814023939a)) (q (w 0xd864e6836089b7 0x143223fc9cd08fd 0x273453c44e1939a 0x12064e6848089cf) (w 0x82a1c9c9cd0725 0x2734251420b939a 0x4be4e6812e8947 0x2ba00dc9cd0035))))) (q (q (q (q (w 0x273409840af939a 0x6ee4e681ba8263 0x2e216ec9cd05b9 0x273417c40b9939a) (w 0x123606e848c85f3 0x2275c21d204d 0x193c1304315862a 0xc54370827e84c3)) (q (w 0xc5412f83be862b 0x13ac7e2425f877a 0x395218ac61911ce 0x193c435891319d6) (w 0xb8c257820305ce 0xb2c3e280d90002 0x242c3bf831503ce 0x97c309890f0c2e))) (q (q (w 0x9443e84eb1016 0xb5212fd027007a 0x28e0ee80a31972 0x286c0eec9031a8d) (w 0xb561bd8de31ca2 0x161c18ac55b013d 0x88c19286f11366 0xe547f182e7054e)) (q (w 0x37ac30982730c32 0x1ff416583bb0682 0x86610c880b004a 0x37ac0f882731951) (w 0x86610c83bb077e 0x184c10c82bf03b9 0x7763ff82d51ca2 0x86646180e91ea5)))) (q (q (q (w 0x88e5e4802f1c71 0x60a16ac0851005 0x3d4a0adc2d302b6 0x60e6d481cf17e6) (w 0x1ef41a5813d114d 0x1ec40187950306 0x1d343978341010a 0xf2c42c82270b7e)) (q (w 0x4f630788d1078a 0xc9409e8611117d 0x1d3c379800105ce 0x184c42c82270b7e) (w 0xf2c1e2860f11a2 0xf2c1e28a74827b 0x1bcc52a86c88307 0x89c5cf874f0d5e))) (q (q (w 0x236415983cb078a 0x2bd419244eb827a 0x17f4173862104f2 0x1bcc3ad86c90002) (w 0x1d3c3a388e10d5e 0xacc113818309d6 0xc9646a813d11b2 0x6740e78bcf0f79)) (q (w 0x66c0cb879501aa 0x5ac09e88d900f6 0x22fc00082e705aa 0x229c19288d10c2a) (w 0x11942cb42d590b2 0x11d43ca81ed093e 0x2504236807b118e 0xf1c1e280851006)))))) (q (q (q (q (q (w 0x2cec46343258786 0x11c42ad85670a12 0x234401d856b0ada 0x2ad41e383c50306) (w 0x4f446c83250e3a 0x25f4284850a8077 0x80c32780d511c2 0xb9c17184af0656)) (q (w 0x60c3a786f30002 0x1854468877d044e 0xf1401e803b117e 0x216409e88d90796) (w 0x231a01dc41305aa 0x144440187bd04ba 0x13c410c840b0a12 0x60e46183c9078a))) (q (q (w 0x60a10cc6190075 0x60e4708b9f13fe 0x3b3c285840d05e9 0xf0c00082f905c6) (w 0x97601d80890646 0xb563be8279095d 0x1c7455a8b9f11c2 0xf1412e88c71282)) (q (w 0x236446883cb078e 0x104c10c88bf027a 0x6f43c081e484bb 0x231c3f0894108f6) (w 0xf142ad85670ae2 0x27c0c141e5878e 0xf1402b88a703ca 0xec09e88d90796)))) (q (q (q (w 0x97410c88bf11a2 0xee01d86170826 0x21d41cf82a50001 0x388201dc8d50076) (w 0xab42564057838e 0x130409081790b2e 0xa9a090c57b15f2 0x194124413d8582)) (q (w 0x1eba0bcca3b1dca 0x138c6e8406980d2 0x69c40041838a06 0x71e12487bb0f26) (w 0x7964028f5f0f7d 0x4b210cc0150501 0x1aa40fa4249965e 0x81c02e832083eb))) (q (q (w 0x2c4428380bd080e 0x285c00082e30896 0x9760e8898e80bb 0x156c2b38187121d) (w 0x41528f708503 0x5f6188817c855b 0x77c7eb82650275 0x1e9a063c0c70a4a)) (q (w 0x6940d0890f0982 0x4ee3f888151b72 0x243c1a981ab1a99 0x14242938465126e) (w 0x15a448741a18ab6 0x99640a813b0356 0x3dc217ac9510cd9 0x3c421a43258a5a))))) (q (q (q (q (w 0xf0e29a8490873f 0xd821e2c2270919 0xd860ef81310786 0xb341f1812b0959) (w 0x3b9c2cc8af11cde 0x4ae0f5853706f6 0xa0f5c03b04e1 0xec35140038076)) (q (w 0xb3601d856084e3 0x1c2a1e1c03b07b1 0xec38743c78076 0xf2e01d86ca8793) (w 0x31ea1ecc03b0d35 0xec72c44138076 0x29e01d80a6886b 0x3ee2238c03b1e41))) (q (q (w 0xec054449f8076 0xc3e01d830e8153 0x1cfa01dc03b00a5 0x36b424e4053864a) (w 0x116c600405380a6 0x1e9c0f3843d09a6 0x12ac46d812300f2 0x141c0158acd11e2)) (q (w 0xa0c6e8402b85c6 0x16142ad82850d1e 0x142417188db0b02 0x243a21ec0530956) (w 0x1aec39b843d05f2 0x236c01587cf18be 0x14c2558025110e 0x12ac46d82f88057)))) (q (q (q (w 0x2d7c49b443d80a6 0x16142ad82850d1e 0x256c39b843d121e 0x63c3e786bd0d76) (w 0x142401580d501f6 0x236c3f884ab0276 0x50c0298025110e 0x2052015c1610316)) (q (w 0x99a015c02b02d6 0x4ee3278741061a 0x9941a981a10b0a 0x1f3c40a890f126e) (w 0x156c1f4846500fe 0x142406a80fb020e 0x156422585531652 0x1c01582e30956))) (q (q (w 0x236c012888700a6 0xc3c028818e8057 0x1d0438086c30d6e 0x221c3e7858514d6) (w 0x42c07d855b00fe 0x112c2a98b2901aa 0xb8c46d88471236 0x62c2558509064a)) (q (w 0x5dc2c240538362 0x1aec35987370236 0x3644a58c5f0d7a 0xcfa03fc1b10696) (w 0x24720d0c2a50216 0x93c16082c70856 0x11647cf80990efa 0x15b42c683210f4e)))))))) (q (q (q (q (q (q (w 0x141c478840700f2 0xe1407d8123159a 0x5843f8807f0f9e 0x236c0c580530286) (w 0x1424487802b1172 0x2aec0d088870956 0x144c40a405385c6 0x128439f405380a6)) (q (w 0x93a03fc053064a 0x20540428099891e 0x156422288f100fe 0x236c0298dad0e7e) (w 0x294029c32505c6 0x29ac0fa407f85c6 0x42c35e8523110e 0x36b40c784ab076e))) (q (q (w 0x22e40d1807f0286 0x14c1b487f10056 0x292015c0d505c6 0xac40a810702c6) (w 0x142a015c05305c6 0x236c029802b05f2 0x14e0c5805e8057 0xc7202dc00d00b5)) (q (w 0x94570405380a6 0x1fe060836a80bf 0x35220b1c9890ee9 0x945cb41a18112) (w 0x264c200824c8347 0x1e747a6880a84cb 0x3a44f48b9884cf 0xa4c6e28a18858f)))) (q (q (q (w 0x13a475382f99a9e 0x137468e8d1b0852 0x10c2aa85710ab2 0x34741618472861b) (w 0x2b542138678863b 0x61c23a834f08e6 0x3a440c43258b0e 0x13dc33c89f90a22)) (q (w 0x10c1f58d1b09e2 0x1e1c5ea8810867f 0x13c5cc434f902a 0x19e41a780e9065e) (w 0x11cc176857d085a 0x1bcc3948a41067e 0x1d0439b873b0d86 0x99c00f828f064a))) (q (q (w 0x13fc1718043063a 0x184430c824f000a 0x18542aa855b096a 0xbc56d80630022) (w 0x402a027c4450ab2 0x2b6c2aa804f0ae2 0x159c2228559005e 0x361a027c4450aaa)) (q (w 0xa3c51a8a37149e 0x7ce02181f3003e 0xc340f981e705f1 0x103c0218559045a) (w 0x15542b8856705ee 0x674753805283e7 0x159c2b884e903e6 0x100c2078d1b0852))))) (q (q (q (q (w 0xbc116831d15b6 0xbdc2ac85550c2a 0x44002804f0c22 0x93c0318445001a) (w 0x44c259404f8c32 0x13c0b78063001a 0x1ce2027c6150efa 0xb8c2a9411383ea)) (q (w 0xbb605680b883e7 0x3db217cc1d308fd 0x1f3a186c0ff0982 0x6c40d4890f08aa) (w 0x205446d836307e6 0x139c1cc431d9172 0x16120aac1551782 0x1ca44d984f31be6))) (q (q (w 0xda192c6f90dfe 0x8c201bc41d0116 0x6744a68cb900ce 0x1ffa033c581170a) (w 0x432045c88d0362 0x8c650b8b870a4a 0x8240588391153d 0x816466820507a2)) (q (w 0x426a197c381153d 0xed219fc9d50ae2 0xafc4c9434f93b6 0x34cc05142c18582) (w 0xefc16582c1199e 0xc0a051c19d155e 0x1ffa160c0fb0072 0x95418c4363a012)))) (q (q (q (w 0xda681f819d0ae2 0x8d20ddc1610375 0x67450f8e2317be 0x37aa11ac369036e) (w 0x40fc1de8b852092 0x8d40d58581033a 0x6244de87dc86d3 0xda45ef8495032e)) (q (w 0x7e411a81b7033a 0x2dc3e241898b02 0x8d66b7854283f3 0x2f7c1c38d5f032d) (w 0x6240ce832c86d3 0x287c10480b8865b 0x6745ef8025033a 0x2a8c54f8f548413))) (q (q (w 0x33a4102816b1536 0xcb40ce820917be 0x3b2a102c19d15d6 0x69c3cb4209833a) (w 0x15a4038432d900a 0x4144038c31b1ae2 0x69c1df83bd058a 0x6240fc819d0dc2)) (q (w 0x69e102820908ce 0xef416280711a8d 0x119c0d386e1077e 0x97c102819d0412) (w 0x6741df40718312 0x2c00a8230834f 0x602104c02500ca 0x26ea0c0c06105ba)))))) (q (q (q (q (w 0x9fc7ee81811bde 0x1412118c2d105ae 0x9fc118800504f6 0x409c16882d70412) (w 0x6240ce81a70412 0x2cba0d3c071040a 0x2014290812d1b3a 0x16547cc8d9c8413)) (q (w 0x1f8c23e42098412 0x8140298209033e 0x69c0c481f9033a 0x9ee2908f988463) (w 0x1f8c11882490b29 0x9ec0ce8209033e 0x6240fc81a700a6 0x6c692419f840a))) (q (q (w 0x119c0c481f9065a 0x1c4127819f170a 0x1494252401b840a 0x1664251859480e3) (w 0x96c0cfc5250313 0x82c0ce801b00e2 0x69e0ce801b0a4a 0x7e665c90490441)) (q (w 0x6a102cd2f0035 0x4541ca4209a03e 0x2dd2105c2d10986 0x5740c0422181f6) (w 0xdc406582210426 0x8140ce81f90416 0x57600d820905a2 0x56400982f10045)))) (q (q (w 0xb44102801b02ba 0x1140ad40238412 0x57a0acc0cb02e2 0x8840ac821300c2) (w 0x2e2030c3710196 0x8c0308e47004a 0x8140ce801b03f2 0x9fa011c20905a2)) (w 0x1866068d47034a 0xff4078823d090d 0x32e171831f0a16 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178),(1,1805962143481282566),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,118210453241889),(14,16711958683),(15,1458263),(17,968380033294016545),(18,1581239),(20,12550856858),(21,131955825270896),(22,14429896758),(23,14161666199),(24,842258352268427370),(26,8265006138415116664865),(27,1188994835135143942),(29,155185875094005305429377127042839549837335),(30,14362878139),(31,1040456322922045590),(33,14362787926),(35,524949448326766583789735116945),(37,1121499123834839191),(38,941344690761965702),(39,1695883),(41,1008893188419813409),(42,9150666050926625734753),(43,824246153520562329),(44,103366958025213128301256783),(45,869281600038428811),(46,15503909014),(47,869296994677686418),(48,67706487500997274711064609),(49,1695927),(50,1013428126678753425),(51,72844901786648922114760737),(52,871584749322576817869876887582),(55,15101018294),(56,1013428124397052057),(58,9150422813657874776121),(63,123708749635737),(64,16174653495),(67,12214255649),(68,118210050777247),(69,7084387480703087362081),(70,16712081601),(71,279805884528870633537433624608),(72,11437274089914821189654),(73,240186967199498103152007438358),(74,67705675727151245697269793),(76,873801142382936110),(79,2040028),(80,708186330525489717430808944659),(81,67706967129848492147351585),(82,15101214874),(83,56831271426894235268499945912483307554),(84,34456525915544701768908806),(86,124259243876499),(87,123708078547101),(88,15168323762),(89,120958762795154),(90,954879131560116373),(91,123709487775768),(92,124259243868342),(93,116561924391106),(95,15167873171),(96,1843395),(99,68010010214469245141696659),(100,14362001441),(101,571993588077078629266832457881),(103,7600927855361804156975),(104,4543789635498434097596882393235481),(107,115460466229386),(111,67707963330589666195898401),(112,9150449851754554531870),(113,8265006138415385100321),(114,9150449853955188408377),(115,544749839051600474697813344396),(117,837743755846754393),(118,15237960912789815353375),(119,1035928528602734689),(124,105563720744993),(126,1008911880117420065),(127,1008923976758403161),(128,8523418197380484743327),(129,9150666030035837517881),(135,1950157048633409558),(136,963870386419859607),(137,194067560849430),(138,98968060395688),(139,119311240405195),(143,130869466852459754039705608),(144,1013416579524960409),(145,977399330331181209),(149,9187559536326004449433),(150,1013429227600052418),(151,1013428676434567313),(152,8302007724501284159645),(153,299615645461932312132623532057),(154,15827851404130195791904),(155,41210936217157393979016444960349552672),(157,13024347136285880016918),(158,788225053955506321),(160,1013430876666159264),(163,1013430876934627522),(167,36574175471427282517827601),(168,824246153520504977),(169,1080987069696835665),(170,869297543158423709),(177,7084391982655930638369),(178,1040449723637686422),(179,9150296712870456139806),(182,7305743912039919829127),(185,995394484165582994),(186,41210936217151951820151936521968410656),(188,64986921005764917521293345),(189,873801144060690566),(190,2373319253934111589751169952874530),(193,74961665952865759953879190),(194,66495384587222947348234278),(195,12987052816778924843040),(196,1013428677844156576),(200,9150449851753615007760),(201,16174768309),(204,10671538209),(207,1013428126678778009),(208,64986588923848540422348935),(209,74960558977053760920043654),(211,1013428126611652641),(221,106115422724241),(224,1597626),(227,864778000075456545),(228,1035946125621125267),(236,13020651667),(238,75263897281646633958195230),(240,878307490923741217),(242,878307491057958945),(244,58034195383254618657267743),(245,264949393471234821048244518918),(247,2039994),(249,14765711514),(250,231450956193814),(255,67706967156870089911959585),(256,194621209395299),(257,16711958738),(259,873796743799586950),(262,14905419600110310195234),(263,67706303038051334840655903),(264,1008905832937685025),(267,1008911879848075288),(268,1008913531800895521),(270,106115422871711),(271,864778550032515136),(273,127008090284239),(274,16107610291),(276,1013429226861772953),(277,10846928735012546469894),(278,1745107),(279,411078048925822023393198867443441444667426),(281,8855473096552094556231),(282,67707778719034290981707872),(283,8855365002463449587776),(284,824254950284402785),(285,127005874454574),(286,14832697538),(287,8855274878243026100282),(288,1035927981531660455),(289,1008911879848984609),(290,1121515618656944322),(291,1035927981531652230),(293,846820506821127387566534443087),(294,864778000343892001),(295,1425454),(296,1121517267186155714),(297,96768433111086),(298,1802421),(300,1117024664419123305),(302,106113543643271),(303,123158255755360),(304,15168323701),(305,14765678771),(306,8892195421527541555231),(307,1008901984646987872),(308,12483428368),(310,16443531443),(312,1823976541990764550),(316,2040053),(318,2040013),(320,106394327558604793578184736),(321,2007253),(322,136903762043074),(323,29319845686869884500394006),(325,1728659),(326,102816619421831),(327,16443400371),(328,1802451),(329,5030631862445970836595770831593519),(330,123708816744587),(331,1085490670330953761),(333,1013416581336924317),(334,12987503189936136970272),(335,9187491965286881665169),(336,12483526684),(337,12550840499),(338,12550856883),(342,16107626608),(346,1966261),(348,36574175471421784959868953),(349,14765670539),(350,864770300876505137),(352,65289927174381174294454407),(353,121510599205058),(355,26297162157928485549760538),(356,136905372623048),(358,3689767695691845009436),(359,837756952134205456),(361,121509458231453),(362,16711991511),(364,12550824083),(365,869295894763405457),(367,279803768576604373966018437152),(368,12282388627),(369,1761491),(370,1121515617918664857),(372,64986847074673984699244608),(373,7626800098753644282063944331755574),(374,124259243835539),(375,112163609395354),(377,67705601940171652054917151),(378,1400686012351053880),(379,14430060698),(380,1085491218274836633),(381,1843413),(382,837769598330101906),(383,15168364757),(384,279794095989347741577211330592),(385,7969808679346279465096),(387,8855256894083166822423),(388,16711876777),(390,64684689523832513557774425),(391,29233222134314316329594321042099601097795785900042),(393,51),(394,2039901),(395,1008911880117485601),(396,1116998822540869784),(398,1080969474289303585),(400,115462278545602),(402,97021979058146242017361942),(407,123708145877150),(408,54408192786752015330115617),(409,7600923336368410181665),(410,113262248255635),(411,136903694647468),(412,102815008759953),(413,7158178958401818673286),(415,13087752350),(418,58640023505268317957251218),(419,58034195383254618657792033),(423,36574286084320138245832736),(424,8265105228602035347534),(426,14429806731),(428,8486475169637500305608),(431,8597218685024632193230),(432,1013423728632242329),(433,6862900449929494741025),(434,118210050646062),(435,213),(436,8265109721756839698528),(438,1532085),(439,1745053),(442,15168364722),(446,71636418373601597629653014),(449,15100747921),(450,118210990121095),(452,1523813),(457,75263934296742419026411665),(461,67706930159792552986853409),(462,4543710409148386094868209466605594),(463,8154429269961918849171),(468,247606446115881701997610811420),(471,7627097171416228316218063256559649),(476,869293696008708231),(481,1805998431794724936),(482,93696215596118192817561625),(483,1824012830304206920),(484,1837523629186318408),(485,1769969634775760968),(491,7932964726946336424000),(492,1769933346462318598),(496,9003096596440562221194),(497,1013426478418247825),(498,136903627317383),(499,9187473961886441554104),(504,15168135349),(506,12027736546106405347334),(507,827042477460455760500823244872),(508,1544801199621603384),(516,14765236371),(517,12618117929805699014681),(518,8486475169637500330190),(520,1035945575865442438),(521,15089702383366206349318),(523,12550856782),(524,1013410532143898771),(525,7674629255016312029320),(529,65289668969503738597408801),(530,36574286124867380379582496),(538,15089589791726120427526),(541,849263441162063704976221536281),(544,12618009843414642122777),(547,113263389532298),(548,136904365793461),(549,14429667478),(551,269902968788146322503121567778),(555,87421711753366),(558,98967590625448),(559,1013429227600077003),(560,871584749544235018415329902624),(561,9150296712871999447073),(562,1013431426757615810),(563,711654513233231905),(565,289712427268365146958739079202),(567,1085466478256726161),(568,1823983689890258962),(574,123709890822338),(576,1121528813467484320),(577,8338770594511855861814),(578,103367622153040725921095702),(579,8117513250619136376978),(581,120960105144491),(582,11437526309087280939033),(584,1013431425616593053),(585,1085484072456175761),(587,1117026864114180248),(589,16711958706),(590,118210050605195),(591,15052993577442286829597),(592,118210050646155),(594,123709554950301),(595,8302025741648572702865),(597,14497276039),(599,16376414423),(600,2040044),(601,1017928976990388370),(603,15638126746),(604,1522279351851835410),(605,1013430875458117777),(606,14430118089),(607,118211795427475),(608,123708078497937),(610,16711876792),(611,118208171524235),(612,15168102547),(613,14765695182),(617,14765711562),(618,8892344074404938547394),(621,8302025743848804311234),(623,127243907094936548807204902),(624,123709085573314),(626,13087752374),(627,106114885968032),(628,16712007896),(639,115),(640,136904366006482),(645,14497276054),(647,15054083459546891345990),(650,118211325673610),(671,1117015867454570648),(677,1695790),(680,1013425378637856907),(683,34155733468823776722993184),(686,711654510145839137),(697,1117015867454496920),(699,15100797085),(709,14094147738),(722,126456320942227),(732,12886425664),(739,8486430102296889712670),(744,131956832059439),(764,968389930576674995),(851,15089887040847405711394),(852,3449143),(853,3023169),(854,3514655),(855,3547439),(856,3318025),(857,3449113),(858,3514649),(861,3383583),(864,9150593972441799458873),(865,3547423),(868,11142297321521979711530),(885,2892087),(889,3547447),(890,113256811585567),(896,3547457),(904,711649014735487006),(909,34156139369251542462447686),(911,3481935),(915,12986944724889504055321),(916,3383639),(917,3449175),(919,3514711),(921,1008923974476578905),(926,279807093454708262015361998880),(927,1080944184179867760),(933,3481959),(939,12618036865563303231567),(940,702641815480746012),(947,1116972981198831736),(948,1801504180029521972),(951,80273610948714),(958,1884387),(959,1859759),(960,3383631),(975,111611974221965),(1018,9150404801458388541468),(1021,1121528809910419486),(1044,864771402066083904),(1053,8265010638716746334254),(1056,968389380350853254),(1058,11806208973589243494429),(1064,102816284000428),(1072,111611974123661),(1074,116009685147786),(1075,118208171556999),(1085,11142342363015744405542),(1098,8265105217604838694970),(1101,12953518113),(1141,113643491678320666228826199),(1153,16712073397),(1168,13825958035),(1173,120959836577951),(1191,9150621011627119288416),(1193,871584749913088801011032358944),(1194,8486466157489234174016),(1197,3449209),(1198,299615645461891771489036132384),(1199,11806425149669892284448),(1200,9150593986187708997784),(1203,3383599),(1207,36574286124865180886564896),(1208,13557522589),(1209,13872496542763753201752),(1218,87421711761553),(1223,87971601784967),(1225,1008911880251637793),(1227,123705729663121),(1228,11437526296992653131814),(1238,118208238706841),(1239,65289410679054060817121415),(1240,66495384582719346110054425),(1241,3514721),(1242,279803768724178326555694850080),(1246,6862904954082770862138),(1252,13893214362),(1258,1802435),(1259,3383607),(1260,36574286156372784414244886),(1264,1544765462205054998),(1265,16926990787607296603275286),(1269,26599578080260235488083990),(1276,9150593984536427307062),(1278,102815075917963),(1281,87971601784979),(1282,842261101920067731),(1284,12550750347),(1288,12550660246),(1291,14430003350),(1292,61056435924611024069853206),(1295,118208238706835),(1303,8486340029205837258813),(1306,116560246309013),(1308,8486340030308973068315),(1309,1008911880251703329),(1312,3481969),(1315,11806208971939372072977),(1318,968376734893449369),(1320,1035929631336022183),(1323,65289669010057027776749704),(1326,12550668447),(1327,36572404367797585294180384),(1331,1008893738108371040),(1335,120960373448863),(1337,13872496542762075086873),(1342,1116999922856960055),(1347,19647258430258388293386262),(1350,1008893187614048303),(1351,958557),(1357,102816283967647),(1368,279805582297415733729370046486),(1373,118211594215559),(1375,936862535503896711),(1377,927847086018789423),(1379,1103501219409182857),(1382,968389382498336903),(1387,7674750846158937096327),(1389,10671538315),(1393,14765629643),(1397,10738720907),(1401,9150598488137598763160),(1404,123709823721632),(1406,123705729695889),(1407,12987016787981636993041),(1413,12986944727638752886809),(1414,1999073),(1416,118211594494102),(1418,19647110851799450076315670),(1420,819734300642893855),(1424,26599578134303431016529942),(1428,14094540954),(1439,29319698144468883111936022),(1443,29319698112917294823981078),(1447,87421443293329),(1448,10738720925),(1449,10671595665),(1452,26599578080273431238426646),(1454,16926990841650492131721238),(1465,614086269569752754112901161119),(1467,134156593627341),(1468,1745050),(1469,10671570977),(1474,1008893188151312417),(1484,10551929453568162258970),(1488,1116998272919207993),(1489,9150593984536695742522),(1496,36574286156395326617550880),(1499,11437373169657520209951),(1501,100616052662425),(1502,74961702814824861019668632),(1503,36573843362462369485094944),(1505,98417029406867),(1507,100949475365906288218857546),(1509,1950089428668399638),(1511,279794095952431733781381193750),(1515,12618009843415447429145),(1516,87971601817739),(1517,1085491220019650705),(1524,14765211731),(1527,111229477430235300407083097),(1531,1855604000876593208),(1532,1544855626588028984),(1534,100616052662407),(1535,69822624248208381566926986),(1539,34155991687204313848217632),(1545,7933045809333962793113),(1546,11806353092076122865689),(1556,130305953980587),(1558,1121523865061171353),(1559,4464548965583463874585),(1563,120960373383315),(1571,12550815901),(1573,40712009168841759737809056922753704074),(1578,7674534665130150518817),(1584,15906521293),(1586,6715326495144419672203),(1587,12550750367),(1589,869297543158374545),(1591,1013430876330262673),(1596,569517707961641409315949715604),(1598,13577312604388730609711),(1599,1117022464725639347),(1603,14765662413),(1607,34156139369260888915304480),(1610,12987052816778589241376),(1616,122105197422654854925770786),(1617,115462278439071),(1620,12550750365),(1628,106115020071065),(1629,106114483224721),(1638,222109201236019),(1643,873796744135131270),(1645,8486470663288824971398),(1650,11806208973588706598929),(1653,1697887849535651862),(1659,15101198496),(1664,13557293213),(1666,34155991687204313848086545),(1667,963870386017198219),(1670,100615985504401),(1672,8486511180284925698087),(1679,927843788424085562),(1680,1080943082922958895),(1682,113260302041135),(1684,13577312602188029632529),(1686,12617969311018801094687),(1687,106114214731921),(1688,7600896314770914394139),(1691,927847086958313519),(1703,963870386419859479),(1706,65289410570967669760229511),(1718,131957301805227),(1721,115462546604170),(1724,702645114417717281),(1727,102264245706799),(1728,69521167673662056447795350),(1729,1974499),(1731,16376529068),(1733,7933045804385623687303),(1734,7932816108158230544408),(1737,65289927304997658451706002),(1739,788223404620783751),(1741,12987016787981905813536),(1743,13577348635934797389872),(1749,8855504605810728960144),(1751,12483543070),(1759,10671448097),(1762,1117015863091470423),(1768,74961665925842512922214550),(1770,1117015867252736089),(1774,100616052662419),(1782,1974318),(1784,7158178969947227742342),(1786,8855364996965891448886),(1793,12987016787981637378080),(1794,87421443252359),(1795,1008925627905581208),(1796,120960373604556),(1799,837756402579759239),(1800,837753101695328313),(1805,1117005966950203439),(1809,12953313437),(1812,58639691477383589835980938),(1815,1117019159009247337),(1818,6715326496793754263686),(1821,1933537),(1824,16175038637),(1833,9150548930945954291766),(1834,13872496542763753201720),(1851,927828387811278865),(1852,127004197388335),(1860,995411530085949638),(1861,810742502202212376),(1862,98967590600810),(1865,8486430115490425069607),(1867,13825949774),(1873,16644522104),(1878,86871083139119),(1879,9150620988537844391975),(1888,11806425149670160719904),(1889,87421510426759),(1890,864770298594459679),(1894,87421711687819),(1895,65289927304997659861041304),(1905,1008911880251326497),(1906,864778000343957537),(1918,14362820694),(1924,10671595553),(1935,7674714826158548066440),(1937,34155991682700714220716049),(1942,100615985504289),(1955,11806461178467179749408),(1962,7932973748439779303562),(1963,26296202859679909463449626),(1964,113261375471647),(1969,16173883423),(1976,16107651184),(1977,26296534923593984359268377),(1981,927841589400092719),(1985,7158178974346951868550),(1996,1013428676904624273),(1998,106692167985821077882535953),(2000,15436562534),(2004,111225344855148633803726895),(2005,7600923336367873310753),(2014,8486466127797655748697),(2015,927843781712404511),(2017,113262181335071),(2019,11843201539279130247199),(2020,7674768860558251925640),(2024,1008911880251736097),(2027,65289927079803932852248712),(2029,1932165742687092768),(2032,7674566196924947456136),(2033,8855364983771751915550),(2038,113643491624268673533354039),(2040,7158160953350030549130),(2042,1933469),(2046,1396214294466838550),(2053,1008893188419747873),(2056,86868532781103),(2059,783720353943920781),(2060,12483493912),(2065,12483739702),(2067,15033909344),(2069,10551974491763392094230),(2073,9187577550176100221080),(2077,8855473083357954695207),(2084,106114483200145),(2091,4665330579186002438049520207462432),(2094,927847080649941023),(2108,8117436673482283974801),(2114,34155991763778151293124625),(2115,79171951386655),(2124,113262785183791),(2134,68009678276660909224493103),(2141,7084369463005371957271),(2145,123709554925713),(2146,1892398),(2148,14497112150),(2149,616567892931419408538531381442),(2151,1099010814995218638),(2153,107212048482320),(2154,2398324453952576544793),(2156,9150512907648506642489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6741bb8cbb00c1 0x56601181a70036 0x5660ac819d05b5 0x1820adc55d1219) (w 0x69c00d81591a5e 0xdc444d40238046 0x7fc011c01b0046 0x3552030c01b034e)) (q (w 0x19b20acc52901f6 0x2520aec95b0a12 0x99a04ac009001e 0x8c805861300ce) (w 0x8c5464067834e 0x1840ce883b034e 0x36ac7fa4061834e 0x6741de83bf06ee))) (q (q (w 0x402c03080a300ce 0x26b400d81a70046 0x66200dc19d0036 0x6cc3ef4023820e) (w 0x295a030cd790f26 0x1ac05d800907fe 0x264a004c00b00da 0x6c0ce8c550b32)) (q (w 0x2b5c24840678046 0x19c51d81c70b36 0x8c005801b033a 0x6c0ce842280cf) (w 0x5fc0ac406b8046 0x1b6005859b0922 0x4fc09c80cd0011 0x1b44c980390582)))) (q (q (q (w 0x674033806b01f6 0x3f42004c0230036 0x6c0ce80090b32 0x22c44b40098046) (w 0x264c01c8fc880cf 0x67429281231fa2 0x24011800b0036 0x3b9403281c68013)) (q (w 0x6c0048a3b00d7 0x1652004c0230016 0x264c12685250922 0x2c00d819d038e) (w 0x1b6004842f0046 0xe451d80651dc9 0x8c005801b00da 0x2c00d806a80db))) (q (q (w 0x674038808b8046 0x1c40b9859480e3 0x3ec29283030272 0x1b4003819d0116) (w 0xe1464380ba80e3 0x1b407d8139019a 0x240058fd11476 0x8c038819d0036)) (q (w 0x3341c280bb0ade 0x1b40ce80fb0272 0x8c0388fd11476 0x134a036c00b0036) (w 0x1b4161851f022e 0x8c00480711476 0x622004c01b0016 0x8e00d81e1033a))))) (q (q (q (q (w 0x129c2a88d791051 0x8c28d812d08ca 0x15dc0f08a1f0012 0x6c0ce819501ee) (w 0x5c6c680b68047 0x87c3ac81b9036a 0x6c011816902ae 0xb8c0ce8a1f0012)) (q (w 0x55c1a38a668047 0x285c58880ba80db 0x22e008806480e3 0x3c47eb80c70099) (w 0x1362928009033a 0x1c4400b81ad1051 0x28e23188bc802f 0x28ec063c1e500d5))) (q (q (w 0x41e01180cd8036 0xc5c0ab857103e5 0x33600d80cd020e 0x287c22584c700d9) (w 0x3dc004801b033a 0x3e2011c023019a 0x8c00d819d094a 0x3b8a036c0cd0a4a)) (q (w 0x8c03680670d0e 0x12f47f040238036 0xe7c169839b008a 0x58417181f31652) (w 0x3f4451d8009033a 0x8c00d82191326 0x12fc1f18598819b 0x149427790c9033a)))) (q (q (q (w 0x1c4409781e8820f 0x6c27790c9020e 0x41e06685250012 0x93400b804d0b31) (w 0x6c0ce8525020e 0x6c06380cd0012 0x4640354017819a 0x6c00b8011019a)) (q (w 0x3340458016809b 0x3eaa035c01b01f2 0x6c03588011d8a 0x1494035824d0262) (w 0x6c0ce804d016e 0x13600b8011019a 0x6c026819f02f1 0x33400b8011033a))) (q (q (w 0xda40b18194802f 0x6c0ce831701ee 0x1b401180170012 0x8d40e182e88013) (w 0x2452682170486 0x6c011801700da 0x3cc3e64009833a 0x5ac0db876f032a)) (q (w 0xb640aa87ef1b7e 0x17a00bc001033a 0x67400b801b9786 0x34bc74640178002) (w 0x1e943e690491972 0x204c0ad81af0356 0x2ca00bc581002e 0x2d443f740238812)))))) (q (q (q (q (q (w 0x5c45b8ee3037a 0x1dba00bc19d0b02 0x17a026ca0513fa 0xe1c0e880011406) (w 0x227c12e804c80bf 0x421a026c1d100be 0x88c47783bd03ce 0x14ac1bd804d1026)) (q (w 0x2e4176803080bf 0x17c3be83e5096e 0xc62958c2d004a 0x204c30986111eb1) (w 0x3ec566405f809a 0xb8c027817b00d7 0x235c00086f500db 0x2de02688130117))) (q (q (w 0x10343d280451e3d 0x2ec4284807906b2 0x1b432788ef08f6 0xdb41a282e3095e) (w 0x2b405b824f0002 0x134409801711ae 0x964497877d1266 0x1df405c803100be)) (q (w 0x14a40654031804a 0x335c059805b047a 0x402e80fb01e2 0xc4026802511ae) (w 0x204c04590c4808b 0xc60188045009a 0x156c01e80250045 0x186447740458062)))) (q (q (q (w 0x461b80b280b7 0x1cac2ad84f3096a 0x1143f7902b0d7a 0x23fc074803d113e) (w 0x204c01288850062 0x27c4994045809a 0x23fc2ad80450a22 0xfbc02d40458062)) (q (w 0x16c30b892680b7 0x161439b872909ea 0x22140748045002e 0x23fc0268813004a) (w 0x3ff4000405b8062 0x93c04283f5044e 0x1c9425c83d500b6 0x2ac1ec80030e26))) (q (q (w 0x13cc27a80510042 0x1b0c37987291732 0x210c2c287410e6e 0xc447f80e9002e) (w 0x1344098025110a 0x1312001c04509fe 0x23fc288893306f6 0xe00185090062)) (q (w 0x2e417680890219 0x943bf850b0956 0xc2c087330a12 0x341c04481ee8043) (w 0xc01281690336 0xc4086850a8063 0xc0068025000a 0x11601e81ee8063))))) (q (q (q (q (w 0x1cbc24240318062 0x185c19389270de2 0x13c477800105ce 0x23fc06e893306a6) (w 0x9444280030f9a 0xc9c3758e02809b 0x430982e7125e 0x1f344998353002e)) (q (w 0x16e01288850006 0x8402d80d50a15 0xc4026804f11de 0x13606a805c8063) (w 0x24bc23d905700b6 0x24cc29f83530c26 0x9444280170b02 0x23bc01080030f9a))) (q (q (w 0x38d202dc031009e 0xb8c17b884102d2 0x235c1228443000a 0x16c0188003004a) (w 0x23ba018c05b008a 0x1864493892f1562 0x8400b86170c26 0xc3e688ff01ba)) (q (w 0xa9a022c025110a 0x145455d83b90722 0x5ec15182e30c32 0x235c022800103de) (w 0x4ec21240458062 0xe4428a405b8b0a 0xf417186191b16 0x235c1b6817b0772)))) (q (q (q (w 0x962018c0010062 0x121433788ef0c22 0x1bc44eb872f0ee2 0x2e447f80dd064e) (w 0x24cc1a980210062 0x221400187cd008a 0x1df400082e7004a 0x2b32010c617124e)) (q (w 0x35406e88ff0bf2 0xc542c24031910a 0x1bc44d98017008b 0x13c0bd80310656) (w 0x1f340f7836d11ae 0x93c49382270006 0x9430a88850042 0x1cca018c00105ce))) (q (q (w 0x5ec01885090956 0x235c00081ef009e 0x1dba018c0030b02 0x17e42558d930942) (w 0x401285090e66 0x7bc46b81d906da 0x7bc0b7849c80bf 0x2260b5901080db)) (q (w 0x84127806d0a2a 0x1b60f7803111de 0x2260108089049d 0x19f439883411795) (w 0x12d41478e0717ae 0xb9c2c08d73088e 0x2844808408b81ba 0x22450c808b1a0e))))))) (q (q (q (q (q (q (w 0x17c03688ff01ba 0x5c2c0800103de 0xc3e68025110a 0xc44778021049e) (w 0xd4c1898b5c8063 0x2d483c405f81b2 0x3ab42c5857116f2 0x93c00b805f0286)) (q (w 0x1fbc01889330042 0x1f3401288851026 0x863f78e230006 0x1fbc010857104a9) (w 0x2fc0b584b28043 0x17422582e30efa 0x37406c88ff1026 0x1f34012888501aa))) (q (q (w 0xf0c3b4405f8006 0x3140618421089a 0x16242c28a730cde 0x26cc3b8811b023a) (w 0xc9c37889d70d6a 0xd4c00084ff05ce 0x8402f806d8a32 0xc3e680311266)) (q (w 0x5c48b8025110a 0x86139824e8007 0x27c27485e50479 0x17e22682cc8063) (w 0x1fa2044c03b167d 0x8b4280408b8ae2 0x1ab437c830e8157 0x9dc50440b38d6a)))) (q (q (q (w 0x4c04a40b58ece 0x16c07687368027 0x366c0c388f480b7 0x2de2ad8bf6812b) (w 0x1bea05fc40b0f75 0x165a061cf4703ea 0x6740c582650952 0x22940c38896818b)) (q (w 0x32e30b8fc2818f 0x7d2066c44b1df9 0x380c02e873901aa 0x32e30a80ca81db) (w 0x3c60fd887b108d 0x3a4288805b030d 0x41e22f84d280b7 0x6741b08c6f038d))) (q (q (w 0x1894144844e822f 0xd5c1ad83ad1b3e 0x1f1c3d887cb0bae 0x19ba08cc35d0f9e) (w 0x256c5208e5517de 0x175c1d886fb0dfa 0xf8c57c8bbc8247 0x15ec260806503c6)) (q (w 0x2942c587e8825b 0x22e2b3808a825f 0x3ba098c2390679 0x1df405c41398216) (w 0x112c05288970272 0x3efa09dc14305c6 0x4fe309824f00c6 0x144423d818d167d))))) (q (q (q (q (w 0x2942b3829082ab 0x4fc4508155112e 0x50c031889307de 0x229409d8efd113a) (w 0xa3c2a941598196 0x402d855b0d1e 0x16c037889680b7 0x3944388efd114a)) (q (w 0x32c452813b02b2 0x4e4225405b8286 0xecc0c683248277 0xa3c1f041598286) (w 0x1fbc0008d730ae2 0x1a1c0a180ef000a 0x35fa0adc0630292 0x409c3f788ef17b6))) (q (q (w 0x93c751815b0116 0x18c0a486870c26 0x1fc41f7815482b7 0x5560c58a391a62) (w 0x24e23d818d0125 0x2142df835b0455 0x804380874b0762 0x1d1436a87310e5a)) (q (w 0x8cc20982710eae 0x53404988471252 0xadc0ac40938296 0x2efc1ab835b041a) (w 0x23a441885d704e2 0x12d404988f111da 0x6477e81550b16 0x50c077813b01d6)))) (q (q (q (w 0xc8c0a5814d0292 0x48c0ef8e108127 0x3e847b890270282 0x8b42aa808b0542) (w 0x3a8c049812f0116 0xe340a486870286 0x13fc065815b00c6 0x3a4066408b80b6)) (q (w 0x1fd43ed8a8701aa 0x3362b880228127 0xe3c1c6808b0126 0x16e0a1805b0292) (w 0x1e8a045c4891a09 0x24e48587cb0982 0x2c605882bb040d 0x4e40588567112d))) (q (q (w 0x42e3be82e30216 0x1962b38065090d 0x10e40968557112d 0x14241908e0f07d6) (w 0x142c5888cdb0a0e 0x1df408582ff0896 0x3d8c45080790f22 0x62c19f82e30392)) (q (w 0x42e0318893114a 0x48e64785fb0aad 0x4062097c0ef01d6 0x225c2b383831362) (w 0x175c68f889f025e 0x3bf41f7813f1142 0x229444e88930216 0x3f0a085c0630316)))))) (q (q (q (q (q (w 0x2ec2097c0630c26 0x4ee02a80eb08f6 0x193c09d8065204d 0x1df419f82e3095e) (w 0x3a5c15685a51d46 0x11ec01d406580c6 0x36c80c8383204e 0x3bf418683ef13d6)) (q (w 0x210c03c87a500ca 0x3e841568e9704b2 0x42c343812f1d46 0xcfc031805b0196) (w 0x24a201dc18b09fe 0x19628884851c06 0xb9c1a68f571df9 0x3a8c00090230172))) (q (q (w 0x32c02d803b0efa 0x16e09c81308077 0x12d477e85110ead 0x1e62b8858b03e6) (w 0xeba01dc03b0b71 0x256c3ad868b0c9e 0x1c6c38e87810c06 0x6c481340db88da)) (q (w 0x10e406d410b8076 0x8b42eb83ef0a9e 0xc7423a80a30666 0x67467b8383025a) (w 0x3e42b480090192 0x3e42b480c504d2 0x62c085832f0126 0xec0d681a90362)))) (q (q (q (w 0xcbc2b481170196 0xec0c580f90216 0x8fc449403b8b72 0x28e0f7803a8127) (w 0x432a062c2850061 0x36e1718279050a 0x9e4142835f0cf1 0x3e6423e410b85c6)) (q (w 0x93a08bc1ed0b2a 0x1a1c001412f84be 0x8440094131a04e 0xf0416282cb057e) (w 0x14cc23e4013833a 0x243209cc1170726 0x940374017802e 0xe001890c8277))) (q (q (w 0xde41b9820f1d15 0x62c00983ab06f6 0xca418280a88027 0x14411380830656) (w 0xa2c05e80d680a3 0x415a82fd001a 0x1440c7400d804a 0x31a041c6c30de6)) (q (w 0x154c041855b0e82 0x3bf414580bd01d2 0x415a80b905fa 0x34127877d09fe) (w 0x4c443880cb113a 0xd8a006c1ef004a 0x62c012800d019a 0x1844006c131112e))))) (q (q (q (q (w 0x1cc40418dec8153 0x22740548893090a 0x340f788a5112e 0x13fc05c8efd01d2) (w 0x4c443880cb0efa 0xa5c01140a9804a 0x225c00680a906c6 0x360c580250262)) (q (w 0x32011c3f90815 0x36bc006c02500de 0x6e00d80008153 0x1bcc1e240bd8152) (w 0x156c4a940c78e62 0xfc08080f71c12 0xfe05c82e30efa 0x1e44452814f1139))) (q (q (w 0xfbc04440cb8f72 0x74409880ca81af 0x3dc405e80a903aa 0x185434380ce8197) (w 0xc05e8617049e 0xe81381ef0196 0x32e5eb824b0f81 0x1b405c80dd1df9)) (q (w 0xe2475182a12032 0x1df40018025011a 0x2f405481cb03a2 0xe81380030c1e) (w 0x91a054c2990481 0x9dc12740bd8532 0x40614c8a50819f 0x93a09fc345049d)))) (q (q (q (w 0x68412741499b2e 0x5366f8824e8297 0x405a0a7ce29049d 0xa6442841558532) (w 0x56e14c841a82b3 0x93a0afc21d049d 0x4f4127417183ba 0x2d605a824e827b)) (q (w 0x93a02dc05b049d 0x2406440138026 0x3409887fe8193 0xc0ce801a801b) (w 0x4c44384003801a 0xe09d80250006 0x160c0648059014d 0x1e0439489b31c06))) (q (q (w 0x175c33787710ef2 0x257c26f86fa801b 0xc19180e5111a 0x6e11388a50bae) (w 0x1660a98d050f39 0x23dc3e28dd50045 0x29e28880d68047 0x3c8a05fc955017d)) (q (w 0x228444987910bae 0x12d42a74131913a 0x1e444de89848277 0xd407181c5131e) (w 0x6740018897111a 0x5ce0e78d06806b 0xb7c44941798336 0xd4033417f9142)))))))) (q (q (q (q (q (q (q (w 0x7f407840358006 0x8f44e4825080cf 0x32542a580928303 0x10c7f687791366) (w 0x3e843be85d70172 0xc8c75188a1111a 0x1e42049c00303de 0x1ce401f4189969e)) (q (w 0x3547aa81f5009e 0x7bc000832300ba 0x225c8628092807f 0x62e191806e8127) (w 0x18540bf40938126 0x1ffc44e803f1746 0xc8c01d80e50036 0x223445080931122))) (q (q (w 0x1cf200dc8970006 0x27c258855b0c06 0x62c0f7801a8127 0x6c0c580348037) (w 0xe8c5a982a08037 0x22c07f87a5177e 0xd3412c80170172 0x409c7b886871b5e)) (q (w 0xc8c3be85b91d46 0xd6001803b0036 0x39c17e821b10c1 0x55c6808409130a) (w 0x2bfc16740e58ae2 0x3dcc4d980d52032 0x21141d186ff0186 0x1a1c7b880e50fde)))) (q (q (q (w 0x10c00082e70036 0xc2dc834d007e 0xfc07f832309ca 0x1a1c6d7834d002e) (w 0x13942dc8ea3204e 0xc8c001803b006a 0x24c403401b8036 0xd6400880b102a)) (q (w 0x16e200dc1ef0035 0x62c00d403f8006 0x332061cded0037 0x156c09a40cd8646) (w 0x3fc4cc81850de2 0x3e8405c82270086 0x30c01f83230efa 0x2e600082e7204e))) (q (q (w 0x3a8c05c860f0035 0x33434380e28037 0x1bc00d80170006 0xaac36440178646) (w 0x7bc00b401b84de 0x28a05cd023002f 0x18c05c40a38006 0x3365dd83168187)) (q (w 0x4da051c0a31b5d 0x15402d83410296 0x21cc061823b117a 0x7bc05180170006) (w 0x14440f788bc80b7 0x16c77e89550112 0x21cc11b823b116a 0xc44688271156))))) (q (q (q (q (w 0x16e27f80c3002e 0x40640458d0d04d1 0x3a8c23d81330bae 0xd040618e971f42) (w 0x14003800b029e 0x2e402d80a300aa 0xb2003c1ef218a 0xd046c0405b802e)) (q (w 0x209c07582e3001a 0xc45a80c31156 0x30c0018237117a 0x5d2044c0550212) (w 0x304c284834105be 0x424171850b1b02 0x28c27f805b0112 0x2260f780c3000e))) (q (q (w 0x220c06b809313f1 0x21c440f88791bea 0x30c00b800310e6 0x22477e800709fe) (w 0x22d405388bc8117 0x223441388ab046e 0x23a053c0c30006 0x14442eb8e0502a6)) (q (w 0x38e47a817511da 0x225444e85d7011d 0x381470d40e5914a 0x213a073c5111baa) (w 0x39c06b808f0bae 0x115c08c40d788f6 0x1c045208ec1145e 0x1a1c3a0873b05be)))) (q (q (q (w 0x35c49684610a22 0x29c071847b01ca 0x1c27f8055020a 0x22c0448efd0186) (w 0x172044c1ef0146 0x28c02d808b8212 0x30c74b405b8112 0x1d403d8188814f)) (q (w 0x30c452889502fe 0x16c01f80a70146 0x2b6c5ff40d7800e 0x235c16f82e10682) (w 0x3a8c34380ff003e 0x2e405380a31dfa 0x1c044805b007e 0xe2c11740d781ae))) (q (q (w 0x3b04033830b0742 0x1d042d387010d5e 0xb7c701808f00ea 0x11ec06b80f51b8a) (w 0x28c00b80b9014e 0x16c77e80890b6a 0x7bc003803f0566 0x36ba003d0271ee2)) (q (w 0x1bc003403b8076 0x4140b481a280b7 0x53a033c99715fa 0xd0403a807f052a) (w 0xfc06188a50262 0x16c3be84c900ce 0x3392037c0070146 0x38bc15e8d290d56)))))) (q (q (q (q (q (w 0x1a1c1348e970542 0xfc03780c30006 0x1df4264857700ce 0x30400380a300b6) (w 0x16e0f78f71000e 0x2f64033cbfd0345 0x19a037c1cd0832 0x19e0eb8ddd15d6)) (q (w 0x16e02d80c30ba1 0x1d606180031585 0x164a01dc0030075 0xf7c229814116e6) (w 0x1a3c1478e090a9e 0x417d85670116 0x2e406180070076 0x65a003c1ef00b6))) (q (q (w 0x6745fe805514ce 0x5c00380870076 0xc5dd824280ab 0x5c0038087033a) (w 0xec033805480b7 0x1fe00b8007010e 0x1bc01f8bbb1af1 0xec00b8087033a)) (q (w 0xfe03f8055000e 0x68a02ac5771af1 0x332037c1511d9a 0x6745fe806f0006) (w 0x5c00380870076 0x21c796803a80df 0x1ba03fc017000e 0x1c043803b00ce)))) (q (q (q (w 0x16c01d406f802e 0x15403a405b80de 0x1bc02d90c500fe 0x7bc003803b007e) (w 0x35e403087ba8077 0x15619f803a807f 0x23240e18bbb042d 0x15202dc8a9033a)) (q (w 0x1c00b80871e5a 0x1842a090c280c3 0x16c1ee83db0012 0x5c043803b00aa) (w 0x78202dc003000e 0x1540ce805b1776 0x1c00b80870076 0x2eec3df405b8006))) (q (q (w 0x2c0ce90d3037e 0x1840f7805a80c3 0x22a400b808700aa 0x1e01d80070006) (w 0x2b6c50180ef0ecd 0xee07a81cf1c0a 0x73c56d8ddd0345 0x3c24051405581ea)) (q (w 0xfe17c803e80b7 0x3e841ae8bf900f1 0x406474b8ea3204e 0x15c40f98dd50b72) (w 0x55c02b80c30006 0x382202bc0a30172 0x360460981830ae6 0x2e4084850b05c6))))) (q (q (q (q (w 0x152030c0c30146 0x2a3c06840559c0a 0x1ca4287406f985e 0x1d664a896f0e6e) (w 0x109426c811f0e81 0xdc24f83c71616 0x1ac403a847708f2 0xd741578ca10d4e)) (q (w 0x193c2ad90ce806f 0x1d5c3368b0b096a 0x1bfc394895b1366 0x1c06186f90df6) (w 0xed4411803680eb 0xe9c1d280750746 0xec80c835d00de 0xfbc00c807b04d2))) (q (q (w 0x409c7d080ff01de 0x16e474b8ea30712 0x1c0018ded0542 0x15c06180a30172) (w 0x57201bc0611dfa 0x1a3c37d84d50c9e 0xd742b38a470996 0x9a480c85b91d46)) (q (w 0xc03382f91bda 0xdc05180b90186 0xde003860f000e 0x15418b403b80b6) (w 0x28c001803b01fa 0xee00b8037010e 0xec0578067007d 0x21c05180070006)))) (q (q (q (w 0x7040f78017006e 0x31fa003c3870007 0x311c2b8858b1852 0x5e001816112e2) (w 0x4a01bcca90005 0xa8c00140138356 0xfe0bd80028077 0xa02ac16f0005)) (q (w 0x5ac001405782c2 0x1861c8800280b7 0xa033c3990005 0x84001406f854a) (w 0x1d606780028043 0xa03cc2750005 0xe5c001407f8892 0x2262418002810f))) (q (q (w 0xa045cc670005 0xfc400140a3829a 0x2be1ca8002814f 0xa05cc0070751) (w 0x29bc00140c38676 0x33e19a8002819b 0xa068c92b0005 0xce400140d794ba)) (q (w 0x3960ac800281c7 0xa073c9210005 0x328c00140eb8326 0x3d620b800281df) (w 0xa07fcc470005 0x12c0014105851a 0xa601480028097 0xa084c0070875))))))) (q (q (q (q (q (q (w 0xa6c001411986da 0x2b60568002823f 0xa01ec03d0005 0x2a6c001413183b2) (w 0x4d60b180028267 0xa0a0ca110005 0x31ac00140998132 0x5361b280028297)) (q (w 0x5c20a7c15f0005 0x3e0c0014151800e 0x5664b8800282af 0xa015c02b0005) (w 0x6ec00140b5816a 0x14600380508007 0x122a003c0070105 0x1a52041c1590ae2))) (q (q (w 0x27242c58d6d051e 0x57602b80ff0ae2 0x1846b9828f1b0d 0x1d42a580210002) (w 0x57e13c8d8680c3 0xd0486c813f0775 0x58647688f51caa 0x15401f8abb04a5)) (q (w 0x4fe1718067027e 0x1cdc3b88e0302c1 0x8f4571832082c3 0xc9a038cb1100e2) (w 0x1c406a80fb1742 0x12ac284816113ae 0xb8c01682e7007e 0x12bc327810b05fe)))) (q (q (q (w 0x2620b0c13f0efa 0x2d7204cc00500aa 0x202c360807101aa 0x26428a81610286) (w 0xb8c17f810b027e 0x1843be802b005a 0xb9c08c81310a96 0x10e409d40998002)) (q (w 0x24b41f78bc7058e 0x1cdc04a80650ab6 0x40c86c872b0e3e 0x3d5c35e86bf0d76) (w 0x48a032c0e91732 0x22144fc85d707de 0x221c445888310f2 0x144400640958086))) (q (q (w 0x204440c8fe301c2 0x3640a87f7100e 0x194091c14300cd 0x41738095001a) (w 0x48c1ce400d8086 0x4173800d0d82 0x152404f400d8086 0xf4006820300ce)) (q (w 0x18427f877d0132 0x57401b400d8a96 0x34004803d01f2 0xf400b80f880c3) (w 0x186030800d0012 0x3e2032c0090079 0x1840328099806e 0x840af4061801a))))) (q (q (q (q (w 0x544009812e8043 0x3403080210132 0x4e0378000801b 0x2d2006cded001a) (w 0x5342888dd51d86 0x3544f0406180b6 0x3b0c0a08ba10196 0x10c6b9803f096a)) (q (w 0x196173805b029a 0x19400280a315b5 0x152c0a78ded012a 0x16c09880610002) (w 0x186006814d0086 0x253c02c80e30045 0x239c1f78ded121e 0x4bc48988af0d82))) (q (q (w 0x152c030887d1216 0x2dec006814d0086 0x299a011c00d00b6 0x4c0114059826a) (w 0x4a409384c48047 0xfc56d8aeb1a0e 0x34011814d0002 0x196041803680c3)) (q (w 0x452010cded0041 0x7dc010813d0292 0x65c761814f00ca 0x1fc0a08d7310ca) (w 0x184000805b000a 0x34011854b0efa 0x1d47f881408043 0x12c56d815680c3)))) (q (q (q (w 0x8408280610266 0x292006c00d0046 0x3184704402185c6 0x159c5868691051e) (w 0x342a580238002 0x4e40958466801b 0x12e0ce811f01f2 0x22f2030c2eb110d)) (q (w 0x74c06b4065817e 0x36862800c80df 0x3203acfc70761 0x21486c40839a6e) (w 0x86c11280e4812b 0x28e0f3814a8133 0x2d60fe80f1104d 0x3205fc2371929))) (q (q (w 0xd4c17a40cb9ef6 0x32071c48d0a2e 0x5c01b40f1810a 0x16a463e891a802f) (w 0x139c01b41058b4e 0x5e406140ff81fe 0x5cc0cb40c3832e 0x2443e0411f8336)) (q (w 0x335c04340919d26 0x32095c04f010f 0x424220412f9a4a 0x202c3fe85c71032) (w 0xdbc09641338f5e 0xb7a096c0f9038e 0x21e209cc80b02ce 0x19209dc7c10696)))))) (q (q (q (q (q (w 0x1963dd88b5018e 0x23c2063c313179d 0x21e406c80c70c1e 0x4f600680f10f82) (w 0x4f209fc2792065 0x319209ec0831476 0x33e2258515019e 0x4ec06c89e30286)) (q (w 0x3c43e088791d26 0x4f40418a3b001a 0x275c03e80b28293 0x4ec1a880910de2) (w 0x23a441887c110f2 0x4f40a48d4f01e2 0x1f60418a3b001a 0x183c01a81390055))) (q (q (w 0xd2c4038a3b001a 0x1f43d780830ffa 0x59c05b8068806b 0x275c06d89b31032) (w 0x31c19488150de2 0x343d7880b0696 0x17e40858dd080d3 0x1df405382ff0002)) (q (w 0x89c03480d5014f 0x28ec00680351022 0xd603e80830ffa 0x2043fd860f0265) (w 0x10c6a780c7102a 0x1f43d787fd006a 0x3427f8a3b0106 0x71c14f812c806b)))) (q (q (q (w 0xd2034c19d01f2 0x174201ac0130046 0x36c03ec00d018a 0xac07681368107) (w 0x22f428c80091156 0x1f7a059c7bb115e 0x29c00b80d500da 0x2e8445e80b30c1e)) (q (w 0x1eec45880090106 0xc5a041c8af10e6 0x4fa053c19d16a2 0x1bcc17383270682) (w 0x22bc3938741003e 0x43c39840b38f76 0x25541138441003e 0x2cc11b860f116a))) (q (q (w 0x21cc0068035014e 0x22bc04180432176 0x44c05f40b38f76 0x29c30788bd115e) (w 0x2cc5d088bd00ca 0xd404180432176 0x82032c873001a 0x42b406b402180b6)) (q (w 0x1960328035001a 0x192014c05b0051 0x37406340658026 0x2ce3e2887d0107) (w 0x4fc1bf82151b0d 0x1f603e82791206 0x1c4c1fb843901a1 0x1144268841f0796))))) (q (q (q (q (w 0x3ea47018c070ab6 0xacc277847b136a 0x1bfc4d986f90f02 0x257c37e8a41020a) (w 0x13406340b78012 0x243e2887d009b 0x13443c40bf801a 0x16d405f80b70f82)) (q (w 0x2e840068065006a 0x1744015800900fa 0x20c43c404d801a 0x20e05982df0f82) (w 0x246c00b806d0fe1 0x243c3e78307126e 0x29c6ea8083110e 0x1f45d0804d0086))) (q (q (w 0x1360328035001a 0x92c39487370089 0xdfc25a83090a12 0x360c021813f0406) (w 0x183c06d80a701d6 0x17a022c035009a 0x305420e817709ae 0x47408d85850b12)) (q (w 0x275c35a89b30df2 0xd4406e80910de2 0x23a43e088790276 0x29c021800d008a) (w 0x134307806501b6 0x12d41014045806a 0xca4378872f09ee 0x242c06e834b07de)))) (q (q (q (w 0x1f14473887d1a22 0x360c06d8043008a 0x134032800d0c1e 0x22c1aa8514808b) (w 0x19601a805f80b6 0x124c0a0802702b5 0x22c0fb811f0186 0x39c00b836701ae)) (q (w 0x34022804d00b6 0x35a022c03500ca 0x98c00f404d833a 0x842b380a50086) (w 0x4c01a805b008a 0x22d415c88bc803f 0x863dd88731172 0x133c05084711999))) (q (q (w 0xd3c40887cb09e6 0xca475782271f7a 0x1acc05a8061064e 0x259c4eb872912b6) (w 0x257c37c86fb0d76 0x2e840108d4f0566 0x185400f40358086 0x19ba030c2d5008b)) (q (w 0x1c2eb85190ef6 0x22bc45a88bd01b2 0x3440087bb10e6 0x7c23480f51742) (w 0x354193406589fe 0xb417189d71ba2 0x257c00086f905ce 0x3d45d0800d00ca))))))))) (q (q (q (q (q (q (q (w 0x3b3a032c01f08d2 0x41718567020e 0x1df417f806100ca 0x11a407a802b008a) (w 0x184400f4061803e 0xdfa030c06100cb 0x1a3c1f3810102da 0xfc4e4818107f6)) (q (w 0x9e424d804f003a 0x1df4088800d1206 0x7c23480f5008a 0xc44235406d80c2) (w 0xaac1578d2d099e 0x1d428b810901c6 0x211c49b903b21aa 0x205444387cf1236))) (q (q (w 0x1b45d08021006a 0x184021800d008a 0x13fc00f846901ea 0x1d0414e403580ca) (w 0x1a451d4061830a 0xb0c2694035806a 0x914202843f08e6 0x2b41ba8d93007e)) (q (w 0x13c23480f505c6 0x80c017814080d3 0x7c01a80450efa 0x13c433803e80db) (w 0x10c03ac00100b6 0x11a407a80350042 0x34022806d003e 0xa4a010c01f0c22)))) (q (q (q (w 0x3343788dd51fb6 0x3540178327014a 0x4173805b0282 0xd400680750086) (w 0x3d4022806d1742 0x196032801f08d2 0x221c03a8e5312b9 0x845d08035001a)) (q (w 0x19444580451106 0x7c23480f500da 0xd200fc01f0c22 0x7e00f819d01ae) (w 0x56c2e9826d015d 0x2b1c218810d1576 0x15cc2a2896109f6 0x1546c981f11ba2))) (q (q (w 0x33c073801705c6 0x3404c8319004a 0xf406284970506 0x312a010c01f0c1e) (w 0x20423784930ae6 0xdd402a81f11b26 0x5c171802d095e 0xbfc0568025019e)) (q (w 0x3ac0468319007a 0x842e8877d003e 0x185400bc023001a 0xf43be80688043) (w 0x48c0c74023803e 0x1bc43d586ad02b6 0x34757832b00ee 0x33ac5394035804a))))) (q (q (q (q (w 0x1c3bd404586a6 0xd402287cb12e6 0x9c06a82e7001a 0x1df417f82e300e2) (w 0x13fc01f801f007a 0x11440c40278002 0x13844b040358f5e 0x3542848035004e)) (q (w 0xb8c17380711b26 0xbfc0158001009e 0x9401e877d015a 0x8401184970c9e) (w 0xb400f80170c22 0x5e00f8025007a 0xf400b807500bd 0xc5c24017803e))) (q (q (w 0xe00f801700a6 0x12c00b819d0902 0x272010c003002e 0x10cc007833100e6) (w 0x2bcc1f180bb008e 0x32ec08b80090042 0x5c0ce80ff08ce 0x392007c01f0006)) (q (w 0x12ec2b1800f0076 0x3407f84671976 0x7c0018017033a 0x2e62001c017009a) (w 0x1b7c35486ad00a2 0x3a427f800d0db6 0xc413e82e4801f 0x10b474440178006)))) (q (q (q (w 0x14e4164401f89d2 0xc0408203066e 0x1744006402180fe 0x1a3c1fd801e8047) (w 0x13c0c0803f0a72 0x7401182790006 0x5c3be849b0406 0x7e00b877d0042)) (q (w 0xfec02081010065 0xbc0448539135e 0x28d443c804f0302 0x126c101801d0126) (w 0x21f44398003001a 0x76443877d0156 0x7600e8571013d 0xb2429c85e909d1))) (q (q (w 0x1df400e80030406 0x22aa00ec01f002e 0x7e00680850c2a 0x2c5401f804f21b1) (w 0xacc06a80fb01e2 0xc006802b00ba 0x25458a402185ce 0x3a400082e70566)) (q (w 0x8c07888f08047 0x840218615001a 0x7e00e801f0002 0x7c00686151ef5) (w 0x861598b14803f 0x1c200fc60f003d 0x2b34414402381aa 0x3c4455804f07ae)))))) (q (q (q (q (q (w 0xc02012c2e30006 0x3407890d91d26 0xc63448634804f 0xaa42ea849303e6) (w 0x2c544ec8d250286 0x436474988f516ba 0x193c17f800d010a 0x1df41ba82e7095e)) (q (w 0x1df417f82e30046 0x8c013802a8047 0x2b41ba802505ce 0x8e00f801d0efa) (w 0x8c027806b007d 0x1df400182e306ea 0x10d45cc4023803e 0x1bc416683c90d5a))) (q (q (w 0x6426683ed089a 0x13d40c38c950656 0x1d0417388291a5a 0x4098804f0e62) (w 0x41742888227000e 0x22c445788bd116a 0x3a427f800d104e 0x9e14e8184804b)) (q (w 0x239c003851100c1 0x2144768e9311ea 0x13fc006800105ce 0x5140f5400781d2) (w 0x21ec5cc8ec10172 0x3c35686f90036 0xd241a186f113ae 0x24dc75783010656)))) (q (q (q (w 0x248c496884f1266 0x417380e9001a 0x34b41408be8801f 0x50c159872f1366) (w 0x2edc7ab8b150de2 0x34007834d0a22 0x184400082e701d2 0x13c000803f0032)) (q (w 0xc04308890e801f 0x3444360800105ce 0x10c0128007001e 0x7400f800d0046) (w 0xbba007c0cb000f 0xcc0a183fb1392 0x6625a802f1642 0x1af44ad826111d5))) (q (q (w 0x6e0338143031e 0x25c04d81db0f3d 0x2a455f8257042a 0x8e0018039001a) (w 0x34a00cc0190035 0x8b429d8c79006e 0xd9c05d401b8006 0xfec00d8321087e)) (q (w 0x8c00c80d50066 0x11d43c7803902b6 0x257404790850682 0x1df4001800d0bae) (w 0x10c441888b10fa 0x4c408c802d13f2 0x660278001007e 0x7c00c8611110d))))) (q (q (q (q (w 0x3c003801d10e6 0x205406a8020800f 0x1ff4006860f00ba 0x19b420a817c801f) (w 0x1ce43b88c951fda 0x2d644eb82b30556 0xc9c58a8a8703ea 0x6628885b5001a)) (q (w 0x201c16f860f1029 0x10c30a8511001a 0xc2007c2e7001e 0x3ec4ec80b10baa) (w 0x12bc038864f01aa 0x6e1b3800305c6 0x6c0218511004d 0x26cc3c383670926))) (q (q (w 0x1bc415482b1102a 0x89c4cc8a5f0602 0xb9c007877d1022 0x1ff400680010262) (w 0x202c40c80e11002 0x1e009801d000e 0x15c406f8155006d 0x264c07c800d00ae)) (q (w 0x39e40064007800e 0x3e00380030982 0xb8c26d840d0b25 0x38ea00dc0030a4a) (w 0x51c284822906fa 0x130400680e91a4a 0xd9c00d80430006 0x2c640038567001e)))) (q (q (q (w 0x1c00184c1001a 0x204430a8e76801f 0xac440c8a5f044e 0x13042b38787013e) (w 0xb9c00788010ffa 0x1c001800d0002 0x67409080f8801f 0x4c0038003001e)) (q (w 0x3cc0958ac2800f 0x16c0cb8141039e 0x3e0038003001a 0x6e00180f702c9) (w 0x1e3c0c880d51629 0x4173807b0282 0x3e7464a401d8566 0x239c3cc88f510f2))) (q (q (w 0x35c0e78153003a 0x5c0078003001a 0x76003801b0086 0x3540ca81cf1a41) (w 0x23c442389370032 0x744438103121e 0x41738003001a 0x10c02d8017001e)) (q (w 0x4aa007c0070036 0x3c00bc14101e6 0x183c003800300b6 0xc02d8016801f) (w 0x381402c80c2802f 0x280c0048b5101fa 0x1c001800f033a 0x3400b85d08013))))))) (q (q (q (q (w 0x1a007c009000e 0x4a421b401980be 0x1420881970336 0x189c17784470092) (w 0x4543458b770c52 0x3340688e41051e 0x16c08c80010006 0x9ac3168436800b)) (q (w 0x49c03c845d0bda 0x35c0458129024a 0x3cc04380bd0822 0x16c08c8003001a) (w 0x1c0a08005047a 0x5c0048019001e 0x1bc0014005800e 0x1c0148007000a))) (q (q (w 0x1541aa8066800b 0xfa003c005007a 0x1c1ba807101f6 0xf417f800305c6) (w 0x28c0974007800a 0x35a004c0050006 0x14001800903a2 0x18543be80068007)) (q (w 0x161e980038006 0xa003c00b0005 0xf34001400987a2 0x3600880028017) (w 0xa007c0150005 0x141c4624011879e 0xbcc14380d501d2 0x56443b81430ab6)))) (q (q (q (w 0x2324009855913aa 0x1c001800b0012 0x11ec008800d001e 0x201439f88c11192) (w 0x3c003800d0006 0x340608002801b 0x36004801101de 0xc00690991bd9)) (q (w 0x24008855900b6 0x4d453e8f56801b 0xf410182e70286 0x18c43b80010ab2) (w 0x14003800309de 0x600680110012 0x3545a3814305ed 0x23148648a170a12))) (q (w 0x400180110192 0x434c23a84991192 0xc402807708e6 0x440058007001a) (w 0x6004801101de 0x854b0019 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h7 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577744 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z840 1) 18),Z1782,(R u61 Z2718 61)⟩,⟨⟨(R u7 Z316 7),Z4043,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,Z2025,(R Z3123 u128 128)⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,Z1286,(R Z2218 u111 111),Z3619⟩,⟨(R Z718 u94 94),Z1442,Z2435,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4061,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u119 Z1159 119),Z2053,Z3324⟩,⟨⟨Z594,Z4148,Z594,Z594⟩,(R Z1337 u94 94),Z2254,Z3690⟩,⟨Z779,Z1502,(R Z2537 u117 117),Z3911⟩⟩,⟨⟨⟨Z176,Z4006,Z176,Z176⟩,Z965,Z1882,Z2946⟩,⟨⟨(R u65 Z452 65),Z4080,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1211,(R u109 Z2096 109),Z3465⟩,⟨Z617,Z1394,Z2273,Z3764⟩,⟨Z795,(R (R Z1657 u95 95) u128 128),(R u119 Z2621 119),Z3928⟩⟩,⟨⟨⟨Z275,Z4025,Z275,Z275⟩,(R u82 Z1008 82),(R u98 Z1948 98),(R u126 Z3003 126)⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,Z1231,(R u98 Z2152 98),Z3543⟩,⟨(R u109 Z654 109),Z1423,(R (R Z2354 u45 45) u62 62),Z3830⟩,⟨Z817,(R u98 Z1736 98),Z2670,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z866 65) 82),Z1793,(R u126 Z2794 126)⟩,⟨⟨(R u7 Z363 7),Z4047,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u18 Z1094 18),Z2031,(R u126 Z3220 126)⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,(R u18 Z1297 18),Z2223,Z3635⟩,⟨(R Z723 u94 94),(R u61 Z1454 61),(R (R Z2460 u47 47) u64 64),Z3898⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,(R u98 Z1829 98),(R u119 Z2888 119)⟩,⟨⟨(R u1 Z423 1),Z4066,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1182,Z2057,Z3333⟩,⟨⟨Z598,Z4154,Z598,Z598⟩,(R (R Z1366 u31 31) u59 59),Z2258,Z3716⟩,⟨Z783,(R Z1525 u62 62),(R u34 (R u18 Z2560 18) 34),Z3915⟩⟩,⟨⟨⟨Z187,Z4010,Z187,Z187⟩,Z970,Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,Z1215,(R u109 Z2109 109),Z3491⟩,⟨Z621,Z1399,(R u109 Z2309 109),Z3787⟩,⟨Z805,(R u34 (R u1 Z1668 1) 34),(R u119 Z2627 119),Z3933⟩⟩,⟨⟨⟨Z283,(R Z4029 u117 117),Z283,Z283⟩,(R u82 Z1012 82),Z1958,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z531,Z4106,Z531,Z531⟩,Z1251,(R u98 Z2160 98),Z3561⟩,⟨(R u109 Z659 109),Z1427,(R u109 Z2359 109),Z3847⟩,⟨Z821,(R u98 (R Z1745 u66 66) 98),Z2690,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3975,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z902 82),Z1798,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z399,Z4052,Z399,Z399⟩,(R u82 Z1114 82),Z2042,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z561,Z4138,Z561,Z561⟩,(R u18 Z1306 18),Z2229,Z3642⟩,⟨Z751,Z1490,Z2476,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,Z948,(R u98 Z1839 98),Z2898⟩,⟨⟨(R u65 Z437 65),Z4071,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,Z2062,Z3357⟩,⟨⟨Z607,(R Z4159 u117 117),Z607,Z607⟩,Z1375,Z2265,Z3724⟩,⟨Z787,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z982 18),(R u34 Z1922 34),Z2969⟩,⟨⟨(R Z509 u66 66),Z4091,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1222,(R u34 Z2128 34),Z3498⟩,⟨Z645,Z1403,(R (R u109 Z2324 109) u111 111),Z3794⟩,⟨Z809,(R u98 (R u65 Z1694 65) 98),(R u119 Z2639 119),Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4034,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1039,(R u119 Z1996 119),Z3111⟩,⟨⟨Z542,Z4110,Z542,Z542⟩,Z1267,(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨Z665,Z1432,(R u126 (R u109 Z2365 109) 126),Z3858⟩,⟨Z825,Z1764,Z2695,Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R u82 Z909 82),(R u34 Z1803 34),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R Z403 u71 71),Z4057,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1129,Z2046,Z3318⟩,⟨⟨Z565,(R Z4144 u117 117),Z565,Z565⟩,(R u82 Z1323 82),Z2242,Z3670⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2486 u111 111) u128 128),Z3906⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,Z960,Z1852,(R u61 Z2917 61)⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,(R Z2089 u45 45),Z3445⟩,⟨⟨Z613,Z4165,Z613,Z613⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3760⟩,⟨Z791,(R (R Z1653 u94 94) u95 95),(R (R Z2615 u55 55) u59 59),Z3924⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z998 82),(R u98 Z1938 98),Z2994⟩,⟨⟨Z518,Z4095,Z518,Z518⟩,Z1226,(R u34 Z2137 34),Z3536⟩,⟨Z650,Z1411,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3823⟩,⟨Z813,(R u34 (R Z1729 u2 2) 34),Z2653,Z3943⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4038,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1071 u117 117),Z2016,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1277,Z2200,Z3614⟩,⟨Z701,Z1438,Z2370,Z3863⟩,⟨Z830,Z1777,(R u61 Z2705 61),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3967,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z859 65) 82),Z1789,Z2753⟩,⟨⟨(R u7 Z317 7),Z4044,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1083 18),Z2026,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z554,Z4121,Z554,Z554⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3620⟩,⟨(R Z720 u94 94),Z1444,(R (R Z2456 u47 47) u64 64),Z3895⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4062,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u119 Z1162 119),Z2054,Z3325⟩,⟨⟨Z595,Z4149,Z595,Z595⟩,Z1341,Z2255,Z3697⟩,⟨Z780,Z1503,(R Z2539 u117 117),Z3912⟩⟩,⟨⟨⟨Z184,(R Z4007 u117 117),Z184,Z184⟩,Z966,(R u109 Z1887 109),Z2947⟩,⟨⟨Z471,Z4081,Z471,Z471⟩,Z1212,(R u109 Z2102 109),Z3467⟩,⟨Z618,Z1395,Z2274,Z3773⟩,⟨Z796,Z1659,Z2623,Z3929⟩⟩,⟨⟨⟨Z276,Z4026,Z276,Z276⟩,(R u82 Z1009 82),(R u98 Z1949 98),(R u126 Z3004 126)⟩,⟨⟨Z528,Z4100,Z528,Z528⟩,Z1232,(R u98 Z2154 98),Z3553⟩,⟨Z656,Z1424,(R u109 Z2356 109),Z3831⟩,⟨Z818,(R u98 Z1737 98),Z2678,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3972,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z887 18),Z1794,(R u126 Z2799 126)⟩,⟨⟨Z372,Z4048,Z372,Z372⟩,(R u82 Z1103 82),Z2034,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z558,Z4135,Z558,Z558⟩,(R u18 Z1299 18),Z2224,Z3637⟩,⟨Z724,(R u61 Z1456 61),(R Z2461 u64 64),Z3899⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,(R u65 Z118 65),(R u65 Z118 65)⟩,Z938,(R u98 Z1836 98),(R u119 Z2889 119)⟩,⟨⟨(R u1 Z424 1),Z4067,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1184,Z2058,Z3335⟩,⟨⟨Z599,Z4155,Z599,Z599⟩,(R (R Z1367 u31 31) u59 59),Z2259,Z3719⟩,⟨Z784,Z1606,(R u34 (R u18 Z2561 18) 34),Z3916⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4011,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z971 18),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,Z1216,Z2114,Z3493⟩,⟨Z630,Z1400,(R u109 Z2311 109),Z3789⟩,⟨Z806,(R u34 (R u1 Z1669 1) 34),(R u119 Z2632 119),Z3934⟩⟩,⟨⟨⟨Z287,Z4030,Z287,Z287⟩,Z1021,(R u7 Z1965 7),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z532,Z4107,Z532,Z532⟩,Z1260,(R u98 Z2161 98),Z3572⟩,⟨(R u109 Z660 109),Z1428,(R u126 (R u109 Z2361 109) 126),Z3848⟩,⟨Z822,Z1746,Z2691,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3976 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),Z1799,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R Z400 u71 71),Z4053,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1115 82),Z2043,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z562,Z4139,Z562,Z562⟩,(R u18 Z1308 18),Z2230,Z3644⟩,⟨(R (R Z771 u71 71) u95 95),(R (R Z1494 u94 94) u95 95),(R (R Z2482 u111 111) u128 128),Z3903⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3994,(R Z139 u71 71),(R Z139 u71 71)⟩,Z949,(R u98 Z1840 98),Z2901⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,Z2063,Z3434⟩,⟨⟨Z608,(R Z4160 u117 117),Z608,Z608⟩,Z1381,Z2266,Z3745⟩,⟨Z788,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4017,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z983 18),(R u98 Z1932 98),Z2981⟩,⟨⟨(R Z510 u66 66),Z4092,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1223,(R u34 Z2131 34),Z3500⟩,⟨Z646,Z1404,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3800⟩,⟨Z810,(R u98 (R u65 Z1695 65) 98),(R Z2644 u123 123),Z3938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4035,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1051,(R (R Z2006 u71 71) u111 111),Z3112⟩,⟨⟨Z543,Z4111,Z543,Z543⟩,Z1268,(R (R Z2193 u47 47) u59 59),Z3579⟩,⟨Z671,Z1433,(R u126 Z2367 126),Z3860⟩,⟨Z826,Z1768,Z2696,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3981,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z910 82),(R u34 Z1811 34),(R u119 (R Z2855 u117 117) 119)⟩,⟨⟨(R Z404 u71 71),Z4058,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u7 Z1135 7),Z2047,Z3319⟩,⟨⟨Z588,Z4145,Z588,Z588⟩,(R u82 Z1328 82),Z2250,Z3680⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1498 u94 94) u125 125),(R Z2487 u128 128),Z3907⟩⟩,⟨⟨⟨Z173,Z4000,Z173,Z173⟩,Z961,Z1855,(R u61 Z2918 61)⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,(R u109 Z2091 109),Z3460⟩,⟨Z614,(R Z1391 u123 123),Z2270,Z3761⟩,⟨Z792,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4021,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R u98 Z1942 98),Z2995⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,Z1227,(R u98 Z2145 98),Z3539⟩,⟨(R u109 Z651 109),Z1412,Z2329,Z3826⟩,⟨Z814,(R u98 Z1730 98),Z2655,Z3944⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4039,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1072 u117 117),Z2019,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,Z1280,Z2205,Z3616⟩,⟨Z704,Z1439,(R u126 Z2371 126),Z3864⟩,⟨(R u18 (R u1 Z833 1) 18),Z1779,(R u61 Z2708 61),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3968,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z862 65) 82),Z1790,(R Z2778 u62 62)⟩,⟨⟨(R u7 Z320 7),(R Z4045 u117 117),(R u7 Z320 7),(R u7 Z320 7)⟩,(R u18 Z1087 18),Z2028,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z555,Z4122,Z555,Z555⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨(R Z721 u94 94),Z1446,(R (R Z2458 u47 47) u64 64),Z3896⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,Z924,(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4063,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u119 Z1168 119),Z2055,Z3327⟩,⟨⟨Z596,Z4150,Z596,Z596⟩,(R (R Z1363 u31 31) u59 59),Z2256,Z3703⟩,⟨Z781,Z1512,(R u34 (R u18 Z2551 18) 34),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z185,(R Z4008 u117 117),Z185,Z185⟩,Z967,(R u109 Z1893 109),Z2948⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,Z1213,(R u109 Z2103 109),Z3488⟩,⟨Z619,Z1397,Z2275,Z3774⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),Z2624,Z3931⟩⟩,⟨⟨⟨Z281,Z4027,Z281,Z281⟩,(R u82 Z1010 82),(R u98 Z1950 98),Z3015⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,Z1233,(R u98 Z2157 98),Z3559⟩,⟨(R u109 Z657 109),Z1425,(R u109 Z2357 109),Z3832⟩,⟨Z819,(R u98 Z1739 98),Z2681,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3973,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R Z900 u2 2) 18),Z1795,(R Z2802 u117 117)⟩,⟨⟨Z394,Z4050,Z394,Z394⟩,(R u82 Z1108 82),Z2039,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z559,(R Z4136 u117 117),Z559,Z559⟩,(R u18 Z1303 18),Z2226,Z3639⟩,⟨(R u7 Z735 7),(R u61 Z1457 61),Z2472,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,Z940,(R u98 Z1837 98),(R u119 Z2895 119)⟩,⟨⟨(R u1 Z426 1),Z4068,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1186,Z2060,Z3337⟩,⟨⟨Z600,Z4156,Z600,Z600⟩,Z1369,Z2261,Z3721⟩,⟨Z785,Z1617,(R u98 (R u82 Z2577 82) 98),Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4012,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z498,Z4089,Z498,Z498⟩,Z1217,(R u34 Z2122 34),Z3495⟩,⟨Z632,Z1401,(R u109 Z2320 109),Z3791⟩,⟨Z807,(R u98 (R u65 Z1689 65) 98),(R u119 Z2633 119),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z288,Z4031,Z288,Z288⟩,Z1023,(R (R Z1979 u47 47) u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z539,Z4108,Z539,Z539⟩,Z1262,(R u98 Z2163 98),Z3575⟩,⟨(R u109 Z663 109),Z1429,(R u126 (R u109 Z2363 109) 126),Z3849⟩,⟨Z823,Z1754,Z2692,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3977,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z906 82),(R u34 Z1800 34),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R Z401 u71 71),Z4054,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1121 82),Z2044,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨Z563,Z4142,Z563,Z563⟩,(R u82 Z1316 82),Z2231,Z3649⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2484 u111 111) u128 128),Z3904⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,Z951,(R u98 Z1841 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4073,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,Z2064,Z3437⟩,⟨⟨Z610,Z4162,Z610,Z610⟩,(R Z1388 u95 95),Z2267,Z3756⟩,⟨Z789,(R (R Z1631 u31 31) u64 64),Z2594,Z3922⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4018,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),(R u98 Z1936 98),(R Z2990 u62 62)⟩,⟨⟨Z512,(R Z4093 u117 117),Z512,Z512⟩,Z1224,(R u34 Z2134 34),Z3505⟩,⟨Z647,Z1406,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3813⟩,⟨Z811,(R u34 Z1720 34),Z2647,Z3940⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4036,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1057,Z2011,Z3113⟩,⟨⟨Z544,Z4112,Z544,Z544⟩,Z1273,(R (R Z2195 u47 47) u59 59),Z3602⟩,⟨Z677,Z1436,Z2368,Z3861⟩,⟨Z827,Z1769,Z2697,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z912 82),(R u34 Z1812 34),Z2859⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,(R (R Z1151 u31 31) u55 55),Z2051,Z3321⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,(R u82 Z1329 82),Z2252,Z3683⟩,⟨Z777,(R (R Z1499 u95 95) u125 125),Z2488,Z3909⟩⟩,⟨⟨⟨Z174,Z4003,Z174,Z174⟩,Z962,(R Z1877 u45 45),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z449 65),Z4077,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2093,Z3463⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),Z2271,Z3762⟩,⟨Z793,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4022,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R u98 Z1943 98),(R u126 Z2997 126)⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,Z1228,(R u98 Z2148 98),Z3540⟩,⟨Z652,Z1413,Z2342,Z3828⟩,⟨Z815,(R u98 Z1732 98),Z2664,Z3945⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4041,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1074 u117 117),Z2020,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,Z1282,Z2211,Z3617⟩,⟨Z706,Z1440,(R u126 Z2374 126),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,(R u61 Z2709 61),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z864 65) 82),Z1792,(R u126 Z2793 126)⟩,⟨⟨(R u7 Z360 7),Z4046,(R u7 Z360 7),(R u7 Z360 7)⟩,(R u18 Z1089 18),Z2029,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z556,Z4133,Z556,Z556⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨(R Z722 u94 94),Z1447,(R (R Z2459 u47 47) u64 64),Z3897⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3987,(R u65 Z116 65),(R u65 Z116 65)⟩,Z935,(R u98 Z1828 98),(R u119 Z2886 119)⟩,⟨⟨(R u1 Z421 1),Z4065,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1176 u71 71) u95 95),Z2056,Z3328⟩,⟨⟨Z597,(R Z4153 u117 117),Z597,Z597⟩,(R (R Z1364 u31 31) u59 59),Z2257,Z3706⟩,⟨Z782,Z1514,(R u34 (R u18 Z2557 18) 34),Z3914⟩⟩,⟨⟨⟨Z186,Z4009,Z186,Z186⟩,Z969,(R Z1901 u117 117),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z486,Z4085,Z486,Z486⟩,Z1214,Z2106,Z3489⟩,⟨Z620,Z1398,(R u109 Z2307 109),Z3784⟩,⟨Z804,(R u34 (R u1 Z1666 1) 34),(R u119 Z2626 119),Z3932⟩⟩,⟨⟨⟨Z282,Z4028,Z282,Z282⟩,(R u82 Z1011 82),Z1955,Z3071⟩,⟨⟨Z530,Z4105,Z530,Z530⟩,Z1235,(R u98 Z2158 98),Z3560⟩,⟨Z658,Z1426,(R u126 (R u109 Z2358 109) 126),Z3843⟩,⟨Z820,(R u98 Z1742 98),Z2682,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3974,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z901 82),Z1796,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z395,Z4051,Z395,Z395⟩,(R u82 Z1109 82),Z2041,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z560,Z4137,Z560,Z560⟩,(R u18 Z1305 18),Z2228,Z3641⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1466 61),Z2474,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,(R u98 Z1838 98),Z2897⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,Z2061,Z3339⟩,⟨⟨Z605,(R Z4158 u117 117),Z605,Z605⟩,Z1370,Z2262,Z3722⟩,⟨Z786,Z1623,(R u98 (R u82 Z2583 82) 98),Z3919⟩⟩,⟨⟨⟨Z194,Z4013,Z194,Z194⟩,(R u18 Z981 18),(R u34 Z1917 34),Z2965⟩,⟨⟨(R Z507 u66 66),Z4090,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1218,(R u34 Z2125 34),Z3496⟩,⟨(R Z643 u45 45),Z1402,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3792⟩,⟨Z808,(R u98 (R u65 Z1692 65) 98),Z2636,Z3936⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4032,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1027,(R u119 Z1987 119),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z541,(R Z4109 u117 117),Z541,Z541⟩,Z1265,Z2170,Z3577⟩,⟨(R u109 Z664 109),Z1430,(R u109 Z2364 109),Z3854⟩,⟨Z824,Z1763,Z2693,(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3978,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z907 82),(R u34 Z1802 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R Z402 u71 71),Z4056,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1126 u94 94),Z2045,Z3317⟩,⟨⟨Z564,(R Z4143 u117 117),Z564,Z564⟩,(R u82 Z1322 82),Z2233,Z3651⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3905⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3996,(R Z164 u2 2),(R Z164 u2 2)⟩,Z952,Z1850,Z2912⟩,⟨⟨(R u65 Z443 65),(R Z4074 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1197,Z2068,Z3439⟩,⟨⟨Z612,Z4163,Z612,Z612⟩,(R (R Z1389 u95 95) u123 123),Z2268,Z3758⟩,⟨Z790,Z1649,Z2604,Z3923⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4019,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z997 82),(R u98 Z1937 98),(R u126 Z2992 126)⟩,⟨⟨Z513,(R Z4094 u117 117),Z513,Z513⟩,Z1225,(R u34 Z2135 34),Z3506⟩,⟨(R u109 Z648 109),Z1407,(R (R u109 Z2327 109) u125 125),Z3817⟩,⟨Z812,(R u34 Z1723 34),Z2652,Z3942⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4037,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1063,Z2013,Z3117⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,Z1274,(R (R Z2196 u47 47) u59 59),Z3613⟩,⟨Z690,Z1437,(R u126 Z2369 126),Z3862⟩,⟨Z829,Z1770,Z2699,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z914 82),(R u34 Z1813 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z406,(R Z4060 u117 117),Z406,Z406⟩,Z1156,Z2052,Z3323⟩,⟨⟨Z591,Z4147,Z591,Z591⟩,(R u82 Z1334 82),Z2253,Z3684⟩,⟨Z778,Z1501,Z2513,Z3910⟩⟩,⟨⟨⟨Z175,Z4004,Z175,Z175⟩,Z963,(R u109 Z1880 109),(R u61 Z2929 61)⟩,⟨⟨(R u65 Z450 65),Z4079,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1210,Z2094,Z3464⟩,⟨Z616,(R (R Z1393 u95 95) u123 123),Z2272,Z3763⟩,⟨Z794,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3927⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4023,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1007 82),(R u98 Z1944 98),(R u126 Z2998 126)⟩,⟨⟨Z524,Z4098,Z524,Z524⟩,Z1230,(R u98 Z2151 98),Z3542⟩,⟨(R u109 Z653 109),Z1421,Z2344,Z3829⟩,⟨Z816,(R u98 Z1735 98),Z2665,Z3946⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4042,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1075 u117 117),Z2021,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z550,(R Z4119 u117 117),Z550,Z550⟩,Z1285,(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨Z715,Z1441,(R u126 Z2375 126),Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1781,(R u61 Z2717 61),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
