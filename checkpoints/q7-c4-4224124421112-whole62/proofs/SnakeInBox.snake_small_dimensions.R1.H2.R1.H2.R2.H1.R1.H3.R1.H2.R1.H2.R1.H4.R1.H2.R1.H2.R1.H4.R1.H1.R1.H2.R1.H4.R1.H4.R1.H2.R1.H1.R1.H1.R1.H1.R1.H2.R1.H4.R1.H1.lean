import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136355683172466) (lf 548871) (lf 548871)) (lf 62126769446953) (lf 16443416787) (lf 3162407)) (node (lf 114910844690577) (lf 11511308765289750265880) (lf 138553297895580) (lf 9664503824)) (node (lf 1269787) (lf 106115490054304) (lf 1941613) (lf 13087653934)) (node (lf 56628540203047) (lf 6241787981) (lf 139104664576213) (lf 15435874371))) (node (node (lf 4765048839) (lf 63225878437907) (lf 53332287348821) (lf 3227973)) (node (lf 12013723795) (lf 33539064422427) (lf 128658297348290) (lf 10201251864)) (node (lf 33537319477275) (lf 1646787) (lf 131957302051020) (lf 12214452278)) (node (lf 3825606697) (lf 5436465227) (lf 136905641238745) (lf 15435874382))) (node (node (lf 352267) (lf 1548473) (lf 136903762026649) (lf 3318163)) (node (lf 30238247673875) (lf 35738222026781) (lf 127558852821158) (lf 13087506460)) (node (lf 18143888220177) (lf 109964519030918) (lf 132506990739632) (lf 12482986042)) (node (lf 102266259726474) (lf 62128917192721) (lf 139104664527069) (lf 827482))) (node (node (lf 112159850864778) (lf 101717107957927) (lf 53332555817045) (lf 3342709)) (node (lf 1253401) (lf 139100906021021) (lf 136904835915977) (lf 548899)) (node (lf 12953329817) (lf 14564270217) (lf 134156727894226) (lf 126456722931776)) (node (lf 97318524510375) (lf 102158438020455122562727954) (lf 3162383) (lf 16107044965)))) (node (node (node (lf 1204359) (lf 132504104607919) (lf 16443482325) (lf 3309867)) (node (lf 936845490254913676) (lf 16711622839) (lf 53332555735073) (lf 133050571571216)) (node (lf 50031738707987) (lf 1597507) (lf 68726792478797) (lf 11677728814)) (node (lf 88859811120682653817520134) (lf 3984911095072614334476) (lf 16980582645) (lf 16107044931))) (node (node (lf 13355901063) (lf 12282388627) (lf 66526963769431) (lf 3162439)) (node (lf 14161436819) (lf 32989308600346) (lf 860261) (lf 126454038577176)) (node (lf 121506840682651) (lf 1745097) (lf 62129722695761) (lf 12214640694)) (node (lf 32438747504683) (lf 1712209) (lf 136905573990584) (lf 16643981390))) (node (node (lf 5033517067) (lf 2007229) (lf 136354006204568) (lf 3309923)) (node (lf 47832446984211) (lf 68723570860061) (lf 66528037642343) (lf 10469769244)) (node (lf 53328528777233) (lf 7047028807) (lf 64329148555347) (lf 128655343566906)) (node (lf 4094009387) (lf 131955422757064) (lf 139104597409980) (lf 16241279066))) (node (node (lf 5301985297) (lf 101167352135830) (lf 68725718605901) (lf 83572547584016)) (node (lf 48932092911641) (lf 16980091037) (lf 136355549880520) (lf 737315)) (node (lf 106113677893777) (lf 58829174317131) (lf 133605831098546) (lf 136352327729216)) (node (lf 11745444006) (lf 133055068520594) (lf 3293463) (lf 128658296356966)))) (node (node (node (lf 1597587) (lf 131954281685166) (lf 48934106587207) (lf 3309875)) (node (lf 3422740499) (lf 12953526425) (lf 53332488618016) (lf 10200834072)) (node (lf 10537361547) (lf 811075) (lf 110016824881924623630630956) (lf 131953073193006)) (node (lf 127005875298439) (lf 13758980237) (lf 66528306077785) (lf 16643981379))) (node (node (lf 110510650499207) (lf 16308920467) (lf 66526426882073) (lf 3342667)) (node (lf 117108257235091) (lf 102816351084699) (lf 57731273482279) (lf 136349643374616)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 62129655578672) (lf 133053121708086)) (node (lf 58827831894059) (lf 62127843434569) (lf 68727329366109) (lf 827478))) (node (node (lf 11476885643) (lf 31339772796967) (lf 51133398212635) (lf 3342697)) (node (lf 10268893331) (lf 11658630518499585654812) (lf 66527500754985) (lf 131951865233436)) (node (lf 53330676293657) (lf 14027399367) (lf 63779392733266) (lf 138550948364346)) (node (lf 7315267629) (lf 63227757764691) (lf 3162371) (lf 15435874400))) (node (node (lf 1216014781417340934) (lf 35737953558569) (lf 68725987057741) (lf 102264245534736)) (node (lf 101715094462601) (lf 35738221944865) (lf 59380809351210) (lf 16107044899)) (node (lf 417827) (lf 99740291179273090748661770) (lf 68727329415253) (lf 704579)) (node (lf 35737416622121) (lf 7852433491) (lf 3293473) (lf 138553901154406)))) (node (node (node (lf 319495) (lf 1466419) (lf 48384350765078) (lf 3326269)) (node (lf 5570453523) (lf 1116998273120780440) (lf 106993846205060452603936802) (lf 105563317338136)) (node (lf 12550627475) (lf 1859779) (lf 139104396091627) (lf 102266795671606)) (node (lf 126456052375686) (lf 15906611405) (lf 66528238960728) (lf 704590))) (node (node (lf 109961364447366) (lf 1515699) (lf 53332287234073) (lf 3293523)) (node (lf 14295441557) (lf 103366643761306) (lf 56631426072614) (lf 100066027552796)) (node (lf 1319063) (lf 98530627489893313900199942) (lf 132507057856689) (lf 12482797626)) (node (lf 102816082649227) (lf 62128917192781) (lf 68727262249052) (lf 16241279062))) (node (node (lf 9887652997286160605194) (lf 30790016974886) (lf 50583642456090) (lf 3342701)) (node (lf 100615582834823) (lf 106115557187741) (lf 108807751456828358694338600) (lf 11677319203)) (node (lf 10805813401) (lf 14564335817) (lf 134706483716307) (lf 12885606464)) (node (lf 3288719403) (lf 63227757748243) (lf 3293443) (lf 16643981408))) (node (node (lf 97316510998665) (lf 66524279136281) (lf 139103053717661) (lf 9664315408)) (node (lf 7969822190145161576596) (lf 35738154827808) (lf 129758144512202) (lf 100067235512366)) (node (lf 30239724216359) (lf 1679437) (lf 13724936103172250566740) (lf 786499)) (node (lf 62125695688721) (lf 7852499029) (lf 3227941) (lf 138554169589866))))) (node (node (node (node (node (lf 548875) (lf 138554706460786) (lf 548875) (lf 548875)) (lf 62126769446929) (lf 14295916693) (lf 3211559)) (node (lf 792721505079361672) (lf 11511308769138242289688) (lf 138553297830044) (lf 126453501706256)) (node (lf 32437539397651) (lf 106115489988768) (lf 68727060930667) (lf 11677581358)) (node (lf 56628540137479) (lf 7315529805) (lf 16980549875) (lf 15436636262))) (node (node (lf 11208302727) (lf 11289920813158002606098) (lf 66526426882133) (lf 3260741)) (node (lf 14161207443) (lf 32439015923739) (lf 133056343859394) (lf 10201284632)) (node (lf 51129505521691) (lf 1679555) (lf 138554371817676) (lf 12214517814)) (node (lf 7046832169) (lf 5436465223) (lf 136905641238713) (lf 15704342606))) (node (node (lf 614411) (lf 1515669) (lf 136903761928345) (lf 3162467)) (node (lf 47830433718291) (lf 68723839311931) (lf 127558852591782) (lf 10469621788)) (node (lf 35736342732825) (lf 1646665) (lf 132506990543024) (lf 12483035194)) (node (lf 128654538793098) (lf 101553901350691461164236816) (lf 139104664527037) (lf 15435874394))) (node (node (lf 112160656171146) (lf 101717107859607) (lf 53332555817037) (lf 3252619)) (node (lf 31338296188951) (lf 12953559197) (lf 136905372803273) (lf 1597475)) (node (lf 12953329809) (lf 15638012041) (lf 134156727894194) (lf 128655746220096)) (node (lf 96768768688294) (lf 133604958691475) (lf 3326223) (lf 16241279077)))) (node (node (node (lf 1597575) (lf 132503030849681) (lf 14832803989) (lf 3244337)) (node (lf 936845490254913672) (lf 106115288719513) (lf 53332287299617) (lf 136349106503696)) (node (lf 50031738707979) (lf 581699) (lf 68726792478765) (lf 11677769774)) (node (lf 100617059360903) (lf 14027432139) (lf 16712114389) (lf 16107724912))) (node (node (lf 13356032135) (lf 16308953267) (lf 53332287348761) (lf 3211591)) (node (lf 7748434236364146507923) (lf 32438948806682) (lf 893029) (lf 128653061865496)) (node (lf 121506572230797) (lf 1745101) (lf 62129722695729) (lf 126456051843126)) (node (lf 58827026571307) (lf 53331750412365) (lf 136904768684216) (lf 16912449614))) (node (node (lf 10403029131) (lf 2007189) (lf 136354006106264) (lf 3342691)) (node (lf 47832446984199) (lf 35738221912093) (lf 62129454243913) (lf 10469810204)) (node (lf 53330676293661) (lf 5973352521) (lf 64329148555315) (lf 131953878499386)) (node (lf 7315234859) (lf 114912656949392) (lf 139104597278908) (lf 16643981402))) (node (node (lf 5301985291) (lf 101167352037526) (lf 68725718605853) (lf 85771570872336)) (node (lf 84122774184073) (lf 1581121) (lf 1925227) (lf 786467)) (node (lf 106113677861009) (lf 58829979639883) (lf 2007157) (lf 138551351017536)) (node (lf 1450033) (lf 1744981) (lf 3326231) (lf 131956831289446)))) (node (node (node (lf 106662426919046) (lf 131953275027600) (lf 48934106587159) (lf 3277113)) (node (lf 5570224147) (lf 16711688377) (lf 53332220182560) (lf 95667712540696)) (node (lf 12550643867) (lf 1630403) (lf 110016382146554406048989228) (lf 133052584837166)) (node (lf 100067236438150) (lf 14832771277) (lf 66528306077753) (lf 16644595832))) (node (node (lf 110511187370119) (lf 133603213631667) (lf 66526963769429) (lf 3244369)) (node (lf 10537312403) (lf 846779546229620890) (lf 57181517660230) (lf 138548666662936)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 62129655382064) (lf 136351656640566)) (node (lf 58827026554891) (lf 62128917192783) (lf 68727329366077) (lf 15435874390))) (node (node (lf 13624369291) (lf 31339772796951) (lf 50033349713947) (lf 3178861)) (node (lf 100615582834835) (lf 11658900734477227884572) (lf 66528037642313) (lf 133051376877596)) (node (lf 53330676293649) (lf 14564270279) (lf 63779392733234) (lf 12885450816)) (node (lf 7315365933) (lf 63228026200147) (lf 3187075) (lf 15704342624))) (node (node (lf 1187857) (lf 35737953558553) (lf 53332555702301) (lf 105562780467216)) (node (lf 119307280507017) (lf 35737953509409) (lf 59380809154602) (lf 16241279011)) (node (lf 811043) (lf 99740291233316286277107722) (lf 68727597867093) (lf 1597526)) (node (lf 62125695688745) (lf 6241853525) (lf 3326241) (lf 131957099724906)))) (node (node (node (lf 581639) (lf 32439284424723) (lf 48384350666774) (lf 3350935)) (node (lf 10134659219) (lf 1531963) (lf 106994141352965631956762658) (lf 10201096216)) (node (lf 12550627467) (lf 598083) (lf 132507057873101) (lf 105565330604086)) (node (lf 3288670247) (lf 14832738445) (lf 66528238960696) (lf 737358))) (node (node (lf 1138699) (lf 1548467) (lf 66526963769369) (lf 3178841)) (node (lf 14295474325) (lf 102816283967642) (lf 128108608643239) (lf 102265050841116)) (node (lf 1269911) (lf 98531217785703672605851654) (lf 132507057660081) (lf 13087752250)) (node (lf 129205167055019) (lf 53331750395921) (lf 68727262249020) (lf 16643981398))) (node (node (lf 86321394720907) (lf 30790016974870) (lf 50583642390554) (lf 3285391)) (node (lf 12282159251) (lf 139101174472891) (lf 108807751488355205353373736) (lf 12214255651)) (node (lf 10805813393) (lf 15638077641) (lf 134706483716275) (lf 12885639232)) (node (lf 3288719399) (lf 63228026183699) (lf 3326211) (lf 16912449632))) (node (node (lf 114908697043081) (lf 35737953443865) (lf 139103053652125) (lf 9664380944)) (node (lf 7969822186296669536392) (lf 35737886392352) (lf 129758144512170) (lf 102266258800686)) (node (lf 56628003282983) (lf 5436448843) (lf 139104933028083) (lf 1597536)) (node (lf 35737416605713) (lf 7852433429) (lf 3260709) (lf 133057014022256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138555109113976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 91882494649641645356941328) (lf 14832836821) (lf 3326247)) (node (lf 936836693155217544) (lf 12953526455) (lf 53332555800657) (lf 128652524994576)) (node (lf 32437539397643) (lf 106115221553312) (lf 62129722712141) (lf 11677646894)) (node (lf 88858040197222780681601030) (lf 5436448781) (lf 16443662549) (lf 15704342595))) (node (node (lf 13355786375) (lf 11289920815357025861650) (lf 48934106603545) (lf 3293509)) (node (lf 12013756563) (lf 32989308665898) (lf 133056612294850) (lf 10201333784)) (node (lf 3394471143134332141588) (lf 1745091) (lf 138554573168844) (lf 12214550582)) (node (lf 7046897705) (lf 5302214727) (lf 136905574121688) (lf 16107044942))) (node (node (lf 2885902347) (lf 2007225) (lf 136354006204616) (lf 3228003)) (node (lf 47830433718279) (lf 33539064438813) (lf 127008761233574) (lf 10469687324)) (node (lf 53328528777241) (lf 5436416071) (lf 132506722107568) (lf 12483076154)) (node (lf 128655344099466) (lf 132505178579089) (lf 139104127525053) (lf 15704342618))) (node (node (lf 3154255883) (lf 100617327796375) (lf 68725987057755) (lf 3187075)) (node (lf 48930482233367) (lf 16980123837) (lf 131957033582792) (lf 639011)) (node (lf 88521223381137) (lf 1663051) (lf 134156727763122) (lf 131954281152576)) (node (lf 11812593834) (lf 133055135768770) (lf 3162391) (lf 16643981413)))) (node (node (node (lf 1204363) (lf 132504104607889) (lf 16443416725) (lf 3326257)) (node (lf 1204243) (lf 136902151184567) (lf 53332488683600) (lf 138548129792016)) (node (lf 10404224881745549475850) (lf 614467) (lf 68727060930637) (lf 126455514972206)) (node (lf 127005875364007) (lf 14832738507) (lf 16980549845) (lf 16241279043))) (node (node (lf 891803995751907463) (lf 12550824083) (lf 66526426882121) (lf 3342663)) (node (lf 86321931657363) (lf 103916399648939) (lf 958565) (lf 131951596797976)) (node (lf 6936696433977169445004) (lf 116561924391106) (lf 62129454063665) (lf 128655075131446)) (node (lf 58827831877675) (lf 62127843434573) (lf 1121530463204868280) (lf 737366))) (node (node (lf 11476770955) (lf 1098981675520901268) (lf 51133398278219) (lf 3211625)) (node (lf 10256632912558071889926) (lf 68723839311917) (lf 62129454243881) (lf 126454307012636)) (node (lf 35736342700049) (lf 7047094345) (lf 64329148424243) (lf 133053390143546)) (node (lf 4094042157) (lf 1728595) (lf 139104060407996) (lf 16912449626))) (node (node (lf 5301985287) (lf 100617260679318) (lf 68725987057749) (lf 95667175669776)) (node (lf 119307280507029) (lf 35738222010417) (lf 59930565173291) (lf 15435874339)) (node (lf 319523) (lf 50033081278475) (lf 68727597867123) (lf 639043)) (node (lf 35737416622125) (lf 5973385299) (lf 3244315) (lf 133056342933606)))) (node (node (node (lf 1105927) (lf 1080969475564880016) (lf 48934106488855) (lf 3309881)) (node (lf 3422773267) (lf 16711622809) (lf 1859683) (lf 100065759117336)) (node (lf 102814874558611) (lf 1663171) (lf 110016824868412175078228012) (lf 136351119769646)) (node (lf 126456052433063) (lf 15906513101) (lf 66528305946681) (lf 16912449603))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 53332287332377) (lf 3162451)) (node (lf 10537345173) (lf 103366643826858) (lf 57181517660198) (lf 10469269532)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 62129386946608) (lf 138550679928886)) (node (lf 58827831861259) (lf 53331750412305) (lf 68727329235005) (lf 15704342614))) (node (node (lf 13624500363) (lf 31339772698647) (lf 50583642456138) (lf 3244397)) (node (lf 10268893319) (lf 11658900736126696652828) (lf 66528037642281) (lf 136349911810076)) (node (lf 10625612834976674545680) (lf 15638012103) (lf 63779392602162) (lf 13087801408)) (node (lf 1433647) (lf 63228026216531) (lf 3195139) (lf 16107044960))) (node (node (lf 5436088337) (lf 66524816023607) (lf 68725987057693) (lf 9664225296)) (node (lf 6789122479188201341064) (lf 35738154893360) (lf 58830449360938) (lf 16643981347)) (node (lf 1315106069726691362) (lf 129206375243915) (lf 13724918087124272316500) (lf 737347)) (node (lf 35737416622097) (lf 7852466261) (lf 3178789) (lf 133056611369066)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 47834259308566) (lf 3178821)) (node (lf 10403094675) (lf 33539064487979) (lf 106994141370980030466244642) (lf 13087473688)) (node (lf 837755303000948874) (lf 630851) (lf 139104127639757) (lf 12214362166)) (node (lf 3825541159) (lf 15906480269) (lf 66528238829624) (lf 786510))) (node (node (lf 1812045835) (lf 1466517) (lf 103972048106303450790821912) (lf 3211609)) (node (lf 954848893111279762) (lf 1548349) (lf 128108608413863) (lf 105563585773596)) (node (lf 10738679958) (lf 98531217821732469624815622) (lf 132506789224625) (lf 12482887738)) (node (lf 129204361715851) (lf 62128917192777) (lf 68727262117948) (lf 16912449622))) (node (node (lf 112709673787531) (lf 30790016876566) (lf 50033282596890) (lf 3277173)) (node (lf 12282159239) (lf 12685107357) (lf 136905372803303) (lf 12482723875)) (node (lf 12953329821) (lf 14027399305) (lf 134706483585203) (lf 12885688384)) (node (lf 3154468903) (lf 102157552558725185994768402) (lf 3350935) (lf 15435874405))) (node (node (lf 114910844559501) (lf 66524816023593) (lf 138553297895628) (lf 9664413712)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 129758144315562) (lf 105564793733166)) (node (lf 56628540153895) (lf 6241755211) (lf 136905641320661) (lf 827459)) (node (lf 62126769446957) (lf 14564368595) (lf 3309861) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 106114751783057) (lf 16443449557) (lf 3162411)) (node (lf 936845489248239752) (lf 12416639129) (lf 53332555800609) (lf 131951059927056)) (node (lf 50031738724379) (lf 869298094524989600) (lf 62129722712109) (lf 11677679662)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 139104933028053) (lf 15705071722))) (node (node (lf 11208417415) (lf 12550856883) (lf 53332287348809) (lf 3342661)) (node (lf 14161240211) (lf 32989308665882) (lf 827491) (lf 10201374744)) (node (lf 3394471143134332141580) (lf 1679561) (lf 1974385) (lf 12214599734)) (node (lf 1400875) (lf 43985767317574) (lf 136905574121656) (lf 16241279054))) (node (node (lf 5033385995) (lf 1548437) (lf 119311240331416) (lf 3260771)) (node (lf 47832447000599) (lf 68723570860077) (lf 1908841) (lf 10469720092)) (node (lf 35736342732817) (lf 5973286983) (lf 1990771) (lf 126456320278586)) (node (lf 1053944579064422538) (lf 132505178546321) (lf 139104597410012) (lf 16107044954))) (node (node (lf 5301739527) (lf 101167352135846) (lf 53332555816989) (lf 3219847)) (node (lf 48932092846103) (lf 139101174472861) (lf 136355080093896) (lf 704547)) (node (lf 106113677893785) (lf 50033081294923) (lf 1099011914909499570) (lf 133053792796736)) (node (lf 11812593830) (lf 116562394103954) (lf 3211543) (lf 16912449637)))) (node (node (node (lf 1597579) (lf 105564995960976) (lf 9003002018649834406036) (lf 3162419)) (node (lf 1812127763) (lf 136901614297241) (lf 53332488683552) (lf 85772107743256)) (node (lf 10537361555) (lf 680003) (lf 68727060930605) (lf 128654538260526)) (node (lf 127005338427527) (lf 15906480331) (lf 2039929) (lf 16241942642))) (node (node (lf 84122371432583) (lf 16308986035) (lf 48934106505241) (lf 3162443)) (node (lf 10268876947) (lf 103916399583387) (lf 1892455) (lf 133051108442136)) (node (lf 8117288054694580748428) (lf 1630279) (lf 62129655578704) (lf 131953610063926)) (node (lf 32438747488267) (lf 53331750412361) (lf 2072701) (lf 786518))) (node (node (lf 13624254603) (lf 1499191) (lf 51133398278171) (lf 3309929)) (node (lf 10256777027746147745798) (lf 68723839311901) (lf 66527500755017) (lf 128653330300956)) (node (lf 53328528744465) (lf 7047159881) (lf 63228563054643) (lf 136351925076026)) (node (lf 3288702989) (lf 50033618231379) (lf 1139544861982818492) (lf 827488))) (node (node (lf 1215997189231296518) (lf 1515577) (lf 53332555767837) (lf 100065222246416)) (node (lf 119307817394327) (lf 35738222010401) (lf 59380809351242) (lf 15704342563)) (node (lf 352291) (lf 58829174300683) (lf 66528306159701) (lf 1597518)) (node (lf 26941189365777) (lf 6241820755) (lf 3326235) (lf 136354877866086)))) (node (node (node (lf 188423) (lf 131954281685136) (lf 48384350765126) (lf 3277117)) (node (lf 5570256915) (lf 136902151184537) (lf 63229100089443) (lf 102264782405656)) (node (lf 102814874558603) (lf 1728707) (lf 110016824881924623227781164) (lf 138550143057966)) (node (lf 126455515504774) (lf 14027432077) (lf 66527500640313) (lf 16913031292))) (node (node (lf 109960827576454) (lf 133603213598867) (lf 66526963769417) (lf 3277139)) (node (lf 117108525703317) (lf 103366643826842) (lf 57181517430822) (lf 95667980976156)) (node (lf 1319067) (lf 47834057990151) (lf 132507057856721) (lf 105565599039546)) (node (lf 90067113590792198824411146) (lf 62127843434513) (lf 68726792364093) (lf 16107044950))) (node (node (lf 909820593553113227) (lf 30239992635415) (lf 414381199000682522) (lf 3309933)) (node (lf 12282175639) (lf 12953559227) (lf 108807456308923179341512744) (lf 138548935098396)) (node (lf 10625756950164750401552) (lf 13490512009) (lf 63228495937586) (lf 12885540928)) (node (lf 26941189349415) (lf 50033618214931) (lf 3227907) (lf 16241279072))) (node (node (lf 5436219409) (lf 66524279136297) (lf 105181121517887267174711324) (lf 13087408144)) (node (lf 7969714099905612644488) (lf 35738154893344) (lf 130307900334251) (lf 16912449571)) (node (lf 1368103) (lf 112163810721930) (lf 13724936101522781798484) (lf 1597530)) (node (lf 62126769446959) (lf 5973385237) (lf 3195173) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 63225610002451) (lf 1777753) (lf 3195205)) (node (lf 10403111059) (lf 33539064487963) (lf 133606435250403) (lf 10201186328)) (node (lf 1286173) (lf 11953940565911115726914) (lf 139104396091597) (lf 13087719478)) (node (lf 7046766631) (lf 44535523139655) (lf 66527433523256) (lf 827470))) (node (node (lf 221195) (lf 2007219) (lf 103972048137830297449857048) (lf 3244381)) (node (lf 1237015) (lf 35738222026797) (lf 127558852821190) (lf 10469531676)) (node (lf 1318945) (lf 126457260597442) (lf 132506990739664) (lf 12482953274)) (node (lf 129205167022219) (lf 53331750363153) (lf 68726725247036) (lf 786522))) (node (node (lf 112710479126669) (lf 30239925518358) (lf 1810525) (lf 3309941)) (node (lf 819738705199775878) (lf 16980091067) (lf 132506789404873) (lf 12885426211)) (node (lf 10805780625) (lf 15638143177) (lf 133605898215603) (lf 12885729344)) (node (lf 26391433527334) (lf 102158438002440724053245970) (lf 3244301) (lf 15704342629))) (node (node (lf 114910844559497) (lf 66524816023577) (lf 121510263619740) (lf 9664462864)) (node (lf 7969822190145161560200) (lf 106115490054320) (lf 129207784521898) (lf 11677491246)) (node (lf 30239724199943) (lf 7315497035) (lf 16712114419) (lf 1597541)) (node (lf 35737416572945) (lf 14832804051) (lf 3326245) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf2403c4ab0a29 0x19ca0fcc1f90406 0x20260fc866d03ee 0x1ea4405c3b3074d) (w 0xcb2406c7fd0fb2 0x13243ec480f86b2 0x127c25f48118fa2 0x205626485989027)) (q (w 0x205e3f583c10d05 0x5d431286410bf9 0x198c32a4819863e 0x5d428a85f91037) (w 0x145440d8620903b 0x6ec0f44515863e 0x207e0d382b89037 0x208606c818b04d5))) (q (q (w 0x1b42411c1f705f5 0x9a2412c7c708ce 0x5dc1364827817e 0x10a424948298972) (w 0x20b62cb85349057 0x4a417c2fb0926 0x19943074831846e 0x5d411185f50c1f)) (q (w 0x20ce13a82588447 0x14c241ac2c305e9 0xe241bc1f309aa 0x146429f48398046) (w 0x20f62bd85649077 0x20fe3b582d90ea1 0x20fc17382e10e6d 0x21063b98012907f)))) (q (q (q (w 0x4a421c7770025 0x1d5400948458f2e 0x21263bd8012908f 0x4a425c73b0025) (w 0x9d43dd484d8e3e 0x9b2427c7590e46 0x10a43994851831a 0x1f62429c7270e46)) (q (w 0x2156393875d04ea 0xc7a42bc28f04d1 0x17742ff48598c3a 0x15ec2d445dd82ea) (w 0x216e2bf85a88bff 0x217615b80510569 0x1f9242fc4290e9d 0x2122430c4a90b36))) (q (q (w 0x210a431c7090372 0xbfa432c11b0232 0x15ec2b148678412 0x21ae24f84fa90d3) (w 0x1ffa436c18d03cd 0x1692437c7f109ba 0x13743d948718af6 0x147c2a148738f6e)) (q (w 0x21de12485a890eb 0x21e60c6823b04cd 0x7a243dc18d0985 0xf543e1487d831a) (w 0xb0436b487f8fda 0xb3c17c48818586 0x1b4c160874c9107 0x1d6c1ea8766910b))))) (q (q (q (q (w 0xc4c18c84c4910f 0x222e26484b69113 0x1f4a446c76f0025 0x6e40f2488f892e) (w 0x15041ad84e69123 0xd7c2a248938a86 0x10a438a489586b2 0x11ac3df48978e0a)) (q (w 0x149244cc6c90fb6 0x6c4154489b872a 0xbea44fc2c9113b 0x7ac0f348a183ea) (w 0x229602680829147 0xad2453c5010a81 0xada454c1a70432 0x1742455c2390482))) (q (q (w 0x142fa88ad8cca 0x6ac0d988af82ea 0x22c6263859a8357 0x1672459c56f0b39) (w 0x5dc25c48b58876 0x22e61b08036916f 0x17462e985d10009 0x174e06e80db0025)) (q (w 0x155245dc56b0b75 0x8c0f348bd8ada 0x9cc13a86b0917f 0x1be413a86fc9183) (w 0x23162b685bc9187 0x12e2463c2791169 0x14c27f48c98302 0x9d417d405380a2)))) (q (q (q (w 0x233628c84fa9197 0x171a467c56b0aa5 0x6ec0f248d18ad6 0x15ac15e85ca91a7) (w 0x235e1e0853491ab 0x1e4a46cc5190b8d 0x155a46dc75504ea 0x140446848dd843a)) (q (w 0x237e2b585ca91a3 0x9242e348e188be 0x87415348e38b9a 0x239e0d884f291cb) (w 0x213c13c81610d41 0x14042e648e9849e 0x23b626f853e91d7 0x18d2477c5010a7d))) (q (q (w 0x131c25946358cca 0x18be332862e91e3 0x1eaa479c0c70d49 0x131c2cf48f58ada) (w 0x172a47cc54511ef 0x161c2e548fb85b6 0x1c440fa868691fb 0x24060ea81f711ff)) (q (w 0x97247fc80911fd 0x140c2df490382ee 0x241e13c8768920b 0x1af2484c5030a65) (w 0x1014196490b8592 0x243e02881e4921b 0x14fa488c0690ead 0x864136491389ce)))))) (q (q (q (q (q (w 0x245e1ff832c922b 0x24662d282450b55 0xaea48dc4310b39 0x131c2d5491d8432) (w 0x248627285a4923f 0x4a491c1bd03d1 0x90418149258d3a 0x22b430e4927860a)) (q (w 0x22ba30ec31f000a 0x12542b148ad8436 0x24ae119826c9253 0xaea496c4c70b4d) (w 0x21dc180492f8466 0x24c620385c690ef 0x24ce3d681070d89 0x120a49ac3530681))) (q (q (w 0x124a240c4810656 0x10242b044838782 0x24e62e58716926f 0x9a249dc2330ad1) (w 0x15b42ce42298452 0x24fe2328454927b 0x18724a0c3d508b1 0x130a4a1c36706da)) (q (w 0x16a24a2c35b06a2 0xb3c17b49478482 0x1c941ea87229293 0x253628184ee9297) (w 0x253e01283570071 0xc024a8c4dd0a89 0xe8422d495382ce 0xf5c1e7861c92ab)))) (q (q (q (w 0x2566263854492af 0x9fc17d859f03d6 0x25761b584f492b7 0x257e11f82490569) (w 0x2586264843b0b3d 0x16fa4b1c46508b5 0xef4297496585e2 0x8fc2b449678996)) (q (w 0x8ac2b149698ac2 0x127c2c2856092d7 0x834172852492db 0x96a4b7c301060a) (w 0x31c20d49718432 0x1c1437c869312e7 0x25de0af813c92eb 0x25dc4bcc0bf0835))) (q (q (w 0xcd44ba80370e0a 0x1c343848705112e 0x25d62c7870312da 0x1c1419a843112e5) (w 0x1be44b6870d0d26 0x21429d83c892f7 0x3d24bec05b0106 0x1bf435b8291016e)) (q (w 0x124c09f81530292 0x1c244bb866d076a 0x1c2419a889712f2 0x1c344ba897b0e0a) (w 0x25d62c7870312da 0x1904324849d0965 0x25ee11c85a892f3 0x25fe26382390b4d))))) (q (q (q (q (w 0x106c22080c70d25 0x107c38283351303 0x1be42be856512f6 0x25d438a49838e1a) (w 0x25d64b687031306 0x25ba4c2c3b30a5d 0x107c4c049878522 0x1be42be856512f6)) (q (w 0x2626233848e9303 0x262e08887070d6e 0x52c33689870df9 0x1a4c08886b70292) (w 0x1ada4c3c13f018e 0x106a4c6c1450222 0x1c1444b898b130e 0x1c1419a89810e12))) (q (q (w 0x1c0c4ba86f90656 0x124a4bac96d0e1a 0xecc3884981875e 0x119438b85190926) (w 0x25f435b4987891e 0x4fc0a781450cda 0x1a4c01c8707130e 0x25ec20f84410e12)) (q (w 0x1c0c195857d0aca 0x263e4c3870292fb 0x1c1a4c8c45f091d 0x263e3848897131e) (w 0x106c4c9c0bf0279 0x1c343828703066a 0x263c3848897027e 0x25f64b6897d131f)))) (q (q (q (w 0x1a4c4c689870e0d 0x25ec20f84410e12 0x262a4cac57d0aca 0x25ba4c5c709112e) (w 0x52c33686fd0516 0x1a4c08886b70292 0x262c384813f131a 0xcac4be8703132a)) (q (w 0xcd420d497592ea 0x1a4c063870312fb 0x25ec386841f0882 0x15842b28705093e) (w 0x11942dc498b8afa 0x265623a848e931b 0x1c5c384898d0e0d 0x265e2b2856b0b02))) (q (q (w 0x4c280898f014a 0x262e4c5870112ea 0x15a427f88310381 0x1be411a8996931f) (w 0x14044c7849f1316 0x262e38089750026 0xcac4c5870106ed 0xb8435b497592ea)) (q (w 0x262e23284670e2e 0x25ba49cc4651272 0x54433686fd051a 0x1c224b7c13f029e) (w 0x25bc3838703130e 0x1a4c38189830e12 0x15944bd841f0882 0x123a4b7c32b0afa))))))) (q (q (q (q (q (q (w 0x117c49c498388ca 0x189e313831e9273 0x263438b498f8756 0x116a4c6c56b0b02) (w 0x15924cbc3a70912 0xbc07a49998456 0x54405f866d0d26 0xc0437e841b02a6)) (q (w 0x8f411d8987027e 0x1c1c4c685650472 0x1c0c38283350a02 0x25d44b78709112e) (w 0xac260496f8e1a 0x25b64b6896e92eb 0x20c24b7c4c90965 0x5442474987837e))) (q (q (w 0x266e14785a8931b 0x9aa4cec2c9054d 0x14ca4cfc02b0052 0x8fc2b049a18766) (w 0x1c444bf852e9347 0x1c54264852e92ff 0x156c38183b312fe 0x140438687111346)) (q (w 0x1c044b6832d0a36 0x15942b585b892ff 0x1c5c280846512fe 0x1c044b6832d0a3a) (w 0x9a4013819692db 0x25b4384497f84ce 0x127c4b4496d8e0e 0x12324b6c96d1347)))) (q (q (q (w 0xcd420b49a5883e 0x24824d4c703134f 0x105c20f88970afe 0x25b41e68703066a) (w 0x26ae38487050e1a 0x1a4c37e842b1319 0xff42d482950526 0x1c5c23287050802)) (q (w 0x146c19687070a32 0x26ae4b687011356 0xf344d588971351 0x1c24386896d0e0a) (w 0x26ae14985a89353 0x13fa4d6c0a304d1 0x15fc4b549af8382 0x26c64a385ca92d7))) (q (q (w 0x15ec19683fd07fe 0x188418f49b38a3a 0xf9c19585248c43 0x127c2bf85630152) (w 0x1c044b689b31352 0x26d611c85629367 0xac1a049b790b6 0x131c4dcc4bf0982)) (q (w 0x26f627484be9377 0xf343828897082d 0x26cc4de832f12da 0x26ce38489a9093e) (w 0x26ba4dfc4dd0b49 0x64c26249c186ee 0x270400383411387 0x158c24f822b045e))))) (q (q (q (q (w 0x26cc28d832d0802 0x26a424f896d0e02 0x26a62bd85c692db 0x10724d9c1530cd9) (w 0x60c4ab89430192 0x1904324849d0972 0x10841b6831f0c4a 0xcd4246880b084e)) (q (w 0x13942d549c18766 0x271e1d9848c938b 0x16f24e2c28f1389 0x15fc4cc49c98ad6) (w 0x272e4e387029333 0x1b6437f89c10df1 0x10ac34989c50e16 0x1c2423289c7083e))) (q (q (w 0x1c0c38287110e1a 0x271624a84b29383 0xde427585471381 0x27363838701065a) (w 0x117c20f89cb0e11 0x1c5c2bd89a91242 0x2486388896d139a 0x15824e5c625063d)) (q (w 0x15ac2cc49cd892a 0x1c3426484950ac2 0x25bc38649cf8e22 0xcd44e789d18e22) (w 0x74428a49cf8e06 0x1c3444b89ce8a2b 0x248438487050e2a 0x273e1e285429243)))) (q (q (q (w 0x12cc25c819f09b5 0x274e11d85c8833f 0x18924eac57b0aca 0x14fc18f84c712f2) (w 0x105c1d483af079e 0x1b6437f8335091a 0xde427585470e16 0x275438b870908ca)) (q (w 0x1c144b68701065a 0x193c24e819e92f3 0xc7c31286410c92 0xcd44bc84270842) (w 0x1bfc38487030e0a 0x13ac2a3870b0db2 0x163c29383790e1a 0x1896380832d1242))) (q (q (w 0x106c13788271185 0xaf437e815305ee 0x171c2e682e70ab6 0x119423387170d6e) (w 0x1c1444b8335091a 0x1c0c27c87090cda 0xea41c58393078a 0x25b431287151226)) (q (w 0x2484380832d0e1a 0xd9c40546258e0e 0x1c4438189c1066a 0x230e382870d0a8e) (w 0x14fc2d283a91349 0x1c0c19a84b3098e 0x11943868561092a 0x15f44b684eb1186)))))) (q (q (q (q (q (w 0x230e38487050c4a 0x25b446189d30e2d 0x1c1c312857d0aca 0x2486286852e9187) (w 0x13ec27c805506ed 0x269619a896e92f3 0xcd42b0849513a1 0x171c38b49c18e1a)) (q (w 0x12344e8c45f08ca 0x270448983a90e0e 0x1c543818709112e 0x230e4b688c30e0a) (w 0x12544e0c36509f1 0x18942c288c293a7 0x189622f84908b0b 0x230e08982d9056d))) (q (q (w 0x202a4eac335074d 0x131c2cc49d7866a 0x1c5438089b9112e 0x16164d1858493b3) (w 0xbea4edc4dd0a7d 0x9c13349dd84e6 0xaa437d49df84d2 0x278e14685a893c3)) (q (w 0xf9a251c3190945 0xc4c19f43e7862e 0xd061898340867f 0xf921bbc31506ed) (w 0xc5c1f443e5862e 0x23fe17588fe87d3 0x135a49ac3131269 0x12b42bb44d78952)))) (q (q (q (w 0xcf6185833c8aef 0xdc21b9c30d06e5 0x12a426c4371861a 0x136e25484da89b3) (w 0x15d22bcc4ad0af1 0x5c41124575895a 0x6160b68184844b 0x145a288c4ab0a21)) (q (w 0x12ac28945178956 0xf8618783e08a27 0xf7a1eec30f07b9 0x5bc0db43df861e) (w 0x6260b68188836f 0xcea0c3c16d030d 0xc2c19c433b8616 0x126e0b9849a8673))) (q (q (w 0x127224cc1730931 0x23a43dd449d82e6 0x88e0b8822291d3 0x6aa17ec2fd10f1) (w 0xc344a141ab82de 0x250e187895690f3 0x122ecc5d90009 0x175400245db8bb6)) (q (w 0x162eb80048bab 0x5d22ebc5f502e9 0x17e40ba45f58bee 0x17e62fd81748bef) (w 0xc7a0bac5fd02e9 0x188c18f45fb8c3e 0x17f63328642863f 0x178230fc6650c51))))) (q (q (q (q (w 0x19942f245e18cca 0x180633286008bcb 0x1752303c6650c0d 0x199c2fa45d58cce) (w 0x17ee33385fa8beb 0x12311c6630c89 0x198c2fb40058cc6 0x188633186208bef)) (q (w 0x17e2314c65b0c8d 0x196c18f45f98cb6 0x17a632085e8863f 0x18e22f8c6410be1) (w 0x19042ec46398c82 0x190632089ca8bb3 0x17aa2f1c61b0bc5 0x186c2f745eb8c36))) (q (q (w 0x17ce30d85f28bdf 0x1832302c61b0c09 0x186c30c460d8c36 0x176e30d85da8c33) (w 0x126224dc3110935 0xc4424e44998622 0x126e253849a893b 0x127224cc4a70931)) (q (w 0xc64250449d894e 0x190e18c80128c37 0x4a322c6e30025 0x1dfc00943098612) (w 0x196e3c180128c8f 0x4a331c78f0025 0x1b0400946658f16 0x1b063c980128ccf)))) (q (q (q (w 0x4a371c7870025 0x108c32046778cee 0x2a41f3477f885a 0x272e1b589d492af) (w 0xbda4cec1071339 0xdac22a49d58582 0x279e1a5881893cb 0x27a626784d11031)) (q (w 0xaea4f5c0510385 0x176430849ed8386 0x27be01f89428c23 0x15a249bc3ff126d) (w 0x6da4f8c5630802 0x148c29f49f38212 0x18244f985d093eb 0x72c1c3864110b2))) (q (q (w 0x117402083370662 0xe9c27784f508aa 0xdac36c86ff0e16 0x27de08982b693e7) (w 0x16fa4fcc2cd0bb9 0x26fa4fdc2c908d6 0xcc430e49fd8afa 0x36c32149ff866e)) (q (w 0x134c40c4a0181ba 0x28161e689cc9407 0x26ea503c49509dd 0x28c1f349bb892a) (w 0x282e0c8826a9413 0x283624d85db0c95 0x1592507c1a30bb9 0x2408e4a11879a)))))))) (q (q (q (q (q (q (q (w 0x2856080845c9427 0x285e11a80db04d1 0x28662d384bb04cd 0x151450dc1eb05f1) (w 0xb6c2e64a1d89ba 0x288616485bc943f 0x16f44ce854d08b1 0x289628084f89447)) (q (w 0x1062513c26f05fd 0x8644134a29818e 0x28ae13c859c904f 0x1542516c33110f1) (w 0x19043274a2f8ad6 0x144c32086569463 0x28d632684d69467 0xf544d34a378bea))) (q (q (w 0x28862358a209473 0x28ee287850d1031 0x1c1251ec5030a5d 0x15ac2d44a3f87aa) (w 0x290e2de826f1483 0x288a522c2c305f1 0x12ca511c46b020e 0xa342d54a47866a)) (q (w 0x292e12485cc9493 0x1552526c219056d 0x1044a14a4f84a6 0x27cc27a880b066e) (w 0xecc36c870b06d6 0x29461c684f893e7 0x7ac1e289b305f1 0x14fa4d9c5410a7e)))) (q (q (q (w 0x4244ff4a538752 0x8641e682a7082e 0x6d424a89f10ac2 0xaf427984ef065a) (w 0x172c280851f0df6 0x118c1fc89d11272 0x1bfc385870108be 0x24e61b5856b0db2)) (q (w 0x13d427781cb0a2d 0x188424a865513a3 0xf3c1d783ab0ac2 0x24e422a848d079a) (w 0x1c5c37f870b06d6 0x281a49cc56b0a4e 0x52c2474a078a02 0x117c4c585cc94ab))) (q (q (w 0x11404785da9317 0x295e1b584f308ba 0x105c22a839f0919 0xcf600d833c94b3) (w 0x69426b4a5b9016 0x125c2a4859d0b32 0x1884326865513a2 0xdac4f283d30bf6)) (q (w 0x29761ea8a5893a3 0xfc00d85db0c59 0x116c4058a5b07b6 0x11ec19643db88aa) (w 0x296e2e6862d88f2 0x297e27c836508a9 0x29862c2849f079a 0x1112531c5dd0cb1))))) (q (q (q (q (w 0x28fc4f24a658656 0x1adc17485c8947f 0x1bf42cc814b0ad6 0x150c29f820d098e) (w 0x12341d483b50cda 0x24c2336c717091e 0x27342774931880a 0xeac4e849cd86d6)) (q (w 0xbda4e8c48d075e 0x6842cd4a6782a2 0x5d4534c4d50a6a 0x16e4287850d0c82) (w 0x15b44e384370866 0x2062535c4650766 0x14cc26a84d303fa 0x118423183b30a5e))) (q (q (w 0x1bf4404882e94db 0x1adc349816702ca 0x124424984670876 0x225c4e34a6f827e) (w 0x29ce173830294e3 0x14cc53681eb0dfa 0xecc53788e30a02 0x29c423386b708be)) (q (w 0x1b6438a8a6b0e2e 0x5d2535c70b0dfe 0x19542894a6d8336 0x1c5c28c866c94df) (w 0x29c626388ee8cdb 0x19b42b685990b72 0x5d2336c48d0752 0x16642dc81a50a16)))) (q (q (q (w 0xf4c2b6893d0c82 0x19b438789e513a2 0x225c24683af0756 0x1c5436c86ff0e16) (w 0xada336ca6b0e22 0x83418149d1847e 0x146452b870e94eb 0x238c36c86ff0a02)) (q (w 0x105c19b83310c4e 0x1c2c38283d50832 0x1184231845f0dfe 0x1c4433684650e2e) (w 0x25e2336c89714d6 0x25c1ef4a57864e 0x14fa535c93f12c6 0x150253bc35506a2))) (q (q (w 0xe9a53cc54306b6 0x295c530433d867a 0x151252bc701093e 0xfc22d4a61841a) (w 0x12e400e88790ba2 0x2164324849d0836 0xf5c24683ab0c82 0x29ee19a8a59079e)) (q (w 0xd0c4d18a7d8e1a 0x1bfc38584eb12da 0xf3433687130db2 0x29fe44b870514b2) (w 0x2a0619b80170835 0x1141d783ab1286 0xdac22d84f3091a 0x1c2c2808a7f0e1e)))))) (q (q (q (q (q (w 0x225c3828a590db2 0x29ec24f870c94ff 0x1614193834312f2 0x1bfc385870109d6) (w 0x29641e687130db2 0x2a0e01f85d094f7 0xebc1d588591502 0x1c3c1b5845b091a)) (q (w 0xf5c1e78a7f14f6 0x1bfc385870514b2 0x29ee44b866d0db2 0x13e253fc8130e1d) (w 0x15dc2cc4a85893e 0x105c226880a950f 0x126c4f98a7e9513 0x190432487130e1a))) (q (q (w 0x131c19a86ff0e16 0xcc418f865d150e 0x1bfc3858a89065e 0x27ce230846508c6) (w 0x19041a1893913b1 0x13bc24a849b0c92 0x140428c870f06d6 0x118423186ff0e16)) (q (w 0x1c3438984650e2e 0x225c38289f30e22 0x24e638a866d14f6 0x117c49c82e90b99) (w 0x119438b84670d6e 0x13cc387493994f6 0x27824ecc5010a32 0x27642e6898b057a)))) (q (q (q (w 0xe9c1d789430082 0x105c226844f1502 0x27cc3888939066a 0x1c5436c870b0e0a) (w 0x119438b846308be 0x19b644b866d14f6 0xc0238ac5830ac5 0xdf41d3489782ba)) (q (w 0x5c2ed437d8702 0xf8249cc3a70086 0xf8620b841b0126 0x11de310863f08ed) (w 0x225a31fc3cd0ac1 0x2641ee489785ce 0xc1204cc5530aa2 0x27860b489d9841a))) (q (q (w 0xdce1d3804306e5 0x14524f9c3910109 0x14562978535070e 0x17743284a7b8992) (w 0x19b6336870694ff 0x1302545c56b0ac5 0x20ea1aac4c506aa 0xe344bc48f191e2)) (q (w 0xae2546c49f150a 0x20ea547c2bb0476 0x158a548c35906be 0x45c15c4a93845e) (w 0x9a254ac1bf022f 0xf3420b4a97814a 0x2a6e2ca85bc9533 0x126a54ec9eb056d))))) (q (q (q (q (w 0x149427c4a9f8bfa 0x19b633687089543 0x1672551c33710f1 0x137c2514aa58ad6) (w 0x25e628c883b12f2 0x2a2a553c23304cd 0x235417b4a8b892a 0x17743304aa98b3a)) (q (w 0x2ab613782f69557 0x2874557c3a90921 0x2ac61d98490943b 0x2ace1b9862f10b1) (w 0xbfa55aca3109b1 0xac0c94ab7851a 0x2aee28f85c69573 0x2ae62608ab9097d))) (q (q (w 0x2af6136823904d5 0x16a255fc0dd0322 0x2b0e1378ac1883e 0xbea562c2f7091e) (w 0x9bc2d34ac784de 0x11b4210848c9593 0x12fc1a989b89597 0x110c220832c959b)) (q (w 0x2b4614b8304959f 0x203e2028393101d 0x131c569c5890b49 0x124c1f984270a2a) (w 0x16bc37f870b0922 0x2b5e14b85aa95ab 0x169a56cc2c305ed 0x2b762c48adb8512)))) (q (q (q (w 0x162456fc2df0b95 0x2b8e1ad891895c3 0x181e2eb8607036d 0x1072572c4c7097d) (w 0x1c4419b83b31272 0x15ac04a89bf10f2 0x12bc24c85510aae 0x192431383d50db2)) (q (w 0x1bfc38583670c82 0x169426384b695cf 0x16e443c856b003a 0x13e420e8501011e) (w 0x2b9c38684a3066a 0x108449f836508b2 0x1c2c1ea8a5d084e 0x13ac389866d0db2))) (q (q (w 0x1c24383871708ca 0x2bae14485a895d3 0x2bb616e8227056d 0x26fa574cae90e09) (w 0x12645174aef8b12 0x190426386490b4a 0x121c54483310a2a 0x1c2c231846115aa)) (q (w 0x12bc2d784eb0dfe 0x2bbc38883b307aa 0x109c2108ae68a2b 0x145452e845908aa) (w 0x1c4c383866d07aa 0x1456574870909d6 0x1c12517c2e90b95 0x15ac51745158a2a))))))) (q (q (q (q (q (q (w 0x189c49c80910aaa 0x105c20e8485084e 0x1bfc38583d5066a 0x1184231845f0db2) (w 0x1c2438284670d6e 0x1c34389870715d2 0x131c41d4ad58a2a 0xea41d984b70e22)) (q (w 0x189c43c8939003a 0x109c210808f06ce 0x297422c8455083a 0x1bfc38583d5066a) (w 0x1c1438987070db2 0x2ba428a870d15aa 0x125427d45158e12 0x1c3c51f871295ab))) (q (q (w 0x1c2438b870708ca 0x4242ed4a3f8a2a 0xcc422e8627007e 0x1bec382801b07aa) (w 0x1bfc38584611316 0xf6a37dc7130db2 0x27944e383d5068e 0x14bc28085050df6)) (q (w 0x137438883b31016 0x19b436c86ff095e 0x131c51f870906d6 0x1c4c38385150e1e) (w 0x12cc19a8704868f 0x1c4c1a3870d092e 0xd1e26385150e1e 0xd1c3368ad3147d)))) (q (q (q (w 0x1c4c52e8704868f 0x1c1c2328347083e 0x145625d826a87b7 0x173a37dc2bf0bad) (w 0x119c28086b705d2 0xecc4e3852f08be 0x131c2d084dd0e22 0x1c5c1a3841f0e0e)) (q (w 0x1c424c5c66d07b6 0x28fe1d483b31076 0x24d2569c3a90a89 0x262c56e49358052) (w 0x2b9e33683db0e2e 0x4f2574c4a51599 0x2bc605f8aef8202 0x106422e8af3827e))) (q (q (w 0x26cc37e4af58926 0x24c415e82e7065a 0x1c0454885190b9a 0x26ce23386b708be) (w 0xcc457bc0c910f1 0x2a2420c8af9866e 0x11844d9871115ea 0x28fc38283d514ba)) (q (w 0x1c4c38386d90e16 0xf6c38b8347083e 0x2ba457386f91316 0x1c241a387011316) (w 0x1c3451c870487b7 0x1c4c383841f07b6 0x127c5664347868e 0x15fc57543db8e02))))) (q (q (q (q (w 0x25b454689a89317 0x1ada4b6c70109c2 0x117c23385cb05d2 0x26ce28085c88d6f) (w 0xada505c0d91415 0xeac4f74a3f8466 0x12345408963075e 0x16144f7c70f06d6)) (q (w 0xd1c36c870b06be 0x11943828a59079a 0x29f252ec41f0e12 0x13ac2c283db0686) (w 0x151c36c86ff0e16 0x1c2452c83cd068e 0x29744f78a7d883e 0x1c2c232870514b2))) (q (q (w 0x27be20f87090db2 0x158251ec3b31479 0x1c3425083351532 0x15fc117856494b3) (w 0x1c5c4f7870694bb 0x1c341e689a693df 0x107c1af896d0b0a 0x2a2453e496d8e0a)) (q (w 0x1c3419a841f0e12 0x19b44f7896d07b6 0x1c421edc705068e 0x29f41ed845f11b2) (w 0x27bc336857b12da 0xf6e3838705068e 0x137438886b7138d 0x19b42bd841f0e12)))) (q (q (q (w 0x27324b6c34713de 0xf341d4871111de 0x1c244f2848d138e 0x27bc336857b083e) (w 0x25b41ed870f068e 0x19b42bd87090d6e 0x1c1452c834713de 0x19b42bd841f0e02)) (q (w 0x1c1c1ed834713de 0x1c3c2808a5687b7 0x1c441d98a3d0a5e 0xd1c33684c709ba) (w 0x1bf235bc70908ca 0x7ac178813f060e 0xaf41d985350922 0xf342ac8a5e860f))) (q (q (w 0x15fc33645598b0a 0xd9c3204585868e 0x105c22a84270842 0x12742b08649079a) (w 0x23be24a854709d6 0xeac01f80190c39 0x258c1e783d7075e 0x11941b589e51396)) (q (w 0x1566271855892db 0x14042ac83070e21 0x15ac2d185b90b7a 0x12dc4b6870f11de) (w 0x1adc38683350966 0x1b6437f870b098e 0x1c24232866d068e 0xf6c2d2866c860f)))))) (q (q (q (q (q (w 0x962183c3070b0a 0xc1c38245598432 0x26ca183c7070e2e 0x1c241d9852f0482) (w 0x15ec2d284c70b52 0x19b4183834707b6 0x128431f89e48b0b 0x1c4426e87010e1e)) (q (w 0xf6c2bd85a50b0a 0x18fe3368307068e 0x146435bc2410b91 0x1b6431f87068db3) (w 0x15ec2d485850e22 0x19b41a383db060e 0x18fe12085ca8b0b 0x15ec2d4858508be))) (q (q (w 0x19b41a383db060e 0x15844ab8562860f 0x17621edc495068f 0x17f42eb4585811e) (w 0xb24511466d893a 0x1c0628d832c8db3 0x16a2383c2cd115d 0x15e42a8470b8b16)) (q (w 0x10ac514470d8932 0x16ac1478ab88e1f 0x1c5e14b85a88e23 0x106420b801f0675) (w 0x18ae2fd862a8677 0x1772477c32908fd 0x12d24abc1fd0402 0x15d24b6c4d102fa)))) (q (q (q (w 0x24324d9c6410cbe 0x9bc12c49cd871a 0x288e555857493df 0x1742514c3fd088d) (w 0x24c41964a57812a 0x2992498c5191522 0x5741814a59864e 0x299626e871094bf)) (q (w 0x197a53ec2190aad 0xfc52b4a898c82 0x2a460da84f494af 0x13d254cc3a90925) (w 0x14b417d4ae78936 0x1062296c4930b3e 0xf5420b4ae987aa 0x2bee179859e95eb))) (q (q (w 0x169257ec831056d 0x183c1124aff8b82 0xc1e18387028c1f 0x16a2381c2e50601) (w 0x16242e54b018b12 0x2c1614985a69607 0xbfa583c5890b91 0x203c2d24b098526)) (q (w 0x160c2e54b0b8b8e 0x2c3e2c185c8961b 0x2c4619683990a7d 0x147c2e385a10a7d) (w 0x2c5612285c89627 0x169a58bc1630425 0x11d42de4b198492 0x2c5e58b83009637))))) (q (q (q (q (w 0x13c258ec4950969 0x247c29a4b1f834e 0x2c8e08384589643 0x28ea592c4c70a69) (w 0x127c4de4b2789aa 0x9c05180129653 0x79c0c784a09657 0xb8435c44a18376)) (q (w 0x2cb623284670e6a 0x1cca597c10f1099 0x6ec15d4b3184fe 0x1be603486f89667) (w 0x79259ac49f09fd 0x134c5934b37834e 0x2cbe0888b2e964f 0xbda59cc1bf0575))) (q (q (w 0x7c42eb4b3b84fe 0xe0c28b4b3d83da 0x2d062338a54967f 0x5d243ac3c510e9) (w 0xaea5a1c1ed03e2 0xb0417c4b458476 0x2d262b68550968f 0x11625a5c27d0bb9)) (q (w 0xff42b04b4d88ce 0x12ec0f34b4f880e 0x2d4e10581e496a3 0x7925aac1bb0571) (w 0x127c5a7453b8a76 0x2d662b6859896af 0x2d6e25d853d03cd 0x172a5aec3fd07cd)))) (q (q (q (w 0x7140f44b5f8476 0x2d8e10581e696c3 0xad25b2c3fd1411 0x2aac2bb4b67845e) (w 0x13ec1c783769557 0xca42254b6989fe 0x2a2454344498892 0x2a1e14883008897)) (q (w 0x8dc15b4a8985c6 0x2db6171830096d7 0xcb24a7c94f0109 0x127c5ab8acd06be) (w 0x8bc2bf856296af 0x2dc60b1830496df 0x2dce15c80a50569 0x1c5a44fc107113d))) (q (q (w 0x5dc0f447178ad6 0x2dde10e855296eb 0x155a5bcc4e51231 0x14042994b7b923a) (w 0x4a5bfc4fd16fb 0x1445b04b818142 0x7244574b8383d2 0x2e1e0dc8a8e970b)) (q (w 0x1a8a5c4c18d04d5 0x6c40ef4b8b82a2 0xb040a382f8971b 0x2e4620180f8971f) (w 0x1cf25c9c49509e9 0x2e5610c821d0576 0x196a5cbc3c10cf5 0x65c55e4b998302))))))))) (q (q (q (q (q (q (q (q (w 0x2e761cc847e9737 0x15525cfc5cb0b92 0x69c48e4ba1843a 0x15ac20f85a4923b) (w 0x2e9610e82589747 0x22ba5d3c1f713b9 0xa925d4c311094e 0x1a433f4bab83ae)) (q (w 0x2ebe2638530975b 0x2ec6003800d01bd 0x2e025d9c8eb09e5 0x2ed6135826701ba) (w 0x1f5a5dbc1810fa1 0x15b445a4bb98aca 0x25661d48958916b 0x2eee06880d51085))) (q (q (w 0x154a380c8950e01 0x15ec1a34bbd892e 0x15ec2b1897b169e 0x13ec1c784fe92f7) (w 0x2efe5a78346871f 0x1c9a5e0c3b70a69 0xb3c3644bb7976e 0x2efe5df89b69787)) (q (w 0x2f1600383411385 0x3540164bc786ee 0xecc0fb87569793 0xa925e5c52f0a62) (w 0x17643044bcd8586 0x81c3b341b7836e 0x46409e46098d12 0x9142b14bcf81a2)))) (q (q (q (w 0x2f4e1ca852297a3 0x3da5eac5410a8a 0x10a43ae4bd7883e 0xd541a04bd98eb2) (w 0x2f7624f84c497b7 0x2f7e3b083350eb1 0x1d5a5f0c49f0981 0xad25f1c759066a)) (q (w 0x15925f2c2390482 0xcbc2624be7814e 0x90409b82b697d3 0xffc1f34beb8472) (w 0x172c5f7c56517db 0xed41e087a497e3 0x119423386d697e7 0x46c08c884897eb))) (q (q (w 0x62c0f34bf78e86 0x1f2c21d86a297f3 0x2ff611c826c97f7 0x1aea5ffc0690e79) (w 0x1ae2600c74308ce 0x14642a04c0388ce 0x1774325849a980b 0x30261b583a6980f)) (q (w 0x2fd436384750f99 0x19f4034879a9817 0x23d647a87a6981b 0x18a607c57b0b91) (w 0xe5e041808b072e 0xa44608c2d70601 0xdb41b389429827 0x305e1498c10982b))))) (q (q (q (q (w 0x6ec60cc3990a41 0x2f9460dc5cb0b92 0x8e415b4c1d848a 0x63c0f44c1f8602) (w 0x2e1e08d8b869843 0x307e08982d9183d 0x4b4098839b00c1 0x30960dd8b689847)) (q (w 0x2842613c1bb09fd 0x302c44c4a118ad6 0x2dae5f38b6a9133 0x2f9e2e48c190b95) (w 0x307616b8c1d0601 0xf22614c18f03cd 0x14de1ca835b0a6e 0x11fa615c02703cd))) (q (q (w 0x30b6204862d0726 0x30be2d4835f09c9 0xe044f34c318b4e 0x16e429781cd0342) (w 0xf2a297c5310b76 0x14415b43cb8656 0x30ce11f824912be 0x7dc61ac4c90a61)) (q (w 0x30e62ad84a2986f 0x236261dc2db05fd 0x1732525c5191496 0x1502616c5c9185a) (w 0xb7c2e44c3d89ba 0x27ac4554c3f8b12 0x310e28c85c89883 0x16242e782410b4d)))) (q (q (q (w 0x311e1b5845a988b 0x13c2624c3c70659 0x2f441344c4b8362 0x313e2188a2a989b) (w 0x314628d84df0659 0x2772629c45f0b99 0x125c25c49dd82a2 0x315e083845a98ab)) (q (w 0x316621484310d49 0x3164358842b0fb1 0x1ebc21d86a098b7 0x317e62d87bb18bb) (w 0xd6c272853d03c9 0x1a7c21587988a7b 0x318e11f826698c3 0x31963e9842b0d55))) (q (q (w 0x319e357842b0fad 0x4e4634c23f04d1 0x31b60de81e498d7 0x2f542d384070e01) (w 0x80c29947018b56 0x46411682b698df 0x107c2d58c5e98e3 0x31d6113826898e7)) (q (w 0x2e0263bc48508a9 0x2e0615b82b90372 0x12a418583311569 0x167417785bc956b) (w 0x14ca63cc4651306 0x271c475c45f11d6 0x14742e64c7b8766 0x31fe027806298fb)))))) (q (q (q (q (q (w 0x3fa640c58b0659 0x16341964c83816a 0xb040a582f8990b 0x2b3c14a8c82990f) (w 0x34406a884c9913 0xc9c19584469917 0x129618c84a4991b 0x2a22595c3171655)) (q (w 0x316462e416782ce 0x273618a89cc9513 0x2ea262cc0d71915 0x12b44d94ba982e6) (w 0x6de0b781b69367 0x2ad262ec14b1329 0x12ac51d4ab5866a 0x25e619089789477))) (q (q (w 0x27a2593c4a9164d 0x1541bb49e98952 0x2daa645c4f909f6 0xc9c4bc4237846e) (w 0x2cee0a88b3a92f3 0x2af2250c00b0941 0xf3c43c4b6b8316 0x324628c872e991f)) (q (w 0x204c24f89750681 0x324e0e9881892eb 0x284a64ac4970969 0x12f40cc4a13800e) (w 0x840c244bd8056 0x325e17282fe8043 0xed43464c99850a 0xed43614c9b8f56)))) (q (q (q (w 0xa1417f4c9d8cd6 0x32861938522993f 0x12da651c1c503c9 0x36c1144ca5866a) (w 0x32a60bb81e6994f 0xdda655c64b0939 0x8ec1344cad8716 0x1eac19a87f0995f)) (q (w 0x139e65084e69963 0x1232650c2e90d79 0x30c2659c417089a 0x29c2b44cb5831a) (w 0x32e665a826a996f 0x13a265dc1450d79 0x21ea65ec4c106aa 0x4f265fc4c7065e))) (q (q (w 0x1e72660c1e500a2 0xd1a661c67f076e 0x1540e04cc5926e 0x13ec664c4f9198f) (w 0x21ac6638a849997 0x29fe53f84d8998f 0xb94666c2850601 0x2db2668c163199f)) (q (w 0x13742d34cd382ba 0x335e1428cd299ab 0x4a66cc23b12fd 0x169a66dcbb50316) (w 0x32d41334cdd98d2 0x149265ac22b0afe 0x200266fc4fb071e 0x1312670c7ed0992))))) (q (q (q (q (w 0x36c54b4bdb97b6 0x1efc57487ae952f 0x1172672c7d719c7 0x15b43de4ce786d6) (w 0xcd43d34ce98f72 0xe744fa4ceb8fda 0xff407d49f58a7e 0xe2058c0b10156)) (q (w 0x27c15b40fb86c6 0x287e28c8a1e813f 0x2f42676c4f70a81 0xf542a84cef8466) (w 0x1ffc2b687fa99e3 0x33d60f082fe99e7 0x5bc02481c90c0d 0x181e2fc86168093))) (q (q (w 0x100620184010499 0x2a8267bc4c90b35 0x2a8618c83150646 0x33e62ea85e70199) (w 0x22267dc2330569 0x9c1344cfd8752 0x189a553c233154e 0x15ac2e44cff92ae)) (q (w 0x161c20285a89a03 0x139e2738bd49a07 0x16f2682c18d04cd 0x341e22c8a119422) (w 0x342613c80c704b9 0xada685c21d04b5 0x3744924d0d85be 0x14e42d34d0f81b6)))) (q (q (q (w 0x2ae2688c2ff0b92 0x16246884d1389ba 0x15ec2d34d1185ca 0x28c651884da9a2b) (w 0x1efa5ffcbff0ce1 0x19c268bc79d06d6 0xa4c6884d1980d2 0x346e0c08ba49a23)) (q (w 0x79a68ec2db0b91 0x60425b4d1f8332 0x348e21d848e9a43 0x210a692c7d70d5e) (w 0x349e333884908ce 0x34a60a481450cd1 0x4d4098804b00c1 0x34ae0038ca280c3))) (q (q (w 0x1060ef80411709 0x1c525c2c1630605 0x2eb43ce4d2d845e 0x34c60fb82f89a5f) (w 0x23c699c21b04bd 0xe761ce85249a6b 0x34de3ed85830fad 0x924619809f0025)) (q (w 0x9141338269004e 0x15fc3eb4d39847e 0x167413f875c9a77 0x4e43528c5f0602) (w 0x9242b587d901ae 0x34f6122823f04d2 0xcb4096839b0261 0x31cc51084e10d92))))))) (q (q (q (q (q (q (w 0x4e409d87bf19ca 0x15fc2c587db01ae 0x34e43a18d3d0b12 0x1dec134897f017e) (w 0x92c124823f0ad6 0x4c444c439b848a 0x1f6c16185bd08be 0x1f5c42a8d0a9443)) (q (w 0x1d7451085830b12 0x15ac09c813b0602 0x1c9c122824b0492 0x96a510c0bf0736) (w 0xada69ec72710aa 0x8fc51087430276 0x17c23e4a218492 0x34ba69fc131025a))) (q (q (w 0x914180870902c6 0x87469d4d418492 0x1c9c12e825f10aa 0x34f42a98d3a9a87) (w 0x1764325821b0932 0x6c40d481750bba 0x1bac3e78779035e 0x6040bf81790ad6)) (q (w 0x2f3269dc7271a86 0x1f6c3eb8d3d843a 0x34da6a2c5890afe 0x351442a8d0b106a) (w 0x1c246a18d3b03b6 0x35043ae839b0e4e 0x4fc07c8c5e9a6f 0x107c12e81db05f6)))) (q (q (q (w 0x15ac3ec88550b3a 0x1c9c38482450496 0x35043ae8a210736 0xb3c08986c89a77) (w 0x350e12e81db05ea 0x131c2ee850f0a61 0x344c260864b0faa 0x1f442a984950932)) (q (w 0x77c0bb818104a2 0x1c9c38486eb0f9e 0x19641c385129a8b 0xbb42ee85bd0b76) (w 0x9c46a281ed03ee 0x15fc3ed87d71a86 0x70c2758d3b0b12 0x30cc4af82b7034e))) (q (q (w 0x1bac3e78d370e86 0x1c24124823f0ad6 0x35043ae839b0e4e 0x5644a486c88a27) (w 0x107c62f80f9027e 0x1f6442a87db0b3a 0x92c2b5857f0b06 0x35043ae8a21048a)) (q (w 0xbc5d64c338736 0xadc09b8bf701ea 0x1a942aa821d0e86 0x1ebc3ce80c707aa) (w 0x144c3df8c330fae 0x1c241cd87271442 0x92c124823f0ad6 0x2e3c364439b848a))))) (q (q (q (q (w 0x5840ac875d0a27 0x2e861ea8ba09443 0x12c62cd84b11749 0x1d925d6c56b1581) (w 0xc0a404c9011012 0xc5c4b44901840e 0x5dc65e4c338632 0x34ee06a813c9a6f)) (q (w 0x16fc0e8856d0cd9 0x7442dd466d8b7a 0x190417b81750b2a 0x10cc3368471090e) (w 0x11b43204595886e 0x14c41dc8c928cdb 0xee44904c938a6a 0x35064ab86609243))) (q (q (w 0x167c2cd84330aee 0x351624489049a87 0x351e48482c3148a 0x3526238846d0c4d) (w 0x19b26a5c4371301 0x15b4603466d88e2 0x353642782f6980f 0x32f26a7c34d0b31)) (q (w 0x640c44d51831a 0x72c403418983be 0x201e29a85310772 0x324c219856f0b31) (w 0x208c15f8b4a9aa7 0x17725a5c1f705f2 0x33a42cd4d5584ee 0x35661668a7e9aaf)))) (q (q (q (w 0x356e2eb86010311 0x123c0c483f91029 0x189c2eb84330c02 0xbe40d88b4b057e) (w 0x2dda0c4c82304fa 0x12d25bbc7b919d2 0x86264896f0042 0x61a654cca90969)) (q (w 0x1b126aec5d70c02 0xaf416c890508ea 0x2fe65fc884085b3 0x352454dca9b091d) (w 0x357e17b8d4b0bba 0x210254dca9b05ed 0x6412e4d618232 0x29be2fb8a6e8033))) (q (q (w 0x229a6b1c1eb1069 0x7ac0f248a7898e 0x359e1018bc09acb 0x79c09e8c6d1655) (w 0x15ac2b185650c36 0x341c2de813f0202 0x1ebc0f5846505ee 0x1d6416188350f5a)) (q (w 0xe7c2594b2b8e7e 0x107c263893f091a 0x16a42d38495079a 0x16f42b585630aca) (w 0x1eb43cc87af08ca 0x1ecc595826f109e 0x2cae39f87590586 0x3446b4c10f0279)))))) (q (q (q (q (q (w 0x15a44f883e69ad7 0x1194508893e9adb 0x127c3da836b1423 0x35be3628d6b1ada) (w 0x4fc0a8814b0d42 0x1ebc3cc82c305ee 0x2ac43db4d718f5a 0x287623282c3143a)) (q (w 0x287409f814b1add 0x35c442782730d42 0x2cac3d687990f5e 0x1cfc3ac82c30e46) (w 0x29140d38d649657 0xed42484d6f979a 0x8746b787589ae3 0x35ce39f87230f72))) (q (q (w 0x4f40f480d50331 0x4040d381510d42 0xb0c1538bcd0f5e 0x4fc39f8723043a) (w 0x35ce3dc87591ae6 0x7a405f817704bd 0x287409f8d75827a 0x69c23288c50f76)) (q (w 0x1e643d687af0202 0x8746b982a7179a 0xb0c3918b2b0f72 0x16f250ec73f0eb2) (w 0x11946834b2b975a 0xd2c1fd89b29ae7 0x124409285bd0706 0xfee23a848f0b7e)))) (q (q (q (w 0x1ebc1e084750921 0x1ebc62f84929aef 0x28a61af8a289af3 0x16724d5c57f1355) (w 0x35dc3624d7b98be 0xa4c6694d7d82ce 0xf043628d791aff 0x19ec6be87af1aee)) (q (w 0x287410487b7040e 0x360662f848e9afb 0x360e3d783b51af1 0x11d424883b50f31) (w 0x5743d7867b0d8a 0x35f44938d8582c6 0x5243d74d7d943a 0x19ec6be81670d8a))) (q (q (w 0x1eba6c3ca1d040e 0x35f46c386a1029e 0x249c50e82070cf6 0x287650e8d7d027e) (w 0xf1c56789fd0659 0x35ba4fec951078a 0x1cfc50e87590432 0x4040d38d749adf)) (q (w 0x1cfc16182a7179a 0x1d6450e82190e46 0xc026b7cd6f027e 0x361e11d8d7d8472) (w 0x362611d823910cd 0x28746c38d851add 0x4fc6c34d859ade 0x287650e8d6f1b0a))))) (q (q (q (q (w 0x22c26b7c50118a5 0xd742a248b18ad6 0xee467f4d8586c6 0x3d401188b89b0f) (w 0x362e120824701f2 0x166a6c6c29f04b5 0xba45864d8f8346 0x364e2338b229b23)) (q (w 0x175a1f8c3f10af1 0x118c2484d958c02 0x740cd8d5c9b2f 0xafc10e88331a16) (w 0x1eec42788cb0962 0x154c3ac86e70f62 0x357639187b9043a 0x172a6cccacf0b55))) (q (q (w 0x15ec5174d9b847e 0x1ef417b884f145f 0x8743dc8759143a 0xa926cec73f0e46) (w 0x1d6439f8a1b166e 0x54c3d74d9d9b3a 0x368608082a69b3f 0x1eba6d1c0b50262)) (q (w 0x368c6d2c6a102a2 0x36443dc82e9043a 0x1ef43ac8d9d027e 0x367639f8723143a) (w 0x189c6cbc3ab1b2d 0x10cc2cd81a30bba 0x213c465859d086e 0x1ec43b88a2f0f76)))) (q (q (q (w 0x1d6415f87230dce 0x15ac3d787ad0e7e 0x1e646ce82bd0b96 0x3572517ca1d0f7a) (w 0x172c2b58a2f0b12 0xaf450e87bd03aa 0xbea517c73f1b3a 0x42c1554d5d83d6)) (q (w 0x1e412280f49b47 0x4c409a85cb0276 0x19ec09f8da5016a 0x2e943dc4da59b3e) (w 0x172c0f381770b06 0x1cfc50e87bd0e46 0xaf451782ef1b4a 0x1d6450e87bd1b3a))) (q (q (w 0x36765a386c4945f 0x7ac3ac873f145e 0x369e0a587ae9b4b 0x28bc36287591b4a) (w 0x36a62bd85ca9b4b 0x1d640a582c11a99 0x90466a81989b57 0x15ec46c81e71a56)) (q (w 0x36be47287b89b5b 0x1ef43918dab1b5a 0x369436282c1143a 0x1ebc39f8a2f1266) (w 0x36a46d74da58eb2 0x2ac43db8dab1b4a 0x24cc3d784670296 0x1b1416087990f5a)))))))) (q (q (q (q (q (q (q (w 0x1ef4391873f145e 0xbea517c759143a 0x140458a4da59b3e 0x317c01a85331906) (w 0x1edc4e383b3083e 0x19ec0ad820b05d2 0x2c563d781eb1b4a 0x20cc22d82a309e5)) (q (w 0x79c3da817706d6 0x1cfc53c85010a32 0x4ac4c9825c9b5b 0xd40f3808302ee) (w 0x12440ac8d9f0cf6 0x1edc4e383b318be 0x1dcc3168b151b5a 0x2c563dd87af08be))) (q (q (w 0x213c58a8dab0d89 0x1d6450e87bd0e46 0x1eb43d78799145e 0x2b246d24b158e7e) (w 0x138c105867b0b12 0x2df42e44ac983d6 0x1edc0f582e90b12 0x18b456487b70766)) (q (w 0x321c3624ac98ee6 0x29e2564c1eb1592 0x2bfe271889515fe 0x19ec35080351911) (w 0x1dcc09f8d9f02a2 0x2bfc3db83b30922 0x117c3b9862d08f6 0xe140e789e69b3f)))) (q (q (q (w 0x1244247827107ee 0xbdc17c8125024e 0x1b1449982c10296 0x1ebc58a8ac91b3e) (w 0x1d64517845f0f32 0x1cfc37387b10ee2 0x49650e87bd0e46 0xc040b088e91af5)) (q (w 0x1eec2e5856b048a 0x9142e5412785ca 0x4940938722839f 0x2a1a093ca1d0f7a) (w 0x31ec2488c5f027e 0x117c3d783c10f32 0x19ec10487b703d6 0x19ea1c2c2e5040e))) (q (q (w 0x2e1409f81611b06 0xe143cc82e50606 0x28743de8125024e 0x107c24187ae824f) (w 0xa4c180813f0b52 0x81c33d82e50b12 0x12421c2cd110f6e 0x119c24843f78782)) (q (w 0xe141728b0893cf 0x28743de8125024e 0x21cc3808c3c824b 0x49e3d987730f6e) (w 0x22ea1c2c1f71489 0x22ee4358bbf0a02 0x2cf42f28017019d 0x96412e821b143b))))) (q (q (q (q (w 0xf146454a2f8302 0x16fc28085431593 0x2c2624f87ad08ca 0x1ee45bb85951279) (w 0x1ec43b884eb1612 0x7ac3d782c30dce 0x16563d987bd106a 0x126c3cc895d0f59)) (q (w 0x2f3410e8b3d0bfa 0x7c42ca87b50362 0x299c51781f50cf6 0x1ec437382c30f5e) (w 0x1ef441a81f70f6e 0x1c143ac87bb109e 0x165639f8723024a 0x12d44c1834f09b5))) (q (q (w 0x163c2a3849d0f5a 0x2c560ec8bcc9613 0x194458487b9043a 0x7b459e85dd0bfa) (w 0x1b9c3d88a4503e2 0x4241534b098302 0x175c2e887ad0436 0x9c40d781a900da)) (q (w 0x1ec43b8883503be 0x2e160c082c30dce 0x5445c282f3145d 0x2c225c2c6e70f62) (w 0x1e645c28a4503ee 0x1e62584c7b309d6 0x2cf401f85d100da 0x77c5e682a90436)))) (q (q (q (w 0x1dc458487b50362 0x60416186e70f62 0xd2426d4b098f66 0xa9a5c2c4b50972) (w 0x49a69ac21b1a6a 0xbdc0f581f704de 0x35ee3de82c3148a 0x2b3c28d83c513b5)) (q (w 0x1dcc3db88730b56 0x11941b94d83895e 0x107c3188349091a 0x14342d585dd14fe) (w 0x14d429984c70a1e 0x9bc1388d830766 0x163c37387b1106a 0x49a1a4c4eb095e))) (q (q (w 0xd240f581f7052a 0x19ec0a886a10f32 0x2c242578d7b02a6 0x9440ef41278f7a) (w 0x312a1a4cbcd106a 0x17f461e849b0a02 0x7ac0fb8b3d0f6e 0x6c45e6821d0692)) (q (w 0x1b9c3d881270f6a 0x16543de8b09095e 0x1c14391873f0f5e 0x22ea093c759024a) (w 0x14e455c4595893e 0x19ea45dc49f198e 0x5e412c4b09841a 0x35ee2eb8cc784ee)))))) (q (q (q (q (q (w 0x2a2e6258a8b0b75 0x22b26cfc49d0969 0x6a40d7817f02f2 0x1b1462f89949b4b) (w 0x4fc0ae81611b57 0x10dc2464dad8f5e 0x28441d088791b5f 0xa942de82190ae6)) (q (w 0xa7c6bd4db188ca 0x4242e88db1058e 0xfc3cc87ad00da 0x1ebc37387b10ee2) (w 0x258c02188ac9af7 0x77c3d6817f02f2 0xaf4163830303d6 0x1dc46bd82ab0552))) (q (q (w 0x35ee3d786e70f62 0xd9431a83df08a9 0x14042b984fd0bae 0x119408485bf0b7a) (w 0xa8c1508cc70f5a 0x1ebc2a386e70f62 0x6c43da81a9034e 0xa9c10c8d7287bf)) (q (w 0xa744f783009ae7 0x7743d68d73057a 0x36b46bd83df13df 0x1cfc09287050e46) (w 0x1eec3de87af024e 0x1b141648b1a87bf 0x33a58dc7af02ba 0x17940ef825b02fe)))) (q (q (q (w 0xc042eb81eb04de 0xa9415e82c70606 0x35ee23287ac9ae7 0x35cc1508db1918a) (w 0x331c37387b1012e 0x12626b9c21d0f5e 0x175c13785fd0962 0x6c40d482bd0602)) (q (w 0x231c6b982ab11ca 0x2c6c5bb8555198e 0xf7c3dc8ce9043a 0x1c8c37387b10f76) (w 0x49c39f81250e0a 0x24ca1efc7bd0f5e 0xa4c18044b182ba 0x2dde49982e31637))) (q (q (w 0x2dda6b9c99304bd 0x57458d4b778962 0x36ce15e82c90d8a 0xb241fd4db58552) (w 0x1dc409f815d0d8a 0x1c8c5bb8db513de 0x163c3de87af0e7e 0x1c14093854707be)) (q (w 0x6a451949ef824a 0x10d41dd85bf054a 0x35dc24784910872 0x11d43d8877109d6) (w 0x6c41524b778f5e 0x1b145bb86a09b6b 0x58c0ae81610cf6 0x2dde6da87b5027e))))) (q (q (q (q (w 0x35cc0bf8179115d 0x42c08482a50352 0x1b9c3d887710f5a 0x8745bb8101043a) (w 0x140461e4b778f72 0x8745bb82a69b6f 0xf7c4f78db30f72 0x49438287230e7e)) (q (w 0x12e2093c1270f7a 0x6e325801b093a 0x22b42ed8cab12d9 0x10c27a43df8436) (w 0x2cec51782f493df 0x1b9c3d887bb109e 0x2dde39187590f5e 0x32ae17a8a67145d))) (q (q (w 0x131c25a849512f5 0x1c8c0c0857b0b4e 0x5d400b85d89b67 0x36e612f81af0352) (w 0x36cc3dc821d054a 0x34d4655826f04e2 0x1ebc37387b10ee2 0x1cfc5bb87230302)) (q (w 0x1d6409381250e0a 0xbd450e825c96ef 0x1b9c3d88d351676 0x49438287230e7e) (w 0x42c3d64a1d8f5e 0xa9415488ad1957 0x1dc417a81ed03ae 0x5fc39f86e70f62)))) (q (q (q (w 0x494382872302f2 0x36f60eb82f49b77 0x1eec4278dbb1439 0x30f43db4a1d8eb2) (w 0x77c28081eb03ee 0x127c3da81b109e2 0xcb26dfc97b092a 0x36fc3d94dc18a3e)) (q (w 0x1ed428e886a9b7f 0x1a846da81a7159e 0x9cc12882a50bfe 0x1c8c3b98dbb04de) (w 0x1c1409387b31b7e 0x155a6ddc73f024a 0x12641f8c55307e2 0x17742fe8dbf8cc2))) (q (q (w 0x37161388dc38bae 0x6a46e28dbd04b1 0x1ee410e8db5054a 0x1cfc37387b11b76) (w 0x16bc09287050e46 0x25ea6ddc58f024e 0x36ec50e4dbd893e 0x15da50ec75916ee)) (q (w 0x10ec463898d07f2 0x7c42ee8661145e 0x20cc5d2829d03be 0x1e62517c2bf0302) (w 0x5c0f888ad00d6 0x20cc12e829d03be 0xafc37387b10ee2 0x158c45884c096ef))))))) (q (q (q (q (q (q (w 0x27bc3da48b1893e 0x86414e88ad1162 0x1b9c15f87b10ee2 0xd543168d9a9b77) (w 0xaf43b9849f1162 0x1cfc50e82c10d8a 0x49c42787bb0eb2 0xaac02385849b37)) (q (w 0x366c3da81b109ea 0x17f424d8dbb04b6 0x5fc0bc81750bae 0xafc2a38b7702ee) (w 0x1eec4278a2f0f66 0x16bc3d78759143a 0x1c8c0928705024e 0x1dc43d886e70e7e))) (q (q (w 0x17640d78da28b0b 0x155c2b7809307ba 0x13ca1eec6390aa6 0x11c6bc8ba7167e) (w 0x33c2ec80e102a2 0x12640d882ab011e 0x17a42fe865907ba 0x5fc0ba85d70bba)) (q (w 0x87412d8ba5198e 0x1dc451785850f72 0x1c1439186e70f62 0x1ebc09385af024a) (w 0x1d6439f8a1d057e 0x1a82023c84f0f76 0x7dc1eecacf13ba 0x146426387b70b4a)))) (q (q (q (w 0xd1c24a861b096a 0x303c6d4847908f6 0x12bc3d787730af6 0xfe422c45858302) (w 0x24c2aa85790f5a 0x6bc15080170bb2 0x5d42ee81df0cc2 0x2e9412f827105da)) (q (w 0x6042c287b9043a 0x16bc37387b10ee2 0xb0436282bf057a 0x312c3da45858b1e) (w 0x11e41a38495093e 0x15ec6078da90a02 0x2e346e24a2f8f66 0x87415f825905da))) (q (q (w 0x176408487ac967f 0x12640d882ab1956 0x17742fe866107e2 0x5fc0bc81750bae) (w 0x28bc3dc821d167e 0x1b9c3d887710b0a 0x1b1415f82bd0b5e 0x2874023858f0582)) (q (w 0x1c14391873f0eb2 0x19ea023c127024a 0xf7c0f7813d02c6 0x1ec43b880bf002e) (w 0x7be01f81010dce 0x161612e826f192d 0xaa40ef81eb03de 0x355400d41ef8302))))) (q (q (q (q (w 0x6a41ef801704ba 0x1ec43b881ef035e 0x4f200dc1810dce 0x7be08080bf0962) (w 0xaa40ef81eb0b0a 0x36e2258c1b107bf 0x1ec43b882a5198e 0x6a2c2c1810dce)) (q (w 0x34d42588585043a 0x11743d6401b8302 0x69c1518b3506ca 0x8642b483cd07be) (w 0x1ecc25887b5093e 0x7bc12f43df8036 0xf7e1ef82a70963 0x1edc316894511d9))) (q (q (w 0x312c28085070b9a 0x176445686490936 0x1ed449982e71956 0x9446d288b10552) (w 0x1ec43b882190436 0x1ecc2a387730dce 0x16160bc817f02ee 0x140426385310f6d)) (q (w 0x127c43584c1119a 0x1ed40d381d710d7 0x5dc2c28db5054a 0x6e00d87b307be) (w 0x225a1efc21d0961 0x1b1412d858584de 0x5d42ec8103011e 0x6bc0d483df02fe)))) (q (q (q (w 0x87447282a5198e 0x1ec43b8801b0f72 0x1c14391873f0dce 0x1eec0238127024a) (w 0xb9428c8b0e8037 0x15da1efc4c90f6e 0x127421986290cba 0x18a625a859b0b3e)) (q (w 0x239250ec2931b65 0x1ee4258c21d0962 0x28763918181143a 0xb942e58c19181d) (w 0x303a517c57b1a22 0x12541728c4b0a02 0x1ecc6de8a2e966b 0x1c140938047143a))) (q (q (w 0x28be00d873f024a 0x195c40384c71609 0x155c2b580970bb2 0x1b9c3b884950aa6) (w 0x195e68887b70b5e 0x13ec2608501175d 0x5dc0bf81d70cae 0xa940d381af0962)) (q (w 0x8746da82a70f6a 0x28743d98a2f0f72 0x49438287230e7e 0x49c00d8d110f6e) (w 0x355200dc7af008e 0xa7431481df039a 0x60425a849d0c96 0x18a60d481de8963)))))) (q (q (q (q (w 0xf7c2584657839a 0x16bc37387b109d6 0x59c23f44b18a8e 0x17242b3839907fe) (w 0x167c2b58c5f0b96 0x8122b3c7bb0b36 0x17dc456860b00ca 0x5c2b384c909a2)) (q (w 0x1b9c3d8877104ba 0x8643dd818105d6 0x7ac258861b144e 0x12bc15e829d03be) (w 0x60432b87af0f76 0x13ac1ef8d9e80cb 0x7bc15543df8a8e 0xf7c3da81b10963))) (q (q (w 0x96412f8d550c96 0x1ec43dd865700ca 0x3452032c1810dce 0x125425a84c70526) (w 0x49c39f806512f6 0x1c8c0c0801b008e 0xc02032c1250e0a 0x2e941efc26f11d2)) (q (w 0x187c19c44d1857a 0x201c1d983bd0ca6 0xa0a19cc4b70a6a 0x17e402086130182) (w 0x60400b8339099a 0x97c25881b103b2 0x34443db8657174a 0x1ee410e84d10b1e)))) (q (q (q (w 0x1ec43b8818100ca 0x1c14391873f0dce 0x1ebc09385af024a 0x10600d804705d6) (w 0x22b43d6804308b9 0x15ac1e6859b0346 0x1dc424f85630ad2 0x77c10c86e70f62)) (q (w 0x1c14391825d002e 0x363a032c73f024a 0x10c2e488ad0ad6 0x30662584f50a02) (w 0x15ac2f488c7019d 0x125424d85630c92 0x5c03287b50182 0x77c0f58a2704ba))) (q (q (w 0x86410d829f053a 0xaf437387b10ee2 0x13443dc87bb0cae 0x11c00d80410f66) (w 0x1c8c09287050f5e 0x962032c1270e7e 0x11c391806507be 0x2832032c01b057a)) (q (w 0x74c2798c4b0086 0x17f424d89ee8183 0x1ed406088ad0bae 0x86c14e82511162) (w 0x1b9c3d887710432 0x5e40bf81770f66 0xc18a8e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(12,30790016745479),(13,102266795900988),(16,727945317275275029472891748392),(32,102266796040278),(35,105565600006230),(36,30225912776728251994562600),(41,129207784136843),(48,66498447197151379519078544),(50,1116994974383783974),(76,102158511920029105136517204),(79,846779546229465235),(88,527418073891008798754985894024),(96,40377754796094623661682247290671456295),(125,128103306305670),(139,846779545692643467),(146,102266796630102),(147,138550948839510),(179,12953297049),(186,1819509227992186914),(194,10846928735012546469894),(195,10847144907794660253702),(196,741812408192726993117202841955650102755032391075051618336),(207,891353100192596835057327996998),(213,264949393987743655112111964166),(219,163425616307353245215308726278),(231,139102986404025),(247,869242011042144279),(252,864786793550454801),(273,34458075451054093767082002),(274,1378164162030886930),(276,101167351906451),(283,1099011912359174291),(364,477901983808778872989948846166),(382,8523265060698026549423),(387,1425454),(388,80273610948675),(399,14794739153262386675778),(413,98531217830747915955060808),(414,98531217821736868208263240),(415,15436677319),(416,13423403142),(419,134156727894228),(420,37781330205429361757511722),(426,127008761258150),(440,12175328513094859710474),(441,99740291233318485568880710),(443,13691871370),(446,51132592922694),(450,4612194960923368480800),(455,129207784546474),(459,6493974575657780330632),(461,16443097184),(462,138554573168781),(485,117112015749264),(493,134156727779427),(494,5050857318948690364545306223632432),(496,102158438020457321854566470),(498,16242082003),(499,14228807826),(500,16242073746),(504,13724936103172116332594),(507,508960090381090833),(509,2535598340523852118897176235712538),(512,959382731724619954),(548,16644776088),(549,20605488388510002600252167781001789506),(571,2515266406971510306941989988876316),(576,16913244316),(577,508960090112655377),(588,194620672491619),(589,194621209362531),(590,194621209395299),(592,8375664079363223412871),(593,16242229475),(594,16242262243),(600,7120830554458789593111),(606,128106460790951),(619,13282160193960348811304),(620,13282196222757367775272),(621,13282196226605859799080),(627,76171477306280015973630128),(648,13429788193594314407980),(649,5755816532299695390737),(650,8597223194669492920470),(651,13429788193594314162220),(662,36574175444400737622622240),(663,170160459558587824708729868625326983553058),(667,15906709713),(669,1085497816351367338),(670,1049465171041706154),(684,98410049232934),(698,1675405039932162132),(699,1675407238955417684),(700,1675407239156768852),(706,139101174210617),(714,75264598447103406402150460),(744,14351864145614343323654),(745,106664910053514),(746,14499438098204019736582),(747,1747451633954258978),(748,14942159955973048975366),(749,15089733908562725388294),(750,1842027226129039394),(752,3186959),(753,3350799),(754,3186967),(757,3350807),(759,3350811),(760,3318049),(761,3350817),(762,1769969632091111458),(763,1787984030600593442),(764,1805998429110075426),(765,14499591248083033849922),(766,3187043),(767,1139547611231617208),(768,3186983),(770,3350823),(771,1427696060410953762),(772,8929021365024385925136),(774,3350833),(775,1751962931102638098),(776,11326598117525976858630),(780,3350845),(781,15705358563),(782,2028448957264014187361744988487686),(783,3187015),(784,14647165200672710262850),(785,3252579),(786,121502545084448),(787,15052993570294320398402),(788,265738769448411174),(789,12064621030353373036610),(790,1139532215182966941),(791,3187019),(794,3187027),(796,3318099),(799,139104597278905),(800,14942313105852063088706),(801,124804368777350),(802,80273610948643),(803,80273610948709),(811,274752016017104934),(813,1035908187906162790),(817,1089951383434608754),(818,1080944184179867760),(819,702641815480746012),(822,122408351372412926619615298),(827,657604719695413264),(859,139104597409977),(864,1116972981198831736),(876,563013181447299101),(881,1053922586415644778),(892,819750794995089425),(893,117269494144201286700302370),(896,623997044324500793411344203952),(897,139101174431904),(899,20771215838527408162086253723348189190),(901,136903694917816),(902,7545932871587363591546438876299346),(903,436896998114123801),(904,75264192600716640590872729),(906,139104530219186),(907,1121515067424317557),(959,122408203798455938494070850),(1028,8855301942176215605295),(1029,508960089509019718),(1030,1117024657036886086),(1031,121510599205058),(1032,1117019159009239136),(1033,1094503917638443206),(1034,544999334170386520),(1035,8855473062466563088465),(1036,247613398103517356856353030178),(1037,129205167055014),(1038,307042076882518952193550516258),(1039,103366643630123),(1040,828762948495417479),(1041,508942495779250208),(1042,1080949679992873053),(1043,101167351095319),(1044,6752310054181652938822),(1045,544988887064903712),(1046,4464621021529240969264),(1047,36574175444396339576045600),(1048,8965991420966902775942),(1049,544971292731129894),(1050,562985691509096496),(1051,544997684566941737),(1052,109962371203209),(1053,1139543212648366288),(1054,1139547611231568050),(1055,851266649557827642),(1056,80273610948694),(1057,80273610948698),(1058,1134987379708313724),(1059,864771402066083904),(1060,80273610948704),(1061,837749804301860922),(1062,819735405792378934),(1063,1116998272918667321),(1064,1040432131183337622),(1065,136351656386614),(1066,1116998272918749241),(1067,1121496924475826326),(1068,14315123807345938333762),(1069,136905506881720),(1070,103366643826827),(1071,9150422783422915862586),(1072,136347227299896),(1073,6899852479376994861102),(1074,102814740168794),(1075,1085473625686343855),(1076,1139547611231699122),(1077,626471110792954147448361238576),(1078,127005875372207),(1079,9298280537558256320614),(1080,1139547611231748312),(1081,1121524407836917846),(1082,1139543210634641553),(1083,1121515067424571552),(1084,2028466290842674116885172300431366),(1085,1044962120432017583),(1086,127005875364010),(1087,1089997560506671187),(1088,1134992872366907451),(1089,562985690770702365),(1090,8929061886975671803965),(1091,1089976668779077696),(1092,15503745190),(1093,544997684231585830),(1094,80273610948686),(1095,1053905541636317280),(1096,102816149790859),(1097,1117025214578606256),(1098,132505715417264),(1099,139101174431901),(1100,16912711773),(1101,138554573168849),(1102,481918149437284378),(1103,4612167953619255418909),(1104,292764765259038737),(1105,11745411121),(1106,6494024117452704669832),(1107,132502963200105),(1108,103366642786347),(1109,12550873242),(1110,16616688732438838669006218255830958086),(1111,247607956756593337525648572422),(1113,544998782736703544),(1114,4612231017210728349721),(1115,91816133935174),(1116,119306676412550),(1117,601711705544336743432958910638),(1118,563016481592983602),(1119,96768768417927),(1120,1116976274834137143),(1121,106115422896285),(1122,563016481593065532),(1123,544999333096251417),(1124,463924642386993199),(1125,544971292731113504),(1126,1139543212648317098),(1127,134697892724786),(1128,139102985822317),(1129,129205167063215),(1130,139102985822269),(1131,508963939007463441),(1132,1139544862318485724),(1133,1116999922856960055),(1134,517967838720778295),(1135,139102986403957),(1136,139100838338653),(1137,16980476124),(1138,517946946456313882),(1139,486447588594638895),(1140,1116981224045748279),(1141,9334899240155627520048),(1142,1085497268072218825),(1143,121509726724252),(1144,76473450479729091858415686),(1145,684599925757370391),(1146,1135040155125456974),(1147,128101225529400),(1148,8892267489015641079864),(1149,1139544860908855483),(1150,1139547609688088764),(1151,1080959577744744497),(1152,869298093920878737),(1153,91812979466262),(1154,563012083009683516),(1155,9150449786876590481433),(1156,563012083009585200),(1157,7084252354570109820987),(1158,995414828352340162),(1159,96768768565387),(1160,105557411618833),(1161,9150670557827942711496),(1162,100616455241779),(1163,995411529817456834),(1164,16712007896),(1165,544999332425170969),(1166,102814672379947),(1167,136903694680169),(1168,563012082808397901),(1169,129204361674891),(1170,684627416971264024),(1171,12953452704),(1172,134156727500899),(1173,1094477526070509718),(1174,136905573728361),(1175,1094477526070542490),(1176,9335137998014409965762),(1177,85767678812187),(1178,14564253847),(1179,133605831188693),(1180,1012659133566734209357168435218),(1181,1094498968359362743),(1182,563016481593032760),(1183,563003285842837578),(1184,517964540790104090),(1185,2028466291749516060052333485178886),(1186,127007620407462),(1187,136905573990589),(1188,562985691307573277),(1189,100063276326966),(1190,563012083009732682),(1191,7674741838960152158348),(1192,1121528813870252208),(1193,869298094524833945),(1194,414381198933614618),(1195,15089945614032249954338),(1196,132502963167313),(1197,72845455022300008735309849),(1198,481939042305957930),(1199,16443203754),(1200,4464621029226963206169),(1201,563003285842771994),(1202,4612172457769041272865),(1203,508966138433773641),(1204,16309305554),(1205,136905506963639),(1206,544992186337779753),(1207,544997684231815238),(1208,98410049232918),(1209,396364600662482969),(1210,1094503917638443208),(1211,84672664223889),(1212,9335142504913780211913),(1213,139104933011682),(1214,463919145969901590),(1215,1035929081647349934),(1216,436897547668758560),(1217,563003285842886688),(1218,508966138500882511),(1219,73450914385104509913620614),(1220,436899197539844125),(1221,136905506881719),(1222,436899747295928345),(1223,1010189298781407367250928271426),(1224,121502545149984),(1225,10738679831),(1226,563003285641101341),(1227,29319808788901229815406618),(1228,136905506832567),(1229,1121530462130856089),(1230,562999985160208413),(1231,109413756493959),(1232,508966138030972976),(1233,133606435250386),(1234,4464621029227030569039),(1235,463919145969926223),(1236,1139547611231781084),(1237,136905506881729),(1238,950360688727310483),(1239,8670987639222433071242),(1240,1139547611298758872),(1241,36272091640008665385730114),(1242,134156727894201),(1243,1121530463943147736),(1244,1044962122311205058),(1245,1040441478105342051),(1246,9150666051479267770566),(1247,1121530463808970968),(1248,129758144512075),(1249,8523413684433464967302),(1250,124801549918278),(1251,508960090381549647),(1252,134698563764284),(1253,3948067152569081397327),(1254,121510599155912),(1255,1085497266327126161),(1256,134702792401050),(1257,129758143471691),(1258,292766415130460189),(1259,4169428084752130891850),(1260,1085473625417711761),(1261,1121528814205984976),(1262,436884901674221593),(1263,101167352135815),(1264,1085473625417687185),(1265,1121530462130938039),(1266,481935743771099215),(1267,436899197002973213),(1268,299613227610234533880162254882),(1269,128654538793115),(1270,8633918497494601515146),(1272,133605831123122),(1273,7674768884197953249416),(1274,9298244509318241714317),(1275,103366643826845),(1276,123617277192009961460531234),(1277,563009333156601885),(1278,616567590700032047328494035089),(1279,16617114724944771795730637837180223498),(1280,124806851911818),(1281,20106865608529699711243525526040936482),(1282,134156726853715),(1283,130307362480202),(1284,14228807831),(1285,1040432681274515591),(1287,15089909585234157207586),(1288,73448811145482248806547516),(1289,102265051635847),(1290,85218258731082),(1291,133603012305043),(1292,75264635322574957228515506),(1293,97311141625888),(1295,9335137998014611202235),(1296,5940540695257981255697),(1297,297140974715023048830106271778),(1298,129207784521837),(1300,128107668988056),(1301,544999332492271641),(1302,16617195862012337906097615151594356742),(1304,2434166482744992868098160277864488),(1305,2271899778577775247328590166507564),(1306,14462751814677760114728),(1307,277330306866276256178097160226),(1308,4243215057748501389391),(1309,309519165997517732023195992098),(1310,4612194984016132972623),(1311,1094478076094898330),(1312,136903694680181),(1313,9187451394952519974969),(1314,562985691509030944),(1315,468430992672743503),(1316,1121523865061171383),(1317,139104396075228),(1318,103366643630131),(1319,4280162584141565976599),(1320,1062978719844114637),(1321,132506990739537),(1322,436899747295928349),(1323,14351864154961266040838),(1324,16644776141),(1325,9335115460773275992221),(1326,136905506832571),(1327,106115489988765),(1328,1085495067505336465),(1329,1643868842524737570),(1330,75264524642109967362801817),(1331,436884902009831449),(1332,544999334170198057),(1333,836885249695074570996701364298),(1334,14905419598461042745378),(1335,277331515939669825595971534882),(1336,132505110683753),(1337,1139516820409286813),(1338,1085473625686147217),(1339,132506990485703),(1340,132506990485680),(1341,168800160858396484364908356664655144878146),(1342,98414009008210),(1343,297137347494842340576483147810),(1344,48384350740487),(1345,14351864145614947368966),(1346,1094504467595583690),(1347,106115489857689),(1348,10201538649),(1349,601692660903840130614291816495),(1350,8966180598543021744322),(1351,12550750362),(1352,481939041164943371),(1353,134156727894203),(1354,1058449279075721355),(1355,101167351947411),(1356,114905475383328),(1357,37783396411922745173442592),(1358,8633923006042299809963),(1359,213862662848611),(1360,138554573152451),(1361,16617195862012337906097615703833329682),(1362,134698295296056),(1363,1094477526137757831),(1364,76472675203001665288863776),(1365,307044495029306091029299265570),(1366,101709188136992),(1367,114905475416096),(1368,508960090381475872),(1369,17614299407965097948433072918719152194),(1370,297137346941367964621597106216),(1371,1121502422705299632),(1372,1044962122311057582),(1373,1139544862318362829),(1374,12282282134),(1375,15503646855),(1376,136905573728345),(1377,136905572950073),(1378,75264634719018382139031584),(1379,101709188038688),(1380,8892393622247847895185),(1381,563003285574426704),(1382,1044962122311344322),(1383,1121515617918664857),(1384,1121502421899804825),(1385,132506721845329),(1386,129758144053347),(1387,1121523865061171353),(1388,562985691509096480),(1389,136905574121655),(1390,139104932921527),(1391,139104597278907),(1392,139104932823227),(1393,136903694885065),(1394,127008761233513),(1395,13060808273374600577066),(1396,517963990832963606),(1397,136905573990583),(1398,102816619405466),(1399,10738647067),(1400,10737639447),(1401,2214813719),(1402,517963990832963654),(1403,136128068501605072126751667837006543773702),(1404,16617195862012337906097615153003773975),(1405,4464580488581832122401),(1406,73449401725068866288173190),(1407,9335174030110232223920),(1408,139104932790456),(1409,139104932823228),(1410,136905574121665),(1411,139104932954300),(1412,1085473624947343376),(1413,76473745668182069678317762),(1414,139104530170044),(1415,139104530301116),(1416,72846340916443688849703106),(1417,76473745654662473696542925),(1418,4611978784842115850287),(1419,8855306453475109773486),(1420,136904768463032),(1421,136902151209120),(1422,124801549918246),(1423,94015492808802),(1424,9187451427389522444336),(1425,414381199000559645),(1426,128100688592944),(1427,309521583996843522005056110626),(1428,74962367014719950362837190),(1429,9187307279764444356668),(1430,57128644878783260614418486),(1431,819741454247182390),(1432,9150404751430072582169),(1433,1058448728716075162),(1434,626472924476813472813390716975),(1435,11812593707),(1436,1058448728715903115),(1437,544988885588344857),(1438,14315123796898765725730),(1440,436899197540114461),(1441,14905419607257471377442),(1442,103916399575194),(1443,292766414593589277),(1444,563016481593114706),(1445,8295805143538884311115381986312224),(1446,436899197137166362),(1447,133605831155925),(1448,1049465722005487791),(1449,132502896590993),(1450,1058449279075868826),(1451,8966176092743431454914),(1452,563016481593163864),(1453,8892380109250009637039),(1454,14564352146),(1455,139104597278899),(1456,1053944579131490442),(1457,132502896558225),(1458,14564352151),(1459,133603280773290),(1460,129207784259722),(1461,100617059221639),(1462,106115221422237),(1463,136905506963643),(1464,106115221553297),(1465,103366643761299),(1466,11745443879),(1468,1121528264047395016),(1469,6899847980174138949714),(1470,130299711848496),(1471,8670879535234290417712),(1472,58639839069350577686372486),(1473,1053944579131490459),(1474,108807751488354105707266086),(1475,12550791307),(1476,1040432681274695830),(1477,684600475714592801),(1479,292766414593564689),(1480,65289853522526062886723734),(1481,124801751007274),(1482,6272586602631016144947),(1483,648580475258585169),(1484,69518621698681120282239015),(1485,1035928531287326854),(1486,130306960687260),(1487,1139544860371943580),(1488,4280162589091381600311),(1489,136904767873113),(1490,517946396499173414),(1491,4169256924873861890073),(1492,3652653506969536118790),(1493,2213875028714240466983),(1494,136901546647641),(1496,100065759912075),(1497,9335043396576328892458),(1498,873799495061913738),(1499,1035927976296177703),(1500,1098993769745629280),(1501,84122774093914),(1502,522480785875066930),(1503,136905574211810),(1504,508963937799503889),(1505,702630267789516861),(1506,8523413685532976595083),(1507,69823804929912089393676462),(1508,891803995953234055),(1509,7084058690442968703023),(1510,562985691509047338),(1511,102815075868819),(1512,133605830893746),(1513,138554371817681),(1514,1135039612953886896),(1515,5903647236803349512281),(1516,105561237168192),(1517,127008760971398),(1518,1094503917571063974),(1519,1035933472713662528),(1520,1094503917638443174),(1521,105560029061184),(1522,12550873258),(1523,1139544862251368636),(1524,127008760971335),(1525,12550873249),(1526,14832787602),(1527,1099011914573693074),(1528,9335151513209392218258),(1529,131947905556497),(1530,1134992874514653275),(1531,85221144526906),(1532,6752301060729179553878),(1533,1116976276981891161),(1534,101717107851414),(1535,102264245534767),(1536,837755298839748666),(1537,6715317457704702402614),(1538,1139543212648366256),(1539,2535600817310809674953263623241762),(1540,481935193277063238),(1541,138548934877277),(1542,9664413743),(1543,1139547611231781052),(1544,106115422945440),(1545,106115422748825),(1546,2028466291749516073564784185065478),(1547,136902151200928),(1548,131957302051037),(1549,76473561182700542774075563),(1550,9335133471323024908448),(1551,106115422748829),(1552,127005338452103),(1553,56825417187140972093505674),(1554,1058470169796796554),(1555,1058470170803527855),(1556,127005405601927),(1557,96768768532615),(1558,9335115465721481019580),(1559,9187577558973468688568),(1560,1121530463741853880),(1561,1990851),(1562,544997684567400496),(1563,4464621031976145002543),(1564,134705611301043),(1565,1139516821147680944),(1566,1121528814205984944),(1567,139104932954299),(1568,1053945129558458539),(1569,1139544862318485692),(1570,1139547610761986268),(1571,481935743771074586),(1572,8892285521561663324305),(1573,486447590205251631),(1574,1094498966547349654),(1575,544999332425162777),(1576,72846525446946367144100034),(1577,139104060145757),(1578,517972787932479526),(1579,414381198463688733),(1580,84122774093878),(1581,136349643120727),(1582,563003285641371677),(1583,16644243545),(1584,83569393999950),(1585,134702523932838),(1586,1053925882802675799),(1587,1089954680358510679),(1588,134702523932822),(1589,134702523932833),(1590,129204428857483),(1591,508966136890007569),(1592,12617998483),(1593,127555698098265),(1594,102816686727318),(1595,3579078226799514755146),(1596,37783396497493888617611329),(1597,76471494575357100204613680),(1598,1139539913106628796),(1599,112163810410637),(1600,1121531011081502914),(1601,7969822190145430036616),(1602,1139545409590984898),(1603,436884901942657053),(1604,75263159416379038799962248),(1605,129758144512204),(1606,14564303000),(1607,16617195862012035674642712044056494086),(1608,9335119983613550919734),(1609,153824911840690535514680318543939011674146),(1610,517972787999858726),(1612,139101174423728),(1613,1134986279256858705),(1614,702640713217220636),(1615,106115490046128),(1616,1139516271525101596),(1617,1053944579198673034),(1618,468430991934480422),(1619,12349530259),(1620,792729748664803426),(1621,47282959638539),(1622,14027415690),(1623,103916198355094),(1624,1135033558256771143),(1625,29319808829440773958754374),(1626,9187573055370552598703),(1627,1094498966211616915),(1628,75264635363083714307678358),(1629,7084252339176946802713),(1630,1117024664487215270),(1631,1040432130981437511),(1632,792729752423284875),(1633,79172421288017),(1634,134156727894237),(1635,544965794837422121),(1636,8707921672960638042283),(1637,1062978719843827886),(1638,106115490046112),(1639,139101174423712),(1640,139101174423697),(1641,12953518237),(1642,1121530463808970936),(1643,12953510045),(1644,1035931830493569198),(1645,7158165463547801387146),(1646,1121523862913605782),(1647,1135039063265132714),(1648,9150675058121249792105),(1649,63228361768982),(1650,133047350132758),(1651,481935193411280922),(1652,1135040155125456982),(1653,1089997561311977543),(1654,8892389116999019921579),(1655,1094498966815842487),(1656,522480785270988887),(1657,9298249016208954138736),(1658,7121289990348647784615),(1659,544999334170386488),(1660,163424406938721689829441093638),(1661,1094478076094898346),(1662,792721505079361617),(1663,2292159898610742275262897157709858),(1664,139104060145781),(1665,1139547609755197624),(1666,1040432681274720431),(1667,73448811145479500027363354),(1668,544983387358937113),(1669,517946396499173398),(1670,139100771729562),(1671,824242304827080728),(1672,139104932995265),(1673,9187564043226314096814),(1674,1139547611231748280),(1675,7181434955),(1676,837748700830187567),(1677,4243215040154167599151),(1678,1139544861982597307),(1679,1035927981665935494),(1680,468430990793433135),(1681,544988887400054809),(1682,8928908745346887942176),(1683,702641815480746077),(1684,684626314707345437),(1685,1053944579198673031),(1686,139104530219195),(1687,9664462895),(1688,508942496047685664),(1689,265742617134940179),(1691,1117024664487215143),(1692,134703195054263),(1693,87971266240647),(1694,4612203968122623287338),(1695,623985859804967667872587481233),(1696,13761780040725162237986),(1697,168800160878696225431341495320059815796770),(1698,37783101309056311947132961),(1699,37783101309056310873382960),(1700,123315045737123898500644930),(1701,544988886527975456),(1702,74960485185533728843595808),(1703,544999332492484681),(1704,9150666051479267631279),(1705,1349351633177341390434147551135137190302253090),(1706,123617129618052973334986786),(1707,9298248950786871181368),(1708,20771621583289988262575999413108670498),(1709,2069053383902597123219543992631330),(1710,97311141593120),(1711,1393961288191071217219777170139925274085834784),(1712,842258351731556438),(1713,797205857883873336),(1714,11745443889),(1715,508963937799643153),(1716,87971467542675),(1717,87971467567251),(1718,133605830836370),(1719,139100838273117),(1720,436899746691678225),(1721,720660606466015270),(1722,6457126125706261487666),(1723,4612194972466428485649),(1725,68725987057750),(1726,106115490013344),(1727,16711688349),(1728,1116976276981907488),(1729,616565172479246244871398096982),(1730,132504641470601),(1731,18777373921608059924081185397051629602),(1732,132504104624303),(1733,6973621448971180490896),(1734,2250768520160596942870),(1736,139104530170013),(1737,436899197137412125),(1738,1328616868608802850),(1739,436899196936232992),(1740,9187523495984113320089),(1742,5755771496303421685792),(1744,85216178167858),(1747,47283362340893),(1748,1139547611231649980),(1749,74959156884873875559202848),(1750,1116998821265514582),(1751,544988887400448073),(1752,4612231017210728595516),(1754,481918149437308975),(1755,1121528813869989997),(1758,1139547611231772903),(1759,1010266066567239224463933095986),(1760,9335137999113586016450),(1761,20605468108576883563903312494657339426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b12067c1ef04b5 0x86e15e82c512a6 0xa0e30b810305a9 0x86c2eb85f90ba2) (w 0x86e13782790d42 0x1dc41558cab019e 0xbac2d786e70f62 0x75c43587b4819f)) (q (w 0x30406781a70362 0x5e40bf81770f66 0x86c0f78d0a8183 0x1ec43b882ab1956) (w 0x87417585af0dce 0x5e406081dd0f72 0x1cfc3dd806502fe 0x49c09287050e46))) (q (q (w 0x196020801b008e 0x36f44348b350f69 0x1c8c10c821d0f72 0x303c60c8da88183) (w 0x344400d82bd1b7a 0x1ecc0328047024e 0x192c6df40cf8082 0xf0400b80708437)) (q (w 0x6840d285350766 0x6bc10d85e30bba 0x96412f84b10362 0x1c637387b10cae) (w 0x177416288970d89 0x13620d0c6e70f62 0x74c2998531069a 0xa0c5d4421b839a)))) (q (q (q (w 0xfc4655821b0bf2 0x9bc0d086510cc2 0x1ec415581ef1b1a 0xbac2d787230dce) (w 0x30468887b70b1e 0x6a46e141a18f66 0x5fc0bc81a10362 0x30406787b900e2)) (q (w 0x1c8c39f86e70f62 0x163c3d9801b0b5e 0x1edc09287050082 0x11c09380651a22) (w 0x40c2ec401b8f5e 0x17e430b82d5020a 0x14642a1404182ea 0x196034867a808f))) (q (q (w 0x233a038cdb50f69 0x146446685c9092a 0xaac0d381b10f6a 0x33e03287988183) (w 0x1b146b58c6d17f1 0x2a6c0f5813f0296 0xb0c59d86a1106a 0x41600d87af0e7e)) (q (w 0x7ac10c8b371799 0x1ed41b588351422 0x1e6439f82c3020a 0x1eec3d687af08ca) (w 0x224c257833c820b 0x123421b864106fe 0x2d0c2a1861f0752 0x1edc2b98501167a))))) (q (q (q (q (w 0x7ac0fb85bd0b7e 0x1b9c3d88771106a 0x11943d782c30f76 0x41438287990f5a) (w 0x41639f87bd0f5e 0x1ebc1618db10f71 0x1eec3de81050e7e 0x49624f8bda820b)) (q (w 0x4fc093cda10279 0x8643d684651536 0x1ebc00d80d704d2 0x9bc39f87bd0586) (w 0x1eec082827f0d42 0x17ec31e843c820b 0x7be1e28c488343 0x262a10dc2890035))) (q (q (w 0xa0e00d8983083e 0x1eb2162c22b04d1 0x4143de87af0506 0xce6115897e8507) (w 0x88a1efca230b79 0xfc615482a5012a 0x1a8414780d70589 0x4143d7828302a2)) (q (w 0x44466d42838036 0x4f410c8da0858b 0x12c606b843d84d2 0x272456244d1851e) (w 0x1eb423282c309b3 0x1cfc08287bd0f5e 0xb1409e45678eb2 0x13ea162c0d71ad6)))) (q (q (q (w 0x2f340d385bf0a02 0x1cfc1618d830946 0x9a410c87af1af6 0x1c400d828f01ae) (w 0x9a410c873f0586 0x1c600d828f01ae 0x12322f1c23f1861 0x1c416183b31656)) (q (w 0x35ec3cc82c50e0a 0x1b14350867b051e 0x4fc0a5815102a6 0x1ef408282830ace) (w 0x1d6400d873f0ee6 0x91435b40718f5e 0x256a141c519020b 0x1a8462f85679532))) (q (q (w 0x28222f4c7af0f76 0x160c2b2826907fe 0x341430d45fb8456 0x155a305c22b0e2a) (w 0xa1c2f44613892e 0x29e461646178036 0x128c466463d8a86 0x17ec49181bd031a)) (q (w 0x1dcc6538a4b19b6 0x124c0f58ad28ca7 0x131c2c9859105f6 0x1ecc24b84b50aa6) (w 0x9ac5c4821902ee 0x1ee42f480d704d2 0x1ebc32987b50c16 0x1d6430b87bb0036)))))) (q (q (q (q (q (w 0x1eb2305c7b700e2 0x2954362461788ce 0x16a422f862d083e 0x2b742c48a4b09c6) (w 0xbe2329c01b0ee6 0xaf42e74657857a 0x107c24782f908be 0x2b742c485390b52)) (q (w 0x1ade00d87b703d6 0x131c3dc84971951 0x1ecc30d8add12d6 0x201e3da801b10da) (w 0x15845a7823507cd 0x8d62bd85630bfe 0x201a329c6530f5d 0x182c10d86530d6e))) (q (q (w 0x1c43ac87af0f6e 0x194e1378d5c8c17 0x1ade2e58c5f1321 0x29ea403cd4305f5) (w 0x12442498461086e 0x1eec3d887710f66 0x1eb41d9886d10d7 0x6c2d787af0f32)) (q (w 0x6a458c65309d6 0x365401048cf90da 0xbec24b820103fa 0x1ec43d984c9100e) (w 0x1eec00d824f0dce 0x201c32988ce900f 0x1d6413788b10f6a 0x182c03885af0f5e)))) (q (q (q (w 0x9f440e46538e0a 0xafc17d8c350772 0x21aa40ec2f9105e 0x13ac3cc87ad0766) (w 0x22c61d9879890d7 0x21b40f587af105e 0x6c38287af10d6 0x3642435c5af0f76)) (q (w 0x324c3dc84331322 0x20bc36283bd1aa6 0x1dc40f58b4705f2 0x2052467c6e70f62) (w 0x324c2e484330ad6 0x30d415e83bd0a02 0x272626482f9105e 0x8424b8b3707e1))) (q (q (w 0x7f417685f50c06 0x1c1412786e70f62 0x272439f827d0036 0x201c264827d119e) (w 0x1b9c3d887710f66 0x1cfc3dd85af0f5e 0x172423d85208043 0xbe436282bd0b96)) (q (w 0x12942ad81eb168e 0x1cfc43682671aa2 0x8400d818d0a4e 0x1d64329886b0f6a) (w 0x86382860b00e2 0x34546d4835f0c59 0x162461843f18bfe 0x11fa301c21b0a4e))))) (q (q (q (q (w 0x147468186538c5a 0x8ec27085c90b96 0x180c6828add0b12 0x180e00d87730436) (w 0x201e56e8589185d 0x32d2435c01b0a4e 0xa41a048cf8a4e 0x12944e4c355098a)) (q (w 0x21ac0c68b89119e 0x182c01086030436 0x86038801b0e0a 0x1eca10dc45f11b1) (w 0x180e37387b1103a 0x9bc14188230f6d 0xce619c801a8507 0x182e2518cc91199))) (q (q (w 0x1d6414181d50672 0xa0e01080710a32 0x127c19cc22b0e29 0x1dcc3168d9c903b) (w 0x233e1e388ec90d7 0x1d640f5820f10d6 0x2abc023486b8a32 0x1cfc525845f10d6)) (q (w 0x1c401081d50f5e 0x180c39f42838506 0x13ac3dd85af0f5e 0xa0c3db81f700e2) (w 0x6a301c0210eb2 0xfbc247486b903a 0x12642b784330aa2 0xee41de864b0c4e)))) (q (q (q (w 0x21ac3dc882f1696 0x1edc0fb8603095e 0x1ec43b884eb0506 0x1d643d7873f0dce) (w 0xa0e3dd802100e2 0x166c2cf83f50aed 0xce619c801a87df 0x9f4301ca630a2d)) (q (w 0x21ae17c82fb057e 0x1e641f583330c41 0xf1419686550966 0x29e433d8517098e) (w 0x7d40f685410a86 0x14041bf886b03d6 0x1ee424b8c4b09ea 0x1ec43b885270672))) (q (q (w 0x1eec2d787730dce 0xce639f87b30362 0x20bc1dc83bd0311 0xce40c4c7b703ee) (w 0x1b9c3d887710c36 0x1eec3d7801b049e 0x145a19cc7b50e7e 0x21ae62584f506fe)) (q (w 0xafc17d827d1ab5 0x93c37387b105f2 0x1cfc0d887bb0036 0x40c11148ed895e) (w 0xba436282a50552 0x6c400d824f0f62 0x1512081c5470e7e 0x245a4f7c4df078e))))))) (q (q (q (q (q (q (w 0x15942e485cb0a3e 0x1dcc11585830206 0xcb2081c9ef0036 0x17342e5851f0b02) (w 0xaf416086c50c5a 0x27bc39f81030ee6 0x245e499873e8207 0x18b40b280b50261)) (q (w 0xaa4080891705d2 0x27bc39f81b10ee6 0x8642c6824c9267 0x40402f80c1065a) (w 0xa1c05a8131026a 0x1dcc316801b0e7e 0x245c15440c182ca 0x245e39f82bd05d2))) (q (q (w 0x24cc16080c10d89 0x40c3dc85e9122e 0x7c40f6867b13de 0x6c447681eb03ea) (w 0x62419c873f0f6a 0x1dc43dd82830f6a 0x93c39f86e70f62 0x1c43d787590036)) (q (w 0xa242ff40c18042 0x26a422f848f083e 0x146430585190036 0xa241f8410383aa) (w 0x5ec30141898ee6 0x312c27a81df06fe 0x1b140c487b9092e 0xbe415e82bf0582)))) (q (q (q (w 0x16bc00d86e70f62 0x5ee39f81b10a4e 0x8d600d8aad0469 0x17741bf86590a2d) (w 0x1ee424b8c4b09ea 0x16bc37387b1046a 0x7c439f81b10a4e 0x21aa11ac17b03da)) (q (w 0x62432c87b9092e 0xaf416086c50bba 0x5ec0f881ed046a 0x40c3da861b0362) (w 0x1cfc37387b10f66 0x40e29385af0036 0x1ebc08184dd15b9 0x7dc32b41038036))) (q (q (w 0x30408187b702f7 0x62603880210eb2 0x189c24784610f59 0xee42d585dd083e) (w 0x259c29984c7099a 0x128c66585010a62 0xafc16086c507e2 0x1ec43b8828905f2)) (q (w 0x1ebc39f87730dce 0x7dc0ea87b30036 0x23f211ac1030f6e 0x2b74270832d0c5a) (w 0xb043628b070a3a 0x6c39f877305f2 0x1edc0fb8189046a 0x1d6403880c10206))))) (q (q (q (q (w 0x16245f341898042 0x40c3db817b046b 0x1d6401080c10312 0xa1c162402180e2) (w 0x160c4bc40c18ee6 0x17242e6862d078e 0x2f5a081c7730a32 0x18b44e38035016a)) (q (w 0x1e643b985cd08be 0xecc5be81030f6e 0x7dc3cc81030f6e 0xba406b81030f6e) (w 0x40e00d80c10e0a 0x4f408089150555 0x5ee0d881df02ee 0xbc40c4caef0551))) (q (q (w 0x1a8406b813f02f6 0x6c43d7801b02a2 0x296a141c7050e7e 0xa0c3da42c5919e) (w 0x54c33d80c10206 0x52c36281510d42 0x3063d7801b027e 0xa3c27084430b55)) (q (w 0xa0e3168b028207 0x8219cc49709e9 0x8603887590182 0x2c82060c4c71a29) (w 0xecc63d837f883e 0x8ec12082668a2f 0x182e1b588e68bd3 0x8232cc7010a81)))) (q (q (q (w 0x845b6801b050a 0x1374104897e8e03 0x15b436b486b851a 0x20cc39a48cf8da6) (w 0x9d417b48e78ed6 0x23f63b5873511db 0x24563b589830eb5 0x1ea248bc2750d71)) (q (w 0x24ce24784291ae2 0x1c924b3c13f1132 0x184411249a99306 0x201423287ca844b) (w 0x9c40fd81748c23 0x232a504c2f705f2 0x6e408b4a0d83ea 0x259e0ac8966822f))) (q (q (w 0x56450ec899091d 0x35b2511c429027e 0x288c3454a27893e 0x10a44c1496792ce) (w 0x28be2ec8b429447 0x25224b3c15f12cd 0x1f5a52dc75d10aa 0x9a2531c233118a)) (q (w 0x226452d8a631156 0x1b2416781370272 0x1f643ae813f02b2 0x10724b3c9670fb6) (w 0xc1a52dc30b061e 0x7ac0bb81db03ce 0x5c404a822494c7 0x12441c185b8844b)))))) (q (q (q (q (q (w 0x109c2108d490c4e 0x2abe0ff82fa94f7 0x27e45044ad384e2 0xeec56986270c82) (w 0x260c24884270842 0x181c1694a0988ca 0x181e23285bc85a7 0x2322595c2cf09b1)) (q (w 0x21bc2d54b35866a 0x2cee2478ab1083e 0x2b121fdc2cf07f5 0x6ec5474b3f8492) (w 0x15742af8bbe968f 0x1b1c504866a8abf 0x1afc36586b502be 0x2cae09f8b2b027e))) (q (q (w 0x259a5a5cacf0b51 0x1b1a595c1591656 0x19ba5b6cbf508ea 0x2cac0af87211ae2) (w 0x2cae0ac813f16da 0x57c5b6cc9b0921 0x5645958899027e 0x2dde23a84d89657)) (q (w 0x9a412480ef0b51 0x4dc113828f056e 0x1d5a595c9671656 0x11d409f86731ae2) (w 0x57c3b581590d7a 0x2eb42aa4b2b9656 0x2df612d826f0832 0xf7a5c6c1f505f1)))) (q (q (q (w 0xf3c1ea81ff03f6 0x1f4a0fdc9e505f2 0x2e3418381fb168e 0x1b2444c87bf059e) (w 0x4fc0ac81370f3a 0x1f3c3ae89670b1e 0x2cac33f87db0dd6 0x156c26041fb82be)) (q (w 0xf5440041ff99aa 0x123c214868a87bf 0x327441549339266 0x326c41549678daa) (w 0x24cc4b38475100a 0x1cac26e872e9657 0x2ebe1b18036968f 0x2fcc33c83b30d0d))) (q (q (w 0x7fe26e81fe97af 0x7ea5fcc49f16dd 0xed43cd41fb82c2 0x123c24984651833) (w 0x31262328490985f 0x169c202835f088d 0x2cc434a4c4b8b52 0x241c34c4b319182)) (q (w 0xed433e48c19182 0x324e4888672920f 0x162464bc2950b51 0x32ae4c885cc9953) (w 0x2e766d48b9d181d 0x1732655c51d1955 0x138c316832d0a3e 0x32d62d485ab0b0e))))) (q (q (q (q (w 0x1fda629c51918a5 0x9a2664c7fd0a32 0xcd462a4d35850e 0xad26a8c1811a87) (w 0xecc2494a9d953a 0x356e28e8ace9aa7 0x3c6bccacf1951 0xae411a81c30a3e)) (q (w 0x19e463787a49b07 0x363e034867c9b1b 0x363c29989e70da1 0x14645eb88091b1a) (w 0xc1c28082df1b06 0x36361da89e69013 0x1d5c3ad86730d7a 0x2f5c24848099012))) (q (q (w 0x36565c6867c9b1f 0x2792404c809187d 0x1a142338d9b87aa 0x36765c6866b0d12) (w 0x7ac47f83a9008d 0x202247fc2f90922 0x4dc0ac81fb027e 0xc1c0af8d2f02be)) (q (w 0x24cc233896683f7 0x1c94506867c9013 0xc1c499c8090f96 0x57c69783071926) (w 0x7ec183813f02b2 0x1674470848e83f7 0x26860fb89a092cf 0x36526cfc13918e9)))) (q (q (q (w 0xa1c63a4d959b3a 0x7ee0fd81391b3b 0x198c32d8d430dc5 0x1a34232867c9a87) (w 0x274616e89d09b43 0x189a6d1c6411685 0x1e12237c47308de 0x11ce187877513ca)) (q (w 0xc1a6d2c3ab1031 0x19020fdc1fb019e 0x57c0fd4db18756 0x115404b85d083f7) (w 0x1b403583a108b6 0x1d4450487409b67 0x1b7439c87450ce2 0x2db2504c7190e86))) (q (q (w 0x56444c888109b2 0xb0c5c64b6d827e 0x28245b687db0cfe 0x1b0a504c021027e) (w 0xbe41608b6d80d2 0x15ec6ca4db983ea 0xb042338ac511fe 0x36e4335867d0cf2)) (q (w 0x2ffc09f8159060e 0x7ec18380211412 0x19fc0fa8a2091ff 0x7ec1838bff11fe) (w 0x1eac5bb86c291ff 0x10844c74a099102 0x23fe0af88fe931f 0x24cc33f8a0d0fb1)))))))) (q (q (q (q (q (q (q (w 0x1c92499c13f02b2 0x214c0ac86b91682 0x8418389330e4e 0x23fe0af88ff03f6) (w 0x23fc3398911060d 0x2ffc18348ff82be 0xd1a488c15f03f6 0x15ec1f884410632)) (q (w 0x86415349338bfe 0x2dde0d882aa9443 0x221460785190d9d 0x35ba5ffc2bd0582) (w 0x2db43354d6f857a 0x41c3614b6d8582 0x2db417c4d958f36 0xb0408382a696db))) (q (q (w 0x2db40fa866b0cfa 0x56409c82690432 0x23fc488828f027e 0x2b3a47fc15f060e) (w 0x118440c4911878a 0x36e62148b4096db 0x36ee25684a90b31 0x5643618b410f35)) (q (w 0x34625a0c7a90852 0x19f268ccb4102be 0x36e6345866b1b72 0xed44158c870da9) (w 0x2d0409f81591b72 0xc1c01088ff1a32 0x19f25a0c15f03f6 0x202609f81591012)))) (q (q (q (w 0xebc68cc5dd08dd 0x20226dcc493091e 0xc1c5a081f502be 0x202647f81fb0042) (w 0x1b2433f82c11719 0x20243a1815902be 0x7ee0fd8307027e 0xc1c0fd815f1925)) (q (w 0x118c230864083f7 0x23fe26e85aa9013 0x2d063f48a950cb5 0x1cbc3968c53091d) (w 0xc4c25f4b8d90a6 0x12145904c538632 0x8bc54e4b21883e 0x36fe02f80849927))) (q (q (w 0x2e762ff84411739 0x118c248837b08b5 0x2a9c3218d6c9b87 0x119c3694aa78466) (w 0x371e11e80f49b8b 0x372615b8a951061 0x371a6e5c4291279 0x3644ef826b0046)) (q (w 0x371e4c1873493bf 0x4c0178dbf1911 0xc5427f87869b7f 0x7060e08dbf0632) (w 0x2b3c01a8c810b51 0x17c1928c819912 0x2d414a812d1a7e 0x320423d85ca9b9b))))) (q (q (q (q (w 0x373e14a858905d2 0x2b3c19684e30b55 0x21345cc8d429ba3 0xc544d789691386) (w 0xc5c189800f0022 0x2e6618383190016 0x3f26a1c0b501e9 0x40c1b1897f04ca)) (q (w 0x16ac2d48587065a 0x4c2081c28f159e 0x350a1b1c0b505d2 0x374e06c826b0046) (w 0xa926eac2ed12cd 0x9a410c81750352 0x28ba6ebc26f04fa 0x28be0fb87e10f12))) (q (q (w 0x34d2529c4c714a5 0x37041624dd98466 0xc6464542c593de 0x2a6e2328a9a9b83) (w 0x3e26edcdbd0fd5 0x377e1438ddd816a 0x35b26f0c1db05e9 0x11626f1c26901a6)) (q (w 0x23861ea855511c2 0x7d43ea89fd0cfd 0x37963bd81eb03ee 0xa3c6f3c4dd0cb1) (w 0x37ae1cd89be9bd3 0x6aa6f6c8551069 0x97c0d5c2710192 0x35b40ef821904b2)))) (q (q (q (w 0x1eb43e1861b0302 0x37be3e287750f82 0xfea6f8c3b31211 0x40408986c70296) (w 0x1f1a1fdc7cd0eea 0x1f146f78df103fe 0x97c4c3826f02ee 0x2fc06a821904b6)) (q (w 0xfec09e82b70572 0x1f343bb858f00da 0x4f20ffc547179e 0xfee0898a951776) (w 0x299626e8acd14c9 0x37c43e38d510f86 0x1ddc3d687c5094a 0x52c4414def8f92))) (q (q (w 0x37bc1fd86c71be7 0x1d0439287cd03fe 0x2fc4b841ff8f36 0x25c6089813d056e) (w 0x10a462e8def8d8e 0x1c943e687cb04ea 0xbd262ec7ad0e82 0x9d412d80c90e0e)) (q (w 0xc1c0ff8c5c8e0f 0x32c0d541ff83f6 0xad410c825f04b2 0x14c20d5c1df034e) (w 0x140c48283bd1ab2 0x3544464c5d9212 0x44c54a813d1ab3 0x44c3614df5979e)))))) (q (q (q (q (q (w 0x124406a814b027a 0x276c53b83a90682 0x130c24a84f10a02 0x31743d284dd0982) (w 0x7740c081790f42 0x1db42c781ab02ee 0x1e8a53bc79f0dca 0x37cc53b86c31bea)) (q (w 0x6ac08986ce94ef 0x12e40d384a70572 0x31760c0833503be 0x1600285ed0219) (w 0x1a1436781131b99 0x69c3118ae69beb 0x40408682b90bda 0x27944b183d507ae))) (q (q (w 0x11cc62e8df506d6 0xdda2f6cdf308ca 0x188e27f838f0236 0x12e40d384950572) (w 0x2b9e0c0833503be 0x1b340898d3b1681 0x5dc5ed4b41979e 0x86406a8d730c86)) (q (w 0x44c54a82b7027a 0x109c2464c5d979e 0x258c1eb83a1191e 0x199a647c46508b2) (w 0xae409e81bf01aa 0x1ad43658c8f0202 0x13ac5738b4118ba 0x1ac03680690bda)))) (q (q (q (w 0x11945e78df314ee 0x25e04b80048bdb 0x11946f989e512c6 0x1dc43da8a7786d6) (w 0x21026fac7990dce 0x2a546fbc13d01aa 0x37cc3624df98226 0x1ac0368df51bf2)) (q (w 0x17b65e785ed0f32 0x1304197880b10dd 0x13d43f88495098a 0x6ac0bb81dd0302) (w 0x37d63ca87e706d6 0x52c17d826f1675 0x1fc462e8c0b0dae 0x1eac6fa87f915ce))) (q (q (w 0x29da2f6c5ed0f7a 0x1cd4390871d0db6 0x2a5462c813c9677 0x37cc35c4a958226) (w 0x1b459d872d152a 0x17b4390873500d6 0x11f41c980848bdb 0x4b409980b701d6)) (q (w 0x4f406a884b00b6 0x1aec6478d6b0202 0x1b40348df30ce2 0x1b743a2873d0ea2) (w 0x7ec18385ed0042 0x9d44b840eb83fe 0x1fda2f6c7a90d86 0x96c0b6827514ee))))) (q (q (q (q (w 0x4f410c80bf1ae6 0x17b42328473056e 0xdac3674b3b9be6 0x2cec080811312c6) (w 0x261a59dcdf30bda 0x4f446780d51866 0x40463c82b70572 0x1b2c36a8c8f0852)) (q (w 0x2b9c5a08c5d0d6a 0x1ac0368b3b09d6 0x1cb2467cdf30bda 0x1ac0368a9514ee) (w 0x1b6c38e87210d72 0x37e459d4b419be6 0x233c035806d0d8a 0x2f3c6f98b410bda))) (q (q (w 0x52c4b886d68bdb 0x201439a82751196 0x331c38345ed8bda 0x9d449e8c8f044a) (w 0x1d3c035806d0852 0x1d1439e87190ea2 0x17b401086dd0e72 0x7fc0fd830701d6)) (q (w 0xe844a1845681d7 0x123c24884270756 0x4f406a8dc883ff 0x2a5435c42258226) (w 0x17b60d98a7688af 0x15ec383c22f17e1 0x25c61d98534919f 0x130426384dd0f8e)))) (q (q (q (w 0x6043e188cf094a 0x1f043d681ab02ee 0x2b3a467c7c50eea 0x1ddc654841f1956) (w 0x233c1fd86c70296 0xe8c24643fb979e 0x37ba467c45f0836 0x1f2c13a82fb0296)) (q (w 0x1e6c0fd830707f6 0x25ec27b8b6687f7 0x356c6544a95981e 0x1c925a0cc3f1677) (w 0x54c33543fb87f6 0x2f3c3834cab8296 0x2382383c57b03f6 0x107409e82570202))) (q (q (w 0x13145ed832f0052 0xf540bb81810f42 0x1e7c3d187a70356 0x17326adc4a50eda) (w 0x117422f81011b06 0x1fa443f836b13ca 0x52c23381fe9b93 0x7fe3ef86ef0d9e)) (q (w 0x117422d83d51b89 0x40408981ff06d6 0x37146c18c3e9b8b 0x356e6ad806b00da) (w 0x2b841cc844108fd 0xae40898c3f1952 0xcbc40588729b07 0x1ed426284c106d6))))))) (q (q (q (q (q (q (w 0x6046ad87990f66 0x356e25281df02ee 0x1b326e2c76f1681 0x2d026f7c87f169a) (w 0x4040898def1112 0x2d04444865a9bdf 0x5dc6f7813d01aa 0x2f3c0d381df15ce)) (q (w 0x2d02573cdc5037e 0x2b9c4204dc58016 0x2b9e0df8bcf1b8a 0x110c567862d18f9) (w 0x69c5738d5a98fb 0xc1c1fd87071b06 0x52c4654ae783f6 0x37be3d486c31ab7))) (q (q (w 0x37d621482750b39 0x119c2e586d50ad6 0x7fc1b5845b08be 0x1eec6ad86c483ff) (w 0x37bc035806d03fe 0x2f6a0ffc1010226 0x1fdc3f7836b1726 0x5dc0c082750f52)) (q (w 0x2fc06a81df04b6 0xae410c81a7027a 0x19920ffc1ff056e 0x196c2808519186e) (w 0xc543c989c309f2 0x89418c800b0626 0x160c5f84b93979e 0xbea5f8cb670562)))) (q (q (q (w 0x261c33388db0296 0x2fc415b813d01aa 0x2d9c0df8bcf1726 0xc1c1fd8ae703fe) (w 0xcc196498783f6 0xc643218399080a 0x17242e580f901ea 0x8f44af8be516d2)) (q (w 0xae45b9813b0236 0x119c4a04033856a 0x2e4e3dd86d51002 0x10a4470825715d1) (w 0x232c0a586c50da6 0x4040898b9303be 0x4c46d825a84af 0x4f410c80bf01aa))) (q (q (w 0x69c5e78257056e 0x7fe0ff8033037e 0x7fa12bc23f0b91 0x7ec1838ae7130e) (w 0x117c57041ff87f6 0x1c84396898793ca 0x2132573c7311296 0x2f3c57381bf1b8a)) (q (w 0x7fc1fd87071b06 0x300c22d4ae783f6 0x233a5c9c1010226 0x140409e85cd017e) (w 0x2e4c15c81a709e6 0x115a467c72106d6 0x1cb463d8b8d0296 0x1c845738853119e))))) (q (q (q (q (w 0x7ec1fd81ff0e46 0x13bc50289e483ff 0x303c6d4850108be 0x2c0a1fdc36b0af6) (w 0xf544f2845788be 0x1d043a483fb0e9a 0x281659d8c0e919f 0x140428c89a10e95)) (q (w 0x15444e9845495cf 0x17242e6856b08be 0x28143a683d515ce 0x124e9c741119e) (w 0x116c27983d70366 0x172422f850113ca 0xdac2b58a810b96 0x1ce436e87490b3a))) (q (q (w 0x1722002c73d0e82 0x2cee2ce856b15ce 0x10a417d814b000a 0x2e644e9874f04ea) (w 0x7fc01087190e7a 0x4f2075c30701d6 0x86469a41ff81ae 0x6443214b8d91c2)) (q (w 0x217408c8d6d0c36 0x24ae119892b056e 0x17b25f8c0d71b39 0x4f22f6c1df00da) (w 0x5dc2f64c038222 0x1b74183828f04d6 0x1d0439e80d70e72 0x3ac5f887510e92)))) (q (q (q (w 0x116c01f8a769ab7 0x356c3a784291502 0x1b74010875108ca 0x1d043a4836b0e72) (w 0x356e0758bf10e7a 0x14425826f1ba5 0x3004233810f0222 0x1d241b5810108b6)) (q (w 0x4f439e84290e82 0x846ad88cf0e9e 0x3ac5f8873d01ae 0x323a002c1fb060e) (w 0x356e036813d0202 0x371606b87450dba 0x37be3a087510e7a 0x173427e84431399))) (q (q (w 0x77c0d38ae71952 0x2736147826b02ee 0x9bc1348ae704ad 0x1d3c39e80d71676) (w 0x35c4e6874f0852 0x840028def0e7a 0x7ec18380eb17e2 0x29dc01f8962800b)) (q (w 0x3ae1b585ed02fe 0x121c2f6caa50b95 0x69c56a49cd88be 0x29de0c081df096a) (w 0x22a641988a903bd 0x123256ac3af1b5d 0x259c4e6859f12b2 0x9d459dc42915cf)))))) (q (q (q (q (q (w 0x216e14a885a9b5f 0x123a6f7c51b139d 0x181c17889f914f6 0x13d424a85610ad6) (w 0x258c08082b9034e 0x27941e683d50ff6 0x1f843c4846506d6 0x1edc3d287c70de2)) (q (w 0x7c40fb87ff0fe6 0x37e630d8b6e94f7 0x155a6fdc76f13fa 0x116424b8101149a) (w 0x1e9c68983d50f42 0x19e42328dfb094a 0x29363cd87ab0f46 0x27946fdc3cd14b9))) (q (q (w 0x37f633e86851b42 0xea428089650921 0x25960f585450a82 0x344a6ffc1811949) (w 0x37f46fc89fd0632 0x37f60f581f5149a 0x38066ff89591395 0x21fc4f284650fe1)) (q (w 0x131c6ff87e90f86 0x37f42528d1317aa 0x37f60f581f5149a 0x252c15b822f0e61) (w 0x11941b589e51726 0x37f4392872d0e6a 0x29360f581f5149a 0x96417983a30921)))) (q (q (q (w 0x60415b84b70432 0x116c26388730202 0x1ef4232836b12ca 0x1eb43cc87230f6a) (w 0x293653d81f7149a 0x2e4e4f2845f1765 0x1f1c3fd836b07aa 0x2ece3f987b70f4a)) (q (w 0x2b8414a8d031ba1 0x340e3b7867910ea 0x1f246a88d130f85 0x35e26fec4a50f8a) (w 0x1e1c3428e0390ea 0x13cc6db8dc89c0b 0x36de6fe836b1c02 0xdac68983390f65))) (q (q (w 0x2e4a19cc7ad0f72 0x1c94398836b1296 0x340c70283391b6e 0x360c25281a71766) (w 0x7dc0f58a4d0e0e 0x1d1a19cc30703ea 0x2594700870789ba 0x1d244e9875108ca)) (q (w 0x1cec3a5873d0e82 0x7ac19c80210e32 0xce6183800503ee 0x9d421488f712c9) (w 0x1eac3d489d388ca 0x29363cc879b0e42 0x1f143fc89d30fed 0x19b419883e09727))))) (q (q (q (q (w 0x2d0c4b286391767 0x16742cf8573098e 0x1dd43e582750852 0x340e3e687c10dd2) (w 0x192c2b589f90c0d 0x129c24d85611b6f 0x69c27a849502e6 0x258c1e681010572)) (q (w 0x26e26e4c547127e 0x37f62638541140e 0x9d421489ef0b3e 0x372434688050fe2) (w 0x30cc681836b1c02 0x7c40fa81eb0a8e 0x9d4214859e9c0b 0xdac1ea893e9c0f))) (q (q (w 0x381c3e588051002 0x2e4c7028bd5098e 0x381653d8a4d03d6 0x38264b282f311ed) (w 0x214c39984651306 0x3722705c7250e6a 0x86467488330302 0x40426382b70b36)) (q (w 0xdac232896312ca 0x1ed43de87bb109e 0x29347058e050f5a 0x2f9a53dca7b03e2) (w 0x9d4214859d0ad6 0x372639787fd0f6e 0x1404080881f09e5 0x8bc400825711c2)))) (q (q (q (w 0x1fdc1b58a9d0432 0x95e6d787a90f96 0x123c6a588091685 0x1ccc404cae705e6) (w 0x1c74392872110a6 0x207e0f587290db6 0x2a7410c81db1065 0x372440f82570f76)) (q (w 0xc1c53d81f703d6 0x36bc4e9875084af 0x1c643a587410e9e 0x7ac19c82570042) (w 0x95e183800503ee 0x16e4196837914dd 0x13845df856b0afa 0x131c6ff87eb093e))) (q (q (w 0x1bc427581f103da 0x7dc39784650fc2 0x12746db8bbe8673 0x274e2a384eb092a) (w 0x2ae253dc3350971 0x2cd43f58db7893e 0x1e940f8833913a6 0x1edc39787e10de2)) (q (w 0x324517433983ee 0xadc10c8b7d0196 0x24fc22c836d0202 0x119419c87fb07aa) (w 0x1edc3d287c70de2 0x7dc3978aa10ffe 0x28be11782b693a7 0x1374550cdff0f85))))))))) (q (q (q (q (q (q (q (q (w 0x37bc5678919098e 0x7d43cd87770cfa 0xa545204dc983d6 0x125464585010b72) (w 0x13743d08181096a 0x37bc4b28acf098e 0x1dbc3d5867908ca 0xf9a702c1eb03ea)) (q (w 0x297415b80a70802 0x1962200c295045e 0x11944b24e0d852a 0x383400588451c1f) (w 0xd945e784ff037e 0x131c2a283a9074e 0x12bc19a8dff0946 0x29f2708ce0503d6))) (q (q (w 0x4042fe82b70932 0x1194709c459167a 0x21fc3ee86ed0fda 0x13ac0fb84dd10de) (w 0x1fc46298e0c90ff 0x1004708887f1c1e 0x10064e981eb1b92 0x2d1c19a81db096d)) (q (w 0x1c8439a8e0f098e 0x274c0fb84010e4a 0xcb42c58c968803 0x37bc7078acf09c6) (w 0x1dcc3d6867b0f7a 0x7d40f589d30802 0x21fe6d88b428803 0x16742b98ad5091a)))) (q (q (q (w 0x1e2423282750852 0x1e943e386f10fc2 0x1cbc3ff87fd0f6e 0x24f468149d383ee) (w 0x1eb43e582750852 0x340e3cd87cd0e4a 0x36c624f822f13e1 0x37266ff8e070fdd)) (q (w 0x32c41d384291965 0x151470783a9100a 0x32c60f58dc9098e 0x37bc659cdb10659) (w 0x131c26f8e070d16 0x26e44f7868c9b63 0x30cc24f8db11c1e 0x17f459e4db183d6))) (q (q (w 0x11941ea8e129c1b 0x20143f286f51002 0x12bc27584c71c0e 0x118c1988da29c23) (w 0x10a4459848d15ea 0x1e54402880304ea 0x383c1d486f70fce 0x32c46d88e110a8a)) (q (w 0x29aa6d8c1f503d6 0x2d0c31c864106ce 0x131c2cd856d0ae6 0x213c2328e0f15aa) (w 0x1ec437387bd0f76 0x29347058db10ee2 0x32ca31cc9d31a06 0x18e2535cdef13de))))) (q (q (q (q (w 0x7ec18380050802 0x107c654440184ae 0x270a659ca390c73 0x17245a084f70016) (w 0x1542005cca90b42 0x12fc24a84f71a02 0x107c57a832f0016 0xf5465987eb1952)) (q (w 0x1edc3d287c70ff6 0x146461f400b952a 0x1faa005cd830016 0x20cc0bb81810982) (w 0xadc15c821909ee 0x172436884c70226 0x259c2b5814b1c0e 0x1edc21482750b3a))) (q (q (w 0x7dc005872f0ffa 0x30b41c98dc08017 0x11c28c835b0b9a 0x100400582b9980a) (w 0x95c00281eb060e 0x37fc383874e8017 0x1d2c70784c71c0e 0xd6c616440183ee)) (q (w 0x1d4460280470a32 0x1d2c39e87410802 0x2c01087190e76 0x140fb81eb04ae) (w 0xbb46af400b860e 0x2bbc22c425785e6 0x11946ec87fb07aa 0x1d2c3ff87b70f8e)))) (q (q (q (w 0x65a2d0c0d703ee 0xa3c63a419793be 0x95c49e470781ae 0x1dd43e487cb0852) (w 0x1e6c3e687c10dd2 0x1ea42148b5893bf 0x95c2cf4a958f4e 0x1f8c4008b598852)) (q (w 0x2d643fb4cb38de6 0xf544f287df0dde 0x131c54a84731966 0x2bb2239ce0f08ca) (w 0x279422e88990202 0x1fe4401836b07aa 0x11ce4ef84730f56 0x10dc21985090c4d))) (q (q (w 0x231463c85b913f2 0x1eec3dc8ce91af6 0x1b9c3d687b50f7a 0x1c1c23987710f62) (w 0x9aa239c0d71256 0x65e1478de9032e 0x383c214825711ed 0x1d440cb87078e9e)) (q (w 0x1d1439d873d0e82 0x11cc01086dd0e72 0x35c0f881ed03d6 0xc1c002800b0b42) (w 0x103407c419783f6 0xa3c5678dd10b52 0x1d446f78707081b 0x1cec338873d0e82)))))) (q (q (q (q (q (w 0x8436e87390e8a 0x35c2d0819717e2 0x7c40fa81ed03d6 0x2c0fd8307000a) (w 0x1fec5778b8c832f 0x1d2c3db87c71bb2 0x25da239c0d703ee 0x10a440445a18202)) (q (w 0x1cf43a088cf0e9e 0x8436e87390e8a 0x65c23981eb17e2 0x7ec18380050016) (w 0x2c0cb84730572 0x140f581fb060e 0x24246a28d30800b 0x177431883728017))) (q (q (w 0x9c4287850d156a 0x2b2c17a89a10a6a 0xbd2005c3b30016 0x140c3d2419784ea) (w 0x2c3e343738f46 0x2e3cd87c10dd2 0x1b42239c2dd0d85 0x11cc4e3863185ba)) (q (w 0x181c2b585a9083e 0x52c2c7800b08ca 0xaf417a826f05f2 0x181c5d689c68017) (w 0x1c943978721165a 0xaf417a826f0016 0x77c48e8d728017 0x1c1c12a841a8e0f)))) (q (q (q (w 0x12342318461156a 0x14d426385ab083e 0x1b5c13883b30226 0x1cd43e687ff0f56) (w 0x52c17a826f0016 0xc1c2c782bd05f2 0x107c59285a48017 0x181c1d989c70ad6)) (q (w 0x1e643db87bd08ca 0x2e15e800b0f5a 0x119426c814b0c61 0x2c0fb87ff0f8e) (w 0x1b1a005c2bd060e 0x37fc366463185ba 0x202616e86b90e8b 0x11cc40482dd0d89))) (q (q (w 0x15ac66a85a7098e 0xbd413786310c0e 0x1b5a318c2bd1be6 0x18c417c814b05ba) (w 0x1a43464631857a 0x18c631883069013 0x11cc35c87450d89 0x25940a584c709ba)) (q (w 0xaf416e8c0b09b2 0x1b5c0a58b3e88e7 0xaf423982dd1816 0x2e00583070c62) (w 0x1f2a239c9170da9 0x1ea2318c72504ea 0x11ca467c72104ea 0xbe40a582f505ba))))) (q (q (q (q (w 0xbd248bc9d3057a 0xb7448ecdf308e6 0x65c402492b857a 0xaf44958a958e6a) (w 0x1b5421486c49257 0x1244246814b05ba 0x16fc28085430752 0x7ac15e8d0308ca)) (q (w 0x13dc1ea8b7a956b 0x26e40898803092a 0x1b5c5ea854112ea 0x23f4703814b098e) (w 0x7ac15e8cb113de 0x1e5c3d587350f7a 0x1f340fa868d100a 0x2c48b892b156a))) (q (q (w 0x2e00281fb060e 0x29dc3a58cd50e8d 0x169c20f84c7138e 0x9d4280874f0b52) (w 0x1d2417a85bf04de 0x181c23280eb0ad6 0x1cf43a087510802 0x8436e87390e32)) (q (w 0x1415e83070016 0xf545278ae88017 0x16ac369856b083e 0x14d42638d150b4e) (w 0x1b44361826f0766 0x3ae17c814b05ea 0x10a424689591c0d 0xdac0ec84f28803)))) (q (q (q (w 0x171c367850111fb 0x245e2ce856b11b2 0xdfe1d9837f138d 0x29520cbc1970e9d) (w 0x107c495c6bb1802 0x65c3a08ca905d2 0x35e20cbc719057a 0x23f43a449598e76)) (q (w 0x15ac2e388d90a02 0x10a4200845f0b3a 0x21d44ac874f04ea 0x7dc0fa874b0ce2) (w 0x1cf43a0819703d6 0xc1c16f80210e32 0x2fc4005c00b000a 0x1cf46e28740832f))) (q (q (w 0x25666d9885891fb 0x15cc56a848d0756 0x35c1478cae94ab 0x103253bc0050016) (w 0xba44954ab590ea 0x29dc3a784290e82 0x65c01088fd0ea2 0x2c00281fb060e)) (q (w 0x2e0888976800b 0x187c31383cf0675 0x132426a85d70bba 0xef41dc82bf032f) (w 0x273424682f51c0e 0x9d421482fb0f36 0x124c5638b2091fb 0xe143d583b30922))))))) (q (q (q (q (q (q (w 0xf541e785749257 0x14341b88575927e 0x16fc317865d035e 0x17e46a383490c0e) (w 0x1e7c3d584650bae 0x25721b8c79b0dca 0x10444f2462f8362 0x6a41a44a779812)) (q (w 0x4d21b8c7ab06e2 0x16ac567805f016a 0x14d422f8da1098e 0xdc45cc83b306fe) (w 0x8413782ef04e2 0x24ac0a9858f0536 0x2e842bf88029257 0x131c3e685a70ad6))) (q (q (w 0xa543d583b30a6a 0xa6c010892b106a 0x24ae0fd8307000a 0x20d4232826f06fd) (w 0x24ac39287210e6a 0xde4567492b800a 0x16fc590c5a914de 0x181c2328b2d8ad6)) (q (w 0x2c8259fc7e10f8e 0x2c860d881a90ad6 0xb0c1a485bd0b7e 0x1e7c3b787ab08ca) (w 0x9bc138879b0dca 0x3684596860696b3 0x702596c67d0d02 0x37341e28111021e)))) (q (q (q (w 0x2cfc59681c19902 0x54c0b781b10352 0xa6c1618a450692 0x2cb600281fb060e) (w 0xf14088810f1b7d 0x20245bdcc811b9a 0x2d645cc8b2d0ffe 0xa6c010826f04e2)) (q (w 0x24ac0fd8307000a 0x2dee3cb8b7a965b 0x2e363ff8809052a 0x1459688350f56) (w 0x2cb649581fb060e 0x37340e081011139 0x20d4034826f0cde 0x1cd43978b990586))) (q (q (w 0x844958b2d0e42 0x140fd83070536 0x1eac23284d88383 0x109c4c0489d8f36) (w 0x1ba43ba8da29257 0x119423684710f82 0x2dec4044b2d89b2 0x22744958b2d0ffe)) (q (w 0x7dc13782ed05e6 0x8642b187a6965b 0x15ac3d08db51a36 0x16f426e87a30c36) (w 0x119470782c31c0a 0x7dc3cd87ab0f4a 0x123402f8cfc975b 0x15ac2d4841f159e))))) (q (q (q (q (w 0x1a1c3e384650c0e 0x13746ff868298f3 0x7d433e8e0f098e 0xf1402f80889967) (w 0x7ac63c8cb31902 0xb0c14a81f503ee 0x7045968bad1732 0xc1c002829b0042)) (q (w 0x2cb45d68b8d03f6 0x7dc002829b0042 0x2cb60fd83070382 0x140414a89cf1901) (w 0x11945cc82c30b7e 0x1c8439a872f0cde 0x7dc0fa8b2d0e4a 0x7ec18381c103d6))) (q (q (w 0x706002829b0042 0x2c824e7c14b0d85 0x16fc1388b9906fe 0x1ad436183490b7a) (w 0x9bc36b86b90d96 0xa6c17c82f50296 0x52c5044b219102 0x131c3a24a098d86)) (q (w 0x1ae43688965187a 0x16fc26c85010296 0x20623a2c1f703d6 0x52c6e183cf1256) (w 0x1f3436b81071646 0x1d1437b87e70f2a 0x2c840f681f11412 0xc1c0e088811816)))) (q (q (q (w 0x706002829b0042 0x233c41a8a4d13a5 0xd942ba47458f56 0x17e43fb865d09fa) (w 0x5bc0d381b10352 0x12b4138834904ea 0x1cca2bac2c30c0e 0x1b6c38e885314aa)) (q (w 0x16fc25685010aea 0x20d431884650c0e 0x118c5b645758586 0x28264e384d509a6) (w 0x239c2fa81811469 0x1f9c37b8735198e 0x239c14f895491cf 0x1e545048ad5091a))) (q (q (w 0x155a473c6f70fce 0x28d610e895587aa 0x25d44dc8803092a 0x200a526c9ef17aa) (w 0x1f44fa88bb146a 0x2ae424a80b5026a 0x11844f487f1149a 0x1ffc473845f08c6)) (q (w 0xbd426382bf1412 0x201413a84291c0e 0x1f9c3ca87cd1012 0x2e642ba87350dee) (w 0xa6c01081c10e8a 0x22ee0fd8307000a 0xd9c24f83df127d 0x29dc5c98a331916)))))) (q (q (q (q (q (w 0xf14565848d084e 0x1e4434585430752 0x16fc20084ad0a02 0x7ac16184650c0e) (w 0x381c2638a4c87bf 0x32c41ef8809100a 0x7d44e98e0b1a06 0x20260f581f703da)) (q (w 0x7043a28b991176 0xc1c002829b0042 0xbe40a586d69177 0xf7c40248e7923a) (w 0x382c6818cb10802 0x7dc0f681f513a6 0x220460588e703d6 0xc1c0e087451176))) (q (q (w 0x706002829b0042 0x197421085791741 0xfc42fc848f0f4e 0x16bc137827105de) (w 0x1dbc3cf86e50b1e 0x2e843d343df857e 0x373c33c45f98ad6 0x1e6c1ef882302a6)) (q (w 0x2e821efc7a50ede 0x17e42e548bb8ad6 0xa546e848e79b52 0x11ec23c845f07be) (w 0xf7e3b7879b11ce 0x9bc1f885f90b51 0x11ec56783df05ea 0x1b0c3cd88e70ede)))) (q (q (q (w 0x263a1efcc870e42 0x177424784911256 0x19f22fcc27105de 0xbec0a9891d9b9e) (w 0xafc14d8b990bf2 0x115c3ba86e90f82 0x1f843c485f888af 0x263e137837f0de2)) (q (w 0xa760ef829d04b1 0x14d4255842714fd 0x274e1d989a118f6 0xe2422d803d00b1) (w 0x29dc313851106ce 0xf624584270842 0x195401e8db30919 0x175c2fb85dd0bbe))) (q (q (w 0x274c3f0878900b3 0xa740b6818102f2 0x16bc4c782fb02a6 0xe2615f8c870b1e) (w 0xbbc288c639091d 0xc2c18683a6931f 0x105a01ec48b007a 0x36cc4e9c30b061e)) (q (w 0x177c32a803d091a 0xf62eb85f70bba 0x5e401e8dcf0d01 0xbec14e815302da) (w 0x16bc1c48527131e 0xafc14d8b99190e 0x14643fa45df88ae 0x182c4d087fb0bef))))) (q (q (q (q (w 0x17342b585011742 0x177c22f8da90b96 0x32c5d4445788ae 0x155c08581090352) (w 0xf5447082a516fa 0x373c34445df843a 0x2e641f8891d0bbe 0x9bc13883f18536)) (q (w 0x115c17c82f502a6 0x54c0bc803c88af 0x17e429382fb053a 0xafc64385af0712) (w 0x172c45d86d28713 0x177c36946559b52 0xbd41378271173a 0x1afc32a845f0712))) (q (q (w 0x115c36386cb0d6a 0x32443964389990e 0x115e280860b1342 0xf7c1c48725160e) (w 0xe260fd8307000a 0x161c0a582c11589 0x117c316847f0d86 0x19e44738aff10ea)) (q (w 0x1e6c3b787210f4a 0x1f843c4881887bf 0xbc4288447f8de2 0x19f470187c68a23) (w 0x28141fd87f28cab 0x177e0f885de8d03 0xfc2340c6810ff5 0x10846d243f1852a)))) (q (q (q (w 0x24ac379878d0fc6 0xbcc5ce848f0922 0xfec367481984de 0xbda473c6d3140a) (w 0xfc4473814b1032 0x7c40f685110bbe 0xf7c14d8b990caa 0xfc60f581f703ea)) (q (w 0x2e8430585f70d01 0x172c2e6856b0a02 0x19541f8845f1b52 0x7d41ef829b1732) (w 0x1cba1f8c1eb03ee 0x19541f884570c7a 0x7dc0fa83df1732 0x7ec183838903d6))) (q (q (w 0xa6c01080050536 0x28da1c4c1c1000a 0x23f415f818102f2 0x12341a682f5053a) (w 0x381c2148967139a 0x7dc6d787a487bf 0x1ea446783df03d6 0x1db4372879f0e42)) (q (w 0x125459a87ee87bf 0x1fdc4008c8b151a 0x117c53b847b1742 0x17343e586d50ad6) (w 0x31ec28084290b92 0xfc664383b31342 0x6040bc8ad5146d 0xbd414e89cd057e)))))))) (q (q (q (q (q (w 0x1f2c3188e071196 0x17e2288c7c10dd2 0x9d43c887e50dea 0xf425688608bbf) (w 0xa740a9816d02f2 0xafc64385df05f6 0x182c6fa8cc8807b 0x172c2e6856b0a02)) (q (w 0xbe464380588bbf 0x1bd43f2879104e2 0xf417a827500d2 0x1662d785df08be) (w 0x6a40ef82510549 0x117c01e82f500b2 0x16bc1f885110bbe 0x294c246403d87be))) (q (q (w 0x1cbc2b5845f0b32 0x115c63d85c90b9a 0xf439288530e66 0x36bc3e3403d87be) (w 0x1bd46d140598f96 0x10841d587910fca 0x1244495842907e3 0xfc2288c2f1091e)) (q (w 0x9d424784911256 0x136c6e443f185e6 0x18b432682c50686 0x1a2c36a85f508f2) (w 0xb163f286f50ffa 0x190426b83cf134d 0x2d0c2fa83ab0c9a 0x36ec24686f10f12)))) (q (q (q (w 0x10a47038daf15aa 0x7b40fb81eb058a 0x52c22f81f103ea 0x117c28883f105ee) (w 0x7dc0f580590bbe 0x16440f872e80b3 0xf7c5cc803d03ee 0xc1c0e083890536)) (q (w 0xf6002829b0042 0x290202cc4dd19b9 0x140428d85bb159e 0x16a448885428383) (w 0x16f42df856b0a02 0x2dec61c8c30858b 0x2da4009868d1416 0x1e5c3fc811100d2))) (q (q (w 0xa9c16188810f56 0x69c09e8101152e 0x9ac0bb817b03be 0xa3c06b82690432) (w 0x1ffc5bd868c8713 0x7d426882c31102 0xc1c147838903ee 0xe2601e800503f6)) (q (w 0x12342df83ab14dd 0x4446e9801287bf 0x1e5c06b813d1ad6 0xfc61618881050e) (w 0x10f617a826f0879 0x189a1f8c0d707e2 0x1444495846308c2 0x1e543e687ab0bba))))) (q (q (q (q (w 0xbc416186f70fce 0x382226bc1f103da 0x1e942328a9b0852 0x136e3cd87a90f56) (w 0x5d44b286351765 0x167c2b984c70bae 0x95c21485470b3a 0x1dd43e589df0f8e)) (q (w 0x1b5212bc7c10dd2 0x52c20f85df9bbe 0x150c1d48491091a 0x17d628084650ffa) (w 0xea41d5854308fd 0x10a456a8573091a 0x181c2df85010bea 0x95e0f5825708ca))) (q (q (w 0xbcc2b9c3a911f1 0x17d60f5848f091a 0xbcc6eb892b0c81 0x1ec14380f48bef) (w 0xf1c19680b7026a 0x167c2638545078a 0x226423184610bee 0x1ffc21485f508be)) (q (w 0x1f343cb88050d1a 0x95c37b87e70f2a 0x7d40f884d709b6 0xfc40f581f703da) (w 0x7ec183838901ae 0xf4002829b0042 0xee40cb859e80f7 0x123c24682ef077a)))) (q (q (q (w 0x20dc50140b78852 0x17342b585010b32 0x117c23184610b96 0x32a205bc429016e) (w 0x1b0c3d1819798fa 0x1dbc06b8c8702f6 0x1e9455a867884af 0x95c0f581f703ea)) (q (w 0x1fea12bc0d70ede 0x1f1c36888e11266 0x1f1463e8cb48713 0xfc614787770d8e) (w 0x24cc0888dd30cc5 0xe241f888e117fe 0x4f408080a5054e 0xa6c643817b0a2e))) (w 0x35c14782690432 0x7e3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,7084333434758779904058),(5,707149264204210315),(12,30790016745479),(13,12483739734),(16,12886425686),(25,76473228907119484482093209),(30,58035376137024715138801729),(32,168796670681530297930579542634284970106886),(35,1139543212648169648),(36,30225912776728251994562600),(41,129207784136843),(44,9187564043223495532694),(48,66498447197151379519078544),(50,79170609209391),(56,138551351525462),(61,76169411032218340200030273),(75,205517995937372217347250667526),(76,102158511920029105136517204),(79,846779546229465235),(88,527418073891008798754985894024),(91,1551026176711748708597677608225210713795010812523844042786),(96,1139547611231354985),(103,9664380975),(117,344407132413523102019945999033887852257328),(125,128103306305670),(129,5132066185525811697936642084176025),(130,16980476089),(139,846779546028187787),(146,1094503917570801798),(147,720658407778377778),(179,12953297049),(186,1819509227992186914),(189,55314259881071643736801327),(194,10846928735012546469894),(195,10847144907794660253702),(196,720658407778377770),(203,76473745627626580334583961),(207,891353100192596835057327996998),(208,2434136767347830231678982132613144),(213,255923412799412638828144482296189241647142),(219,163425616307353245215308726278),(224,5050916750045727144536282087006268),(231,139102986404025),(247,1085484072456175761),(252,864786793550454801),(253,105564794527897),(255,100616052621465),(269,1139544862318485597),(273,34458075451054093767082002),(274,601709890642780653209315942553),(276,101167351906451),(282,1139547611030438076),(283,1099011912359174291),(299,344407131358904670435049647762168258977839),(321,9335174007568431808669),(334,18438295717155611565482022),(348,1139543212648005808),(354,41377109909896338921076030053414567996),(361,307039355139028683867243692060),(364,477901983808778872989948846166),(382,8523265060698026549423),(387,1425454),(388,80273610948675),(399,14794739153262386675778),(412,22747329098213920386971774503132670556034159747119),(413,98531217830747915955060808),(414,98531217821736868208263240),(415,15436677319),(416,13423403142),(419,134156727894228),(420,37781330205429361757511722),(426,127008761258150),(433,9335043381186522202265),(440,23019988986497381301572379659864387656518593798184),(441,1080992561818869838),(443,13691871370),(446,51132592922694),(447,75262421181789881621930032),(450,4612194960923368480800),(452,344407132413602356478884348856890571325466),(455,129207784546474),(459,6493974575657780330632),(461,16443097184),(462,138554573168781),(485,117112015749264),(493,134156727779427),(494,5050857318948690364545306223632432),(495,1393949039022843952076290629080174433319321634),(496,102158438020457321854566470),(498,16242082003),(499,14228807826),(500,16242073746),(503,13724936103721805086776),(504,23112771338994868717190567645251358483881472163887),(507,508960090381090833),(509,76473745663652073382305871),(512,596740296136165301770005258295),(518,616566984871896539324799459478),(542,55314259881048554059817008),(548,16644776088),(549,20605488388510002600252167781001789506),(555,42041642748413524035140690124476956719),(567,123314123386407213708361757),(569,9150404801458388541468),(571,2515266406971510306941989988876316),(575,72539681625894416395108392),(576,16913244316),(577,508960090112655377),(588,194620672491619),(589,194621209362531),(590,194621209395299),(592,8375664079363223412871),(593,16242229475),(594,16242262243),(600,6789226065828122165307),(606,128106460790951),(616,9187302795410363875387),(620,75260244393928839265746976),(627,76171477306280015973630128),(648,5030277769881739569337654013468719),(649,5755816532299695390737),(650,8597223194669492920470),(662,36574175444400737622622240),(663,170160459558587824708729868625326983553058),(667,15906709713),(669,1085497816351367338),(670,1049465171041706154),(684,98410049232934),(687,136905506840755),(691,72842245180744792216436761),(697,8892123343588780810296),(698,41209759577394586146595189684804386863),(699,1675407238955417684),(700,1675407239156768852),(706,139101174210617),(714,75264598447103406402150460),(720,84122707042331),(744,14351864145614343323654),(745,106664910053514),(746,14499438098204019736582),(747,1747451633954258978),(748,14942159955973048975366),(749,15089733908562725388294),(750,1842027226129039394),(751,614083548232036797366181756956),(752,3186959),(753,1121528264047132851),(754,3186967),(756,12685074598),(757,3350807),(758,9335043396577268531256),(759,3350811),(760,3318049),(761,3350817),(762,72842245180746992783466545),(763,75289366761330319969751865806896601843597687238531143221069078562),(765,1139544311220076727),(766,3187043),(767,1139547611231617208),(768,3186983),(769,307042983687564127607688855586),(770,3350823),(771,563013731606028348),(772,8929021365024385925136),(773,3984978655114472939567),(774,3350833),(775,1751962931102638098),(776,1135043453593067613),(777,517972787932577842),(779,53332555776029),(780,3350845),(781,15705358563),(782,2028448957264014187361744988487686),(783,3187015),(784,14647165200672710262850),(785,1058470169796755611),(786,121502545084448),(787,15052993570294320398402),(788,265738769448411174),(789,12064621030353373036610),(790,1139532215182966941),(791,3948044634570407501871),(792,1116992769186340921),(794,3187027),(796,139104932274265),(798,9335137998562622144688),(799,139104597278905),(800,14942313105852063088706),(801,124804368777350),(802,80273610948643),(803,80273610948709),(809,9335047913376606388418),(811,103908211294240),(812,76171514199765411928932528),(813,1035908187906162790),(817,1089951383434608754),(818,1080944184179867760),(819,702641815480746012),(822,122408351372412926619615298),(827,657604719695413264),(859,76473708774667528610521120),(864,1116972981198831736),(876,563013181447299101),(881,1053922586415644778),(892,819750794995089425),(893,117269494144201286700302370),(896,102265320087638),(897,139101174431904),(899,56523185718672083380461606),(901,136903694917816),(902,7545932871587363591546438876299346),(903,436896998114123801),(904,75264192600716640590872729),(906,139104530219186),(907,1121515067424317557),(930,623996739915699500437438160943),(959,122408203798455938494070850),(1027,9335174029561080250551),(1028,343045835859413406165526777919612677136431),(1029,508960089509019718),(1030,1117024657036886086),(1031,121510599205058),(1032,1117019159009239136),(1033,1094503917638443206),(1034,544999334170386520),(1035,8855473062466563088465),(1037,129205167055014),(1038,1139544312159985847),(1040,828762948495417479),(1041,508942495779250208),(1042,1080949679992873053),(1043,101167351095319),(1044,6752310054181652938822),(1045,544988887064903712),(1046,4464621021529240969264),(1047,36574175444396339576045600),(1048,8965991420966902775942),(1049,544971292731129894),(1050,562985691509096496),(1051,544997684566941737),(1052,109962371203209),(1053,1139543212648366288),(1054,1139547611231568050),(1055,851266649557827642),(1056,80273610948694),(1057,80273610948698),(1058,1134987379708313724),(1059,864771402066083904),(1060,80273610948704),(1061,837749804301860922),(1062,819735405792378934),(1063,1116998272918667321),(1064,1040432131183337622),(1065,136351656386614),(1066,1116998272918749241),(1067,1121496924475826326),(1068,14315123807345938333762),(1069,136905506881689),(1070,103366643826827),(1071,9150422783422915862586),(1073,6899852479376994861102),(1074,102814740168794),(1075,1085473625686343855),(1076,1139547611231699122),(1077,75264524651099022461124785),(1078,127005875372207),(1079,9298280537558256320614),(1080,1139547611231748312),(1081,1121524407836917846),(1082,1139543210634641553),(1083,1121515067424571552),(1084,2028466290842674116885172300431366),(1085,1044962120432017583),(1086,127005875364010),(1087,136129065361747254362354914658269148864546),(1088,1134992872366907451),(1089,562985690770702365),(1090,8929061886975671803965),(1091,1089976668779077696),(1092,15503745190),(1093,544997684231585830),(1094,80273610948686),(1095,1053905541636317280),(1096,102816149790859),(1097,1117025214578606256),(1098,132505715417264),(1099,139101174431901),(1100,16912711773),(1101,138554573168849),(1102,76171513551162394534182944),(1103,4612167953619255418909),(1104,292764765259038737),(1105,11745411121),(1106,6494024117452704669832),(1107,132502963200105),(1108,465521976517774797329270169638),(1109,12550873242),(1110,16616688732438838669006218255830958086),(1111,247607956756593337525648572422),(1112,62128917233745),(1113,544998782736703544),(1114,4612231017210728349721),(1115,91816133935174),(1116,119306676412550),(1117,9039422560108445917239),(1118,563016481592983602),(1119,96768768417927),(1120,1116998270905163831),(1121,106115422896285),(1122,563016481593065532),(1123,544999333096251417),(1124,463924642386993199),(1125,544971292731113504),(1126,1139543212648317098),(1127,1116992768381034553),(1128,139102985822317),(1129,129205167063215),(1130,139102985822269),(1131,508963939007463441),(1132,1139544862318485724),(1133,1116999922856960055),(1134,517967838720778295),(1135,139102986403957),(1136,76471494584361000857124890),(1137,16980476124),(1138,517946946456313882),(1140,1116981224045748279),(1141,9334899240155627520048),(1142,544971293066715168),(1143,121509726724252),(1144,76473450479729091858415686),(1145,684599925757370391),(1146,1135040155125456974),(1147,128101225529400),(1149,1139544860908855483),(1151,1121528813870317752),(1152,869298093920878737),(1153,91812979466262),(1154,563012083009683516),(1155,648571678695759951),(1156,563012083009585200),(1157,7084252354570109820987),(1158,995414828352340162),(1159,96768768565387),(1160,75264524579050225254211729),(1161,9150670557827942711496),(1162,9298023757610289201184),(1163,2821372336372769851675399036493443356342738972),(1164,16712007896),(1165,544999332425170969),(1167,136903694680169),(1168,563012082808397901),(1169,129204361674891),(1170,684627416971264024),(1171,12953452704),(1172,134156727500899),(1174,136905573728361),(1175,1094477526070542490),(1176,9335137998014409965762),(1178,14564253847),(1179,133605831188693),(1180,1012659133566734209357168435218),(1181,1094498968359362743),(1182,563016481593032760),(1183,563003285842837578),(1184,517964540790104090),(1185,2028466291749516060052333485178886),(1186,127007620407462),(1187,136905573990589),(1188,562985691307573277),(1189,100063276326966),(1190,563012083009732682),(1191,7674741838960152158348),(1192,1121528813870252208),(1193,869298094524833945),(1194,517967839324987442),(1195,15089945614032249954338),(1196,136128234736234184260452964292328853725218),(1197,72845455022300008735309849),(1198,481939042305957930),(1199,16443203754),(1200,4464621029226963206169),(1201,563003285842771994),(1203,76471494611385897223389216),(1204,16309305554),(1205,136905506963639),(1206,544992186337779753),(1207,544997684231815238),(1208,508963939007717424),(1209,396364600662482969),(1210,1094503917638443208),(1211,84672664223889),(1212,9335142504913780211913),(1213,139104933011682),(1214,463919145969901590),(1215,1035929081647349934),(1216,436897547668758560),(1217,563003285842886688),(1218,508966138500882511),(1219,76473745411405962954817615),(1220,436899197539844125),(1221,136905506881719),(1222,436899747295928345),(1224,121502545149984),(1225,10738679831),(1226,563003285641101341),(1227,29319808788901229815406618),(1228,136905506832567),(1229,1121530462130856089),(1230,562999985160208413),(1231,109413756493959),(1233,133606435250386),(1234,4464621029227030569039),(1235,463919145969926223),(1236,6715177846115918069792),(1237,136905506881729),(1238,950360688727310483),(1239,8670987639222433071242),(1240,1139547611298758872),(1241,36272091640008665385730114),(1242,134156727894201),(1243,1121530463943147736),(1244,1044962122311205058),(1245,1040441478105342051),(1246,9150666051479267770566),(1247,1121530463808970968),(1248,129758144512075),(1249,8523413684433464967302),(1250,124801549918278),(1251,508960090381549647),(1252,127008760971415),(1253,3948067152569081397327),(1255,702614873418768417),(1256,134702725046426),(1257,5906292803),(1258,292766415130460189),(1259,4169428084752130891850),(1260,1085473625417711761),(1261,1121528814205984976),(1262,436884901674221593),(1264,1085473625417687185),(1265,1121530462130938039),(1266,481935743771099215),(1267,436899197002973213),(1268,299613227610234533880162254882),(1269,128654538793115),(1270,8633918497494601515146),(1271,1085494517279621265),(1272,133605831123122),(1273,7674768884197953249416),(1275,103366643826845),(1276,123617277192009961460531234),(1277,563009333156601885),(1278,616567590700032047328494035089),(1279,16617114724944771795730637837180223498),(1280,124806851911818),(1283,130307362480202),(1286,4464404830053214715921),(1287,15089909585234157207586),(1288,73448811145482248806547516),(1289,102265051635847),(1290,85218258731082),(1291,133603012305043),(1292,75264635322574957228515506),(1293,97311141625888),(1294,1134992874514612256),(1295,9335137998014611202235),(1296,98410317701146),(1297,4612231007314721300512),(1298,129207784521837),(1299,1094503917570900114),(1300,128107668988056),(1301,544999332492271641),(1302,16617195862012337906097615151594356742),(1303,133603280773274),(1304,2434166482744992868098160277864488),(1306,4243192539750297198647),(1307,277330306866276256178097160226),(1308,4243215057748501389391),(1309,309519165997517732023195992098),(1310,4612194984016132972623),(1311,1094478076094898330),(1312,136903694680181),(1313,9187451394952519974969),(1314,562985691509030944),(1315,468430992672743503),(1316,1121523865061171383),(1317,139104396075228),(1319,4280162584141565976599),(1320,1062978719844114637),(1323,14351864154961266040838),(1324,16644776141),(1325,5839020054),(1326,136905506832571),(1327,106115489988765),(1328,1085495067505336465),(1329,401447),(1330,75264524642109965886406809),(1331,436884902009831449),(1332,544999334170198057),(1333,601711705544336747831340957841),(1334,14905419598461042745378),(1335,277331515939669825595971534882),(1336,132505110683753),(1337,1139516820409286813),(1338,1085473625686147217),(1340,132506990485680),(1341,463924643528040486),(1342,98414009008210),(1343,297137347494842340576483147810),(1344,48384350740487),(1345,14351864145614947368966),(1346,1094504467595583690),(1347,106115489857689),(1348,10201538649),(1349,601692660903840130614291816495),(1350,8966180598543021744322),(1351,12550750362),(1352,481939041164943371),(1353,134156727894203),(1354,76171477040505504209010736),(1356,114905475383328),(1358,1053945679448522926),(1359,213862662848611),(1360,69517071955980309653545007),(1361,16617195862012337906097615703833329682),(1362,134698295296056),(1363,8965959894120512241802),(1364,76472675203001665288863776),(1365,307044495029306091029299265570),(1366,101709188136992),(1367,292764764856385553),(1368,508960090381475872),(1369,17614299407965097948433072918719152194),(1370,42041886283435012336624115646599446673),(1371,1121502422705299632),(1372,1044962122311057582),(1373,1139544862318362829),(1374,12282282134),(1375,15503646855),(1376,136905573728345),(1377,136905572950073),(1379,101709188038688),(1380,8892393622247847895185),(1381,563003285574426704),(1382,1044962122311344322),(1383,1121515617918664857),(1384,1121502421899804825),(1385,292764215100571665),(1386,544988887400439881),(1387,1121523865061171353),(1388,562985691509096480),(1389,136905574121655),(1390,139104932921527),(1391,139104597278907),(1392,139104932823227),(1393,136903694885065),(1394,127008761233513),(1395,626470504595802672282905280568),(1396,517963990832963606),(1397,136905573990583),(1398,102816619405466),(1399,10738647067),(1400,10737639447),(1401,2214813719),(1402,517963990832963654),(1403,136128068501605072126751667837006543773702),(1404,16617195862012337906097615153003773975),(1405,4464580488581832122401),(1406,73449401725068866288173190),(1408,139104932790456),(1409,139104932823228),(1410,136905574121665),(1412,1085473624947343376),(1413,76473745668182069678317762),(1414,139104530170044),(1415,139104530301116),(1416,72846340916443688849703106),(1417,76473745654662473696542925),(1418,4611978784842115850287),(1419,8855306453475109773486),(1420,136904768463032),(1421,136902151209120),(1422,124801549918246),(1423,94015492808802),(1425,414381199000559645),(1426,128100688592944),(1427,309521583996843522005056110626),(1428,74962367014719950362837190),(1429,76171476923422911161360416),(1431,819741454247182390),(1432,1116992773347090489),(1433,1058448728716075162),(1434,3800470679781707800623),(1435,11812593707),(1436,1058448728715903115),(1437,626470504595802672282905272376),(1438,14315123796898765725730),(1439,22747295584475692417391318430356370994264449286178),(1440,9335174026809885286553),(1441,14905419607257471377442),(1442,103916399575194),(1443,9187527987483609186358),(1444,563016481593114706),(1445,9187577539179641766041),(1446,436899197137166362),(1447,133605831155925),(1448,1049465722005487791),(1449,132502896590993),(1450,1058449279075868826),(1451,8966176092743431454914),(1452,2810232841676069059989179153024219610263978031),(1453,8892380109250009637039),(1454,14564352146),(1455,139104597278899),(1456,1053944579131490442),(1457,132502896558225),(1458,14564352151),(1459,133603280773290),(1460,129207784259722),(1461,100617059221639),(1463,136905506963643),(1464,106115221553297),(1465,103366643761299),(1466,11745443879),(1467,481917599077490714),(1468,1121528264047395016),(1470,75259875414005870571700246),(1471,8670879535234290417712),(1472,58639839069350577686372486),(1473,1053944579131490459),(1474,108807751488354105707266086),(1475,12550791307),(1476,1040432681274695830),(1477,684600475714592801),(1479,292766414593564689),(1480,65289853522526062886723734),(1482,6272586602631016144947),(1483,648580475258585169),(1484,7195067958344651825231),(1485,1035928531287326854),(1487,1139544860371943580),(1488,4280162589091381600311),(1489,136904767873113),(1490,517946396499173414),(1491,4169256924873861890073),(1492,3652653506969536118790),(1493,2213875028714240466983),(1494,343046001181123629980404498881252640038959),(1495,128102769434758),(1496,100065759912075),(1498,873799495061913738),(1499,1035927976296177703),(1500,1098993769745629280),(1501,84122774093914),(1502,522480785875066930),(1503,136905574211810),(1504,508963937799503889),(1505,702630267789516861),(1506,8523413685532976595083),(1507,69823804929912089393676462),(1508,891803995953234055),(1509,7084058690442968703023),(1510,562985691509047338),(1511,102815075868819),(1512,133605830893746),(1513,138554371817681),(1514,1135039612953886896),(1515,131951059804241),(1516,105561237168192),(1517,127008760971398),(1518,1094503917571063974),(1519,1035933472713662528),(1520,1094503917638443174),(1521,105560029061184),(1522,12550873258),(1523,1139544862251368636),(1524,127008760971335),(1525,12550873249),(1526,14832787602),(1527,1099011914573693074),(1528,12550856857),(1529,131947905556497),(1530,1134992874514653275),(1531,85221144526906),(1532,1121529913650503867),(1533,1116976276981891161),(1534,101717107851414),(1536,837755298839748666),(1537,87971467542667),(1538,1139543212648366256),(1539,2535600817310809674953263623241762),(1540,481935193277063238),(1541,138548934877277),(1542,9664413743),(1543,1139547611231781052),(1544,106115422945440),(1545,106115422748825),(1546,2028466291749516073564784185065478),(1547,136902151200928),(1548,53332354408465),(1549,76473561182700542774075563),(1550,9335133471323024908448),(1551,106115422748829),(1552,127005338452103),(1553,56825417187140972093505674),(1554,1058470169796796554),(1555,1058470170803527855),(1556,127005405601927),(1557,96768768532615),(1558,9335115465721481019580),(1559,563003285641101329),(1560,1121530463741853880),(1561,1990851),(1562,544997684567400496),(1563,4464621031976145002543),(1564,134705611301043),(1565,1139516821147680944),(1566,1121528814205984944),(1567,139104932954299),(1568,1053945129558458539),(1569,1139544862318485692),(1570,1139547610761986268),(1571,481935743771074586),(1572,563003285842821152),(1573,1121530462466408600),(1574,1094498966547349654),(1575,544999332425162777),(1576,72846525446946367144100034),(1577,15571148995),(1578,517972787932479526),(1579,414381198463688733),(1580,84122774093878),(1581,136349643120727),(1582,581901640867029506854004924471),(1583,16644243545),(1584,83569393999950),(1585,134702523932838),(1586,1053925882802675799),(1587,1089954680358510679),(1588,134702523932822),(1589,134702523932833),(1590,129204428857483),(1591,508966136890007569),(1592,12617998483),(1593,127555698098265),(1594,102816686727318),(1595,3579078226799514755146),(1597,76471494575357100204613680),(1599,112163810410637),(1601,7969822190145430036616),(1602,1139545409590984898),(1603,436884901942657053),(1604,75263159416379038799962248),(1605,129758144512204),(1606,14564303000),(1607,2535548817784124703981159433060358),(1609,1094503364929478830),(1610,517972787999858726),(1611,136905573990553),(1612,139101174423728),(1613,1134986279256858705),(1614,702640713217220636),(1615,106115490046128),(1616,1139516271525101596),(1617,1053944579198673034),(1618,468430991934480422),(1619,12349530259),(1620,139104932790425),(1621,702640713217089569),(1622,14027415690),(1623,103916198355094),(1625,338961283367604227455515437250552380399663),(1627,1094498966211616915),(1628,75264635363083714307678358),(1629,7084252339176946802713),(1630,1117024664487215270),(1631,1040432130981437511),(1632,792729752423284875),(1633,79172421288017),(1634,134156727894237),(1635,544965794837422121),(1637,1062978719843827886),(1638,106115490046112),(1639,139101174423712),(1640,139101174423697),(1641,12953518237),(1642,1121530463808970936),(1643,12953510045),(1644,1035931830493569198),(1645,7158165463547801387146),(1646,1121523862913605782),(1647,1135039063265132714),(1648,9150675058121249792105),(1649,63228361768982),(1650,133047350132758),(1651,481935193411280922),(1652,1135040155125456982),(1653,1089997561311977543),(1654,8892389116999019921579),(1655,1094498966815842487),(1656,522480785270988887),(1657,9298249016208954138736),(1658,7121289990348647784615),(1659,544999334170386488),(1660,163424406938721689829441093638),(1661,1094478076094898346),(1663,2292159898610742275262897157709858),(1666,1040432681274720431),(1667,73448811145479500027363354),(1668,544983387358937113),(1669,517946396499173398),(1670,139100771729562),(1671,824242304827080728),(1672,139104932995265),(1673,9187564043226314096814),(1674,1139547611231748280),(1675,7181434955),(1676,2028481148842970340616565392949277),(1678,1139544861982597307),(1679,1035927981665935494),(1680,468430990793433135),(1681,544988887400054809),(1682,8928908745346887942176),(1683,702641815480746077),(1684,684626314707345437),(1685,1053944579198673031),(1686,139104530219195),(1687,9664462895),(1688,508942496047685664),(1689,265742617134940179),(1690,100617260572822),(1691,1117024664487215143),(1692,134703195054263),(1693,87971266240647),(1694,4612203968122623287338),(1695,623985859804967667872587481233),(1696,13761780040725162237986),(1697,6789122481387425939592),(1700,123315045737123898500644930),(1701,544988886527975456),(1702,74960485185533728843595808),(1703,544999332492484681),(1704,34760565381070958293868591),(1705,508960090113040416),(1706,123617129618052973334986786),(1707,9298248950786871181368),(1708,689133765914607694),(1709,26587602586654101754553393447250026530),(1710,97311141593120),(1712,842258351731556438),(1713,797205857883873336),(1714,11745443889),(1715,508963937799643153),(1716,87971467542675),(1717,87971467567251),(1718,133605830836370),(1719,139095536541757),(1720,436899746691678225),(1721,720660606466015270),(1722,6457126125706261487666),(1723,4612194972466428485649),(1724,1139547608614191257),(1725,68725987057750),(1726,106115490013344),(1727,16711688349),(1728,1116976276981907488),(1730,132504641470601),(1731,18777373921608059924081185397051629602),(1732,132504104624303),(1733,6973621448971180490896),(1734,3579078221298600747025),(1735,1080943081916432416),(1736,139104530170013),(1737,436899197137412125),(1738,85767141941275),(1739,436899196936232992),(1740,9187523495984113320089),(1741,4243233072696968011855),(1742,102816619372694),(1743,102816686727329),(1744,1134986277444886544),(1747,47283362340893),(1748,1139547611231649980),(1749,74959156884873875559202848),(1750,1116998821265514582),(1754,481918149437308975),(1755,8966176093294126612654),(1756,16617317558944328257661426551104995357),(1757,8121000024),(1758,1139547611231772903),(1761,436899196801646618),(1763,76169041687463665823301664),(1764,5030607065559335910252632764506159),(1765,4612231017210728603704),(1768,75264524556529478338543769),(1769,6789226065828391362695),(1770,5131915131752229028287354264494112),(1771,549926714077301189170207503158583293763618),(1773,76473745663680669274734694),(1774,7969822190145430036630),(1776,292766964886396967),(1777,8966135534505979953305),(1778,616567590330745831199848407087),(1779,76171514199764862173118640),(1781,9187564043225642942560),(1782,614076294640067964114970304560),(1783,1085496716571312273),(1784,4612194984015663063088),(1787,5903651742052110123094),(1788,1121529913583386811),(1789,136905506644051),(1790,596756921781207461911952433226),(1791,3837386685927263756335),(1792,4888496501716447139873966791254063),(1793,76473745654648177293467793),(1795,4464580493531110973495),(1798,13097638688033935319074),(1799,72846340484034894850695217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c1608aef0711 0x35c14782690432 0x2ad433e438983ee 0x2ad434244d78eee) (w 0xea431244db8f0e 0x145e28c80470b9a 0x42c084806d1751 0x6c41b582ab09ea)) (q (w 0x864178851709b6 0x7b40f5828f04d2 0x135c09381f103ea 0xfc40f581f50712) (w 0xa3c134821904ae 0xafc05b412781ae 0x1674177848e816f 0x17342b5845f04af))) (q (q (w 0x2dc3d285190b92 0x1e7c3d487a30852 0x2de3cd876d0dca 0x1f2c3e3842918f5) (w 0x107c21485de8713 0x190a1f8c0d718f6 0x35ac0888b691ba6 0x5dc0ef81a7027a)) (q (w 0x35c0bd87f304d6 0x1b8a26bc6d1050e 0x374c09e8d6b0222 0x136e367828701ae) (w 0x8642ad85531001 0x322c69a84950ad6 0x146406b86d508f6 0x177c21482568bbf)))) (q (q (q (w 0x17242e6856b08be 0xfc426b84db0a32 0x321c0bd843d016e 0x15ac6a740b781ae) (w 0x375c2e584930c82 0x118c23082ed05e6 0x10a42fa8ae708be 0x1b943cf87a90f4a)) (q (w 0x7dc0f5879b0eda 0xfc61788dd484af 0xfc4258c2870961 0xfc60fb87fd0852) (w 0x2cec3e5860b0fed 0x145c22f85cd0a02 0x7ac17882ed0a22 0x118c23085f689af))) (q (q (w 0x1bbc21485f51676 0x1fdc3e287850fbe 0x62226dc4d703d6 0xae426d41898362) (w 0x95c1f884d70312 0x49c06b80b703d6 0x7ec183803d00f6 0xf6002829b0042)) (q (w 0x1e94390827106e1 0x11943e2407b85ea 0x131c58c40b78ff2 0x9bc093c3b30a6a) (w 0xd2212bc2bd05ea 0x1cbc3ff87f30362 0x6a459f425784ae 0x1ffc378834904e2))))) (q (q (q (q (w 0x95c27581270e5e 0x163c14d807b1732 0x1ee15e82f504de 0xf7a093cb590e41) (w 0x181c0d4856b1582 0x1bbc05b834904e2 0x1cb43fc87c50fbe 0x185212bc2f504de)) (q (w 0x674140871d0bb2 0x1b40b8809504a2 0x36d415481df00d6 0x131c55042818362) (w 0x19f41e2853f13b6 0x16fc2568a6e86e3 0x1194303816f0352 0xf7e17a82710692))) (q (q (w 0x14fc2638dff10dd 0xdc41ef868d078a 0xde429382f902a6 0x2d1c24a8a4687bf) (w 0xf1429f8ccb098e 0xa6c28d83df0cde 0x149c12b82f902a6 0x1c2c6e84257857a)) (q (w 0xa0412b83df959e 0x1ec29381271732 0xaf407082f504de 0x1fea03dc58f0536) (w 0xdac10c821d1422 0x75c5e641279b6a 0xce43fd821d174a 0x136417981270fe6)))) (q (q (q (w 0x1f1c3d284651732 0x7dc14d872f0ffe 0x1c841798bac824f 0x37fc3f44257913a) (w 0x383c26384dd05e7 0xce639687f90f8a 0x15041b885a31ba1 0x186c280856313e2)) (q (w 0x19f43e489fd1516 0x383424d43718f9a 0x182c70084f50956 0x7ac10e837106d6) (w 0x8640b881b103ea 0x28444a5873086e3 0x1c9439a836b127e 0xce46da821906e2))) (q (q (w 0x15f4251433984ae 0x37442d48c3d1916 0x37bc14a8acf0382 0x70615e87cd0cfa) (w 0x32cc23282950589 0x200a162c1eb057a 0x16a42b5857d1742 0x37bc14a8acf1ba2)) (q (w 0x7d40e082c50d1a 0x70614d8b9903d6 0x140419a89c51915 0x37bc2df84c7168e) (w 0x1cd433784651c1e 0x2e6419c81c10e4a 0x7dc0fa812704ae 0x8415e807b03d6)))))) (q (q (q (q (q (w 0xaf426883070536 0x20242ba8a9480f7 0xaf414d87451732 0x35c1438cae824f) (w 0x7ec183807b024e 0xf4002829b0042 0x49e0a58db880f7 0x7062e1851d1695)) (q (w 0x1b3a12bc2e90d85 0x2cd436642c585d2 0x332c2c4849519aa 0xba436386b901d6) (w 0x2e6414082c50382 0x321c17a826f04ae 0xaf414d830701c2 0x35c21e40eb8b1e))) (q (q (w 0x3ae15e80eb04af 0x1dbc33c8e030f49 0x1fcc30587c68503 0x147c14a8b4a858b) (w 0x2e6428085c3058a 0x125443442c58536 0x86410e84f50ff6 0x1cbc0d88db506d6)) (q (w 0x1c9219cc7f30f8e 0xbcc39643719542 0x12ac456872a85e7 0x296c179860b1396) (w 0x4040b8813d017e 0x1ac03682a9054a 0x131c1d4837103b2 0xce42a08543187a)))) (q (q (q (w 0x7ac15e8281058a 0x1a0c6f78d788503 0x14640f58c3d03ea 0xcd453184b6858b) (w 0x7ac60284c7058a 0x1fea179c29b1732 0x1cbc51a8b351bb6 0x9bc0eb8ba48673)) (q (w 0x332c10e81c1054a 0xce424a897b0ff6 0x2e6417987c70e5e 0x7060fb82bd0536) (w 0x60464584c71639 0xb146f78519180a 0x1dbc39086790f4a 0x7dc0f582810382))) (q (q (w 0x13440f881f503da 0xaf414d802101d6 0x381c39640eb860e 0x42c5d441c18fee) (w 0xaa404a84f5066e 0x6c46da836b1812 0x150c26383a90382 0x7c40f681eb0a82)) (q (w 0x75e05f825c8383 0x2eac5d2428182ee 0xba448b42c5843a 0x1bbc2148275024e) (w 0x182c3fb87850fbe 0x70428085c508ae 0x7060f881ed057a 0x167416283f91555))))) (q (q (q (q (w 0x1f2c31884290802 0x7ac39287c10dd2 0x13ca179c1f103da 0xaa423184510c06) (w 0x1e8c3d481b10802 0x704372879f0e42 0x7ac2d782bd05e6 0x7060f881ed03ee)) (q (w 0x13d42b589290ff5 0xdac2ce82c50432 0x10a413a81b11b6a 0x1e943f987c70e5e) (w 0x7dc15e81c10ffa 0x28d424f88008383 0xbce24a8e071b92 0x214c3998afb0925))) (q (q (w 0x1f2c17987a88673 0x131c1d483391c0e 0x146460280471996 0x1b42179c1eb0536) (w 0x1e24214812705d2 0x1ff43d286f10fc2 0x7b40fb81c105e6 0x8415e84b103e2)) (q (w 0x1ec07583070536 0x49e0fd8005007a 0xbd412b82e908e5 0x3ac09382bd190e) (w 0x140fd803d00f6 0x29e42048652800b 0x20a01ec5c90b9a 0x1760798acf00ba)))) (q (q (q (w 0x169c22084bb068d 0x1dec6bc407b8b52 0x19fc0fb87d510ea 0x3ae0f5870903ea) (w 0x324079c10b0bb1 0xaf44708b4302fe 0xb142a58ba51a16 0x3012093cba1146a)) (q (w 0x38046ff87d3098e 0x125449b85c68383 0x6c430584f50a02 0x16043df879d1a2e) (w 0x146424f8c8a85e7 0x27bc19682f30fa6 0x49c3eb81c10fa2 0x1f3c39380eb10aa))) (q (q (w 0x1ebc3bd87790dd6 0x1f5443a87bf0f3a 0x1c240fa867f03ee 0x1f4a075c1eb000a) (w 0x49e28085190c16 0x86424f89550fad 0x332c24a84bb04da 0xaf40c487d31126)) (q (w 0x10340938541007a 0x19fc43a80eb01ae 0x7ac0fb81f50faa 0x1e743d7877b03f6) (w 0x143df829b0e12 0x332c6da87d281d7 0xa6c38485c9057a 0x131c56785a48383))))))) (q (q (q (q (q (q (w 0x1f543e985310a3a 0x70428081270c16 0x28d410e856b092a 0x706384877b1742) (w 0x125426389b51a29 0xce62bd8b351bfe 0x6c417983db09e9 0x1f446de87d31a2e)) (q (w 0x7043eb857b0672 0x1efc384879d0f5e 0x1a40ab41c18e4e 0x5e4179c1750be2) (w 0xbd416082bf053a 0x7043ec88551196 0x1bac3e780e10e4e 0x3ac00287090f3a))) (q (q (w 0x65e3bd81968383 0x154219cc39b0b91 0x17f432084990ade 0x5d42eb83b1075a) (w 0x1f5441b8c370a66 0xf5419c8501024e 0x1de437587cf0fae 0x20a21b8c7d90e12)) (q (w 0x322c19a84951872 0x1734546847b0fa2 0xf6e3ce877b0b92 0x1f5461b881d0fa1) (w 0xdc41ed8501024e 0x1f4c36481970fb2 0x5ec15e82c1057e 0x1c243ce87af087a)))) (q (q (q (w 0x1f42093c0d70f7e 0x49c0e0417b94ca 0x3ae00281fb01d6 0x8744728af116f9) (w 0x1efc16187af07aa 0x12541cd8bbe824f 0x1c246f287d1166a 0x127459a41978e4e)) (q (w 0x175c2ca85fd0fa2 0x6c40d482710fa6 0x65c1a48835034e 0x1bac3e781270fae) (w 0x1c243ce82c30f5e 0x383424e41278e4e 0x6a60f58b351c02 0x227c0ab85f11685))) (q (q (w 0x2f144d7415783ea 0x1f4c24f8def178e 0x6a43e889ef02ae 0xb143ea867f0fae) (w 0xbdc0f581f703ea 0x1c9c09388551bda 0x1bac3e781fb01c2 0x1f6c161829b0f5e)) (q (w 0x1c243ce80eb0f7e 0x11a45374127800a 0x55e2b688c50b76 0x6a662682191629) (w 0x6a424a81db0971 0x8ac62641a9866a 0x1f5c0d487d1093e 0x37bc20687d902ae))))) (q (q (q (q (w 0x7c43e987d50cfe 0x7ac0fb81ed03ea 0x49c06b82570312 0x1dec37587cf03f6) (w 0x1efc384879d0f5e 0x1407587db0586 0x49e0d3862281d7 0x35440ef87070fa6)) (q (w 0x1e743e884a30302 0x1f4a0abc7d70f5e 0x1efc3eb83d5130e 0x1c1a0c4c7af0f3a) (w 0x2df2093c1df024e 0x6220d4c25104aa 0xfea0c4c77b1682 0x2d043e941c185be))) (q (q (w 0x1efc3bd81890382 0x35440bd41898f3a 0x1c243bd87d3094a 0x5ee3eb879d0f5e) (w 0x37fc26382950b55 0x37bc5678deb0fa2 0x65c3ea867f02f6 0x1dec0f581f703ea)) (q (w 0x1ebc39387090f3a 0x14c42638ab8832f 0x5ec0e0c7d50a06 0x5ee39387d3094a) (w 0xaf41678c5d0d91 0x49c0d481db85ea 0x6a63d787bf07aa 0x28ea12bc29519a9)))) (q (q (q (w 0x16cc1d882f504e2 0x169a162c5310a6a 0x1f5416284c7052a 0x15442b5857104ae) (w 0xf540bd81a9092a 0x1de437587d702ae 0x1efc0c487db032e 0x1ebc39387090f3a)) (q (w 0x44c44c85be82af 0x77c38382bd09da 0x5ee0c08b350356 0x6a63bd8a650381) (w 0x6ae4a18a150e0d 0x302419b833103ba 0x1f5426e853f0752 0x253428085090366))) (q (q (w 0x6a424a84ef09ea 0x1f3c68b817b0fa2 0x1f6c0cb87790dd6 0x1c243ce87bf0312) (w 0x49a0bdc7af0e4e 0x49e0c08b35092a 0x1f4c0938bf90fa1 0x1e740cb815702f6)) (q (w 0x7ec3d787270e12 0x55e00280eb0e86 0x117c2cd82df11bd 0xf544dc89e5098e) (w 0x1ebc3bd87d7094a 0x13d20bdc7d30f3a 0x5ec696849503b2 0x6260f589ef0fa6)))))) (q (q (q (q (q (w 0x2d0c27785090c81 0x166c211842d180e 0x37f40f881ed0b3e 0x1f444f781890fb6) (w 0x1f3c3e98d171c02 0x1efc3bd87790dd6 0x1f540f587af0f3a 0x6260fa867f03ee)) (q (w 0x1dec28c82df0079 0xfac43c41979bde 0xea41e383a7065a 0x133c04880cb0a8a) (w 0x37fc419825d098e 0x15420d4c3350302 0x15b41ea859b1376 0x1f444f78a6b0fae))) (q (q (w 0x37bc0cb87db0352 0x7d43ea867f0312 0x1bac3e781eb03ee 0x1ebc3ce87bf0ef6) (w 0x34b40bd41898fb2 0x21543ec87bf06aa 0xad42ad85c882f7 0x13d427781a70a02)) (q (w 0x5ec0cbc495094a 0xbca0bdc7d31a2e 0x5ec3ed82cf059a 0x5dc0c081790fa2) (w 0x232c17a82bd1152 0x1e7437587cf01c2 0x1c9c42a81890fb2 0x1e7409387d082f7)))) (q (q (q (w 0xca0d4c1890f5e 0x14c426384c109ee 0xce428085190faa 0xbd415e88a902ee) (w 0x1c9c0d481890fb2 0x127c69640338e12 0xce01987428383 0x6a401981db0fb5)) (q (w 0x55c42a818902f6 0x1d0c38481fb0e4e 0x1d0a019c00501d6 0x14075803317e2) (w 0x202c7008764800b 0x6041b581df03d6 0x1d7439b81b10067 0x7640d540eb8e36))) (q (q (w 0x272c1d583af00da 0x1b7c3af80330366 0x1d5c3ad836b0eb2 0x1d845ef80eb0302) (w 0x1d5c3ac871b0eba 0x1172019c7630eb6 0x250c06a80eb95de 0xcdc198806b1386)) (q (w 0xdac4058505065e 0x331c0e9804082af 0x87449f845d1b6a 0xcbc4e1404187aa) (w 0x5ee05f80d50836 0xb52079c10901e5 0x116c0e9846712c6 0x192c30c80f30552))))) (q (q (q (q (w 0x2a04020849b0c92 0x1d94532876917b2 0x182c27a849502ae 0x1d543a986df0ebe) (w 0x1d6c1b587590e36 0x1bf40d884af0eae 0xcbc57289848083 0x29943b2880b02ae)) (q (w 0x1d5437e86df0ebe 0x1d5c3ad836b0eb2 0x6262808c3e82af 0x24fa0d4c49509de) (w 0x12940d4876b1bf6 0x1d6c3b1836b02ae 0xf5407541578eae 0x15845a78b9081d7))) (q (q (w 0x1664137856b068e 0x1d9c55c84c70b3e 0xdac3ac817b01d6 0x6a65ec875b0eae) (w 0x6ae24683ab1285 0x65a0edcad513ca 0x119c3b586bd05c2 0x13d40d981db08ca)) (q (w 0x2f6454081a9092a 0x10439b81570ed2 0x7ec3b1836b0066 0x1bf43ae86df0ebe) (w 0x143ad87570eb2 0x28e45d18ba08067 0x6940d1829c8083 0x15ac30382c70bba)))) (q (q (q (w 0x25ec5df864b0ed6 0x1d7c0208767093a 0x12540c084eb0dbe 0x1c6c6ff84c7166a) (w 0x192c03585da8083 0x55e24e83d70196 0x2f6451c84170836 0x1b7c59a80410ed2)) (q (w 0x13ac3ac871b0ea6 0x1d6c3ab8bdf0ec2 0xeac1d789428083 0x10439b419780da) (w 0x1437e80330eba 0x6a663b83a68083 0x108406580c910f2 0xf5451c841d084e))) (q (q (w 0x74c295820483bb 0x183423286070b72 0x2efc325876b0ad6 0x7743b3849d12f6) (w 0x2cd46ff84950346 0x1b7c3af812700d2 0x1d6c3ab87590e36 0x55c59a412789d6)) (q (w 0x2f6451c84170836 0x1d4c36f81270ed2 0x13ac3ad87590e36 0x1043ab8bdf0ec2) (w 0x1437e875d03f6 0x131c38840418066 0x140428e8985159e 0x7cc0ba41279996)))))))) (q (q (q (q (q (q (q (w 0x2f2c29a864103a2 0x109c38884c71242 0x119456589c7083e 0xecc09381578ed6) (w 0x1b7c3af8a650eca 0x1d643aa86fd0ea6 0x1d9a093c75b0eae 0x74624a849f146a)) (q (w 0x7e40aa85f30c4d 0x119c230846309a6 0x271c4c284930a66 0x140428c87650766) (w 0x1d5c3a9875f1996 0x2d5c07c41558eb6 0x9bc2b680b90ece 0x167c2cc851b18a2))) (q (q (w 0x1d9455c84c71996 0x5543b58465138e 0x49c3b48bd902f6 0x1d54070873703a2) (w 0x1d6c3ab87590e36 0x3ac2308af8824f 0x5ec4e38af515d2 0x55c3aa8b4083a3)) (q (w 0x1d7c53287650766 0x1d5437e87530dbe 0x49c3ad87570eb2 0x1464585883a82af) (w 0x20fc35e41dd89ba 0x16bc22f84670b96 0x7cc31c89c683e7 0xa6c3aa81dd0eca)))) (q (q (q (w 0x276c488820e83bb 0x325a0fcc9bf187a 0x7e43b289c7083e 0x116408082bb09ee) (w 0x15ac0ee876b08ca 0xf542ab85510432 0x55c24a849f0ece 0x1d6c3ab87590eaa)) (q (w 0xd940754157824e 0x70428c876709f2 0x892075c75b0eb2 0x1d9c23386bd05c2) (w 0x3ac3b281d1138e 0x1d5436f875f02f6 0x1d6c3ab87590e36 0x55c3b48bd9024e))) (q (q (w 0x7ec3ae80330082 0x7cc22a40eb800a 0x3242b5856f10f2 0x2ba42a883370662) (w 0x127c3b383d515ea 0x1b7c3af80eb092a 0x1d6c3ab87590e36 0x1da45ec81270536)) (q (w 0x1d74019804102ae 0x1d9a075c00503f6 0x16642b5856d1526 0x5ee5ec8ab9098e) (w 0x1d9c0e0c3d51691 0x1dac0bd8495093e 0x49c3ad875901d6 0xcc02081570ed2))))) (q (q (q (q (w 0xce00281fb0eba 0x1c42020c57f0b4d 0xc9c59440eb959a 0x55e0bb8be8824f) (w 0x5ee1ea82190c25 0x8cc0808b770e6d 0x1d6a0e8c13d0432 0x8c07e41dd9472)) (q (w 0x9ac51c841f1736 0x1d8406b87590eb6 0x7ec14787670eae 0x7720f9c0050066) (w 0x1d9c3ab87610852 0x1d740f987590ed2 0x3043b541dd800a 0x9ac0bb8d5b096e))) (q (q (w 0x35c5f187590eb6 0xa3c3ab86df0ebe 0x1437e875d03f6 0x24c67c40c18066) (w 0x2f643ac841b082e 0x384035806d17c6 0x1d5c12787530dbe 0x1bf40ee80c10ed2)) (q (w 0x24e00287610066 0x117c4c288d10aa9 0x35c134821913ca 0x1d6407583d5098e) (w 0x1d5c019828f0eba 0x29943b287670eb6 0x129400287550126 0x1ea060c0050ec6)))) (q (q (q (w 0x35c13580c10af6 0x306019828f0126 0x1d9c3ac83d508a9 0x11943b1875706d6) (w 0x28f20eec0050eba 0x29940758765098e 0x9a4135807b0ab6 0x1d5c147875501ae)) (q (w 0x3043b581dd0eba 0x1d8c04980330eb6 0x89c665407b800a 0x77623386bc8183) (w 0x147406084bb15b9 0x9ac13487550206 0x162060c28f01ae 0x28944c24059851e))) (q (q (w 0x3ac263893f06ca 0x3372075c7570eaa 0x1643b280eb0976 0x35c13580c10ed6) (w 0x1d740fd875907aa 0x1ec019828f0126 0x16600287670eb6 0x24c02c849f12d5)) (q (w 0x216202cc07b0066 0xcc404780cd0bca 0x2ba457a845d1502 0xdac4f2846108c6) (w 0x1d7c070875b07aa 0x1d5c019824f0ea6 0x1643b487590852 0x1d8c3b380050eba)))))) (q (q (q (q (q (w 0x744134407b800a 0x1bf401981fb01ae 0x143b1807b000a 0x131c13084c080f7) (w 0x16742b5859f0ac6 0xa1c03d40c184de 0x6cc0ed407b8066 0xdac2328a8109ea)) (q (w 0x31d40aa40eb8852 0x155424a856d0ed6 0xa1c13482190aae 0x3843ad83d501ae) (w 0x10a43b3807b0066 0x1d7402c87690eb2 0x8ac6f14103800a 0x1ec081849f0066))) (q (q (w 0x1d6421480c10126 0x1643b480330eba 0x24c081849f000a 0x209c2ab400580f6) (w 0x3252019c3d515d2 0x58454340598302 0x1c0a049c2d700f7 0xf344b440c18522)) (q (w 0x5561728be68207 0x158a0d9c02701ed 0x1fca0e8c23b0492 0x324a0edc74b0362) (w 0x17ec2e541f385ae 0x5ac4ec41f98b06 0x8160b0830483f7 0x89618080d7195d)))) (q (q (q (w 0x892130c0930009 0x341c344429d82c2 0x19ac33e810711ca 0xb16338866f0d1a) (w 0x1e9a16ac069060d 0x1eac6ca88e51a0e 0xbce39e87210f36 0xb1644c82c505aa)) (q (w 0xb564728d070fad 0x1c0c0b3823b0589 0x140fd8301057a 0xb16381800483f7) (w 0xdfc4e384290da9 0x41c64743398da2 0x1bd43f288050f96 0x123420f84290b52))) (q (q (w 0xecc62b87c68693 0xd2603683490742 0x217c4e343398672 0xbcc19c874b06fe) (w 0x59c124823b1132 0x7ac180801b057a 0x7ec0028307060a 0x41c16a41fb858a)) (q (w 0x59c11d88990d92 0x143df87db057a 0xb140fd87430e4e 0x140b080050602) (w 0x7ee13080050522 0xa72130c4751561 0x140fd829d8516 0x7ee2c18be6800b))))) (q (q (q (q (w 0x1624162cc4b0b95 0x1d92179c2e905ab 0x83a19cc6ad02a2 0x160c01e8979078e) (w 0x292c2e4847b0c5a 0x44c455403d8a32 0x1a7c21d87a886e3 0x1a2c21d866887b7)) (q (w 0x123c24883db076a 0xfee1448b0087e3 0x84c11f8d110d6d 0xc0409c816304d2) (w 0x1414282e5193e 0x53c33d440183aa 0x53c335440d8d42 0x333a21ecd290d1e))) (q (q (w 0x1da2200c401027e 0x1a64215828912ce 0x9bc3ac81d5000a 0x1af2228c2e90802) (w 0x10ac22884579312 0x1d6c3ac80050d32 0x1d8a228c40103aa 0x271c3b2860b007a)) (q (w 0x1cdc2e5850108be 0x1d5c1b88245020a 0x1d64215875b0eaa 0x1a6422881450d7a) (w 0xba420081d5000a 0x1a6422881450d7a 0xf60ea80050802 0x2ba42e580bf18d1)))) (q (q (q (w 0x7e43b3848f08be 0x1d6434c842b0eb6 0x38c47b84be88a3 0x2bd45748495065e) (w 0x1da451c87610066 0x1af40fc82f30ece 0x1d6c3ab8451028a 0xce3ac86990856)) (q (w 0x32820fcc2e908ad 0xf401981f9028a 0x1434c842b0eb6 0xce200875903aa) (w 0x201201ec11315d9 0x326a0fcc6b30876 0xbce249848f08ca 0x278c524823f10d5))) (q (q (w 0xfc423281f88803 0x1acc21587bc88a3 0xbce22882f288af 0x114634782610d59) (w 0x10ac3db88991561 0x334a228c45708a2 0x335466c4469851a 0xaf414685bd0ad6)) (q (w 0x12c666b8a1c8957 0x2ada268c42b0d51 0x107c22b84010956 0x22640ea80050962) (w 0x7540028d8119ae 0x2662200ccd71132 0x1eaa255c98b16ba 0x114463044d786e6))))))) (q (q (q (q (q (q (w 0x335c0ea80050962 0x135c29844018802 0x332c0ef81db06fe 0x131c25d832b0a4a) (w 0x278c2d3835f088e 0x17a4124897f02ee 0x22640f5820d0476 0x11a41808305087a)) (q (w 0x4fc0ea8005051a 0xd243d641db8802 0x22643a0879b0d8e 0x1a7c0a286c2851b) (w 0x1d2c62b86d08693 0xa341a489c70742 0x22641068249091a 0xc041828cd3087a))) (q (q (w 0x76c62f8401027e 0x1b420edc1d5000a 0x271c146c6ad028a 0xa140ed437f8692) (w 0xb5c09f8ccc83b7 0xc020edc40103b6 0x3332200c2851b3e 0xb5c200445185c6)) (q (w 0x2bd41cf893e8803 0x3ac3b1446987aa 0x35b43b48495093e 0x1b7c653897f0956) (w 0x11a43b3822b0ebe 0x1a642158465091a 0x1d6c0388757000a 0xcc0ed876b03aa)))) (q (q (q (w 0x24fc1cf841681d7 0x3ac1228565079a 0x123423487670456 0x1dac3ad84650eae) (w 0x76c34c80710856 0x1c60ea80050066 0xf435e8145091d 0x10ac3b5875b08ca)) (q (w 0x1c400286990eb2 0xce0ea803303b6 0xef41c083f90895 0x124c24784c9102a) (w 0x3ae0b4870080e3 0x36843e68bfb185d 0x189a0edc3f105e6 0xfc61dc83bd086a))) (q (q (w 0x1d02225c4c90b3d 0xecc34f44699802 0x34e06982288957 0x1a1434385031869) (w 0x33cc5de42298d1a 0x2422258c7fb0fe6 0x205c48444d98782 0x1ab421587b689b7)) (q (w 0x19ac1e086d08a23 0x14ae63287b48a2f 0x14fe34b842b0e7d 0x152e347842b0d89) (w 0x156e00981911769 0xe21bfc37f091d 0x20e041808906ba 0x343a1aec2eb0065))))) (q (q (q (q (w 0x3ac010457581ae 0x15f60ac8d6a81d7 0x27a2c0c28919b9 0x904657409f8142) (w 0x168e2548a7e8b2b 0x22b22dec16b1821 0x3c02e45c382e2 0x1761ac8ae2801f)) (q (w 0xf2a007c0ef001d 0x12c43f540ef8652 0x2bd43b843598ffa 0x19aa1e5c30b0f1a) (w 0x327a258c67d08ce 0x1f4a2e2c2e50426 0xc5c2b045c78a06 0x1f6c44c88c48bb3))) (q (q (w 0x1f0a2efc7d90fae 0x17c620d8ae9066a 0x1d0a2f9ca5b0ee1 0x224a2fac73f0852) (w 0x361401b44e789ce 0xc1c10489268bef 0x1f6c21487bc8bf3 0x14be51d852e8bf7)) (q (w 0x1f52301c28b0609 0x182e3fe87b70852 0x1f2a2fac5f50e9d 0x235c114460d88ce) (w 0x136c3f442298992 0x19ca114c2290fe2 0x54434b44db829e 0x27e431346158e6e)))) (q (q (q (w 0x18961d98c088c47 0x2ac2318c4db0d31 0x35041f7463988ce 0x19360b2812c8c97) (w 0x1d5a0eec1dd0eb5 0x194e3b1875b19ce 0x195607c88b901e9 0x33fa335c2bd1559)) (q (w 0x123c6e183bd07da 0x321c08389e71b26 0xafc2ee43ed88ce 0x46408d86c08d03) (w 0x5c40b985568d6f 0x184e1ea86128dcb 0x1ba65748ceb0835 0x246a378c27d155d))) (q (q (w 0x22dc135470184fe 0x2a605489ac8e07 0x1d5a383c23f16bd 0x306433e470997be) (w 0x2960528cb68e17 0x1c460a981510cd1 0x2572333c14b0ccd 0xff4196473f892e)) (q (w 0x1af40a486728e8b 0x7dc298479f9956 0x202616788c48fbf 0x22ba40ac2cf1209) (w 0x359c39748178306 0x2b3240cc7210cde 0x20543de481d89ba 0x205636287b50f6e)))))) (q (q (q (q (q (w 0x1c6a40fc5191915 0x140c4fd48279182 0x1af43ad87630ed6 0x54c33c48298eca) (w 0x1d6a419c79d0eae 0x1a1241bc67d02a6 0xdac62b483f82a6 0x311c150890490bf)) (q (w 0x21861b5850309e6 0x1aaa435cb8b0eb5 0x341a43ac76302a2 0xca423e489d9442) (w 0x20fc3e9489f864e 0x22a62bf89be907f 0x1c44352814d0cfd 0xb24083889c829b))) (q (q (w 0x9dc0be825c8e23 0x171e2e387d4913b 0x22b63cd83b30f8d 0x27ba43ac8750fa5) (w 0x146453c48af8416 0x22e619388ee916f 0x23463ad814b0d8d 0x1d7246bc1f705e9)) (q (w 0x1d5a318c14d0c62 0x52c36848e1939e 0x123c47089c70eca 0xab6156856291cf) (w 0x27b2477c11715f9 0x45400948f79062 0x1f6a08ac11711de 0x69c4ae48ef8b8e)))) (q (q (q (w 0x23f66b282fa91f3 0x1f52470c8e10f39 0x2f9a482c6d10296 0xa44433491185b6) (w 0x1248ec2db122f 0x14467d492183ca 0x23d43d44929947e 0x176618c85d891eb)) (q (w 0x14d429981d30b45 0x24ce02d812e9257 0x24de21a84390c4d 0x14ca4a6c86d060d) (w 0xe1e1dc8491070e 0x335248fc91f0a61 0x312a4aac28918c6 0x4cc09682890496))) (q (q (w 0x259e2ee8d4892cb 0x12322d1c1a50b45 0x344331497b8852 0x25ec400498781aa) (w 0x26861488304931f 0x2ce2095c12b0109 0x44409749ad8236 0xd8401c49b580b6)) (q (w 0x10a465488009377 0x270e3eb841f18ce 0x27e24e2c1cd0bb9 0x66e17d82f70336) (w 0x27363698a730ecd 0x1d6a019c0330eb9 0x82c3b249cf95d2 0x63426249d98ce6))))) (q (q (q (q (w 0x246e2b6891a93bf 0x55e12f81570839 0x278e1e683d51771 0xcbc19a84c30fa1) (w 0x27ee51c87d093eb 0x26c24fec3d508b9 0x4142d449b18b12 0x2b840104a038b12)) (q (w 0x282611e80f8940b 0x16aa1c6c38d06ed 0x13746294a0b8a72 0x1a64063871a9423) (w 0x28861228c62942b 0x74e0e981cb0551 0x156a413cb31104d 0x87412f455b8512))) (q (q (w 0x28ce10e82aa944b 0x107251dcc531371 0x27543644a3d87aa 0x322a524c75d0e86) (w 0x12fa526c4f90716 0x1d5a529c9b906a2 0x298c25a48cf919e 0x11ae235871094ab)) (q (w 0x1592388c3d50aa9 0x1c1252dc2490476 0xbc0454a6580d2 0x84301801a94df) (w 0x29ce10689268c07 0x1a8253bcda70eb1 0x81c3014a79800a 0xd740a283070d42)))) (q (q (q (w 0x4fc07586c50036 0xdc436240eb8f5e 0xa4435087af028a 0x3ac09f82d70602) (w 0x2e021b8ca7701d7 0x4f406a860385ba 0x54435080050226 0x1d641b886c50f5e)) (q (w 0x4fc3b980eb0042 0x1d640b386c481d7 0x1ebc0a98149081a 0x124a075c0eb0cf6) (w 0x15f46fb4371883e 0x5940898005022e 0x124208bc01b05ba 0x90458c440d81d6))) (q (q (w 0x29fe08b86a094ef 0x14042818c3f0f79 0x2a2e1498040950f 0xad2546c005088d) (w 0x2a1c24a822f163e 0x6c5b7849f0f6a 0x7ac58f81e29527 0x12ec69882f9060e)) (q (w 0xaf416b8a770eb2 0x127c3da8a871526 0x3ac00d8b6f092a 0x2a4e28185ba950f) (w 0x2a562ff8acf1895 0x1ed43d788b11211 0x2a5e6a687589163 0xc1c3628c290229))))))))) (q (q (q (q (q (q (q (q (w 0x1d6442781f71292 0x2a1c00d80eb0ee6 0x59c62f411583d6 0x3ac6bb84830d8a) (w 0x5a46d54a9b8f5e 0xc0c54d867b02d6 0x7ac54380eb022a 0xb6454b41158f5e)) (q (w 0x22c43d78115057a 0x1ed4543801b01d6 0x2a9448841158f7a 0x1c8c0b088e918be) (w 0x45454387bb0036 0x9145f3416b8a4e 0x6c16d816b0602 0x7ea0b5c527022a))) (q (q (w 0x3ac17b82bd0a4e 0x4540b58759109e 0x29c1f34115950e 0xadc2b489f102d7) (w 0x127c458c22f03a2 0x45600d811511d3 0x1d62488c8b10035 0xad415e82d705f2)) (q (w 0x6c0dd80eb045e 0x454488861b03d6 0x244430d81bb03ca 0x1ef208ac1150036) (w 0x119420f8c5f1362 0xecc206849308be 0x1407587990f5a 0xfc4248440d8f5e)))) (q (q (q (w 0x1eb42328ab087e3 0x29fa488c0eb0f32 0x220c17d86c504e6 0x23f24f8c72301d6) (w 0x354c3d74a7f8376 0x1ee2543c0eb083e 0x16a208ac40d022a 0x6c20681bb12be)) (q (w 0x247a54bc84f04de 0x16a42b585bb05da 0x9bc54b87b50a06 0x247e3de8759109e) (w 0x247c543ca870f31 0x247c22f8a04923f 0x2ac43cc491f909e 0x247e07587af123e))) (q (q (w 0xb4e0e6820105a5 0x1ec408f82f705f6 0x16bc14d80eb0dce 0xef41e98640952f) (w 0x119c6e1849108b2 0xadc08087ad0f5e 0x8040ba82590432 0xbdc17d82bd039a)) (q (w 0x3ac3b886e70f62 0x45448f8a970d8a 0x45600d87230eb2 0x4543de89110f5d) (w 0xf4e461801a822b 0x1e643d686390f5d 0x2446362863981d6 0x1c8c12c821907a6))))) (q (q (q (q (w 0x20b43dd43d3822a 0x19ec2c483c10906 0x30ec5f381eb040e 0x9bc29380eb05b6) (w 0x81c5cb8908905b 0x1ef416c82ff03d6 0x1ebc13787b5105a 0x45400d840d07a6)) (q (w 0x3ac30b849087a7 0x35f409b8b548c2f 0xf4c16b81bb056a 0x45608a801b081a) (w 0x5dc00d881b0819 0x44c48843d3822a 0x185c362482d8036 0x58c33d83c102ba))) (q (q (w 0x20b415b8d7d0f5e 0xb643d746178036 0x1ed430b82db0f7a 0x205216cc01b07a6) (w 0xf4e36287bd08ea 0x19ec08b87af05be 0xbe413982030d42 0x3ac00d82bd05ee)) (q (w 0x13ac3ac85270e46 0x2a1c654461785b2 0x11bc1dc8490902b 0x10dc0ba85dd0c82) (w 0x14b410081fd0866 0x1ec43dd884f1196 0x1c8c07587710dce 0x26321dcc2d90eb2)))) (q (q (q (w 0x10e424943f187e2 0xfc4237882d877a 0x277410081fd0bba 0x1ec41dc88150d42) (w 0x1c8c07587710dce 0xbda1dcc2d90eb2 0x1a8413989dd05a6 0x1ec41dc86c5022e)) (q (w 0xa6c39180eb0dce 0x16bc16c87590036 0xf0447583f685a7 0x3ac169867b0406) (w 0xb4e30b82d90eb2 0x259a1dcc20309b1 0x8040fe83f1105a 0x1a8413989dd0336))) (q (q (w 0xf4c1dc867b022e 0x1b9c3d882d30f7a 0x149c39180eb0ee2 0x13ac16c8759022a) (w 0x206c3da419b8f5e 0x103408a81770336 0x3ac46541158036 0x23320fec7230337)) (q (w 0x26243d642018376 0x5743d78a890d8a 0x247416d830301d6 0x7f43ac820905a7) (w 0x7f600d81150f6e 0x6c08a82d30f6d 0x28da169c1fd03d6 0x31c442042d98346)))))) (q (q (q (q (q (w 0x23f415e81b91852 0x7ac00d80eb05ee 0xb4c427875903fa 0x140431e43b98b1e) (w 0x23f415e81a709e2 0xee43d9849705ee 0x7ac1698759109e 0x3ac3b9858f03fa)) (q (w 0x1edc10087b50f72 0x13c20fec01b022a 0x16b20c4c1a70312 0x792169c6a1159e) (w 0xb4a0c4c01b0312 0x9bc139851f0a72 0xbec169c589187e 0x1ecc24b818903d6))) (q (q (w 0x1c8c07587730036 0x1edc68887590f6a 0x10142234189822a 0x169c4df829506a6) (w 0x137425f8a050b12 0x7f43dd8d110312 0x1edc00d87b90402 0x46c6b04189822a)) (q (w 0x8e45ea81e10566 0x12fc01585a714ee 0xae3dd84dd0982 0xac1228acd11fd) (w 0x13740c487730036 0xae08a87b70f76 0x6ec5f2895f19a9 0x4543db87bb0056)))) (q (q (q (w 0x213c17d402b8036 0x7ac0fec2090eb2 0x4543db80eb0a8a 0xace29c81e48403) (w 0x8021a9c1150f6e 0x13ec1a9877314a6 0x8062c7801b0376 0x7ac10488cb0eb1)) (q (w 0x4543db872301d6 0x163c427859a86a7 0x219c137859a8773 0x2f5426383b905ae) (w 0xac674820106a6 0x62408a87b70036 0x163c0dd84e68057 0x8240f242018412))) (q (q (w 0x4543db801b0402 0x2f5426383b88403 0x4543db801b0376 0x7ac0cd43d383ca) (w 0x1c8c100875907a6 0x1eba0cdc02b0312 0x257c29c85ad07ba 0x1dcc1c784fb17ca)) (q (w 0x9445c2420183d6 0x9c44fc85530ca2 0x1ed424b82fb05f2 0x1ecc07586e70f62) (w 0x9440dd820084a3 0xf4e3dd87b703d6 0x94424b84c714a9 0x7940dd87b517aa))))) (q (q (q (q (w 0x1ee4391875907a6 0x1ef408a87b70036 0x66c01587b30312 0xa4c16b82fe84a3) (w 0x9441eec20907a7 0x1edc00d819b0f76 0xf7400d419b822a 0x1e62128c1150f6e)) (q (w 0x14242ee86270666 0x12d4278817d0a16 0x2f5424b84c70966 0x7940d381bb0f6a) (w 0x1dc437387b10036 0x1ecc08a87b70e46 0x13c2199c7bd0ae2 0x1ed424b82f90b66))) (q (q (w 0x1ecc07581a70376 0x13bc02484f087bb 0xbec17c82710b66 0xf7410087b5092e) (w 0x9443ac833303d6 0x1ecc0cd856d0f76 0x1ec40c487bd0056 0x6c14d872301d6)) (q (w 0x7543dc81150f6e 0x7941a987ba8057 0x128c5f2895f19aa 0x12940dd81150f6e) (w 0x22da015c01b0056 0x12661681ef041e 0x213c0248d5d0a85 0x1d6407587730b12)))) (q (q (q (w 0x14642e485cd0812 0x6c16f81150f6e 0x626252802b0093 0xc0411f81371a19) (w 0x62416d8d1d020a 0x1edc252801b0a32 0x14042dc4189822a 0x1a8462f8a2a8337)) (q (w 0x276c3dd8ce9000a 0x4543db802b0e46 0x2262100c1890946 0x33a40cd825199a6) (w 0x2f944af8cd50f76 0x128c08a87b709ee 0x6c0c487bd094a 0x231c03d86a08337))) (q (q (w 0x2a32199cce90f5e 0xa4c58288ff0b16 0xccc3dd84dd00ba 0xac391819b0402) (w 0x62425181150f6e 0x2a2202ec01b05ae 0x9d4015859d000a 0x33a402e87590e46)) (q (w 0x13dc5f2419b8312 0x1dcc26e8c3d0cb2 0x129425181150f6e 0xac10781890036) (w 0x28343dd420180ba 0x1c8c075867b0402 0x1743ac802b0e0a 0x66e0cd87ba8403))))))) (q (q (q (q (q (q (w 0x1d640c489f10f79 0x26fa02ec20100ba 0xea412287af06e2 0x1740f585450cb2) (w 0x128c0c4819b09ba 0x4543db80eb0ee6 0x24dc4fc8a6680bb 0x1b1408b86a104e6)) (q (w 0x1b9c3d8847108ea 0x16a20c4c7230ee2 0x66e2c385cb0cd6 0x352c08b8d190d89) (w 0x1ef40cd87bb18be 0x1ec40f881ed0312 0x1c1407587710dce 0x1edc3d7877303de))) (q (q (w 0x62620f845f022a 0x232c3de819b0f75 0x7bc391818913e2 0x107c248845f0ee6) (w 0x4543db87af0926 0x62601583a901d6 0x30ec688829118bd 0x66c6bd87bc8337)) (q (w 0x124c0c48759041a 0x3ac00d87af0922 0x1941d481150f6e 0x62601587050f32) (w 0x1240cdc0691611 0x1c1408a87b7008e 0x355c3dd40498056 0xb5c17f826f0526)))) (q (q (q (w 0xcce2a28201898e 0x33a41dc43538336 0x1a84017802c87bb 0x96412f8273017e) (w 0x2ea4046821f1082 0x1a40f881ed0cf6 0x77c25a806b00da 0x138c0c0833f032a)) (q (w 0xf743dd887309ba 0x4543db8723098e 0xac38287990f72 0x27c403240698eb2) (w 0x1a42a281eb032b 0x69c0df83530eb2 0x1ef408a87b70036 0x1e6401587050092))) (q (q (w 0x65438241bf8312 0x120420743538056 0x45c56780b90b16 0x21c27180fb065a) (w 0x3402787bb07d2 0x131c03483dd000e 0x7ac0fa85450cf6 0x1243de877306a6)) (q (w 0x6243cc802b0e0a 0xe3c27f81150f6e 0x13e3ac805d037e 0xac38281d90329) (w 0x12402787590f7a 0x802027c1890f32 0x298403240698a72 0x6fc27d804f00d2))))) (q (q (q (q (w 0x4543db801b0092 0x1c143cc818900ba 0x66c3db40498056 0xccc0158705022a) (w 0x1e640c481150f6e 0x31045f2404f8036 0x6c027819b1876 0x1e6402481150f6e)) (q (w 0x1eea027c02b0e0a 0x7ac46582fb05a6 0x1763db80eb0ee6 0xdac4f2854909dd) (w 0x16342e587ad08be 0x1eec19683b905be 0x1643d9887309be 0x150c26385010a3e))) (q (q (w 0x1dcc00d805d0a8a 0x1ee408a87b70e46 0x1e6402487b50312 0x13c3ac802b0e0a) (w 0x16443987ba80bb 0x45439184c707ba 0xae01587050f72 0xac2a281eb06a5)) (q (w 0x13c3ac805d0f7a 0x1edc3cc80490f6a 0x27aa015c189022a 0x4145f288ab0a32) (w 0x159411b8bec8093 0x8bc2c1804f91f6 0x8bc5f7405985b6 0xdac279405d846e)))) (q (q (q (w 0x160c02e85ca80cb 0x6c16f801b0056 0x21e1ff816a80d3 0x5ae3de80eb1291) (w 0x62616e86c50eb2 0x1d640c4827314f1 0x75400d80690e46 0x6a0c4c01b05ae)) (q (w 0x186c156419585ae 0x213c0f58cd503ca 0x13ac17b82f904de 0x4543db802b01d6) (w 0x6c0c48307057a 0x7920cdc1950eb2 0x1d6415e80eb1436 0x66c3da81bb032a))) (q (q (w 0x92400d8189060e 0x1ef46d683028313 0x5aa0cac18900d2 0x19ea0b5c75900d2) (w 0x5ac3628117141a 0x45e3ac872301d6 0x1eec2638c5f0b3d 0x213c3dd8117109e)) (q (w 0x139c5a888b0822f 0x45c18381e50376 0x1edc034802b032a 0x2efa08bc01b022a) (w 0x131c015857f163a 0x45c43987230302 0x234c6fc416b822a 0x45c26e816b060e)))))) (q (q (q (q (q (w 0x6c01581150f6e 0xad40dd861a822f 0x2dba0b5c22f16de 0x5ac3828181163a) (w 0xac39184dd10e6 0x1edc0c484c70036 0x6040ef4195822a 0x66c47487b28337)) (q (w 0x8bc15a8a9d034e 0x6c015872303aa 0x62608b81eb0312 0x6540c481fd060d) (w 0x1edc075811703d6 0x232c3dd4117822a 0x1d6439180eb0313 0x297411b8b5c832b))) (q (q (w 0x7ac0ca88a90afe 0xac08a87b70412 0x7ac07586570036 0x4543db82090eb2) (w 0x1d640f58656832b 0x4543db820901d6 0x6fc0b58188837f 0x3ac1048759032a)) (q (w 0xac08a87b70e46 0x19b20b5c1eb0036 0x107c2478493077e 0xb342d587af02ea) (w 0x19ec3dd826f04e2 0x27c446582fb05f2 0x3ac3b886e70f62 0x1ef40f581170e46)))) (q (q (q (w 0x7cc3ac418980d2 0x5ac00d802b0312 0x66c6db87b28313 0xb5c11782b5034e) (w 0x45c00d802b0e46 0x6240b5870503d6 0x1ef44f8820e8037 0x1d640b581eb00d2)) (q (w 0x31243d6401b8036 0x3ac2a283a90f5e 0x1a43de81150f6e 0x1c6a00dc01b022e) (w 0x221c329402b9032 0x1084213862680d3 0xec41d68626822b 0x5ae2158492822f))) (q (q (w 0x62608382c10551 0x16fa0cac19903d1 0x15b42dc419b8586 0x7ce4a18416837f) (w 0xbfa0fec49f16d1 0x171c61a42018426 0x84e20a888a841f 0x1a5a11bc1f703bd)) (q (w 0x1e12156c74302d6 0xb36186831109de 0x14d2169c38b13e5 0x22ac44b433383ee) (w 0x53c30443538226 0x21ac3df438b82a2 0x3e41b0890c875b 0xb844fb43b181ea))))) (q (q (q (q (w 0x4a6094812a85c3 0x4ae28c8ac9008d 0x1e621dcc89b1499 0x1e9c3d187a10c26) (w 0x223c3e843dd8f36 0xfc657487be87d3 0x28f21fbc42b0cd1 0xe4463f4409866a)) (q (w 0x10364e787588723 0x1d743ea88ef0fbd 0x11be28887d4881f 0x12aa25ac5f10f35) (w 0xdd427e44ab82a2 0x13665e1875c86eb 0x13ce5eb8cc30fa9 0x1f5c3df89410f5d))) (q (q (w 0x14260dd84fa89ff 0x363a285c13904d1 0x4fc285870708be 0xa1464c820710ce) (w 0xbca2a4c2e5199e 0x4fc2a487cb02c2 0xa2c11242f382c6 0x20144ca8c5f044b)) (q (w 0x81c5b845538daa 0x524358868b0516 0x1b541798553028a 0x892145c54919ae) (w 0x9045b84225827e 0x10f4179c2071202 0x4fc228813f044a 0x8ac69a4225860e)))) (q (q (q (w 0xa2c544848e8aa7 0x10a4247429d853a 0xc1c112829c8ae3 0xc1c2a4828504a2) (w 0x11bc1d98c60844b 0x30c409c85f884a3 0x11ac2ef429d83aa 0x341413487bf053a)) (q (w 0x8ec12487db0d92 0x1d0c15e82e505c6 0x142a14ec401050a 0x31ac2e4450b8456) (w 0x337c10787d88b0f 0x9ac13481e10bc6 0x128c2c387db0272 0x7ac28587d50fa2))) (q (q (w 0x83c09c8b88841f 0xa744338c9f0602 0x30d43ec420f850a 0x92417e8c310fa2) (w 0xc1418087d503d6 0x83c28081d50bf2 0x7ac61a429d850a 0x1f5465c8c9f0fb2)) (q (w 0x362411f823b0fa2 0xa7409c82691712 0x83e1078501050a 0x78466f822906b1) (w 0x152414581eb040e 0x8ac65c8c9f0946 0x8646c4823f0476 0x83c13582691712)))))))) (q (q (q (q (q (q (w 0x892114c139050a 0xc0412482fd1862 0xa1411485f9060a 0x13fa107c20f03aa) (w 0x1efc364810708d6 0x22641ae87430fb6 0x896200820f060e 0x1f4c3ce885f0d91)) (q (w 0x22643a187bf0453 0xc1c1428cd306ba 0x1f5a145c401041e 0x1efc3d7879d13f6) (w 0x14e419289b906ba 0x17245cf84a51172 0x317c11f822b0e0e 0x344409c815d04d2))) (q (q (w 0xa2c66782e51932 0xa141078005060e 0xb946358c428517 0x89214ec285199e) (w 0xa14145829d19a6 0xa7617282d48517 0x111a17eca110f15 0x335447f8407112a)) (q (w 0xd662158972860b 0x802200c21913c5 0xa14171845102d2 0x190c18b893a82d3) (w 0x90451f42018026 0x1f5a142c23304d2 0x63c1aa44518852 0x142e105854489ff)))) (q (q (q (w 0x34a2a4c22704cd 0x56c4da40d3850e 0x16b66298acc8b0f 0xb622d9cc5314a5) (w 0x52c1f642d98952 0x177e144880687db 0x25422f1ca111039 0x13a2fccc3d17a6)) (q (w 0x41c364404f85b6 0x172c1ae839a8c2f 0x83c0b4822486bb 0xd7418342258516) (w 0x896112820f05ca 0x12041078cd10b89 0xa2c112820f02d2 0x83e10c8d6c82d3))) (q (q (w 0x1522112c2e51619 0x354c368428b82ee 0x11ac364435d8d92 0x12063ed87430f7e) (w 0x1a8a2e2ca111bcd 0x1244215845708ca 0x18543a146518926 0x14962928c8a8ca7)) (q (w 0x1e743e988ef00c9 0x25843b246578f7e 0x1d743b087690d32 0x19ae6a987fc8cb3) (w 0x260a373c36b09dd 0xf6e3cd87ab07b6 0x2012382c4650f55 0x1d42391c57f0b06))))) (q (q (q (q (w 0xb3e44086bb059e 0x1e2e359895b0ffd 0xb62382c7050f35 0x9ec17d47df93d2) (w 0x189c0ba895704f7 0x135a0d0c1a10c82 0x135e29a85310766 0x4a403c14f0925)) (q (w 0x205614380d31042 0xaac161821d1005 0x203c58848198552 0x5a400d4405880a) (w 0x31c35440218042 0x20764d384190e56 0x1b243ae81470cfd 0xecc3ab41478f3e))) (q (q (w 0x15fc5df479f8eca 0xbc0af80f69043 0x17643a28564905b 0x1d5a427c5830e0e) (w 0x33ea42fc76112fa 0x1072433c9290386 0x39e1ea8af501ce 0x21ce07e824301ed)) (q (w 0x2e82440c43112b5 0x1d6a443c8e511aa 0x1a22445c6a304e6 0x223e3b387fb1ace) (w 0x1a8c3578a390d51 0x1e6c38887a69137 0x1c0435148b78f32 0x1c063d6875b0f96)))) (q (q (q (w 0x1af21dbc3b718dd 0x9e413f86b902d2 0x18fe122863e918f 0x19ae3d4866b0fb1) (w 0x23363ec81530d15 0x124c64e84670e15 0x231c347470b891e 0x2cf431485d691d3)) (q (w 0x32469945d784e2 0xdec1c184ee8c53 0x30f41ca895086f7 0x36a412085fe91d7) (w 0x29624f80a491fb 0x1a3c352814b0d31 0x24460a186c8921b 0x207a038c42900e1))) (q (q (w 0x2d9a48ec51914a2 0x15ec54a491f85ae 0x256e2b68ba09293 0x6ca4b0c46512f5) (w 0x117c4bd41b3805e 0x201e1da880692cf 0x1ec21fec3fd01ed 0x129c3e087e319e2)) (q (w 0x10a420b44ad895a 0x26262498ce492e7 0x1f6040807d0259 0x2063a18a450fb5) (w 0x1d0c3ea83850fb5 0x19cc2418764870b 0x100c1fe49b58eba 0x29c051828487fb)))))) (q (q (q (q (w 0x28e119893b1ada 0x32f2053c4f70b91 0x165c2974403831e 0x3645b5452f84fa) (w 0x123429481be81b3 0x16f416386ba9277 0x16ec4fc86bd0bba 0x1ad436585170a52)) (q (w 0x145e0d2826f0a4e 0x16f62dd89c50a65 0x134c6a48517164e 0x1ad43658599034a) (w 0x23a4236856d0d7e 0x5a46aa86b889a7 0x16f435e850f0a2f 0x12146a4852f14d2))) (q (q (w 0x1ad436584d3086e 0x134e236856d0d7e 0xb3c16385170d79 0x16bc35a86cb0d76) (w 0x145e49e86d4858f 0x126454989c51211 0x166c67b84d50132 0x19b442c86490c6a)) (q (w 0x10a421b84851a92 0x11b423884d30a2e 0x1afc35a86cb17ea 0x1b2436a856d0b5e) (w 0x15b4593859a8133 0xb1c14d82d088e3 0x189c30c84710a5e 0x23140df850f0a1a)))) (q (q (q (w 0x15b435f86b50d96 0x1b2436a8433086e 0x24ec2cc41bf8132 0x15b43648099037e) (w 0x84c2cf40998daa 0x132413b889d02fa 0x44408786c0837f 0x2e040dc8b448427)) (q (w 0x258c04b845484ef 0x13443e8409788ca 0xb4611c8850858f 0x277c5ed899f0052) (w 0xa45ed4433831a 0x12fc49a8918886f 0x10ce252843288e3 0x29c2264cbfd19b5))) (q (q (w 0x78426444d18752 0x1d0c6b886708993 0x4f2269c13f02be 0x249a286c0d51426) (w 0x8245ea450f82c6 0x5cc4ae86ee8a2f 0xb5c48b416f82de 0x1a9468487d88a5f)) (q (w 0x41c3e545bd8e4e 0x6ec61046198daa 0x1bbe63388068cdb 0x181c2df83831365) (w 0x200414b8301057a 0x319c214842102c2 0x1e344c18491084e 0x2dfc7d708ca))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1425561),(5,707149264204210315),(7,75263638950656313262219403),(12,30790016745479),(13,1491030),(16,1523798),(21,8855301946574262566966),(25,105565397712943),(30,12550856861),(32,136905507012792),(35,1139543212648169648),(36,1139543209426755758),(39,9335151513209727836338),(41,129207784136843),(44,139104529948859),(46,1099011914573775035),(48,66498447197151379519078544),(50,486447589735653418),(52,8929278079547182940186),(56,20605488388512722794080815481994362912),(61,12953551001),(62,63173310847859545213141137),(64,9297996735461225529376),(65,6493974573458757091462),(67,14832787611),(73,12953542809),(75,20771155053198319438986634073252904966),(76,9150287690829002579996),(79,103366643605651),(81,133605830910135),(82,1094503917570711699),(83,9335151508813963034795),(84,116010826260627),(88,527418073891008798754985894024),(91,1135035756072149085),(96,139101174235289),(103,9664380975),(105,12282175635),(108,100617059246215),(115,4243161012352741482521),(117,704545),(119,14295900304),(121,122407096840672632358789126),(125,128103306305670),(129,16309305427),(130,16980476089),(138,123314123386405015691821122),(139,123314603015258981840576578),(146,1094503917570801798),(147,74962367014719950362878150),(148,8154397715624180719752),(149,9335137998015013716113),(163,105563586428961),(166,83572547919905),(170,1139544862251368641),(171,69823804402924402805981206),(179,12953297049),(180,1581239),(181,436896997979717657),(183,128648968003619),(186,1819509227992186914),(189,6604452351175952130135),(194,10846928735012546469894),(195,10847144907794660253702),(196,409863304178384925),(202,1035927981598785670),(203,16617317566374386972368890592535789578),(205,563009333223759931),(207,891353100192596835057327996998),(208,10962522408213225041058848400781226549625131122720),(212,29319808833941624739938374),(213,1115169304772864349904818656701348752299999238),(217,65288156192370657376477319),(219,163425616307353245215308726278),(223,4464621029226292109353),(224,4612231017210795745367),(231,139102986404025),(232,16309305533),(233,59927343505434),(235,83016886444070),(237,9298275989429750079520),(238,864776896872423488),(247,1085484072456175761),(249,16617195864489124568339110882378334214),(252,9298275989428407902297),(253,1139544312495554748),(254,1094503917570834570),(255,100616052621465),(256,8965959893568273334406),(258,106115221553305),(263,133605830574131),(265,1116979029653635192),(269,1139544862318485597),(273,34458075451054093767082002),(274,139104530170049),(276,8633778840820672847931),(282,1139547611030438076),(283,508942495175229478),(296,1080947479962918993),(299,1121530463808970905),(304,4612194978516896579613),(315,58639802121807689665306758),(317,292760366809874457),(320,91819354816567),(321,9335174007568431808669),(322,1094477526070411414),(325,102816686727207),(326,8855139800492855271457),(334,1139547607875911832),(342,6862873390397438509088),(345,1085497817961980074),(348,1139543212648005808),(354,9335174031757284933784),(355,1035911484024758359),(358,15704358979),(359,1135009371148263485),(360,1040433231030509718),(361,923349534779777160),(362,1139547607540367512),(364,33853797224871843596697634),(368,139100771729565),(377,106114617442449),(382,136904701403248),(386,9187564043223495475352),(387,1425454),(388,80273610948675),(399,14794739153262386675778),(409,508963937866752047),(412,8855301930079440609313),(413,98531217830747915955060808),(414,98531217821736868208263240),(415,15436677319),(416,13423403142),(419,134156727894228),(420,702645111263707169),(425,139101174456477),(426,127008761258150),(428,436896997308817433),(430,8855139765306268057628),(433,9335043381186522202265),(440,119303521828896),(441,1080992561818869838),(442,1062978718434410635),(443,13691871370),(445,58830449418317),(446,51132592922694),(447,8855139800491848597592),(450,76171181910599330202771488),(451,508960089374588960),(452,5132063720525843755423117532061744),(453,73146543022279771713445913),(454,14832722058),(455,129207784546474),(456,13624377485),(459,6493974575657780330632),(461,16443097184),(462,138554573168781),(470,105563317551137),(472,547231159739103878495264227476),(475,508966136822898705),(476,1135039063265132753),(485,133047014588483),(489,136902151200944),(493,9298275989426595807264),(494,1089999768119787570),(495,9187564028380759654553),(496,102158438020457321854566470),(498,16242082003),(499,14228807826),(500,1053968764360220768),(502,2292159902540304564310505339240477),(503,13724936103721805086776),(504,517966739612033046),(507,5608458770086332391440),(509,139104932790455),(510,7859263322892843270280),(512,9002443503568106971187),(513,9150666051479267565703),(514,8892375600152152965314),(516,4243215057748434214934),(518,864754356279836694),(519,76171182126824891492335663),(537,1089999768187756719),(539,1040455772092547223),(542,702645114417979425),(548,16644776088),(549,544997684231733304),(552,1089937637928280151),(555,1134990677303369817),(564,102265051127866),(565,1094443435035156509),(567,131951596798041),(568,1121523866068074647),(569,9150404801458388541468),(571,2515266406971510306941989988876316),(575,72539681625894416395108392),(576,1135040709243666528),(577,508960090112655377),(588,194620672491619),(589,194621209362531),(590,194621209395299),(592,8375664079363223412871),(593,16242229475),(594,16242262243),(597,5608319158497346854945),(598,1982565),(600,702640713217318928),(602,8486020237347470893078),(606,128106460790951),(612,480376050129910541991885815946),(616,132498466873425),(617,6862913959078774038586),(619,76171182126781460783046704),(620,864776898751496253),(621,7084198295981418356761),(627,9298276038364058402992),(633,16107307089),(639,1040455772226838663),(644,1062978719843836079),(645,1085495067505189009),(646,837757502091370631),(647,12953452689),(648,1080947480969617497),(649,5755816532299695390737),(650,8597223194669492920470),(651,9298244509318241591471),(658,1135039063265132748),(661,128653061865561),(662,36574175444400737622622240),(663,1085473625619161241),(667,15906709713),(669,1085497816351367338),(670,1049465171041706154),(671,837753100084912186),(676,102816686727334),(677,702645111263797276),(681,133602944950422),(684,98410049232934),(685,9187518986886189301898),(687,136905506840755),(691,72842245180744792216436761),(696,544988887400505376),(697,8892123343588780810296),(698,100615448510488),(699,1675407238955417684),(700,1675407239156768852),(702,10537345171),(704,136904768413846),(706,139101174210617),(707,990878239617589387),(714,12685074582),(720,84122707042331),(721,36271648864101102482980898),(726,127558852821209),(729,127558852821201),(734,9150404799261445906470),(735,73147133092910148648362016),(737,2028404386284037923462673126735878),(738,9298280541963484070064),(739,1080992561818869856),(744,14351864145614343323654),(745,106664910053514),(746,14499438098204019736582),(747,7869822533871926741820353624195106),(748,16376553667),(749,15089733908562725388294),(750,1842027226129039394),(751,1139547611030405303),(752,3186959),(753,1121528813870399705),(754,3186967),(756,12685074598),(757,3350807),(758,9335043396577268531256),(759,3350811),(760,8486020236247892090902),(761,548886),(762,136351924822074),(763,1085464276884332678),(764,9298280541963685781680),(765,138546787590233),(766,3187043),(767,1139547611231617208),(768,3186983),(769,58639802121809339134173318),(770,3350823),(771,563013731606028348),(772,8929021365024385925136),(773,136355548889177),(774,1116958684795871261),(775,1751962931102638098),(776,1135043453593067613),(777,4243233078744281964594),(778,7084387477404552478753),(779,702614324535320603),(780,1116978477548396571),(781,15705358563),(782,2028448957264014187361744988487686),(783,3187015),(784,14647165200672710262850),(785,20771215883096574528309364107185029154),(786,4169446099150908809286),(787,15052993570294320398402),(788,391845606865551379),(789,12064621030353373036610),(790,1139532215182966941),(791,3948044634570407501871),(792,105563317993505),(794,3187027),(796,7584006173),(798,9335137998562622144688),(799,16980345017),(800,14942313105852063088706),(801,124804368777350),(802,80273610948643),(803,80273610948709),(805,20605488388512722830974286035146907682),(806,56825306493165181198278796),(808,9297843613625127403552),(809,864793393237540897),(810,55616491349509745386061958),(811,1135039063196958762),(812,74962256289195867029110840),(813,1035908187906162790),(817,1089951383434608754),(818,1080944184179867760),(819,47153494035810483368894497),(821,1117024657037000736),(822,1058472918575865991),(827,657604719695413264),(832,123616354697178089867509794),(859,1116995522328051832),(864,1116972981198831736),(876,563013181447299101),(881,1053922586415644778),(882,7718191139),(883,486447590205513807),(884,8929260009623403552790),(887,599208922401563954763505278993),(888,544971291791458321),(892,819750794995089425),(893,117269494144201286700302370),(896,1116998270905647194),(897,6789226060327208894534),(898,138544975421518),(899,16980345011),(900,126456722677824),(901,702640713217277984),(902,7545932871587363591546438876299346),(903,436896998114123801),(904,522480784801194034),(906,139104530219186),(907,1121515067424317557),(913,134706482872440),(927,4243233078744281899050),(930,977397131307974850),(959,122408203798455938494070850),(965,5111682249120320147912387436486688),(975,1080969470195408960),(1007,20106845326115260061128723484564095010),(1027,436897547668365329),(1028,4612231017210392879133),(1029,508960089509019718),(1030,1117024657036886086),(1031,121510599205058),(1032,1117019159009239136),(1033,1094503917638443206),(1034,873798944769122442),(1035,17115838850115866569862451978368598026),(1036,76171255152619728492904474),(1037,129205167055014),(1038,69519949927279535533473871),(1039,1139543212648317132),(1040,16712098018),(1041,508942495779250208),(1042,1080949679992873053),(1043,1116998272919207993),(1044,76171182126824894981734459),(1045,544988887064903712),(1046,7969682573058819367047),(1047,36574175444396339576045600),(1048,8965991420966902775942),(1049,105562780581921),(1050,562985691509096496),(1051,864770299802632225),(1052,109962371203209),(1053,1139543212648366288),(1054,1139547611231568050),(1055,1053921484755968033),(1056,80273610948694),(1057,80273610948698),(1058,1134987379708313724),(1059,864771402066083904),(1060,80273610948704),(1061,837749804301860922),(1062,819735405792378934),(1063,9335146996967327498440),(1064,1040432131183337622),(1065,136351656386614),(1066,1116998272918749241),(1067,1121496924475826326),(1068,14315123807345938333762),(1069,136905506881689),(1070,103366643826827),(1071,8486367013419199496214),(1072,37783101309053563839307835),(1073,6899852479376994861102),(1074,102814740168794),(1075,8966171565502290649262),(1076,1139547611231699122),(1077,864774697849143329),(1078,127005875372207),(1079,9298280537558256320614),(1080,1139547611231748312),(1081,972865490711134344),(1082,1053947876122378273),(1083,1121515067424571552),(1084,2028466290842674116885172300431366),(1085,1044962120432017583),(1086,127005875364010),(1087,136129065361747254362354914658269148864546),(1088,72845455022299458979495961),(1089,562985690770702365),(1090,8929061886975671803965),(1091,626464155041642236055568965658),(1092,15503745190),(1093,864774697379110967),(1094,80273610948686),(1095,73148867388610746598096975),(1096,102816149790859),(1097,1117025214578606256),(1098,132505715417264),(1099,139101174431901),(1100,16912711773),(1101,73148498273554499174522904),(1103,16913244361),(1104,292764765259038737),(1105,11745411121),(1106,6494024117452704669832),(1107,132502963200105),(1108,1121529914053157080),(1109,12550873242),(1110,131947905630289),(1111,1085494517279613073),(1112,16309305531),(1113,544998782736703544),(1114,4612231017210728349721),(1115,133048692228146),(1116,14832705692),(1117,9039422560108445917239),(1118,563016481592983602),(1119,96768768417927),(1120,1116998270905163831),(1121,106115422896285),(1122,563016481593065532),(1123,702628066148712473),(1124,463924642386993199),(1125,544971292731113504),(1126,1116971880478679073),(1127,1116998272918601785),(1128,864776896872398881),(1129,129205167063215),(1130,139102985822269),(1131,508942496047759407),(1132,1139544862318485724),(1133,1116999922856960055),(1134,517967838720778295),(1135,139102986403957),(1136,105563585888289),(1137,16980476124),(1138,517946946456313882),(1139,8855301932277457191000),(1141,1121528813870227632),(1142,544971293066715168),(1143,1135039063197065312),(1144,76473450479729091858415686),(1145,684599925757370391),(1146,1135043461780512846),(1147,601709588411321238805166506118),(1148,770174366729855055),(1149,1139544860908855483),(1150,1139547611231650008),(1151,1121528813870317752),(1152,869298093920878737),(1153,91812979466262),(1154,1080949679992610849),(1155,648571678695759951),(1157,7084252354570109820987),(1158,864776900562919448),(1159,96768768565387),(1160,702614322790277145),(1161,9150670557827942711496),(1162,9298023757610289201184),(1163,1085473625686270105),(1164,16712007896),(1165,4612231017210057261081),(1166,1139543212648317149),(1167,133603616317610),(1168,11812552857),(1169,129204361674891),(1170,684627416971264024),(1171,12953452704),(1172,1094478076094898315),(1173,2434168957717639150333346336538658),(1174,136905573728361),(1175,1094477526070542490),(1176,9335137998014409965762),(1177,66496823744058005491163275),(1179,123314123386405014953541657),(1180,1012659133566734209357168435218),(1182,563016481593032760),(1183,563003285842837578),(1184,517964540790104090),(1185,2028466291749516060052333485178886),(1186,127007620407462),(1187,136905573990589),(1188,76473745663670221834567864),(1189,100063276326966),(1190,127005875372078),(1191,7674741838960152158348),(1192,1121528813870252208),(1193,869298094524833945),(1194,1121528813870047398),(1195,15089945614032249954338),(1196,136128234736234184260452964292328853725218),(1197,37783396492986990186684471),(1198,481939042305957930),(1199,16443203754),(1200,4612231007314721300560),(1202,616550965829870257711049015436),(1203,995362044612632656),(1204,16309305554),(1205,136905506963639),(1206,544992186337779753),(1207,544997684231815238),(1208,508963939007717424),(1209,544988887064920134),(1210,1094503917638443208),(1211,84672664223889),(1212,9335142504913780211913),(1213,544988887400505424),(1214,463919145969901590),(1215,1035929081647349934),(1216,436897547668758560),(1217,563003285842886688),(1218,508966138500882511),(1219,1089955232597753970),(1220,1089919493704253462),(1221,136905506881719),(1222,436899747295928345),(1223,74962329553702374263677008),(1224,121502545149984),(1225,10738679831),(1226,563003285641101341),(1227,29319808788901229815406618),(1228,136905506832567),(1229,1121530462130856089),(1230,562999985160208413),(1232,106114684551321),(1233,133606435250386),(1234,4464621029227030569039),(1235,463919145969926223),(1236,6715177846115918069792),(1237,136905506881729),(1238,129205167079563),(1239,8670987639222433071242),(1240,139104932823256),(1242,8855301925679783215136),(1243,1121530463943147736),(1245,119307213283462),(1246,9150666051479267770566),(1248,129758144512075),(1249,1139543754282836055),(1251,508960090381549647),(1252,127008760971415),(1253,3948067152569081397327),(1254,76473487107478473721511964),(1256,134702725046426),(1257,5906292803),(1258,292766415130460189),(1259,4169428084752130891850),(1260,7084346957653296545808),(1261,1121528814205984976),(1262,436884901674221593),(1263,1040455772025577647),(1264,1085473625417687185),(1265,9002812801486598889555),(1266,481935743771099215),(1267,436899197002973213),(1270,8633918497494601515146),(1271,1085494517279621265),(1274,8560036900521772703815),(1276,123617277192009961460531234),(1277,69517477811373728655401039),(1278,517963990765748250),(1279,16617114724944771795730637837180223498),(1280,124806851911818),(1281,139104932954328),(1283,130307362480202),(1284,7969822200590991827094),(1285,9187564046524177907889),(1287,15089909585234157207586),(1288,136905372786883),(1290,7084369463005371957271),(1291,133603012305043),(1292,75264635322574957228515506),(1294,1134992874514612256),(1295,9335137998014611202235),(1296,16443170982),(1297,4612231007314721300512),(1298,517946396431925270),(1299,1094503917570900114),(1300,128107668988056),(1301,544999332492271641),(1302,16617195862012337906097615151594356742),(1303,133603280773274),(1304,2434166482744992868098160277864488),(1305,517946396431958042),(1306,4243192539750297198647),(1308,4243215057748501389391),(1309,127558852821192),(1311,1094478076094898330),(1312,136903694680181),(1313,9187451394952519974969),(1314,562985691509030944),(1315,468430992672743503),(1316,7084387479603508609056),(1317,139104396075228),(1319,4280162584141565976599),(1323,14351864154961266040838),(1324,16644776141),(1325,16309174461),(1326,136905506832571),(1327,106115489988765),(1328,1085495067505336465),(1329,401447),(1330,95663283626001),(1331,436884902009831449),(1333,601711705544336747831340957841),(1334,14905419598461042745378),(1335,7674638256168789745799),(1337,132504104468625),(1338,1085473625686147217),(1339,16712007869),(1341,463924643528040486),(1342,98414009008210),(1343,8670811983985437507616),(1344,48384350740487),(1345,14351864145614947368966),(1346,1094504467595583690),(1349,136905507012801),(1351,12550750362),(1352,481939041164943371),(1356,114905475383328),(1358,1053945679448522926),(1359,213862662848611),(1361,16617195862012337906097615703833329682),(1362,134698295296056),(1363,8965959894120512241802),(1364,76472675203001665288863776),(1368,508960090381475872),(1369,17614299407965097948433072918719152194),(1373,1139544862318362829),(1374,12282282134),(1375,15503646855),(1376,136905573728345),(1377,136905572950073),(1379,101709188038688),(1383,1121515617918664857),(1384,1121502421899804825),(1385,292764215100571665),(1386,544988887400439881),(1387,1121523865061171353),(1388,562985691509096480),(1389,136905574121655),(1390,139104932921527),(1391,139104597278907),(1392,139104932823227),(1396,517963990832963606),(1397,136905573990583),(1399,10738647067),(1400,10737639447),(1401,2214813719),(1402,517963990832963654),(1403,136128068501605072126751667837006543773702),(1408,139104932790456),(1409,139104932823228),(1415,139104530301116),(1417,76473745654662473696542925),(1419,8855306453475109773486),(1421,136902151209120),(1425,414381199000559645),(1426,128100688592944),(1429,76171476923422911161360416),(1431,819741454247182390),(1432,1116992773347090489),(1433,1058448728716075162),(1434,3800470679781707800623),(1435,11812593707),(1438,14315123796898765725730),(1441,14905419607257471377442),(1444,563016481593114706),(1446,436899197137166362),(1447,133605831155925),(1449,132502896590993),(1450,1058449279075868826),(1453,8892380109250009637039),(1454,14564352146),(1456,1053944579131490442),(1457,132502896558225),(1458,14564352151),(1460,129207784259722),(1461,100617059221639),(1465,103366643761299),(1466,11745443879),(1467,481917599077490714),(1468,1121528264047395016),(1471,8670879535234290417712),(1473,1053944579131490459),(1475,12550791307),(1476,1040432681274695830),(1479,292766414593564689),(1482,6272586602631016144947),(1487,1139544860371943580),(1488,4280162589091381600311),(1490,517946396499173414),(1491,4169256924873861890073),(1495,128102769434758),(1496,100065759912075),(1498,873799495061913738),(1499,1035927976296177703),(1501,84122774093914),(1503,136905574211810),(1504,508963937799503889),(1508,891803995953234055),(1510,562985691509047338),(1511,102815075868819),(1512,133605830893746),(1514,1135039612953886896),(1517,127008760971398),(1518,1094503917571063974),(1520,1094503917638443174),(1522,12550873258),(1523,1139544862251368636),(1525,12550873249),(1526,14832787602),(1528,12550856857),(1529,131947905556497),(1531,85221144526906),(1536,837755298839748666),(1537,87971467542667),(1538,1139543212648366256),(1540,481935193277063238),(1541,138548934877277),(1542,9664413743),(1543,1139547611231781052),(1545,106115422748825),(1546,2028466291749516073564784185065478),(1547,136902151200928),(1549,76473561182700542774075563),(1550,9335133471323024908448),(1551,106115422748829),(1552,127005338452103),(1553,56825417187140972093505674),(1554,1058470169796796554),(1555,1058470170803527855),(1556,127005405601927),(1557,96768768532615),(1560,1121530463741853880),(1561,1990851),(1562,544997684567400496),(1565,1139516821147680944),(1566,1121528814205984944),(1567,139104932954299),(1569,1139544862318485692),(1570,1139547610761986268),(1571,481935743771074586),(1572,563003285842821152),(1573,1121530462466408600),(1575,544999332425162777),(1577,15571148995),(1578,517972787932479526),(1580,84122774093878),(1581,136349643120727),(1583,16644243545),(1584,83569393999950),(1587,1089954680358510679),(1590,129204428857483),(1592,12617998483),(1593,127555698098265),(1594,102816686727318),(1597,76471494575357100204613680),(1601,7969822190145430036616),(1602,1139545409590984898),(1603,436884901942657053),(1604,75263159416379038799962248),(1605,129758144512204),(1606,14564303000),(1610,517972787999858726),(1613,1134986279256858705),(1614,702640713217220636),(1617,1053944579198673034),(1618,468430991934480422),(1619,12349530259),(1620,139104932790425),(1622,14027415690),(1629,7084252339176946802713),(1630,1117024664487215270),(1631,1040432130981437511),(1632,792729752423284875),(1634,134156727894237),(1642,1121530463808970936),(1645,7158165463547801387146),(1647,1135039063265132714),(1648,9150675058121249792105),(1649,63228361768982),(1650,133047350132758),(1654,8892389116999019921579),(1655,1094498966815842487),(1658,7121289990348647784615),(1661,1094478076094898346),(1666,1040432681274720431),(1669,517946396499173398),(1670,139100771729562),(1672,139104932995265),(1673,9187564043226314096814),(1674,1139547611231748280),(1675,7181434955),(1679,1035927981665935494),(1680,468430990793433135),(1681,544988887400054809),(1682,8928908745346887942176),(1683,702641815480746077),(1685,1053944579198673031),(1687,9664462895),(1688,508942496047685664),(1690,100617260572822),(1691,1117024664487215143),(1692,134703195054263),(1693,87971266240647),(1694,4612203968122623287338),(1695,623985859804967667872587481233),(1697,6789122481387425939592),(1701,544988886527975456),(1705,508960090113040416),(1708,689133765914607694),(1713,797205857883873336),(1715,508963937799643153),(1716,87971467542675),(1718,133605830836370),(1719,139095536541757),(1720,436899746691678225),(1721,720660606466015270),(1722,6457126125706261487666),(1727,16711688349),(1728,1116976276981907488),(1731,18777373921608059924081185397051629602),(1733,6973621448971180490896),(1734,3579078221298600747025),(1736,139104530170013),(1737,436899197137412125),(1739,436899196936232992),(1740,9187523495984113320089),(1741,4243233072696968011855),(1742,102816619372694),(1744,1134986277444886544),(1748,1139547611231649980),(1757,8121000024),(1758,1139547611231772903),(1761,436899196801646618),(1763,76169041687463665823301664),(1765,4612231017210728603704),(1774,7969822190145430036630),(1776,292766964886396967),(1783,1085496716571312273),(1784,4612194984015663063088),(1791,3837386685927263756335),(1795,4464580493531110973495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c4a184630919 0x1c3c198833700d6 0x143578c6706b2 0x5a439887e30de6) (w 0x1f243eb87a70f72 0xeac3ef489d8e26 0x124c0e683f9069a 0x349417d859d0b3e)) (q (w 0x5443c686f305ee 0x1abc21d876704fe 0x190449b89808fbf 0x7b40f88b430bba) (w 0x118c3d3815113ba 0x1f8c3c686f308c2 0x23a644e87670e26 0x277421a843910fd))) (q (q (w 0x1e34379848f0922 0x1abc0a887130fc6 0x23a43d3889d0ece 0x8da43fc6af0f92) (w 0xafc0e4874d0516 0x34c413783870342 0x1e3437981f71046 0x1d9c0a887130fc6)) (q (w 0x10ec21c8435113a 0x1d3414581de8343 0x1d9c38982bf0392 0xebc31341c9913a) (w 0x24dc247849308c2 0x72417c428b9b2e 0x22743b3871303da 0xa2c37985dc8393)))) (q (q (q (w 0xa240e4878d0fc6 0x149c3ef88010f92 0x54443f87310f4e 0x72644e87670d5e) (w 0x6820f8c1f104f5 0x7243fd8d5318ce 0x21fc39887a703e2 0x1d9c35781510e26)) (q (w 0x106a0d0c7d7113a 0x1cc20e4c3350852 0x28c213dc8011c0e 0x6960d2834f0b2e) (w 0x192a0d0c0050341 0xbb63f186f305da 0x169a293c2951b31 0x165e0dd8be512be))) (q (q (w 0x257a325c2950499 0xb0c15447138376 0x16dc29947df8ece 0x1fec1e082a90922) (w 0x6840f582090c12 0x1b4a2dbc2eb0fae 0xaa415e82c914be 0x57449342c98b6e)) (q (w 0xb2616487de8b6f 0x9342e0815900c1 0x200413f86af016a 0x9bc10c873115ba) (w 0x162405a864a80c3 0x9d413988010d5e 0x14e428f80608c97 0x8243b3864b0416))))) (q (q (q (q (w 0x1662030c2190342 0x15ac2c4880108a2 0x131c05a824d0f72 0x138c31685ce88a3) (w 0x1abc13f88010b12 0x1146137878f08a2 0x2443dc89c312f9 0x20043d386f10446)) (q (w 0x1fb4030845115ba 0x9bc32587311a0a 0x1a2415f888505f6 0x7ac104820b0ece) (w 0xaf40d0829b0fc6 0x1e3c31e40618432 0x1e9c03287c88447 0x88c28085190fea))) (q (q (w 0xaac15482bd00c2 0x1ee2030c2c91006 0x1fb440087d700e2 0x192c3988d050bbe) (w 0xaac17d821904de 0x1e3417c82bd110a 0x200c14d81a10fc6 0x7ac03087fb0592)) (q (w 0x13540ba40718ece 0x74c62286411002 0x14cc263834f0a02 0xe1c22f83f30a6a) (w 0x1f5c1e084930922 0x200c3f1878d0de6 0x7ac03087fb0592 0x68403882eb0c12)))) (q (q (q (w 0x74e670853480e3 0x297c63386390da5 0xbfc14b87d71aa6 0x1fec03882bd0f4e) (w 0x255c299407180c2 0x2ac46e181151ade 0x1ee43e483b31aa6 0x1f8c3c686f30fae)) (q (w 0x1843fd80710ece 0xaa416488030f4e 0x74c1d987d680e3 0x200467082a905da) (w 0x18403887fb0f4e 0x1f5a038c7670592 0x1f8c3c686f307da 0xe9a0e9c74d0f92))) (q (q (w 0x1c1c1344223889a 0x9bc17d87668593 0x2aa2176c5ab15ae 0x3124401438788be) (w 0xed43dc87c91386 0x2e221e0c7d70f4e 0x82410243ed81ae 0xed41e08492840b)) (q (w 0x26821e0c7d70f4e 0x53c3b386af0412 0x6841e0813f02a6 0x5242df43c18fae) (w 0xb9417188030da6 0x1f2414881610602 0xbb2228c7d70f72 0x131c6a98801083e)))))) (q (q (q (q (q (w 0x223c1018153105e 0xed403984510ece 0x1f5c3d383c10ff6 0x1cc37786ae80e7) (w 0x1ce3eb87b90f4e 0x5441c589cd1005 0x354c2328467027e 0x1f243d381a1138e)) (q (w 0x1ee463386af0fae 0x1a24105850e85db 0x1fd21c5c1a100e6 0x150c023850100ca) (w 0x124c4c183a91006 0x1ee463387c90f4e 0x6845a981a70416 0x1d9c0a880730d12))) (q (q (w 0x1f5c17687fb0716 0x40403040478d5e 0x234c4c3874d027a 0x82c023815f18da) (w 0x1a240d08b53034e 0x30f4400406180e6 0x124c4e584290fda 0x19428085430752)) (q (w 0x1f243d380610fea 0x69c10587d70f72 0x1cc34481a116a6 0x63461e827a80c3) (w 0xea426389cb0fda 0x19428085430a82 0x1ee43e487a70fea 0x69c5b1820b0fae)))) (q (q (q (w 0x1cc34481a116a6 0x200a13dc38b0ece 0x3224095880112c2 0x63c01183a90946) (w 0x31b46f7866314de 0x52c369857d04f6 0x2d8c1c5876700c2 0x1ee43e4878f0416)) (q (w 0x11c0af81a10fae 0x31ea030c0730d12 0x200c03889c305e2 0x198c15e82c3031e) (w 0x1b4c080810f0552 0x261c3a681d3027a 0x31b44698767034e 0x1ee44d081e503ce))) (q (q (w 0x1fec023815f0fae 0x1a240d087a700c2 0x27044eb407180e6 0x14043dc87ed0946) (w 0xecc03881eb0a66 0x1e9c03087fb0fae 0x117c293898e8257 0x2d4331858706ea)) (q (w 0x11c3dc878f0afa 0x14d426380730d12 0xecc0f585330a02 0x1e9c03087fb0fae) (w 0x6840c7807103c2 0x52c4f3412b8256 0x3d4082881883a7 0x4f4398802f0202))))) (q (q (q (q (w 0x205433181a70e9a 0x248c0f4881b130e 0x1b4c2be80b50256 0x1824299850103a6) (w 0x1f243c7807103d6 0x1a24023815f0342 0x1843fd83b300e6 0x271a023c7d70f4e)) (q (w 0x1924320842108c2 0x7940d3895d0936 0x261429a850503d6 0xcbc19884bf098e) (w 0x1fd44e58c090fda 0x1fec1d98047094a 0x1f243dc87d700c2 0x6843f1878d0f4e))) (q (q (w 0xb740898b54808f 0x1c61d4895080c3 0x1ce13f84311551 0x174a095c59305ed) (w 0x5a43aa887d037a 0x8e45da41a190a2 0x6840c687551246 0x6860b486fd02d2)) (q (w 0x6345b0800717b5 0x5a437e81a1094a 0x10dc428427b844e 0x68425289df04f6) (w 0x6860b486fd031a 0x10c42cf8cbf0835 0xa2434c87690eb2 0x341405f826f050e)))) (q (q (q (w 0x5a437e822b10a2 0x5a401941a18342 0xbb608386bc84f7 0x23121bac42b1aa5) (w 0x2b62090c1230242 0x1522091c2c31486 0x11e4525438b831a 0xf0634e883b03de)) (q (w 0x10de29b8b5b1915 0x10de21b8ced1475 0x712228c8390116 0x43c09e84370c06) (w 0xf1434e8c29124a 0x2d8c1e38839114a 0x1aaa1e2cb530416 0x11940cd43c79396))) (q (q (w 0xf042a086b30a02 0x6ec32984b7098e 0xf143548335078e 0x21ac09f890d0752) (w 0x2d4c34f86a105d6 0x1a945b181770416 0x8c07d43c1829a 0x2d8c1e085450116)) (q (w 0xf060a6813f0416 0x1a5448c88c104b9 0x43c09e80bf01b6 0x16c49289bb01f6) (w 0x22c04481770046 0xbac09f890d03ce 0xba444f408b829a 0x2cc096812f01f7))))))) (q (q (q (q (q (q (w 0x275c35440b3821e 0x4f41b28bb110fa 0x2cc492811100ae 0x1a9403c80231072) (w 0x8e0f0869f0d42 0x209c2638041008d 0x97429a821d04de 0x36c329869504be)) (q (w 0x43c09e8a8f017e 0x4fc175890d124a 0x1a941e086ad0956 0x1060f0817703d6) (w 0x1aa44e58b7f0d55 0x16c1bb8041031e 0x784011808500be 0xbac435813f121a))) (q (q (w 0x12ac0a6869f0d42 0x7ac35283c10d5a 0x160c05340238116 0xb0c10c86b30e2a) (w 0x11c15482ab057a 0x194c0e286951466 0x40409d81130992 0x22c175890d0d3a)) (q (w 0x1c01181e9034e 0x305420e40a78012 0x1aa419a89d70996 0x1a4429a84c70986) (w 0x2fc01480b38d4e 0x4fc00a80a7027a 0x1a7c35082eb10d6 0x1a941e086ad0956)))) (q (q (q (w 0x29e011808b03d6 0x316a04fc2dd013d 0x11a1e2c41f1232 0x2ba4354832f17ba) (w 0x131c1e2897d0836 0x37c04f81c50a6a 0x21ac48680bf1762 0x7ac255869f05d6)) (q (w 0x4a1e3c6a50d42 0x1ac2282c111021e 0x1344b2813312ce 0x4f41e385750bd2) (w 0x8c0f480a70a0a 0xbac486869d0116 0x1ab425586a1027e 0x11f2011c6a50782))) (q (q (w 0x2ec125839317ce 0x248c2f4807d0266 0x31cc4be407d80b6 0x634131853d0d52) (w 0x16c041807d03c2 0xbac486892501be 0x8c1e0869f0d42 0x4ec05f814d027e)) (q (w 0xf14574804680fb 0xf241a8835b1026 0x20c04f805f038a 0xbac435890d0332) (w 0x4fc05f80230782 0x1040f286a101b6 0x1a940a6807d001a 0x7a41e381e68083))))) (q (q (q (q (w 0x1ab403e80db0082 0x43c49240418782 0x4fc020813d0222 0x2a12020c2eb121a) (w 0xf2419f8047072a 0xb434a83511466 0x2d840d3807f0992 0x2434e81e903ce)) (q (w 0x7ca016c007195a 0xd9c26585db022a 0x18a44eb84b70086 0x63c34a86a9066a) (w 0x194c01681770316 0x1a4409e81010226 0x4fc48686a70d36 0x1a7c35082eb10d6))) (q (q (w 0x1a941e086ad029a 0x8e02080150046 0x9c01481eb0165 0x5401180bf1856) (w 0xf0435684ab0082 0x1a7c35082eb10d6 0x30541d340238d4a 0x25f420e84270916)) (q (w 0x21e422a402d866a 0x1ab425583328083 0x131c70386b109ba 0xb435480438986) (w 0x37401380290d2a 0x21ac3538691017e 0x1a4c352869f0d42 0xa600a82eb0046)))) (q (q (q (w 0xf1412c820f1135 0x174424a84c70bae 0x1ac59a84b70c52 0x10c35483350302) (w 0x1a84353869b0d22 0x2401186930d3e 0x4f40898653002a 0x1a94175890d027e)) (q (w 0x2af434a40438052 0x7f2021c0290086 0x2ddc15586ab034e 0x1fe31786aa80fb) (w 0x8646b68495093e 0x250203ec69f00fa 0x11c57a808b890e 0xbac43586a900fa))) (q (q (w 0x4fc09e81010d42 0x11c045889a814f 0x121c20984588117 0x269c60a89968167) (w 0xb419f83430166 0x10c19780a7095e 0x1a8443586a70d22 0x1c01186930d3e)) (q (w 0x194c08080150012 0x4fc014813d0226 0x10e35282eb121a 0x12e44d384950205) (w 0xcd4016808b0166 0x1a843538691095e 0x2e9417788e48117 0x64434a807d008e)))))) (q (q (q (q (q (w 0x10c0bb808b0d52 0x4f408081130ca6 0x1c00480150052 0x1a7c435813f121a) (w 0xbac01186930d4a 0x27f45138046802b 0x6c402b86ab06ca 0x20c0f581df034e)) (q (w 0x16c09e80df04ca 0x5dc35089250222 0x6c40fe86aa8053 0xbc40ef4043834e) (w 0x334574407d8552 0x250424a8487146a 0x17540238b690bce 0x6c40d780430d56))) (q (q (w 0x34046807d034e 0x4fc34d86910052 0x5dc35082eb10d6 0x121c1d28af48053) (w 0x4f2021c9fd1282 0xaec49788311762 0x20e445288f680fb 0x1ab40f589ef14d6)) (q (w 0x1f40d3823703be 0x18540898043008e 0x4fc34e81770052 0x1a4c34f86a110d6) (w 0x23e4355402985d6 0x1a7c34e812500fa 0x86417086b28087 0xf544a0855708ca)))) (q (q (q (w 0x1a840898043008e 0x8845168af480fb 0x25042ab848708c2 0x1fa045c3d513fa) (w 0x194c0458047024a 0xa45ed849500fa 0x1a8443586a70d22 0x8c00a86930d3e)) (q (w 0x4fc0a682eb121a 0x1a4c34f806d0d4a 0x125402140298046 0x40401e819317b6) (w 0x4044c98ae88087 0x126404a855680fb 0x21642f785fd021a 0x11541b3836d022a))) (q (q (w 0x109c210848713ca 0x1f403fc3d50296 0x1a6c14d8043008e 0x21ac09f890d0d4e) (w 0x54011869f0d42 0x1aa401482eb0d4a 0x99c1378de08087 0x28d410c829f0d2a)) (q (w 0x5dc5ed84950aae 0x1f6350804707aa 0x121c22a806d10f1 0x2e92045c4270842) (w 0x17542f380cd0bae 0x2bd457483370ba2 0x11c1ea807d0116 0x1a84353869b0d22))))) (q (q (q (q (w 0x1f608581090d3e 0x236230846310b1 0xe7c410897b0d61 0x18bc355849f08aa) (w 0x29e349869f0d42 0x29a05dc3ab0919 0x192424d808d0356 0xcc419b80f30ba2)) (q (w 0x1a84353869b0d22 0x42c08486a90d3e 0x65c24640a78a8e 0x21ac3538691089e) (w 0x36e34f86a105d6 0x35b409e82651761 0x49424f89af001a 0x1a7c1b2836b0d56))) (q (q (w 0x29c06d84168207 0x1a4c03e810b0d42 0x29e175886b0d52 0x121c1d3841108a9) (w 0x1f408180a70916 0xa408080430ca6 0x1a84435813f0d52 0x5401186930d3e)) (q (w 0x2ca00ac2eb0d4a 0x269c045841d011e 0x1b40164029866a 0x1232021c0290826) (w 0x12244ac407d8446 0x10c03e83af0756 0x5419a8029079e 0x1a8434f80230d26)))) (q (q (q (w 0x1a9c34d869110d6 0x2ea00ac6a505d6 0x160c027402388c6 0xbfc0f288ab0562) (w 0x160c60d402985b6 0xb6c0148209123e 0xc6418a8c268053 0x14c1c68c268087)) (q (w 0x1f647d82db16aa 0x22e16d811b16a9 0x22c053c66d0025 0x2dcc021807d0946) (w 0xa416d8be70376 0x4dc60e40298412 0x82416d823f056e 0x2fac18140298052))) (q (q (w 0xa616d802905fe 0x1f6205809d0179 0xadc03e82930499 0x30ea03ec2db06a6) (w 0xb6c03e8239162e 0x2b8401485891a22 0x1f1c22587ca80fb 0x117c02389410f86)) (q (w 0x22ac47d804f0202 0x9bc02482450472 0xb6c0b4801b0602 0x13e03e8c5f0052) (w 0x22e35680c70e5d 0x317c027813f0925 0xed434f40bb80fa 0x13c0b186690176)))))))) (q (q (q (q (q (q (q (w 0x5a41da87208177 0x2ec063866f0926 0x6c03e8c5f027e 0x2ee027816902c6) (w 0x6c05d88f30e4d 0x9e412e40bb82d2 0x1f645db87270d4a 0xa40b4807d060e)) (q (w 0x9e43d440bd8176 0xc1c0c0897d04ba 0x5a400d807d18be 0x1e8206dc0bb0052) (w 0x58c06d8683100e 0x2f403e8c5f009e 0x2ec4be869e809f 0x1f462f804f0d52))) (q (q (w 0x1c82027c1690036 0x2ec027872b12fa 0x5a403e801b18be 0x2ee0b48720809f) (w 0x2ec01481690df1 0x1c9205dc1690cde 0x23ec22f80bd9282 0x22ac12280470202)) (q (w 0x6c16d830100b2 0x2ee05d816302d2 0x23ea06dc9910e0d 0x1f2c515856b1322) (w 0x2ba4351410395d2 0x5a400d8ce50206 0x1f462f813f0176 0x2a72081c059008e)))) (q (q (q (w 0x2504351410d81b6 0x117c11f82b70202 0x11c0868a1f1886 0x40c06386a500b2) (w 0xa416d801b18be 0x4fc05d816900fa 0x120c258848e8207 0x1a940638ce4821b)) (q (w 0x123c08688248267 0x5a400d83530266 0x317c0b1813f0176 0x16602c810300fa) (w 0xc0c0f581df060d 0x1240d3804f1a6e 0x14401481c309ee 0x1f40828be51156))) (q (q (w 0x1ec16d80590602 0x2a2c252402985b6 0x1260b484dd1a26 0x11a027c569008d) (w 0x153c02740598e46 0x8d203dc3cd092a 0x314c3c1407d85ca 0x40e2c181548177)) (q (w 0x11a086c3cd0831 0x16c42a8414d907a 0x5561b584ef13ca 0x100c19585391915) (w 0x25a45f0855f07ce 0x24614818f1ada 0xacc6454181893e 0xca419581bd137a))))) (q (q (q (q (w 0x8fc11883470026 0x49609284bd093e 0x49e24f81270a49 0x62e06380151429) (w 0x2d720cbc0150d31 0x297442d813f179e 0x10f410383d28357 0xb7415b41af9186)) (q (w 0x5440a286bd0226 0x8bc0d581af032e 0x2a0401d80968357 0x1af41b5811313da) (w 0x1d6c36f876b0ea6 0x54421581450eae 0xa6c0758875032e 0xb5c54e403b800a))) (q (q (w 0xee11781ab0076 0x296c53b8a291355 0x1409f8b1b012f 0x217c24a8d128357) (w 0x218450a84f50672 0x1dac019846506d6 0x10ac0d887570eb6 0x21d40cb865302a2)) (q (w 0x3ac18380050356 0x42c4a141ab8076 0x8c5408c47075e 0x1dac23289e5091a) (w 0x1d5c3ad86df0ebe 0x65c32981510856 0x24020d7c0eb10ea 0x4fc6bf843d012e)))) (q (q (q (w 0x25e01d81af0356 0x6be04b80d70aa5 0x15ac2b082570c35 0xb0c30383cd0d0e) (w 0x1a346d089e510c2 0x20fc41988370ce2 0xec04b82eb02a6 0x3024208848c83bf)) (q (w 0xdac23283b5127e 0x20dc3b1876b0ce6 0x226424641fd9066 0x13cc4d58d7f083e) (w 0x77c0fe8ad10412 0x25c0d580eb027e 0x7f61038ad083bf 0x26dc1e6841f0831))) (q (q (w 0x17e430d857f0ac2 0x11944308764840f 0x1cdc3ab875b040e 0x16aa103c7630ed6) (w 0x4c30d84bb001e 0x4f406880271ada 0xbbc10c82a90202 0x4fc12e825f04de)) (q (w 0x1ec4f2400f82ee 0x97c232895d0432 0x1d443a4873d0e82 0x5dc0d38207001e) (w 0x30cc07581e703ca 0xec09f809703fa 0x1d2a007c1ab03be 0x1d443a4873d1be2)))))) (q (q (q (q (q (w 0x40452d8d3e804f 0x15f4623844116ba 0x2414232885b016a 0x4fc6f887650f8e) (w 0x1d5c382819a80f7 0x82c013807b06e6 0x25c0ef81fd03d6 0x1ee01d813f0356)) (q (w 0xa542bf892d09ad 0x107c42d419b8ffe 0x1e8c05b87f3138e 0x7ac105819b00f6) (w 0x1ee0d5809703be 0x15f44ae84951ad9 0x1c845e686b90432 0x1cb439a87190e4a))) (q (q (w 0x3ac103800f0296 0x7f403d81e5034e 0x4fc0d5809703be 0x712007c1af0076) (w 0x3c05f813d121e 0xec0d5807b03ca 0x1f7443c400f827e 0x264c12d403b8dda)) (q (w 0x28cc10e807b8202 0x66e20f8d52812f 0x143cc80c70d3d 0x6be24f88208357) (w 0x1cd43938475138d 0x77e390872f0d72 0x11a0fec8f50b39 0x8bc02342078456)))) (q (q (q (w 0x88e2bf8046841f 0x11a115c583008d 0x1584023422f8ac6 0x8de2b280468463) (w 0x129212bc49f008d 0x15ec02342638a8e 0xa7e1f1804684cb 0x11a15dc54707c9)) (q (w 0x8cc02342db8aba 0xbae2a384a28467 0x11a178c999008d 0x204c02342ff9346) (w 0xc6650b80468607 0x11a199c347008d 0x151c4bc433f9316 0xd1e5a780468687))) (q (q (w 0x11a1a8cbbf008d 0x21a4023435b97a2 0xe36677804686e7 0x11a1c9c975008d) (w 0x303c023439599f6 0xf1e38a80468783 0x11a1e4cd15008d 0x25a402343d394ba)) (q (w 0xf966d4804687c7 0x11a205c5ff008d 0x35b4023444f92d6 0x120e6de804688fb) (w 0x11a245caa7008d 0x7ec02341d183a2 0xf2e2a383ca83f7 0x11a24cc5470dd1))))) (q (q (q (q (w 0x28bc023449f9252 0x129645480468947 0x11a255cc33008d 0x157c023446b88d6) (w 0x12f62ec80468963 0x11a261c871008d 0x22c402344c99356 0x149e54580468a1f)) (q (w 0x11a02ec05d008d 0x296c0234533947e 0x14f666280468a6f 0x11a1eec54707b9) (w 0xa1402342018402 0x12062408046850b 0x11a034c54700d1 0x36440234225844a))) (q (q (w 0x153e41080468a93 0x22da2abc867008d 0x213c023455d8a8e 0x15864a480468abf) (w 0x11a2b1c91f008d 0x151c21940a5814a 0x12b62a384ac8867 0x11a2b2c8fd008d)) (q (w 0x28c0234569936e 0x15d62a389888147 0x11a099c5470265 0x40c023457b961e) (w 0x15fe42d80468207 0x11a2a9c553008d 0x49402341818302 0x49e0938046824b)))) (q (q (q (w 0x11a007c00f008d 0x151c0fe4047835e 0x7f61c2875c835f 0x1eba1c2c15109b5) (w 0xbea26dc79d194a 0x8242e245478406 0x1b6424045839a22 0x1f6c3df8743023e)) (q (w 0x166630687d88903 0x5522d8c9030989 0x55627587bf07d2 0x22d22dfc2f91369) (w 0x171634c8769104e 0x173e00381bd0329 0x175613184bb1245 0x6f42ebc26317b5))) (q (q (w 0x1c43e818d0bb3 0x172c28f8c848bbf 0x125c278451f8b9a 0x317c0ed8ce289e3) (w 0x1f646c986d48b9b 0x1b222f7c74f0bcf 0x180e3a185ff8312 0x1184304c3bd1b0d)) (q (w 0x5444c689dd0926 0x18560a880148c1b 0x18a63a18469091d 0x1ae436586bf0c19) (w 0x119c412868f0d6a 0x1d0c6a9873c8c1b 0x9cc68546398e96 0x18f63b286ad0e5e))))))) (q (q (q (q (q (q (w 0x1cb439786250e41 0x192e55282368c4b 0x2652331c1071281 0x354c3974687828a) (w 0x1ae423387248d13 0x52c014871a8d27 0x1c94331848f0e32 0x6c35c841f0d26)) (q (w 0x8340ef46938e4e 0x52438d866f15a2 0x265434a813f0296 0x1ae420f87270d0e) (w 0x2f20efc6930e6a 0x107c4ca84750242 0x6c34987350d72 0x2f639381df0e66))) (q (q (w 0xb9c180826f0bd9 0x1a0417c4121883e 0x77e1de86090c4e 0x189c15f8a0f05f5) (w 0x4ae2b7812b0b26 0xef635c81450e4d 0x10ec23ac9c70e41 0x29d43978d7f0e66)) (q (w 0x1c6c33786b905ce 0x4fc0a8814f028a 0x10ee34a872708be 0x3022c9c1490e4d) (w 0x1c9a2f6c43b027e 0x17b438d46098296 0x59c38d45ed8c12 0x1ae4393843b02a6)))) (q (q (q (w 0x16c62c46818bda 0x2160948085027a 0x203c4bd8ca90e65 0x117c00d80850752) (w 0x1c7c31680350e4e 0x17b435c86810cde 0xd8a042c13f0876 0x350a21dc02f165e)) (q (w 0x10ec1b1813b0c7e 0x1c6a21dc085027e 0x10ec35c86090182 0xef434a443b827e) (w 0x73c44b43bd8876 0x54439341cf85ce 0x1a5404281cf0e36 0x1a52042c3bd0876))) (q (q (w 0x53c39342e78522 0x225c042866f05ce 0x1c6c0a9872685cf 0xb9e042866f05ce) (w 0x19bc17385930d71 0xbcc0024085810a 0x1a540a4866f05cf 0x4fc35c8727028a)) (q (w 0xbcc304871a85e7 0x250411b42f38d72 0x10ee0b382f2877b 0x125453b81c10e65) (w 0x173c1058cdf0976 0x1cb46368923037a 0x4b429b894b13ca 0x21342c3805b17da))))) (q (q (q (q (w 0x6c390813f165e 0x21439a872508ca 0x1c9c0a9866f0afa 0x2d4002843b0e36) (w 0x4041de41c185e6 0x25dc122823916ba 0xbc06a80f501ee 0x6c09f80b50382)) (q (w 0x21439a872508ca 0x1c9c0a9866f0afa 0x3de179843b0e36 0x14f20e0c219046d) (w 0x16dc38d43bd84ae 0x3dc34a82f302a2 0x1c9423284748877 0x8346bf872f18be))) (q (q (w 0x53c21d871b0cde 0x21439a872702a2 0x3de07b869505e6 0xae26384dd0055) (w 0x1cd439685030a61 0x140e466876888eb 0x1cdc35d814b0e85 0x16de2f387ca8b27)) (q (w 0x124441585990da9 0x179e53182fa8b33 0x1b3c3b189d50e91 0x182616088e48bdb) (w 0x1d6a340c8551491 0x185c3df42ed85da 0x1a1e10482b88c2f 0x2502349c4290895)))) (q (q (q (w 0x1a5c10e86a300f6 0x5a444b808504de 0xd4e09f819706a6 0x96c574821d0e81) (w 0x342c21587428d5f 0x21406385850d5e 0x3ac1a981690052 0x3a4574458588be)) (q (w 0x338a074cd0b1116 0x3a2206c40d02a2 0x3a6075824f0316 0x11540848aa30f39) (w 0x1f3c375841d08b2 0x10bc21287bf07aa 0x117c07583530856 0x117c0758353081a))) (q (q (w 0x7bc1a1424f8b0a 0x271c4f283390ec6 0xcb43aa886b0eae 0xe14435875507aa) (w 0x35a4424433982a2 0x28e43e88abf1806 0x39419c87bf0f3a 0x3a407b824f017e)) (q (w 0x3ac1a9813f0ca6 0x161422f847908f6 0x312c62f840c81d3 0x4f405f88ab047e) (w 0x161408982e1027e 0x3ac22f835301d2 0x93e0a8891081d3 0x65c1278cbb0eb9)))))) (q (q (q (q (q (w 0x96a19cc0e9049f 0xd0e172830104de 0x8740b48085027e 0x3ac01480c70d76) (w 0x3a40b48085028a 0x8741a143538672 0x3ac01480c70e86 0xce40b48085027e)) (q (w 0x198c351408586a6 0x1a3c07580290d2e 0xce4074845f010a 0x1a940a086c8810b) (w 0x19c2074c43d0cfe 0x64a0a0c6bb0292 0x1b320c9c01318da 0xce63e887610296))) (q (q (w 0x7021a1c24b01f1 0xdf455941c18ad6 0xe16194839286a7 0x1c9c20f80f71351) (w 0x28e41e88476887b 0x1c74394872b103a 0x1cbc49882630bc6 0x47c20f83b3075e)) (q (w 0x2b3c1c08727017a 0x1c8439a871f0036 0x3dc249848f087a 0xcea08fc727083e) (w 0x1c1c170433b87aa 0xaaa21ec45f017a 0x3340d682210212 0x23432085e502ea)))) (q (q (q (w 0x24c400f83450e5a 0x6c3978ae915ea 0x1ca413f827d03be 0x124c38f871d0db6) (w 0x1c64399846308c2 0x47c4c18735087a 0x3dc20f8727091e 0x4aa00fc71b0e4a)) (q (w 0x7c2cf859d069a 0x1c7436d87290e36 0x1c6439984630926 0x47c4c18735087a) (w 0x3dc20f8727091e 0x574090401f8e4a 0x123c22f80bd003e 0x260c39a811f0e66))) (q (q (w 0x3dc20f87250e4e 0x8842bc8554803f 0x47e10588ea817b 0x1cd2090c20b1a3d) (w 0x1cbc22f83a91626 0x354c24784931306 0x7c52c87250e42 0x7e20f80f70e4e)) (q (w 0x29bc044805b0025 0xb8439e412b8416 0x9620efc219043a 0x28cc17781a716ea) (w 0x4c2110c21d11ca 0x1daa13ec2b7047a 0x20dc6d0846502a6 0x7a40d382a4887b))))) (q (q (q (q (w 0x4ec69f4463843a 0x2c042c5824901f2 0x215a2bcc5a9016a 0xd0a2c2c0d71412) (w 0x2e842c9434382be 0x195c248843b11a2 0x226400d83a90772 0xe7427c81c48877)) (q (w 0x10ec0448391009a 0x1b421c8c1a703c2 0x9c26b8829190e 0xe7624086c8804f) (w 0x79466f81eb004e 0x66447f84bb0722 0x16a42b585ab098e 0x2f6c2ea8642804f))) (q (q (w 0xadc0138b6316f2 0x88c11f8b010492 0x35412580ff006a 0x16141a180d10276) (w 0xb9c00285ab0b52 0x239c32b402782be 0x9244a340ff9132 0x4fc2468b1b083e)) (q (w 0x12440a388990922 0xd0e1ce84f31132 0xe741a182e706fd 0x226466a8947083e) (w 0x305c6bf82e50492 0x2ba21a1cb1b0526 0xadc063823f1582 0x1c9c1ce86a505ae)))) (q (q (q (w 0x5a400d84910f7e 0xa4c09b8161027e 0x58c279815d1132 0x31cc247839a85af) (w 0xb5c2c184dd19aa 0x5840ae813f1132 0x584149829d0526 0x4ce0998726853b)) (q (w 0x5a416bc01b0e16 0x317c0ae8163027e 0x1ae20aec29d02c2 0x1c944a587271b26) (w 0x5a462f82d682c7 0x3a6074815d0686 0x313a14ec15d182d 0x1d0c14e87d90ada))) (q (q (w 0x1b243ed86a50cc6 0x226400d87bf053b 0xa32179c16905e6 0x226462f89c714e6) (w 0x131c4b843438692 0x83453b828d0723 0xa4c493830103d6 0x57417983490686)) (q (w 0x944247428d81d2 0x57449342f38922 0x3a444c82f3041a 0xa7439340e9851a) (w 0x5a400d80e90f7e 0x5246b840e99132 0x1e6c3df86c70cfa 0x141488204841b))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c0a08260851b 0x5063a886bb0e7a 0x2642aa841f0e2d 0x1b4436b821d138e) (w 0xf5433186b90d86 0x524130409982d2 0x1e6c3e686c70cfa 0xe740a080990f8e)) (q (w 0x3a460982e7051a 0x5a40ae801b1132 0x1c8434487268133 0x9e449e40e981ee) (w 0x31c57487cd0f96 0x15b4527893c84c3 0x1ac4146c3d515d2 0xa7634a86a30d66))) (q (q (w 0x3dc3928dc70e4d 0x6c62f829d04c2 0x2640b38d7f053b 0xb9458d409982d2) (w 0x198a1a1c09902ba 0x1a8c34b834988ce 0x10ee060868f0d4a 0x317c22f8085091d)) (q (w 0x59c31f86a50903 0x6c1a1843b112e 0x264014815d02d2 0x3a406386ae8687) (w 0x1d0c0638d0a8877 0xa4c31f84810e4e 0x384172830104de 0x5740b4801b0686)))) (q (q (q (w 0x1d2a04cc0990052 0x27944e387491886 0x18fc12285f508be 0x1cf43a182950482) (w 0x576010874107aa 0x271c624807f1281 0x24f203fc4650766 0x1d4414a874f0bea)) (q (w 0x576137869702ba 0x2ba42478af31281 0x31b42be80128687 0x1e4c41a81eb1852) (w 0x32406588788903 0x1b5424087f689af 0x10a4429821d133a 0xf544f280050686))) (q (q (w 0x12046e587688903 0x87445e44818132 0xa5424087270fb2 0x841ea826f050e) (w 0x42406580408903 0x250412d84270842 0x10610e83d5138e 0x15bc57a8a2d08a9)) (q (w 0x96c2aa81090196 0x15be10e83d51282 0x9bc14a88050852 0x12022c1c7e70dee) (w 0xa1c393873508ca 0x87403d82a68b0b 0x22643ae81590586 0x9bc04c848108ca))))) (q (q (q (q (w 0x69c04b407b8b0a 0x43c009818f03d2 0x90c09a81310096 0x117c3cb826f0482) (w 0x142c18c0b02b2 0x842c2807b0fb6 0xa9c57982f68097 0x874161875b04b6)) (q (w 0x12c392875b0f9a 0x12e143826f0132 0x1eac4ad82950f51 0xa1c025879b0e42) (w 0x2b64359404b8042 0x26402581970d32 0x16ca025c15d04de 0x137415c895104c6))) (q (q (w 0x354c4ab811480f7 0x7ac6cb807b0d5a 0x1a9c17b82fb057a 0x1a94351869b0d22) (w 0x8413781970d32 0x1d74020876480f7 0xbd436f871b0eb6 0xa5403d4041895a)) (q (w 0x214a03dc04b0132 0x21cc05f841b174a 0xcbc45c835702b2 0x12fc51d85ad02ee) (w 0x310c29c82630982 0x90431f8245020a 0x1efa08ac26f050e 0x214c07441358712)))) (q (q (q (w 0x4d44a082a1012e 0x85c22f815f0082 0x9bc14382410c7e 0x10604c811503d6) (w 0x25e0f184f71979 0x28ea08ac3ff0575 0x79445c84f709d2 0x2ea09ac0ab021e)) (q (w 0x4d20f1c32109d2 0x63c0f1819301a2 0x142578be7012e 0x4d64878ca2812f) (w 0x8340c9cd9b0bd9 0x25dc09e813f02b2 0x4d422f80210132 0x51c0c94321800a))) (q (q (w 0x2294026812d041a 0x4e407881e5038a 0x25c15c81350642 0x414121845f022a) (w 0x90431f82450472 0x2640028041050e 0x2aa2020c02104de 0x317c35880979322)) (q (w 0x1040cb86990d4a 0x574137809900f6 0x16c6ac40418096 0x1ee2be864d12ee) (w 0x4ec094880f10e5 0x1dbc120824300f6 0x20cc470862d006a 0x1dbc22f8571027e)))))) (q (q (q (q (q (w 0x1ea431f80990f3a 0x10434f82950042 0x18fc44c40358096 0x10a41a1404188be) (w 0x75443186b710ca 0x2504106404b8232 0x12c0c7840316c6 0x44c0dd82630082)) (q (w 0x22ac5f2801b0202 0x12e0028287052a 0xf544f284910fa5 0x116203dc4f3041a) (w 0x22ac08081130082 0x12c35186a107aa 0x260c3594035806a 0x107c47f8c5e8083))) (q (q (w 0x1acc03f86ad1306 0x1a6c35186a5095e 0x2c02025c6a10d4e 0x2d3434740f1883e) (w 0x36c15b82e10202 0xf5435282d518be 0x1a7c02586a10d46 0xa6c04c81970d32)) (q (w 0x1a7c02582df006a 0xd404c81970d32 0x142c3ff404b8536 0x36e1d48c9b10de) (w 0x11946a9849315c2 0x14257848f08be 0x178c2cb8262822b 0x1f1a0aec8ff09ba)))) (q (q (q (w 0x140ae87d5022a 0x63c0178bc88327 0x90e002897717ee 0x80c569892b0b7d) (w 0xcc412184f30cfe 0x2ba405f8af5065e 0x454375875d0e4e 0x6c14d8099095e)) (q (w 0x140ae858f07da 0x354c3df41158326 0x9a08ac193022a 0x14d2013c15f0af2) (w 0x1f1c33e81938406 0xb843b542438eb6 0x1554101821903ba 0xade62485350922))) (q (q (w 0xae62c48c4910dd 0xadc24885891b41 0x90c1ea856b0572 0xade00d84c709e6) (w 0x19fc3ae81930fa9 0x131c01384f3056e 0x45420f85a90b56 0x5741f68099095e)) (q (w 0x16243d54115800a 0x16a20c9cbf31892 0x1e6c5f9819306e2 0x1e6c4c187aa8327) (w 0x30fc28e8234856f 0x107c56782b705be 0x1e740c98679004e 0x140ae81150ede))))) (q (q (q (q (w 0xb7c4c885ca822b 0x1ea421481af154a 0x6c04c879d119e 0x3e41b084448327) (w 0x343409b813b01ea 0xae611f824b0b1a 0x10a43e58d9b0fed 0x4540c9801b091e)) (q (w 0x1f4a16ac00507da 0x117c16a87bf1b36 0x6c16f82b90b96 0x141f681150326) (w 0x212451188448573 0x111216ac8430d82 0xb8607a80fd0172 0x1b3c3b188090fed))) (q (q (w 0x8341ea89e50ff2 0x9417081591132 0x63c27f84c516c6 0x264131801b01aa) (w 0x2c2170c00507da 0x78415d89770bee 0x2bc1168a8f0156 0x2f6c16a811901a2)) (q (w 0x64c5c3801b05c2 0x98c00283ed022a 0x4c46d884c8157 0x2ae15c80aa815f) (w 0x6ec5478119014d 0x145c380ab0086 0x63c40d82628087 0x46454740a78806)))) (q (q (q (w 0x140dd8c250c86 0x226416f8c708157 0x3442be897700f6 0x2ac0f180130232) (w 0x4540c98043014e 0xfb45c3801b095e 0x30fc3cb4043800a 0xc8c0f1807f0a42)) (q (w 0x210c1848849108e 0x2f3c44686650026 0x12b40028b870536 0x12bc0c7801b027e) (w 0x3fa03dc0050132 0x92c05c841f173e 0x3d407e8113055e 0x7a4012813d034e))) (q (q (w 0x1ec26289c917b6 0x141f6809904c6 0x206c012c043027e 0x63c055407b800a) (w 0x145c3802500f6 0x51c0898a8e804b 0x2bc12d407b96a6 0x8b409e80bf01aa)) (q (w 0x2d416e824d0432 0x4fc07b811313a2 0x29e333884680ff 0x82c5e78c2910c6) (w 0x57403d807f028e 0x2e1c021813f004a 0x12c00281d507da 0x4a012c0350132))))))) (q (q (q (q (q (q (w 0x56409e80d101aa 0x23fc26382428087 0x124c3e5841f0b56 0x19f41da88371056) (w 0x97c5788a3280f7 0x2d8c5a98177034e 0x9c3e5407f843a 0x1e6c6a9882b083e)) (q (w 0xbbc23140ab8f7e 0x2fc12f8d0b02ee 0x2ac110810112ee 0x57c03f87c7115a) (w 0x2643ad87bf0042 0x1c940128741043a 0x38401a800507da 0xd43cd87bf00f6))) (q (q (w 0x38401280210132 0x1cf40c486c280f7 0x180c3ae407f8eae 0x119c6c984d28157) (w 0x2c65208ba0815f 0x2bc35d86b90daa 0x1c2c03f841f0852 0x141f681a70156)) (q (w 0x1ec1ea8099006a 0x4fc07080250042 0x23fc412407f82b2 0x107c21382711256) (w 0xbec17c84910b32 0x2be257870b1196 0x1af435a86b9193a 0x1cf205cc1eb0042)))) (q (q (q (w 0x2e4233866309a6 0x8404c803507da 0x4fc03d80e1004a 0x1403f81e502b2) (w 0x1d0c289867e81ff 0x7940f580ff0eba 0x9404c815900fe 0x2f0203fc0e1000a)) (q (w 0x33542d387d5098e 0x1e740f585550ad6 0x215417a40ff8cfe 0x1c9c10e83d501fe) (w 0x1f4a08ac1eb0eba 0x140403282171886 0x15ac2aa415d8b92 0x8820aec79d02ba))) (q (q (w 0x215417d815d0542 0xaf40f5821d07aa 0x1d7408a82c30fb6 0x1d0c01a83ed0e4e) (w 0x384012802100f6 0x87407f8099000a 0x141f687430e4e 0x8403d83d5006a)) (q (w 0xbf207fc0e1004a 0x4c1da80bb164a 0x35ca08ac4af111a 0x5dc0c781150222) (w 0x1fc00281e90afa 0x35d208ac0ff03d6 0x19da0aec00500fe 0x43c0f48115031e))))) (q (q (q (q (w 0x456002815d0222 0xfb401083490171 0x3840128035000a 0x2640a380ff00f6) (w 0x5761da84928173 0x2234423842902a6 0x35cc08882130cee 0x7a42be8177031e)) (q (w 0x1410e80b9022a 0x38401280210132 0x124a05cc0ff00fe 0x16aa08ac0f710a6) (w 0x7c04c81150056 0xfb43378721076a 0x3fc0708035000a 0x7ac057402b8172))) (q (q (w 0x1cf41da87190dba 0x2be39b867102a6 0x19c40a98d710e79 0xd8c3a840b98e6e) (w 0x44405c845f08ca 0x7a42be818f0026 0x3fc015873b015e 0xd400283ed0042)) (q (w 0x1ec07080250132 0x1764009402b80fe 0x146410b40b99112 0x117c232875111c6) (w 0x40422c8007038a 0x15f405c80d5027a 0xfb404c8743015e 0x8403d83d5006a)))) (q (q (q (w 0x78403f80e1004a 0x7a057c0050056 0x377408e40ff9466 0x14407f80f9013a) (w 0xd41f6813d0202 0x140d380e1004a 0x34406a80b881ff 0xac0f080af01fe)) (q (w 0xda015c07f000a 0x320c096812f01f6 0x55a01bc04d016a 0xdc62c8643043a) (w 0x8403d83d5006a 0x2fc03f80e1004a 0xde06a813b01a2 0x1ae2057c41f15d1))) (q (q (w 0xf540558d93144a 0xea409540fb834e 0x1c9c429811501d2 0xdc0138a250e3e) (w 0x8404c80af01f6 0x9409c80bf00f6 0x5dc070803507da 0x1406880d50172)) (q (w 0x24fc6548750806f 0x2ba41b5841f0bea 0x1d0c42581bd0e92 0x34406a80370e7a) (w 0x1ec1ea8005017e 0xde07080250042 0xac07e88bf175d 0x1401385ab00fe)))))) (q (q (q (q (q (w 0x17ba05cc0e1006a 0x4c05680ab0852 0x3f45d780bb1982 0x12bc03f802b01f2) (w 0xf5401a80050132 0x384012802100f6 0x2e601b80b9034e 0xac0af802f01f9)) (q (w 0xd4002818f03ce 0x28cc42540fb81c2 0x47408acb2f01ff 0x3e40808051013a) (w 0x2760d3815f12ee 0x2b40a3870b0155 0x33045d780bb0026 0xac05c80f901fa))) (q (q (w 0xd400284af00fe 0x1ec07080250132 0x27401b80fb034e 0x141f6802501f6) (w 0x27601b80e1006a 0x43c519846908b1 0xf54080805101fe 0x164c31440ab834e)) (q (w 0x25dc03f813c815b 0x1ec01280210156 0xfb404e801f006e 0x1fe0708035000a) (w 0x57c0178d430a19 0x1fc0c781e70056 0x9401a8005006e 0xe4405d403781c2)))) (q (q (q (w 0x4c44688490cca 0x1ae203fc57d0222 0x30042338c0b110e 0x1b2204ec94108be) (w 0x1d743a187270c12 0x40403f809d0157 0x2e5412f407f92ee 0x11cc68540b98e42)) (q (w 0x9c08382ed0d72 0x11a455840bb815e 0x27405d874b0b26 0x185c055409d8042) (w 0x2e404e87430177 0xd9422f8454813b 0x1e40098057025e 0x2bc0138c8303c6))) (q (q (w 0x82c0af802107aa 0x27405a800503ca 0x1fc05f80d10276 0x5dc0f5802b0416) (w 0xfb425781e903ca 0x8403d8099006a 0xdc61080e1004a 0x2d4611402b800a)) (q (w 0x364c05540579b16 0xd743614079820e 0x23ac196407980f2 0xbca03dc4451422) (w 0x1e405d854b08ce 0x18e203cc01b07aa 0x1aba03fc7430a7e 0x1a8c44580c70856))))) (q (q (q (q (w 0x1fc05d80790e4a 0xb0453340798036 0x1d6c351888b0d8e 0x32740b5409d8e4a) (w 0x2741ea8d930d1e 0x27600d86310266 0x6c62f84dd0789 0x19c41da82ac8157)) (q (w 0x2ac04e873d0e86 0x27600d863100f2 0x151a057c63105ad 0x1d74393867f04e6) (w 0x2bc055842b08de 0x18c400d809d0096 0x168a04ec02b0132 0x14d417d82f90596))) (q (q (w 0x2e614488fe815f 0x31ca05dcc610f39 0x359c17d84c704de 0xcc0d040f98406) (w 0x3ee1fb867e8067 0x2e423780bb01f2 0x3f6019863118be 0x2fc09d8d0d0b99)) (q (w 0xac318822718ea 0x349c4a040ff8132 0x644080811b10ca 0x22ac09d811904da) (w 0x2e3a07fc0ff044e 0x19fc364874303ea 0x21b418380ff0e16 0x27407e80330c62)))) (q (q (q (w 0x39a07fc0990056 0x80c05782fb0662 0x1a9433f86c90faa 0x13cc37587bf0f3a) (w 0x3fc2c780b90e16 0xac31884af01fa 0x27604c809d0066 0x1ebc33d8d8d0f31)) (q (w 0x18c404e86c50f5a 0x299204ec0990056 0x2be33d879910da 0x19fc3ec827f1141) (w 0x124c69740ff8d4a 0x2ba43bb410789e6 0x137c134851f017e 0x151438382e90c7e))) (q (q (w 0x123c1d4845f03b6 0x41c05c80ff0926 0x253407e80330c62 0x27404c802b015e) (w 0x144407c8698813b 0x2ac05d80fb0856 0x19a2057c01b0c62 0x31c57440fb82ba)) (q (w 0x201c33e866f01fb 0x1c8207dc01b01f6 0x3ec3cd869f01fa 0x6c0158631015e) (w 0xfc2057c099013a 0x1a9400d8727018e 0x2ac07c846e81f7 0x1d743ce867f01f6)))))))) (q (q (q (q (q (w 0x2640158631015e 0x2544279409d813a 0x124c07d40ab8752 0x2ac20f80990c62) (w 0x2ae015809d0892 0x22544a880ef00f5 0x21b4083830680f7 0x26431880ab00f6)) (q (w 0xac04e8449083e 0x12b4315833a80f7 0xefc1dd84610796 0x276249848f076a) (w 0x27433c83a315e9 0x18c460684af0926 0x2774351409d9a5e 0x2462055c7250eb6))) (q (q (w 0x107c62f80af89ba 0x75410a80cf013a 0x27603d80990056 0x107c62f80af042d) (w 0x2be03d802b0132 0x1ebc3cc8d530f6d 0x264057802b0c62 0x6344fa80e6819f)) (q (w 0x1a9407d84c705f6 0x354c29a87bf0eba 0x124c3ea40ef8c62 0x3bc249879c81f3) (w 0x18c427980cf01f2 0x1ec0f580990056 0x33e057809d060e 0x6bc6218abf0bad)))) (q (q (q (w 0x17a451087a904fe 0x2643ab818d12aa 0x1c82077c02b0d3e 0x1a7c1ea80ef0e1e) (w 0x2bc015879b0f3a 0x3be04e8307019e 0x222c2c482730081 0x209c47f8cd5003e)) (q (w 0x5aa07cc2fb04de 0x3e434c8673076a 0x2ed207cc63101f6 0x2b1c0c688890bbe) (w 0x18c407780f90066 0x2bc0f580990056 0x1ec04e8307019e 0x214442e85d280f7))) (q (q (w 0x840c682270bd2 0xc1c03d87730036 0x28045ed407b813a 0x22245da82d101ba) (w 0x276219818d1246 0x2be33686431849 0x100c067c1e30025 0x31c40578263046a)) (q (w 0x82c2578b8705be 0x2e9434b40af80f6 0x98c65e843b02ee 0x37600d8c5f01d2) (w 0x3be09f815b00f1 0x4a203cc24f00f1 0x238c31689450062 0x63c610840309ee))))) (q (q (q (w 0x209c0f180dd0026 0x82c03c810f0222 0x12bc04c802b00f6 0x190c27b8c208063) (w 0x22241aa862c81bb 0x172406e8b6903c2 0xc411a85891606 0x1e41748111021e)) (q (w 0x26405780ef027a 0xc603d820b0056 0x78402f894f0989 0x82c66f83b90a4a) (w 0x1fe329807e815f 0x1c6c39a80f71489 0x190c61081a71466 0x9cc5d240dd8132))) (q (q (w 0x5dc0c7884d124a 0x374057806916c2 0x44c088810f00fe 0x2640ad813d0202) (w 0x82c0f5801b0056 0x1b22034c03100f6 0xbcc3ae87db1106 0xc4034824f1132)) (q (w 0xac04c81eb0416 0xbcc32b403180f6 0x8d406740699132 0x234c03482df18e2) (w 0x69c12780791122 0x6983ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1425561),(5,707149264204210315),(7,9298280538107340922913),(10,83567246057496),(12,30790016745479),(13,1491030),(15,119309226369078),(16,1523798),(17,436899197540229197),(18,127006143307800),(19,1121515066820337809),(20,16980123835),(21,15503401075),(22,17115838926879030924528188660329398278),(24,8523215514504518615155),(25,127006479409216),(26,127006009090072),(27,127005069877363),(29,4665206776114060220146751226658822),(30,12550856861),(32,76167934882819243250024472),(33,873784649708675210),(35,136904970133618),(36,9187564044875917172910),(37,1040434328461271064),(39,124258908258418),(41,129207784136843),(43,413520335947072874593417035914),(44,134698496884850),(46,1098999817731268722),(48,129205167055005),(50,486447589735653418),(52,39880734546854750800840144339715645542),(56,1121528813869989969),(57,76472675203001115532853273),(60,72542633564371651669459059),(61,15503327347),(62,1139547611030438081),(63,1080969476168679482),(64,9297996735461225529376),(65,6493974573458757091462),(66,1139532211961094177),(67,14832787611),(69,8855256894083166822423),(70,117269494288334069109948482),(73,12953542809),(75,76469022639588679740751904),(76,15503728755),(78,127005875363955),(79,102814874525843),(81,124257364795506),(82,1058472916428152946),(83,58034195383254618657792033),(84,116010826260627),(85,7084369463006043258928),(86,864793393506222138),(87,41875448805478317128609083554088026257),(88,616559428347298349991078617143),(89,29319808833944370431606807),(91,1135035756072149085),(92,1121528813870317751),(93,10201276494),(94,921064870356467515861796085779),(96,139101174235289),(105,12282175635),(108,100617059246215),(109,623997041889021602946918129745),(115,4243161012352741482521),(116,131953609867318),(117,704545),(120,139104932528217),(121,122407096840672632358789126),(123,12214255649),(126,4243161012903638130713),(129,1139542662825123954),(130,16980476089),(134,116004383023126),(138,30908242689307182247220985696860061722),(139,123314603015258981840576578),(143,9187564043224904753297),(144,8892366571509602459782),(145,75263601827451043970506784),(146,41210834812539131133794053560097357938),(147,76171477301775316633043058),(149,4888575756175754622763221222834321),(154,1053944579198673051),(160,76171181910632320853614650),(163,105563586428961),(166,1139547609016713330),(170,69517846831832392396324943),(171,69823804402924402805981206),(177,819740901806399542),(179,12953297049),(180,1581239),(183,128648968003619),(186,1819509227992186914),(189,6604452351175952130135),(192,1058472917770231922),(194,10846928735012546469894),(195,10847144907794660253702),(196,409863304178384925),(197,58035154640940006470066199),(202,1035927981598785670),(203,105563317084184),(205,977343248056573984),(207,891353100192596835057327996998),(210,277330306792439746886575341625),(212,29319808833941624739938374),(213,95662746558487),(215,76171476765780980680736824),(217,65288156192370657376477319),(219,163425616307353245215308726278),(223,4464621029226292109353),(224,115456573587507),(228,4464575989931483717654),(231,139102986444957),(232,15168151666),(233,436899197003243549),(235,83016886444070),(237,9298275989429750079520),(238,864776896872423488),(239,9334759629665683824691),(241,136355549569126),(247,1085484072456175761),(248,292759817054060569),(249,16617195864489124568339110882378334214),(252,9298275989428407902297),(253,1139542662825082994),(254,76171181937670408070619168),(255,100616052621465),(256,6899906522572792053874),(258,1085473625417834649),(259,12282388594),(262,85771571396698),(263,12550824050),(269,1139544862318485597),(272,52894747652043394653626394),(273,16712114290),(274,139102986444914),(276,8633778840820672847931),(277,16980549746),(279,134155586650226),(280,134155586912370),(281,102816619585650),(282,1139547611030438076),(283,134154512908402),(295,105563586494497),(296,1080947479962918993),(299,129208120270962),(304,76171476738744539442241561),(305,15705333875),(306,139104933027954),(315,58639802121807689665306758),(317,12281446447),(318,8117414171977224265882),(320,91819354816567),(321,9335174007568431808669),(322,842273745968218226),(325,1010189298781438891347935494169),(326,37783396492986990254022711),(334,1135043457754267763),(335,117112149532786),(345,1085497817961980074),(347,1134960438317531168),(354,9335174031757284933784),(355,1035911484024758359),(356,1139531664353321110),(358,15704358979),(359,1135009371148263485),(361,923349534779777160),(362,76171476878383618835800096),(364,33853797224871843596697634),(365,134704335839346),(371,106113610752145),(373,15436898419),(374,864776894657552411),(376,136903292018802),(383,129208120131698),(385,1058473471284658290),(386,9187564043223495475352),(387,1425454),(396,101167351881842),(399,14794739153262386675778),(409,134155586928754),(412,1035933477881298977),(414,98531217821736868208263240),(415,136903694671986),(416,13423403142),(419,124259378307186),(424,136905574072434),(425,17614299415394551720453234350447181890),(426,127008761258150),(428,436896997308817433),(429,124257230536818),(441,1139547610090455154),(442,4169401057656271274009),(443,13691871370),(445,58830449418317),(446,51132592922694),(447,8855139800491848597592),(450,1058473471284781170),(451,76469022621574281231269920),(453,1040434330609311919),(454,1017916332539568242),(455,129207784546474),(457,1058473471284674674),(458,846779546565165170),(459,6493974575657780330632),(461,16443097184),(462,138550948626528),(470,105563317551137),(472,547231159739103878495264227476),(475,508966136822898705),(478,1099007517198622834),(480,1139547610761625714),(482,127553550098519),(483,139103388975218),(484,1139547610493157490),(489,136903292051570),(493,9298275989426595807264),(494,1053968764360048690),(495,9187564028380759654553),(496,102158438020457321854566470),(497,15168323698),(498,1139547609687883890),(499,14228807826),(500,1053968764360220768),(503,13724936103721805086776),(509,139104932790455),(510,7859263322892843270280),(512,9002443503568106971187),(514,8892375600152152965314),(516,4243215057748434214934),(517,1139547609419415666),(518,7084067686642341847062),(519,76171182126824891492335663),(539,4888642616121694441512422539124907),(542,9298023783449416671265),(549,544997684231733304),(551,136904365760626),(552,2687559700233442255788515302194814326366470289),(555,1134990677303369817),(561,6457108086562432180279),(565,563012631691485213),(567,131951596798041),(568,1121523866068074647),(569,9150404801458388541468),(570,76170960531665395644809264),(571,2515266406971510306941989988876316),(574,124256760512626),(575,72539681625894416395108392),(577,1139547610694869106),(581,6899911046513921441906),(588,8486020237897226706966),(589,194621209362531),(590,194621209395299),(591,846779546564911218),(592,8375664079363223412871),(593,103366643630194),(594,1121528813870317682),(597,1597554),(598,942181),(600,136903359094898),(602,8486020237347470893078),(606,16376160370),(609,1139547610493419634),(612,136903694753906),(616,132498466873425),(619,16617195862012337906097615702759587863),(620,864776898751496253),(621,57181517643814),(627,9298276038364058402992),(632,517973337956999210),(633,16107307089),(641,1116998270368808993),(642,106663165255814),(644,1062978719843836079),(646,837757502091370631),(647,15168135282),(648,1080947480969617497),(650,8597223194669492920470),(651,9298244509318241591471),(655,9335137989766931824828),(658,1135039063265132748),(659,136904768495730),(661,128653061865561),(662,36574175444400737622622240),(663,1085473625619161241),(665,846779546565034098),(667,14094409842),(669,1085497816351367338),(670,134155587002482),(671,837753100084912186),(676,139102986150002),(679,16711958642),(681,100615582826610),(683,8633923006042635354226),(684,98410049232934),(685,9187518986886189301898),(686,63779392569394),(687,9335043412525758087282),(688,76473745564581683512410226),(689,106115422830706),(690,1139547609688113266),(691,72842245180744792216436761),(692,1121530462802215026),(695,1349351631017102486082775200851253393971666978),(697,8892123343588780810296),(698,517962341028200470),(699,1675407238955417684),(701,139104060145778),(702,10537345171),(703,136903694426226),(704,136904768413846),(707,990878239617589387),(713,864793393505976353),(714,12685074582),(716,9150287675433960472608),(720,84122707042331),(728,8523413684425008275478),(731,1116978477548585019),(734,9150404799261445906470),(737,2028404386284037923462673126735878),(738,614076294640189577251183665216),(739,1080992561818869856),(743,1058472368484507787),(744,14351864145614343323654),(749,15089733908562725388294),(750,1842027226129039394),(752,3186959),(755,35737886318624),(757,3350807),(760,8486020236247892090902),(761,548886),(762,136351924822074),(764,9298280541963685781680),(765,138546787590233),(766,3187043),(767,5755816546593749295146),(768,3186983),(770,3350823),(771,563013731606028348),(773,136355548889177),(774,4868228962204415992236646360350785),(775,1751962931102638098),(776,1135043453593067613),(777,4243233078744281964594),(778,83569393803297),(779,85768349900827),(780,1116978477548396571),(781,15705358563),(782,2028448957264014187361744988487686),(783,3187015),(784,14647165200672710262850),(785,20771215883096574528309364107185029154),(786,72544183072812711155384374),(787,15052993570294320398402),(790,1139532215182966941),(791,3948044634570407501871),(794,3187027),(796,1080966171056357408),(798,594269254011623487355037900822),(799,16980345017),(800,14942313105852063088706),(801,124804368777350),(802,80273610948643),(803,80273610948709),(805,7748434218219788238904),(806,56825306493165181198278796),(808,9297843613625127403552),(810,55616491349509745386061958),(811,1135039063196958762),(812,74962256289195867029110840),(813,1035908187906162790),(821,1117024657037000736),(832,74960485203600910018412576),(835,9335137998012799221935),(841,4464621029226963460152),(881,1053922586415644778),(882,7718191139),(883,486447590205513807),(893,117269494144201286700302370),(896,1116998270905647194),(897,6789226060327208894534),(898,138544975421518),(899,16980345011),(900,126456722677824),(901,702640713217277984),(902,7545932871587363591546438876299346),(903,436896998114123801),(904,522480784801194034),(905,134705946517679),(927,4243233078744281899050),(930,977397131307974850),(959,122408203798455938494070850),(965,5111682249120320147912387436486688),(975,1080969470195408960),(1027,436897547668365329),(1029,508960089509019718),(1030,1117024657036886086),(1032,1117019159009239136),(1035,17115838850115866569862451978368598026),(1037,129205167055014),(1038,69519949927279535533473871),(1039,1139543212648317132),(1041,508942495779250208),(1042,1080949679992873053),(1043,1116998272919207993),(1045,544988887064903712),(1046,7969682573058819367047),(1049,105562780581921),(1050,562985691509096496),(1051,864770299802632225),(1052,109962371203209),(1055,1053921484755968033),(1056,80273610948694),(1057,80273610948698),(1060,80273610948704),(1061,837749804301860922),(1062,819735405792378934),(1065,136351656386614),(1066,1116998272918749241),(1067,1121496924475826326),(1068,14315123807345938333762),(1071,8486367013419199496214),(1077,864774697849143329),(1082,1053947876122378273),(1083,1121515067424571552),(1084,2028466290842674116885172300431366),(1085,1044962120432017583),(1088,72845455022299458979495961),(1092,15503745190),(1093,864774697379110967),(1094,80273610948686),(1096,102816149790859),(1097,1117025214578606256),(1099,139101174431901),(1100,16912711773),(1105,11745411121),(1107,132502963200105),(1109,12550873242),(1110,131947905630289),(1111,1085494517279613073),(1113,544998782736703544),(1117,9039422560108445917239),(1123,702628066148712473),(1124,463924642386993199),(1125,544971292731113504),(1127,1116998272918601785),(1128,864776896872398881),(1130,139102985822269),(1131,508942496047759407),(1132,1139544862318485724),(1134,517967838720778295),(1135,139102986403957),(1136,105563585888289),(1137,16980476124),(1139,8855301932277457191000),(1142,544971293066715168),(1143,1135039063197065312),(1144,76473450479729091858415686),(1148,770174366729855055),(1151,1121528813870317752),(1155,648571678695759951),(1157,7084252354570109820987),(1161,9150670557827942711496),(1162,9298023757610289201184),(1163,1085473625686270105),(1164,16712007896),(1165,4612231017210057261081),(1166,1139543212648317149),(1168,11812552857),(1170,684627416971264024),(1177,66496823744058005491163275),(1180,1012659133566734209357168435218),(1182,563016481593032760),(1183,563003285842837578),(1184,517964540790104090),(1185,2028466291749516060052333485178886),(1189,100063276326966),(1192,1121528813870252208),(1193,869298094524833945),(1194,1121528813870047398),(1198,481939042305957930),(1200,4612231007314721300560),(1206,544992186337779753),(1207,544997684231815238),(1208,508963939007717424),(1209,544988887064920134),(1211,84672664223889),(1213,544988887400505424),(1214,463919145969901590),(1215,1035929081647349934),(1217,563003285842886688),(1222,436899747295928345),(1224,121502545149984),(1229,1121530462130856089),(1234,4464621029227030569039),(1235,463919145969926223),(1238,129205167079563),(1239,8670987639222433071242),(1240,139104932823256),(1251,508960090381549647),(1252,127008760971415),(1253,3948067152569081397327),(1257,5906292803),(1258,292766415130460189),(1259,4169428084752130891850),(1260,7084346957653296545808),(1261,1121528814205984976),(1262,436884901674221593),(1263,1040455772025577647),(1264,1085473625417687185),(1265,9002812801486598889555),(1266,481935743771099215),(1271,1085494517279621265),(1276,123617277192009961460531234),(1277,69517477811373728655401039),(1278,517963990765748250),(1279,16617114724944771795730637837180223498),(1280,124806851911818),(1281,139104932954328),(1283,130307362480202),(1285,9187564046524177907889),(1288,136905372786883),(1290,7084369463005371957271),(1292,75264635322574957228515506),(1294,1134992874514612256),(1298,517946396431925270),(1301,544999332492271641),(1302,16617195862012337906097615151594356742),(1306,4243192539750297198647),(1308,4243215057748501389391),(1309,127558852821192),(1315,468430992672743503),(1317,139104396075228),(1323,14351864154961266040838),(1328,1085495067505336465),(1329,401447),(1334,14905419598461042745378),(1335,7674638256168789745799),(1337,132504104468625),(1339,16712007869),(1341,463924643528040486),(1342,98414009008210),(1343,8670811983985437507616),(1344,48384350740487),(1345,14351864145614947368966),(1351,12550750362),(1352,481939041164943371),(1356,114905475383328),(1359,213862662848611),(1364,76472675203001665288863776),(1373,1139544862318362829),(1374,12282282134),(1377,136905572950073),(1383,1121515617918664857),(1385,292764215100571665),(1386,544988887400439881),(1389,136905574121655),(1390,139104932921527),(1391,139104597278907),(1392,139104932823227),(1396,517963990832963606),(1397,136905573990583),(1399,10738647067),(1402,517963990832963654),(1403,136128068501605072126751667837006543773702),(1409,139104932823228),(1425,414381199000559645),(1429,76171476923422911161360416),(1432,1116992773347090489),(1433,1058448728716075162),(1434,3800470679781707800623),(1435,11812593707),(1438,14315123796898765725730),(1444,563016481593114706),(1449,132502896590993),(1454,14564352146),(1456,1053944579131490442),(1457,132502896558225),(1458,14564352151),(1460,129207784259722),(1461,100617059221639),(1473,1053944579131490459),(1475,12550791307),(1488,4280162589091381600311),(1490,517946396499173414),(1491,4169256924873861890073),(1496,100065759912075),(1501,84122774093914),(1510,562985691509047338),(1511,102815075868819),(1514,1135039612953886896),(1526,14832787602),(1528,12550856857),(1531,85221144526906),(1538,1139543212648366256),(1540,481935193277063238),(1546,2028466291749516073564784185065478),(1551,106115422748829),(1554,1058470169796796554),(1555,1058470170803527855),(1556,127005405601927),(1560,1121530463741853880),(1562,544997684567400496),(1566,1121528814205984944),(1569,1139544862318485692),(1571,481935743771074586),(1572,563003285842821152),(1573,1121530462466408600),(1578,517972787932479526),(1583,16644243545),(1590,129204428857483),(1592,12617998483),(1605,129758144512204),(1606,14564303000),(1610,517972787999858726),(1618,468430991934480422),(1619,12349530259),(1622,14027415690),(1630,1117024664487215270),(1632,792729752423284875),(1642,1121530463808970936),(1645,7158165463547801387146),(1647,1135039063265132714),(1649,63228361768982),(1658,7121289990348647784615),(1669,517946396499173398),(1670,139100771729562),(1672,139104932995265),(1675,7181434955),(1680,468430990793433135),(1681,544988887400054809),(1685,1053944579198673031),(1688,508942496047685664),(1690,100617260572822),(1692,134703195054263),(1693,87971266240647),(1694,4612203968122623287338),(1695,623985859804967667872587481233),(1701,544988886527975456),(1705,508960090113040416),(1713,797205857883873336),(1727,16711688349),(1728,1116976276981907488),(1733,6973621448971180490896),(1739,436899196936232992),(1742,102816619372694),(1744,1134986277444886544),(1757,8121000024),(1774,7969822190145430036630),(1791,3837386685927263756335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x404089810f0229 0x69c0ad813d1982 0x2e9405640cf83ca 0x246206ecc5f104e) (w 0x10dc291863f080a 0x254461e830509ba 0x3be45781e5023e 0x317c06e81630159)) (q (w 0x30a406781e702ee 0x264015807b0062 0x37650880ee815b 0xaf417b85c50ed5) (w 0x93c1168c711a1a 0x3f442140ef904e 0x4dc2de80ef109a 0x2b40258891072e))) (q (q (w 0x22bc01c80dd18be 0x79c0bb80cf00d2 0x26425780311852 0xc603d801b0056) (w 0xe5c03183271071 0xe661481e70106 0x6ec031c2631391 0x82c03c8a8f03c2)) (q (w 0x4e403d80990072 0xac0188bb10276 0x18603080628073 0x1e6c4358d530f8d) (w 0x6c20f8ce315d2 0x209c68580e880c7 0x342a034c07f18be 0x3a203cca351116)))) (q (q (q (w 0x1e4056c6950856 0x1c9c69e87da80f3 0x1a450180790eba 0x6c24a84f700c6) (w 0xa0a03cc07f034e 0x2bc1aa80cf85d2 0x1840e28079197a 0x2fc04c888903d2)) (q (w 0xac0188bb10272 0x18603d820b0072 0x1384031c0631231 0xba42c485cb0c5a) (w 0x18e25d806281bb 0x131c31e8a2508e9 0x37403180af08e2 0x5dc10581eb017e))) (q (q (w 0x1a40c780df0022 0x1840f08a8f00fe 0x2fc03d80990416 0xac018813b0272) (w 0x170412640618072 0x149427c82e90262 0x26c09d80bf00f2 0x20c02f83770142)) (q (w 0x37c01c809f038a 0x1840f281391852 0xa640188bb100f6 0x1142031c0990056) (w 0x1a60f381e5115e 0x11c417484e10505 0x1a403c80630a4a 0x4402f809f038a))))) (q (q (q (q (w 0x30a40f280df0106 0x4e45d8803900c2 0xac04c8031017e 0x2b4393401180f6) (w 0x22c0cd81fc8063 0xb142d4818b0356 0x2e8424a856b02ae 0x9bc44583d5146a)) (q (w 0x6c018821d060e 0x264015801100fe 0x2854411808a8073 0x22a02fc25b0316) (w 0x55c0c58a151a62 0xf5451a82bd092a 0x87402f888b0072 0x44018830700fe))) (q (q (w 0xe6015801b0132 0x17e1ea870f0eb9 0x1d6a030c88b04e6 0x117c13e405f80be) (w 0x4fc12782bd0202 0x2e9c46b89fd08aa 0x10bc212846f10f2 0x5c41ea8ae90176)) (q (w 0x9740bf825b043e 0x18e00d8031018e 0x1efc43583750f8d 0x18402f80630f36) (w 0x12b401880390096 0x44183801b0056 0x1c42ba40118132 0x21ac055842b03d6)))) (q (q (q (w 0x2ba2018c01b0f7e 0x31c018801b078a 0x3352018c4dd0036 0x9435186971176) (w 0x6c0158031006a 0x2462018c0110132 0x4426e8031003e 0x7e4c880728023)) (q (w 0x1c6c07b87270e66 0x1c042a6870e8063 0x317c574825b0f7e 0x15ba018c031018e) (w 0x1a5434b86b1070e 0x1a7c35186910d4e 0x6c01281970d32 0x4414e882718be))) (q (q (w 0xa74018802b0132 0x6c0088c5f104e 0x7a008c02b0132 0x7e3ce87a902a2) (w 0x7ac3c989ef0a3d 0xbdc17d8073057a 0x236413184be804b 0x16742cf856b098e)) (q (w 0xc601281510fb2 0x1bac3ec88b31459 0x117c042848f08aa 0x314061832f0062) (w 0xc61ea8ae915ea 0x21ac4c6845f0049 0x19aa012c0310f7e 0x23542ce403180e6)))))) (q (q (q (q (q (w 0x5443ea87d911ae 0x208c3ea40318062 0xc422f8085091e 0x124a012c01f004a) (w 0x1f6457a81510746 0x7c012827f0f96 0x1f62012cc5f095a 0x2a643c540318c22)) (q (w 0x246c3ed81511046 0xc44c6403984fe 0x317c01280390fb2 0x354c2b387b6804b) (w 0x1ebc07587990f76 0x1ef2012cc5f004a 0x123c4c1845f15c2 0x942018c02101d6))) (q (q (w 0x1c3201cc41f0172 0x312419e844d06d6 0x17f430f80390922 0x10d418f88590cba) (w 0x12bc6cb80310872 0x1ebc3d887710b1e 0x943d6879901d6 0xac03d80110066)) (q (w 0xe6c56d40318132 0x92c69f8a1c80bf 0x335409c813b080e 0x2b742c08a7711fe) (w 0x17c21581510512 0x940ea821109ba 0xac03d80110066 0xc1202fc0310132)))) (q (q (q (w 0xe6c2d440618512 0x22b2031c41f0856 0x338c206849315d2 0x103c44c837e80d3) (w 0xcac2ad85250b0e 0x16a41628447064a 0x138411f823d1896 0x16041348595098e)) (q (w 0x329c0318069017e 0xc402f806103aa 0x1ec01980250512 0x1c600880990056) (w 0x1a405f85150b01 0x184144807100c6 0x754012803100be 0x44019807b0056))) (q (q (w 0x27400840258132 0x1acc05f82c88063 0x123c4c18ae908be 0xe4078865080bf) (w 0x1a8c350805f18be 0x9401a81970d4a 0x440158099060e 0x242c3b540118062)) (q (w 0x10a42964025859e 0x594499403184ea 0xe62fd8804806b 0x9601282cf0e6d) (w 0x25404682a30c1d 0x13d422e845504be 0x1862db874e80bf 0x5a468885f90331))))) (q (q (q (q (w 0x79c140813c80c7 0x23bc27740698e4e 0x53203cc49500e3 0x96c10c8419079a) (w 0x1a94137807b818e 0xf041cc8acf0ac2 0x6c3bd82df07ca 0x1c9a03fc41f0e4e)) (q (w 0x1ebc352807b0512 0x1694137841f159e 0xe64132877b0792 0x8a2041c3e50782) (w 0x1dec04184e10c5a 0xf9422f87430f7e 0xe7c065841a8107 0xebc22c845b182a))) (q (q (w 0xc445a4408b8912 0x6c439c8563061e 0xc4418684f5034e 0x31c21884188137) (w 0x26c37f852f0d36 0xc3c01487710f2a 0x137428b80488137 0x13ac04d87911a22)) (q (w 0xc1c0d884f48093 0x26e39c8311061a 0xc441868b3709e9 0x12404d8209013b) (w 0x232c4ed87908093 0xb341d480750a02 0x13ac186830b074e 0x82c33a80490ea6)))) (q (q (q (w 0x1a6a04dc09d03d6 0x764002877913ba 0x1d4c188830d09ea 0x1db4024809b060e) (w 0x26e16188ec8093 0x276187831111b9 0xc2c2a789730f21 0x95c3b88779061e)) (q (w 0x12600880490f0a 0x1de4214857f0f21 0xc2c1878417083e 0x1dc42f980c70d36) (w 0x1de2050c09d013f 0x1d4c33a82fb02a6 0x15140f582090416 0x1ce40dd85090566))) (q (q (w 0x12404f82eb0142 0x6ec29d85088143 0x27c175809d0e72 0x1bfa04ec0a10092) (w 0xc44185809d1192 0x17ca04ec0490f02 0xc4418584b904aa 0x27604e80490f02)) (q (w 0x12cc1d384d109dd 0x1e04188830d0616 0x1db404e87850092 0xc3449f87788093) (w 0x202c3bc409d861e 0xc3c1858972813f 0xc2c04f876c8143 0x1260248789061a))))))) (q (q (q (q (q (q (w 0x107c215899b0d35 0x9940f980490e3a 0xc7418580a10f22 0xc00086e10efa) (w 0xcca000c7750636 0x43b84003868e 0x2743ba40018ef2 0x7fa000c0010f2a)) (q (w 0x274c3b8409d82b2 0x35c53e8856813f 0x10a421587910d36 0x1c741878311013e) (w 0x1de400087710092 0x12611f88568003 0x49204fc8a305f5 0x95c1f1847d0962))) (q (q (w 0x13432640a18956 0x15ac561405180a2 0x2ae2aa825b15d2 0x150a056c2dd0945) (w 0xb642cf40af83de 0x37662f898c8173 0x37e22f86151b01 0x360462f826101d5)) (q (w 0x37c3b481690e66 0x1aca06fc45f0d62 0x3be13086a3051a 0x374071893d0ed5) (w 0x3dc0b48197081a 0x21407580df01de 0x21622f8c5f091e 0x138c5ae829f0659)))) (q (q (q (w 0x90453b85370b52 0x3c32b40dd8446 0x122c4d6861a81bf 0x38e18c80a30466) (w 0xa2c0f881ed0bb9 0x3be000815113ba 0x22b2078c14313a9 0x3e6247849308ce)) (q (w 0x1cbc3fe809b0e95 0x174204dc7ff0eca 0x2cf4000806d00d6 0x4451c87ea80db) (w 0xd6207dc7a50f8e 0x21c31f40fd866a 0x8ac1038269046e 0x3fe48e8a4a810f))) (q (q (w 0x11740558a570119 0x1cac3ee86ed0fde 0x30244e58337082a 0x10a44f2836b090a) (w 0x2ae00083d5084e 0x30943a382950161 0x1aa43f487ef0b9e 0x2c600d801105d6)) (q (w 0x12b40d486e510f1 0xcd420e80c90196 0x109c214841f0162 0x2ac1ea84210856) (w 0x332058c01b0022 0x17ac38880670122 0x9c313856b0cde 0x107414a8d970b52))))) (q (q (q (q (w 0x214c34a872b066a 0x44058872901ee 0x10ac213841f07aa 0x19e000801b0842) (w 0x5b400e8af70309 0x12cc25c819f099a 0x1814324864f093a 0xdac19a86270c82)) (q (w 0x12ca058c00106ce 0x6a405884a9094e 0x10842138429083a 0x19c00d81d5066a) (w 0x33626389188163 0xcd4083c4950966 0x8fc02741158036 0xf8a08ac11506a2))) (q (q (w 0x205a08ec4af0c36 0x97c15f810b033a 0x69c15282ab04b6 0x13c5b485f50432) (w 0x179a08fc0010a1e 0xb44058d97034a 0x12cc25c818310f2 0x4742e7811f092a)) (q (w 0x1ccc3b487e50dea 0xf341eb8413022a 0x107c25783350162 0x6c21084270852) (w 0x181a016c00100ce 0x1662b580590586 0x8bc19981250709 0x143c2fa818100b2)))) (q (q (q (w 0x6c214879304ae 0x17c569818680b3 0x180401f849b00de 0xcdc20a85fd0bc2) (w 0x6a422e8487011a 0xdac3f2842713ca 0x17e00084290fee 0x19245a9849b11f1)) (q (w 0xeac1da86410d16 0x17c2088c09101a 0x1f9402c87f706d6 0x75439987ef0ed2) (w 0x6c21084270852 0x166000802d00ce 0x9c4a1826f0031 0x116c2798511007e))) (q (q (w 0xe9c1d58485094a 0x104c213841f1016 0x1fca00cc01b0822 0x18b202fc3b3094a) (w 0x1be261856509c2 0x12440e9800f0d9e 0xdac226878700be 0x1f8400c86248163)) (q (w 0x5bc058880b094a 0x2c600d8411083e 0x12142b2857f0ca1 0x107c4f2845f090e) (w 0x117c2b280b6822b 0x1244037800e823b 0x17c0e986cf023a 0x107c05881150f0e)))))) (q (q (q (q (q (w 0x6408a405f8036 0x1d8c36f871b06d6 0x16400d805f0ebe 0x15fc354401980ce) (w 0x10ac20f801900bf 0x19c02c802d0036 0x64023805e8033 0x10ac033802d00b2)) (q (w 0x153a00cc01b083e 0x11c3e88335020e 0x88c2b4402d8036 0x8d403c40598c36) (w 0x16a411c8241045e 0x1643e98223094a 0xb601687d306d6 0x302422e85a109e5))) (q (q (w 0x97405f84150826 0xdac62f8cbd02ee 0x8642b5822e80b3 0x5dc26382590b36) (w 0x17e4578b631476 0x302403a807705f5 0xcbc20a85b080cf 0x16402f867f00ce)) (q (w 0x6da02cc7d30fb2 0x117404a80450546 0xcdc20a841104b6 0x14a41f740458002) (w 0x2d4c32f860b0b8e 0x19c1bd867f0efe 0x69c0e580451812 0x1f3c0ea84ef12ba)))) (q (q (q (w 0x43e9836b0fb2 0x7ac61a860a808b 0x13b402fc1e516a6 0x141c2ee406f834e) (w 0x188431983c3037e 0x1bc03283830c4e 0xcd44e580670cfe 0x11424a80590fa2)) (q (w 0x10b43e786eb0fa6 0x11600087d90846 0x322c32483790efd 0x42758495093a) (w 0xf1c2be839c80b3 0xccc017823f1092 0x322c02a832b05a6 0x57c28784f909f6))) (q (q (w 0x1f444b787d880ab 0x5dc5b1860a80cf 0x1f4419a84b912de 0x1f3c02c805504ae) (w 0x15662f87d90036 0x95c27b805f0fa1 0xe202cc5010fb2 0xb6c5f68bcd0b96)) (q (w 0x11f41f182190476 0x317c0c486c90afa 0x156423e405f8bea 0x2da40f4800d02ee) (w 0x164287805f034e 0x6c393804500aa 0x207c41a85fa80ab 0xe3c0f2860b03d6))))) (q (q (q (q (w 0x1f6402f81a7076e 0x143c2fa80550cfe 0x140400d8727008a 0x13ec0d3805e80b3) (w 0x1c9c022850f00b2 0x41401c40598036 0x3540f58ddd106a 0x182c26380130a82)) (q (w 0x25bc25981590afa 0x6ec2fa81890d92 0x1dec3ae841f034e 0x182a02fcc5f0fb2) (w 0xddc19380671226 0x17c27e4067995a 0x17e3e8833500ce 0x16e42dd837d0c45))) (q (q (w 0x4259896d0b22 0x182c1018c3480cf 0x140403380390a32 0x173c3e8833500be) (w 0x19fc02c849504ae 0x10b4211804500aa 0x107c01687d910aa 0x1c9c3e786eb0eba)) (q (w 0x187201cc01b0032 0x115422e803f06fa 0xf54216842310f2 0x2a0c31d403f8002) (w 0x443c843f08ba 0x174437d8742808b 0x298c1b6881b05ea 0xfa40bb825502fa)))) (q (q (q (w 0xd2c25984b7074e 0x3243e786eb069e 0x1f4419a841d0196 0x1d0a02ac00107aa) (w 0x4043e982191666 0x25044f287111742 0x15402283f307ea 0x31c06480cb007e)) (q (w 0x443e88335083a 0x1bac3e7803907aa 0x6c00c87270eba 0xcd40668d208033) (w 0xe600d87270fa2 0xaf44fc83c10fb5 0x5e408b850105ea 0x7dc12e85350a62))) (q (q (w 0x246426384dd0faa 0x31c21280390022 0x1bac3e786a504e6 0xc1c20f87270eba) (w 0x640028c5f0036 0x7dc4b840398002 0x13746ff82c6807f 0x317c263803f0a22)) (q (w 0x246400d842b0d2a 0x317c01c842b0d32 0x107c00c8307000a 0x2e1c61240198036) (w 0x125c39e87a30073 0x1e842ae8551043a 0x1c841ea801105d6 0x15fc3d4403f8036)))))))) (q (q (q (q (q (q (q (w 0x1ea414a80ba80ab 0x16600d879d0852 0x1642d4856b007d 0x1421487a900aa) (w 0x107c00c80bb0f3a 0xd4c24840198036 0x19f425983b5092e 0x16ac01384c7106e)) (q (w 0x6c19a87bf0f82 0x43cd80110f86 0x1f2c351857f052a 0x10a4213842b0842) (w 0x107c00d80190f7e 0x5cc53d86ec8033 0x107c19f402782da 0x1eca02acc5f007f))) (q (q (w 0x7ac4904059858e 0xa9c0d3825305ea 0x2a0c046405f8552 0xf544f287dd0dda) (w 0xcc41b58a8113fa 0x1ecc3f487c315ea 0x10540d440678002 0x27f41ea808f00ce)) (q (w 0x1f0c3d987d106d6 0x27402c40678fd2 0x1b3403385f10156 0x27f408087d108ce) (w 0xdac3d983d513ca 0x19e3f487a10f86 0x1436685cf0085 0x1154354810108ce)))) (q (q (q (w 0x1e0c033870f13fa 0x1f0c3d983d50e56 0x109c210803a8087 0x107420b80cb0192) (w 0xf543958043074a 0x1f4401dc7c30f66 0x1be00089fe8087 0x11da03bc0010bb5)) (q (w 0x418f40798002 0x23e0008640811b 0x189a04ac00110b1 0x42e8409d8002) (w 0x2c600089388157 0x3ca05dc0010b85 0x46c13b40018002 0x16740e0825a8193))) (q (q (w 0xce0b48032819b 0x11a03ecd1100f9 0x1c06440f38022 0x2ae05580948193) (w 0xbc414480a916b9 0x6344aa40a9867e 0x107c50581e4820b 0x6f43d58a3909f6)) (q (w 0x41417587f10f9a 0x1ef46538cdb0152 0xbda082c2890f2e 0x7e44c64107857a) (w 0x44c44c82870d66 0x1d4414281690ed6 0x41e0838556822b 0x5a43b5818d013d))))) (q (q (q (q (w 0x5a43b581070c36 0x27e3a8838d04de 0x26b450081150fb5 0x1d44119838d013e) (w 0x96c2a68418813f 0x41e13c80c71456 0x2a4208ac1530fb5 0x29cc334411786de)) (q (w 0x271c356848d076a 0x1a8c2328197027e 0x95c1ad411b8d66 0x25dc01580a4823b) (w 0x12ac00940a581a2 0x31c01b869c823f 0x212c10e825f0042 0x4c18984c502ee))) (q (q (w 0x26bc0e340378c86 0xdc38f89df0253 0x4c18a83130c86 0x83c0274037823e) (w 0x4c3218011062e 0x10ac51c4037806e 0x210c4248841124a 0xdc32d888d000a)) (q (w 0x212407e8924825f 0x80442680051082 0x190c00983150252 0x1dbc01b865b025e) (w 0x312405e40fd8026 0x23c1d088790cbe 0x10a421384210352 0x102400b88491b2e)))) (q (q (q (w 0x210419a8a3907aa 0x6ec42586470c8a 0x69c08f873f0f0e 0x210c01b865b111a) (w 0x12aa00bc01301fa 0x196c44688410812 0x2f60098843006e 0x29e00980a70ef5)) (q (w 0x86415882ab1095 0x21040598a39009e 0x2fc09e81011092 0xc5c32181a7017a) (w 0x210c01b865b111a 0x5e00b813f0026 0xde174862d0a3d 0x24f445983ab00f1))) (q (q (w 0x9fc69184931a96 0x1f0407087cb18be 0x91411c8236809f 0x1dac08a868c80f3) (w 0x1a0c0a987d08167 0x32400240bd8ec2 0x1b8a064c11312ee 0x44c69d80c9179e)) (q (w 0x2fb429b40c98f0e 0x2d401a864d01fb 0x644be87e90022 0x34406b86e300b6) (w 0xd63d18977017e 0xd4088810f0dc5 0x3461fe83e6806b 0x186c3f48a3907c6)))))) (q (q (q (q (q (w 0x645b087c5031e 0xbc3d1800516d6 0xd4003800901aa 0x4fc06840078192) (w 0x52c00386ce8013 0x4fc3b18875107e 0xd60b3800781d6 0x27843f980b7138d)) (q (w 0x1c3d1852b112e 0xa4c3fb40b7806a 0x9bc3f48099019a 0x25f405b81690e5a) (w 0xf34063852b0f46 0x5a439680eb0e1e 0xd601a86ab000e 0x1a140a789530d55))) (q (q (w 0x1c1718007006a 0x1a140a786ab0522 0x1aaa01ac007006a 0x5240a2868505ce) (w 0x4fc00380350d9e 0x2660b082e6806b 0xd424983b50f45 0x21da04cc0990d0a)) (q (w 0x1ed421487f7052e 0x26604c841f02c2 0x29b205bc5730925 0x34e42d440c9811e) (w 0x6c01087730512 0x115c2c48c5e81a3 0x74204410f8d4a 0x16443c8335096e)))) (q (q (q (w 0x1a9c08480110d3e 0x1a9421384210d22 0x14fa084c6a11282 0x40422a81091156) (w 0x131c2d486a51282 0x107c62f810f0b4a 0x117c35086a307aa 0x317c35284571362)) (q (w 0x43c5754109883e 0x942087c41f18be 0x117c24880191a22 0x107c35284571362) (w 0x65a087c10f18be 0x107c084810f0992 0xa244bf410998be 0x27942958c27044e))) (q (q (w 0x14fc025869f05d6 0x5a40cb86990246 0x24fc1b28c5f083e 0x1a8c352846507aa) (w 0x1022025c6a10212 0x4434f805909ae 0x109c21086910d4e 0x12c34a86a10d4a)) (q (w 0xf5408486a5127e 0x154025c6a30d42 0x426264801880ab 0x317c025841f00aa) (w 0x107c0688c5e8097 0x2aa02ac04b0856 0x27f422a810b06fa 0x102406180c510f2))))) (q (q (q (q (w 0x1e740088059066a 0x109421787cf0dd6 0x1ebc3df83d50096 0x107c1fd40ab80aa) (w 0x1b418340d198be 0x39c0618a7f05f6 0x55419a84090a56 0x1bac3ce801100b2)) (q (w 0x1efc1ea804b0f9e 0x15405587430f5e 0x5a43ae80d10fb6 0x4402c406d80aa) (w 0x10743d7879d066a 0x31c02cc7bf07aa 0x1ebc025806d0e4e 0x39402c405580aa))) (q (q (w 0x154075804b0856 0x42462f803f0097 0xfe62f804b083e 0xbec17b81cd0171) (w 0x1f443f7827f0a5a 0x2bd451c83310e12 0x9fc078804e8097 0x1efc3e587410eb6)) (q (w 0x8400880270096 0x5a44a5881c809f 0x442f880c7009e 0xf6a027c021007e) (w 0x1e743ab801f803e 0x13c010803f02d2 0x1ea4083872080ab 0x8401f804f00aa)))) (q (q (q (w 0x1564fd879c809f 0x4457a870902a2 0x1f2a02cc03f075a 0x3dc063810715d2) (w 0x84027805902d2 0xe1c3de404f807e 0x1d644c1848f04fe 0x1b63dd87af0f5a)) (q (w 0xfc055cae90969 0x12e013804a8173 0x1c24025801f0f39 0x5a4036801115ea) (w 0x1cc3e6401f807e 0x1f2c3ad856d010a 0x1b400f87010f7e 0x1caa00fc03f02d2))) (q (q (w 0x12e39087251472 0x4402580c70171 0x7e01f801f0036 0x5a4014826101ed) (w 0x13c00f80eb00b2 0xea4440401f807e 0x119c2a486d4809f 0x260c247880508be)) (q (w 0x15240ee406d8f96 0x5a413f848f08be 0x276405b407380da 0xc1c32c8d53100e) (w 0x25c13d80330eae 0x7c036816900e6 0x2dc23f4073807e 0xe041fc83af0346))))))) (q (q (q (q (q (q (w 0x167c2ce81eb039a 0xbdc296848f0926 0x24541ed827f05f6 0x7c01f806d00e6) (w 0x21c142406d82d2 0x28c11989ad1402 0x13e027882a80e7 0x123c2ce85b505ed)) (q (w 0x95c408408584fe 0x2aa4602853d0faa 0x15ac0f582c30fb6 0x167417d82f7098e) (w 0x21e3ec87430b3e 0xa1417b811309b1 0x1cc4d6809f1402 0x8cc051825701c6))) (q (q (w 0x7c01f80870536 0x5a43ae87d904fe 0x314000407380da 0xf3c1fc841908b2) (w 0x70a000c2c30aee 0x14cc1ca8bf70942 0x43a180a3093e 0xaf42ee81750cc2)) (q (w 0xbdc0d181eb039a 0x1cc2cf859d05f6 0x1bac00f803f0f7e 0x1f6413f87af0f9e) (w 0x60b4806d0eba 0x2fc09e8b6b0a09 0x3ac09f803f12fa 0x1d843ab8755049e)))) (q (q (q (w 0x5a413d83070066 0xe4c19483328067 0x81c4f1406d84ae 0x18ba039c7d1134e) (w 0x21ec25f8307092a 0x45c1bd8942813f 0xf341a68231092a 0x27c19784171812)) (q (w 0x1cc03687d31502 0x167c2ce84c70ad6 0x1e743ec87cf0dd6 0xeb4075803f0e86) (w 0xcc0a887d904fe 0xf400f800102d2 0x60b48001049e 0x25c027852d0ffd))) (q (q (w 0x117c1124033810a 0x1da44c1848f100a 0x13e00f803f0f96 0x119c39a8897118d) (w 0x9e441387251306 0x2984456406d84de 0x16bc4c1891503b6 0xfe4047865f0aee)) (q (w 0x167c2ce84c7069a 0xe041d48dbb00da 0x7c01f848f0926 0x322027c04f0002) (w 0x31c1ac825d068a 0x1f9437a873308c2 0xbdc01981cd0f96 0x13c1c08b3105f6))))) (q (q (q (q (w 0x6c01f848f0926 0x95c07f40338002 0x1b61728686809f 0x31c039c10d0199) (w 0xcc3ec872704f2 0x400d801f007e 0x21601f80728067 0xbfa047c27900e5)) (q (w 0x25f43f7870f079a 0x31c00f803f0f52 0xcc000801b01ee 0x31c00f803f011e) (w 0xcc000801b01ee 0x25454f8116812f 0x2a0419883cf1286 0x25f41ac870f0046))) (q (q (w 0x1da460f87a90e9e 0x1f2c3f286f50daa 0x31c09f801f007e 0x514000801b01ee) (w 0xcc04b803502a2 0x31c00f803f011e 0x400d803301ee 0x31c00f8084806b)) (q (w 0xd43ec82790036 0x6000803301ee 0xfc51c80110d51 0x7e351869f0d42) (w 0xcd424983a911e1 0x3fc24a82570d52 0x1a8401f8d530d5a 0x1a7c34c80150d4a)))) (q (q (q (w 0xfc0208001003e 0x1a8c34c80150d4a 0x2cd435440338002 0x1b424a8257060e) (w 0x1a3a01ac6ad01fe 0x10622f8467039e 0x7c02089c70069 0x1a54350803f0d46)) (q (w 0x4352803302d2 0x260a019c0010d3e 0xfc35186a50236 0x1a7c00080330d66) (w 0x400f40338002 0x119c2a4868e806b 0xfc351848f08be 0x1a6400a86a5006a))) (q (q (w 0xe8c1f040158002 0xebc236808d0c6e 0x260c249848f0756 0xd435086a7007e) (w 0x1a7c00080150d66 0x65c00086a50002 0x10435940158002 0x1a943518983091e)) (q (w 0xd60008015007e 0x42c540806f03e5 0xf5c04583ab075e 0x27944bd8697079e) (w 0x1a8c08d80410052 0x1a5401a86a50d3e 0xcc355801502d2 0x1a9c34886a10d62)))))) (q (q (q (q (q (w 0x2a4000c03f0002 0x113c1038a18802b 0x1b12019c2890446 0x1ebc01e848f08ce) (w 0xc1a01ac0210f5a 0x27466d807700d6 0x22641d583af0b0e 0x201c24784931b42)) (q (w 0xf426d87d0807b 0x138c223832507d6 0x30c42d48c4b058a 0x131c11f823b047a) (w 0x2af42c0826902ee 0x9c05f80c3018a 0xa2465384ad0be2 0xf601f80350002))) (q (q (w 0x2fc3d5845f0591 0x1e745748983091e 0xa2401a803d0f36 0xd601f80110002) (w 0xf602580c70155 0x4401f80350036 0x4019801a806b 0x1064c8863e8067)) (q (w 0x312c2708c8d0abd 0xfc02083c90816 0x1ea020c0010446 0x1d74393806b84e6) (w 0x401a803f0082 0x1cd407783068083 0x260c48a87e701b6 0x401f8d530926)))) (q (q (q (w 0x1064200825a80db 0x1d7439380c704e6 0x5bc020806c80df 0x54023806f095e) (w 0xd401980010446 0x1ac3824041807e 0x123c02087570e42 0x88c019803f00de)) (q (w 0xce0008035002a 0x1f1c1d481eb12a1 0x1c946a9849313ba 0xcc3cd875b0f7e) (w 0xd4000803f002a 0xf8431a80948067 0x124c1be846d075e 0x52020c335091e))) (q (q (w 0x2aec06e406b806a 0x1b65818223097a 0x1b43cf860d1159 0x123c249845f0a92) (w 0x25f2036c001007e 0x1cd43d58077818e 0x1f0a042c01b0fe2 0x260c3cd87c10082)) (q (w 0x6c01f806d010a 0xce01a803300d6 0x88c019806f0f7d 0x401a801b007e) (w 0x1dc393403380d6 0x312a01ac79d0fa2 0x3c2a4807b04de 0xfc111804700de))))) (q (q (q (q (w 0x3dc12783ad0002 0xcc0758011002a 0xcc02c80ea801f 0x1e72020c0010152) (w 0x217c0a887d112fa 0xfc02080f70316 0x3e007803301d6 0x4008848300f9)) (q (w 0x1066bf88988067 0xcc000803f091e 0xb940414033801e 0xe72014c0290906) (w 0xf340148d7f07a6 0xcc39380c70832 0x6c000803f0022 0x102014c00f02d2))) (q (q (w 0xf4247845f044a 0x3c0b4801b0052 0xfc01a8001007e 0xa400781690036) (w 0xfc008803c8053 0xce00781690036 0xc0201ac4dd0a4d 0x1d1201ec2930a6e)) (q (w 0xf464684bd06be 0x426482230a4e 0xcc014813f001e 0x1b200fc01f001f) (w 0x1a8c4c186b3002a 0x3c0cb86a5007e 0x26441124015803e 0x1a9401f89830d66)))) (q (q (q (w 0x3c351801f002a 0x119411286b28053 0x7c00a86a508be 0x1ab2019c00f0d46) (w 0x1a9401f8035138e 0x434f801f002a 0xf2019c033001e 0x1a7c019881d079a)) (q (w 0x401f8029027e 0x3c350801502d2 0x14744714001803e 0x56147838a801f) (w 0x43b7829507bd 0x17d44c18750803f 0x56459540298e82 0x40298977027a))) (q (q (w 0x2043ae40338042 0xb54636803303d6 0xbac07f80d701a6 0x1406c80210022) (w 0x28e43e640338002 0xd648a8043179a 0xd43d488cf035d 0x12c07f8029043a)) (q (w 0x2da40d380210032 0xcc00080050b9e 0x1efa014c01105d6 0x64014803d80aa) (w 0xa601980210022 0xce4c18ca50f85 0x7c44681bd071d 0xcc4fd87be803f))))))))) (q (q (q (q (q (q (q (w 0x266c263841f003e 0x329c11f81770b02 0x35c082826904d6 0x4002828f01b2) (w 0x7e17580ff0042 0x28e43a0821d0069 0x3fc15b80210086 0xf4010804b05d6)) (q (w 0x642e78b69034e 0x1400882eb003e 0x7e01480210002 0xa600080390009) (w 0x7e00882eb003e 0x31b40298977042d 0x2da2019c00101ae 0x34c0198035802e))) (q (q (w 0x4417580d90002 0x1c12019c001000a 0x123c2ae845f11be 0xa9415e803d1aa6) (w 0x3ec5b4821d034e 0x642e786390096 0xbac00080050066 0xa40108011003e)) (q (w 0x34d200fc01105d6 0x8421487f702f6 0x1c1c69a40298002 0x123c51c845f0e0a) (w 0x1244cd40338002 0x84019841f0052 0x1c0a014c00101ae 0x1f141438335092e)))) (q (q (q (w 0x35c01080290f36 0x4400f80670002 0x406b8abc8053 0x1f4419a8c5502ee) (w 0x44014879d0fa6 0x2014c021003e 0x241a014c02917e2 0x77c38240339472)) (q (w 0x1c2c019803d87ba 0x712019c493091e 0x82c044803f809a 0xea4019815f16a6) (w 0x19c00c804b0926 0x7c0088001000a 0x1efa020c0290036 0x1d0c39383e9146a))) (q (q (w 0x6c00f80110082 0x2f3c00b40418052 0x57c5a9820b14de 0x12c24980330752) (w 0x7c00c8b8700ce 0xa400080050036 0x1efa00bc0110082 0x1e74019c0191472)) (q (w 0x1f4401480418036 0x1b0a00bc011002e 0x3e42478d53007a 0x5c00c804b01f6) (w 0xa400d801f0022 0x1f44019801a802f 0x1e7401480170022 0x14c01a4017802e))))) (q (q (q (q (w 0xbac06c80d3027a 0x35c00b813f0022 0x4f200dc001000a 0xcd462a81771706) (w 0x2c2be888c803f 0x36400f88e11066 0x1c075813f000a 0x19c00080d7002e)) (q (w 0x35c6ce801b0022 0xd3c022401f8002 0x7404883f30b22 0x184c62a84b30aa2) (w 0xf542048a3913ca 0x3843ce87bf066a 0x1bac00b80eb0002 0xfa43e987d10f9e))) (q (q (w 0x6e00f80110036 0x764198a39106d 0x88200fc03b0f41 0x1cf405f80298b42) (w 0x3ac51c84990eae 0x64008801701ee 0xce00080050036 0x1d6c5dd80290e81)) (q (w 0xe400f801d0066 0x400280190b9e 0x3dc075801105d6 0x325200fc0170036) (w 0x69c0bb84f1114e 0xa65a9820b16c6 0xda405884cb0139 0xecc25983d907a2)))) (q (q (q (w 0xcd44d385f113ae 0x25da01ac497004e 0xcc5748113017e 0x3ec01a88e10f36) (w 0x19c256801d0052 0x4400080050032 0x7c003801b01d6 0x6c0204017802e)) (q (w 0x4600880170fa2 0x34ac0f3806309cd 0x14104891705ca 0x226424840178002) (w 0x81406084f3073a 0x59c148816105ce 0x6e00080050022 0xe7415e84630281))) (q (q (w 0xa4406082050602 0x14340cc82e701ee 0x6c09f81690056 0x59c00080050022) (w 0x200dc0010022 0x46008801b0126 0x634143820704cd 0x335200dc0110002)) (q (w 0x4400082950446 0x8ac1de81fa803b 0x7e008854905d2 0x40c112822b0779) (w 0x33d465e40298022 0x4412b81d119be 0xa601480010522 0x248444984f703a1)))))) (q (q (q (q (q (w 0x441048917002e 0x200bc001000a 0x292c01f402b82ce 0x57c5a9820b0112) (w 0x123c38583a908be 0x8400080050b32 0xd6008804e8067 0x1400d80190065)) (q (w 0x6c00c8a1d0002 0x6c3408001000a 0x15ea01cc001000a 0x13d4280849503a2) (w 0xd4003836b00ca 0x9d40eb40358022 0x404176861912ee 0xd401280010552))) (q (q (w 0x17fc3df402591a2 0x69c0bb80250eba 0x51c2c98b5316c6 0x6c01c88e101ee) (w 0x4aa012c001000a 0x1c141da8da10afa 0x124c22f83a90a92 0x40ac8011091e)) (q (w 0x6400884ab006b 0x94002801b0073 0x25dc02b403b8002 0x2fc0f381351982) (w 0x21c465807303d6 0x56401080050022 0x1c9c42a87d90002 0x6c00c803b0eba)))) (q (q (q (w 0xee0128001000a 0x28408e80a50ca9 0xcbc05f8303024a 0x6041e684170832) (w 0x44255800105fe 0x20da01ec0210036 0x140424a88330dce 0xba42bd853d115e)) (q (w 0x441158549006e 0x19c201fc001000a 0x1061da89430216 0x25846dd8ad51502) (w 0x5bc4f28c470046 0x20dc0598503087a 0x14f2021c0071066 0x161c02884bb0492))) (q (q (w 0x82c5b181c517aa 0x1c01f804316a6 0x8400884ab007a 0x564002801b0032) (w 0xec0128001016a 0x15ec503853c8077 0xfe008854905d2 0xfc3ed8d6317a9)) (q (w 0x15ac01e87d31a2e 0x142cf859d098e 0x1d0c00080b502b2 0xec3ae88550fb2) (w 0x4002801b0032 0xc43684025804a 0x3a407c866b0d7a 0x8ac29e85ca8077))))) (q (q (q (q (w 0xd0201ec01103a2 0xf40938525064e 0xfe00882570302 0x238c01e836b140d) (w 0x2264470800711a2 0x64473803b08be 0x6d405d40078042 0xa9c06584d5035a)) (q (w 0x1cc2cf82c10312 0x1f643ea86170fa6 0x21543df87430d92 0x44003875d0f9e) (w 0x1e00c802101d2 0x245433580310135 0x63c009403181d2 0x15f44bb800b1706))) (q (q (w 0x14dc096400b8002 0x106400983cd00b6 0x2c05f80d50276 0x56401080110afa) (w 0xc2005c001016a 0x215403440438086 0x2c10b81350086 0xfc0038159003e)) (q (w 0x1400d81e30032 0x9425780210002 0x406b8552800f 0xcc50e400b8022) (w 0x960058019003f 0x4fc0a3850d0241 0xce0058001000a 0x310a012c007004a)))) (q (q (q (w 0xe201fc22b05d2 0x10404540398016 0x2b544d380270196 0x20cc0e4802312c2) (w 0x2f441b80b3087a 0xd1c0f740239b76 0x4ac27b80d5105a 0x82c2be88930026)) (q (w 0x40ac801116a6 0x8e0118502804f 0x4002803901ee 0x2c00c80070042) (w 0x2d401f80270073 0x173c00884ab004a 0x2c0008005000e 0x19fc03a83a6804b))) (q (q (w 0x2d44d38027182a 0xcd401984cf0196 0x1f64043859f00e6 0x21543ce87bf0fa2) (w 0x1d7437587cf0e4e 0x400285cf004a 0x4425580070042 0x1a02012c00b0032)) (q (w 0x2c00c8033003e 0x20d43ed401f800e 0xe43ae88550e86 0x139c0f5820b003e) (w 0x2c012861b007a 0x7e0038001000a 0x52c23986930da9 0xec0ee88250672))))))) (q (q (q (q (q (w 0x26943ea402591ce 0x943ce87d10fb2 0xf4012839c804f 0x1c0108027092a) (w 0x960058019003e 0xf9c06a80790761 0x7ec27b857d032a 0xf42e4847b08f2)) (q (w 0x44115854905d2 0x405a81590016 0x2403c80f4804f 0x4400080d5005e) (w 0x161c07e80508013 0x15f400481950026 0x56401080310046 0x9401380e9016a))) (q (q (w 0x400280110956 0x2c00c801f000e 0x1f5442a844a8013 0x6400487d10fb2) (w 0x1e00f80070016 0x25ec1e689e50f51 0x13cc29b8099041a 0xc0444c839d0052)) (q (w 0x4414880c1040a 0x584015802105ce 0x260008005000e 0x14dc4bd83cd00c1) (w 0xc042798899073a 0x4414880170182 0x584015802105ce 0x1e0048001000e)))) (q (q (q (w 0x37c44c848f0cad 0x3b429b82351a7e 0x69c006897707ce 0x57c0f48b611706) (w 0xc25d81e7042e 0x7400c84410b4e 0x15fc1118295008e 0x400280110036)) (q (w 0x22644734009800e 0xcc247400b8032 0x3c272845f001b 0x2b3c1e4861b019e) (w 0xa5401e80190886 0x2400080a90afe 0x440038265097a 0x3c44c800c801f))) (q (q (w 0x169c27280a90032 0x15fc2218223052a 0x2400880070002 0x2f45238832801b) (w 0x4e10580ae801f 0x64010800f0069 0x4c00684c7092a 0x2b3c001861b0a36)) (q (w 0x88c14a85a709ca 0x15fc22080090886 0x4400380a90956 0x2c8a001c001000a) (w 0xdcc4f1861b0436 0xa9c3ed821904ca 0x1b2430b82c108d6 0x1d0c3df875d0022))))) (q (q (q (q (w 0x1c00480030042 0x3e00880a8801b 0x3c0168443006d 0x1a007c0110002) (w 0x17a009c0110152 0x1c9c4be80bf15de 0x1f6c16180130032 0x40068159001e)) (q (w 0x1efc3ce877b0eba 0xc01087d10e86 0x17a006c0070012 0x436486170582) (w 0x25f439387430eba 0x1f443ce80130032 0x3e01080090006 0x114c4bb84f3074d))) (q (q (w 0x1f6c161805f0202 0x110c05f800f019e 0x1c9c016897d134e 0xcd400680130032) (w 0x1e743df87d10e86 0x24001875d0ef6 0x1c01080010022 0x91c5b286548007)) (q (w 0x1434180857f0a6e 0x58417382970056 0x400880070006 0x8ac02e8ade8007) (w 0x29a003c01105be 0x82c6148bcf0372 0x1409f814716a6 0x2872004c0030002)))) (q (q (q (w 0x6c00c8003000e 0x260048001000a 0x1400d80070015 0x2600480030002) (w 0x2e08980110159 0x6ca004c0030012 0x190c6c5824716ba 0x4dc0f482b5046e)) (q (w 0x6ec38981190276 0x83c30d89ad1666 0x3600880010a1e 0x240018001000a) (w 0x192c1e689e48013 0x6442a88990fa6 0x83c00d800704ae 0x400280110a1e))) (q (q (w 0x1f643ce87bf0006 0x1fc03840078012 0x44287801d092a 0xc00280150fa6) (w 0xb43e98d170002 0x44003801501e6 0x1efc0018001000a 0xc00580090f3a)) (w 0xc0008005001a 0x80030126 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h64 h79 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4165,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1200,(R u98 Z2151 98),Z3498⟩,⟨Z399,(R Z1418 u26 26),(R (R Z2378 u109 109) u112 112),Z3910⟩,⟨Z618,(R (R Z1655 u95 95) u128 128),Z2753,Z4021⟩,⟨Z935,(R u34 Z1916 34),Z2997,Z4091⟩⟩,⟨⟨(R u1 Z104 1),Z1254,Z2224,Z3635⟩,⟨(R u65 Z446 65),Z1455,(R (R Z2537 u81 81) u114 114),(R Z3929 u107 107)⟩,⟨Z674,(R u98 Z1730 98),(R (R Z2802 u86 86) u114 114),(R Z4038 u103 103)⟩,⟨(R u18 Z981 18),(R u7 Z1962 7),Z3111,(R Z4108 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u90 (R u82 Z1325 82) 90),Z2265,Z3756⟩,⟨Z515,Z1503,(R (R Z2642 u119 119) u123 123),Z3948⟩,⟨Z788,(R (R Z1794 u103 103) u107 107),(R (R Z2907 u119 119) u128 128),(R Z4055 u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2031,Z3220,(R Z4125 u109 109)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1369,Z2330,Z3849⟩,⟨Z565,Z1536,Z2681,Z3989⟩,⟨(R u79 Z809 79),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z4073⟩,⟨Z1156,Z2089,Z3382,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1217,(R u98 Z2160 98),Z3524⟩,⟨(R Z403 u71 71),(R u90 Z1424 90),Z2450,Z3915⟩,⟨Z637,Z1659,Z2761,(R Z4025 u112 112)⟩,⟨Z941,(R Z1929 u166 166),(R u90 Z3004 90),Z4095⟩⟩,⟨⟨(R u65 Z129 65),(R u90 Z1264 90),Z2229,Z3642⟩,⟨(R u65 Z452 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z701,(R u98 Z1736 98),Z2871,Z4042⟩,⟨Z1025,Z2011,(R (R Z3120 u123 123) u128 128),(R Z4112 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),(R u90 (R u82 Z1332 82) 90),(R (R Z2272 u107 107) u112 112),Z3773⟩,⟨Z528,Z1510,Z2652,(R Z3952 u112 112)⟩,⟨Z792,(R u34 Z1802 34),Z2920,Z4060⟩,⟨(R u18 Z1081 18),(R (R Z2058 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),(R Z4130 u109 109)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1390 u95 95) u123 123),Z2337,Z3895⟩,⟨Z584,(R u90 Z1545 90),(R (R Z2699 u84 84) u114 114),(R Z3997 u109 109)⟩,⟨Z817,Z1855,(R (R Z2964 u123 123) u125 125),Z4077⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2116 u107 107) u109 109),Z3428,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1230 u84 84) u86 86),Z2172,Z3560⟩,⟨(R u1 Z420 1),(R u90 Z1432 90),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3920⟩,⟨(R u79 Z646 79),(R u34 (R u1 Z1669 1) 34),Z2775,Z4030⟩,⟨Z963,(R u98 Z1938 98),Z3085,Z4099⟩⟩,⟨⟨Z174,(R u90 Z1271 90),Z2233,Z3670⟩,⟨Z489,Z1490,Z2598,Z3938⟩,⟨Z720,Z1751,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4047⟩,⟨Z1038,Z2017,Z3194,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1343,Z2285,Z3800⟩,⟨(R u79 Z539 79),(R Z1521 u26 26),Z2656,Z3957⟩,⟨Z796,(R u98 Z1826 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4064⟩,⟨(R u18 Z1089 18),Z2067,Z3317,(R Z4135 u112 112)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1399,Z2343,Z3902⟩,⟨Z599,Z1620,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4009⟩,⟨(R u18 (R u1 Z838 1) 18),Z1875,Z2971,(R Z4081 u107 107)⟩,⟨Z1187,(R u34 Z2125 34),Z3473,Z4157⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1235,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3604⟩,⟨(R u1 Z426 1),(R Z1445 u84 84),Z2511,Z3925⟩,⟨(R u79 Z656 79),(R u98 (R u65 Z1695 65) 98),Z2781,Z4034⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1948 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 (R u82 Z1316 82) 90),Z2241,Z3704⟩,⟨(R u90 Z501 90),(R (R Z1497 u95 95) u125 125),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3944⟩,⟨(R u111 (R u79 Z757 79) 111),Z1768,Z2898,Z4051⟩,⟨Z1063,Z2025,(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4121 u107 107)⟩⟩,⟨⟨(R Z268 u2 2),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3817⟩,⟨Z546,Z1529,Z2671,Z3981⟩,⟨(R u79 Z804 79),(R u98 Z1836 98),Z2946,(R Z4068 u107 107)⟩,⟨(R u7 Z1132 7),Z2080,Z3325,(R Z4139 u112 112)⟩⟩,⟨⟨Z391,Z1404,Z2374,(R Z3906 u103 103)⟩,⟨Z614,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2747 u119 119) u125 125),Z4017⟩,⟨Z922,Z1905,(R Z2991 u26 26),(R Z4085 u112 112)⟩,⟨Z1192,(R u34 Z2134 34),Z3491,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4166,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1202,(R u98 Z2152 98),Z3500⟩,⟨(R Z400 u71 71),(R Z1420 u26 26),(R (R Z2379 u109 109) u112 112),Z3912⟩,⟨Z624,(R (R Z1656 u95 95) u128 128),Z2755,(R Z4022 u103 103)⟩,⟨Z937,(R u34 Z1917 34),(R u90 Z2998 90),Z4092⟩⟩,⟨⟨(R u65 Z117 65),(R Z1259 u26 26),Z2226,Z3637⟩,⟨(R u65 Z447 65),Z1464,(R (R Z2538 u81 81) u114 114),(R Z3930 u109 109)⟩,⟨Z675,(R u98 Z1731 98),(R (R Z2804 u86 86) u114 114),(R Z4039 u107 107)⟩,⟨(R u18 Z983 18),(R u7 Z1965 7),Z3112,(R Z4109 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u90 (R u82 Z1328 82) 90),Z2269,Z3765⟩,⟨Z516,Z1504,(R (R Z2645 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z789,Z1799,(R (R Z2909 u119 119) u128 128),(R Z4056 u112 112)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2037,Z3221,(R Z4127 u109 109)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1375,Z2331,Z3854⟩,⟨Z571,(R u90 Z1538 90),Z2690,Z3990⟩,⟨(R u79 Z811 79),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4074⟩,⟨(R (R Z1177 u95 95) u119 119),Z2100,Z3390,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1218,(R u98 Z2161 98),Z3547⟩,⟨(R Z404 u71 71),Z1426,Z2453,Z3916⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),Z2762,Z4026⟩,⟨Z960,(R u98 Z1932 98),(R u90 Z3007 90),Z4096⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1265 90),Z2230,Z3644⟩,⟨Z455,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨Z706,(R u98 Z1739 98),Z2872,Z4044⟩,⟨Z1027,Z2013,(R (R Z3122 u123 123) u128 128),(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),(R u90 (R u82 Z1334 82) 90),(R (R Z2274 u107 107) u112 112),Z3774⟩,⟨Z532,Z1514,Z2653,Z3953⟩,⟨Z793,(R u34 Z1810 34),Z2921,Z4061⟩,⟨(R u18 Z1083 18),(R (R Z2059 u103 103) u112 112),(R (R Z3226 u125 125) u128 128),(R Z4131 u109 109)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1392 u95 95) u123 123),Z2339,Z3896⟩,⟨Z593,Z1606,Z2700,(R Z3999 u112 112)⟩,⟨Z820,Z1866,Z2965,Z4078⟩,⟨Z1182,Z2117,Z3430,Z4154⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1231 u84 84) u86 86),Z2174,Z3585⟩,⟨(R u1 Z421 1),(R u90 Z1433 90),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3922⟩,⟨(R u79 Z647 79),(R u98 (R u65 Z1689 65) 98),Z2776,Z4031⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z1942 98),Z3086,Z4100⟩⟩,⟨⟨Z176,Z1274,Z2235,Z3691⟩,⟨(R u90 Z491 90),(R Z1494 u95 95),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3939⟩,⟨Z721,Z1752,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4048⟩,⟨Z1039,Z2019,Z3195,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),Z1344,Z2294,Z3810⟩,⟨Z541,(R Z1525 u26 26),Z2664,Z3958⟩,⟨Z797,(R u98 Z1827 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4065⟩,⟨(R u18 Z1094 18),Z2070,Z3318,(R Z4136 u112 112)⟩⟩,⟨⟨Z353,Z1400,Z2344,Z3903⟩,⟨Z600,Z1623,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4011⟩,⟨(R u18 (R u1 Z840 1) 18),Z1877,Z2977,(R Z4082 u107 107)⟩,⟨Z1189,(R u34 Z2128 34),Z3475,Z4158⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1247,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3613⟩,⟨(R u65 Z434 65),Z1447,Z2512,Z3926⟩,⟨(R u79 Z658 79),(R u34 Z1714 34),Z2782,Z4035⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z194,(R u90 (R u82 Z1319 82) 90),Z2242,Z3725⟩,⟨(R u90 Z504 90),(R (R Z1499 u95 95) u125 125),Z2624,Z3945⟩,⟨(R u111 (R u79 Z763 79) 111),Z1769,Z2901,Z4052⟩,⟨Z1064,Z2026,(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z4122 u107 107)⟩⟩,⟨⟨Z275,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3823⟩,⟨(R u79 Z550 79),Z1530,Z2673,Z3983⟩,⟨(R u79 Z805 79),(R u98 Z1837 98),Z2947,(R Z4069 u109 109)⟩,⟨(R u7 Z1135 7),Z2083,Z3327,(R Z4140 u112 112)⟩⟩,⟨⟨Z392,Z1411,Z2375,(R Z3907 u107 107)⟩,⟨Z615,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2748 u119 119) u125 125),Z4018⟩,⟨Z924,(R u34 Z1906 34),Z2992,(R Z4086 u112 112)⟩,⟨Z1196,(R u34 Z2137 34),Z3493,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4167,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1208,(R u98 Z2154 98),Z3506⟩,⟨(R Z401 u71 71),(R u90 Z1421 90),Z2446,Z3913⟩,⟨Z626,(R (R Z1657 u95 95) u128 128),Z2756,(R Z4023 u107 107)⟩,⟨Z938,(R u34 Z1918 34),(R u90 Z3001 90),Z4093⟩⟩,⟨⟨(R u65 Z118 65),(R Z1260 u26 26),Z2227,Z3639⟩,⟨(R u65 Z449 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2539 u81 81) u114 114),(R Z3931 u112 112)⟩,⟨(R Z694 u142 142),(R u98 Z1732 98),(R (R Z2805 u86 86) u114 114),(R Z4040 u109 109)⟩,⟨(R u18 Z985 18),(R u7 Z1971 7),(R (R Z3118 u123 123) u128 128),(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),(R u90 (R u82 Z1329 82) 90),(R (R Z2270 u107 107) u112 112),Z3769⟩,⟨Z521,Z1508,(R (R Z2646 u119 119) u123 123),(R Z3950 u107 107)⟩,⟨Z790,(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z4057⟩,⟨(R (R Z1074 u81 81) u86 86),Z2053,Z3223,(R Z4128 u109 109)⟩⟩,⟨⟨(R u7 Z303 7),Z1381,Z2332,Z3866⟩,⟨Z572,(R u90 Z1539 90),(R (R Z2696 u84 84) u114 114),(R Z3993 u103 103)⟩,⟨Z814,Z1852,(R (R Z2961 u123 123) u125 125),Z4075⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2111 u107 107) u109 109),Z3422,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1228,(R u98 Z2163 98),Z3551⟩,⟨Z406,Z1427,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3917⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1666 1) 34),Z2767,Z4028⟩,⟨Z961,(R u98 Z1936 98),(R u90 Z3010 90),Z4097⟩⟩,⟨⟨(R Z139 u71 71),(R u90 Z1267 90),Z2231,Z3651⟩,⟨Z486,Z1478,(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨Z718,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2878,Z4045⟩,⟨Z1032,Z2014,(R Z3123 u128 128),(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1337 90),Z2281,Z3794⟩,⟨(R Z533 u15 15),Z1515,Z2654,Z3955⟩,⟨Z794,(R u34 Z1811 34),Z2922,Z4062⟩,⟨(R u18 Z1087 18),Z2064,(R (R Z3227 u125 125) u128 128),(R Z4132 u109 109)⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1393 u95 95) u123 123),Z2341,Z3900⟩,⟨Z595,Z1617,Z2707,Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2966,(R Z4079 u103 103)⟩,⟨Z1184,(R u34 Z2119 34),Z3445,Z4155⟩⟩⟩,⟨⟨⟨Z88,(R Z1233 u84 84),Z2179,Z3586⟩,⟨(R u1 Z423 1),(R u90 Z1436 90),Z2488,Z3923⟩,⟨Z650,(R u98 (R u65 Z1692 65) 98),Z2778,Z4032⟩,⟨(R (R Z965 u81 81) u84 84),(R u98 Z1943 98),Z3087,Z4101⟩⟩,⟨⟨Z185,Z1277,Z2236,Z3697⟩,⟨(R u90 Z497 90),(R (R Z1495 u95 95) u125 125),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3941⟩,⟨Z723,Z1763,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4049⟩,⟨Z1043,Z2020,Z3196,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1349,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3813⟩,⟨(R u79 Z543 79),(R Z1526 u26 26),Z2665,Z3959⟩,⟨(R Z798 u15 15),(R u98 Z1828 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4066⟩,⟨Z1129,Z2076,Z3319,(R Z4137 u112 112)⟩⟩,⟨⟨(R u7 Z362 7),Z1401,Z2345,Z3904⟩,⟨Z612,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4013⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z1888,(R Z2989 u26 26),(R Z4083 u109 109)⟩,⟨Z1190,(R u34 Z2131 34),Z3488,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3632⟩,⟨(R u65 Z437 65),Z1452,Z2513,Z3927⟩,⟨(R Z669 u109 109),(R u34 Z1715 34),Z2787,Z4036⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u1 Z199 1),(R u90 (R u82 Z1322 82) 90),Z2247,Z3726⟩,⟨(R Z507 u66 66),Z1500,Z2630,Z3946⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1770,Z2904,(R Z4053 u103 103)⟩,⟨Z1065,Z2028,(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z4123 u107 107)⟩⟩,⟨⟨Z277,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3847⟩,⟨(R u79 Z555 79),(R u90 Z1532 90),Z2678,Z3985⟩,⟨(R u79 Z806 79),(R u98 Z1838 98),Z2948,(R Z4070 u112 112)⟩,⟨(R u7 Z1141 7),Z2086,Z3328,Z4141⟩⟩,⟨⟨Z395,Z1412,(R (R Z2376 u109 109) u112 112),(R Z3908 u109 109)⟩,⟨Z616,Z1643,(R (R Z2750 u119 119) u125 125),Z4019⟩,⟨Z926,(R u34 Z1910 34),Z2994,Z4087⟩,⟨Z1197,(R u98 Z2145 98),Z3495,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1216,(R u98 Z2157 98),Z3517⟩,⟨(R Z402 u71 71),(R u90 Z1423 90),Z2448,Z3914⟩,⟨Z628,(R Z1658 u128 128),Z2757,(R Z4024 u109 109)⟩,⟨Z940,(R u34 Z1922 34),Z3003,Z4094⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1262 90),Z2228,Z3641⟩,⟨(R u65 Z450 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨(R Z695 u142 142),(R u98 Z1735 98),Z2859,(R Z4041 u112 112)⟩,⟨Z1023,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z3119 u123 123) u128 128),(R Z4111 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),(R u90 (R u82 Z1331 82) 90),(R (R Z2271 u107 107) u112 112),Z3771⟩,⟨Z522,Z1509,Z2647,(R Z3951 u109 109)⟩,⟨Z791,(R u34 Z1801 34),Z2912,Z4059⟩,⟨(R Z1075 u81 81),Z2056,(R (R Z3224 u125 125) u128 128),(R Z4129 u109 109)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z1389 u95 95) u123 123),Z2333,Z3868⟩,⟨Z575,Z1542,(R (R Z2697 u84 84) u114 114),(R Z3995 u107 107)⟩,⟨Z815,Z1854,(R Z2963 u125 125),Z4076⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2112 u107 107) u109 109),Z3424,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1229 u84 84) u86 86),Z2166,Z3553⟩,⟨(R u1 Z417 1),Z1430,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3918⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1668 1) 34),Z2768,Z4029⟩,⟨Z962,(R u98 Z1937 98),Z3071,Z4098⟩⟩,⟨⟨Z172,(R u90 Z1268 90),Z2232,Z3661⟩,⟨(R u90 Z488 90),Z1481,Z2594,Z3937⟩,⟨Z719,Z1746,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4046⟩,⟨Z1037,Z2016,Z3177,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1341,Z2283,Z3799⟩,⟨(R Z534 u15 15),Z1516,Z2655,Z3956⟩,⟨Z795,(R u34 Z1813 34),Z2932,Z4063⟩,⟨(R u18 Z1088 18),Z2065,(R Z3229 u128 128),(R Z4133 u112 112)⟩⟩,⟨⟨(R (R u7 Z321 7) u15 15),Z1394,Z2342,Z3901⟩,⟨Z598,Z1618,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4007⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,Z2968,(R Z4080 u103 103)⟩,⟨Z1185,(R u34 Z2122 34),Z3449,Z4156⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1234 u84 84) u86 86),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3602⟩,⟨(R u1 Z424 1),Z1439,Z2499,Z3924⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),Z2779,Z4033⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z1944 98),Z3091,Z4102⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1280,Z2240,Z3703⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3943⟩,⟨(R u111 (R u79 Z754 79) 111),Z1764,Z2897,Z4050⟩,⟨Z1044,Z2021,Z3197,(R Z4120 u107 107)⟩⟩,⟨⟨(R Z244 u71 71),Z1355,(R (R Z2298 u47 47) u173 173),Z3816⟩,⟨(R u79 Z544 79),(R u90 Z1527 90),Z2670,Z3960⟩,⟨(R Z799 u15 15),(R u98 Z1829 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4067 u103 103)⟩,⟨Z1130,Z2077,Z3321,(R Z4138 u112 112)⟩⟩,⟨⟨(R u7 Z363 7),Z1403,Z2354,Z3905⟩,⟨Z613,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2733,Z4015⟩,⟨Z917,(R (R Z1900 u103 103) u109 109),(R Z2990 u26 26),(R Z4084 u109 109)⟩,⟨Z1191,(R u34 Z2132 34),Z3489,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1251,Z2223,Z3633⟩,⟨(R u65 Z443 65),Z1453,Z2525,(R Z3928 u103 103)⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z2793,Z4037⟩,⟨(R u18 Z974 18),Z1959,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4106 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u90 (R u82 Z1323 82) 90),Z2249,Z3745⟩,⟨Z512,Z1502,(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨Z777,(R (R Z1793 u103 103) u107 107),(R (R Z2906 u119 119) u128 128),(R Z4054 u107 107)⟩,⟨Z1069,Z2029,(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z288,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2329,Z3848⟩,⟨(R Z562 u107 107),(R u90 Z1533 90),Z2679,Z3987⟩,⟨(R u79 Z808 79),(R u98 Z1839 98),Z2958,Z4071⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2088,Z3375,Z4143⟩⟩,⟨⟨Z398,Z1413,(R (R Z2377 u109 109) u112 112),(R Z3909 u112 112)⟩,⟨Z617,(R (R Z1654 u95 95) u128 128),(R (R Z2752 u119 119) u125 125),Z4020⟩,⟨Z934,(R u34 Z1911 34),(R u90 Z2995 90),Z4089⟩,⟨Z1199,(R u98 Z2148 98),Z3496,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
