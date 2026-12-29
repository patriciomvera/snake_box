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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 2072701) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 132504104607889) (lf 3424627) (lf 132504104607889) (lf 132504104607889)) (node (lf 1859779) (lf 16912449622) (lf 1859779) (lf 1859779)) (lf 121510263619740)) (node (node (lf 14161240211) (lf 794689) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 138548666662936) (lf 1499191) (lf 1499191)) (node (lf 58829979607051) (lf 136355548954736) (lf 58829979607051) (lf 58829979607051)) (lf 127558852591782)) (node (node (lf 1319067) (lf 3391803) (lf 1319067) (lf 1319067)) (node (lf 136901614297241) (lf 12214599734) (lf 136901614297241) (lf 136901614297241)) (lf 116562394103954) (lf 139104396091597)) (node (node (lf 126455515504774) (lf 3440987) (lf 126455515504774) (lf 126455515504774)) (node (lf 68723570860061) (lf 126456722931776) (lf 68723570860061) (lf 68723570860061)) (lf 66526426882073) (lf 2007157))) (node (node (node (lf 13356032135) (lf 139104597409980) (lf 13356032135) (lf 13356032135)) (node (lf 12550856883) (lf 3416479) (lf 12550856883) (lf 12550856883)) (node (lf 1745097) (lf 15435874400) (lf 1745097) (lf 1745097)) (lf 63229100089443)) (node (node (lf 12282175639) (lf 3482023) (lf 12282175639) (lf 12282175639)) (node (lf 1396146674501730326) (lf 136349911810076) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15906513101) (lf 138555109113976) (lf 15906513101) (lf 15906513101)) (lf 131957033582792)) (node (node (lf 35736342732817) (lf 3522875) (lf 35736342732817) (lf 35736342732817)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (lf 14832836821) (lf 132507057856689)) (node (node (lf 102266259726474) (lf 3318163) (lf 102266259726474) (lf 102266259726474)) (node (lf 12953559197) (lf 136352327729216) (lf 12953559197) (lf 12953559197)) (lf 119311240331416) (lf 16980549875))) (node (node (node (lf 112709673787531) (lf 1024113) (lf 112709673787531) (lf 112709673787531)) (node (lf 1515699) (lf 9664462864) (lf 1515699) (lf 1515699)) (node (lf 56630687948871) (lf 16643981408) (lf 56630687948871) (lf 56630687948871)) (lf 133056612294850)) (node (node (lf 119307280507017) (lf 3408175) (lf 119307280507017) (lf 119307280507017)) (node (lf 101167352037526) (lf 105564793733166) (lf 101167352037526) (lf 101167352037526)) (lf 53331750412361) (lf 129758144512202)) (node (node (lf 12953329809) (lf 3490127) (lf 12953329809) (lf 12953329809)) (node (lf 1414163272302936090) (lf 138550948364346) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14832803989) (lf 132506990543024)) (node (node (lf 11812593834) (lf 3424615) (lf 11812593834) (lf 11812593834)) (node (lf 11806208974138999439392) (lf 16644595832) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1558295504352788506) (lf 2039929))) (node (node (node (lf 792721505079361672) (lf 991329) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1548473) (lf 10201251864) (lf 1548473) (lf 1548473)) (node (lf 15638077641) (lf 131957099724906) (lf 15638077641) (lf 15638077641)) (lf 1612345848116068390)) (node (node (lf 50031738724379) (lf 3408183) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 136351119769646) (lf 12953526455) (lf 12953526455)) (lf 50033618231379) (lf 1941613)) (node (node (lf 56628540137479) (lf 3473751) (lf 56628540137479) (lf 56628540137479)) (node (lf 103366643826842) (lf 12885606464) (lf 103366643826842) (lf 103366643826842)) (lf 1540278906820018198) (lf 134156727894226)) (node (node (lf 35737416622097) (lf 3391851) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115221553312) (lf 16912449614) (lf 106115221553312) (lf 106115221553312)) (lf 68725718605853) (lf 136905574121656)))) (node (node (node (node (lf 106662426919046) (lf 139104664527069) (lf 106662426919046) (lf 106662426919046)) (node (lf 131953275027600) (lf 3309941) (lf 131953275027600) (lf 131953275027600)) (node (lf 11953940565911115726914) (lf 786522) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 6510288977)) (node (node (lf 14161436819) (lf 3162371) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 105563585773596) (lf 31339772796951) (lf 31339772796951)) (node (lf 112163810721930) (lf 138554572243056) (lf 112163810721930) (lf 112163810721930)) (lf 1908841)) (node (node (lf 1319063) (lf 3440955) (lf 1319063) (lf 1319063)) (node (lf 12953526425) (lf 131953610063926) (lf 12953526425) (lf 12953526425)) (lf 7852433491) (lf 131957302051020)) (node (node (lf 1400875) (lf 3473755) (lf 1400875) (lf 1400875)) (node (lf 12953559227) (lf 128655746220096) (lf 12953559227) (lf 12953559227)) (lf 66526963769369) (lf 13724936103172250566740))) (node (node (node (lf 11476885643) (lf 139104597278908) (lf 11476885643) (lf 11476885643)) (node (lf 16308953267) (lf 3383707) (lf 16308953267) (lf 16308953267)) (node (lf 1745101) (lf 15704342624) (lf 1745101) (lf 1745101)) (lf 133606435250403)) (node (node (lf 100615582834823) (lf 3514795) (lf 100615582834823) (lf 100615582834823)) (node (lf 1396146124410372118) (lf 138548935098396) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 15906611405) (lf 1630362445917470794)) (node (node (lf 12953329821) (lf 3522881) (lf 12953329821) (lf 12953329821)) (node (lf 1531963) (lf 12483035194) (lf 1531963) (lf 1531963)) (lf 16443449557) (lf 132507057660081)) (node (node (lf 128654538793098) (lf 3375457) (lf 128654538793098) (lf 128654538793098)) (node (lf 16980123837) (lf 138551351017536) (lf 16980123837) (lf 16980123837)) (lf 1558296054712647754) (lf 139104933028053))) (node (node (node (lf 5301985297) (lf 1024097) (lf 5301985297) (lf 5301985297)) (node (lf 1548467) (lf 136349106503696) (lf 1548467) (lf 1548467)) (node (lf 109964519030918) (lf 16912449632) (lf 109964519030918) (lf 109964519030918)) (lf 958565)) (node (node (lf 6789122479188201341064) (lf 3440943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 13087653934) (lf 1515577) (lf 1515577)) (lf 53331750412305) (lf 129758144512170)) (node (node (lf 106113677861009) (lf 3359063) (lf 106113677861009) (lf 106113677861009)) (node (lf 1414162721943142426) (lf 12885450816) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16443416725) (lf 132506722107568)) (node (node (lf 11812593830) (lf 3457383) (lf 11812593830) (lf 11812593830)) (node (lf 106115490054320) (lf 16913031292) (lf 106115490054320) (lf 106115490054320)) (lf 1810525) (lf 136905641238745))) (node (node (node (lf 10403094675) (lf 991297) (lf 10403094675) (lf 10403094675)) (node (lf 2007225) (lf 10201333784) (lf 2007225) (lf 2007225)) (node (lf 15638143177) (lf 136355146301546) (lf 15638143177) (lf 15638143177)) (lf 1612345298024710182)) (node (node (lf 12550643867) (lf 3424567) (lf 12550643867) (lf 12550643867)) (node (lf 12416639129) (lf 138550143057966) (lf 12416639129) (lf 12416639129)) (lf 63228026216531) (lf 139104396091627)) (node (node (lf 127005875364007) (lf 3490135) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366643761306) (lf 12885639232) (lf 103366643761306) (lf 103366643761306)) (lf 1777753) (lf 134156727894194)) (node (node (lf 62126769446959) (lf 3457387) (lf 62126769446959) (lf 62126769446959)) (node (lf 680003) (lf 786518) (lf 680003) (lf 680003)) (lf 68725987057693) (lf 136905573990584)))) (node (node (node (node (lf 11208302727) (lf 139104664527037) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 3449251) (lf 1466419) (lf 1466419)) (node (lf 1745091) (lf 16643981402) (lf 1745091) (lf 1745091)) (lf 12986944727638820388896)) (node (node (lf 954848893111279762) (lf 3293443) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1396146674501828646) (lf 10469720092) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14832738507) (lf 136355683172466) (lf 14832738507) (lf 14832738507)) (lf 136905372803303)) (node (node (lf 10738679958) (lf 3473723) (lf 10738679958) (lf 10738679958)) (node (lf 16711688377) (lf 136351656640566) (lf 16711688377) (lf 16711688377)) (lf 14564368595) (lf 138554371817676)) (node (node (lf 58827831894059) (lf 3490139) (lf 58827831894059) (lf 58827831894059)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (lf 136903762026649) (lf 139104933028083))) (node (node (node (lf 13624369291) (lf 139104060407996) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 100065222246416) (lf 16308986035) (lf 16308986035)) (node (lf 116561924391106) (lf 16107044960) (lf 116561924391106) (lf 116561924391106)) (lf 128658297348290)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 101167352135846) (lf 12885426211) (lf 101167352135846) (lf 101167352135846)) (lf 1504246261309063238) (lf 1630362445917274154)) (node (node (lf 10805780625) (lf 3547567) (lf 10805780625) (lf 10805780625)) (node (lf 1414163272303001642) (lf 131953878499386) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 14564368533) (lf 132506990739664)) (node (node (lf 1433647) (lf 3514795) (lf 1433647) (lf 1433647)) (node (lf 139101174472861) (lf 1597536) (lf 139101174472861) (lf 139101174472861)) (lf 1558296054712647706) (lf 16980582645))) (node (node (node (lf 5301985291) (lf 1024065) (lf 5301985291) (lf 5301985291)) (node (lf 1466517) (lf 138548129792016) (lf 1466517) (lf 1466517)) (node (lf 14564270279) (lf 136354877866086) (lf 14564270279) (lf 14564270279)) (lf 1892455)) (node (node (lf 7969822190145161576596) (lf 3457327) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023607) (lf 11677728814) (lf 66524816023607) (lf 66524816023607)) (lf 132505178579089) (lf 129758144315562)) (node (node (lf 1368103) (lf 3408215) (lf 1368103) (lf 1368103)) (node (lf 102816351084699) (lf 13087801408) (lf 102816351084699) (lf 102816351084699)) (lf 1540279456911474758) (lf 1666395641519816754)) (node (node (lf 11745444006) (lf 3506535) (lf 11745444006) (lf 11745444006)) (node (lf 106115490054304) (lf 786510) (lf 106115490054304) (lf 106115490054304)) (lf 68725987057755) (lf 136905641107641))) (node (node (node (lf 14161191059) (lf 925793) (lf 14161191059) (lf 14161191059)) (node (lf 2007229) (lf 131951596797976) (lf 2007229) (lf 2007229)) (node (lf 1663051) (lf 138554169589866) (lf 1663051) (lf 1663051)) (lf 127558852821190)) (node (node (lf 12550627467) (lf 3506487) (lf 12550627467) (lf 12550627467)) (node (lf 16711622839) (lf 105565330604086) (lf 16711622839) (lf 16711622839)) (lf 50033618214931) (lf 132507057873101)) (node (node (lf 127005338427527) (lf 3539287) (lf 127005338427527) (lf 127005338427527)) (node (lf 102816283967642) (lf 12885688384) (lf 102816283967642) (lf 102816283967642)) (lf 66526963769431) (lf 134156727763122)) (node (node (lf 132504104607919) (lf 3482023) (lf 132504104607919) (lf 132504104607919)) (node (lf 1663171) (lf 16107044950) (lf 1663171) (lf 1663171)) (lf 139103053717661) (lf 136904768684216)))) (node (node (node (node (lf 11208417415) (lf 139104597410012) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 3187075) (lf 63225878470707) (lf 63225878470707)) (node (lf 1679561) (lf 16912449626) (lf 1679561) (lf 1679561)) (lf 1859683)) (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396146674501828630) (lf 10469769244) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14832771277) (lf 138554706460786) (lf 14832771277) (lf 14832771277)) (lf 136905372803273)) (node (node (lf 1318945) (lf 3506491) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 138550679928886) (lf 16711622809) (lf 16711622809)) (lf 14832804051) (lf 132507057856721)) (node (node (lf 129205167055019) (lf 3539291) (lf 129205167055019) (lf 129205167055019)) (node (lf 16980091067) (lf 133053792796736) (lf 16980091067) (lf 16980091067)) (lf 136903761928345) (lf 16712114419))) (node (node (node (lf 13624500363) (lf 1024121) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 105562780467216) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630279) (lf 16241279072) (lf 1630279) (lf 1630279)) (lf 133056343859394)) (node (node (lf 84628054252200188107210772) (lf 3490073) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101167352135830) (lf 100067235512366) (lf 101167352135830) (lf 101167352135830)) (lf 53331750412365) (lf 1630361895557480490)) (node (node (lf 12953329817) (lf 3178821) (lf 12953329817) (lf 12953329817)) (node (lf 1414163272303001626) (lf 136351925076026) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 16443482325) (lf 132506990739632)) (node (node (lf 1360113478899417126) (lf 3408231) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 16980091037) (lf 16107724912) (lf 16980091037) (lf 16980091037)) (lf 1558296054712582170) (lf 16712114389))) (node (node (node (lf 5301985287) (lf 991345) (lf 5301985287) (lf 5301985287)) (node (lf 2007219) (lf 105563317338136) (lf 2007219) (lf 2007219)) (node (lf 14564335817) (lf 138553901154406) (lf 14564335817) (lf 14564335817)) (lf 1612345848116297766)) (node (node (lf 1269787) (lf 3522863) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 131953073193006) (lf 66524279136281) (lf 66524279136281)) (lf 1728595) (lf 129207784521898)) (node (node (lf 56628540203047) (lf 3424599) (lf 56628540203047) (lf 56628540203047)) (node (lf 103366643826858) (lf 12885540928) (lf 103366643826858) (lf 103366643826858)) (lf 1540279456911474710) (lf 1666395090623021106)) (node (node (lf 1450033) (lf 3539303) (lf 1450033) (lf 1450033)) (node (lf 106115489988768) (lf 16643981390) (lf 106115489988768) (lf 106115489988768)) (lf 53332555816989) (lf 136905574121688))) (node (node (node (lf 12013756563) (lf 925761) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520901268) (lf 136349643374616) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 58829979639883) (lf 133057014022256) (lf 58829979639883) (lf 58829979639883)) (lf 127558852821158)) (node (node (lf 33537051025429) (lf 3522871) (lf 33537051025429) (lf 33537051025429)) (node (lf 136902151184567) (lf 12214452278) (lf 136902151184567) (lf 136902151184567)) (lf 63228026183699) (lf 139104127639757)) (node (node (lf 100067236438150) (lf 3391835) (lf 100067236438150) (lf 100067236438150)) (node (lf 1548349) (lf 12885729344) (lf 1548349) (lf 1548349)) (lf 53332287348761) (lf 1099011914909499570)) (node (node (lf 132503030849681) (lf 3391859) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728707) (lf 16643981398) (lf 1728707) (lf 1728707)) (lf 139103053652125) (lf 1121530463204868280)))))
set_option maxRecDepth 65536 in
private def p1640691 : Prog := (q (q (q (q (q (q (q (q (w 0x8ca195c1170219 0x92a138c271050a 0x8a4139424b845a 0xcb602b806e84e7) (w 0x942197c1bb0399 0x89c11d425184da 0x8ee1158246844f 0x992120c2890481)) (q (w 0x884165423b8476 0x85418943318592 0x8a61148234842b 0x95a115c22b0479) (w 0xa2c1294235850a 0x8de116823684a7 0xc42129c25304d5 0x2d616082dd016a))) (q (q (w 0x7ea12bc1e503f5 0x1f4079426b83ce 0xcce12082388517 0x97a19ac1e503b5) (w 0xcde12a825f8512 0x83e109820f0621 0xce610b821d0621 0xba219dc1c103a1)) (q (w 0xc42174c2dd0432 0x86e17482210436 0xba616082190589 0xc5219ec09d03f5) (w 0xc8218ac3090432 0xc8619c830d0432 0xce608b811b03a5 0xa9c18981790605)))) (q (q (q (w 0xa06142828082f3 0xa16048809901b1 0x9fa111c2870445 0xa2413742878512) (w 0xcfe0eb819b04fe 0x21c06683330155 0xd0614482308667 0xd0e16780650571)) (q (w 0x66a116c22d0491 0x374165419b80ae 0x6da06ec085010e 0xa6a006c00b001a) (w 0x28405a80b7009e 0xd0413f40a18622 0x92613e827a816b 0x9ee106809d040d))) (q (q (w 0x6b213ec087019d 0xa2413c41ad80ca 0x9fe072820a84f3 0xb5a144c1490219) (w 0x26c0fe43418026 0x26407b434583ee 0x88c127434781f2 0xbaa081c1030002)) (q (w 0x40a111c2130442 0x76a081c13d0272 0x8ac12d41398116 0x9b412d413d814e) (w 0x8fe126823e8457 0x2aa126c0b301f1 0x1c030424f847e 0x7ea12dc0ad015e))))) (q (q (q (q (w 0x79c09c42eb818a 0xd2604881da8273 0x24089426b84d6 0x7da089c19d033e) (w 0x794103434b834a 0xd3e0278168869b 0x4b2132c26d04c9 0x6940e643518222)) (q (w 0x2bc00380ac86a7 0x2b6080818e800f 0x48a07fc0ff0281 0x64c0f1412381fa) (w 0x3ee07d81028283 0x8ba000c2250001 0x9a4000410384da 0x636080818c8003))) (q (q (w 0xd42011c02301fd 0x2c035418f823e 0x64e02a81a080d7 0x9320d0c0e50419) (w 0x92412c41e380ee 0x4440c481550356 0x432112c13b023e 0x3da0bec17d02fe)) (q (w 0x7a40ed417f8102 0x3b402580f4845f 0x93604080f881db 0x3620aac11102a9) (w 0x2402f425980d6 0x44a004c19f033a 0x43202fc19d022a 0x3e208ac16702ca)))) (q (q (q (w 0x49c19540c98192 0x69c1a240f98292 0x7b405e81f882cf 0x7b4073820a833b) (w 0x55609d8154833f 0x76a134c0990411 0x432011c1d90046 0x7bc0fd426d837a)) (q (w 0x1860d2806083df 0x220f5c1eb0219 0x602195c1fd0182 0x2fc07a41098212) (w 0xd160928288817f 0xcaa1a8c04b01ed 0x4ec0ab432b834a 0x5ac19b815886ab))) (q (q (w 0x8ee11d80d082b3 0x7ea1abc0eb01e9 0x7b4105435983da 0x4ac104435b81d6) (w 0x46c0f9810d01d6 0x7e21aec1490566 0xd740e68203018a 0xae411082b106b6)) (q (w 0xaec10e82b70432 0x7040f542038426 0x69c075820d0416 0x7b40ff41eb8566) (w 0x7b4104435b818a 0x3ca1afc0eb06bb 0x3ac1af81c9018a 0x884158820306b6)))))) (q (q (q (q (q (w 0x87415b82190572 0x832101c2130576 0x52c0fc435b81d6 0xd6c0e0810d018a) (w 0xacc08b80f903d6 0x86415c82210562 0x84c15d821d056e 0x53c086435b8406)) (q (w 0x7ac07581270412 0x71e1598119038e 0x3140ff820501e5 0xd6c0e3835f0396) (w 0xae411082b10406 0xaec10e82b70432 0x7da0e3c2b50426 0x8220e5c20701f2))) (q (q (w 0x414141eb83d2 0x20e02880828003 0x3d20fbc09d03f1 0xe40b640838106) (w 0x80e00982ae83ff 0x76209ac1350675 0x36a0ecc14b028a 0x24c105420580ce)) (q (w 0xabe04680d68507 0x362159c0c301e9 0x3a407a42b7811e 0x36c00f80d681d3) (w 0xb2c032830a803f 0x824095818081b7 0x21c05242b98416 0xaee0098290814b)))) (q (q (q (w 0x9b219dc1dd061d 0x69c0e6426d8672 0x9ac0ec802286b7 0x74c09481c484d7) (w 0x44416c4129839e 0x26406b41c585c2 0x840ee41d38122 0xd7e02080d88043)) (q (w 0x3fa1b0c0910132 0x5dc15540ff828e 0x5ec183417582ea 0x3d20bac175054a) (w 0x70a0bdc0c501c6 0x82403381c38256 0x26c0e982a58416 0x3d404880d686c7))) (q (q (w 0x17403a436581ca 0x1d603381b680bb 0x5e20dbc1dd05cd 0x8415b417582ea) (w 0x8240e1820a8043 0x38c1b180f482f3 0x5f409381808387 0x46c0d44127829e)) (q (w 0x3ca0a7c1f903f6 0x49c106418181ca 0x39c10441278412 0x6ec10441a983da) (w 0xc4c10c8328856f 0x85416e420f841e 0x58414d42158446 0x57c188415d82ba))))) (q (q (q (q (w 0xa620aec15d053e 0x57417f82fb02c6 0x10c04b80ae82bb 0x7e40a5826c82c3) (w 0x2ba094c1fd0252 0x4040c8414b8112 0x64607e834482c7 0x65a010c08f0041)) (q (w 0x3ac079408f8312 0x2e407942238172 0x666088819884db 0x2ba039c05500e5) (w 0x16c0a742998126 0x3c034405b8162 0x3d2007c1b30362 0x3a20a7c0eb0172))) (q (q (w 0x6940fc40e98096 0xc46049825a8367 0xc3c181835505f5 0x6860dd81a08653) (w 0x45e08c811703f9 0x3cc10481c903f1 0x260d280088233 0x2d60ea80b500dd)) (q (w 0x46607581ed0231 0xc0a1a2c1e503f1 0x4621b1c2f5023e 0x94c0c24119818a) (w 0x616013815f06aa 0x8ba129c05101ed 0xaec17a4367811a 0x8540f6821a8577)))) (q (q (q (w 0xad402882ba86d3 0xda404e809b01ea 0x8ee11d816e86d7 0xdb617d821905fd) (w 0xbea175c1e705d5 0x244145436f8426 0x5dc0ff43718126 0x5060a1814086e7)) (q (w 0x50e16c822105f5 0x46417e821d05f5 0xdbc180814306da 0x7540a081d68287) (w 0x75605980ec8283 0x9a217ec0650199 0x6940ce42698136 0x6be13c81ae833b))) (q (q (w 0x73a0d6c11f0359 0x4440cd41298252 0x52408d81688337 0xa3a0a4c1fb03f2) (w 0x31c0fd41cf8682 0x96406b430183da 0x9660df811481af 0x73a1a0c1150601)) (q (w 0x13415d81c70442 0x10c0a5404d838e 0x52e05d814a839f 0x82c104812b0681) (w 0x6940fe412b85aa 0x1404a803286db 0x1601580070162 0x7f2003c213058d))))))) (q (q (q (q (q (q (w 0xae08a810d034e 0x96a019c3430635 0xcaa044c0890176 0xc0202fc1a500be) (w 0x52a04ac1a904b2 0x6bc118414b8052 0x66602b81988353 0xd20d7c1350681)) (q (w 0x45401581fb02a6 0x4c14a402b8182 0x2ec14c403585f2 0x4400c40bb8052) (w 0xd02008c031022a 0xc3409a801985da 0xad403c829100f6 0xc6110821b00ee))) (q (q (w 0x6e40dd81ad0615 0x68c1a48344826b 0x7940cd8199030e 0x6240d4806e82a7) (w 0x3a0ccc36300ca 0x15c0cc830b0376 0x32c15a8309015a 0xdac0e541a9861e)) (q (w 0x17c0b181bb065e 0x6a617681a9034a 0xc2c0da81250681 0x4d40318065069a) (w 0x9bc11b827900de 0xbb402b815304ee 0x4d616082f50606 0x4540e081cb06a5)))) (q (q (q (w 0x4d418481a50696 0x87c18681a903ca 0xb0417d82b505da 0x4d601882210436) (w 0x58c0cc805f0611 0xc3c15a82ed0616 0x54c056800e82a7 0x1820a9c1c10196)) (q (w 0x54c002c345000a 0x2c40158055033a 0x86c10f80c1061a 0x13401881350052) (w 0xae10a822105da 0x1e418681af0521 0xc6176807700f6 0x75c031803701b9))) (q (q (w 0x994143806f02e2 0x9dc13a826f046e 0x15c09d81890336 0x1841b3830e80c3) (w 0xc0c17d8309031a 0x31c1a240618616 0x17e02f81a502c6 0xbb4185836300c2)) (q (w 0xc3404a82f5056a 0xbb410a821f0062 0xb0401582cb056a 0xcfa018c21b0442) (w 0xb2a030c1110312 0x88401580310296 0x4ec04380608057 0xcd4049812a8063))))) (q (q (q (q (w 0xc4173821b03ca 0xaf402b82c9042a 0x63c0c181548063 0x66c13a82510456) (w 0xd9c17340798312 0x634018821500f2 0xb6415e82dd05c2 0xc617182db05ae)) (q (w 0x86c10e805f05c9 0xc416a82dd042a 0x3ea018c02b0562 0x5400b812f0262) (w 0x4200ac12d02d6 0x1bc022830100ee 0x6d403180690016 0x4c1478015023a))) (q (q (w 0x5cc11b825104ca 0x66c1a6827704ea 0x6ec0078187015a 0x85410d821d05ca) (w 0xb7415682df009a 0xc416d82d905aa 0xb8402b82d7038a 0x2e01582b1057a)) (q (w 0x2c10a80950435 0x2e018802b05aa 0x6940dd81cb065d 0x86c10e82e506d2) (w 0xb74018800b042a 0x7e2005c02b05aa 0x154030401183ce 0x2bc058813b010a)))) (q (q (q (w 0xb9c01482d905b6 0x2c10d80c105c2 0x8a00ac02b05ae 0x5412b81e502ca) (w 0x2c10d80c1042a 0x560c6802b05c6 0x5e0dd8089001d 0x2c400b80050159)) (q (w 0x85400a80c10052 0xac16e821d05ca 0x16026800b0436 0x85410e819d05c9) (w 0xac005800505ba 0x13c07a40058436 0x5602b808e8017 0xc6a00bc04f0565))) (q (q (w 0x8e18e83190232 0x24c015c09d03b5 0x1160d281928063 0x13610e82130645) (w 0x17e16680650631 0xa52029c0530499 0x4c0e340698426 0x1e610982f880df)) (q (w 0xd5c15d806900de 0x14e0028053038e 0x132034c3570009 0xc4a037c06900a6) (w 0x1bc03dc30d0422 0x14027805300d2 0x82a002c0050186 0x96a029c1ed0292)))))) (q (q (q (q (q (w 0x1a609c808b0316 0x38c05c81cf01e9 0xb44032831c80df 0xa4c00982f68113) (w 0x71c03e8346811f 0x30604b8282812b 0x47c01c80e10475 0x9941b940dd80ca)) (q (w 0x3460688137048e 0xb92070c1070211 0xbda07dc21d0442 0xc2a084c2f50432) (w 0x71c03280330432 0x86418140cb8196 0x1e417a411d860a 0x136026807a80f3))) (q (q (w 0xc9a03dc0c30515 0x874109831f0232 0x4ae06281ee8187 0x8ea096c13d02ad) (w 0x884187412f8072 0x86406183248263 0x3ec0d9821a8187 0x8541ae821a826b)) (q (w 0x4fc09080008273 0xdcc0b7814100b2 0x9cc1328281032e 0x62412282470486) (w 0xc4173808704fa 0x86c0f882e3031a 0xb7416982ad0402 0xa8c01c82e101be)))) (q (q (q (w 0x772000c21501de 0x6d4056806301a2 0xb6c01c80010362 0x7ec15181730322) (w 0x264077809304f6 0x7341ad81a3013a 0x3ec10a821b06a6 0x609c80df05ba)) (q (w 0x26413d80f903f5 0x85410d8059813a 0x522068c13905aa 0x415e80af0052) (w 0x264049827b0592 0x4e406880e7013a 0xcea000c2150436 0x55a014c1370276))) (q (q (w 0x8d407880cf0146 0x99c130824b045a 0x2ec160802903fe 0x1403f82910092) (w 0x87c18682fb0292 0x24c0b980df00ee 0x88415383030072 0xcc404c81fb02b6)) (q (w 0x82410380e702fa 0xd6c10a81d105da 0x4110821f061a 0x85410d81ed0436) (w 0x12613481168073 0x86c0248059024d 0x88401c82ed042a 0x89418440018002))))) (q (q (q (q (w 0xc2402280a88073 0x99c0878111047e 0x5cc013816b02b2 0x2f410580290582) (w 0xa605980990122 0x82c11280310261 0x5240ad8309031a 0x7b401481fb0366)) (q (w 0xbec10f830d005a 0x6ec18583630606 0x70400c829b0372 0x854000821f061a) (w 0x6617a82dd0436 0xd540c3822f05cd 0x98412482350356 0x4ec0db402984c6))) (q (q (w 0x47c014816b026e 0xb6c16b815f004e 0x82c15e817305b2 0x26404880bd052e) (w 0xb8c0dc821b018e 0x85400080fb0376 0xa61b480190442 0xb9c16d822505ad)) (q (w 0x63416c810d03b2 0x4d40ad81a705c2 0xda401481fb03f2 0xb540e081b90436) (w 0x407d81bb05c6 0x600c8221042a 0x2d200cc1250245 0x4b2014c057010e)))) (q (q (q (w 0x5cc0b6402d810e 0x27404981dc8063 0x12604c81f6808b 0x5a2008c0c50021) (w 0x38c0004059800a 0xa140dd806a80ff 0x3fa035c26903a6 0x8613f81dd0042)) (q (w 0x236072808d03d2 0xee01d828501d9 0x3ac05c828b0641 0xdc404b805b041e) (w 0x16e02180b9015e 0x16c0a780950099 0x374153405b80da 0xc0c185831305ea))) (q (q (w 0xd204ac1750596 0x4bc06f826d0102 0xc7404482ab023e 0x84c03c82d1060e) (w 0x2e40748175012a 0xd6037805b038e 0xc6c17f813b00c1 0x30c0848315060a)) (q (w 0xe418740618432 0xc0c18582fb05ea 0x724082811300c2 0xae40b180e10372) (w 0x25c04580c10412 0x2bc0ae8055010a 0x464021804b0162 0xd40a780eb0446)))))))) (q (q (q (q (q (q (w 0xd605c805b000a 0x53c0758161056d 0x72413640398172 0x7e40568311001e) (w 0x12e05c80690366 0x2740578043017d 0xe4107804b012e 0x2e402d806f006a)) (q (w 0x32c10c82ca806b 0x46403c40338066 0x3ac02940398212 0x16c0028321009a) (w 0xa4a002c0350172 0x201ac2910432 0x1400040438186 0xe601c8000800b))) (q (q (w 0x7fa010c0e50041 0x12e09d8355066e 0x8a029c0e3055d 0x8e00082190426) (w 0x172016c13b0059 0x10c187405580ce 0xa7c08c829c8087 0xa8402dc219043a)) (q (w 0x7a4010405d8426 0x3cc038828501aa 0x7a4152402181ca 0x394010807d00a6) (w 0x40407e80748043 0x3400c807480a7 0x3613f80e5040a 0x66072803d0409)))) (q (q (q (w 0x2b400c80550005 0x19c00f8053001a 0x1f401080e502f2 0x36402081c28007) (w 0xc03e80e5012e 0x3cc1b080f68007 0xa6a001c0e50006 0x6c012400d80ba)) (q (w 0x31404f401982a2 0xec06c80190037 0x20c0c0401981ca 0x46407280190122) (w 0x660cf800303da 0xafa00fc06b0641 0x141014021800a 0x1414680210006))) (q (q (w 0x5fc10b82c28043 0x1400c82c501ca 0x8601080510042 0x42201ec2190551) (w 0xc140bb81850266 0xec01e82190526 0xc40d0403b80b6 0x21406c80d7006e)) (q (w 0x4ec11f825f014e 0xca4181825d04aa 0x3940a1803b0142 0x14402380210006) (w 0x234021801902ba 0x9c02d829a8063 0x8601081430062 0x8601080190641))))) (q (q (q (q (w 0x3d400c8003003d 0x39400b80e50042 0x17c10e80da8007 0x660e380330232) (w 0x7e185821d0045 0x6416582130111 0x7c032806d0002 0x860bd80008033)) (q (w 0x40108365041d 0x132010c0630032 0x8e00c80010006 0xc61848213062d) (w 0xce14a82130521 0x400c8003041d 0xcc00980788033 0x464010803780a2))) (q (q (w 0x6600080230032 0x52006c00d0001 0xb0200ac32d04e2 0x32003c005000e) (w 0x4005c0270016 0x89c0558143000e 0x1c19680570466 0x31404b81b30062)) (q (w 0x403b8085041e 0x1400582e88043 0x46404881430002 0x2e00080190042) (w 0x8e0008119011d 0xbc17e803f01a5 0x8f411c81030482 0xa9c006815d014e)))) (q (q (q (w 0x11c074804f0142 0x8c10c82cb01ea 0xba404080850006 0x8408c8091000a) (w 0x2c0008019003e 0xc8406280828017 0x2e005806d0002 0x2c000809101e5)) (q (w 0xb2c10c82ce8017 0xb2c10982d08043 0x2e049800a8047 0x292017c0370001) (w 0x8a4113832d03c6 0x21c06682450486 0x10a01bc0570002 0x6401780370056))) (q (q (w 0x63406f80070016 0xae03f8023032a 0xac01881a50091 0x440b1402b841e) (w 0x2600281a50012 0x78401480d70045 0x10c0c4800b03f2 0x24018801f0022)) (q (w 0x314079807700da 0x1c000802b041e 0x7401240118032 0xbac00d81df028a) (w 0x68c00a804303ce 0x240c680310022 0x3cc07a8077009e 0x6403680c501d2)))))) (q (q (q (q (q (w 0x1c107801f0016 0xbc2004c02b0002 0x2005c2ed0432 0x2dc0164011802e) (w 0xba4006815d004e 0x4200ac0050286 0x2008c00101d6 0x754154401781d6)) (q (w 0x57400a804b005a 0xba40068143004e 0xd200ac001000a 0x6600082530026) (w 0x4c00c80810069 0x2408c80170002 0x5e4004c0390002 0x874176401983da))) (q (q (w 0x3ac00c401d85de 0x13400483210002 0x59c08640098012 0x6fc14440198256) (w 0x7e4104820b0236 0x406280eb03da 0xc1c1098302803f 0x4e0098038804b)) (q (w 0xa6176821305e5 0x6600081190032 0xca015c0c50001 0x7cc09480810026) (w 0x464014801903ea 0x41c1a740138002 0x6600080130216 0x4c0de806d001d)))) (q (q (q (w 0xac07a835f0012 0x641b680ad0002 0xac04e80f503ce 0x7e2007c0970002) (w 0x162009c00f0056 0x8c03f801b029a 0x8fc0558085010e 0x15c036835504ba)) (q (w 0x3c01581b30062 0x408c81a7000e 0x93a00cc01302b6 0x65c0ee8277010a) (w 0x9ac02c8187028a 0x6cc018805700da 0x464003800f0056 0x4c0d381a30002))) (q (q (w 0x10c00c80248037 0x50c00081190036 0x69c08580588033 0x32009c06d0026) (w 0x4c08a8143004e 0x46401480070032 0x3c01581fb0002 0xac1ac804c801f)) (q (w 0x134004801d003e 0x54010400f801e 0x5cc08e80110006 0x460f58043041a) (w 0x2419080170376 0x26007820f0002 0x10a007c0110001 0x7740138021005a))))) (q (q (q (q (w 0xba40a1800302ba 0x4740068001000a 0x2cc005810d028e 0xa2c04d83710382) (w 0x240e3800100f6 0x382001c00f0642 0x71c000807d06a2 0x82c00183210012)) (q (w 0x71c000828b0136 0x314001c3210012 0x13c0a440058002 0x4001820b01ea) (w 0x3ac002800303da 0x1610780038002 0x4002804f0191 0x3e03e804c8017))) (q (q (w 0x400481c70016 0x3c0e3400b8006 0x4600180010012 0x1c2009c0030099) (w 0x5600481c70022 0x14015833d01e5 0x240e3801300fa 0x1cc19940138002)) (q (w 0xac02280f2802f 0x419c8169028a 0x2c02680050026 0x5a008c0110006) (w 0x50c005800d004e 0x3cc06f807f0046 0x240e3802b000e 0x18c00280030002)))) (w 0x3c0088043002a 0x400481c70006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640691 : (runProg 5 (evenMask 217) (s1640691,get4 s1640691 0) p1640691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h64 h79 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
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
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3177,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1228,Z3837,Z1228,Z1228⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z4123 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R Z2377 u109 109) u112 112)⟩,⟨⟨(R u65 Z450 65),(R u64 (R u63 Z3274 63) 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z3939,Z1341,Z1341⟩,⟨Z1872,Z4163,Z1872,Z1872⟩,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u111 (R u79 Z754 79) 111),Z3591,(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1430,(R Z4041 u112 112),Z1430,Z1430⟩,(R (R Z2112 u107 107) u109 109),Z2793⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z3737,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1510,Z4073,Z1510,Z1510⟩,Z2233,Z2965⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3225 u125 125) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1262 90),Z3875,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u98 Z1736 98),(R Z4135 u112 112),(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2499⟩,⟨⟨(R u79 Z544 79),Z3335,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3959,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1943 98),Z4167,(R u98 Z1943 98),(R u98 Z1943 98)⟩,(R (R Z2696 u84 84) u114 114)⟩,⟨⟨Z791,Z3596,Z791,Z791⟩,⟨Z1439,Z4050,Z1439,Z1439⟩,(R u98 Z2154 98),Z2898⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z3756,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u90 Z1538 90),Z4077,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R (R Z2271 u107 107) u112 112),(R u90 Z2998 90)⟩⟩,⟨⟨⟨Z277,(R u64 (R u63 Z3266 63) 64),Z277,Z277⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z3909 u112 112),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1763,(R Z4139 u112 112),Z1763,Z1763⟩,(R (R Z2539 u81 81) u114 114)⟩,⟨⟨Z600,Z3538,Z600,Z600⟩,⟨(R (R Z1392 u95 95) u123 123),Z4019,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2016,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u79 Z811 79),Z3686,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R (R Z1471 u31 31) u61 61),Z4064,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u98 Z2161 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z3787,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R Z1627 u31 31),Z4100,(R Z1627 u31 31),(R Z1627 u31 31)⟩,(R (R Z2302 u47 47) u61 61),Z3071⟩⟩,⟨⟨⟨(R Z400 u71 71),(R u64 (R u63 Z3270 63) 64),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z3929 u107 107),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u98 Z1837 98),Z4158,(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z628,Z3574,Z628,Z628⟩,⟨(R u90 Z1421 90),Z4032,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2065,Z2753⟩,⟨⟨Z937,Z3721,Z937,Z937⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4068 u107 107),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R Z2196 u47 47) u59 59),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z1190,Z3803,Z1190,Z1190⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z4113 u103 103),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,Z2339,(R (R Z3119 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3220,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1231 u84 84) u86 86),Z3848,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z4124 u109 109) u112 112),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R u64 Z2452 64)⟩,⟨⟨(R u65 Z452 65),Z3317,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,Z3946,Z1344,Z1344⟩,⟨(R (R Z1900 u103 103) u109 109),Z4164,(R (R Z1900 u103 103) u109 109),(R (R Z1900 u103 103) u109 109)⟩,Z2647⟩,⟨⟨(R u111 (R u79 Z757 79) 111),Z3593,(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨(R u90 Z1432 90),Z4046,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u34 Z2125 34),(R (R Z2802 u86 86) u114 114)⟩,⟨⟨Z1023,Z3738,Z1023,Z1023⟩,⟨(R u90 Z1527 90),Z4074,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2242,(R Z2991 u26 26)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3226 u125 125) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),Z3881,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u98 Z1739 98),(R Z4136 u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2525⟩,⟨⟨Z546,Z3337,Z546,Z546⟩,⟨(R (R Z1367 u31 31) u59 59),Z3960,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R u98 Z1948 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u79 Z806 79),Z3619,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1447,(R Z4056 u112 112),Z1447,Z1447⟩,(R u98 Z2157 98),Z2901⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z3758,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u90 Z1539 90),Z4078,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R (R Z2297 u47 47) u61 61),Z3003⟩⟩,⟨⟨⟨(R u7 Z310 7),(R u64 (R u63 Z3267 63) 64),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3916,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z1794 u103 103) u107 107),(R Z4140 u112 112),(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z612,Z3539,Z612,Z612⟩,⟨Z1394,Z4021,Z1394,Z1394⟩,Z2020,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z820,Z3716,Z820,Z820⟩,⟨(R (R Z1473 u31 31) u61 61),Z4065,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u98 Z2163 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z3789,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4102,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2329,Z3111⟩⟩,⟨⟨⟨(R u65 Z437 65),(R u64 (R u63 Z3271 63) 64),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z3931 u112 112),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u98 Z1839 98),Z4160,(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u79 Z647 79),Z3575,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1423 90),Z4033,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2076,Z2781⟩,⟨⟨Z961,Z3722,Z961,Z961⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4069 u109 109),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2223,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z1191,Z3806,Z1191,Z1191⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z4115 u107 107) u112 112),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,Z2345,(R (R Z3120 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3221,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,Z3861,Z1235,Z1235⟩,⟨(R u98 Z1732 98),(R Z4131 u109 109),(R u98 Z1732 98),(R u98 Z1732 98)⟩,(R Z2457 u47 47)⟩,⟨⟨(R Z507 u66 66),Z3325,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z3951 u109 109),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1936 98),Z4165,(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2678⟩,⟨⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z3594,(R (R u79 (R Z771 u71 71) 79) u95 95),(R (R u79 (R Z771 u71 71) 79) u95 95)⟩,⟨(R u90 Z1433 90),Z4048,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u98 Z2145 98),(R (R Z2804 u86 86) u114 114)⟩,⟨⟨Z1038,Z3739,Z1038,Z1038⟩,⟨Z1530,Z4075,Z1530,Z1530⟩,Z2265,Z2992⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3227 u125 125) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),Z3901,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z4137 u112 112),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩,(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z565,Z3339,Z565,Z565⟩,⟨(R (R Z1389 u95 95) u123 123),Z3987,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R Z1979 u47 47) u55 55),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u79 Z808 79),Z3620,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R (R Z1469 u31 31) u61 61),Z4061,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u98 Z2158 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z1129,Z3763,Z1129,Z1129⟩,⟨Z1542,(R Z4086 u112 112),Z1542,Z1542⟩,(R (R Z2299 u47 47) u61 61),(R u90 Z3004 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u64 (R u63 Z3268 63) 64),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3917,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u98 Z1827 98),Z4156,(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2594⟩,⟨⟨Z614,Z3540,Z614,Z614⟩,⟨Z1401,(R Z4025 u112 112),Z1401,Z1401⟩,Z2053,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z917,Z3718,Z917,Z917⟩,⟨Z1490,Z4066,Z1490,Z1490⟩,(R (R Z2191 u47 47) u59 59),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z3791,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z4105 u103 103) u112 112),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2332,Z3113⟩⟩,⟨⟨⟨(R u65 Z441 65),(R u64 (R u63 Z3272 63) 64),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3936,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1852,Z4161,Z1852,Z1852⟩,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u79 Z658 79),Z3578,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1424 90),Z4035,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2077,Z2782⟩,⟨⟨Z962,Z3724,Z962,Z962⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4070 u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2229,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z1217,Z3830,Z1217,Z1217⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z4120 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2374,(R (R Z3122 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z3224 u125 125) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,Z3866,Z1248,Z1248⟩,⟨(R u98 Z1735 98),(R Z4132 u109 109),(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2488⟩,⟨⟨Z522,Z3333,Z522,Z522⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z3952 u112 112),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1942 98),Z4166,(R u98 Z1942 98),(R u98 Z1942 98)⟩,Z2690⟩,⟨⟨Z777,Z3595,Z777,Z777⟩,⟨(R u90 Z1436 90),Z4049,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u98 Z2148 98),Z2897⟩,⟨⟨Z1064,Z3741,Z1064,Z1064⟩,⟨(R u90 Z1533 90),Z4076,(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2269,(R u90 Z2995 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u64 (R u63 Z3265 63) 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,Z3903,Z1280,Z1280⟩,⟨Z1746,(R Z4138 u112 112),Z1746,Z1746⟩,(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z588,Z3437,Z588,Z588⟩,⟨(R (R Z1390 u95 95) u123 123),Z4017,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z2013,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u79 Z809 79),Z3632,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R (R Z1470 u31 31) u61 61),Z4063,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u98 Z2160 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R (R Z1151 u31 31) u55 55),Z3786,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u90 Z1545 90),Z4096,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R (R Z2300 u47 47) u61 61),(R u90 Z3007 90)⟩⟩,⟨⟨⟨(R u7 Z319 7),(R u64 (R u63 Z3269 63) 64),(R u7 Z319 7),(R u7 Z319 7)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3925,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u98 Z1836 98),Z4157,(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z618,Z3543,Z618,Z618⟩,⟨Z1404,Z4030,Z1404,Z1404⟩,Z2064,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z935,Z3719,Z935,Z935⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4067 u103 103),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2193 u47 47) u59 59),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z1182,Z3792,Z1182,Z1182⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4112 u103 103),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2333,(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R u64 (R u63 Z3273 63) 64),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1337 90),Z3938,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1866,Z4162,Z1866,Z1866⟩,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z677,Z3579,Z677,Z677⟩,⟨Z1427,(R Z4038 u103 103),Z1427,Z1427⟩,Z2083,Z2787⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z3735,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1500,Z4071,Z1500,Z1500⟩,Z2230,(R Z2962 u123 123)⟩,⟨⟨Z1218,Z3835,Z1218,Z1218⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z4122 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2375,(R Z3123 u128 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640691 ok1640691)
