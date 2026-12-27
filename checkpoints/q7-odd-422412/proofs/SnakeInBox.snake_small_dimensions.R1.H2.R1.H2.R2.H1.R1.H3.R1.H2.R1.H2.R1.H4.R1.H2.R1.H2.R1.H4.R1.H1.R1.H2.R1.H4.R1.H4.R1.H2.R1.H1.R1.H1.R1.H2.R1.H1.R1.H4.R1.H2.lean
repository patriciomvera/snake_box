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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351656640566) (lf 155655) (lf 155655)) (lf 133602810945683) (lf 9003002018649834406036) (lf 136905573990584)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614182553) (lf 121510733439131) (lf 3440927)) (node (lf 50029725442059) (lf 1728707) (lf 15101321433) (lf 3342691)) (node (lf 1008911880251736208) (lf 15906480331) (lf 15906480301) (lf 126454038577176))) (node (node (node (lf 1630343) (lf 12885450816) (lf 1630343) (lf 1630343)) (lf 12416622771) (lf 999917878962176150) (lf 1711436585663037532)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (lf 16845856923) (lf 68725718605901) (lf 3359035)) (node (lf 120407060603019) (lf 56630687948871) (lf 958565) (lf 3408249)) (node (lf 15503646889) (lf 53331750412305) (lf 1666395641519685682) (lf 15369207836))) (node (node (node (lf 918828891648401546) (lf 14630469699) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416639155) (lf 66526963769417) (lf 2056415)) (node (node (lf 87421443301511) (lf 136355146301546) (lf 87421443301511) (lf 87421443301511)) (lf 103916399665309) (lf 139103053766813) (lf 3293509)) (node (lf 10478164998020038606860) (lf 14564270279) (lf 66527500754985) (lf 86871082516496)) (node (lf 1925293) (lf 120410953392339) (lf 68727329415253) (lf 10604027934))) (node (node (node (lf 1812111379) (lf 14630469710) (lf 1812111379) (lf 1812111379)) (lf 66524279021593) (lf 123709622395033) (lf 3244303)) (node (lf 1253401) (lf 9298023808193998979228) (lf 15101321375) (lf 3293529)) (node (lf 12953313433) (lf 129207314784459) (lf 7181459531) (lf 136349106503696)) (node (lf 15906218125) (lf 5973385299) (lf 9298276040563618513076) (lf 16241279011)))) (node (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (lf 133603213598867) (lf 1540279456911474710) (lf 16980599019)) (node (node (lf 10182981059645284720658) (lf 15369715802) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9150418326558640242840) (lf 9224371956933029675210) (lf 3195173)) (node (lf 50029859659787) (lf 1646787) (lf 15101272273) (lf 3309933)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 843855) (lf 138548666662936))) (node (node (node (lf 1138699) (lf 119859653066816) (lf 1138699) (lf 1138699)) (lf 12685090997) (lf 1777753) (lf 139105067245805)) (node (node (lf 30238650327059) (lf 15705350250) (lf 30238650327059) (lf 30238650327059)) (lf 35738222026797) (lf 68725987057741) (lf 3522875)) (node (lf 102815008776331) (lf 127008023060679) (lf 2007269) (lf 3539321)) (node (lf 15503646855) (lf 14027432081) (lf 134706483716275) (lf 136349911810076))) (node (node (node (lf 5301854225) (lf 1876163) (lf 5301854225) (lf 5301854225)) (lf 35737953558581) (lf 123709622509781) (lf 3195139)) (node (node (lf 118207768879239) (lf 138555109113976) (lf 118207768879239) (lf 118207768879239)) (lf 139100906021021) (lf 123709890863261) (lf 3342663)) (node (lf 1302559) (lf 15638077641) (lf 15638257833) (lf 105562780467216)) (node (lf 1925259) (lf 120410819158163) (lf 112434676557187076642734132) (lf 133051511095326))) (node (node (node (lf 5570224147) (lf 15435874382) (lf 5570224147) (lf 5570224147)) (lf 106115288719529) (lf 8265118743802991411352) (lf 3211543)) (node (lf 10330573028832560988168) (lf 175926223011896) (lf 1008928926708973726) (lf 3490139)) (node (lf 10537345169) (lf 1679437) (lf 15906726091) (lf 10200834072)) (node (lf 63225878454323) (lf 5973385237) (lf 2039929) (lf 105565330604086)))) (node (node (node (node (lf 106662426919046) (lf 123157785346106) (lf 106662426919046) (lf 106662426919046)) (lf 1089973376620322962) (lf 119311441748167) (lf 16846315739)) (node (node (lf 99516339626131) (lf 136354072559706) (lf 99516339626131) (lf 99516339626131)) (lf 33539064487963) (lf 9224362949183415074970) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 1482925) (lf 663631) (lf 15839592656) (lf 102265050841116))) (node (node (node (lf 614411) (lf 128655746220096) (lf 614411) (lf 614411)) (lf 16443154581) (lf 53332287348809) (lf 139104664527037)) (node (node (lf 47830836371463) (lf 16644874360) (lf 47830836371463) (lf 47830836371463)) (lf 68723839311925) (lf 105181121531399715324264476) (lf 3440961)) (node (lf 120409073868939) (lf 1035937878814244998) (lf 6913024071) (lf 3391869)) (node (lf 3288670217) (lf 1008921229187940496) (lf 1126034063570518194) (lf 102265185058846))) (node (node (node (lf 1187857) (lf 15705071722) (lf 1187857) (lf 1187857)) (lf 66524816023607) (lf 136904298930391) (lf 3293443)) (node (lf 118209782145171) (lf 139101174472877) (lf 9298167940976811344076) (lf 3277139)) (node (lf 14966579355) (lf 15638012041) (lf 16712016041) (lf 117657408552976)) (node (lf 4094042157) (lf 133605092909203) (lf 139104664576213) (lf 12482723875))) (node (node (node (lf 12013707411) (lf 16912449614) (lf 12013707411) (lf 12013707411)) (lf 136901614297257) (lf 1794139) (lf 3522841)) (node (lf 119309428007061) (lf 12953551032) (lf 1585320401323098192) (lf 3375457)) (node (lf 15100780689) (lf 5167996941) (lf 13429720636300764741676) (lf 10201096216)) (node (lf 92484965266054652776169490) (lf 14832804051) (lf 1693419988130136120) (lf 117659958689846)))) (node (node (node (node (lf 581639) (lf 128655343566906) (lf 581639) (lf 581639)) (lf 3825639445) (lf 122609976631495) (lf 16846119099)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 172627285393434) (lf 53332555817037) (lf 3408183)) (node (lf 120407194837147) (lf 1876181) (lf 1089999767986790594) (lf 3309941)) (node (lf 1499305) (lf 647239) (lf 1990771) (lf 10469621788))) (node (node (node (lf 13624369291) (lf 639043) (lf 13624369291) (lf 13624369291)) (lf 170428060852274) (lf 48934106505241) (lf 1139548161054703804)) (node (node (lf 84023517546404981246148614) (lf 133056342933606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 106115557187765) (lf 139103053766869) (lf 3178821)) (node (lf 8043618171440365453450) (lf 7047094345) (lf 15504007367) (lf 3539325)) (node (lf 1908905) (lf 63228026216531) (lf 1126033512673722546) (lf 10603839518))) (node (node (node (lf 14026940553) (lf 16644595832) (lf 14026940553) (lf 14026940553)) (lf 66524816023605) (lf 136904298930389) (lf 3514795)) (node (lf 118209782145159) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 3424599)) (node (lf 10671595665) (lf 58829979639883) (lf 1925227) (lf 15369109520)) (node (lf 7315234829) (lf 8929188018558074372242) (lf 139104933028021) (lf 14630469667))) (node (node (node (lf 14161207443) (lf 15369683030) (lf 14161207443) (lf 14161207443)) (lf 136901614280857) (lf 1558296054712582170) (lf 3490077)) (node (lf 32437673631771) (lf 680003) (lf 1585320401323098192) (lf 3514795)) (node (lf 15101075609) (lf 7315628109) (lf 139104127639757) (lf 119856968712216)) (node (lf 100617462112403) (lf 16443449557) (lf 136905641107641) (lf 15369420854))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550679928886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816619585683) (lf 1761367) (lf 136904768684216)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 7084382990303170461848) (lf 121510733373595) (lf 3490079)) (node (lf 50031738724379) (lf 1859779) (lf 15101321425) (lf 3211625)) (node (lf 1008911880251703440) (lf 14832771277) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 9740205152083120300038) (lf 13087801408) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12685058227) (lf 972895731106496662) (lf 1711436585663037500)) (node (node (lf 47830836387863) (lf 15435874405) (lf 47830836387863) (lf 47830836387863)) (lf 1126003273486450842) (lf 68725718605853) (lf 3391803)) (node (lf 120409073885339) (lf 47834057990151) (lf 1876195) (lf 3424633)) (node (lf 1499271) (lf 53331750395921) (lf 1666395090623021106) (lf 126454307012636))) (node (node (node (lf 2080514059) (lf 14631329882) (lf 2080514059) (lf 2080514059)) (lf 101717107957911) (lf 53332287234073) (lf 2048222)) (node (node (lf 100615985504407) (lf 138554169589866) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021045) (lf 139103322218709) (lf 3342661)) (node (lf 12684861595) (lf 15638012103) (lf 13282128667113555558440) (lf 9663963152)) (node (lf 15772115117) (lf 133605092925651) (lf 68727329415221) (lf 15369224222))) (node (node (node (lf 3422724115) (lf 15033172046) (lf 3422724115) (lf 3422724115)) (lf 106115288719541) (lf 136904298930329) (lf 3178773)) (node (lf 31337759301653) (lf 1581121) (lf 14967070935) (lf 3359067)) (node (lf 15100797081) (lf 129207314768011) (lf 138004616012003) (lf 138548129792016)) (node (lf 35737416605713) (lf 6241820755) (lf 9150688575524852891828) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 12482887738) (lf 1204363) (lf 1204363)) (lf 837769598330101906) (lf 1540279456911376406) (lf 16980599003)) (node (node (lf 10182981059645553156114) (lf 126458467762266) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9150449853405433495704) (lf 8191345281055680184474) (lf 3227941)) (node (lf 50031738740763) (lf 1679555) (lf 1013431976714764496) (lf 3342701)) (node (lf 1417385) (lf 15906480269) (lf 15906709713) (lf 86871887822876))) (node (node (node (lf 106507) (lf 123158187999296) (lf 106507) (lf 106507)) (lf 12416622741) (lf 53332287348821) (lf 139105067180253)) (node (node (lf 47830836371475) (lf 16241279077) (lf 47830836371475) (lf 47830836371475)) (lf 35738222026781) (lf 53332555702301) (lf 3350935)) (node (lf 120407194820747) (lf 127007083520135) (lf 1892455) (lf 3187075)) (node (lf 126456052383878) (lf 15101206729) (lf 134706483585203) (lf 138548935098396))) (node (node (node (lf 5301854219) (lf 15435874371) (lf 5301854219) (lf 5301854219)) (lf 66524279136309) (lf 136903762043093) (lf 3227907)) (node (lf 118209782161559) (lf 106115557138589) (lf 139103322218653) (lf 3162443)) (node (lf 2080595991) (lf 14027399305) (lf 136904835915977) (lf 9664225296)) (node (lf 15772115083) (lf 133604958691475) (lf 139104933028083) (lf 136350046027806))) (node (node (node (lf 3422773267) (lf 15704342606) (lf 3422773267) (lf 3422773267)) (lf 106115288719513) (lf 9150593986187843240088) (lf 3277079)) (node (lf 10268893333) (lf 175926223011888) (lf 1843297) (lf 3539291)) (node (lf 12953297049) (lf 5436448843) (lf 1126029664987136202) (lf 100065759117336)) (node (lf 32439284424723) (lf 6241820693) (lf 66528305946681) (lf 12214362166)))) (node (node (node (node (lf 73735) (lf 12483076154) (lf 73735) (lf 73735)) (lf 1482805) (lf 122610110881991) (lf 16846315707)) (node (node (lf 117110136283283) (lf 138553095848026) (lf 117110136283283) (lf 117110136283283)) (lf 172627352576050) (lf 9224371956382669815962) (lf 3162419)) (node (lf 87421711769747) (lf 1876169) (lf 133606435250403) (lf 3424627)) (node (lf 1876141) (lf 5302214727) (lf 1933520) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 133053792796736) (lf 5033385995) (lf 5033385995)) (lf 9002857885867424759956) (lf 66526963769431) (lf 139104664395965)) (node (node (lf 47832447049751) (lf 16912449637) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311917) (lf 123709890978005) (lf 3506497)) (node (lf 6862900449933387776138) (lf 1646665) (lf 128108608643271) (lf 3416479)) (node (lf 7046832169) (lf 1728595) (lf 1126034063570387122) (lf 105563719991326))) (node (node (node (lf 5436219409) (lf 16241279043) (lf 5436219409) (lf 5436219409)) (lf 66524279136297) (lf 136903762043081) (lf 3326211)) (node (lf 100615985488007) (lf 139101174472861) (lf 8265136760400524181660) (lf 3342675)) (node (lf 14966579351) (lf 1663051) (lf 15638012073) (lf 119856431841296)) (node (lf 3288702989) (lf 133605361344659) (lf 139104664576181) (lf 1597475))) (node (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (lf 136901614297241) (lf 51133398212635) (lf 3244315)) (node (lf 14564139161) (lf 1597507) (lf 193520556802136) (lf 3408225)) (node (lf 15101075613) (lf 6241787981) (lf 16980484331) (lf 13087473688)) (node (lf 92487031301390908245950482) (lf 16443416787) (lf 1693419987324829752) (lf 119858981978166)))) (node (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 7852204085) (lf 122609976631447) (lf 9298289549712696230074)) (node (node (lf 1237015) (lf 128657893703776) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 68725987057755) (lf 3424567)) (node (lf 102814874558611) (lf 1026937276964864194) (lf 827491) (lf 3342709)) (node (lf 1384583) (lf 1712209) (lf 64329148424243) (lf 117658213859356))) (node (node (node (lf 1663115) (lf 1597518) (lf 1663115) (lf 1663115)) (lf 1396146674501828630) (lf 66526426882073) (lf 1139548161054572732)) (node (node (lf 87421443301523) (lf 136354877866086) (lf 87421443301523) (lf 87421443301523)) (lf 106115557187757) (lf 121510733455517) (lf 3195205)) (node (lf 1286173) (lf 5436416009) (lf 127558852821190) (lf 3383707)) (node (lf 15637881001) (lf 63228026183699) (lf 2007157) (lf 117658348077086))) (node (node (node (lf 114358941221000) (lf 16912449603) (lf 114358941221000) (lf 114358941221000)) (lf 35737953443865) (lf 123709622493337) (lf 3547567)) (node (lf 6715326495144419672198) (lf 9298023808194401697948) (lf 9298167940976408625308) (lf 3490135)) (node (lf 12953313437) (lf 50033081278475) (lf 7315742819) (lf 126453501706256)) (node (lf 1548461) (lf 8929206032956583854226) (lf 136905641074869) (lf 15033172003))) (node (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 106115288604825) (lf 1558295504352788506) (lf 3522845)) (node (lf 50029859676187) (lf 811075) (lf 123710025212121) (lf 3539297)) (node (lf 15101075601) (lf 7315496973) (lf 139104127639725) (lf 123155503644696)) (node (lf 133602945179827) (lf 16443482325) (lf 136904835801273) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (lf 133603213631667) (lf 48934106587159) (lf 1121530463204868280)) (node (node (lf 15944596496403) (lf 123159932829786) (lf 15944596496403) (lf 15944596496403)) (lf 9150449853405433594024) (lf 122610245066955) (lf 3522847)) (node (lf 32437673615379) (lf 630857) (lf 123709890961617) (lf 3309929)) (node (lf 417827) (lf 15906513101) (lf 876647) (lf 133051108442136))) (node (node (node (lf 900812294115631238) (lf 12885540928) (lf 900812294115631238) (lf 900812294115631238)) (lf 12148170901) (lf 999917878962077846) (lf 1711436585662906428)) (node (node (lf 47830433718279) (lf 15436914790) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 68725987057749) (lf 3440955)) (node (lf 102815008776339) (lf 56630687883271) (lf 1908965) (lf 3449251)) (node (lf 1892535) (lf 53331750363153) (lf 138005152948435) (lf 128653330300956))) (node (node (node (lf 5301739531) (lf 15033172035) (lf 5301739531) (lf 5301739531)) (lf 101167352135830) (lf 66526963769369) (lf 3162371)) (node (node (lf 118208171548823) (lf 136355683172466) (lf 118208171548823) (lf 118208171548823)) (lf 103916399599773) (lf 123709890928797) (lf 3162439)) (node (lf 14832607389) (lf 13490512009) (lf 16712016103) (lf 100065222246416)) (node (lf 1532043) (lf 118211795902611) (lf 112434528969722038816768052) (lf 126454441230366))) (node (node (node (lf 5570207763) (lf 827470) (lf 5570207763) (lf 5570207763)) (lf 101717107974297) (lf 136903761928345) (lf 3277077)) (node (lf 48932092846103) (lf 35738222010417) (lf 14967070879) (lf 3391835)) (node (lf 12953313425) (lf 981896882577490058) (lf 15906726115) (lf 85772107743256)) (node (lf 35737416572945) (lf 7852433491) (lf 9298262528114529304756) (lf 16912449571)))) (node (node (node (node (lf 1597579) (lf 117660227125306) (lf 1597579) (lf 1597579)) (lf 1089973376620331187) (lf 1540278906820018198) (lf 16980598971)) (node (node (lf 99516071190675) (lf 128657491050586) (lf 99516071190675) (lf 99516071190675)) (lf 9150449853405299277976) (lf 9224371956933029675162) (lf 3260709)) (node (lf 50031738707979) (lf 1745091) (lf 1859683) (lf 3285391)) (node (lf 1482921) (lf 5436465227) (lf 15839592656) (lf 10469269532))) (node (node (node (lf 5033271307) (lf 15369502784) (lf 5033271307) (lf 5033271307)) (lf 16443187381) (lf 66526426882133) (lf 139105067180221)) (node (node (lf 47832446984211) (lf 16242221170) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311931) (lf 68725987057693) (lf 3375425)) (node (lf 120409073901723) (lf 127008023044231) (lf 7047274595) (lf 3219847)) (node (lf 1384489) (lf 14027399313) (lf 138005018468531) (lf 10603487262))) (node (node (node (lf 5301854215) (lf 15436636262) (lf 5301854215) (lf 5301854215)) (lf 35737953558569) (lf 119311441764505) (lf 3260675)) (node (lf 100615985488019) (lf 139101174472885) (lf 139103053717661) (lf 3342667)) (node (lf 157232243359766) (lf 15638143177) (lf 136904835915945) (lf 13087408144)) (node (lf 128655344107658) (lf 133605361377491) (lf 136905641320661) (lf 138549069316126))) (node (node (node (lf 5570256915) (lf 16241279054) (lf 5570256915) (lf 5570256915)) (lf 136902151184567) (lf 9150593986187843141784) (lf 3375385)) (node (lf 12416393367) (lf 175926222979120) (lf 53332555800657) (lf 3244381)) (node (lf 15100780697) (lf 6241755211) (lf 1941613) (lf 102264782405656)) (node (lf 63225878470707) (lf 7852433429) (lf 1693419988130267224) (lf 13087719478)))) (node (node (node (node (lf 4764803079) (lf 15369453626) (lf 4764803079) (lf 4764803079)) (lf 3825639475) (lf 122610110881943) (lf 16846250203)) (node (node (lf 99516339658901) (lf 15033213024) (lf 99516339658901) (lf 99516339658901)) (lf 1414163272303001626) (lf 1810525) (lf 3277107)) (node (lf 87421711769739) (lf 1745101) (lf 1053968771944571074) (lf 3506547)) (node (lf 1876149) (lf 5302214727) (lf 1900752) (lf 10469531676))) (node (node (node (lf 1155211) (lf 136352327729216) (lf 1155211) (lf 1155211)) (lf 1499191) (lf 53332287348761) (lf 139104127525053)) (node (node (lf 47832446984199) (lf 16913309820) (lf 47832446984199) (lf 47832446984199)) (lf 68723839311901) (lf 123709890977997) (lf 3522881)) (node (lf 8043618172539944263826) (lf 5436416071) (lf 15638257891) (lf 3441021)) (node (lf 7046897705) (lf 50033618231379) (lf 1099011914909499570) (lf 10603749406))) (node (node (node (lf 44533509398537) (lf 16241942642) (lf 44533509398537) (lf 44533509398537)) (lf 66524279136281) (lf 119311441666201) (lf 3350935)) (node (lf 118208171532423) (lf 139100905971869) (lf 9298167940976811344028) (lf 3359063)) (node (lf 122056462254230) (lf 50033081294923) (lf 136904835670185) (lf 123154966773776)) (node (lf 7315267629) (lf 8929206034056162730178) (lf 134706483601589) (lf 639011))) (node (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 106115288703129) (lf 1558296054712647754) (lf 3375389)) (node (lf 7969822186296669536392) (lf 581699) (lf 193520556802128) (lf 3440993)) (node (lf 12953264273) (lf 7315529805) (lf 15906726093) (lf 10201186328)) (node (lf 92487031319405306755432466) (lf 14295916693) (lf 136905641238745) (lf 123157516910646)))) (node (node (node (node (lf 1237127) (lf 136351925076026) (lf 1237127) (lf 1237127)) (lf 4094074901) (lf 999917878962176198) (lf 2072701)) (node (node (lf 17044108140563) (lf 133055940280416) (lf 17044108140563) (lf 17044108140563)) (lf 12685107355) (lf 53332555816989) (lf 3506487)) (node (lf 120407060603027) (lf 1630279) (lf 860261) (lf 3252619)) (node (lf 1892521) (lf 53331750412365) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 15944059559947) (lf 14362001475) (lf 15944059559947) (lf 15944059559947)) (lf 170428060852246) (lf 66526963769429) (lf 1139548160517701820)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 106115557187741) (lf 139103053766861) (lf 3227973)) (node (lf 51131384569883) (lf 7047159881) (lf 1908841) (lf 83572547584016)) (node (lf 1532077) (lf 102158438002440724053245970) (lf 68727597867123) (lf 119857371365406))) (node (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 66524816023593) (lf 136903762026649) (lf 3383707)) (node (lf 7895918115861830975622) (lf 9298023808194401632412) (lf 15101321435) (lf 3539287)) (node (lf 15100797085) (lf 58829979607051) (lf 7315742795) (lf 128652524994576)) (node (lf 1941677) (lf 8929206034056095482002) (lf 139104664330421) (lf 15435874339))) (node (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (lf 136902151184553) (lf 122610379350227) (lf 3359007)) (node (lf 32437539397651) (lf 1630403) (lf 15101321437) (lf 3228003)) (node (lf 864778000343957648) (lf 14027432139) (lf 16980484301) (lf 10201374744)) (node (lf 102816485367955) (lf 14832803989) (lf 136905574121688) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 133602945163411) (lf 1540279456911474758) (lf 16980599027)) (node (node (lf 46731190542357) (lf 14630559834) (lf 46731190542357) (lf 46731190542357)) (lf 9150449853405433594008) (lf 122610245066907) (lf 3178789)) (node (lf 32437673615371) (lf 11953940565911115726914) (lf 15101305041) (lf 3244397)) (node (lf 811043) (lf 14027432077) (lf 876623) (lf 136349643374616))) (node (node (node (lf 900812294652502150) (lf 117660629778496) (lf 900812294652502150) (lf 900812294652502150)) (lf 16443154611) (lf 999917328870719638) (lf 1711436585126035516)) (node (node (lf 47832447000599) (lf 15704342629) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026805) (lf 53332555767837) (lf 3506491)) (node (lf 120407194820755) (lf 98531217785703672605851654) (lf 1941733) (lf 3506553)) (node (lf 1892487) (lf 15101206733) (lf 134706483716307) (lf 133051376877596))) (node (node (node (lf 5301739527) (lf 15033983072) (lf 5301739527) (lf 5301739527)) (lf 1515577) (lf 103972048106303450790821912) (lf 3187075)) (node (node (lf 100615582834823) (lf 138554706460786) (lf 100615582834823) (lf 100615582834823)) (lf 139100906021037) (lf 139103322218701) (lf 3211591)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 15638257865) (lf 102264245534736)) (node (lf 1925307) (lf 133605361361107) (lf 112434676543674628493180980) (lf 128653464518686))) (node (node (node (lf 1812127763) (lf 1876046) (lf 1812127763) (lf 1812127763)) (lf 136901614297269) (lf 9150593986187843240136) (lf 3293461)) (node (lf 10330573028832560988180) (lf 1441187618913452080) (lf 14967038111) (lf 3440987)) (node (lf 15101075615) (lf 1053954476615417994) (lf 16846266603) (lf 86871619387416)) (node (lf 1466419) (lf 6241853525) (lf 9298276040562678857908) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 1089973376486105234) (lf 122610110882003) (lf 16846315755)) (node (node (lf 117108257235091) (lf 133055537627226) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 9224371956933029609626) (lf 3309861)) (node (lf 85231410240267290920763402) (lf 1679561) (lf 63229100089443) (lf 3359091)) (node (lf 1876137) (lf 5436465223) (lf 1933544) (lf 100066027552796))) (node (node (node (lf 221195) (lf 126456722931776) (lf 221195) (lf 221195)) (lf 16443220149) (lf 48934106603545) (lf 139104664527069)) (node (node (lf 30238650327047) (lf 16643981413) (lf 30238650327047) (lf 30238650327047)) (lf 68723570860061) (lf 105180088500219139439820828) (lf 3408193)) (node (lf 120409073868947) (lf 963880284776317062) (lf 7047274567) (lf 3375485)) (node (lf 3825606697) (lf 15101206673) (lf 1126034063570518226) (lf 100066161770526))) (node (node (node (lf 1216014781417340934) (lf 15704342595) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 35737953558553) (lf 123709622509769) (lf 3285391)) (node (lf 118208171532435) (lf 106115557073053) (lf 139103053652125) (lf 3162451)) (node (lf 10671579287) (lf 14564270217) (lf 16712016073) (lf 9664315408)) (node (lf 1417261) (lf 120410953375891) (lf 136905641320629) (lf 12214255651))) (node (node (node (lf 10134659219) (lf 16643981390) (lf 10134659219) (lf 10134659219)) (lf 101717107875993) (lf 9150593986187708924056) (lf 3490073)) (node (lf 14563877015) (lf 12953559225) (lf 1585320401323098192) (lf 3318163)) (node (lf 12953297041) (lf 7315497035) (lf 68726792478765) (lf 105563317338136)) (node (lf 63225878437907) (lf 14564368595) (lf 1693419988130267192) (lf 12214452278)))) (node (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (lf 7852171315) (lf 119311441649815) (lf 16846250171)) (node (node (lf 117110136316053) (lf 15369764960) (lf 117110136316053) (lf 117110136316053)) (lf 172627352576026) (lf 53332555817045) (lf 3359031)) (node (lf 102815008792731) (lf 1876173) (lf 1089997568963535042) (lf 3539315)) (node (lf 125356406571176) (lf 647243) (lf 15839592656) (lf 13087506460))) (node (node (node (lf 1269899) (lf 138551351017536) (lf 1269899) (lf 1269899)) (lf 31339772796951) (lf 66526426882121) (lf 1139548161054703836)) (node (node (lf 84022336846697872777953286) (lf 128658296356966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570745373) (lf 139103322218715) (lf 3547567)) (node (lf 8043618172539944263818) (lf 5973352521) (lf 15638257863) (lf 3506557)) (node (lf 1515689) (lf 63228026200147) (lf 9224471048769685307570) (lf 13087522846))) (node (node (node (lf 14026940557) (lf 16643981379) (lf 14026940557) (lf 14026940557)) (lf 35737953542169) (lf 136903762043033) (lf 3449251)) (node (lf 118209782210711) (lf 139100905906333) (lf 9298167940976811278492) (lf 3408215)) (node (lf 10671595673) (lf 58829979623499) (lf 9150634525732254580904) (lf 9664503824)) (node (lf 7315365933) (lf 8043744303020015894674) (lf 139104933028053) (lf 14362001443))) (node (node (node (lf 12013723795) (lf 14362124374) (lf 12013723795) (lf 12013723795)) (lf 136902151184565) (lf 1558296054712647706) (lf 3391773)) (node (lf 1269787) (lf 614467) (lf 193520556769360) (lf 3490145)) (node (lf 15100747921) (lf 5436448781) (lf 15906726061) (lf 117657945423896)) (node (lf 102816619602099) (lf 14832836821) (lf 136905641238713) (lf 12214640694)))) (node (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 7852171285) (lf 8191327264458147414166) (lf 68727329235005)) (node (node (lf 47830433718291) (lf 136354475212896) (lf 47830433718291) (lf 47830433718291)) (lf 16845873339) (lf 68725718605909) (lf 3522871)) (node (lf 102814874558603) (lf 47834058006599) (lf 893029) (lf 3375481)) (node (lf 12282306695) (lf 53331750412361) (lf 1666395641519816754) (lf 123155772080156))) (node (node (node (lf 42333143965709) (lf 14362894422) (lf 42333143965709) (lf 42333143965709)) (lf 170427993702422) (lf 53332287332377) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 133056611369066) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472891) (lf 121510733389981) (lf 3260741)) (node (lf 10478164998020038606868) (lf 14027399367) (lf 66527500755017) (lf 85771570872336)) (node (lf 1417355) (lf 102158438020455122562727954) (lf 66528306159701) (lf 123155906297886))) (node (node (node (lf 1543675923) (lf 14362001486) (lf 1543675923) (lf 1543675923)) (lf 66524816023577) (lf 136904298930377) (lf 3260681)) (node (lf 7896026202252887867526) (lf 9298010295745849426076) (lf 15101321431) (lf 3211609)) (node (lf 10671562897) (lf 99740291179273090748661770) (lf 59930565173323) (lf 133050571571216)) (node (lf 15906349229) (lf 1744981) (lf 9298276040563618513108) (lf 15704342563))) (node (node (node (lf 14161436819) (lf 133055269191766) (lf 14161436819) (lf 14161436819)) (lf 136902151184537) (lf 122610379350171) (lf 3408159)) (node (lf 50029725442067) (lf 1663171) (lf 123710025179345) (lf 3309923)) (node (lf 1008893188419813520) (lf 14832738507) (lf 16980484269) (lf 15369175064)) (node (lf 133603213615283) (lf 16443416725) (lf 136905574121656) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19f2465c3470635 0x2336356867d8e76 0x532467c4450f01 0x1f2c40e88d18216) (w 0x196c35a48d39122 0x22ec46788988d6b 0x235607b82a2919f 0x1ac446bc7250e45)) (q (w 0x236e085881091b3 0xc6a46ec5130a75 0x1c9437a48df88aa 0x13dc471c72311c3) (w 0x19f437848e58be2 0x23a639d871e91cf 0x1a82475c73b0de1 0x23b637886a18e76))) (q (q (w 0x62436086ef0d1d 0x23a434b48ef860e 0xbfc181856a91d3 0x23ce123824491e3) (w 0x1a1247ac6590e4d 0x2cc46846858cb6 0xba4155879c91ef 0x23ee0e387b091f3)) (q (w 0x23f6123809b0489 0x1ddc24e81570f35 0x13d4219844510e6 0x82400848ff89ee) (w 0x1a1c39586929203 0x8e20f9c18903e6 0x14dc2ab469384a2 0xab417349038686)))) (q (q (q (w 0x241e11685e6920b 0x24262ca83850b1d 0x2352485c33f0661 0x88410548d5854a) (w 0x243e0ee8638921b 0x1a84356491183b6 0xba448ac2931227 0x12dc41b4917855a)) (q (w 0x163248cc8291056 0x1c7435e491b8ae6 0x12be25783070dda 0x16ca48ec4570c05) (w 0x15cc2b5491f8b96 0x199438686be9243 0x1cc439986f29247 0x17f2493c4f5124b))) (q (q (w 0x183415149298a9e 0x5b43df492b8592 0x24be41f8010925b 0x1bda498c65d0e5d) (w 0x24d635989338df2 0x195c34d493789ea 0x24e647384f48d37 0x24ee39887330d5d)) (q (w 0x1bc4371c73b0dc5 0x24fe32c86a6927b 0x19fc351c7330d45 0x24fe49f86e89283) (w 0x1cba4a1c8430021 0x24dc17549458dc6 0x252642e8010928f 0x424a5c8230021))))) (q (q (q (q (w 0x2024008494d908e 0x25460898115129f 0x248e18389230111 0x254e26384c30635) (w 0x1072226c44d11bd 0x24d417548df879a 0x4dc005813492ab 0x340078132826b)) (q (w 0xbfc18084888267 0x255e39d8696826f 0x17c24acc8e90479 0x23642f848f591ea) (w 0x25764ab86ac92b7 0x79c14a495f847a 0x258e32c869c92c3 0x18da4b2c683047a))) (q (q (w 0x1b624b3c5270a52 0x25ae34089698e4a 0x1cec36a496d8816 0x1a024b7c71f0dab) (w 0x1fb400849718d36 0x23d647a86da92e7 0x209c3f882511101 0x25de25e831a92eb)) (q (w 0x1fd43f884331001 0x25ee36a86f092f3 0x1a0a398c7330e61 0x115c30046838cb2) (w 0x25fe0dc819692fb 0x1fd44158251113d 0x196437b84f49303 0x7d432786948cb3)))) (q (q (q (w 0x21e40cb41f58d1a 0x1a3635c83068c9f 0x260e29385290c71 0x1a424c2c8b5032d) (w 0x180232ac1890caa 0x137c32146918b96 0x26263068642930f 0x16c24c5c2bb05e1)) (q (w 0xdc151498d8a52 0x26460e2894c931f 0x250a4c9c3cf0841 0x26560968129024a) (w 0x109a4cbc12902a9 0x1a624ccc2fd0602 0x172c2d8499b8d46 0x267e3058642933b))) (q (q (w 0x1b924d0c3ab12a5 0x269636b89a38e66 0x26863e189a10f99 0x11da4d3c5451179) (w 0x172c2fe49a98772 0x26b62a2887a9357 0x1ee24d7c57d0b25 0x1f1a4d8c7c50b12)) (q (w 0x26d63dc89b38b0e 0x26de15682ab0f55 0x26e63d382ab1035 0x26ee3d282b51185) (w 0x424dec5451361 0x162443d49bf9332 0x20ec00849c190be 0x1e7c07d88849387)))))) (q (q (q (q (q (w 0x148c29485ae938b 0x27264858594938f 0x155a4e5c3c50841 0x27362c9858f0692) (w 0x205c3e280f90f45 0x149429485fe939f 0x274e101824493a3 0x27561a3834d0b29)) (q (w 0x1e7c45084a31109 0xa2c0c6828693af 0x62c0c88288850f 0x1c4e39287128517) (w 0x1cec38747258d4a 0x163c1c285828e77 0x27660c781bb0b2a 0x107e17e8301083d))) (q (q (w 0x189449dc93b05d1 0x2776399869893b7 0x13e2498c9310e1d 0x195c39a44f991c6) (w 0x160a32bc7230c4a 0x8a415147238a4e 0x1cc439049df8442 0x27862f786210e43)) (q (w 0xa524f1c6ad05d1 0x1cac32249e59226 0x624001868713cf 0x16fe2df85f093d3) (w 0x1f2a4f5c4450be1 0x1ccc38849ed8b7a 0x230412888308e23 0x27b64f687cc93df)))) (q (q (q (w 0x191632386450005 0x8fa323c5bd0b41 0x27ce14989f19336 0x8f44fac8e90be5) (w 0x93c128878693ef 0x27ee489829693f3 0xb7c17849fd85d2 0x28060c5818d13ff)) (q (w 0x1aa2501c1ed0531 0x15b4313465b8cb6 0x28162de86248d53 0x5524f5c25513d5) (w 0x13e44f54a07819e 0x148c28b44f9888a 0x2826350872e8a2f 0x163c2c983490761))) (q (q (w 0x283647185f29417 0x283e2dd82a50c75 0x18da508c99b0471 0x9443d94a138ae6) (w 0x208c1288858942b 0x28660f685a2942f 0x178a4bbc4b912ed 0x257411d4a1b87f2)) (q (w 0x18da50fc2e9143b 0x18f2510c63d045e 0x7b414a4a2383b6 0x9540b08776944b) (w 0xbc2513c23512ea 0x151c2c64a2984d2 0x28b62b6858c9457 0x124a517c3fb0c79))))) (q (q (q (q (w 0x1b3a518c2ff0602 0x28ce35c86cf8e56 0x21c2365c72b0d95 0x95441a4a358b7a) (w 0x28e625a831a946f 0x17ba51dc2af0f25 0xfdc18d495992b2 0x1124227831a947b)) (q (w 0x117e22f831a889f 0x16724eec9dd0dc9 0xc6a32ec65d0e1e 0x8b42f2470f87e2) (w 0x28e251fc5fd0c06 0x10ec2f84a398966 0x290e3b980109483 0xc1c00189e70d71))) (q (q (w 0x18cc11785e68d73 0x279e1d5831a8c67 0x29162fe8529147d 0x18da523c2a50c79) (w 0x40c3cd4a4987f2 0x148c28a4a4b90e6 0x25564aa84f28a2b 0x135626a831509ad)) (q (w 0x135e25e8361091d 0x18ea526c3fb0b5d 0x6ec3004a4f896e 0x7d40c44a518bfa) (w 0xdec0ec88ee83eb 0x189c12c825d07da 0xba409f81410c4a 0x294e35686750e5e)))) (q (q (q (w 0x53452ac8e709e5 0x124c1bf848c94af 0x296e051814c94b3 0x297630982050b71) (w 0x19fa52fc1f90489 0x277411d4a618e66 0x27761dc81ed08ee 0x298e1aa835b0d71)) (q (w 0x294e15a80fb14a5 0x296c532c941052d 0x11442104a6781f2 0x122401c836694d3) (w 0xad41744039891a 0x256e4ad82e88913 0xa8a2c1c3890b05 0xee43f84a6b825a))) (q (q (w 0x29b627284e70fe6 0x13da537c5450b29 0x29ce2058a7192f6 0x2344372ca610dc9) (w 0xc6a530c10b08f2 0x165222dc46108b6 0x97c2f984618a7a 0x117e22c845e94eb)) (q (w 0x11e24f3c3a713cd 0x65a53bc35901f6 0x6740088a79837e 0x239c27b4a7b834e) (w 0x29fe07c814c94fb 0x296c051843512d9 0x2a0e30986429503 0x11e2542c6070c6d))))))) (q (q (q (q (q (q (w 0x24f42794a878936 0x1aac3664a8988ee 0x1b36001835f0ca6 0x16ca545c5790ad5) (w 0x258c36d4a8d83ce 0x2a32547c23b12c7 0x79c11d4a8d8b76 0x2a4e4b8823a9523)) (q (w 0x23842794a95829a 0x29f40a646d98db2 0x25b64b6814c91c3 0xe7c27b4a7d8166) (w 0x1b0e3618306952f 0x1a5a54cc60f0c85 0xe6c27a469791d6 0x2a6e2c585fc91d7))) (q (q (w 0x1b6a54ec5510bfd 0x1ad424446db8df2 0x1adc34f4a9f8df6 0x107400f84208d3f) (w 0x2a861398600803f 0x189a551c2af0529 0x1bde37b86f90e6e 0x2a9600f83310839)) (q (w 0x142a553c2710c05 0x2cc0a64aa988a2 0xe241c2850a9557 0x2a6e54d850a955b) (w 0x171c36086ef0e31 0x25a42044aaf860e 0x912559c6f51563 0x6dc3014ab580f2)))) (q (q (q (w 0x16c255cc54d156f 0xc1a55dc5cf03f6 0x8419746bd8d7a 0x15142fe4abd8a76) (w 0x2b062e58a84957f 0x2b0e2e781fb0b65 0x13ba562c10b08f1 0x32c2374ac792f6)) (q (w 0xc1a564c41d084e 0x89c2f346c18d82 0x17b2565c5af0b72 0xea42c94acd91c6) (w 0x2b462288aa4959f 0x1ba2519ca33060d 0x23b414c46e98df2 0x2cc11d4ad389ea))) (q (q (w 0x2b5e25c8a8495ab 0x13ca56cc8ed0529 0xec1b24a9f953e 0x23641744adb8ad6) (w 0x17442618a8491b3 0x2b761a9856a950b 0xa8a56fc2a505e1 0x14f42c74ae1857a)) (q (w 0x2b9629e85ec95c7 0x256a573c5450b19 0x741224ae984be 0x2bb6136860095d7) (w 0x177a28bc3030a2d 0xc041eb45df8a52 0x178e29485e287af 0xcba2f2c5290bc9))))) (q (q (q (q (w 0xc041ed432f85fa 0xd9617f836487b7 0xf621eac30107a9 0xc041ee43d98602) (w 0x240e292890287bb 0x1782198c2fd0661 0x14a448345e18a52 0x179e29485e6920f)) (q (w 0x155a1b3c2ff06cd 0x14a450d45578a4a 0x18ce1fd86329437 0x150a554c4df1551) (w 0x14842e345438a3a 0xd7e17b835e8b8f 0x17122e4c5210b91 0x6140f845c58a42))) (q (q (w 0x15c628f857083e3 0xef21dfc2f9077d 0xbd419343bd85f2 0x14460c38510864f) (w 0x293a26bc60909ad 0xbf44854a4f8c16 0x26863db89a09217 0x2202577c4e702a9)) (q (w 0x6140f94a27944e 0x1b3617b86cc83e7 0x2722531c2f714c5 0x194400149c985fa) (w 0x194e32980028ca3 0xa324c6490005 0x1934001464b8c96 0x193634381888007)))) (q (q (q (w 0x622343c6890311 0x1a3c0c446898d16 0x1a2e35d83068313 0x19da183c6bf060d) (w 0x1be433746778e66 0x19e637c86788cdf 0x19ea338c6b70ce1 0x1cac362467b8d6e)) (q (w 0x192639686488d1f 0x1a2a343c72d0d0d 0x1c7437e468b8e5a 0x192e38e864a8d6f) (w 0x1af2344c71d0d11 0x1c3432f46bb8e3a 0xe38680028cbf 0x199a183c70d060d))) (q (q (w 0x1bbc37046678dde 0x194637786508d7b 0x194a35fc6ef0d81 0xbec28846538d56) (w 0xc0c28a45118a36 0x146629185188a2b 0x18ca355c1b91205 0xc0c00846338a52)) (q (w 0x1b163e980108d83 0x65a370c2f30021 0x1edc00846ef9092 0x1bf642680108df3) (w 0x42386c8550021 0x2164008471d8f2e 0x1cb642880108e57 0x1afa399c74d0021)))))) (q (q (q (q (q (w 0xa52216c437085a 0x40c55147d38d46 0x90e121890c9207 0x190a551c6070c85) (w 0x42c52d4af18c22 0x2bd615582e895e7 0x23ba57bc3890b25 0x15044774af9866e)) (q (w 0x25bc204453f8a7e 0x1f4c33f45418be2 0x1a0446b85f28fa7 0x2bf607d8aaa95f7) (w 0x16e2526c3f11499 0xa8a57fc5b107e6 0x251423c4b01822e 0xabc25181030c4e))) (q (q (w 0x2c162e68abe9607 0x2c1e06980cd0d81 0x1c02584c07f07ad 0xecc2d94b0b8ca6) (w 0x4e2587c1e7161b 0x14d42ff4139800e 0x23ce0f388f29623 0x2ac6340843b1561)) (q (w 0x2c1256fc24715bd 0x251423b4b1388b2 0x11dc4d28408962b 0x2c5e1dc843b0146) (w 0x11da2a0c0a70a81 0x2c543124b198dca 0x2c6e1578103162b 0x11d42ce855f0c41)))) (q (q (q (w 0xe5c23c455f8e62 0x240c2cd8476963b 0x23341744b1f8c4a 0x2c8e0f68a949643) (w 0x2ac2592c2c90c75 0x29c2044ab18146 0x150612a8540964f 0x298a32bc6570be1)) (q (w 0x28c2044a63863e 0xba450785f09653 0x1b7436a86b50e3e 0x15c435f87089657) (w 0x1a1c3818542965b 0x1c0e58585108d0f 0x2c2e11d859b0be1 0x2cbe34088d714e9))) (q (q (w 0x256a58dc4a31635 0x2cce12f8b31855a 0x108259ac5d70c6d 0x16ec3004b378766) (w 0x2c7a59cc625048e 0x11da58fc4a30206 0x18f259dc0fb0946 0x8bc2f14b3d845e)) (q (w 0x2d060f382a2967f 0x164a5a1c7130dcd 0x2cfc31e4b458aea 0xdfc2b54b3f8c6e) (w 0xef651983bc968f 0x101c519c38f09dd 0x1b9c4d189690de6 0x13bc4bd84069693))))) (q (q (q (q (w 0x2d2423a838d0726 0x2d2e27386429693 0x2d225a6c1b50a85 0x3142104b498772) (w 0x133c18d4b4f89ce 0xfdc5244b51899a 0x2d4e12f82e89493 0x109420e807907b5)) (q (w 0x2d5e383857096ab 0xca45acc5470a75 0x188429e8a2c96b7 0x185c3214b5d8bda) (w 0x2d862898b5a96bf 0x2d8e1a1833f0b19 0x2d962c983490b1d 0x2d9e30785131595))) (q (q (w 0x171a5b4c5130ad5 0x16ba2e3c5f30436 0x2dae30385d10786 0x16c22e3c5c70bd9) (w 0x12c3294b6d8ba6 0x1a41df4b6f8d86 0xd9a5b8c4070816 0xe4427b4b738702)) (q (w 0x17b45a685f096eb 0x2dde2728642969b 0x2de62ba83610ad5 0x18545bdc4e30c85) (w 0x2dfe30a864296fb 0x18945c0c92509e5 0xba449a84f29707 0x2e1e2b2853a970b)))) (q (q (q (w 0x179a559cab309e5 0xe6c2c64b89845e 0x2da41bf8ada9717 0xcb42124b8d8a26) (w 0x24e649c814c971f 0x2e461a3834d1235 0x12342d980f712c1 0x2c1eb4b938c22)) (q (w 0x128c5294b9586ca 0xc441948b5494a7 0x2e662a38594972f 0x2d7639888d716b9) (w 0x2c03e8367091d 0x145a5cdc03907b2 0x15cc48d8adb0a8e 0x151c48d4b9d8c12))) (q (q (w 0x2e8625684f4973f 0xc6a5bbc61516ed 0x17fa25dc4bf0976 0xba431282470b76) (w 0x1bec37986b50e62 0x1514537839b09ea 0x2e8e13682f0897f 0x12b415786f709e9)) (q (w 0x2e962be86368def 0x2de25d3c4290c01 0x153c18d4b798c2a 0x114c225831a9753) (w 0x14ec1a08abc9757 0x119422e831a975b 0x2afc1fd8a3e975f 0xe0c4654bb18a8a)))))))) (q (q (q (q (q (q (q (w 0x153c51f48cb87ee 0x15d42c64bb38622 0x2ede2bc831a976b 0xbaa5dcc2ad05d1) (w 0x99c2ff4bbb855a 0xd845454bbd8bb2 0x1764161863a9517 0x2f060518a72977f)) (q (w 0xd261888349147d 0x180251fc53d0a75 0x2f162ed8bc384ce 0x2f1e16081f70545) (w 0x18f25e4c22f0bc9 0x2f2e304857b05ae 0x163a5e6c6090c85 0x2f462b98bcf8aa2))) (q (q (w 0x25525e9c9e71235 0x279c5da4bd5855a 0x2f66371847497af 0x2f0a5edc39b0b25) (w 0xf4c2dc4bc38b9e 0x2f7e4bb8ac097bb 0x18ea5f0c2ad097d 0x2840a64be383be)) (q (w 0x2f9e49984f697cb 0x16ca5f4c2050545 0x164a5f5c5cf03fe 0x2c242d84bed8706) (w 0xabc58f4b098b5e 0x2fbe2ba831a963f 0x1b343648305064d 0x6c01980670ca6)))) (q (q (q (w 0x1024203847508ee 0x1b361f9831a8d93 0x2fc634686cb06bd 0x2c9a5f9c57b0c71) (w 0x2cd418d4b27886a 0xa8a59ac60b12ee 0x6c1934bf580ee 0x1b225fbc409080e)) (q (w 0x182450946c98772 0x1bcc5ae86f497f3 0x143432e4b5d89e6 0x167c0f382448cbb) (w 0x2ff6492862497f7 0x134a471c8e309e5 0x166c11d4bff8622 0x7ce10a81f29803))) (q (q (w 0x8561e880d10841 0xc6a601c5cd0b5d 0x29262b98b911492 0x3016187831508cd) (w 0x82a516ca2d0c4d 0x15242c74c078446 0x1b5437186c89813 0x7c2364c4f30de2)) (q (w 0x79c2d141f18d2a 0x302e35f87188d2b 0x287a606c43309ed 0xf6a607c2ad03da) (w 0x2b3427b4c1187de 0x1a3e3478bf69827 0x2cfa5fbc6db0e29 0x180a60ac3150afa))))) (q (q (q (q (w 0x102260bc54d0502 0xee42034c198772 0x30762de895a9837 0xa5a60fc9010545) (w 0x17643004c21927e 0x30962ec863a9847 0x17fa613c0a114c1 0x232c2fe4c298bb2)) (q (w 0x24f42784c2b8c6e 0x30be2bc8636985b 0x1632618c5d30c75 0x2772619c31b0712) (w 0x151429d4c35814e 0x30e613e8602986f 0x15f431b85f50b19 0x30f61fc85e49877))) (q (q (w 0x12b45c14c3f8bfe 0x310608184769707 0x310e00e80790021 0x1fba622c0d502a9) (w 0x31263fe8c478b0e 0x2a7a5eac49b17a9 0x97c4004a9f895a 0x313615786269897)) (q (w 0x313e222825f1709 0x314608281070ca5 0x314e12c82b105d1 0xac4174821b0c49) (w 0x1324262831a8437 0xa9c12b82e8898b 0x1326024874484af 0x31563fd85890fdd)))) (q (q (q (w 0x167262bc7f9032d 0x1243d74c598b7a 0x16f424d8b5c98b7 0x317624e8a8896bb) (w 0x16742f6850d147d 0x1b5c36a87110e3e 0x116c3b580a30812 0xee42c48b450ff6)) (q (w 0x13843f887ef0f5e 0x16f45ae87f509be 0x10a43fc87ed1002 0x15143fd4a3f9892) (w 0x1fbc5eb858916bb 0x1fb462fc45908be 0x2ed45d54c618ff2 0x2d243fd87f10a8a))) (q (q (w 0x10a43fc87ed0b12 0x2ed63fa849b0fde 0x1ffc6248a3f18c2 0x162453787fa947f) (w 0x24cc5ba4c618fde 0x14f42f6872718c7 0x318440085bd0b2a 0x1fcc26e87ef0fea)) (q (w 0x28fe3ff8429147e 0x200c630c5730b25 0x1fba51fcc49147e 0x190a632c49b1692) (w 0x11842f64c67947e 0x1884634c73511ae 0x31ae2de84290936 0x306c23a83930fdd)))))) (q (q (q (q (q (w 0x188439786d50dc6 0x1243f74c6d8772 0x5743a287af18df 0x31ce3c78c7182e2) (w 0x113c3f88c6d0946 0x200c2de8c6b0fea 0x1fb42b685750ae6 0x1ffc62484290ff2)) (q (w 0x11445da4c6b8b26 0x200c3ff8c6b1002 0x2ed66248c670c12 0x31963048c651005) (w 0x1fb46328c5f0fe9 0x1ffc62484290ff2 0x2ed65da87f118ce 0x200262fc39308f5))) (q (q (w 0x2dfa5dacbb518d6 0x31245da87f3147e 0xfe41f785ae947f 0x144c5bc831b176b) (w 0x2d1418d4c658c1e 0x183c62a8513176a 0x27543fc87ed147e 0x2f843f44a3f9892)) (q (w 0x1e3c0ab815b08de 0x185c3ff87e7163e 0x1fec4ea86431532 0x1cc43fa849b0b12) (w 0x1bc4379865b0dc6 0xe6c24d84ef0df6 0x2dfc3f980490f5e 0x1d141d387f5062a)))) (q (q (q (w 0x11be2148a3f0752 0x11be2378bcd1005 0x151423384e718b5 0xe9c3a2846f0b1e) (w 0x275418a83a9070a 0x11be2c487fb147e 0x1fec2b585350b1d 0x162c5c34c5b8b12)) (q (w 0x19042c487fb18b6 0xab45024b87947e 0x2e1e5c3864298b7 0x24cc28484f70fe9) (w 0x10a412385f10e4e 0x13da633c8010736 0xa943fa849b17fa 0x16f463382f10a12))) (q (q (w 0x2ff61cd84291002 0x319e29d85630b1d 0x1fc4635c49b1691 0x1fb422d844d0fea) (w 0x1fa2636c4290ff2 0x20042de8bfd1666 0x319a599c76b0852 0x1fcc6368b330a8a)) (q (w 0x185440187e70ffe 0x2e1c30486170c1e 0x11bc2c487fb147e 0x163c2de8ae4970f) (w 0x1dac22e85691002 0x29ca572c42914b6 0x235c57283990296 0x13dc37d86f50d0a))))) (q (q (q (q (w 0x13943d784e30fe2 0x284c40187f516fe 0x31943ff83f90c2a 0xc6c5c385890ff6) (w 0x1fe446589d508de 0x10a451f839b0fda 0xb2c1678c5695cb 0x28fc2848ae497fb)) (q (w 0x28fc0e48364947f 0x11be3f7846f170e 0x312251fc5131769 0xfbc1eb446f88de) (w 0x2e1e111863a95cb 0x126c632cac71835 0x13be24d84ee98cf 0x2f5e22c8bd708bd))) (q (q (w 0x31d62a285750b1d 0x161c3fe85890ff6 0x841974c778fde 0x1fb463b8bab18f3) (w 0x31de23789d50ff2 0x1ffc3f98c6d1665 0x185c30786150fce 0xfe45fc880318ee)) (q (w 0x1fe44ea831b07ee 0x1fbc2c387fd0fda 0x190c2098abc9667 0x1fb42ca8b330a72) (w 0x16243fd846f13aa 0x159c3214b338fde 0x14dc5994c6d8b26 0x1fbc2c487fb08de)))) (q (q (q (w 0x1fec29b85909667 0x161c3fe85750b12 0x13bc2de8acc98f7 0x182430788030ffe) (w 0x14f429987f30ad6 0xe6c400858f16fe 0x30142098c7b06fa 0x2ccc2ba846f09d6)) (q (w 0x1ff42c487fb18ee 0x104e21487ef0b0e 0x1fd423783a718f5 0x31e2566c7ef0826) (w 0x1fe43f68acd089e 0x104c3fa846f13aa 0x13cc49e84748827 0x11ec4d2840688df))) (q (q (w 0x11ac188846c934b 0x11b660585c688d7 0x6aa2e3c2090545 0x24045ee4acd8372) (w 0x16c2599c7ed12e6 0x315a5eec1ff0b9e 0x1232602c2bb0572 0x16e2605c60b12ee)) (q (w 0x310c2124c778c22 0x14f44fb4c7b883a 0x18643214c7d8a76 0x32060c589cc98ff) (w 0xd9c1fb86150919 0x27ec1754c838636 0x321e4af82ec990b 0x42608cc110849))))))) (q (q (q (q (q (q (w 0x89c1054c8980ee 0xcc2645c5b90b5e 0x323621384210682 0xf342dc4c8f879e) (w 0x16bc11385b89923 0x82c2dc4c93879a 0x320a649c3cd1926 0x321a641c49314b2)) (q (w 0x284414a4c87849e 0x3256260879a9423 0x109a649c6111925 0xe242694c119822) (w 0x168264bc63b0c72 0x27444584c9983da 0x326e0f6823893a3 0x327617d851b13d1))) (q (q (w 0x327e1a683430849 0x328635689570471 0x235c651c5bd0bdd 0x10841948c82994b) (w 0x24ba641c999084e 0x37a653c0d3019a 0x552654c0050016 0x1c843114cab994e)) (q (w 0x16f422286568e43 0x11861cd84608caf 0x4fa5f7c9d517dd 0x1632042c0ff010a) (w 0x2cc2044cad8a9e 0x2a3e5478b26995f 0x202c3dc80f90f31 0x32ce25684f29963)))) (q (q (q (w 0x149c65ac9d50635 0x2c245bc84850ad6 0xc045da8643081e 0x70c4864cb78b5e) (w 0x29443008221032e 0x1fc65b85fd0a4a 0x65a486c5b10b5e 0x20540cb4cb7915a)) (q (w 0x32ee1dc8a889973 0x65a65ec1bd032d 0x1f0c0cb4cbf83b6 0x1c8639085ee9983) (w 0x241a661c82d032d 0x1c8a662c5b115fe 0x163c2ca8cc7870a 0x2ec09281549993))) (q (q (w 0x55432082a29997 0x2c6e2de8b1a999b 0x17c2667c3a109e9 0x19643934cd191c6) (w 0x334e1f883d68cb3 0x3202517ca2f0bc5 0x28bc2f04cd58afe 0x126c24e87aa8bc3)) (q (w 0x22442228778945f 0x327e64f855699af 0x1e4266cc9e70b29 0x163a66dc811093a) (w 0x29641b34cdd8ae6 0x139c62243678926 0x33862de8cd099bf 0x338e1d084ad09f1))))) (q (q (q (q (w 0x2a22503c4e7140d 0x35c5774ce58936 0x171e30985c699cf 0x28bc3ce84ad1125) (w 0x28d651a886c99d3 0x18e2608c6131821 0x1b6460c4ceb8b96 0x1aa639886a88db3)) (q (w 0x2af2676c5bb1619 0x1362677c3130a4a 0x275a678c30f0622 0x1f42d949d799d2) (w 0x334a2e3c5c70c26 0x77466044818902 0x254c4bb84d299a7 0x33ce1fd8b510706))) (q (q (w 0x123a67ac1c1032d 0xec2090c3630242 0x279c5cc4cf7862a 0x33e618883091733) (w 0x284e2b98b3d1425 0x2cf631c8cf30c79 0x2d92679c5450b1d 0x76c59e4cfb8afe)) (q (w 0x1edc3e1857f19f6 0x1764161863899fb 0x16143e24cff8c1a 0x134c1fb8d01957e) (w 0x4ec27587c708e2 0x340c4a987be9a07 0x25dc5a887bd0f16 0x1f0c3db85950a9e)))) (q (q (q (w 0x18345df83890bb2 0x3402681ccff0ae6 0x340c3e187b71196 0x2efc67f85730f8e) (w 0x163a67fc60d0bb2 0x34062a88a510c5e 0x232c681c5510b29 0x340668087b70f86)) (q (w 0x142a682c5850f8d 0xe6c2ca4d0793ce 0xba4359893309ee 0x91c13e82a50f66) (w 0x154430685ff0c76 0x1f0c65a4d098852 0x175c2c7857d0f6e 0x32d62a88d011a12))) (q (q (w 0x1efc22f83a71875 0x34043e187b7196a 0x33042a88ab70c1a 0x154455b4cb599fe) (w 0x33fe2ec85fc956f 0x18ec31f86411535 0x2fe46824a9b92a6 0xcdc21a83bc9a03)) (q (w 0x13cc0f68377010e 0x2140a0813f09ea 0x19dc49982951882 0x1abc35986a10dc6) (w 0xaac08182e90d5a 0x25dc5a887bd0f16 0x2a6c3df8d01092a 0x99c3d987670f5e)))))) (q (q (q (q (q (w 0x91c114827704f2 0x1f043da87c30f6e 0x153c2ec8abf0f8a 0x21e2b98638810b) (w 0x176467f80850c01 0x32d43d88ab71982 0x1f142fa8d00810b 0x26bc18d4cff8a8a)) (q (w 0x33fc46583f7135f 0x2143e187b70a9e 0x1f0c465859499ff 0x340667f80850f6e) (w 0xc6c2eb81b70bfd 0x1f0c3db858f0afa 0x2146608595068e 0x8a42ff4d0999fe))) (q (q (w 0x34362ec863f1a17 0xee405381ed151d 0x1f243de87af048e 0x181c3058bbd0bfe) (w 0x18ea547c5d90f62 0x1d9c3df8a8f1a16 0x2eac5d7845f0f76 0x34242ec8d0d0afa)) (q (w 0x32d40428cff1a02 0x11e2042c7c30f6e 0xeb418d4a8f86b2 0x2b4626f8ad0977b) (w 0xf6c5aa80070661 0x33fe16a863a996b 0x1ef2680cbab15c9 0xd0446e4d098936)))) (q (q (q (w 0x6746604d0b869a 0x183c2d785cf1a1f 0x2ae46604d118a26 0x2da40ee8d0e9a27) (w 0x138c6414d158c1e 0x8040e08d0e9907 0x34660e08cc09a2f 0x345c68dc0210df1)) (q (w 0x1c1eb4d178076 0xf4437c4d1d865e 0xd8468e4d1f865a 0xf4c37c4d218636) (w 0x3484187832b15b6 0x345c2dc8aff1a3e 0x1f0c3db85690076 0x1be256dc5130c1e))) (q (q (w 0x2e5468bc3d306c6 0x16bc2ea8d14972b 0x3456289860f0786 0x347c68a8bb71595) (w 0x2da428987c30f6e 0x2af25dbc60f15b6 0x1edc0e48bb70a6e 0x18bc2484bb78a26)) (q (w 0x16bc2dc8acb00f6 0x10ec2a04d1587a6 0x7742e98d0e9a47 0x1eba687c60f16d2) (w 0x1d9c21d8541048a 0x1fc621807301ea 0x343c56589070766 0x1be468a8b090b76))))) (q (q (q (q (w 0xcac1a287bb0392 0x2edc18883410652 0x1edc3e58adb16d2 0x1506289860f0f86) (w 0x2e545b481dd1a25 0x183c18783410656 0xcae2a085cf0b9a 0x2af45b4854d19a5)) (q (w 0x1edc68f832b1a42 0x1734289860f0f86 0x3442195c5410b9e 0x15043078b6903ba) (w 0xdf41c08ae695b7 0x1f0c3db831b15b6 0x344a56dc5410b9a 0xcac56d83410382))) (q (q (w 0x2432195c5410b9e 0x346a2a0c5b103f6 0xcac2d785b100fe 0x180a195c5130c1e) (w 0xcaa56dc54b0482 0x151c18d432b8392 0x69c37c4b958aea 0x2ede2d785b100fe)) (q (w 0x17545ca4cd38b9e 0x1edc0ee8cc1176e 0x144c0dc860f0f86 0x343e0e4832b11ba) (w 0x40c24d892d0f15 0x1eca496c47b08ea 0x10cc12887bf02f2 0x1b9c46b85ed0bde)))) (q (q (q (w 0x1eec6918767125a 0x1be468b83d10f7a 0x9143d781a711f6 0x2b2c3e683b31886) (w 0x1754113822d0ba6 0x334c5db87cb0b76 0x14f428987c30f6e 0xd4c0e4832b11ba)) (q (w 0x1f0e3078d0f16d2 0x3462496ccfd0b25 0xcac46e81b90f86 0xb6c0c882dc8657) (w 0xb76136898a85b7 0x1f0e5a882d70c7d 0x1db24c5c6071339 0x1daa4cec81d0876))) (q (q (w 0x31ea5dbc8010876 0x9b43014cd38042 0x10cc21d877a99fb 0x1e1c21a889e9a1f) (w 0x11143bb4d119a1e 0x11143b34d1390ea 0x16ac03f820e9a2b 0x4ac008420f844e)) (q (w 0x344c44045ab824e 0x10d442f4d179a22 0x26fc4974d198eea 0x10741a18aa49a37) (w 0x226c21a87829a3f 0x1e1421a889c9a43 0x349e16882f09a4b 0x1f22694c38b0081))))))))) (q (q (q (q (q (q (q (q (w 0xfe45f74d2b8656 0x2fbe3018cc90bfe 0x3322486c60f1219 0x181c6754d2d8aa2) (w 0x274e06689d299d7 0x333609281fd1999 0x34be21486031a2d 0x33be0ce8cef032d)) (q (w 0x148c28a819d032d 0x149423485fc9a63 0x34ce18985290632 0x322615181c51911) (w 0x20c0f385bb0465 0x1cc409f82950c4a 0x34d615786770d46 0xc6a637cc6f0e89))) (q (q (w 0xaac4a34d378bba 0x34e616c863c928f 0x34ee187831508d1 0x310a28cc3030a31) (w 0x149c2c14c438602 0x2da63078b688b07 0x2efa46fc4e311bd 0x183c51f4bbf8c1a)) (q (w 0x329e06b8ca6947f 0x3242687cd0f1a25 0x174456b4c918c22 0x2a2e30a8a8a95af) (w 0x33525eec61317b9 0x18245094cd58326 0x2ece1898bb29427 0x3272655cce71955)))) (q (q (q (w 0xc046804c9d830e 0x30463208c109a03 0xe25cac5271729 0x271c5654039826e) (w 0xef617c83bc9597 0x2f02524c6091491 0xbdc5f84bc1886a 0x1f0e0c987c297e3)) (q (w 0x2e32689c18b1a59 0xc245ce4b8d8c1e 0x2cce3098b32973b 0x2e6a29fc51d0a7d) (w 0xec1b24b9b826e 0x18646084d2d8ad6 0x171e10485c69823 0x2e72640c1931901))) (q (q (w 0x19840274b9d861e 0x8b41784d3d8c96 0x2bfc2f385b09a7f 0x350e15a89da9a83) (w 0x23d660d85bd11e9 0x4e26a2cc7911b9 0xa2c1784139800a 0x8429b8acc9a8f)) (q (w 0x352e49984f29a93 0x353613182cd05e1 0x1d8a6a7c199032e 0x1e626a8c8710742) (w 0x7326a9c73f0742 0x35562b4803b03ba 0x65a6abc26305e1 0x2bb26acc26904c6))))) (q (q (q (q (w 0xc3c3914d5b88be 0x357e0cc81969abb 0x34b26b0c0cd14bd 0x359618b8d638a4e) (w 0x149c2c74d678a46 0xcc42124d698a4a 0x6940cc89cc9ad7 0x155e6ae85569adb)) (q (w 0x28126aecd61032d 0x13945784d61928a 0x35be2a285fe95e3 0x426b8c1a30021) (w 0x17fa066c0cd01a6 0x89c12240d3845e 0xabc5024d738bfe 0x35de45881969aeb))) (q (q (w 0x24bc65384e71331 0x306443a4d798012 0x220a6bdc89d110a 0x2db26bec87f0b7a) (w 0x120c2b54b6d8c0e 0x2041f780f49aff 0x238c2f9408f811e 0x24b62bf892c91c7)) (q (w 0x18926c0c3f30841 0x12426c1cb3b128a 0xae40cb4d858792 0x32c12242bb8576) (w 0x36262b2858e9b0f 0x16726c5c57f0c79 0x17844874d8d8772 0x128c58b4d8f8afe)))) (q (q (q (w 0x148c6ac4d9181f6 0x22b42de88b49b27 0x65a45ac1971162 0x7dc0cb4d958a46) (w 0x17961f985e49b2f 0x36663d484a31121 0x366e3d384a3111d 0xfd61fa83f30465)) (q (w 0x30626cec5bd1001 0x2edc3f84d9f8146 0x67c6cb8244976f 0x183431c419f803a) (w 0x28f26d1c5e11b43 0x108421389990682 0x369621d8c18947b 0x9122abc5571991))) (q (q (w 0x6846cb4da781a2 0x24c45024da9848a 0x11dc67686249263 0x13cc4928a0499db) (w 0x36ae19587c6924b 0x17fc61ecc3d0c05 0x27da6d6c27d0a9a 0x27de12a843b014e)) (q (w 0x36526d7c1ed0475 0xa8a6d8c26704e2 0xcba6d9c60d0586 0x1dfc0cb4db589c6) (w 0x36e6305863a9b6f 0x21826ddc8a9032d 0x219c0cb4dbd89c6 0x370607c879c9b7f)))))) (q (q (q (q (q (w 0x17a46e1c9d1032d 0x371617882cd05a2 0x1a026e3c5851b75 0x18c42c74dc98e26) (w 0x37362e585fe9b97 0x373e43183591109 0x37142a88dcb05e1 0x37166e285510bfe)) (q (w 0x37026e5c58710d1 0x161440b4dc18216 0x149c2bf81969ba3 0x371413e82771ba7) (w 0x375e1778dc49bab 0x3c42885850df9 0x1824004800d1bb3 0x15142fd86391536))) (q (q (w 0x163c29285f70a9e 0x33626ebcdc51bae 0x117c6edc5fd0bae 0x15fc37785270afa) (w 0x371413b827d1bae 0x153c1778a9a9bbb 0x1bbc22f8ddd0bee 0x375c293857f0afa)) (q (w 0x1bbe6e2827d04ee 0x368254dc35914c1 0x35a40cb4dd7857e 0x377e13e82771bbb) (w 0x1c0d54de19b8a 0x7c61a887a9bc7 0x134c08183f10356 0x222c3fd84950f46)))) (q (q (q (w 0x2400686fc986b 0x22e43c08c350f86 0x1b6c593879e986b 0x36bc4ee869d0206) (w 0x21f24eec0a70772 0x24cc2784de58b0a 0x36bc442869d086a 0x13c66f280a713ba)) (q (w 0x40c21a8c2d08ed 0x1e3c3f887f50772 0x168a278c4f10fe6 0x143c08184771686) (w 0x1d943bb83b903da 0x13c43bc876b0f06 0x13c42c288be89e3 0x1f0c18d83f1003e))) (q (q (w 0x64c61a81ab0012 0xe0c24a839b16ca 0x2b1c60c44f18b26 0x7a287c0a7086a) (w 0x20340d580090e1e 0x1db43f3880f0a1e 0x378c278881b1022 0x182430584950706)) (q (w 0x243c6eb863f0c82 0x17dc2a285fb0736 0x91c2c78b650b26 0x371413e827f04da) (w 0xb4467581930dde 0x1dda00fcdd51bc2 0x2f92278c0b30142 0x326c624450f8216))))) (q (q (q (q (w 0x17de27b86fb0d3e 0x20642fdc5871015 0x17de12385f70ddf 0x1c3e45f858710d9) (w 0x161c3ba45f78bee 0x2b1e22289dd8f06 0x334a5a1c58710dd 0x2302616c0050012)) (q (w 0x2b1e5638b439686 0x190461645f78bee 0x30d62c38862985b 0x226a669c0050399) (w 0x9d42fb8c35986a 0x149c6ac81b7032e 0x40c085878a8bef 0x326c4b88be49b8b))) (q (q (w 0x202c43689719b8a 0x26d42c387750fde 0x1ef402488609bab 0x37566ea8dd78ea6) (w 0x1f1a6f0c0fb0f21 0x1e0c3fe888d12e2 0x91c6ea88bf1032 0x1ec4051880c92e3)) (q (w 0x28c3f84dd58eda 0x25c26f1c4f10ed6 0x59c0b98d59075e 0x16541cd85f702f2) (w 0x7c2c785270afe 0x181c305860d0c12 0x25c6316858e8bef 0x65a6acc897032d)))) (q (q (q (w 0x25c41784de5914a 0x28f424649718bee 0x296627183cd14b2 0x2f926f3c0b30479) (w 0x26c51e4de981f2 0x37ae12782e8947b 0x37b605f80c90021 0x2cea6f7c54d1871)) (q (w 0xee464c4df18dca 0x13cc2dd8ba69933 0x14942fe4ba78c4a 0xc345654df38a52) (w 0x360a6fac3030602 0x36fa6c1c2b50946 0x16ca6fbc2790502 0x308423c4df9840a))) (q (q (w 0x1fc46f18b229bf7 0x37f62c3885e9647 0x1c242b84dff90fa 0x380625286be8e13) (w 0x380e25484a50d85 0x380254bc441152d 0x7f41514e018952 0x94c12586549c0b)) (q (w 0x94e04d814c8497 0x1e6a703c10b10e5 0x1c941494e09895a 0x16c428989c09c17) (w 0xe6c5a24e0d90fa 0x18042148baf09ee 0x20fc43c891712ea 0x37ac3bb86a71266))))))) (q (q (q (q (q (q (w 0xab414986a10d5a 0x2cb2707c7f1104e 0x127c25081d5067a 0x241431185f10bde) (w 0x22044ba8d7d140a 0x13744e088731ade 0x20f43218e0f10ea 0x1a9446b861d10ee)) (q (w 0xa4c350872f0d5a 0xab43f8887f03da 0x180224fc87d104e 0x2bc11e490588c6) (w 0x255c350829718a2 0x276c22086ad1c06 0x22044ba895b05d2 0x1fc43eb8877107a))) (q (q (w 0x27026bec827055a 0x173c708c64f033a 0x70470685bb1afa 0x1a245ab4d7d90fa) (w 0x18940ea84a90d13 0x383c17585bb0c46 0x93412486ad0e5e 0xa4c48b86a1048e)) (q (w 0x21dc6be887f03da 0x209c15687f10fae 0x12442f4b5790fa 0x42c4fe4d7d8ea2) (w 0x383e15684dd10e6 0x279c709cb950b25 0x25d470786429c2b 0x38443dd88270b9e)))) (q (q (q (w 0x2d5c43a8e0d0382 0x326a706c87d0f76 0x1a6c24f8e0f848e 0x21fc0f682930d4a) (w 0x38463f88827055a 0x34b418a89ad0bbd 0x20fc32184dd157a 0x1bfc35f83330a56)) (q (w 0x14441f1856d06f2 0x168431186250a1a 0x14ac70885bb0b3e 0x1a84389872f1382) (w 0x21fc0f682930d4a 0x20f45ab88751c1a 0xab430e87f110ee 0x2d5e43e87bb104e))) (q (q (w 0x383667981dd1991 0x2d5a708c3af0b25 0x21ea5abc80d1bfa 0x1243a84e178b0a) (w 0x386e0f689169c33 0x42c70ec6a1052d 0x38863078dfe9c3f 0x1fc4711ce1b10fd)) (q (w 0x33cc4e04e25904e 0x38944ba8dff0ace 0x2d5c712c80d1c42 0x21d424d89da96af) (w 0x16c427088730b76 0x27042898a9915e2 0x2eb43014e27855a 0x27042c48513135a))))) (q (q (q (q (w 0x389c123897510be 0x326a713c827107e 0x38ae3568e2992ae 0x1a6c64d4e2d85d2) (w 0x180c63a8bae9c5f 0x25d41278777135a 0x27042958e23048e 0x20fc43c887d1c4e)) (q (w 0x31d66fe88270fe2 0x389e2dc8aff07ad 0x31d65ab8c751019 0x31d2718ce1710f9) (w 0x12fc4e04e339c42 0x38d615688730936 0x21d471a86151bfd 0x25d4127877702c6))) (q (q (w 0x38cc3f888271c46 0x2d5e4068b5718ea 0x2c5263ac3370779 0x16e42d883b30b76) (w 0xe6c29a8594962b 0x2c5470f86f109ea 0x336270fc10b0936 0x21f42898aff1c2a)) (q (w 0x387c43a885f0b0e 0x20fc43c88731382 0x7244974e158f76 0x16e40d383d31c3f) (w 0x27042c3887d0a26 0x38564068e1510be 0x388e321817309d1 0x16c41e9822d14f5)))) (q (q (q (w 0x21f428982f10b72 0x388c42f89c10b0e 0x385415282af0f36 0x2d5c406883f10f2) (w 0x29bc58989e69c2b 0x1cc44d18cec9c47 0x3e40b9879a99db 0x38d60db864e9c67)) (q (w 0x38de024816f0ea1 0x385271cc65b052d 0x1a8c14c4e159c42 0x5e46f14e3b8cfe) (w 0xdd402f89229c7b 0x53419b85c10b86 0x13cc3128627027e 0x1ce433c868309ea))) (q (q (w 0xa5471c86a70df6 0x5ac3cd80f9095a 0x170643b883d01c2 0x170e53f8e370f35) (w 0x170c33f86a30525 0x7b42e08de310be 0x38f40a645c18fe2 0x38cc14a86a70d06)) (q (w 0x7b42e088750b87 0x170643f880d0fe2 0x248e3cd816f1af9 0x1eec40685c1055e) (w 0x21f22e0cb571c2a 0x9dc3004e158b0e 0x292c58a4e338b9e 0x21f4578851310e6)))))) (q (q (q (q (q (w 0xabc42f89c10b0e 0x56c43a879b095a 0x2d5c2e0880d02ce 0xa242c289ac962b) (w 0x774178887d0b1e 0x26b632781db0382 0x26b40c581b713fd 0x326a4d6c16102b6)) (q (w 0x24cc34d84f301ca 0x27cc14986a70d4a 0x1e6c3bb84ad055e 0x59c0ad816110ea) (w 0x203458a887f03da 0x3962e08b570fe2 0x1a6c09f80e31935 0x1a9c35280f70cf2))) (q (q (w 0x27cc04d829302aa 0x1e6c3bb84ad055e 0x59c0ad816110ea 0x388443f81ed0c82) (w 0x2d5c40687f101ca 0x93c11d40e38b82 0x33bc1008e1e81cb 0x21f428981c1034e)) (q (w 0x20fc42f89c10b0e 0x28746f545c181c6 0x1fc43bb8de3049e 0x89c110849e93e7) (w 0x38942e0820d1bfa 0x191224fc80d01c6 0xcdc35c45c1815e 0xac1f6805f002e)))) (q (q (q (w 0x13cc27a862506ee 0x1cbc0a0813f029a 0x1a8433c86831266 0x3e425682950d4e) (w 0x1f5c49183ed855e 0x248e3dd883d10ee 0x2876085849b1271 0x203407181e71245)) (q (w 0x5cc24f4923893e 0x127a58ac92310ea 0x1eec49188750b86 0x203458a879b055e) (w 0xbc22e1c0e303ce 0x26b4491c2230442 0x170c24f80e30c3a 0xb5416b864e81c7))) (q (q (w 0x170e2a48cdc893f 0x38c44185731bfd 0x18f45b28b50935b 0x21e45abc57f162b) (w 0x21ea677c607107e 0x15cc43e8585033a 0x20fc43c8b151bfb 0x163c2a489c0962b)) (q (w 0x1652710cdfd1c3f 0x18e21a5c3510696 0x33bc32785d3135a 0x220c3038e21093e) (w 0x38e437d435181c6 0x38de5b289769c4b 0x2ebc2b98bed17f1 0x262c2a286010a2a))))) (q (q (q (q (w 0x91c4ba8dcd0b96 0x220c4fe883f10f2 0x1e6c07c82ab01c6 0x1eec1a88827101a) (w 0x262e2e58b0c86a3 0x220c586ce21093d 0x10fc1de4e3d81c6 0x11dc11d84f303d6)) (q (w 0xdac4d1869b0de2 0x24e433f86810cfa 0xccc08588d114c2 0x12542608b5110e6) (w 0x33bc32785d30c76 0x20fc43c88771c42 0x38f43038599101a 0x378c071888310ea))) (q (q (w 0x1fc44138777049e 0x3884677864e887f 0x132c71e863b0ba6 0x1eec4418607087e) (w 0x37aa21fc0e306a2 0x38f65f2867d0d5a 0x10fc3cd82ab01f2 0x1fc440683510eee)) (q (w 0x193a1a8c7bb104e 0x10fe303849f1862 0x172271fc49d1881 0x2c3431d45c987ca) (w 0x127c3188bce9c83 0x2d5c58a864e893f 0x176441f8879093e 0x21f46798e16893f)))) (q (q (q (w 0x127e24f86090c52 0x2c5643e857319e5 0x2704716858712ea 0x209c071888310be) (w 0x385e406887f0fe2 0x37fa721c49909e9 0x220c4d6863d0c12 0x385c722c2a501c6)) (q (w 0x39265d786029c8f 0x392e140857d0aa2 0x2eba723c3511c8d 0x21e431b86010afa) (w 0x38c4418e4d907e 0x39460ed8d8a9c9f 0x388472785d90c9e 0x35ba727c0e31106))) (q (q (w 0x161443d8cf30c52 0x193a729c60910fa 0x21e47258e558afe 0x394c7274e4b907e) (w 0x220c174824712ea 0xa5435086ad01c6 0x3e43f8887f03da 0x2034413879b0556)) (q (w 0x395e4ab86929c9f 0x25d41748e598d5a 0x79c41387f11102 0x18ec16a8e4a9cb7) (w 0x181c72d85cb1582 0x385e07188831c2e 0x91c4ba85cb1c99 0xa5435086ad05d2)))))))) (q (q (q (q (q (q (q (w 0x1e6c72780f90c0e 0x38c441880d1c2e 0x391c0f387bb104e 0x33bc710843e9c2f) (w 0x18fc0b48d2899df 0x1c40c88227028e 0x844106800b00f6 0x5a40f08d289c97)) (q (w 0x2c03d8071028e 0x18f42d4820f1916 0x1e6c72586070c76 0x391c70b82a50556) (w 0x209c0718883101a 0x7b41a8887e80e3 0x7863f8880d03ce 0x220a1a8c9f30f75))) (q (q (w 0xaac3cd82a519de 0x784038882706a2 0x12322d4c80d01c6 0x26b431e49f389ba) (w 0x1a0c46888730c16 0x16a443f8daf0d3a 0x378c1278351054a 0x1fc440680710eee)) (q (w 0x1eec41380e31106 0xdac35c407183c2 0x2a4057803107c2 0x2b1423b84f309ea) (w 0x1a0c374893311a2 0x21d408582950d4e 0x2d4426588730666 0x21e443b883d0982)))) (q (q (q (w 0x12543dd883f0fae 0x16a607c89e486a3 0x2a4057802b0c89 0x5040e9864d14fe) (w 0xa5435386790d06 0xbac174824d0492 0x1fc43eb8877107a 0x16a407c8495104e)) (q (w 0x1eec3f883510f36 0x1ab4350829886a3 0x24fc56245a98216 0x2bc32280310532) (w 0x26b6085814d0152 0x11dc27983b7088d 0x19fc33e89a30de2 0x1af4348887f135a))) (q (q (w 0x934232864d0312 0x20f4123897504a2 0x3843f887d710ee 0x626413810b0666) (w 0x19340f281690ea1 0x1f5c43b883d135a 0x16a40c482ed1c76 0x132c43988750216)) (q (w 0xa9c3cd84c116a2 0x21e41a882a90556 0x1eec41387f1107e 0x2a4c4684189892a) (w 0xa9e12784c110e6 0xaac07c87d31bd1 0x1ddc6f182a70f36 0x20340f080710312))))) (q (q (q (q (w 0x209c07188830fe2 0x2c3467740718f76 0x39020c4c0e31106 0x91c4ba8e53093e) (w 0x38c41388831c5a 0x1fc40c4887f101a 0x7862dd8bf88313 0x21fa0c4ce450311)) (q (w 0xd541de42a79546 0x38c55188828667 0x25d4729864286a3 0x38c4418e2d048e) (w 0x209c0c4879b0556 0xd44406887f0fe2 0x181c2e5863a86a3 0x7ac1f08332877b))) (q (q (w 0x38fc23c84f3152e 0x1b8c7148933052a 0xba435686b30d42 0x1fc443b888112ea) (w 0x7ae413849d0556 0x7ac4e085871629 0x217c3cd80e31106 0x139443981891496)) (q (w 0xd442708875101a 0x18ac321418980e2 0x21e441f8b5116ca 0xcce07188830312) (w 0x182c43f8a4b1449 0x1a8432183518c0e 0x220c3f882e90d5a 0xccc3cd82ab01c6)))) (q (q (q (w 0xf864ba8827101a 0x21fc71682471ca5 0x190c3cd82ab0c0e 0xccc07188830fe2) (w 0xcce1f08827101a 0xf8635686a11449 0x2d445b285731c29 0x7aa24fc83f10f2)) (q (w 0x220c24f879b1496 0x21d442f818901c6 0xccc272887309c2 0x17f20f5c80d00e2) (w 0x153c4ea8b650c5e 0x127e41f887916a2 0x38fc43f81e71315 0x1a843718a25052a))) (q (q (w 0xddc0e98af88b53 0x13cc126824907d2 0xbac09f814109ea 0x1ab433a86f105d2) (w 0x1e6c52582ab0b52 0x21cc43a81eb093e 0xccc32084e509c2 0x209c0388189092a)) (q (w 0x20343eb8877107a 0x1c607188830fe2 0x62612a81790eed 0x21fc3058e071645) (w 0x634116843f0c76 0xbc41458e35048e 0x220c40682d302d6 0x21fa0f5c07101c6)))))) (q (q (q (q (q (w 0x8b4591863b0c0e 0xb34178824704ea 0xdde47585928667 0x193a21fcdfd0c6d) (w 0xccc24fc2d11c42 0x1c40f5879b01f2 0x16a640680e31106 0x1af631e81b71ca9)) (q (w 0x7ac3cd80f90666 0xbc440680e31106 0x19642f747d380e2 0x18fc2c985bb0736) (w 0x12744b8857f0a7a 0x182c0db88730c9e 0x16a417882470fa6 0x7ac3cd80f90666))) (q (q (w 0x1c40718883101a 0x326a0f5c88110ea 0x25c443f853d13ea 0x8b468b863b0c0e) (w 0xb341788161144e 0x220a2d4c881101a 0x239221fc0e3087e 0x10fc2dd863117b6)) (q (w 0x21d40b08a271a2e 0x16a4168864f1102 0x1fc4071888300e2 0x196632d8a24887f) (w 0x21cc353849d1a95 0x345c321860b06a2 0xa94169879b02c2 0x7ac3dd8875101a)))) (q (q (q (w 0x1fc4071888300e2 0x1f4e0db828886a3 0x16a41a882f102c2 0x220c3f881eb0f76) (w 0x2f921a8c07101c6 0x378c40680f912ca 0x1ddc12a82d30f36 0xd44071888302f2)) (q (w 0x1eec3f8888100e2 0x220c19987d28faf 0x3e40bc82f101c6 0x1c43eb81730f36) (w 0x59c40687bb06a2 0x127a199c07106a2 0x1c40718883059a 0x37a464a887286a3))) (q (q (w 0x13cc37d868511a2 0x1fc43bb8de31a2e 0x280a24fc875092a 0x181c37d887f0cb6) (w 0x164c1cd8b3d09ea 0x20fc43c857f16ca 0x1e6c32780f9092a 0x127c0b5827504f6)) (q (w 0x1fc4406835105e2 0xccc03880e31106 0x2b8c2f9427b90ea 0x13cc37a88d706a3) (w 0x5843bb8d1704aa 0x220443a84950c6a 0x14f42fb86428fa7 0x13cc37a88d70be6))))) (q (q (q (q (w 0xbc40b08a271a2e 0x21d413d87bb0fa6 0x1c407188830fe2 0x9ee19984951102) (w 0x5e43dd8b23054d 0x12dc525818902ce 0x2034199827b0996 0x1c407188830fe2)) (q (w 0x5d46be41899102 0x1eec320843e84f7 0xbc2153c18903d6 0x1eec2d482a70d7a) (w 0x62432087f103d6 0x7ae071888300e2 0x1eec42f817b1c31 0x62403881eb09c2))) (q (q (w 0x7ac13d849e83d7 0x2034071888300e2 0x18d470f864e84f7 0x21a153c2cd05a2) (w 0x161c27c887d0b76 0x5843a887770742 0x1eec42f82a702ca 0x22043f8887504f6)) (q (w 0x6240f584950c82 0x13f4071888300e2 0x1c400f818903d6 0xc6a038c0e31106) (w 0x38e2c989d50712 0x168a0c4c0a90b81 0x14440f5c59f0b92 0x1fc105427b8e36)))) (q (q (q (w 0xcce2e8863a854f 0x1eea13dc70104f5 0xfdc071443f9bc6 0x127e214850a81c7) (w 0x13e624d810b19d9 0x1c42d4c1a51381 0x17264fd84888b83 0x13e22fbce390e71)) (q (w 0x111a27cc10b12c2 0x2ea2223c68b0dbe 0x16062c985950b02 0x1604327c3a91779) (w 0xa4c03581f28d7b 0x8a431c406b852e 0x69428a41f3845a 0x1c065bc8b348dbf))) (q (q (w 0x165238dc0bd125d 0xc6a3e9c547075a 0x2fbc2c747d78aa6 0x1e9c2de87aa8fe3) (w 0x23ae12882e890f3 0x20944bac5871061 0x26b61dc86469317 0x27966b4897f1991)) (q (w 0x27d6464849b1121 0x17c24fdc5870ff9 0x187e38f82e90c3e 0x1682501c1bd1991) (w 0x16143964a278772 0xe844374af98dfa 0x13cc27a8433161b 0x2c8e2c388c0962b))))))) (q (q (q (q (q (q (w 0x44632586730221 0x1efc5d4c04910c5 0x1cc45d34bbd8eaa 0x2e9e33e86f10cfe) (w 0x2fbe17a82f90819 0x32563ae804910d5 0x93612681e505d9 0x2a4e0598a931555)) (q (w 0x1892677c035028d 0xad43cc4d298936 0x37f62a887f09afb 0x161c45e85131185) (w 0x71c4614e078b12 0xcac4d84e158b0e 0x13943ce432b936a 0x28bc2568e178f16))) (q (q (w 0x38660ef8cf2945f 0xc7c218839f14e5 0x2ea65d48754863f 0x1d8270fc43309e5) (w 0x2c5658a84f30866 0x38863d48d531819 0x12b44648d511819 0x1d7a58acb151c42)) (q (w 0xee459d4e218092 0x2af42c488a49c53 0xc4c292884910ce 0x3ec52b48498a46) (w 0x263e320898e914b 0x218252bc04910d9 0x13cc27b849b0742 0xfdc1a684689c6b)))) (q (q (q (w 0x1b6271cc6010bfe 0x312c3b54e3b8936 0x28dc3b74c4b93f2 0x161c3c14a3793f2) (w 0x238e24d88e29c83 0x100c6f180a70ecd 0x391e1d087529c8b 0x368629485271b41)) (q (w 0x392e2ec82790c01 0x2952726c5cb1611 0x164a727cafd093a 0x9940cb4e538afe) (w 0x2292137c24504de 0xe6c63048a5893a 0x19041638d8a9cab 0x397623084f69cb7))) (q (q (w 0x2dce01d856916e5 0xc5c18c84d312cd 0x126c3a943178c82 0xe0c1d84e5f8ec6) (w 0x342668487cc9cc3 0x18f2731c3310845 0x1b0a732c6411c6e 0x9ba733c4ab094e)) (q (w 0x9445c24e699b2e 0x15144454b858866 0x362e16b8d8a9cd7 0x39b643081030f31) (w 0x17b2737c92d0109 0x1d52738c5210a3a 0x15143014e738092 0x21cc05987f29ceb))))) (q (q (q (q (w 0xc0c17e853a9cef 0x39ee13c8d949cf3 0x2f1a49cc09b1271 0x190448f4bc78c82) (w 0x39f61138196923f 0x180a73fc10b0fcd 0x12545094e818aa2 0x2e2e29e8b8a9d07)) (q (w 0x9ba05cc6690171 0x46c4a6426f840a 0x13944304669823e 0x19cc0874e858f72) (w 0x1e92087c06d0c96 0x1fca339c79906b2 0x3a02743c7af09ca 0x173c3004e898502))) (q (q (w 0x15d45674e8b84f2 0x94421985f2959f 0x1e641608dbe9d1b 0x1fbc128886e9d1f) (w 0x92612486549d23 0x3a4e16b82d51971 0x3a560f683b90b45 0x3a5e2c781df1991)) (q (w 0x3a66461849b1119 0x19042d782a70b61 0x3a6e39c8624854f 0x124274ec5cf0bfd) (w 0x16244174e9f8766 0x161c4124ea1904a 0x3a962be8ae69d47 0x226a753c2d11b1d)))) (q (q (q (w 0x7c4604ea98b0e 0xb346ca4eab9186 0xb346bb4ead85a2 0x8bc2d84eaf85a2) (w 0x164a758c6410446 0x1243e646a98d52 0x3ad64388eb38ec6 0x65a75bce730f7d)) (q (w 0x35966ca86411aca 0x91457580bd0021 0x3aee71c863a9d73 0x3af63ba844510dd) (w 0x3afe448810b1039 0x2072760c889032d 0x111439e4ec3888a 0x13d475e83a10ec2))) (q (q (w 0x99c6114ec589e6 0x1d663ac81969d8f 0x2322513c5bb144d 0x1db2764c789088a) (w 0x36f442f4ec39d86 0x345c2718cd69d97 0x38244414ecd89d6 0x382627589d709c6)) (q (w 0x3b3e3ba8cb114b5 0x21c2768c4ad0f51 0x3542769c799095a 0x3b5627b84f30936) (w 0x3b5e762849b1d91 0x3b663c484351105 0x3b52768ced11191 0x2bac06e4ed59dae)))))) (q (q (q (q (q (w 0x10d43c04aeb848a 0x126c52a88d09daf 0xb3c1658ec094ab 0x202c52a88609db7) (w 0x2ed42aa846894ab 0x3a9a2aacdcd0d22 0x25ac4684ea78322 0x181c2aa4edd9832)) (q (w 0x224c66b8e348aab 0x38d67628ed51cbe 0x29564388ebd14a9 0x397e40f810b1125) (w 0x355a76fc38309a1 0xe843af4ee18596 0x14dc2ca4ee390da 0x2fce1688bf29dcb))) (q (q (w 0x1824168857b0bc2 0x336e66d880e8af7 0x360650d8d810bc5 0x3b9e0c585491991) (w 0x297a774c0fb101d 0x16b42104a5f817a 0x1d822d6c0cb1b0e 0x3bb64378eeb8092)) (q (w 0x3bbe53f88d10f39 0x27fa3d0c7a1032d 0x12b46a949ff8316 0x348443e4ef19aa2) (w 0x1db421a880c9a43 0x3bd637b87a49de7 0xf3409589c714b1 0x184c6fc4ef78c22)))) (q (q (q (w 0x391611a8e449bf3 0x2fca749c2c91d25 0xc4c67c4bf38c12 0x35e60068d7899f3) (w 0x2dea5f5c61317d5 0x18745174b7b8c22 0x3a9e00f8ea6945f 0x35ca2bdc1910af5)) (q (w 0x6346d64d7384ce 0x27366b489cc9b5b 0x363a1a4c3130691 0x18346d14d8f8322) (w 0x2cb628f8b2c9b47 0x3a02344c51f0d11 0x64c2c04e8184e2 0x1af60c986bc8b03))) (q (q (w 0x37f25abc19316ad 0x35a43f84dfd803e 0x11b6738846c8fe3 0x3be6289860f0b5d) (w 0x29626bcc00f1af1 0xd1c1a44a598c22 0x38e6b480e28693 0x37f25abc2d716ad)) (q (w 0x3bc42794dfd831e 0xc4467b4ef189ee 0x214c60d883c99ef 0x7740cb485385ea) (w 0x3bf60818c5c9df7 0x25dc31d8c151a6d 0x157a77fc1950c16 0x29fa2afc9a30e22))))) (q (q (q (q (w 0xc042d74f018146 0x3c164ce880c9e07 0x1e42783c1030f55 0x20f2784c80f0946) (w 0x10ec3c14f0b97de 0x40c4454f0d90fa 0x10cc4084f0f8f46 0x1244344f11901a)) (q (w 0xc0f84f138eb6 0x3c566b48efa83e3 0x3c5e46185851179 0x3c6645f85851171) (w 0x273278dc1990575 0x1cc462645578aae 0x22642c488629e3b 0x3c862c488709e3f))) (q (q (w 0x32f21a5c34b0049 0x3c6c6b48a291aae 0x16243ad4f239ad2 0x3c9e79088bc9e4b) (w 0x3ca645084331105 0x3cae66481b90aad 0x1e926e8cdd11031 0x2232796c7a30b0a)) (q (w 0x3202797c88b0b0a 0x2b22798cf2b03ba 0x1d6a564c2fd061a 0x1243ae4f338092) (w 0x3cde24d888a9e6b 0x1b8c14a8b0f1881 0xb3c1784b0f8d42 0x3ce602487c8859f)))) (q (q (q (w 0xabc79dc0f90529 0x35d62518d749e7b 0x12d479fccf90635 0x9a44ff44b38966) (w 0x3bec4e64269831a 0x35a478d8a291aae 0x27340ee8f2a896b 0x2734321856704d2)) (q (w 0x65a25ac4b504d2 0x12d479885771dc2 0x6940cc89cd1ad2 0x399c0218652896b) (w 0x27fe76787b88087 0x1d1a733cf111039 0x3bee4058ee18092 0x1ef2775c16f1dd5))) (q (q (w 0x1f2a78dcdc51b82 0x29fc3d14f2b9dda 0x35a46a74f318f8a 0x1f1a25ac4b519aa) (w 0x69425a4d4f9e6a 0x3d061018da6896b 0x37400780751911 0xc045644c89848a)) (q (w 0x81c6d34ac98612 0x264e06889929e87 0x34a27a2c0cb1a35 0x1b625c0c49b1702) (w 0x80c0084f47893a 0x32c38d42038546 0x49408b871c8e37 0xecc24a8ab29e93)))))))))) (q (q (q (q (q (w 0x1702249c493091e 0x2ace21484330842 0x26fe0938ca7137d 0x329e03a871b1485) (w 0x11e423b83e517e1 0x3d2e1e185b297e3 0x427a2cf451485 0x13042464f4d9592)) (q (w 0x183416482029e9f 0x81c1e98c769ea3 0x8ac078828c98ef 0x3d0c10a80810332) (w 0x3c6068820707a2 0x3d0e09281290e55 0x3cb27a9c5851061 0xfbc6b54f55893a))) (q (q (w 0x20ba6b5c3db0622 0x61c2d14f539ea6 0x16144344f57830a 0x16244304f5990d6) (w 0x22da7aec88b1eb7 0x14c445b4dcb9b96 0x1cec2af8c1b0b3a 0x13cc37886f30daa)) (q (w 0x3c6424d85bd0772 0x38c22afce311e2e 0x157e2af8f5f8866 0x19ac4e987ad0005) (w 0x2d4c17480b7048e 0x2be40078203054a 0x40407d80ff0036 0x1b5454488531836)))) (q (q (q (w 0x1bc436c83b90d6a 0x38c478c8f2d0df6 0x18347aa823509e6 0x7140e3855f1ea6) (w 0x37647a84003896a 0x7140e3855f0006 0xba2001c1c71ebe 0x126c670401b83a2)) (q (w 0x109205bcf171e32 0x34405b84291392 0x327c4c48f41048e 0xc7a680d10332) (w 0x2a0c0e284eb038e 0xc0e38f2e8007 0x3fe6b58c8c8007 0x1614101c58910d5))) (q (q (w 0x3af2429cdcb0cd7 0x214a4e4c8cf0b12 0x7540354c9f8392 0xba43138e7104ba) (w 0x1ad432d873111ae 0x1bcc37a8bd5055a 0x126c2798f530df6 0x2f5611a84331e2e)) (q (w 0x233e46785850f05 0x214a101c203116d 0xab45c04ce19532 0x22f46ecc5bd1ad7) (w 0x1c346ec89489c63 0x17b26ecc94b129e 0x1b5446b8c1b0a5e 0x126c27986f10dea))))) (q (q (q (q (w 0x205c40d881f0b7a 0x35ac4124f518866 0x35ae2c48871146a 0x12d42e08f510866) (w 0x38c44174f558006 0x17047a884331eaa 0x21b2718c003096a 0x38c47aac8b90b12)) (q (w 0x284c4b38d5e9c63 0xdfc1b24f5f8c12 0x15cc2b58f5f06cb 0x214c7188cd50c12) (w 0x2fea1bfc517193e 0x17b42f8852d048e 0x1bc437a873b11ae 0x207c24d85bd09e6))) (q (q (w 0x22f2296c8171036 0x1cc46b5882f18b6 0x34429684f30de6 0x316e6b588bc97f7) (w 0x12d42968bfb0936 0x19aa296cf5501a2 0x2fee5e68dcb179a 0x327c7a680030a5a)) (q (w 0x1642296c37f09d6 0x99440c8cb90aee 0x205c761890b0b0a 0x35ae15689da8b23) (w 0x21c46e5c49b0b7a 0x22f2718c247104a 0x38c42c4882f1b96 0x28b26e5c247096a)))) (q (q (q (w 0xab417486af0e62 0x20cc463890b0936 0x10a421284b51b96 0x3792485c24701a2) (w 0x2f3446782651b8e 0x1aac2c8890b19aa 0x109403f8da70332 0x14b421484451566)) (q (w 0x13ac1bf8f4d01a2 0x29021bfcc9f0006 0x2a646e8452d84be 0x2a642cc8bd48b23) (w 0x2a8c00185910b82 0x3d32001c4b506fe 0x327c1bf800301e2 0x3202001c4eb096a))) (q (q (w 0xc7ae40f18aee 0x3c644928f168007 0x164631a8e3686ff 0x18d640b85891015) (w 0x214a467c07f1569 0xe00186430c2a 0x3d2485c227170d 0xa5a1a2c341068a)) (w 0xad47964a2d8556 0x33a41bf8f171ea6 0xdfe00184b5023e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,614087780911355069657749856353),(13,1441187618644959277),(15,16980582593),(28,75566497802060897743159500),(33,136129065544266653944101787685919234596870),(53,6368958896100940945220406138470440),(56,117660227911766),(66,1139547606466412574),(67,1139548161054695612),(71,527418073891008798754985894024),(91,5111766453829881565606358947659832),(92,118477903405421912725274630),(102,873798943695364234),(105,1121523863249158325),(113,121510599196866),(114,11437274089915626496022),(120,136355214311597),(127,599232500440088165882096926854),(135,1683603422718953213516427619811334),(136,1825580289944514897476308764278790),(144,75566534695549045161828491),(153,878304192523108507),(154,981886983952629915),(155,1126021967399051459),(156,981886983818403975),(196,117570471175457090184601610),(207,8412557571909225906311),(240,139103993299061),(245,921139219441970303187357696050),(248,1338782651207984607975840436797446),(249,1139548160517415093),(250,2312442300355490579888528234397714),(257,15705358442),(263,134704335896755),(266,8966117537701804040339),(269,14020966716625669070901),(289,837771247530205330),(292,1012665177679264895597375979554),(293,123617129618052973334986786),(294,1441187618577784849),(297,157240296464410),(299,1441187618846318617),(308,9298028310144560210076),(311,73450656099160081095139478),(317,8276139231400080858977336694308914),(323,1116998273120780440),(325,1116994424628682904),(339,73753441132048326315131060),(349,1026926830597660840),(359,106115221528733),(365,1135012671898730652),(366,1121502422638190765),(387,14794739153262386675778),(395,9335083948771970334876),(399,436896997912944662),(403,12027736546106405347334),(405,16308748318),(407,117661167575174),(408,126457260597382),(409,9335178534809304211644),(418,7416487435122425118868),(420,1135044011537080521),(421,92368641532038),(424,1693483210384277560),(431,12175328513094859710474),(434,121510666264714),(435,75566497802060347382907018),(443,193529884975196),(447,188591443229069758650995901045639611783657628730400856),(478,1139547611231649980),(479,12470512453668838203410),(490,1089990970954121427),(491,981902380739747986),(492,1089988771796639890),(493,1089990970819895442),(494,1089990970954113170),(496,11843327642267988451354),(502,2535548817783202240660741470543901),(506,7859263338288086687922),(521,14564114486),(527,999917878962053270),(534,122408203798455938494070850),(543,7896026205551489368087),(547,2434136767347830231678982132613144),(550,8412692696941886718105),(551,8412728726839155589314),(557,8412728726838417309849),(559,9187505493132019597506),(560,860241),(565,1117015867454570648),(566,62476231120297846563851675032787419202),(567,3579082731499056414794),(576,995413179554291858),(580,1441220604597829661),(585,5071152112486502116943268841971734),(591,1013431976714698841),(599,2028478672963555933725056765018140),(601,8523422706478744297666),(602,136354341593271),(605,8412710713539151020189),(607,75264155229776005848113212),(610,8412728729037172129949),(612,819734302320672799),(618,1135030266232520860),(619,9335110969269954388122),(631,12987070831177367224400),(632,963853886832238615),(636,69292378575947752997978706248991203359),(647,10551947470167238500377),(648,194620672491619),(650,15705358563),(651,16242229475),(652,16242262243),(662,13872496542762008059929),(671,2454431560583041301546289728946210),(672,75567051303474946289451189),(673,1621353597059530792),(682,5132066197314019215469570044534936),(683,9298276034515498795176),(687,623994928446030515680458842203),(696,1639370194860736556),(701,9335169527061300125869),(704,1121512869408030893),(705,1135037413930541228),(712,9335079443522806890685),(724,14362796118),(725,986394981693612166),(726,621519350156129751178126221465),(735,13872496542212319518776),(736,14362820694),(737,139103993389225),(738,13724918087124272185396),(739,1099011912359174291),(740,37781330209935160944861210),(751,1135043461982863572),(752,75567014414489848808702132),(753,1117027414004367540),(754,1135041812513841332),(755,1135043461982617780),(763,209460992106522),(765,12483125306),(783,1020159311048953521966351392824),(793,136355885326525),(794,15436562490),(802,14351864145614343323654),(803,13651153631026661179442),(804,14499438098204019736582),(805,14647012050793696149510),(806,14315123789751604543522),(807,1026937277300359313),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,309521584070576447955929595929),(812,15975398314778928013338),(813,3547451),(814,1860111448459337810),(815,3285257),(819,3318037),(820,8264983604474263158880),(821,1917031),(823,3514649),(824,3547417),(825,1053928080819183644),(827,3416349),(828,3514653),(829,3547421),(830,3383583),(833,3514655),(834,3547423),(835,259998239548003133278107533346),(836,32947139636544433371283490),(837,14499591248083033849922),(838,14315123807345938333762),(839,963220717485135060304172531784),(840,1139547611231617208),(841,1396182409300860978),(842,1666430276136091730),(843,2892087),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,1878115402212147260),(853,16644907207),(858,3547457),(859,3252579),(860,2028448957264014187361744988487686),(861,14647165200672710262850),(862,1121512868468334737),(863,14942313105852063088706),(864,124804368777350),(865,15052993570294320398402),(866,80273610948643),(868,156547503123621811077211596800599509188642),(869,3187019),(870,9039931532844889342146),(871,3187027),(874,3383639),(876,34760196396652087829258262),(877,3514711),(879,15705333943),(880,80273610948675),(881,3383643),(882,2842911),(884,3514715),(887,15704997946),(891,4612172460518827057181),(892,711649014735487006),(894,1035908187906162790),(896,5132066195198731090558293689041090),(897,262474119589653374185372729350),(900,1819514179955556396),(902,1089951383434608754),(903,16242262130),(904,3416435),(905,3449203),(909,6752197464743073595478),(910,702641815480746012),(912,37783396497499936803749944),(913,1135037413930401964),(914,3039547),(917,1116972981198831736),(918,1053922586415644778),(920,3416445),(921,657604719695413264),(925,3383667),(940,810742502202146832),(976,810742502202245148),(993,76473561164692741804105885),(1001,15503794321),(1003,8597209675625615868073),(1016,9298280537013198717100),(1060,1876182),(1065,1917158),(1084,9298248970029465772060),(1106,3579078226246335963158),(1114,76171477310752275358351477),(1125,1026942225639678146),(1126,2629919),(1127,116010826260627),(1128,1288079525166702614),(1129,86447346669393529881427990),(1130,1126002723125698587),(1131,3449209),(1132,207262304403512),(1133,8264979067335235330075),(1134,1094503917638443206),(1135,1094495120471548102),(1136,3579064711049407315990),(1137,37783396443450693089165368),(1138,4464634536726706651192),(1139,2892063),(1140,3088695),(1141,1441218405574606903),(1142,2892091),(1143,2028448957264014187371642338213922),(1144,137454793089219),(1145,100615380738099),(1146,309521584070549424160954171448),(1147,10551947485560669921311),(1148,96722109052197495596605496),(1149,129203219939358),(1150,100617259786263),(1151,106393515870361244291309648),(1152,8965991420966902775942),(1153,11585118278274758623261),(1154,1121530462734844057),(1155,1135043461982617785),(1156,1900749),(1157,1139548159443640499),(1158,9187577560622870315190),(1159,1139548161054310573),(1160,139105000128685),(1161,2629947),(1162,176475643273266),(1163,562985691509096498),(1164,8154325639884241059904),(1165,139103993397456),(1166,1121523864993988761),(1167,9335174031209878143154),(1168,1139548160450642122),(1169,12953493683),(1170,37783396492990289057349692),(1171,209463475404880),(1172,136905573990601),(1173,1139513522008596634),(1174,1139548156289335326),(1175,963850593868234838),(1176,13688047119174080364604),(1177,3514721),(1178,2892097),(1179,176478126571600),(1180,5571353610007043366938),(1181,209461327659064),(1182,2892123),(1183,2842939),(1184,2580767),(1185,981864992377716826),(1186,3121499),(1187,29319845686888028321480733),(1188,1134987379708313724),(1189,864771402066083904),(1190,1008886590141939808),(1191,837749804301860922),(1192,6862904954082770862138),(1193,9335079445721964413122),(1194,3579082729848245289008),(1195,3383607),(1196,4464634540572849659926),(1197,4464634531777360658488),(1198,2629943),(1199,176475374805014),(1200,1414228693312036890),(1201,2810167),(1202,157783677132822),(1203,139105000005852),(1204,3449175),(1205,2810143),(1206,3247018808625449877526),(1207,3088727),(1208,139105067139265),(1209,819735405792378934),(1210,128655745998912),(1211,9335079443522806939842),(1212,9150593984536427307062),(1213,2892119),(1214,1121530462063755417),(1215,128108406931628),(1216,9150593972441799458873),(1217,139105000005820),(1218,1135006073687965820),(1219,16779059415),(1220,16980361403),(1221,15705047104),(1222,1126033512875180210),(1223,1004406083547447435),(1224,1008909130667180128),(1225,8191340775807120760979),(1226,842260551895662682),(1227,999901932284985483),(1228,122060220686486),(1229,2580791),(1230,9150422813659485626426),(1231,16980361435),(1232,8302030243596516425758),(1233,3416411),(1234,27506309415048039130251290),(1235,1135044010932404326),(1236,12765664863547799822362),(1237,1139547611231748312),(1238,111830250545370408986271794),(1239,9335079438574266417346),(1240,15436333086),(1241,128653464297502),(1242,15704768542),(1243,1134992872366907451),(1244,8929061886975671803965),(1245,9298212941231439749181),(1246,136904835317790),(1247,4503237214734392859451553603436630),(1248,15436791894),(1249,80273610948686),(1250,8265123215508995563547),(1251,137455262802130),(1252,9150621011629736468569),(1253,8191327264458348347539),(1254,136355281420456),(1255,8486340030308973068315),(1256,15369437304),(1257,842274297670262931),(1258,1777865),(1259,1135030266030686301),(1260,1135035761374363817),(1261,4612208486566060326968),(1262,15704719384),(1263,1126002723596443802),(1264,37783396497499936804012088),(1265,226503757889592),(1266,138554170048684),(1267,1026944424327389378),(1268,2028404384168011861222355525255174),(1269,13872496542762679066649),(1270,9298275992726473170974),(1271,9150639008432972570679),(1272,173176772771862),(1273,9224385467731911786650),(1274,9298276025712023183453),(1275,544992735355396121),(1276,1116976274834137143),(1277,128655074910262),(1278,292766965087797274),(1279,86445059002895919177457742),(1280,9298028310144627318940),(1281,138554170474683),(1282,14020088512500852293692),(1283,118208171557011),(1284,3121467),(1285,129757406134416),(1286,1589837195895308344),(1287,1139548159443116093),(1288,2213875032013178028058),(1289,139103993299125),(1290,7084261359569871495198),(1291,1116999922856960055),(1292,13651108582383788974135),(1293,1117027414004408500),(1294,37782510941179011878084630),(1295,2398346976349900914710),(1296,1139548160517701813),(1297,1139548160517701805),(1298,11585073225236054728730),(1299,13651694059681800183858),(1300,106115490046121),(1301,129757875929289),(1302,1414166021081899034),(1303,8227950487142316875806),(1304,1126021967331745946),(1305,12986944727638820380743),(1306,1135040155125456974),(1307,1116998270905163831),(1308,8412728729038447247554),(1309,7084252354570109820987),(1310,68916963067816319242567703),(1311,1094503917571219669),(1312,13872496542762007986201),(1313,684627416971264024),(1314,9298280542513307254996),(1315,1139548160517701693),(1316,9335110972568355045570),(1317,8043744272225300602907),(1318,1126033512673812693),(1319,1139544861244612796),(1320,136905573990569),(1321,560806112327559904653583697038207839625245),(1322,5111781304273026537844242173386774),(1323,133048557625361),(1324,8966144560948835467414),(1325,1288077324264357913),(1326,1094498968359362743),(1327,828762948898070675),(1328,3394610777814538117142),(1329,16617195862012337906097615151594356742),(1330,157783945601050),(1331,3210003717240777842713),(1332,9187491980683735875734),(1333,9224358428539813773471),(1334,8228067599425534058550),(1335,16711999696),(1336,188572754444368),(1337,3579064714900986707990),(1338,13872888358678435471385),(1339,104576031414278396255133725),(1340,125356406538379),(1341,1040456871268745362),(1342,3247018808627060531226),(1343,1288061931101593622),(1344,3579060201952221806617),(1345,16309272763),(1346,1139544312227045589),(1347,12765709902292852490266),(1348,3579082731499056414746),(1349,1139539913509396685),(1350,1126033511599218739),(1351,12765628834750780792858),(1352,1396214294534086678),(1353,3209985700644520189978),(1354,2066283061724846440470),(1355,1585333595798102089),(1356,16309379294),(1357,32342160285471893740576790),(1358,136905573728425),(1359,4612122915974116999197),(1360,1121530462130856089),(1361,16980533470),(1362,69521425955105635693035714),(1363,1121523865061089449),(1364,1121520017039089872),(1365,1288077325875011610),(1366,1067476821644869837),(1367,2515308503280075497729613917339700),(1368,10588976081698453446681),(1369,67103131458874879391834201),(1371,16711876777),(1372,136904701575337),(1373,9224493566767821938869),(1374,8560329705974331408578),(1375,136905574113496),(1376,1139547611231781084),(1377,9224493566766748197045),(1378,12765561280205473407007),(1379,1117021360649674841),(1380,9150593988936689279159),(1381,76171551124784806201295058),(1382,128108541165702),(1383,15772262545),(1384,75264118786712700272050370),(1385,3579082725449796042778),(1386,11437373169657520209951),(1387,1139544312226996437),(1388,1589803657770450970),(1389,9187518998982025470131),(1390,1126029664987136075),(1391,12952510521),(1392,9224241334399142174874),(1393,1933417),(1394,981904030141407378),(1395,136905037242576),(1396,4464634531777360658457),(1397,64684320575458384909893778),(1398,1121530462130938039),(1399,118208171557014),(1400,16309248159),(1401,10551947485560669724697),(1402,1441187618846343197),(1403,14832763085),(1404,1053968766440915078),(1405,1292599620488855608),(1406,10551947485560401289245),(1407,1126033512673747122),(1408,9224218816401005338781),(1409,4612172457219889520669),(1410,1121529913381945557),(1411,1022417731398590602),(1412,75566866831521262576779476),(1413,7626953570371634206016490371997718),(1414,1116958684795772945),(1415,68626466488985379665682959290887020570),(1416,1121530463137849528),(1417,1121529913382019285),(1418,106394770402078996147478615),(1419,299616249518986732073845473305),(1420,1292583676697788442),(1421,37783396492986989851140125),(1422,1558296054712623130),(1423,940939013525403965817992208413),(1424,157784281153592),(1425,136355146301519),(1426,9335178535359059812509),(1427,12618009843415447429145),(1428,12617969311018800898073),(1429,849303340732224389175256293432),(1430,32947139672586426409041964),(1431,10589367913558135283737),(1432,37783396497488939070218296),(1433,601707171482019217629267410998),(1434,626472924218563573681246240962),(1435,999917878961684563),(1436,114857140314784724117061689),(1437,12765709898993713274909),(1438,626473226450018471840713294012),(1439,76473782579687914410311892),(1440,1126003273486254131),(1441,16644915320),(1442,15772287181),(1443,9224435015574619922637),(1444,34760196396652087829258319),(1445,16778977439),(1446,113652309244507546731610184),(1447,972895731106177177),(1448,9335079443521531822237),(1449,1441218405574606873),(1450,73148203422957272563351750),(1451,1139548157698744477),(1452,127008761258182),(1453,127008761372873),(1454,1121524412534538294),(1455,15772401851),(1456,1094503917571203273),(1457,15839338695),(1458,1933513),(1459,623996742166823858302160109778),(1460,1094504467595583690),(1461,1139544311555875029),(1462,1139544311555596466),(1463,16617053865335653605904364094353457158),(1464,846853145309220565352855535686),(1465,1941707),(1466,193520556769359),(1467,15772377247),(1468,129207784661197),(1469,16309248215),(1470,15772377303),(1471,15772401883),(1472,4612208489316584456252),(1473,4612208489316382900253),(1474,36573585126071831024336951),(1476,1135043461982617789),(1477,15838552145),(1478,73450951463264434129682626),(1479,8523395679932774531207),(1480,139103993274569),(1481,6369280803736230665563365718851643),(1482,8744815164959368052930),(1483,73148535482366097423524041),(1484,8523422706478140170434),(1485,5071201634622283522776726666641612),(1486,9335142501614104477897),(1487,1139539913844850889),(1488,1585335794821365789),(1489,136902151209143),(1490,1139548161054572749),(1491,86749614864629408065093692),(1492,123154966773791),(1493,9187505488733838868674),(1494,8560329705974532849858),(1495,9187505488733100589209),(1496,76171514204268464082493656),(1497,1135044011537137865),(1498,1126033512673779925),(1499,9150548930945954291766),(1500,1441220604597854264),(1501,1441220604597854256),(1502,123155906691168),(1503,1139547609687875765),(1504,3579060207452397232153),(1505,1121529912375042229),(1506,1121515068766740661),(1507,8228090130622240235674),(1508,1135041812513849533),(1509,1139539913106366621),(1510,16980467934),(1511,16712040617),(1512,139104932946089),(1513,76473229105300411766177986),(1515,75264303285685782591512770),(1516,1860037229746470986),(1517,1933393),(1518,1121529913046163637),(1519,626472924476854024459007885506),(1520,75264155229776005848113211),(1521,9335178535360200933549),(1522,1288059732078313497),(1523,235851754438736),(1524,9224466514930870706330),(1525,1121529911972421813),(1526,15839502541),(1527,188022327369750),(1528,470970237928200221631537325737655631298570),(1529,1139544861915488429),(1530,9224218816399394660499),(1531,3039575),(1532,139104597401820),(1533,16980426974),(1534,7121294492848293650486),(1535,8265136760399987286172),(1536,93696068076206599713513494),(1537,9224493566767822184658),(1538,7121294495598012334134),(1539,851282596369686674),(1540,15839584425),(1541,626466576841461225469494444186),(1542,1585333595798167632),(1543,37783174906860530037088278),(1544,9261233907786281304210),(1545,4464634540575601393744),(1546,9335178537559559733453),(1547,1121523315305160857),(1548,12618090910408166268950),(1549,12618090910408166268998),(1550,37783396492985339442855992),(1551,619043469044415206315850285190),(1552,190769294434330),(1553,1139547609419415733),(1554,9335178538107838890165),(1555,27808651491856697866313753),(1556,1139547610493157557),(1557,5132068675008150652491811234914498),(1558,138003206561927),(1559,9335178535360066715853),(1560,9335178534809304006837),(1561,70126110248358183530201282),(1562,15705309280),(1563,136904701657286),(1564,1121523865061171369),(1565,76473782584179418134610125),(1566,76171514217785310546690228),(1567,76171514204269013099806900),(1568,12765561280206010277917),(1569,14161207434),(1570,999917325447807111),(1571,12214689846),(1572,15704965174),(1573,1116992773347090489),(1574,14020088505352482938909),(1575,4464548965583463874585),(1576,123615100291544634567647238),(1577,1441220608355999797),(1578,15436529718),(1579,819754099772031030),(1580,13651153631026661310546),(1581,41875590779859384786666465454927315003),(1582,3579078226249758515226),(1583,12765556771658379354138),(1584,16980467920),(1585,235851754438735),(1586,284755528881373903497284157510),(1587,309519770017737215563648335942),(1588,1715985815358570584),(1589,37783175050993312446734415),(1590,15772401872),(1591,100065222246431),(1592,123707273224246),(1593,123707272380444),(1594,2312442309725920209139147519655954),(1595,1094498968963309715),(1596,14362935495),(1597,8191327264457342075018),(1598,571996609764109550677930729494),(1599,14899962043),(1601,5071174398127919812001342900322442),(1602,292766965087731738),(1603,292764215570276374),(1604,41542715769455781328310738345587310726),(1605,75566829861463123251609746),(1606,8486502191235264069766),(1607,69521425968616430548181126),(1608,1094498968963571890),(1609,73450582456316567458594962),(1610,128652524994591),(1611,626473226745148367570164220060),(1612,111829918476942290041921591),(1613,1396179110363332663),(1614,29922832695026112912244742),(1616,176475374805042),(1617,13872514559911175979064),(1618,15532721526545035624504),(1619,55314075418151553732362264),(1620,963870386017198219),(1621,8191178614880360022102),(1622,136905037054153),(1623,12617969311018801094687),(1624,837756402579128347),(1625,1585335794821431325),(1626,4908912643605202259445476209877192),(1627,1089970077414260850),(1628,837768498281513018),(1629,34760196396652087829258266),(1630,125356876398760),(1631,125357010616488),(1632,810742502202261534),(1633,864790096045736000),(1634,76171551124784806201073842),(1635,1135037413930442924),(1636,138554170474668),(1637,999901932285010067),(1638,6936818044361583542419),(1639,1585320401323024401),(1640,4464634536726975152184),(1641,128655344107655),(1642,139104865796269),(1643,9150566928848098377817),(1644,1044960472976752834),(1645,8265123232005697019962),(1646,16980467944),(1647,118208171556999),(1648,16309338334),(1649,2535600817008393658009086796701713),(1650,4612122917624928157722),(1651,118209782210714),(1652,1135026963334570077),(1653,1139547611231781052),(1654,8458383848191200402402953375744026),(1655,8117414155484147122315),(1656,1135028616763613340),(1657,16712040679),(1658,129207918559400),(1659,123159598211216),(1660,15503990985),(1661,16980189357),(1662,1121523865061171383),(1663,9335178535359059763357),(1664,75264044968212307621019794),(1665,16711811241),(1666,128653464494110),(1667,68917073752787110309036226),(1668,9298140884736309698590),(1669,1094503917571219657),(1670,9335174027362191507637),(1671,1008923974476701785),(1672,1117015863091470423),(1673,138555177124009),(1674,5829855740962542395422),(1675,1117015867252736089),(1676,963853889651286094),(1677,8191029988944757440598),(1678,8043744303020015943879),(1679,70428415494743934782554306),(1680,8634085150470546735193),(1681,4464634531228745654297),(1682,8929233021562488823895),(1683,139101174431917),(1684,14020088509750865256508),(1685,1058472916629209118),(1686,9224435015574619898060),(1687,8560298174177856389209),(1688,128658095636652),(1689,1121522216330772632),(1690,8458230325794783856397525666996250),(1691,76473598022154291630325941),(1692,5132068671078256096845052765372572),(1693,1008925627905581208),(1694,23576488605835282576654342),(1695,134703127953589),(1696,76171551124784806201032882),(1697,4612208486566060294173),(1698,8966176093294126874824),(1699,9150454358654328348824),(1700,15637995702),(1701,235851754471512),(1702,139101174423733),(1703,1053929183887835215),(1704,1134986279256858705),(1705,702640713217220636),(1706,15906463930),(1707,106115490046133),(1708,1008905284121591904),(1709,616567892451844588970341572791),(1710,68915560944106289157628051),(1711,125356607963308),(1712,12802603403636021887036),(1713,9224430508676457644236),(1714,8670974137219241312424),(1715,137454725931226),(1716,229),(1717,4612208486566060318776),(1718,136355281404087),(1719,136905574113464),(1720,106664910012554),(1721,1121523862846480534),(1722,114852565094406981922807837),(1723,1116991675178483832),(1724,107214665932886),(1725,846824135148410040490903928854),(1726,702630266581557309),(1727,75566571647587286406357147),(1728,74962440810696296556298390),(1729,37783211917454912755327005),(1730,75565981279712185561596051),(1731,968375087236792473),(1732,15772483811),(1733,1139548159443574941),(1734,13651113095330339184727),(1735,9335178537559559471277),(1736,309521584070549423607439925273),(1737,1022423230701822124),(1738,124806650757288),(1739,8412557571359201657000),(1740,9150566931049000927325),(1741,8929206002164486258781),(1742,9150404784419448447030),(1743,103367400738063698075312153),(1744,139103590383803),(1745,76473708765686720051503284),(1746,103367622207080622914215958),(1747,968375087236792467),(1748,69823878640316744065187990),(1749,1094501713648107550),(1750,9298280542513239957673),(1751,11437499272096421175318),(1752,1121521114201645228),(1753,1139513522210095258),(1754,1004423126850265222),(1755,810742502202212376),(1756,1139544860909068476),(1757,1053941280395296874),(1758,122609975640142),(1759,98967590600782),(1760,981870484633411611),(1761,828761299026772088),(1762,711654509138894875),(1764,3039519),(1766,1139547611231748280),(1767,1008926170479853643),(1768,128658297012282),(1769,139104127189160),(1770,7896044219949998620695),(1771,119857371807834),(1772,343044838897861666602856148162116303151192),(1773,76473745614134475633656002),(1774,12081004712),(1775,136902151184556),(1776,6862891406993494630427),(1777,963870386016215063),(1778,1035926881885814886),(1779,1396163716999208991),(1780,10551803352778528759833),(1781,1441187618913443865),(1782,968380582781444234),(1783,1121523315305357481),(1784,10588994098295986184221),(1785,16711983320),(1786,1135044561695826115),(1787,1121498023584800846),(1788,1099011913835569335),(1789,3394610777814605455386),(1790,9187352353150288101545),(1791,15705227350),(1792,122408351372412926619615298),(1793,123315045737123898500644930),(1794,9224218816401206624403),(1795,1135040711994867791),(1796,9298163401634934923350),(1797,203963433967666),(1798,1135044011000398055),(1799,1396217597028425783),(1800,15839535249),(1801,8671019180364488376514),(1802,138551015473231),(1803,1004388484850630684),(1804,136904701354157),(1805,4612203968122623295543),(1806,227053178150938),(1807,1585333595798208599),(1808,1089950282311917599),(1809,9187573050425703407810),(1810,194067829317658),(1811,75566829861467523177136274),(1812,104576695600647841765384221),(1813,1445718706264408119),(1814,4243043903918284668983),(1815,1896078669001457719),(1817,1121529912375124149),(1818,106394770402113081545195617),(1819,9335115476168250974402),(1820,75264635291046463315312792),(1821,37783175050993312446734358),(1822,2398346975798534291481),(1823,12765583798204147130397),(1824,128653061644312),(1825,1585320401255923789),(1826,711652309847171095),(1827,8043428987816060264527),(1828,75264192587193745604542617),(1829,1139547609419391129),(1830,626473226929701381098629152980),(1831,29319808829440772280672285),(1832,139104999932077),(1833,16980246701),(1834,16980467793),(1835,1860053170920022066),(1836,1445722005201936434),(1837,1139533316036714669),(1838,193521093714008),(1839,9298140900131283918875),(1840,1008927826593251472),(1841,69521204589670402100478086),(1842,76473265980771411493929148),(1843,9150593984536695742522),(1844,68915671624570731414888598),(1845,1121524414950457434),(1846,981870485908709403),(1847,1139548161389608990),(1848,206716307021912),(1849,1008885487811289119),(1850,136904701575352),(1851,8043744286519219970071),(1852,15571148995),(1853,9187500967539139477657),(1854,1103507265045233832),(1855,6863008500583537827867),(1856,136903694672041),(1857,139103992979549),(1858,122601586933790),(1859,1004402778501988382),(1860,136903694557337),(1861,1121529912375025817),(1862,113643491624268673533354039),(1863,6973711527561803710492),(1864,1116992768381034553),(1865,1139514620849135674),(1866,111829881506892948957519927),(1867,138554170474685),(1868,9298212975316300472413),(1869,1945623766286172220),(1870,1121529913448792245),(1871,9224362949182877810771),(1872,15436611648),(1873,12885778496),(1874,1139547610426245325),(1875,1139548160920133805),(1876,128657893621839),(1877,1053948423999258730),(1878,1139535513248047272),(1879,9335169500120178032760),(1880,1094498969231794357),(1881,1134993977180651599),(1882,138549069480060),(1883,1008893187614048335),(1884,7158165463548002771082),(1885,5132068675008150598438717417259160),(1886,1116976276981882958),(1887,9150566947541339070491),(1888,981883686357368922),(1889,9150422813660022513722),(1890,12987624804171660402780),(1891,1139547609419407541),(1892,9298275989428407902297),(1893,122601586999374),(1894,9150589446846235230297),(1895,708157923351723369901733822495),(1896,9298275991627162722397),(1897,1134992874514653262),(1898,106394770402076797124223067),(1899,8486186877131357364311),(1900,9298122867041077305433),(1901,8043649714780571410522),(1902,34759975017706603835285526),(1903,9298167940976811344081),(1904,837748700830187551),(1905,1089950282312065105),(1906,15503851719),(1907,138554170466473),(1908,8043618117555973234715),(1909,9150454341607736598559),(1910,136349106503711),(1911,10552519480646496935958),(1912,12987642820769193140312),(1913,7896044216647773003834),(1914,579403091104695404658374082619),(1915,8966104026349407748235),(1916,1099011915513651410),(1917,102264245534751),(1918,3579078226249758760989),(1919,626472622208429056065789198517),(1920,10551929455767118389273),(1921,1126034063570518211),(1922,9150548933144977547322),(1923,9297861642867312123931),(1924,8043618171438351753274),(1925,188030850195478),(1926,8634040080387332194393),(1927,8486484144393913065499),(1928,8265105217604838694970),(1929,126453501706271),(1930,15906275496),(1931,138554170458236),(1932,133056612319346),(1933,981871590654828571),(1934,15385147566806989758493),(1935,15436873824),(1936,16912449639),(1937,12953542839),(1938,126453501517840),(1939,16913318012),(1940,9298167937122211668057),(1941,136350046224504),(1942,128658296766492),(1943,128658297274458),(1944,86446682316374402262327318),(1945,1035907085978165279),(1946,1053921484756082719),(1947,8486484127351483146333),(1948,1089957978893312017),(1949,11584825526706189361181),(1950,11585118260681968443421),(1951,8523422706478140195010),(1952,968376736571383955),(1953,9150427321111833264248),(1954,549710363957679060771939205144),(1955,34760196392146838866862102),(1956,6899798441129537486876),(1957,9224471048768947134642),(1958,614085967522769778845787701382),(1959,76473782462581677969612954),(1960,5111766452619332432513243332403258),(1961,128658297061440),(1962,16242229362),(1963,203417369329699),(1964,15705358414),(1965,14630576218),(1966,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cba2afc55f1e5d 0x3d347a08247016e 0x2de275837f0abe 0x10821bfc0370005) (w 0xc1bf855f194e 0x2dc22284330852 0xf7401b8f448abf 0x10cc222855f00fa)) (q (w 0x190a05bc003016e 0x250a05bc0b70c36 0x4c457c43dd9bb2 0x12b43c94131825e) (w 0x26dc5c1455f906e 0x37447a98f2d0b7a 0x2be408e8f191e2e 0x2be255ac131006e))) (q (q (w 0x10cc2e08993006e 0x2dc0988ab50852 0x339205bc003096a 0x2d7c05b41318772) (w 0x20cc0988836816f 0x2ad671284f28263 0x4c462d82ad0936 0x3d742e080f71ea2)) (q (w 0x323400184b5016e 0xdfc1ee807d00ea 0x4c600184b5016e 0x329c559807d1e99) (w 0x4c421984450b82 0x2dc00184eb06fe 0x1bf42c489c28263 0xf76157892486ff)))) (q (q (q (w 0x20cc41b87930abe 0xad45c14ab3900a 0x1e8c2c487989707 0x206a5c1cb83170f) (w 0x16f415a8cb31c4a 0x2acc7938b8310f2 0xdc07b837f023a 0x2b244c98010823b)) (q (w 0x47421484330b82 0x12d405b8131006e 0x1f12001c00309d6 0x2fec00140b79a0a) (w 0x100c09589be8007 0x4ae11482d8823b 0x1ee03d807d0b71 0x3d3a001cce10005))) (q (q (w 0x293426841318c16 0x1a8c15684f890f3 0x26fe2c4886e9327 0x1a9c17488f30529) (w 0x26fc45d48f38d66 0x2ace3058c14937f 0x16e2564c5d11e95 0xbf420e4b8387a2)) (q (w 0x4740aa4bd58602 0x149c2c6411d81ae 0x344647458d8a4a 0x316e49d862297f7) (w 0x36a392c7251449 0x391421f40db81da 0x32062288bd4887f 0x276a647c8e91b5d))))) (q (q (q (q (w 0x329e15a8c9f8b7a 0x17f412385bb13b5 0x15145d64ce18c06 0x2c141e18ad099cb) (w 0xa0c3014ad188a2 0x2afc55c85450bb6 0xc040078c8a9a0b 0x15cc6964dc78606)) (q (w 0x374651b87e89b97 0x2ab62838aad0b25 0x13641f886ab0839 0x141c2ca8641155a) (w 0x3c1c44944d98c0e 0x37665378852955b 0x57426c85070c1e 0x3c1e6a48c7a9c63))) (q (q (w 0x270c78bc5870e59 0x141c78385949e5b 0x12439f4f078c82 0x230c2c388709e83) (w 0x1e7454787a49e8b 0x268c14b82af0f32 0x3704777867f0d46 0x109406d86009e97)) (q (w 0x29bc55283310b4a 0x33c426c80db8c82 0x1471885070c0e 0x109226ccf070016) (w 0x250a783c6410d56 0x1be439689c31536 0x346a06cc09b01b2 0x183c20180d9185a)))) (q (q (q (w 0xcaa06cc641042a 0x183c783809b1e96 0x2bb4065817c9a37 0x65c2d284250d7a) (w 0x2f0c2a88aa50662 0x143208ad114de 0x2b46283858d0b2a 0x230c4388a9b1125)) (q (w 0x3c1c68d809b0f9a 0x33c4307859515a2 0x136406c85070c0e 0x3c1a06cc4951c62) (w 0x346e30987b104a6 0x346c5688c2d129d 0x190410a85070b2a 0x29dc37586850c26))) (q (q (w 0x202c40c879101f6 0x136406c87b1101e 0x38c4309860f092a 0x1e9206cc60719e2) (w 0x13663cc82158b0e 0x16342628cf910a5 0x161c4544a778a0e 0x42c23b4ad190ce)) (q (w 0x346e46886e519e3 0x3663078a7701b1 0x134453bc38315ed 0x33845f08d1f07e2) (w 0x1dd41568c4f10de 0x190424a8863104a 0x313a718c0d90c0e 0x23043c18f4b855a)))))) (q (q (q (q (q (w 0x161c7a6c89b1062 0x12546ec860f1e9f 0x56c0ab8e310c1e 0x3d4630380d909aa) (w 0x3d447a9ccf71dbd 0x181c06c84d502b2 0x3d46303860f1e8a 0x21840858e9113f9)) (q (w 0x3c1a4fecdd9055a 0x190406585ad04e6 0x1ee44fe88248b5b 0x353e2c38d4e93fb) (w 0x27f26ecc5871119 0x183c2ca85ad1a9e 0x60e06c8f510306 0x346c53783b31a3d))) (q (q (w 0x2956430849514aa 0x1fbc2d28aed0969 0x295404d80a10842 0x190443187b90eea) (w 0x16547a880d90c26 0x309c3df45a58c0e 0x1fd444d877b1b9e 0x5ac6a785a494ab)) (q (w 0x3d4c7a884d50306 0x60e307860701b2 0x1ecc3e58f4b0ecd 0x60c75a45a58f7e) (w 0x334a0c1cf510c0e 0xf441f880db0d7a 0x3d3c537854f1a3e 0x184c320849502d2)))) (q (q (q (w 0x3d444fe818309aa 0x183c303859501b2 0x218c50e886081b7 0x2a6c50e889a93fb) (w 0x26c19589fd1bb2 0xe0c26883f10842 0x190424a80db0736 0x3643038f510c1e)) (q (w 0x27f61f886bc81b7 0x15445e18d1f1982 0x190424a85a514de 0x1de22d2c5950b5a) (w 0x221444888291e96 0x3c1c7a6809b1536 0x65a54dc5ad0c1e 0x15445e18d1f13fa))) (q (q (w 0x12547188a9b14de 0x16342ca85ad0c82 0x3d440c180db0b4a 0x161c718458d81b2) (w 0x2a940658abf1e9a 0x13441f883fb0842 0x36c2c68383075a 0x183c3038641092a)) (q (w 0x134206dc18301b2 0x13d41f8839b15ee 0x1b8c04d86f10842 0x224c1ac8ac514c2) (w 0x22843e688c310e2 0x3d440c1816f01b6 0x13543078641092a 0x23ca06cc60701b2))))) (q (q (q (q (w 0x36437740db8dd2 0x37ea06cc6130c1e 0xd640c1c103055e 0x36428280e2875b) (w 0x13441c180e28a0b 0x3641fb86070a0a 0xe0e12a8c7c81b3 0x141641d858710a1)) (q (w 0x261c06cc60f01b2 0x36e06d8cf08b1b 0x190a2d2c5231ac5 0x3645a545ad81b2) (w 0xc3c18884d093fb 0x22342c3886094c3 0x13d435486f29537 0x20a43a982ad0742))) (q (q (w 0x2ee2354cdbd110a 0x309e4c98af78d5e 0x3cd26a7c8631d22 0x6946a74d638b0e) (w 0x214c4c58a6f1ac6 0x3d4c2d686a90656 0x16344fe80d9092a 0x2c1435e8cc88d53)) (q (w 0x94457b4d638a8a 0x226c3fe88c11326 0x214c0d28d4f0b0e 0x358c54d898b0656) (w 0x163406c86a910a6 0xe2443c46a993fa 0x16ca43ccb8d0a26 0xfc41fd865b12c2)))) (q (q (q (w 0xe2431384d10e72 0xdda4b0c4950ada 0xab44c989610de6 0x222a1bbc10b092a) (w 0xddc7ae49618b12 0x21e44d88f1f1d42 0x16344fe80d90d52 0x42c6108cf086ef)) (q (w 0x29bc5828ede8d53 0x27f60b787449327 0x5145268d9305e1 0x13540788a7709a2) (w 0x5ac0d2828a828b 0x16cc4918d95059e 0x13441f883fb149a 0x214c7738a771326))) (q (q (w 0x1dc73142cf89aa 0x2bb40a24993800e 0x16cc49189930416 0x29dc26883f107f6) (w 0x298406c82cf10f2 0x5162c6828f06ee 0x3d1443c85891179 0x514438858d01b2)) (q (w 0xb3e67889b4828b 0x82a1bbc16f1e69 0x1dc1214a6187a2 0x2bde1398d868487) (w 0x298227cc6a309f1 0x18042d785b104ee 0x232c0714a6195da 0x103c06c89c701c7))))))) (q (q (q (q (q (q (w 0x5160a289c78b5a 0x13cc02f83e918e9 0x24cc09f8eef09ea 0xa5c35386790d06) (w 0x3714167847906ae 0x1e6443582ab1842 0x1ff202fcdc510ca 0xba41288357834a)) (q (w 0xc6c1fd8b0f0d5a 0x1d7415587d314ee 0x161c02487a51182 0x262c1958c3500be) (w 0x100c6e28599092a 0x137c0a2831701b2 0x53202fc85309ce 0x14c02743e992ca))) (q (q (w 0x192c17684f50cc2 0x1b8c01486b50de2 0xf4467889c30dd6 0x2a405784230766) (w 0x1fbc0d383e90136 0x42c3ea88391d22 0x139c19481a50f72 0x2d4442984df10c6)) (q (w 0x51424a8867104a 0x2d42027c5ad00be 0x124454875d0fa6 0x17c0a2832b0b0e) (w 0x214c2d684e7009e 0x15cc5b2404f9536 0x192e551814480bf 0x144c1c48b6b09a5)))) (q (q (q (w 0x51478f8661971a 0x2d445b08f1e92cb 0x16b426f889712ca 0x2ffa44bc04f028a) (w 0x79c56c4965861e 0x2cf456484f5054a 0x29dc2c984d30736 0x13ac4b284950ae6)) (q (w 0x3d740a280d91b8a 0x514330831709ce 0x17c18d4ad989d6 0x3642d2c5a5099a) (w 0x225c3258ad9099e 0x247a027c145009e 0x2afa325c41b0486 0x29dc26948978b96))) (q (q (w 0x225c28a8b6b123f 0x153c5a8489789be 0x172c2fe8df3112e 0x225e2d68145009e) (w 0x15cc67581f3197d 0x29446f9869101b2 0x51402788970b96 0x1dc29c8422809f)) (q (w 0x293456489230416 0x36426f8a7709a6 0x264c2dc4077851e 0x36403b85151916) (w 0x1de26f8965051e 0x13c03b83f1123d 0x1de2d684df028a 0x2b2416689930415))))) (q (q (q (q (w 0x164c2698b3d07e2 0x1dc330857314ee 0xc5c027828f01b2 0x16b426f8965028a) (w 0xecc37182ce80ef 0x295476285b30de2 0x5bc0b585d31246 0x35a45ab81b7032e)) (q (w 0x137c06c849505e2 0x1dc16985ad09ce 0xb3e54d8145009e 0xb3a29cc05f16a1) (w 0x36403b84cf0b4a 0x1b7c5264077828a 0xb3e26f8a7709a6 0xb3a2d2cb3d0b25))) (q (q (w 0x6e466e42cf81b2 0x34b459e8ead0dbf 0xb3c53b85730b26 0x25940a2831701b2) (w 0x1dc2d6804f09be 0x35a45ab8196859f 0x1dc1698a291a9a 0x51402782cf01b2)) (q (w 0x1074325842280ef 0x152c299831b07e2 0x2fcc67585150712 0x298413b8d951d5a) (w 0x1a446f985fd14a2 0x36402780770b96 0x13e4e38145051e 0x320203bc103161d)))) (q (q (q (w 0xc346fa84d109be 0x196c14c41458616 0x2a3c268c6eb059f 0x514317856b10a2) (w 0x35e40f387b70216 0x20ec6e385b90b5e 0xc0c18082ff1086 0x1254201828f009e)) (q (w 0x35f4438404f81b2 0x13562c684d48a67 0x32f22d6c0fb17c9 0x71460f464b83fe) (w 0x3260648b8e912f 0x2a3c0178047021d 0x13d437886e308ea 0x1bba087c3590742))) (q (q (w 0x192c15149c7809e 0x295634f823c8c97 0x47c530c11b0021 0x2c3e2c38dba95b3) (w 0xb0409d819d1d1e 0x69c56c8897058a 0x135606c84d5138e 0x43a5b5cad917d1)) (q (w 0x1354429410f8092 0x714530889689ab 0x47c08d89c2912f 0x29860b58288823f) (w 0x18d25f9c1c50021 0x135406c898710f2 0x71c26a4879809e 0xfdc55244d590f2)))))) (q (q (q (q (q (w 0xfec6fc487987e2 0x71c31a4bff87e2 0x82c1118086983f 0xfec56483f71326) (w 0x198453b84d307e2 0x163426a80d912ca 0x205426a8539138e 0x18d2105c04f138e)) (q (w 0x16344e384d50cc2 0x82453d4539809e 0x29dc2698ac903fe 0x82c26a80d915a2) (w 0x82a104c8530b1a 0x1c1a104c209038e 0x69c44b458d8d6e 0x36410588530592))) (q (q (w 0x82c0e384d50412 0x82e0db81968413 0x16964c185730b49 0x247a330ca83138d) (w 0x271c5ff866109be 0x68c5b546618412 0x3644e386610592 0x18d2104c20909aa)) (q (w 0x205429c8b5116c2 0x71c10484d5009e 0x15ac428404f8412 0x18bc18182ff0b0e) (w 0xc0441d81450b5e 0x13e06c804f0606 0x13c55288791969 0x51651a886e81b3)))) (q (q (q (w 0x8266ba8a091205 0x135614a8a091409 0x1bc429cc39109e9 0x19861cb84790dc6) (w 0x35bc2a2857f1879 0x30ec22f46b799e6 0x20560b387c88e0f 0x3ce206cca3901b1)) (q (w 0x154461c487982ba 0x154413e8c3f112f 0x3c0a48fc01f031a 0x10fc3d749c78606) (w 0x148c4f3443f9bc6 0x128c0c14a358606 0x2c242e781968307 0x25ae4b5840c9593))) (q (q (w 0x2b463d182af102d 0x2e8a099c1331461 0x162c6964b6183b6 0x24fc6204bff874e) (w 0x140628086009843 0x30e613e8277032d 0x30f60a688d11bc1 0x2afc73a822d0bc9)) (q (w 0x31d60e3881a987f 0x3a92640c22d0505 0x38843e44c8b874e 0x353e0fc8da6996b) (w 0x3444e54d638022 0x18042a786cc81a3 0xe7472146cd8c06 0x2fee2718bfa9397))))) (q (q (q (q (w 0x35e6002800b01b9 0x1b61f1806d0d71 0xfae1f580610d71 0x33ca2ebc5d7157d) (w 0x1840a646b98aee 0x1ffa030c09d01ce 0xd3c013409d84a2 0xd3e1d98df8804f)) (q (w 0x1864097807906cd 0x16f44b78a409afb 0x16ec1a74d939b4a 0x369e2de8a40869f) (w 0x36f606a80cf1295 0x13a26e7c2650489 0x3ada097c125025e 0x2a4a6ecc86309ca))) (q (q (w 0x3a226f0c1ed01f2 0x15446ed4de3975e 0x1c1e27f87069bb7 0x376e3208ddb09f6) (w 0x306a3ebc7d717a5 0xee423d4df98db6 0x3886114863a9bf7 0x154e18d855319b1)) (q (w 0x32625fbcbf70819 0x13fc52847258e4a 0x2143e544ff9a06 0x1b96372847a9c63) (w 0x390e2a28bd7157d 0x65a731c01d02a9 0x2bf2752c28104f2 0x17fa75bc0fb0dca)))) (q (q (q (w 0x17d44844edf869a 0x151473c4f038c7e 0x1dbc05387e89e0f 0x3ce60eb82969e6b) (w 0x2e6a6e8cc4b1ba1 0x131c60a4f4d896e 0x39363038e4c9e9f 0x23c27a8c1ed047d)) (q (w 0x279a7a9c8510c12 0x254a7afcae70a52 0x18be285862f1456 0x12dc4a985071739) (w 0x2e7673c8abc9457 0x15cc3804f618a8a 0x2afc2eb8f5e8e03 0x3d7e2bf8cf28baf))) (q (q (w 0x2afc2ec8ab91b7e 0x36e64bb8db89ec7 0x2be27b2c5851ea5 0x1e7a57ccf650ae6) (w 0x3d96415881115ea 0x30f67778c3d101d 0x2cf27b3c49d0f79 0x34b27b4c57311e2)) (q (w 0x214a1bec56b06fa 0x7044294f6b8c12 0x7cc4888d949edb 0x145c5e886910b96) (w 0x3d8c42985731ed6 0x7cc2a786049edf 0x2f3c1b28dbf0e02 0x15ac433883b17f2)))))))) (q (q (q (q (q (q (q (w 0x2f446df46058ae6 0x3db40e486050bb2 0x3d8c7b588531ede 0x2af419f853a8c0b) (w 0x1dd413787ee8e03 0x219c04d80a30166 0x2af6748882484df 0x1c5a594c43b1651)) (q (w 0xb3e08585a3059e 0x296a5e7c1ed0fdd 0x1ad434282e911aa 0x30bc22f48d58c82) (w 0x13ee320860109f6 0x190411782230b65 0x2fa63098be897a3 0x24cc617c49b09e5))) (q (q (w 0x3dae2a485949ec7 0x3a72069c22901a5 0x32043014e9d84ee 0x121c1eb4c818bfa) (w 0xa8c2dc8aff00fa 0xf5e30981ff1d62 0xd927b7c49d08f1 0x130c5cc44838906)) (q (w 0x6cc343495392a6 0x1c40e38dfe8d0f 0x368c4658ab880e3 0x6342b986170c7a) (w 0x146428b85491236 0x3dc612a8cd09733 0x16ca7b9c1b705e1 0x6340ff864b0902)))) (q (q (q (w 0x11e2240c5c70c26 0x32ca7bac6270aba 0x71c28a4a0d941a 0x9d613a82f09eef) (w 0x3de616282c1032d 0x32bc6d785eb1931 0x25a4375869f0166 0x17ae1dc86e70e26)) (q (w 0x1b0a47cc8f91051 0x29d27bdc42b0862 0x16243fd4a758e3e 0x13dc4bd8c189efb) (w 0x40c7b74f7f886a 0x15cc5098d389edf 0x74410e89e89a73 0x18407381b10026))) (q (q (w 0x3620e8c0e905da 0x36626f8aa908a2 0xba210ecb3708ed 0xee455841d183a2) (w 0x230c25187a493d3 0x207412888049563 0x3e0607d87a4966f 0x260247cc8f9101d)) (q (w 0x16b27c1c24705e2 0x250479e4df19be2 0x3e160f68de91e7b 0x36ba011c1b10045) (w 0x258e20581b192c6 0x3e2621d8f87814e 0x3dfa7c5ca490c09 0x1db440d8f8d814e))))) (q (q (q (q (w 0x231a7c7c80f1022 0xe642054c299852 0x23145d78e749f23 0x91c12782510f0a) (w 0x10327c9c855115a 0x1d45fa4f958166 0x31e063871a80eb 0x2c9a38dc2c91601)) (q (w 0x241406e4b018daa 0x2be437e40dd88a2 0x2be623f84e88dfb 0x18025fac6531ef5) (w 0x34243df40dd81ba 0x90414d82f09f2f 0x19040f982f08483 0x3e6669381968537))) (q (q (w 0x33427cdcb7b009d 0x345c7cc82470b76 0x17847cc826b1f36 0x18e431e84950536) (w 0x9ae32089831452 0x29342d7847d1611 0xb346ee429b8c82 0x9ae135819905a2)) (q (w 0x149c16882cd1abd 0x98c13582f10bc3 0x17842938a29032e 0x9ae13581dd04d6) (w 0x2d5c53b8e6509a5 0x77431c863d07f6 0x22c442c864105a2 0x66475745e184d6)))) (q (q (q (w 0x28a46ab8d769163 0x9ae13585e11162 0x3b3478088e71965 0x1f2c27188810f0e) (w 0x1d840ba889109ca 0x21bc27287cb0092 0x3bac3d445e19122 0x13943e5886f0bc2)) (q (w 0x56c79545e19122 0x198443748b182de 0x1ea408188c90936 0x17844588f23103a) (w 0x9ac791881d1192 0x22c642481968bc3 0x217a514c1991bb9 0x248c6c34e6589ce))) (q (q (w 0x240c3d34eaf84c6 0x33b2775c1e703f6 0x5343c587c9055e 0x196c77582450136) (w 0x1bec37983b90d0a 0x16a421984f31512 0x3e666e282630c82 0x231c6e7c1fb1b9d)) (q (w 0x2a2445283b90136 0x3ca43e687ab1106 0x3abc0b08dc51f32 0x3e6613585e102d6) (w 0x21c40fd8e071c4d 0x1f341dc8d5d118e 0x11c43208f011dfa 0x1f327cec403032a)))))) (q (q (q (q (q (w 0x3e743d5815b15e6 0x13cc37d868504c6 0x3e76085866095e7 0x220c27387cd10e2) (w 0x2bce3c48ec915e6 0x26c7cfc9230489 0x1bec342826311a2 0x6944d84fa189e6)) (q (w 0x3af27d2cfa11f47 0x11143b3810b0cc2 0x3e967cc85e11f4a 0x249469a8bd110fd) (w 0x2a2415786f30766 0x343c525879b09e6 0x17847d284e702b6 0x1e6e7cc826308e2))) (q (q (w 0x3baa525c1530489 0x56c52581e7135a 0x2f443e449ad84c6 0x2a2469a8b1f0766) (w 0x1bec32d8dc50f16 0x1bcc39886f10dc6 0xb2c1784d3589e6 0x196c39d89ad1a6a)) (q (w 0x13cc7d086fb0de2 0x3e64579879b0866 0x178451482630332 0x5bc75a479b84d6) (w 0x1e6c24d89d702b6 0x3bea3cdc26b08e2 0x26b6791879b02de 0x7ec122809b1879)))) (q (q (q (w 0x1a22579c2631e46 0x202c0da836f151e 0x33442f68621056e 0x2bcc40d85bd124a) (w 0x26b43c880fb08f2 0x1f44514821308e2 0x1bc437186fb0d0a 0x1bd446b86f30e62)) (q (w 0x1e6c40f849b09e6 0x26b6791826b0bc2 0x19c05281b51939 0x17b415b8a890b3a) (w 0x24941dc8c191b4e 0x1bc439d86d50b7a 0x126c27986f511ae 0x206c0fd8a4a836b))) (q (q (w 0x1e443b68029036a 0x35740b08d71101a 0x26b43d884e702b6 0x98c10981950332) (w 0x207c40485e11452 0x6d6791826b0f36 0x6d47618eaf1ccd 0x6d67918a290f36)) (q (w 0x64c135c1dd1ad9 0x2d8413541b5836a 0xd4c0c1426b8326 0x13a20c1c6410ad6) (w 0xade576841502a6 0x29fa1a9c1531779 0x1e7c15280f914ca 0x1efc1a9816f05e2))))) (q (q (q (q (w 0x98c791881102a6 0x26c13581991ab2 0x6646ac82631f3e 0x98c7cf435384d6) (w 0xee424d8d1a8f37 0x26b62198cb2901b 0x19f45d386f10bc2 0x1e8c798887b095a)) (q (w 0xd4c7918817117a 0x2a3e658814c9497 0x19f43788cb30f31 0x10cc2c48e85151e) (w 0x17840da89c11e42 0xb2c52583531e46 0x54c6a682f1054a 0x2a3e131879b0136))) (q (q (w 0x3b3c4388ed3174d 0x11c44e085891d0a 0x2a3c57680ef056e 0x26c1a98f231496) (w 0xa946a6879b02a6 0x98c178822f0596 0x223c7668924856f 0x2bb42f081b51126)) (q (w 0x10540658e0917a2 0xadc20184e30836 0xbc415282cb045e 0x1e6c13183531a9a) (w 0x9b46e142b7834a 0x27446af44158bd2 0x3b0220dc5e904da 0x106c0da85e18332)))) (q (q (q (w 0xadc1a9826b09c6 0x9ac0cc88b0836b 0xa0a0dac1b5056e 0x17345828d6f08ba) (w 0xade0c581910d7a 0x65a1a9c1931c45 0x11a220dc1b713be 0x29bc1fc89d513ce)) (q (w 0xfe66b48d6f1cea 0x10d435ec0a70815 0x6f461c82f08f37 0x117c30148b18576) (w 0x292e79e8a7e924b 0xf401f844317e1 0x1cbc0a08cb31a52 0x1a8433c86e91266))) (q (q (w 0x1e6473682970d4e 0x5840ad874f0eea 0x218424d886502ca 0xe6c49c8244807b) (w 0x42c67a8c6d1246 0x218424d803d0f72 0x218c6b485590c2a 0x7c438864304da)) (q (w 0xf625a8ba3054a 0x202c01e81a51eb1 0xfe2a887f0807b 0x7c01e84438316) (w 0xf641d84b504da 0x14242c9857510a5 0x35a41178aed1ab6 0x12d40d28ba31076))))))) (q (q (q (q (q (q (w 0x5cc1348cbf007a 0x35a425a801f1746 0x33b4436403d807a 0x1dd47678b170cfe) (w 0x5e415284a310de 0x8bc43887990a02 0x35340b98d570446 0x137c42f864104c6)) (q (w 0x202c26e88610216 0x9a601e84e10f72 0x24e601e85030369 0x3b3c547cf1d0cfd) (w 0x24e42c9856d02f2 0x13843dc88710946 0x217c26e88611016 0x6d40b9879909be))) (q (q (w 0x254c31e4939807a 0x7c1688cd50afe 0x219c41d86411272 0x36fa433c03d036a) (w 0x9a443389398332 0xf6791803d036a 0x2632134c1dd0b25 0x184c0ed841b1b2a)) (q (w 0x106e11481b7040a 0x44360830114b9 0x91420d8be890cf 0x113c683441b840a) (w 0xf046054953896e 0x1d40aa498d8622 0x2bce0948f4880eb 0x1c6a043c609010d)))) (q (q (q (w 0x3e6c14d471b8c1a 0x29ae30c8a6a8537 0x2aca52fc26514bd 0x1c5fd4ab3897a) (w 0x48630a8120962f 0xd4a37ec0090df9 0x2f5463d43539e0e 0x2dae3098b6a96c3)) (q (w 0xeb2325c6130c95 0x3c1c72143ad8946 0x2ef60c78de2974f 0x175a5f4c00b1af9) (w 0x35a407145d79e0e 0x263618c898c81c7 0x2eb2552cbd51549 0x2f5468f4bad9cf2))) (q (q (w 0x260e4c18b3c97e3 0x372a13ec27d1bf9 0x63c3eb4b3d8c12 0x1c0673c87008faf) (w 0x1b3203fc07f1325 0x147434346cd8602 0x264e12a8f888d0f 0x47215bcf07056d)) (q (w 0x15f4781411d89c6 0x1b617c806c97f7 0x254a5ccc5231731 0x182c7a6495389be) (w 0x18be294862e9817 0xa37ec00d0df9 0x138c4c640038bd2 0x9f60c5827c931b))))) (q (q (q (q (w 0x1ada0c7c18f1bb5 0x3c1c67246b78322 0x169630485a498f7 0x302a64ec6091ed1) (w 0xbc0884c0b89ba 0x32fe2a287f08223 0x33cc53782b7198d 0x331e2a68514856f)) (q (w 0x3342672cb2b0811 0xb0c6ca4d1f8866 0xe246754d35858e 0x152c69a831b0c76) (w 0x1eba2a5c5cb0a9a 0x34d431d4a15942a 0x49c19686c09a9b 0x138c77b8a59084e))) (q (q (w 0x18c0fa4427879a 0x7d62d3841c80c7 0x1e7a2d3c3c112a5 0x6d425a49538206) (w 0x356c26e84b49ab7 0x1b541c9840a9afb 0x9143978b030136 0xae411186270f62)) (q (w 0xf41318d57054a 0x66466042638946 0x164c2b6857704c6 0x35f43de8c610f9a) (w 0x10ec28181730f16 0x1d9c3e584df0f76 0x26cc6ad816702f2 0x12d401e8d5b02ce)))) (q (q (q (w 0x26ce1668c3084c7 0x10ec051839912d9 0x1d8425a84df0ea2 0x1cfc07d81790e7a) (w 0xf4024875302e6 0x356c0bd8d7d04c6 0x98e6e08ee8807b 0xae420ac4150079)) (q (w 0xb7601e82dd1746 0x3c7a25ace19197d 0xea402d4751834a 0x346bc80351756) (w 0x1a1461e89bc80b7 0x2dfc4eb84f30df6 0x9c0bf805b039a 0x2bb404d842901de))) (q (q (w 0xb2c069822f048a 0x6640d181971246 0x7c2f489d104d6 0x9b479182f1036a) (w 0x164a013c751007a 0xc5467b8c6d0e46 0x153c57680d708d2 0x248c069822f048a)) (q (w 0x17a44e881db032e 0x5840b282f1036a 0x3c8c013815b1402 0x9e01e826d003e) (w 0x16e54c85030b25 0x5cc120826b05bd 0x9c5d1801f0446 0x3c1c25a40ef807a)))))) (q (q (q (q (q (w 0x33f42848594836b 0x732120c03d004e 0x374284800b18da 0x10541178aed0a02) (w 0x59c120855105ba 0x91400e8ba3004e 0x9ac01e826d01de 0x9e12185b2803b)) (q (w 0x10d476c849b0ef1 0xf620184f709ea 0x2a6c33085871f01 0x3be07d866081bb) (w 0x674120c1c11ac9 0x9ae2e784e30487 0x694486426d983e 0x9b61368c1f0a26))) (q (q (w 0x4216ec90b032d 0x10560d383a98392 0x19044e38ef907a2 0x14060858c1e896b) (w 0x2fe445e849b0cc2 0x138c25a888b1132 0x139c1958f9b09be 0x198444c49d18b12)) (q (w 0x1b7c6b24aed8b12 0x138c7cd8b039426 0x126c2808aec9747 0x22640788ba3117a) (w 0xcac26f84e31116 0xea2576c58909ce 0x174c5b38df507a2 0x19042718d670baa)))) (q (q (q (w 0x27445768243034e 0x9ac25a4aed89c6 0x1984085826c84d7 0x27442e588bd0936) (w 0x2bb4135888b1132 0x139c19584df09c6 0x6f440c426b8b12 0x161c54d86610216)) (q (w 0x12745ab87a484db 0x214454d826d1d32 0x3ba136cc350b0e 0xb543d284b5893a) (w 0x27462c385d30c76 0x42c40c82c10c95 0x2a6c33080dd01ee 0x274474c85871152))) (q (q (w 0x30d4136819d1b76 0x161c13588531536 0x3e6c26f84e30c82 0x3ac206ec4e70656) (w 0x91c471426b8a6a 0x9ac13a82f11d7a 0x332429e85451686 0x42135cf4510a6)) (q (w 0x71429a81a71706 0x6746df864103fe 0x7fe42980dd1076 0x3a440ff8c271015) (w 0x19046648545034a 0x36fc13588251e8a 0x137c4318853033a 0x139c19584e310c2))))) (q (q (q (q (w 0x3a444f141ff81ba 0x1a440d2849d00ee 0x103c3cc880b104a 0xb5416182cd0452) (w 0x242c31d85b3054a 0x19046df81ff0ba6 0x218c27188611f36 0x374429819d09be)) (q (w 0x13d41cd826880ef 0x2a3431041ff8de6 0x2b141d9855d0532 0x1a8c4d1873119e2) (w 0x126c320810b03fe 0x39447a281bd1016 0x3e6c320886b00ee 0x138c43084e70656))) (q (q (w 0x1de26f80dd10c6 0x15943ba8eb104e9 0x164c6f481b91e2a 0x7fe00e87ef0b2a) (w 0x91c11b82450fdd 0xe6c0ff882505d2 0x1bcc46884f50136 0x79c27c86af0cfe)) (q (w 0x20e432083ed055e 0x7fe24e87d510ca 0x21840ff8b0310e1 0x2ed403f41ff8382) (w 0x442f38d410622 0x6dc0cd82a70fe2 0x7242b28199033a 0x35940dc858f19ba)))) (q (q (q (w 0x1dc32081c11076 0x16ca03fc4e301ba 0x79c1d988251a7e 0xa6467882a5055a) (w 0x1bcc32d86e309f2 0x126c08586fb0de2 0x5ac7198ebc8337 0x17dc31342378852)) (q (w 0x15b411b8825055a 0x13d4617839b0b26 0x21c424d810b0336 0x7fc3cc807f1426) (w 0xcac7cd86411016 0x218c271886109ce 0x71c03b84df01ba 0xdf42c9407780ee))) (q (q (w 0x2843f9407f8aea 0x97c40e40dd8ef2 0x5d4012419b8eda 0x42c40541ff81ea) (w 0x18da11bc7b910c2 0x28543e5426997c6 0x103e59b87e684d7 0xec203fc07f1679)) (q (w 0x16542be864f067e 0x2b0227cc2fd0b1e 0x2ee20efc3bd03be 0x15942c945e784a2) (w 0x18de24d88708bef 0x2322454c18b1a61 0x202485c5cf0ba6 0xad440f49d1817e))))))))) (q (q (q (q (q (q (q (q (w 0x33fa4dbc9b70f22 0x18dc43049e38ba6 0x2a3678a856a8c6f 0xee40f684d108f5) (w 0x2bb629789f689a3 0x2c0e2cc81a50a2d 0x231a59bca5f1ae1 0x2cc3e24b839b36)) (q (w 0xbbc0954ba38ff6 0xfdc4658c328257 0x144c55c8a8c97c7 0x15062e78540983f) (w 0x13cc27b839f1c05 0x86c0ea864c873f 0xbac17481af0c4e 0x1d9c12f87ca8c9b))) (q (q (w 0x9146c380d7184f 0x71c4da4c31848e 0x12be1bc84ae9867 0x2ec2636c2af052d) (w 0x1f2265fc54517c6 0x7b41044cfd8656 0x14f42b689e099ff 0x348a4f0c5950b26)) (q (w 0x9cc4824d318772 0x1ecc15687b09a7f 0x355e2c487749a83 0x2cf451aca3518c1) (w 0x12dc26384c310a6 0x131e12887fc8987 0x1e426adc2ab0f49 0x370440780fb1b8a)))) (q (q (q (w 0x35f65878dbe9af3 0x2c640a64d879aca 0x366e2c487c49633 0x299a528c5cb14a1) (w 0x66c3d48a678556 0x17026e1c25f0b82 0x1c1c3484dc594ce 0x259c404881b0e0f)) (q (w 0x1e9a6e5c64109fa 0x372c6e287970e0e 0x370c32084fd12ce 0x2072383c24709be) (w 0x16ec52087a915ea 0xa944dc863b077a 0x13f4320870705d2 0x19f4356868111ae))) (q (q (w 0x35e426f85c114b6 0x21ba383c4e109ba 0x103421483930c0a 0xee460c8da508f6) (w 0x222c0d287f29373 0x218447c8589049e 0x268c05187071372 0x1ab434089690cfe)) (q (w 0x137c2e08a5b0cfa 0x1c1e27084dd1af2 0x19fc4d180a31371 0x170452d868112d2) (w 0x144c03f48f989be 0x23e44198ea11316 0x35e432087071052 0x34e2383c4e109ba))))) (q (q (q (q (w 0x161c3c18d398382 0x13f432087070eea 0x370e0ce8dba8e0f 0x161c6e2c57310a6) (w 0x372e32084fd0c7a 0x1c9442981a10fdd 0x21844368dbf0ae6 0x137c2e084dd1b96)) (q (w 0x13f431e863b0b76 0x6943f741a18c82 0x284c39288531b97 0x13f426e886110da) (w 0x214c39283569bb7 0x161c2b9888d117e 0x170426e81a11bb6 0x18f431d85bb09be))) (q (q (w 0x262a0d0c64109fa 0x356e2c38a131ab6 0x376e3cc82ab1049 0x376c2c38d5b1b89) (w 0x18f426e8d790342 0x686270864109fa 0x202c2c385731031 0x190427e863d0342)) (q (w 0x13f4320863d0afe 0x214c28b807e8343 0x37162318e749ab7 0x356c12381a51d22) (w 0x1e6470e86ad15ea 0x138426e8d790c82 0x284c0e082d89bc7 0x28940f689f09bfb)))) (q (q (q (w 0x37f438783570166 0xa942e086411ab6 0x137c27e8de30b0e 0x1c1c27084dd1af2) (w 0x20621abc1a1054a 0xd5c40585871bfa 0x262a1abc1a109fa 0x13f40d083571bfa)) (q (w 0xd5e0ce88528343 0x6346af8dc70aa5 0x18ec2be85d10316 0x6340c582d90c7a) (w 0x68432084fd12ce 0x11ec1cb87ee8aa7 0x27c634186e91556 0xba455e825113f5))) (q (q (w 0x2d0c4c589f10d66 0xecc36681a51536 0x1454152822908b6 0x2db431d89c70b66) (w 0x15fc0cb82dd0ba6 0x13f44b385730afa 0x35e426f85c10c82 0x68438384e109ba)) (q (w 0x35b46e3445b8aa6 0x2b04542859313ce 0x13f44b381a108b6 0x34e44da41a18c82) (w 0x68427e84e10c82 0x116e21d8a748343 0x15cc5098c091ac9 0xcac4da89b11d4e)))))) (q (q (q (q (q (w 0x138426e84fd0c82 0x279c63045538342 0x13f44b38573150a 0x279c2c947078c82) (w 0x740bc8d4693e3 0x27ec7b9819693f7 0x6844d989670b96 0x27c24fdc64109fa)) (q (w 0x259c2e889fb0c62 0x13f40d0801d1b8e 0x144c45449fb8c82 0x1452454c01d054e) (w 0xa9c6e388a90e0e 0x27ec1348197003a 0x13f40d089b312ce 0x95443742698c82))) (q (q (w 0x1fbc3ba801f1bc2 0x17043cc880b10da 0x154c0d0801d09be 0x2b7c51242a784d2) (w 0x1a6c33f86a31b5e 0x369440047078d02 0x25a400e87070fe6 0x9546f348a98d02)) (q (w 0x1a6c45487ff118a 0x22a600e8a7f0d02 0xee42f58c5f1325 0x1e743d387a90f1e) (w 0x30f22f5c01d1152 0x17ac3b587850e0e 0x9a42a98d790b82 0x138400e843f09ba)))) (q (q (q (w 0x7c0bc82a709be 0xe5475b45eb8342 0x26743f383b914fa 0x17ac407881b0f22) (w 0x7426f85c1003e 0x9a427085531af2 0x6840bc82a709ba 0x28945078c988343)) (q (w 0x18f2134c7110d46 0x26e454d42a78ae6 0x137c2e084dd0e1e 0x1a044b4867f1346) (w 0x284c0cc8cb6872b 0x178650985e08aa7 0x170426e85531372 0x25a433f89a309be))) (q (q (w 0x68427e8bcb0d02 0x1fcc4dc87fe8aa7 0x137c2e084dd0aa6 0x1a044b4867f1346) (w 0x2f2c2f04395872a 0xe5408587f31536 0xe5626e81a109fa 0x154e02481710ea5)) (q (w 0x138426e82370216 0xe561ca814d0342 0x10322f0c8d10ef1 0x25a423d85eb8726) (w 0x178433f86811346 0x1de43c2810b0772 0x170426e83950eea 0x2c0c03f439589be))))) (q (q (q (q (w 0x1e143ba85870f06 0x19041ca843f0146 0x137c2e084dd09c2 0x17860cc8d64872b) (w 0x19044da8a131b16 0x13f426e83950f5e 0x1fa1cac1a109c2 0x13745fc85d1146a)) (q (w 0x17461ab84fd0c82 0x278c2e88d8b032d 0x13f44b383950ba3 0x1f5a1cac1a10c82) (w 0x17423ebc573150a 0x68432084fd12ce 0x36bc13486988ba3 0x9a63bc87850216))) (q (q (w 0x42c1cc89931121 0x38f2454c1ed1526 0x1c3c0858573148e 0x1904454888f1066) (w 0x21b2454c4fd09ba 0x22a4430823711f2 0x28dc27e864104d2 0x137c2e08e450ba2)) (q (w 0x9a627084dd072a 0x1f2c4da81e11a61 0x9a43de87670f92 0x17041ca84fd09ba) (w 0x5cc2e884e109be 0x6dc14142698342 0x13f415348a9846a 0x93c41442a78c82)))) (q (q (q (w 0x3d8442948f98ef2 0x174426f82a70a32 0x153c49242a784d2 0x22a41538309061e) (w 0xe5432084fd12ce 0x9a42ec81a102e6 0x3c1c22f85d6854f 0xa9c3188d5b1916)) (q (w 0x190427e896709ba 0x356a153c2690ba2 0x18ec16a88a91ade 0x5cc27e8641054e) (w 0xe542e881a104d2 0x29242eb426989ba 0x161c40c8c8b0ae6 0x190427e89670c6a))) (q (q (w 0xa9e134880b1012 0x13742c382431031 0x68432089e31016 0x206c190881709fa) (w 0x66c5958c190816 0x2014153899d103a 0x203c2e084fd0c82 0x9a46ea880b09ba)) (q (w 0x6840b984e109be 0x2c3a0cdc1a102da 0x170c1ab41a19aca 0xa9e73f87f284d3) (w 0x65a1cace89032d 0x2adc2e8c64112ce 0x175e27e819b177e 0x145227fc5f909fd))))))) (q (q (q (q (q (q (w 0x271c6e684fb0a96 0x137426f85cb1c9a 0x66c32084fd12ce 0x63c7838d5a89f7) (w 0x175c22c84ff09f6 0x13743208bbf0ba2 0x3cfa0c7c19b09fa 0xb0c31d84598bba)) (q (w 0x259c2b983571b7e 0x63c60a883b0336 0x190426e84fd1ab6 0x288413485d089f7) (w 0x13f426e8d5b09f6 0x214422c44fb8c82 0x361c1618a130c76 0x137460a8d5b04d2))) (q (q (w 0x66c32084fd12ce 0x63e27d8587031e 0x20a4448852d0ef1 0xc0c59e426990e6) (w 0x63c1ab84dd0fae 0x66c27e82c30ba2 0xc2c2be89f088b3 0x19044b38459062a)) (q (w 0x2bf43fe445989fa 0x66a27dcdab0f4a 0x161c3ae44ff838e 0x174427f83568a5b) (w 0x63c22c863b0ba6 0x66c72d864109fa 0x10ec3b3418f89fa 0x10a4617419b8f96)))) (q (q (q (w 0x19041168e2088b3 0x13fe0d289be89fb 0x227c448849d0cc1 0x170426f84e310de) (w 0x3e427f88011556 0x39a22a5c7a9103a 0x5946a945d18332 0x16645d945d782b6)) (q (w 0x255c60084088bbb 0xe1453745f98daa 0x8a40cb463199e6 0xef43488a511be6) (w 0x144c307807a877b 0x181c266833280f7 0x13367838df48667 0x1a463fa8a930f7d))) (q (q (w 0xef23aec33b07d5 0x2d1c59e43bd83be 0x32623ebc6090ae6 0x342c18d48a98b7a) (w 0x327448d4925947e 0x21ec52d87809237 0xad43d149938f8a 0x259c16e499d917a)) (q (w 0x22ac6c6887692cf 0x21de290851b110e 0x22443c38d9f0f95 0x23424dcc881118a) (w 0x91c466cbb9119a 0x1f3472f8a5a93e3 0x1e420d49fb8f12 0x81452e8e2700fa))))) (q (q (q (q (w 0x283e6878ae880f3 0x1e3a51ac5870f31 0x16ec68f4a3f9bce 0x1b5435a861e948f) (w 0x1cec323461f8dba 0x101660786ad080a 0x324a2ebc5d711c9 0x29642138127025a)) (q (w 0x109e03b8aa2825b 0x2d6a52cc9351771 0x165418d833f03ea 0x2eac5828abf00ee) (w 0x15147838d690c62 0x1084013860083eb 0x9e03b83c30b9a 0x279c1d583c31549))) (q (q (w 0x5521d5c07708a2 0x3b5c44c4115822a 0x204466787468787 0x4e244cc16302be) (w 0x139c06a815502b6 0x554273807094bb 0x65a560c09b014e 0x2ba66b482bb04ea)) (q (w 0x18740de8a030372 0x1b14370810e9607 0x47c334872d0e66 0x46c09d828f034e) (w 0x43e0dd828b0aae 0x43c24d81a71321 0x155c57081c50236 0x2c0c14489230516)))) (q (q (q (w 0xaf417881bb003a 0x238a087c61d1406 0x69c395411b888a 0x2d0c651870e8517) (w 0x187476a86f511ae 0x1d9a399cba90cd3 0x1ccc3df87cb0236 0xbc4123810f0c26)) (q (w 0x280c29e817f057a 0x192a087c61d1606 0x19a4309864302a2 0x3b9c15d82f1048e) (w 0x43c61a88530c3a 0x1874501853d1ad2 0x344c458410f9606 0x43e30e8d69021e))) (q (q (w 0x171c3408ca51139 0x227c4e2899117ca 0xaf63df87f50ef6 0x1d9450685871d79) (w 0xaf45a1811b0f06 0x65c2ab822d034e 0x14f46b4801d1872 0x43c0ba816502de)) (q (w 0x280c0dd82ef048e 0x43e0de861d08e2 0x43c17881b90575 0x43e6b4861d1406) (w 0x1fd43bd89f7113d 0xaf612a8a0c8377 0x27d2177c54510a5 0x17222e3c4951426)))))) (q (q (q (q (q (w 0x172608182b504be 0x151444e8bd719c1 0x162446288b917c2 0x18544478b830b92) (w 0x4ec45f8855115a 0x206c4638833056a 0x2b822e4c7850c86 0x8f2334c6190246)) (q (w 0x1aa399c0a704aa 0x3a343ff406b85ca 0x238e5af870e917f 0x255c34386ad0035) (w 0x8f464389f70426 0x6940ce87ff19ea 0x97c45c88ad0fc2 0x1f8613c8e488037))) (q (q (w 0x8f44638f630d39 0x349464080a71492 0x18c47c987e10f0a 0x6940ce87ff19ea) (w 0x227442a88ad0a8a 0x35cc3ff49c59066 0x32da570c09b014e 0x2c160de8b03833a)) (q (w 0x1d7c0bb8ba11139 0x1e1443683910092 0x1a9c34189331bd2 0xabc0d282970ffe) (w 0x1e9c3e48f5501f2 0x20ca595c81b118e 0x2b9c0b288c5189e 0xd425a3c39b1dc6)))) (q (q (q (w 0x23121a8c255088a 0x1bd446b835119e6 0x189c2b68b4709ea 0xd463d3889d095a) (w 0xe6c2228a6f1189 0x1cdc49984f51966 0x22e40d287ff06a2 0x2274256886d0b12)) (q (w 0x1aa1a8c7850f4e 0x1acc244406b84a2 0x2f8446286a100d6 0x162437889331172) (w 0x251c27a81e303ca 0x57c419875f1dc6 0x2274256835102c2 0x21b43d382af1156))) (q (q (w 0x58c0b385c880d7 0x2cac387855909c2 0x1af20f2c7a710da 0x17261cc83518876) (w 0x206c59581e500d5 0x9140d5406b918e 0x35fc5fc41398272 0x145c11786090ae6)) (q (w 0x4e20f2c14300d6 0x88c0f28135029e 0x50c0e0812b031a 0x4ac36f8cb68257) (w 0x4ae0a1806b0382 0xdc09584830c79 0x145c30485730ad6 0xa3c0b9806a8257))))) (q (q (q (q (w 0x18c446241358c3a 0x6943ff8f9304a2 0x21b42c488b90273 0xa5c35086ad05d2) (w 0x4d609a8833055a 0x1ab445c813905d1 0xab414b86a10b12 0x56c0b78cb4829f)) (q (w 0x20cc30e828f00d6 0x23120a7c86d029e 0x27667981a5013a 0x7960e081dd1e32) (w 0x16242b9809d1171 0x13d204ec86d0e1e 0x6e41cd8cb71d06 0x3c62111ccdd18c2))) (q (q (w 0xba40f282230272 0x223c095898c8273 0x12742e18b3f10fe 0x1e9c65b84950866) (w 0xb4c16684f509ee 0x17c2bd89830736 0x1c3c2b9860918c2 0x4e4419801f118a)) (q (w 0x2052095c93310aa 0x38443af886d0092 0xba209cc70f0ae6 0x227409c8833013a) (w 0x1a9c35086ad0256 0x53c463828f052e 0x4ae630870e813b 0x1c3c09cc05f1939)))) (q (q (q (w 0x27415288ad0256 0x91204ec14f118e 0xab414b412b84e6 0x7963208c24829f) (w 0x1c32111c1c10e1d 0x3c6458281a703fa 0x120e0e281c70546 0xb040e38b051e31)) (q (w 0x1e9c07b86410906 0x120e085881b01f6 0x9441748c630d65 0x20cc3ff88c50866) (w 0xb5416581a5036a 0xa942c488b90452 0x206c07c87a71606 0x21fc3878223038e))) (q (q (w 0x22e426e889d09c6 0x120c447886d0b12 0x69445f88328af7 0x235c2f9824705e2) (w 0x231421984f70dea 0x163c679839b0a7a 0x12ec6c246bd8b26 0x165236fc547172a)) (q (w 0x69c38686df0e02 0x22b40e48b730aca 0x1af4271864110aa 0x71c40d80f90f4e) (w 0x21fc2c488b90af6 0x138c436870f113a 0x3dc241888f09ba 0x15ee0d287fe8907)))))))) (q (q (q (q (q (q (w 0x27440d46bd8166 0x9e473a46df838e 0x10a46928433118a 0xe3c470481589d6) (w 0x32dc40a896d1157 0x3d5424186bd033a 0x65a35ec86d0446 0x126c46385c31426)) (q (w 0x138c4478661092a 0x120c45686bd10fe 0x21b4111870f1eaa 0x71c09a881a8d7b) (w 0x1c3c0c788c70906 0x1c0209ac6bd113a 0x22e2241ca6f0a8a 0x3a2465b88150b12))) (q (q (w 0x10a46928433118a 0x227443684e710fe 0x88c09a87c909c2 0x215413c87f08d7b) (w 0x162445c85450446 0x9e4614861d10da 0x1514111819d196e 0x22fe43685891172)) (q (w 0x8f40ad8f931065 0x3dbc31887ff0f4e 0x2b845398393034a 0x71c40d88bf0f0a) (w 0x1a7c43f888f0a8a 0x13dc37886e30df6 0x162445c819d196e 0xe8427286bd0e1e)))) (q (q (q (w 0x139c270889d10da 0x88e11181350f92 0x139c43f87330af5 0x231a45fc1350f92) (w 0xa9440d8087055a 0x1f224c6c2e9038e 0x2632570c13502c2 0x1ad438788e50b76)) (q (w 0x138444e84f70df6 0x15ea4c6c1350f92 0x2b84419898d04a2 0x88c46288bf0f0a) (w 0x162437d88b90d3e 0x21b41d086bd09ee 0x4d43e484e1113a 0x4d40b287c88447))) (q (q (w 0x6a2bdc2230ebe 0x1ffc46280a7063e 0x162445c81a5138a 0x1e142bd88330e1e) (w 0x21fc272888f10da 0x1f24270889d09ce 0x3dc04e401b826a 0x1f240af801a863f)) (q (w 0x6e111875f026a 0x151470641358c86 0x68c0d280028447 0x4e609c8c608af7) (w 0x20ca35ec01b11c5 0x1ad45dc88bf82b6 0x13d40ac8ee2918b 0xf3c593887e931b))))) (q (q (q (q (w 0x484246870d0766 0x125424d888f0c2a 0x6c36e86fb131a 0x22fa090c70f0f0a) (w 0x231c09088c5049e 0x1c3c3c2801b179a 0x16240d288b88243 0x2f34035448d90da)) (q (w 0xa3c387801b0242 0x6c731848d0ffe 0x4863878c75063e 0xc7e35e831f1035) (w 0x1ac26b85731415 0x274081815f111e 0x4840ab87a709d6 0xc7c35e881b0036))) (q (q (w 0x2df444741218e1e 0x52c36f431f8216 0x223a0a5c1210f92 0x52c09a88d10c2a) (w 0x4843e481c71036 0xc7c43f414b8e1e 0xe4427b8815013a 0x32dc43681210f92)) (q (w 0x71c0ce81c11036 0x52c33e86f10e1e 0x2f34387409d9eaa 0x15d438741218036) (w 0x22b422785090b26 0x21fc04e889d10aa 0x185c43c806a8297 0x1d7c43686430242)))) (q (q (q (w 0x6c0a5850b075e 0x52e387809d113a 0x206c30d81030dbd 0x2e5c26287a711c6) (w 0x52c25980e3111e 0x6c42a88ad0c86 0x48443f809d113a 0x93c4af82e88037)) (q (w 0xb6c0b68785014e 0x22743ff81350c12 0xa9435e801b013a 0x227200dc1a51066) (w 0x48600d809d02e6 0x1af416f85c3196d 0xb3403541358242 0x52c0ed81348297))) (q (q (w 0x6e35e801b0242 0x1af4456813900d5 0x295c3e4401b8036 0x6c0b8875f02ba) (w 0x3d54387809d113a 0x1ae36a8f908037 0x113a04ec1110299 0x1dcc22489e7168a)) (q (w 0x1243b341118efe 0x6c1e68b928243 0x52e0b98764826b 0x4463ba81111c81) (w 0x7474b8d471991 0xb7e0ae812085b7 0x1e0218fca990035 0xb7c3b243cd9aae)))))) (q (q (q (q (q (w 0x1dbc0b3876685bf 0x112635a84890092 0x2d52027c8df009d 0x10741f8804f0966) (w 0x1dfc77284df0a16 0x13e3b98111079a 0x1cf43ba81670241 0x3742090c04f075e)) (q (w 0x4843b78d43034a 0x1e1c00d84a30b7a 0x1dd416f8789079a 0x48602783af0e7a) (w 0x1db2227c1a50ed5 0x112474d82af16be 0x1cf43ba82df0946 0x137c3c4804f075e))) (q (q (w 0x2afc12385bb1c82 0xf343ba81211cea 0x8b453c404f8222 0x44673a8abf1572) (w 0x13c3bc8b7f13b9 0x2a644ee404f89be 0x2a8a027c4df009e 0x2f343c1412189be)) (q (w 0x1dd426f804f0b0e 0xab459c8bb8809f 0x112634f8c9a85bf 0x12362c585351a59) (w 0x12362468d891739 0x12ce2148c811a21 0x135e24b84990d19 0x9e5d580270635)))) (q (q (q (w 0x2be22c5cc910035 0x18344ef84fd02a2 0xbc4321820b031e 0x6f415f8da10c1a) (w 0xafe0c786428417 0x224230bc2471bcd 0x10341dc87790876 0x29c6bd46bd8816)) (q (w 0x5cc3d246df8ef6 0x184e309801a8e1b 0x39f2387ca830035 0x15f431f475f8a52) (w 0x1e9e050804e8f0b 0x10823e4c9830b25 0x16e400d420f841e 0x62c5308d268b73))) (q (q (w 0x1ffe00f801d0322 0x6a383c7070299 0x2d944c148159216 0x2a8c00d481b8b26) (w 0x63c25b81369067 0x21b673c884c90ab 0x21e626f84511549 0x6a43fc3010612)) (q (w 0x1e9c278488f971a 0x2a4329827a89e3 0x1e9e0e3898a84f7 0x1fa447b856d151d) (w 0x144c0d288051a5a 0x209c3208ea10f4e 0x137441484a300ee 0x1ecc4c5818f106e))))) (q (q (q (q (w 0x2cc03586f0913b 0x13dc72a855e80d7 0x157e412806b09e6 0x22b67458e8919e9) (w 0x10d441a876f0852 0x20b43f4855f0866 0x157e03b882b104e 0x157c413c1a51d41)) (q (w 0x1ecc44e855f9316 0x157c3d9489d8f26 0x35145ca81828abf 0x1e9c75088050a26) (w 0x1374414882300ee 0x157c4c5818f106e 0x1e4c44e830f062a 0x13ee0d284fa8307))) (q (q (w 0xbac0e981af0d11 0x50410d86270912 0x19f433b87310d5a 0x2ac407d84fb0cfe) (w 0x161c3ef87a51376 0x268c3988f748abf 0x19fc57e8dca9047 0x21ac25180fb1046)) (q (w 0x37fc2af85330f32 0xda44298f451536 0x63c26e818300ee 0x12240d28e90913b) (w 0x128c07d88230d5e 0x214c299879910d6 0x19f452948b99e8a 0x213c3d284fb060a)))) (q (q (q (w 0x161c2af88a70fbe 0xc6c5898b431172 0x2a6c6ff84cd19f2 0x227442488531e8a) (w 0x13740c180770c82 0x1f3a182c32b031e 0xdec4e686890332 0x6bc12881d30ada)) (q (w 0xbac62981410c4e 0x1ab433a872f0912 0xa5c40541d3856a 0x53423c839704de) (w 0x74c33e86a10dc6 0xad42ac89bf01e2 0x1dc4e084a301f6 0x222c26e8f5a83a7))) (q (w 0xc1426e818303a6 0x2cda0e9cb870656 0x7ec2f0426f8392 0x23f40a642eb8382) (w 0x33b4357867f0912 0xad432084a305d6 0x13740c18b871eba 0x175c32b060a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8486502173637977514081),(13,1982578),(14,1581239),(15,16980582593),(17,9740205157030922625030),(19,5071218968503137950636129998356666),(28,75566497802060897743159500),(30,106394770266968805148909648),(31,9298280516121806602409),(33,136129065544266653944101787685919234596870),(39,123709487775768),(45,133606502392033),(47,16980467913),(48,86448526675474818955157523),(49,2312442300355490579888528234397717),(53,13023797680640209903647),(54,2028471242300489109506482273075206),(56,14362787926),(58,75566054927062595414474899),(59,16309280983),(60,75566829861467523177210039),(61,1094503917570711699),(63,1139548160450642138),(66,1139547606466412574),(67,139104597401788),(71,527418073891008798754985894024),(78,47521726429600686971222090062693023750),(91,128658296782878),(92,118477903405421912725274630),(99,824242854582894678),(100,8523395679932774555783),(102,873798943695364234),(104,8191327264458348617875),(105,136904768463029),(108,616563661211475943816483635394),(109,30409132992828971659703177040223264794),(110,8043600154838469697559),(113,14832836802),(114,11437274089915626496022),(119,3579082731498452017181),(120,136355214311597),(127,599232500440088165882096926854),(135,8634085138928023609435),(136,1121523316110852235),(138,999886538987978891),(141,37783396443450693088903193),(142,986406528176349318),(143,842259452384034894),(144,139104530211031),(149,1121496924475826326),(150,601708682971479262575478431894),(151,8265145765399077544083),(152,9335052420824926757018),(153,75566055066678583721443484),(154,6369280797389296321104462620360763),(155,1126021967399051459),(156,139103993364668),(162,1135043461780512846),(165,1013416029231218712),(167,1414199006833631258),(193,8966122028103466451008),(196,117570471175457090184601610),(199,16980386015),(205,9150296712869919252510),(207,8412557571909225906311),(208,8228229740560817389647),(216,12654984380961251581974),(218,1135044010798719160),(221,74961665777190732756156503),(232,29233222134314316329596799643072931737703702249482),(233,5030639290086243627035146761502845),(239,1139547611231649965),(240,139103993299061),(242,9335174020214560358581),(245,921139219441970303187357696050),(248,1338782651207984607975840436797446),(249,1139548160517415093),(250,136905507004631),(255,4381495708741934918596408827347078),(257,15705358442),(260,37783396492986988307562525),(261,139102583791803),(263,74054897778660493487399062),(266,128653330079772),(269,14020966716625669070901),(270,856721610538433558381347954714),(273,138555177124071),(283,981886983951990811),(288,1058468522609770664),(289,1058472920992137396),(292,1012665177679264895597375979554),(293,123617129618052973334986786),(294,1441187618577784849),(297,157240296464410),(299,1441187618846318617),(305,8043618171432042995739),(308,931005870987166365753912754266),(309,9150449851754554531870),(310,75566497811066994398191647),(311,1058452577342365849),(314,106115490029721),(317,2268186199260011091862184483282780781367365183710422974470),(318,136902218358953),(323,1116998273120780440),(325,1117019710979915896),(333,1099011914909606109),(339,8043618185727237677083),(347,623997044398274258357410250897),(349,1026926830597660840),(350,309521583664748076134960439321),(351,16980590817),(359,34760233285631685872205855),(365,9298276034515633184920),(366,76473782489603823409397928),(367,940931153109909574209830920251),(373,40379965883316081900889256513072242714),(375,16712024297),(386,73450877631247743024611484),(387,14794739153262386675778),(395,9335083948771970334876),(399,15772401778),(403,12027736546106405347334),(405,16308748318),(407,117661167575174),(408,126457260597382),(409,1139544310683238557),(418,7416487435122425118868),(420,1135044011537080521),(421,92368641532038),(423,1094477526070108243),(424,12618117929805699014681),(425,1121529913382019245),(427,1917097),(431,12175328513094859710474),(434,121510666264714),(435,75566497802060347382907018),(443,8633945507542929629215),(446,9224435015574619898065),(447,126453636219014),(449,571996609764109550677863374870),(458,9187505488181733982361),(463,1010265462141132823407404638274),(468,129205636579462),(469,616567590294190183953049723074),(470,4612167953620597694493),(478,1139547611231650008),(479,12470512453668838203410),(481,8486511163792654278743),(486,15436283928),(490,1089990970954121427),(491,8966135555948537143477),(492,1089988771796639890),(493,1089990970819895442),(494,309521584070576447957808668701),(496,11843327642267988451354),(500,252231817783099414),(501,16617236399593237087901235419493253126),(502,2535548817783202240660741470543901),(506,7859263338288086687922),(508,9187518997882044088472),(514,436943330768375441550184389349291197915186),(519,9150449853955188408377),(521,14564114486),(522,129208120000658),(525,1094477526070411414),(527,999917878962053270),(531,16980533463),(534,122408203798455938494070850),(543,963870386419859479),(545,1135044008315650217),(547,2434136767347830231678982132613144),(548,1950121864529903671),(550,8412692696941886718105),(551,127003793997848),(556,1585386374235431003),(557,15201053931985456078873),(559,9187505493132019597506),(560,860241),(565,1117015867454570648),(566,62476231120297846563851675032787419202),(567,3579082731499056414794),(576,604188189827517873662702608565),(577,136904701657302),(582,619041052557970161347927310536),(585,5071152112486502116943268841971734),(591,1013431976714698841),(599,2211030263823540322784191168659484),(601,574471885158684338592804446295),(602,436899196935856157),(605,8412710713539151020189),(607,75264155229776005848113212),(609,139103657795805),(610,8412728729037172129949),(611,8633895948155819139129),(612,819734302320672799),(616,34759975013195857382531098),(618,309521584070553912365539541018),(619,117269494288334069109948482),(620,15704752156),(631,12987070831177367224400),(632,1013393482733314071),(636,9335097461769942761671),(638,1139533316036698293),(639,16644497528),(640,1058472362376421403),(642,1917123),(647,10551947470167238500377),(648,194620672491619),(650,15705358563),(651,16242229475),(652,16242262243),(662,128652524773392),(665,1134992873239355453),(668,193520556802127),(671,2454431560583041301546289728946210),(672,9224493566768426270901),(673,1621353597059530792),(677,86447346691911527884062751),(681,8302016704205768220703),(682,5132066197314019215469570044534936),(683,9298276034515498795176),(696,1639370194860736556),(701,122058072596577),(704,1121512869408030893),(705,1135037413930541228),(709,1017933926738837618),(710,2990435),(712,9335079443522806890685),(722,1139539911764361404),(723,626466576952141692661269102786),(724,14362796118),(725,986394981693612166),(726,10551947467966604615705),(732,1126024165750882418),(735,13872496542212319518776),(736,14362820694),(737,139103993389225),(738,13724918087124272185396),(739,74962071767705884943982685),(740,12618117929806302994457),(744,8412557571358731739286),(747,477892914430121004347462975516),(750,1135044009792184435),(751,1135043461982863572),(753,1117027414004367540),(754,1135041812513841332),(755,11806479223652350386231),(757,12617964804670193491990),(763,15772442832),(764,1022573837773095336522956595222),(765,12483125306),(770,139104932790350),(777,16845856882),(779,1396217595149344799),(783,103670001262959567227592760),(791,626471715108263009166166720706),(792,16711999693),(793,136355885326525),(794,15436562490),(795,1135026959375114318),(802,14351864145614343323654),(803,13651153631026661179442),(804,14499438098204019736582),(805,8966144543904526303386),(806,7870515857365382719099762832277538),(807,1026937277300359313),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,309521584070576447955929595929),(812,15975398314778928013338),(813,3547451),(814,1860111448459337810),(815,3285257),(816,436899747497369626),(819,3318037),(820,986394433817034909),(821,1917031),(823,3514649),(824,3547417),(825,1053928080819183644),(827,3416349),(828,3514653),(829,3547421),(830,3383583),(833,3514655),(834,3547423),(835,31738066224962816346259490),(836,32947139636544433371283490),(837,14499591248083033849922),(838,14315123807345938333762),(839,963220717485135060304172531784),(840,554652149554246349471216975898),(841,1396182409300860978),(842,1666430276136091730),(843,2892087),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,3394610782212651966495),(853,16644907207),(858,3547457),(859,1121529363625869485),(860,136904970133677),(861,14647165200672710262850),(862,846825948315481241548315213846),(863,14942313105852063088706),(864,124804368777350),(865,15052993570294320398402),(866,80273610948643),(868,156547503123621811077211596800599509188642),(869,3187019),(870,9187505488183814619320),(871,3187027),(874,3383639),(876,34760196396652087829258262),(877,3514711),(879,56829405717592269223790770980137918519),(880,80273610948675),(881,3383643),(882,1292583126337929242),(884,3514715),(887,15704997946),(891,4612172460518827057181),(892,711649014735487006),(894,139103657549970),(896,1044962122311319761),(897,262474119589653374185372729350),(899,58334913813285427541655574),(900,1819514179955556396),(902,1053966020815699996),(903,14899699826),(904,3416435),(905,3449203),(909,1139513522008613021),(910,702641815480746012),(912,37783396497499936803749944),(913,1135037413930401964),(914,287236849089221411937397956634),(917,1116972981198831736),(918,1053922586415644778),(920,3416445),(921,1396182410777255961),(925,3383667),(936,15033884768),(940,810742502202146832),(942,136128400686889749762659555718424179056646),(943,134702188298408),(962,1139544860908953788),(973,12618009843414642122777),(976,810742502202245148),(979,12886433856),(993,76473561164692741804105885),(996,9335178530959671181500),(1001,15503794321),(1003,1139539913509413082),(1008,75264192587193745604518041),(1016,9298280537013198717100),(1023,139101174341789),(1030,309519770017737215012013072406),(1034,1103481422830567538),(1037,1139548160517488828),(1041,126035128862779262621941786),(1043,12886401088),(1049,16980361330),(1065,1917158),(1066,1139548159779496131),(1075,8965959893568273334406),(1078,15570853990),(1083,1666464917665529957),(1084,9187514500331140169928),(1087,1121522766153703619),(1095,71335294367430789385699442),(1099,136903694753961),(1100,106392335031039246893441082),(1106,3579078226246335963158),(1108,916113412467674390415538610231),(1109,29319698108435135673352214),(1110,9187573052624726589593),(1112,1121521664494362792),(1114,76171477310752275358351477),(1125,1026942225639678146),(1126,37782289463144991978414102),(1127,116010826260627),(1128,1288079525166702614),(1129,86447346669393529881427990),(1130,8782835536162544072894824801624089),(1131,3449209),(1132,207262304403512),(1133,8264979067335235330075),(1134,1094503917638443206),(1136,3579064711049407315990),(1138,4464634536726706651192),(1139,2892063),(1140,3088695),(1141,1441218405574606903),(1142,2892091),(1143,2028448957264014187371642338213922),(1144,137454793089219),(1145,129361814882671981649944602),(1146,309521584070549424160954171448),(1147,10551947485560669921311),(1148,8043645190834743615543),(1149,129203219939358),(1151,106393515870361244291309648),(1152,8965991420966902775942),(1153,11585118278274758623261),(1154,1121530462734844057),(1155,1135043461982617785),(1156,1900749),(1158,9187577560622870315190),(1159,1139548161054310573),(1160,139105000128685),(1161,2629947),(1162,176475643273266),(1163,562985691509096498),(1164,8154325639884241059904),(1165,9335110974768116465852),(1166,1121523864993988761),(1167,136905439584425),(1168,1139548160450642122),(1169,12953493683),(1170,73450914551760238665105602),(1171,209463475404880),(1172,136905573990601),(1173,1139513522008596634),(1174,1139548156289335326),(1175,963850593868234838),(1176,13688047119174080364604),(1177,3514721),(1178,2892097),(1179,176478126571600),(1180,100617394946126),(1181,209461327659064),(1182,2892123),(1183,2842939),(1184,2580767),(1185,981864992377716826),(1186,3121499),(1187,29319845686888028321480733),(1188,1134987379708313724),(1189,864771402066083904),(1190,1008886590141939808),(1191,837749804301860922),(1192,6862904954082770862138),(1193,8264843959346414444571),(1194,3579082729848245289008),(1195,3383607),(1196,4464634540572849659926),(1197,4464634531777360658488),(1198,2629943),(1199,176475374805014),(1200,126458467663951),(1201,284752808613717738307371589654),(1202,1008927827197239452),(1203,9335178522162168692904),(1204,3449175),(1205,1292580927314640918),(1206,3247018808625449877526),(1207,3088727),(1208,139105067139265),(1209,819735405792378934),(1210,128655745998912),(1211,9335079443522806939842),(1212,9150593984536427307062),(1213,2892119),(1214,1121530462063755417),(1215,128108406931628),(1216,9150593972441799458873),(1218,1135006073687965820),(1219,16779059415),(1220,16980361403),(1221,15705047104),(1223,1004406083547447435),(1224,1008909130667180128),(1225,86446682568577084262498330),(1226,842260551895662682),(1227,999901932284985483),(1228,122060220686486),(1229,2580791),(1230,9298194926832661831741),(1231,16980361435),(1232,8302030243596516425758),(1233,3416411),(1234,27506309415048039130251290),(1235,1135044010932404326),(1236,12765664863547799822362),(1237,1139547611231748312),(1238,12987070844371909402653),(1239,9335079438574266417346),(1240,15436333086),(1241,9335178534809304047797),(1242,15704768542),(1243,1135009371148263485),(1244,6937198175856412664564704217071704),(1245,9298212941231439749181),(1246,136904835317790),(1247,16644882552),(1248,15436791894),(1249,80273610948686),(1251,137455330025667),(1252,9150621011629736468569),(1253,1585320401255915597),(1254,136355281420456),(1255,8486340030308973068315),(1256,64987511238522682488291475),(1257,842274297670262931),(1258,1777865),(1259,1135030266030686301),(1260,1135035761374363817),(1261,4612208486566060326968),(1262,15704719384),(1263,1126002723596443802),(1264,7674408551144833646648),(1265,9335178534809303949469),(1266,138554170048684),(1267,1026944424327389378),(1268,86744892187379471762055193),(1269,13872496542762679066649),(1270,9298275992726473170974),(1271,9150639008432972570679),(1272,55917431253058330896359446),(1273,9224385467731911786650),(1274,9298276025712023183453),(1275,544992735355396121),(1276,1116976274834137143),(1277,708177872841491411419981119575),(1278,869294794177167376),(1279,86445059002895919177457742),(1280,9298028310144627318940),(1281,138554170474683),(1282,14020088512500852293692),(1283,118208171557011),(1284,3121467),(1285,129757406134416),(1286,37783396443450692887576605),(1287,554661820739554943554306932761),(1288,2213875032013178028058),(1289,139103993299125),(1290,7084369466306188484638),(1291,1116999922856960055),(1292,13651108582383788974135),(1293,1117027414004408500),(1294,37782510941179011878084630),(1295,2398346976349900914710),(1296,1139548160517701813),(1297,1139548160517701805),(1298,11585073225236054728730),(1299,13651694059681800183858),(1300,12282396844),(1301,76473487373228242582085826),(1302,1414166021081899034),(1303,8227950487142316875806),(1304,1126021967331745946),(1305,12986944727638820380743),(1306,10469859356),(1307,1116998270905163831),(1308,8412728729038447247554),(1309,7084252354570109820987),(1310,68916963067816319242567703),(1311,93698466337585965700472860),(1312,13872496542762007986201),(1313,684627416971264024),(1314,9298280542513307254996),(1315,9039449585005080797240),(1316,9335110972568355045570),(1317,4611951758295274070038),(1318,1126033512673812693),(1319,1139544861244612796),(1320,1139547611231617193),(1322,238048025960470),(1324,1589839392301080632),(1325,1288077324264357913),(1326,8043748796172604792967),(1327,100617461899411),(1329,16617195862012337906097615151594356742),(1330,157783945601050),(1331,3210026235238914695193),(1332,9187491980683735875734),(1333,986391685037965471),(1334,8228067599425534058550),(1335,16711999696),(1336,188572754444368),(1337,3579064714900986707990),(1338,15201053931985523187737),(1339,1810637),(1341,1040456871268745362),(1342,3247018808627060531226),(1343,1288061931101593622),(1344,3579060201952221806617),(1346,1139544312227045589),(1347,12765709902292852490266),(1348,3579082731499056414746),(1349,1139539913509396685),(1350,9224430507025579278504),(1352,1396214294534086678),(1353,3209985700644520189978),(1354,2066283061724846440470),(1355,1585333595798102089),(1357,15705260122),(1358,136905573728425),(1359,4612122915974116999197),(1360,1121530462130856089),(1362,8486502191785355919560),(1363,1121523865061089449),(1364,1121520017039089872),(1365,1288077325875011610),(1366,9298140883638609731611),(1367,2515308503280075497729613917339700),(1368,9298212941231439978587),(1369,1139547061408719053),(1370,3579082729847909736474),(1371,16711876777),(1372,136904701575337),(1373,9224493566767821938869),(1374,1116998272918601785),(1375,136905574113496),(1376,6715330999837115228183),(1377,9224493566766748197045),(1378,12765561280205473407007),(1379,1117021360649674841),(1380,41543425789977706497502604660720369832),(1381,76171551124784806201295058),(1382,128108541165702),(1383,15772262545),(1384,8486340029207381065789),(1385,3579082725449796042778),(1386,11437373169657520209951),(1387,1139544312226996437),(1388,873801142584434822),(1389,9187518998982025470131),(1390,1126029664987136075),(1391,12952510521),(1393,1933417),(1394,981904030141407378),(1395,136905037242576),(1396,869297543963803801),(1397,64684320575458384909893778),(1398,4464575984432851640345),(1399,118208171557014),(1400,16309248159),(1401,842260551895662620),(1402,1441187618846343197),(1403,1121514516997619865),(1405,1292599620488855608),(1407,1126033512673747122),(1408,15237447501882203758617),(1411,1022417731398590602),(1412,75566866831521262576779476),(1413,7626953570371634206016490371997718),(1414,1116958684795772945),(1415,1053941280395296847),(1416,1121530463137849528),(1418,106394770402078996147478615),(1419,1035948325248360595),(1420,3394610782210705539094),(1421,37783396492986989851140125),(1422,1558296054712623130),(1423,940939013525403965817992208413),(1424,157784281153592),(1425,136355146301519),(1426,9335178535359059812509),(1427,12618009843415447429145),(1428,12618117929806504124441),(1430,32947139672586426409041964),(1431,10589367913558135283737),(1432,37783396497488939070218296),(1433,601707171482019217629267410998),(1434,626472924218563573681246240962),(1435,873798945171775626),(1437,12765709898993713274909),(1438,1139539913509388492),(1439,76473782579687914410311892),(1440,1126003273486254131),(1441,16644915320),(1444,34760196396652087829258319),(1445,16778977439),(1446,113652309244507546731610184),(1447,972895731106177177),(1448,9335079443521531822237),(1449,1441218405574606873),(1451,1139548157698744477),(1452,127008761258182),(1453,127008761372873),(1454,1121524412534538294),(1455,15772401851),(1456,999917878962077834),(1457,15839338695),(1458,1933513),(1459,623996742166823858302160109778),(1460,1094504467595583690),(1461,73449401725068868234485894),(1463,16617053865335653605904364094353457158),(1464,846853145309220565352855535686),(1465,1941707),(1466,193520556769359),(1467,15772377247),(1468,129207784661197),(1469,16309248215),(1470,15772377303),(1471,15772401883),(1472,4612208489316584456252),(1474,36573585126071831024336951),(1475,15436316700),(1476,1135043461982617789),(1477,15838552145),(1479,8523395679932774531207),(1480,139103993274569),(1481,6369280803736230665563365718851643),(1482,8744815164959368052930),(1483,73148535482366097423524041),(1484,76473487337180751382143145),(1485,5071201634622283522776726666641612),(1486,1044962122311319752),(1487,1139539913844850889),(1489,8486322015906839584791),(1490,1139548161054572749),(1491,9187577556224555385057),(1493,9187505488733838868674),(1494,1044962122311344342),(1495,9187505488733100589209),(1496,76171514204268464082493656),(1498,1126033512673779925),(1499,9150548930945954291766),(1500,1441220604597854264),(1501,1441220604597854256),(1502,1121508470421790873),(1503,1139547609687875765),(1504,3579060207452397232153),(1505,1121529912375042229),(1506,1121515068766740661),(1507,8228090130622240235674),(1508,1135041812513849533),(1509,1139539913106366621),(1510,16980467934),(1511,819718359335002163),(1512,1094497319091937461),(1513,76473229105300411766177986),(1514,122060287959235),(1515,75264303285685782591512770),(1516,1860037229746470986),(1517,1933393),(1518,1121529913046163637),(1519,626472924476854024459007885506),(1520,75264155229776005848113211),(1521,8560316192426871554242),(1523,235851754438736),(1524,8634076146022420242579),(1525,1121529911972421813),(1526,15839502541),(1527,188022327369750),(1528,8597218688323234226386),(1529,106665178448006),(1530,16617317561422626556905373725637033990),(1531,1670883296013762582),(1532,139104597401820),(1533,9335174018565091729596),(1534,7121294492848293650486),(1535,75566534745091940000940241),(1537,9224493566767822184658),(1538,7121294495598012334134),(1539,851282596369686674),(1540,15839584425),(1541,626470808524578760987141374156),(1542,1585333595798167632),(1543,37783174906860530037088278),(1544,9261233907786281304210),(1545,4464634540575601393744),(1547,1121523315305160857),(1548,12618090910408166268950),(1549,12618090910408166268998),(1550,37783396492985339442855992),(1551,619045284241137240859051901108),(1552,11621863147636018077725),(1553,1139547609419415733),(1555,9150296712868308394014),(1557,5132068675008150652491811234914498),(1558,138003206561927),(1559,1585335794821455960),(1560,74961333740315296645193758),(1561,12550651934),(1562,15705309280),(1563,136904701657286),(1565,76473782584179418134610125),(1566,10552519497145680912406),(1567,9298280542513240146131),(1568,12765561280206010277917),(1569,14161207434),(1570,999917325447807111),(1571,12214689846),(1572,15704965174),(1573,1116992773347090489),(1574,14020088505352482938909),(1576,123615100291544634567647238),(1578,15436529718),(1579,819754099772031030),(1580,13651153631026661310546),(1581,4612208495362153349176),(1582,3579078226249758515226),(1583,12765556771658379354138),(1584,16980467920),(1586,284755528881373903497284157510),(1587,309519770017737215563648335942),(1588,1715985815358570584),(1589,37783175050993312446734415),(1590,1414199006430732314),(1591,100065222246431),(1592,123707273224246),(1593,123707272380444),(1595,1094498968963309715),(1596,14362935495),(1597,1121523315976642774),(1598,571996609764109550677930729494),(1599,14899962043),(1600,75264192533143952200892568),(1601,5071174398127919812001342900322442),(1602,292766965087731738),(1604,41542715769455781328310738345587310726),(1605,1139547610426384589),(1606,8486502191235264069766),(1607,13909362977973501091862),(1609,73450582456316567458594962),(1610,128652524994591),(1611,626473226745148367570164220060),(1612,111829918476942290041921591),(1613,1396179110363332663),(1615,37783396492987538466111544),(1616,176475374805042),(1619,37783396492987538466078749),(1620,963870386017198219),(1621,8191178614880360022102),(1622,136905037054153),(1623,12617969311018801094687),(1624,837756402579128347),(1625,1585335794821431325),(1628,837768498281513018),(1629,34760196396652087829258266),(1630,125356876398760),(1631,623997044361367257763787899074),(1632,810742502202261534),(1633,864790096045736000),(1634,76171551124784806201073842),(1635,1121524965713928361),(1636,138554170474668),(1637,999901932285010067),(1638,6936818044361583542419),(1640,4464634536726975152184),(1641,128655344107655),(1642,139104865796269),(1643,9150566928848098377817),(1644,1044960472976752834),(1645,8265123232005697019962),(1646,16980467944),(1647,118208171556999),(1649,2535600817008393658009086796701713),(1650,42041906513829067936818363807138512918),(1651,118209782210714),(1652,1135026963334570077),(1653,1139547611231781052),(1655,8117414155484147122315),(1656,12765561280206010277919),(1657,16712040679),(1658,129207918559400),(1659,123159598211216),(1660,15503990985),(1661,16980189357),(1662,10604134430),(1663,37783396492986988307603485),(1664,75264044968212307621019794),(1665,16711811241),(1666,75264155639667350325084312),(1667,68917073752787110309036226),(1668,9298140884736309698590),(1670,9335174027362191507637),(1673,138555177124009),(1674,5829855740962542395422),(1675,1117015867252736089),(1676,963853889651286094),(1677,3394610782212584628246),(1678,8043744303020015943879),(1679,4464634536726975143992),(1680,8634085150470546735193),(1681,4464634531228745654297),(1683,139101174431917),(1684,14020088509750865256508),(1685,1058472916629209118),(1686,9224435015574619898060),(1687,8560298174177856389209),(1688,36574286205931623916429337),(1689,1121522216330772632),(1690,1139535512979595432),(1691,76473598022154291630325941),(1693,1008925627905581208),(1694,23576488605835282576654342),(1695,1121530462734835865),(1696,7084387480704966434846),(1697,4612208486566060294173),(1698,8966176093294126874824),(1700,15637995702),(1701,235851754471512),(1702,76473782561665268489609384),(1703,968375087236817043),(1704,1134986279256858705),(1705,702640713217220636),(1706,15906463930),(1708,1008905284121591904),(1709,1139548160920436954),(1710,68915560944106289157628051),(1712,12802603403636021887036),(1713,64986920969749866344431750),(1714,8670974137219241312424),(1715,137454725931226),(1716,229),(1717,4612208486566060318776),(1718,136355281404087),(1719,136905574113464),(1720,106664910012554),(1722,114852565094406981922807837),(1723,1116991675178483832),(1724,8043618172539943247899),(1726,128654941454504),(1728,74962440810696296556298390),(1729,37783211917454912755327005),(1731,1004422575752052904),(1733,1139548159443574941),(1735,9335178537559559471277),(1736,309521584070549423607439925273),(1737,309521584070549423609117614102),(1738,124806650757288),(1739,8412557571359201657000),(1740,9150566931049000927325),(1741,126454441041950),(1742,9150404784419448447030),(1745,76473708765686720051503284),(1747,113643639274792352479641625),(1748,69823878640316744065187990),(1750,9298280542513239957673),(1751,11437499272096421175318),(1752,1121521114201645228),(1753,1139513522210095258),(1754,1004423126850265222),(1755,810742502202212376),(1756,76473561128674390548431036),(1757,1053941280395296874),(1758,7932964730244871307328),(1759,98967590600782),(1760,981870484633411611),(1761,1053969318478708842),(1762,1121523315909263513),(1763,1126033510593151158),(1764,3039519),(1766,1139547611231748280),(1767,1094475326912929942),(1768,1116998272919207993),(1769,139104127189160),(1770,7896044219949998620695),(1771,119857371807834),(1772,1008928926775509088),(1773,864776895597092923),(1774,12081004712),(1775,136902151184556),(1776,34759827313132582266462237),(1778,1035926881885814886),(1779,1396163716999208991),(1781,1441187618913443865),(1782,968380582781444234),(1783,1121523315305357481),(1784,37782289539703984942719001),(1785,16711983320),(1786,1135044561695826115),(1787,1121498023584800846),(1788,15827824379233628250182),(1789,12765664862997775466522),(1791,15705227350),(1792,122408351372412926619615298),(1793,123315045737123898500644930),(1794,9224218816401206624403),(1795,1135040711994867791),(1797,203963433967666),(1799,1396217597028425783),(1800,15839535249),(1801,8671019180364488376514),(1802,138551015473231),(1803,1004388484850630684),(1804,136904701354157),(1805,4612203968122623295543),(1807,1585333595798208599),(1810,194067829317658),(1811,75566829861467523177136274),(1812,104576695600647841765384221),(1813,1445718706264408119),(1814,4243043903918284668983),(1815,1896078669001457719),(1816,1139505274328907806),(1817,1121529912375124149),(1818,106394770402113081545195617),(1819,9335115476168250974402),(1820,75264635291046463315312792),(1821,37783175050993312446734358),(1822,2398346975798534291481),(1823,12765583798204147130397),(1824,128653061644312),(1827,8043428987816060264527),(1829,1139547609419391129),(1831,29319808829440772280672285),(1833,16980246701),(1834,16980467793),(1835,1860053170920022066),(1836,1445722005201936434),(1838,193521093714008),(1839,9298140900131283918875),(1840,1008927826593251472),(1842,122606217510990),(1843,9150593984536695742522),(1845,1121524414950457434),(1846,981870485908709403),(1847,1139548161389608990),(1848,206716307021912),(1849,1008885487811289119),(1850,136904701575352),(1851,8043744286519219970071),(1852,15571148995),(1853,9187500967539139477657),(1856,136903694672041),(1858,122601586933790),(1859,1004402778501988382),(1860,136903694557337),(1861,1121529912375025817),(1862,113643491624268673533354039),(1863,6973711527561803710492),(1864,1116992768381034553),(1865,1139514620849135674),(1866,111829881506892948957519927),(1867,138554170474685),(1868,9298212975316300472413),(1870,1121529913448865973),(1871,9224362949182877810771),(1872,15436611648),(1873,12885778496),(1874,1121521663957368985),(1875,1139548160920133805),(1876,128657893621839),(1877,1053948423999258730),(1878,1139535513248047272),(1880,1094498969231794357),(1881,1134993977180651599),(1884,7158165463548002771082),(1885,5132068675008150598438717417259160),(1886,1116976276981882958),(1887,9150566947541339070491),(1888,981883686357368922),(1889,9150422813660022513722),(1890,12987624804171660402780),(1891,1139547609419407541),(1892,9298275989428407902297),(1893,122601586999374),(1894,9150589446846235230297),(1896,9298275991627162722397),(1897,1134992874514653262),(1901,8043649714780571410522),(1902,34759975017706603835285526),(1903,1121530462198112440),(1904,837748700830187551),(1906,15503851719),(1907,138554170466473),(1910,136349106503711),(1911,10552519480646496935958),(1912,12987642820769193140312),(1913,7896044216647773003834),(1914,579403091104695404658374082619),(1916,1099011915513651410),(1918,3579078226249758760989),(1919,626472622208429056065789198517),(1920,10551929455767118389273),(1922,9150548933144977547322),(1923,16711999683),(1924,8043618171438351753274),(1925,188030850195478),(1926,8634040080387332194393),(1927,8486484144393913065499),(1928,8265105217604838694970),(1929,126453501706271),(1930,15906275496),(1931,1053922586415644751),(1933,981871590654828571),(1935,15436873824),(1938,126453501517840),(1939,16913318012),(1940,9298167937122211668057),(1941,136350046224504),(1942,128652659474566),(1943,128658297274458),(1945,1035907085978165279),(1946,7084369463005371957271),(1947,8486484127351483146333),(1948,1414190210337841178),(1949,11584825526706189361181),(1952,702640712008851484),(1953,9150427321111833264248),(1954,16913350780),(1955,34760196392146838866862102),(1957,37783396411922745173434393),(1959,9335178537559559774413),(1960,1396179110363324438),(1961,139104060203114),(1963,203417369329699),(1966,15436824666),(1967,139104932913325),(1968,1121523315976618184),(1970,96722330575308749361905720),(1971,8043492038211044360221),(1973,15503851689),(1974,1884333),(1976,36574286124867380446683161),(1979,15436898491),(1980,1026924631440031901),(1981,123314123386405015691821122),(1982,126456051654710),(1983,34760196392146288641253398),(1985,9150593970242776203321),(1986,37783174879836731571675161),(1987,284752808613717738307371589657),(1989,76473745627645273106301006),(1990,34760196392146288641499161),(1991,4908897787114624135346077078863927),(1992,1540279456911450134),(1994,12617964804669589348383),(1995,9298167939323516395550),(1998,3579082731498452246559),(2001,12282216478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e042318e8b0729 0x1fec0e080fb1c7a 0x16243d1888b133a 0x359c0c7818303a6) (w 0xcac32084dd060a 0x22b21cac18f1e4e 0x3ec71e877508c6 0x21843cc87ef03a6)) (q (w 0x60c1ca853310e2 0x13741828d67031e 0x35e20e9c32b0c82 0xcac18284dd038e) (w 0x63c1758f268657 0x6940e9c32b03a6 0x90c10083a885d7 0x13746b38cd88657))) (q (q (w 0x2ffc70943958c82 0x69c1958aff072a 0x144c32084dd1b8e 0x70c2a48196872b) (w 0xe5e289807707ae 0x74c17581c70729 0x69442941d3860a 0x33cc2bb851885d7)) (q (w 0x3e143cc43959ec2 0x21c43ba87ef1016 0x13740d043a98f72 0x12260d287ae8343) (w 0x268c4b485eb1bf5 0x36fa266c67f0d02 0xd3c52044fb837a 0x235436e87291652)))) (q (q (q (w 0x360a102c01b040a 0xab414a434f8772 0xb046ca455f8216 0x2d9c2ea8ef88bc3) (w 0x18d4085814e8bab 0x161c2c488b7038e 0x17ae0f68292829f 0x3c9c33f86a3029d)) (q (w 0x20bc26f818f1326 0x22dc2808149003a 0x162452f888b0b0e 0x126c6ad8f26829f) (w 0x3c7c274866100ee 0x7046f28501029e 0x6642c388b71116 0x162442681a30022))) (q (q (w 0x29ca0a7c6410292 0x10d4280c3990722 0x7046f246758146 0x19d43c08b371093) (w 0x2c5c26e89c11e3e 0x6642c388b7029e 0x162442681a30022 0x4ac0fc8848829f)) (q (w 0x53c00180bd137e 0x22dc0d181990022 0x1e042c4884d0b0e 0x16244e08f1f0cea) (w 0x161c2c488b70392 0x183c2898540829f 0x51431b8cd083f3 0x22764cd82989093))))) (q (q (q (q (w 0x22b60a28ed319a1 0x6a45ccd150f95 0x7ec00d46118c22 0x806100801a83f7) (w 0x6a2e7c5cf0035 0x16c400d45d38ba6 0x16be2d7801a8b63 0x6a2d9c5b30035)) (q (w 0x16d400d45b78b6e 0x183e307801a8b6b 0x177a289c5130035 0x16642f145df8b32) (w 0x22fe480801a8bc7 0xf6a28cc5990a31 0x181c00d43db8b32 0x172e2e5801a8c0f))) (q (q (w 0x6a1e3c3c70035 0x16641ea43cb8796 0xf662cc83d887ab 0x6a1e9c3d30035) (w 0x166430d43d187a2 0x8462cc82108c37 0x6a106c5990419 0x81c00d45cd8b9a)) (q (w 0x145e2cc8516840f 0x2912462c5991435 0x2b2c00d48c78b32 0x237e561801a91ab) (w 0x6a471ca850035 0x166459f48fd96ce 0x237646e801a9203 0x6a485ca4d0035)))) (q (q (q (w 0x2b5c00d498395fe 0x264e2cc8bb0931b 0x2e5a4cdcb690035 0x16645cd499d8b32) (w 0x286e5c9801a938b 0x6a1a4c5990691 0x2f0c00d4a459612 0x294e5da801a949b)) (q (w 0x6a52bcc930035 0x2f7400d490d921a 0x29862cc8bc894bf 0x6a53ccb330035) (w 0x351400d4a83998a 0x2a3e578801a950b 0x22d254cc5991b1d 0x33ac00d48b58b32))) (q (q (w 0x2b0e6fa801a9547 0x36b2565c5991b45 0x373400d4ad78b32 0x2bc65f5801a95c3) (w 0x6a57ccbdf0035 0x2aec00d4afd96f6 0x2bfe713801a9577 0x6a581ce070035)) (q (w 0x16646c04b059d62 0x2c4e77c801a9613 0x3a9a595c5991dfd 0x155400d4b338b32) (w 0x2ce663b801a8aab 0x3fa559c5991565 0x2dac00d40ff8b32 0x192e325801a967f)))))) (q (q (q (q (q (w 0x5125a2cdc70035 0x166448f41458b32 0x2d1e2cc8c3e923f 0x3d3a35bc5990d6d) (w 0x16646054b558b32 0x2b26564801a96cf 0x6a4e3c9c70035 0x38cc00d49ab9356)) (q (w 0x28ae2cc8a2a96d3 0x6a2f2c5990bc9 0x16647c743d787ae 0x2db674e801a96d7) (w 0x6a240c4810035 0x16645cc4b7b97a2 0xade15b801a9707 0x6a14dc29b0035))) (q (q (w 0x219c00d435386a6 0x106e20d801a90cf 0x6a02dc05b0035 0x77c00d4b8d9806) (w 0x2e4e60f801a83bf 0x6a4d9c9b30035 0x150400d49e393c6 0x2946528801a8a83)) (q (w 0x6a03bc0770035 0xccc00d4427884e 0x2e5e2cc8cbe8667 0x6a096c12d0035) (w 0x249400d407b80f6 0x21de2cc8876924b 0x6a4dcc5991371 0xef400d43ab8756)))) (q (q (q (w 0x7d60fa801a877b 0x6a03cc0790035 0x9c00d41218242 0x1b7e2cc86de804f) (w 0x6a5ccce8b0035 0x60c00d4b9b9b9e 0xc16182801a8307 0x6a195c32b0035)) (q (w 0x74c00d4397872e 0xe562cc839483a7 0x6a2eac5d50035 0x1664424401b83f2) (w 0x16662cc88ac83f3 0x2bdc0658457041d 0x32e320827312fa 0x6d600f81b505e1))) (q (q (w 0x139c32180211821 0x65a003c0d5000e 0x861ed831907ea 0x3d12107c18b13b1) (w 0x228218cca9b021e 0x71c78b43db9d92 0x1c09483f59386 0x1c1fa4129824a)) (q (w 0x21261288ca6800f 0x1e0948a07000d 0x209474881450bdd 0x20d46e886568253) (w 0x71400346578ede 0x22b60818c6c800f 0x49c30a83cf1905 0x2766610890292fb))))) (q (q (q (q (w 0x24cc5348c2f1055 0x33fc21486a7106a 0x1e4c0f684211206 0x2bbc089807b00fa) (w 0x20b4273897d1052 0x36f40038805106e 0x1ec0d3894a80f7 0x376a03dc98b0392)) (q (w 0x20b61558215842a 0x21624a5c1ed1422 0x281e18183831e0e 0x51c1c18c370f51) (w 0x3d1421380e30a32 0x281c00881c9006a 0x10a420b80e70106 0x20e2738155188a))) (q (q (w 0x107461b82870041 0x8cc04c82148043 0x242414386290636 0x846a481110b1e) (w 0x14645a58d6914f6 0x3d142138211133a 0x2f5400881c9037e 0x2ee457a82a50106)) (q (w 0x255c33786ad05d2 0x1c560823d0d3a 0x139c622824f01c2 0x16f44f54021833a) (w 0x2ee440e876d0107 0x72461a8f450446 0x1c7c17489b702ba 0x31411e89570d5a)))) (q (q (q (w 0x1c27381550136 0xdc0aa4111806e 0x1bbc01089dc837f 0x5540e480c5133e) (w 0x2c00384e7006e 0x36ba010c111046a 0x1bbc088c6ad12ae 0x105c73a8dd0842b)) (q (w 0x6fc1238235018a 0xb8c27380210a76 0x93c6e88a430a8a 0xb8c06280cf034e) (w 0x303c4a441bf81ae 0x270c2c3872d179a 0x139c0df8021129e 0xb8c067809b034e))) (q (q (w 0x7246244021800e 0x8c43c2831a837f 0x33ba118cb510132 0x15f469b4417806e) (w 0x10760ca863d0c76 0x1400e8acd1991 0x122c18a83d8800b 0x190430585830e46)) (q (w 0xdc00581dd0ace 0x1e162b388528e5b 0x55467380210ff9 0x2bc13d49098a32) (w 0x29ec11f86930426 0xa64352869b0e26 0x1e14295852703da 0x2c42887df109e))))))) (q (q (q (q (q (q (w 0x183440c861d0052 0x6943fe827b8ace 0x190448487c70216 0x183440c80370f0a) (w 0x42c13d49098ace 0x1e140d287fd1032 0x8ca13dc5670c1a 0x55465480eb01da)) (q (w 0x84453d827b0f8e 0x149c3208909034a 0xdc00588510f0a 0x159c30686290c5a) (w 0x12741d08ad281d7 0x1e9444d852d0206 0x22340ad816702ca 0xbc434d8e0e84f7))) (q (q (w 0x1f1c08582990d4a 0x20c43fe81ed04f6 0x18b440c80eb034a 0x223443587850c1a) (w 0x71430d40eb8ace 0x51a075c56701d6 0xbc4418427b8122 0x235c2f7824704a2)) (q (w 0x9ec55886210e6a 0x3c54460853d0b7a 0x69c00882231992 0xe2c0d287fd033a) (w 0xa7c2c187231186 0x3ac0e6860d0542 0x1e140ee856d111a 0xa4a075c56710a2)))) (q (q (q (w 0x196c296cc9b15be 0x242632387170d3e 0x7b446182231182 0x1e0c22b8b46940f) (w 0x1ab43238deb1686 0xa4c35286a10e26 0x7b45038831055a 0x122c0d283b30ffa)) (q (w 0x160c46180370e5a 0x186430581cd1032 0x7742b3864101d6 0x1bba075c78516e6) (w 0x2af2396c721055a 0x1cb41718a078b0e 0x1cb67a28b430b7a 0x262c3f781ed1211))) (q (q (w 0x3d1437785871686 0x88c664853d0e5a 0x160c24581a50766 0x2dcc2b686410c36) (w 0x77401b80eb0f0a 0x161c736448b8ace 0x326c34c86a30532 0x8ac20b8c4903da)) (q (w 0x159c07582f1048e 0x122c315862d0c16 0x149c53d85fb1d46 0x694005800d01d6) (w 0x2640a3472d8f0a 0x3a44736894a9213 0xb8e17185870fde 0x1dd45ad89f70b81))))) (q (q (q (q (w 0x21bc0a380950462 0x17ec2c382e30fde 0xd401b80eb0e5a 0x122c315862d0c16) (w 0x149c28c8a7b034a 0x2c3c2800d0ace 0x2afc5d58700806b 0x15f401a854514de)) (q (w 0x343c285190a4e 0xd624586290ace 0x2562fd82e31315 0x17f45d6857d1755) (w 0x3ac1158417012a 0x29ec314862b0c16 0x25c4005800d0a4e 0x18b428c8785034a))) (q (q (w 0x122c01a853d0ace 0x26466c84f88463 0x8c42ff8233012a 0x14ec1088a7b12e2) (w 0x18a401a853d034a 0x149c245860b0c5a 0x3ac3c285670a32 0xd60e2800b001a)) (q (w 0x16f455e85330e41 0x3d142c38b431316 0x69411180eb0ada 0x69c008827b0a7a) (w 0x33242a48f150616 0x160c391838b0f0a 0x734150829f0c1a 0x2560ee8567006a)))) (q (q (q (w 0x16f43cc84a313c1 0x3d142c38a9b1686 0x3ac04a82f1048e 0x9ec11183850c32) (w 0x3c5418581a70022 0xe2c3c28cc90a92 0xa7c30685830e46 0x159c01a81cd0542)) (q (w 0xeb43c9403583ba 0x2ac204ac831104a 0x189a04cc4a3146a 0x2544db80991276) (w 0x160c11584170dde 0x181c0db8f150452 0xd430981dd039a 0x11d204ac56d0ace))) (q (q (w 0x1362075cc410ce6 0x3ac371872f189a 0x26429a85b50766 0x254002827505b6) (w 0xc54483856d0dde 0x8ac20b82210e46 0x8a40e686070b06 0x159c0ee81b71e2a)) (q (w 0x181c7a280350c26 0x159c54d80350ace 0x155a04ac0350c22 0x159c3038199034a) (w 0x159c54d421183ba 0x262a118c0350c22 0x189c15282ad05e2 0x10a42858c350936)))))) (q (q (q (q (q (w 0x14f43778f450be6 0x184c2c1856d0c82 0x7743038723070a 0x8c401a80950ace) (w 0x181c664872f0e3e 0x25601a81dd0ace 0xa9415682751315 0x8dc05082970eea)) (q (w 0x8f404d8155136a 0x2c006864114f6 0x149c2c386ef006e 0x184c30881dd039a) (w 0x159c01a86071e8a 0xab413a883085c7 0x28414b8783054a 0x26c0aa89b50216))) (q (q (w 0x3d141718a7b047a 0x255c3508c490dde 0x342938641012a 0x159c0e680370016) (w 0x844309860703ba 0x159c4298231006a 0x8c64ba8abc812b 0xecc313894501d5)) (q (w 0x3d1416585b50132 0x2e2478a85350dde 0x147b58595180e 0x94411882f1054a) (w 0x734005856d1892 0x7743918385062a 0x84430986070ace 0x2a6c01a8095048e)))) (q (q (q (w 0x2d0c2b380350c22 0xd430382230ace 0x162b388530ace 0x10cc70f897b1835) (w 0x38fc3d44035893a 0x5e42784095913e 0x8464f48a5a81d7 0x8c60b381631ba1)) (q (w 0x16f450284af0c45 0xeb6105880285c7 0x1fea20bc2a50271 0x127426c448b8a26) (w 0x181c51144af9536 0x65c0de8b4489b3 0x136431986071036 0x14a42e98c09032e))) (q (q (w 0x164455144d98b96 0x13e62bf819303be 0x149e0c98cfb12ed 0x8d403b898914ad) (w 0x14a6293800f0606 0x243c2db82c7180d 0xc0e00783010606 0x2d141058a171a3d)) (q (w 0x14a403883030b76 0x12dc2938859108e 0x288c3058235092a 0x165a181c57f0c16) (w 0x271c59a854f1856 0xc0c0ef85cb097a 0xc0e305857f0326 0x1bf225ec00f0df9))))) (q (q (q (q (w 0x38dc293c00f1e0e 0x3a7a294c57f0326 0x14a4511455781ee 0x2a62294c60b0afe) (w 0x182c294856783b6 0x27543e145298606 0x160e0c888c50afe 0x16460c882c71595)) (q (w 0x165e7a985871075 0x21322dbccf310a5 0x2f2c2db45fb8b12 0x1f5c42946298afe) (w 0xb5c2bf8aa30a2e 0x18a42bf852919e6 0x149e29388ca8c53 0x12f42338a3d18f9))) (q (q (w 0x216450b863f0996 0xc0417e830d0616 0x10a42c188c50612 0x19042bf81930322) (w 0x2a643ff86090a32 0x165a25ec62905ae 0x2d8c5ac45838afe 0x64c2c18b508b2f)) (q (w 0x2a6430485190b2e 0x160e2bf862905ae 0x1a0c46880211369 0x262c1288daf0d3a) (w 0x2a6c377809b0a32 0x399c472462b8842 0x164c0b6839b1022 0x17b2316c40f0eda)))) (q (q (q (w 0x24cc21984f71716 0x18ce39d871f0e2a 0x19ce3df81570ef5 0x18cc339815d1369) (w 0x326438b868511ee 0x164411a8d310c5a 0x16ec54c86090ffe 0xb5c2c1863f0c52)) (q (w 0x375a316c4030afe 0x2392319c17102ba 0xe6c31988850866 0x18b441482510b26) (w 0x18fc2dd87ff0a52 0x18b62bf82d70b06 0x8d4316862b00e1 0x182432085910a52))) (q (q (w 0xfcc25e8a990ffe 0x18fc31481910bc6 0x2d0c2bf82d70b06 0x18a416b8a990c12) (w 0x335225ec62919aa 0x8d426c45838c52 0xb5c25e86070c72 0x134a25ec5830afe)) (q (w 0x136618585930a0e 0xa240bc89650f91 0x18e41fd84d91a4e 0x15fc0c581910c7a) (w 0x18fa26cc2d1003e 0x6442f1831b14ee 0x141e2bf8b650326 0x1f2c40e8de10f51)))))))) (q (q (q (q (q (q (q (w 0x10cc65d87bc8b07 0x7b478d86911526 0x393c3d84629846a 0x1e4440788111e22) (w 0x1e2a315c23500e2 0x18a43488a931ece 0x160c31581ed1e36 0x141a2c1c23500e2)) (q (w 0x107c210863f07e2 0x58407685831612 0x91c144817901e6 0x190430686071a4e) (w 0x8d400f82d109b2 0x14a42bf818b0322 0x17cc5a140f3897a 0x25444842898e52))) (q (q (w 0xee42198efc812b 0x39b41f08af485a3 0xf8220fc7991bb6 0x20640818af50556) (w 0xf8644687a51062 0x1366304860d0ddd 0x262a20fc587083d 0x281c20f45078c12)) (q (w 0x12f429482350a0e 0x107e26c860701e6 0x14a420f89ef07c1 0x181c30680f3097a) (w 0x76c5fd441f8c12 0x16243028baf01c6 0xf8445b824f0f06 0x14a40c988511062)))) (q (q (q (w 0x33cc30680f3097a 0x15fc3048607083e 0x17d4293863e89b3 0x64c0ed85870c0a) (w 0x163c2c984d9083e 0x26047b241938afe 0x13664a98884883f 0x1a844998a2509ea)) (q (w 0x2242283c6ad0d66 0x23642f745278206 0x2af443788250b07 0x18ae0c982be8c53) (w 0x64c7b68f5f0acd 0x160e12885828acf 0x1812293c5270f51 0x77c5a280e30b12))) (q (q (w 0x2d140ed881a83bf 0x15fc1478193046a 0x2b8c2c1462d8ace 0x18b42bf81bd103a) (w 0x18cc0de88048c67 0x205a079c62d01e6 0x2a8c70c82c703be 0x15fc11a862d01e6)) (q (w 0x2442079c5670326 0x3ce0c980f30b76 0xfec3158bed09a5 0x3cc152863d0c72) (w 0x15fc29484bd0326 0xd7c2b081ea81e7 0x198c33386cb0e32 0xedc128824f0112))))) (q (q (q (q (w 0xdc4016821900ca 0x4fc620847915ea 0x1ba438986ad0282 0x1a9c35286a10cf2) (w 0x7b408182ab052a 0x2263428252805b 0x2dba09fc1770991 0x200a0c9c0ab0162)) (q (w 0xf7c252831b173e 0x13dc1b9839b0326 0x1f3c3fb8e1f152e 0x1c43fc87ed0fd6) (w 0x64e2898b7915fa 0x15cc4c685970635 0x2a120efc51316f2 0x17b446a853d0622))) (q (q (w 0xecc58985bb03be 0x1bd436a88d7080e 0x20044bc81930de2 0x1fe43f685130906) (w 0x13ac57e80710c22 0x77e1238bb88327 0x24a20c9c1931ef9 0x15cc57c85cb1722)) (q (w 0x64c09f87f483d7 0x4fe57e8149087e 0x2c4c0c9c1c10ebd 0x151c18d83c71306) (w 0x144c46e81b916f2 0x4fc18e83210ff6 0x1c430887f90fda 0x14945ce413f95fa)))) (q (q (q (w 0x9dc0da42198626 0x17641668eba84a7 0xffc0408a7a858f 0x5442f1830d07e6) (w 0x56c272831702a6 0x82c10684e1003e 0x65a106c01d09ce 0x834320819d1222)) (q (w 0x13840ad84e5062e 0x326c34b8e1e841b 0x2d0c3778c35095e 0x31241788139048e) (w 0xc5c00e80710272 0x1384105815b09ca 0x7c10682cd09ce 0x1db42de8ce2841b))) (q (q (w 0x1e4440588110e8e 0x1b7a189c81d103e 0xc5e36d8933162a 0xc5c34e86a70a59) (w 0x74038831303da 0x1fd477e878e862f 0x1f9c190ce8714da 0x13842728149062e)) (q (w 0x5940ad84e7003a 0x71c18c431782c2 0x83427084e5062e 0xdc60ee8cf2862f) (w 0x34cc56b83df832e 0x1384273831704a6 0xf7a106c20d02c2 0x345c6f98def04a6)))))) (q (q (q (q (q (w 0x584273820d0852 0x16f4691420d89c2 0xf7e2cc886e862f 0xfee4508d5109e9) (w 0x1b8c32d86f118da 0xee462081030dd6 0x20440538dae897b 0x159c65c44c98fea)) (q (w 0x21c40c45258fce 0x14b6114822d0b0e 0x6dc29681a50a49 0x2f6438f45259016) (w 0x16f447a85f10726 0x17041dc881d1cce 0x32e2296c8110936 0x704296819d04f2))) (q (q (w 0x149440f85871032 0x1384407880b0eda 0x1496273824709ca 0x25a43788a331835) (w 0x319a296c6e70dc6 0x14b423a838d0726 0x55c3d445998772 0x10cc4bc81ed13b2)) (q (w 0xee427084e70b32 0x18b621985988c57 0x7b415689310c8d 0x18ac3fa882b113e) (w 0x834270826504f2 0x6746ac46338772 0x226c31fc1c10c73 0x18ae2c384e10c56)))) (q (q (q (w 0x120a323c4e50481 0xa0427386470a32 0x170431981a50c56 0xe4c632462b89ce) (w 0x10cc2968475071a 0x6744c282791192 0xee42c388c30382 0x18ce31f8c348a5b)) (q (w 0x1394315815713ad 0x55c674462b89c2 0x139427088a10a5a 0x14b627385c10c56) (w 0x16f42f884490e51 0x65c13c88910866 0x224c54d81c1033a 0x14b43f98889110a))) (q (q (w 0x139c2e0824709ca 0x1e62296c1a509c2 0xee40f689d902ae 0x218c3f788710c6e) (w 0x13940d2852d10c2 0x14b627385c109c2 0x126c2cc8be11a2d 0x1e243bd87750ef2)) (q (w 0x1394270852d0ede 0x149427385c1041a 0x6dc0f98d648a5b 0x161c3c181c10ae6) (w 0x146438041f38c82 0x18ae2a2813914de 0x35a43158e19032d 0x7cc13c82810c57))))) (q (q (q (q (w 0x18fe29684e709ca 0x8340d281b70509 0x6fc2c383e0850b 0x83427281cd02ae) (w 0x8a409c8191037f 0x91c142819504ca 0x14b4272863f03e6 0xba414885a2832b)) (q (w 0x1bc42b086b50e76 0x2a24364846f0df6 0x73621983b91c3e 0x2184123852b092a) (w 0x218c41c87d509ca 0x7ce270820d104a 0x21bc0f984fd0509 0x1fba0f9c4e70b82))) (q (q (w 0x7cc6fb82730ace 0x149429681950eea 0x7ce0e38518832b 0x45c2198c5d0f31) (w 0x9e44ef886f01ee 0x1dd41dc81b709f6 0x190443088631cca 0xa160ca84e509c2)) (q (w 0x149624a84fd13ad 0x325c18681a717e5 0x277c097822d0452 0x18b44ca452d8c82) (w 0x4bc4c88f431292 0x14b40d384e709c2 0x1c44c781170a4a 0x9e4114822113be)))) (q (q (q (w 0x1394273864104ca 0x8640cb426589c2 0x6dc13281bd1b2a 0x2afc68b426589ce) (w 0x45c2928a890852 0x190411689df01ee 0x149627284e109ce 0x139c24181c30a31)) (q (w 0x14940db8db7051a 0x1dec3bc87770772 0x139c0ca828504ca 0x65610684e509c2) (w 0x31ac2148e751a2d 0x1ddc3bc877b0f12 0x308c2a68db684cb 0xa362148d2f050b))) (q (q (w 0x2eb2142c2850c05 0x17642fa8db71706 0x1dcc32082851d76 0x2e742b285188a4b) (w 0x139c56585e30622 0x3dc62e87648a5b 0x14b22f1c2a30e36 0x71c3c1452d844e)) (q (w 0x18b61dc846f06b2 0x18ec16e85490a59 0x345c2f1862d092a 0x1dfc3bd86410a4a) (w 0x6f43bb87790772 0x13840ca877504ca 0x16fa16ec4e509ce 0x36a446b8a631ba2))))))) (q (q (q (q (q (q (w 0x26c03386f50646 0x2a24279846f006a 0x1dfc68b87871e8e 0x1ddc1dc877d0ed2) (w 0x197201ac77b093a 0x17fc5d686f10b76 0xa34142854d09e6 0x1d946db849d006a)) (q (w 0x99416e82c90586 0x1de43bb83b9037a 0x1384273877b0eea 0xd60ca820d09ca) (w 0xe6c132c9a70b29 0x39d40f98c7a850b 0x1cec34a428d89ce 0x3dc37885611b66))) (q (q (w 0x21ac54484f308de 0xb0c31d8087092a 0x334438d84ae8593 0xb242dd875f038e) (w 0x7e42b3819d09f6 0x1fbc43783b90866 0x19044308863157a 0x1c410684e509c2)) (q (w 0x5446d942c989ce 0x325a16ec1910ebe 0x139438d823307fa 0xb0c320863b09c2) (w 0x17cc0e2828a8647 0x26c205428b8a7a 0x14ec5ce831d068a 0x1bd436a88d70516)))) (q (q (q (w 0x69403884f30de2 0x10cc591428b89ce 0xb2427380710516 0x3aa428c81a5051a) (w 0x125419181fd044a 0x190416182dd0c76 0x6740d2828d0592 0x10cc635422589c2)) (q (w 0x250c395894d1292 0x57c1a5808e8517 0x2340fe808107aa 0x69c145812f0176) (w 0xb240e2807109ca 0x13840ce81a5051a 0x285c4b9408f89ce 0x7f40d383458022))) (q (q (w 0x23c16e82250646 0xa340d281c5041a 0x146410c8cbd033a 0xd40e384e7033a) (w 0x2b4381408f832a 0x1c4c2068e95016a 0x1a941ad83930db6 0xee414c84d10d4e)) (q (w 0x55c26c40ad83da 0x218c40887f5015a 0x13943ed8845110a 0x13842ac84e70b82) (w 0x3c1c490828a844b 0x1b0400889c305fe 0x139432080bb0182 0x2b205dc4e10392))))) (q (q (q (q (w 0x1b844e1871d0206 0x25cc4a786c51286 0x31ac50987aa8183 0xd2c07a842901c6) (w 0x2d45fa428b8206 0xd541c9840d1836 0x1bc436a86e308ea 0x1e4466d81011132)) (q (w 0xa2c40988070fa2 0x2ec0ce82250772 0x304046805d001e 0x6942ac81c902ae) (w 0x139c2e0819509c2 0x2d629584e5011e 0x23fc2148e751121 0xa4c353893309ee))) (q (q (w 0x1e740f683a10556 0x2d4414880f0ea6 0x139c112820d09ca 0x14ac0ca808f034a) (w 0x40c3c740b582ae 0x52405a8e870fce 0x2d60ab81a5011e 0x284c07a89650049)) (q (w 0x127477e84bd0852 0x2b43c740258772 0x1564012878d0f2a 0x11dc49e88988203) (w 0x13941dc810119b6 0x55c27084e70b82 0x3d421484f68203 0xa64353834b1266)))) (q (q (q (w 0x203c3a981ed0742 0x89405a81010fe6 0x30404680bb033a 0x6942ac81c902ae) (w 0x23c27385c1032a 0x1e6205ac52b09ca 0x2d4430880b004a 0x13940ab80c1011a)) (q (w 0x67411281c90ab2 0x13840d280bb0a56 0x139c04785c1032a 0x9607084e51536) (w 0x9205dc2431535 0x13940af80bb034e 0xf8463d89ee804b 0x139420980b50a32))) (q (q (w 0x139c04781a5041a 0x30607081a702ae 0x39d43fe89ef037d 0x8340ca81a5016a) (w 0x3840d38191011e 0xb205ac5870182 0x1e640f6849d13b2 0x2d4412880b0fde)) (q (w 0x941dc81a5041a 0x139c070808f0b82 0x161c056402d82ae 0x218c40887f509b2) (w 0x1fa205ac7db108a 0xa6414b81ed0556 0x40c71f86eb0cb6 0x161c12187a48183)))))) (q (q (q (q (q (w 0x67465c41018f32 0x40406086ef0382 0x2d401685c10772 0x13840d284e50a56) (w 0x23c2e08025041a 0x960ab84e701c2 0x2d0a016c5230431 0x92047cc350866)) (q (w 0x336c5a4402582be 0xc6a05ac80b1022 0x3062338f070c62 0x7b405382ab143d) (w 0x20a43bc88f90f3a 0x354c7c641018fe6 0xee477e87650f1e 0x196436e41018202))) (q (q (w 0x1b7c3cf84d90556 0x1c4080882b0fea 0x151455c84b28203 0x2daa0dfc0711a2e) (w 0x20443f387470742 0x1c40df81011016 0x3d1c7238e848203 0x71c54d42199aa6)) (q (w 0x86605382191efe 0x1fbc2c381c70ff9 0x30d210cc219044b 0x1c410c828b838e) (w 0x5240808035037e 0x9410684e509ce 0x3464431410189c2 0x4060d281008433)))) (q (q (q (w 0xa360ce85451901 0xa3216ec69709ed 0xa3610681a5004a 0x36dc3c182d50271) (w 0x6743c485670b0e 0xb43bc876b18d6 0x105c174432380e2 0x2c9c4018f350ffa)) (q (w 0x161c1dc8c6b1efe 0x1bc436a86fb0d6a 0x17e21aac3a109ee 0x1c43f98269014e) (w 0x1bd446b86f11ba2 0x37441d084f706aa 0x1254672426980e2 0x29c3b186d906ab))) (q (q (w 0x1d143a483b918d6 0xc8c13487530ec2 0x3744038802d0c82 0x7341aa81f884d3) (w 0x21bc40583b9014e 0x20943ba87ef0592 0x9a443087d51072 0x14ac0df828d1ba2)) (q (w 0x138401284e50c82 0x69427380710202 0x1a7c2644101841a 0x93c36f86dd0516) (w 0x1dec03887f51056 0x139408081bf039b 0x694270820d004a 0xe6c537410189ce))))) (q (q (q (q (w 0x9a60e3880e837f 0x3dfc47c8a9b1b5e 0x13dc37d869f014e 0x6543b983f88517) (w 0x1c420981cd0516 0x6fc214820d09ca 0x94273810108d6 0x33dc060410189c2)) (q (w 0x4020cac9d514de 0x13cc36f4101834a 0x203a0e6c6db1266 0x395425740b5816a) (w 0x73436f84f713ae 0x326c34e86db1266 0x1c468b8dd1016a 0x13f45f18c808517))) (q (q (w 0xe5424687231e2a 0x29bc67983f90a8a 0x1f4c01686410c62 0xa2c19080b4851b) (w 0x1c427281491a2e 0x94080815909c2 0xa3205ac20d09ce 0x195c41b428b9e0e)) (q (w 0x36cc15289d705d2 0xa366e881fd199a 0x25cc4a180a71e8d 0xa2435a828d0e3a) (w 0x5445ce853d0376 0x6f40e381970a32 0x374405a8035038a 0x5643e9828b1a2e)))) (q (q (q (w 0x83427284e1034e 0x139c0388025005a 0xd60a98101033a 0x227a05acab91901) (w 0x3c1c1fc410193ea 0x9c4133819682a3 0x69401a402d805a 0x18340ddc64302a7)) (q (w 0x1d60928074841b 0x177a092c1251e59 0x5846544271862a 0x4940aa428b932e) (w 0x2fa418c412582a6 0x494574816701be 0x8340e3819d034e 0x37e00e81530516))) (q (q (w 0x131a04cc0991e89 0x11d409485ef06b2 0x1cbc39a86e311ae 0xee429e8099140a) (w 0x3d1454d8e970b7a 0xd12145c2a51316 0x2d0a146cdd11996 0xa7462183670516)) (q (w 0x71c0d38125053e 0x1c41608153038a 0x65c507877e8517 0x67466188b51aee) (w 0xa2c170815d02ae 0x71c5874197854a 0x2a6a145c19d1b7e 0x16740f383b914d6))))))))) (q (q (q (q (q (q (q (q (w 0xcf4343429d8b3e 0x1c7c17381290be2 0xa7438b873b0d6a 0x16f44c5856f0ab6) (w 0x2af43ea8b431e8a 0x14f466441298b0e 0x2af409482c98e42 0x2d0c7a285bd0b0e)) (q (w 0x3d141648b428253 0x1e0c0b1808e8593 0x2d0c2de8da70be2 0x14442c6857085c3) (w 0x1cec173829d03aa 0xb84394871f0d6a 0xa765a185bd06f2 0x17bc0ea84370d0d))) (q (q (w 0x1ad446b82e70be2 0xa7450287390e6a 0x1ff43ef89ef0592 0x3d144c585bd0252) (w 0xa2c109852b1686 0x4a60cb81c700e2 0x1a6c2f7823d1001 0x5743c7428b91ae)) (q (w 0x262c61a8959056a 0x1bd401e8b431e8a 0x14f42c9839b0516 0x16ec2ef8311173a) (w 0x1bc1438233000a 0x332c03a81fd17d2 0x494146809b1e5a 0x54c0e3851900e2)))) (q (q (q (w 0x14ca01ec1c5034e 0x35f2037c9bb0b0e 0x4a401e8075833a 0x83406f8197038e) (w 0x3d8463d85dc807b 0x4960e3851901bf 0xf60d2820d007a 0x4a64db8a3b106d)) (q (w 0x23aa0cbca6f1685 0xa106cc9b12ba 0x25bc2f940038346 0x42c372428b8812) (w 0x3ca4464428d91a2 0x4a44db8804853b 0xb2653884088253 0x207a170c24f181d))) (q (q (w 0x1f9a173c893051a 0x207218cc7f3051a 0x14542da4095812a 0x16f414e43218c1e) (w 0xc6a191c5ef0be6 0x35a4226431b9ad2 0xd566b48976868b 0x279a1accd6914f5)) (q (w 0x35a422f435b9ad2 0xf566b488fc86cf 0x2cd21fecd691325 0x35a45d544179ad2) (w 0x11366b48a48886f 0x12ea22fcd6917a5 0x35a45d744679ad2 0x12366b48bd688d7))))) (q (q (q (q (w 0x341a259cd6916a1 0x35a468044bb9ad2 0x131e6b48cd8897b 0x3572264cd691b2d) (w 0x35a46b644d19ad2 0x67e6b4819e89f7 0x192a27ecd69135d 0x35a451c45239ad2)) (q (w 0x13166b484c48a4b 0x2e9a296cd6919e9 0x35a4752455b9ad2 0x159e6b4864e8ac3) (w 0x2b222b7cd691b71 0x35a4515458d9ad2 0x16fe6b486cc8b6b 0x3622efcd691ef1))) (q (q (w 0x35a424040d99ad2 0x178e6b48f8a8903 0x169a316cd691161 0x35a42e845a79ad2) (w 0x18fe6b48be28ba3 0x4b2323cd69172d 0x35a4492412d9ad2 0x193e6b4891a8c97)) (q (w 0xeaa15dcd690575 0x35a43f043ab9ad2 0xe5e6b483968caf 0x1752013cd69004d) (w 0x35a409c45d59ad2 0x19666b4897c8273 0x25fa0f5cd6903d5 0x35a4060465d9ad2)))) (q (q (q (w 0x6566b481948183 0xdcc073875d01d1 0x644133819e8cc7 0xc8619085b2833f) (w 0x199e17c82fb18b1 0x2832339c5871071 0x5bc3a546918a7a 0x3c2a34ac8390092)) (q (w 0x1ab442086d509c6 0x28471e8deb0216 0xab409c885a8d8b 0x71c40386c5054a) (w 0x1a544108673109e 0x1b16024874a8d2b 0x20e402481690e95 0x201a34ac6950ee2))) (q (q (w 0x1a1453f86c9838e 0x1b360598bef0dba 0x138c25ac4b51081 0x1a543ca86cd107a) (w 0x211441c8673109e 0x11ec08586c88d2b 0x2cc5f786d71346 0x137c26e883d1082)) (q (w 0x213c17c82f70d2a 0x5c4362447b8ce6 0x14941e089f28d2b 0x210441e80f70c2a) (w 0xad46f886cd1c7a 0x2e5442d88210ee2 0x1654630817b02ee 0x1d2c1d787d31c22)))))) (q (q (q (q (q (w 0xbcc34a87950092 0xad6339884f05f2 0x11ec3398b7f109d 0x1e5415a8845096a) (w 0x179c0b5882085e7 0x1ad438f89eb0ee2 0x16f433387170e76 0x6d435c8dde896b)) (q (w 0x208415685ea8ccf 0x215c38b865b0cce 0xc7c0f684b50b46 0x201c17982f905f6) (w 0x213c15a884516be 0x4e215ac47b0ce6 0x160a179c8eb054a 0x14f415284b303c2))) (q (q (w 0x15cc2c7813900be 0xad45e6885a83c3 0xad623d8673109e 0xbee17c82fb1431) (w 0x3daa15ac2b51071 0xf5c1cb8ddd0e02 0x213c28981c30e1e 0xad43da8b4b0ce6)) (q (w 0xe5e339884f0c1e 0x183c15a8b4b0f69 0x213a23dc673109e 0x216a25ac673063e) (w 0x11d424a849b13c6 0x1b5c08189a30f2a 0x215c2198407134a 0xbe417b82f50a82)))) (q (q (q (w 0x211442082430c1e 0x20f425a84e109ca 0x144c1cb880708f6 0xad43da8673109e) (w 0xad40dd87b485eb 0x57442241bb85ea 0x240c23a87950936 0x182430a885b1082)) (q (w 0x1c5432d86e90376 0xbdc0f682fb0e2e 0xbd4339884f05f2 0x2d7a0ddc2b50f6a) (w 0xad43da82f502a6 0x19cc42781bb100e 0xad623085f28377 0xbde38f82f589ee))) (q (q (w 0x20e217cc6d508b5 0x6ee0dd884b0b12 0x190a15fc607057d 0x2e4425d42fb8c22) (w 0xe5e18884dd096e 0x20e40d285891095 0x190a0ddc1bb0fd6 0x294c522447b8a06)) (q (w 0x172c2268515096b 0xb7a339c6071356 0xaac79d445988b2 0x1b162818a6e8d2b) (w 0x1b26450820b1055 0xc7a366c18f063d 0xcac57f46e180ee 0x1b963078b450a26))))) (q (q (q (q (w 0x359410089831c25 0x71c5a286e50382 0x183c370831f0a06 0x69c46e81b90a26) (w 0x104468e4201834a 0x2aa42fa8a848823 0x183c20885af07aa 0x104636682010a26)) (q (w 0x16be1008aa918f1 0x347419683d10021 0x223c18785af07aa 0x144c307837d1a5a) (w 0xec366820105fa 0xc54696403b9336 0xee289860f0076 0x804285807718f1))) (q (q (w 0x183c529890b0622 0xc3e307847b0a26 0xf5468e80770a15 0xe241c284110b5e) (w 0x1b3410082fd0636 0x131a01dc30f0076 0xc3c10082fd0686 0xb04702403b8076)) (q (w 0xbf62f085228403 0x13a2187c5670b25 0x2c840a6432d80ee 0x16441618ddc8687) (w 0x15cc2e1813919e6 0xf462ed831a8713 0x25221eac3c10635 0x26c206ac0d5019e)))) (q (q (q (w 0x104633385891e66 0x15dc0f389830b19 0x137428185f704fa 0x16c0508a4b130e) (w 0x1fbc3cc860f063e 0x3c9c4d8880b0eea 0x104441d81c70752 0x59c00e801f0cce)) (q (w 0x16e0b9817902f6 0xc6a0bdca650299 0x18042a78ae50796 0x173c11480d316f6) (w 0x11ee0dc8ae08823 0x15de2898bad1571 0xab415882b300c5 0xba4073823b1126))) (q (q (w 0x1ad4338869f0ce6 0x29c27b86fb033a 0x2ef43bc88f9086a 0xe6c2818385110a) (w 0x664681858f0fe6 0x6b413e85511052 0x21cc44388430fb2 0x2d1401f406380ee)) (q (w 0xa040c58641038e 0xfe140819908f6 0xfc689828108f5 0x6b62818d02807f) (w 0x275413e830d08d1 0x42c0bd427d912e 0x15546638ae0870b 0x1dc01f81ad036e))))))) (q (q (q (q (q (q (w 0x172c69d89c7089a 0xfc03b864114a2 0x190425a447b835a 0xd1c65644b580ee) (w 0x173431084690ada 0x1cc454e80770b76 0x10a424d8c2f0de6 0x18c01f81ad036e)) (q (w 0xfc4238442807f 0xfe0d6847b036e 0x6dc01f885d0885 0x2aba01fcab708f6) (w 0x18e0dd8499092e 0x6f45f982011bb9 0xd1e3eb8a128403 0x272c10982a911dd))) (q (q (w 0x24cc6ee824d0526 0x1c542a886b50cb6 0x16ec3ad85a10e2e 0x7b4300860302be) (w 0x71c0e088170ac2 0x228c3ee88b71176 0x54c1dc882f0f02 0x16240dd84e700e2)) (q (w 0x10d421884330852 0x139c03885870856 0x2c4a154c1531efa 0x2c52218c5d50ba6) (w 0x1cdc0af893302ae 0x174c40a82ad1a52 0xcac2d844438b76 0x399c0d382430886)))) (q (q (q (w 0x13943208513038e 0x10cc3c3885909c2 0x2d0c2738071086a 0x1c421988bb106a) (w 0x110e2c482a909ce 0x3a645018be11031 0xbbc2c389ab1e8a 0x110c4c5842909ca)) (q (w 0x90a23dc8530552 0x14b224bc4e50036 0x11ec24b87811732 0xaa42c48443007e) (w 0x1c42728429086a 0x125c78f42a989ce 0x110e2708c3509c2 0x23a23dc5bb0b61))) (q (q (w 0x144c78f449789c2 0x13840af8d168aab 0x241c522458d89ce 0xd2c1e5807301ea) (w 0xd1c0e4894d1886 0x69c319819d0862 0x163468b84291e3e 0x138424b864109ca)) (q (w 0x125c2aa84e700e2 0x1c427082a90886 0x54c78f407389ce 0x13841548073068f) (w 0xaa60a98f6c80e7 0xab440581170a45 0x276c43882a50a66 0xaa44d588710c6e))))) (q (q (q (q (w 0x16ec12382811bee 0x209427285fd0c06 0x3db2140c4e110c6 0x139401f8dbf0a8a) (w 0xd2e43782811732 0x21bc10c8f6d1bed 0x1c427088630866 0x382a1e5c15309ce)) (q (w 0x202c0f68c99055a 0x1fbc4388853038e 0x110e0a984e700e2 0xaa42218e4b0cb9) (w 0xd2c1e586010b76 0x218c219886f0502 0x10a40398219104a 0x1ce273807109c2))) (q (q (w 0x1394430815312c1 0x162405d888a8503 0x22443bc82811732 0x21844428433086a) (w 0x1384273807100e6 0x16e2039c42909ca 0x2e4c48684850326 0x2cfa0c9c6410a26)) (q (w 0xf0c43d42818bbe 0xd2e26e8dd88553 0x3caa1e1c4331dd9 0x27b460943cb89ca) (w 0x163c505853d1566 0x1f32221c4dd09ca 0x110c2b685730dee 0x1ec43c587c719fa)))) (q (q (q (w 0x138c2e0843309ca 0x6943a244438696 0x1ac024875b092f 0x13dc2c385890886) (w 0x17041e5834b0866 0x29f424b444389c6 0x3e42c4838f0eb6 0x354c1d087470e82)) (q (w 0xf2c2198443092f 0xd2c27284e30b82 0x24cc0218e1e8797 0x744128ddb11e6) (w 0x2cc05880ab0fde 0x219427185c10136 0x202c2388e850faa 0x6ec2728cb10f32))) (q (q (w 0x110e63088528087 0x18ec2cd82a50529 0x2d3400085bb077e 0x1b1c221852b064e) (w 0xc1c34587050da2 0x387c24a84a70d7e 0x25a43788409162a 0x1a0433e86a311ae)) (q (w 0x10c0a6896d0cfe 0x19041cd83a3074a 0x202c2388e8510ca 0x1d3c2728cb10f32) (w 0xd2c1e5886f0866 0x60dd84e30b82 0x744128ddb11e5 0x24cc04d80b30fde)))))) (q (q (q (q (q (w 0x10cc00084f711c2 0x3a144058cb110de 0x138c2e084710796 0x2092000c34b09ca) (w 0x4ac00e81e70d2a 0x29fc555809b0fde 0x3b4a021c6850cb6 0x13dc27a84290c0a)) (q (w 0x2a845e785c4860f 0x18941f685bb042e 0x1afc1fd8719055e 0x10a421584ed0c0a) (w 0xe8c3ea88650bd2 0xc9e0dd874f074a 0x12543028c3b08d5 0xc9c65984f310e2))) (q (q (w 0x1e6432083070736 0x10c37d87391076 0x3a1440587991962 0x139427185c108e2) (w 0x10e000834b09ba 0x3acc2568f41145d 0x9e435c8ddc860f 0x3a247a28f271cea)) (q (w 0xe8e271862a864f 0xe8c6f281c1116d 0xe8e7448e4b077a 0xe8c214849709ed) (w 0x138c2e085870b12 0x10c000834b09ca 0x10c2728495060e 0x394c3ac43a38696)))) (q (q (q (w 0x3c921d2ce891c96 0xfec626856d15ce 0x354c1d08747074a 0x13cc27a84290736) (w 0xd2c26e87390746 0x31ba1d1c0430002 0x79c555809b0256 0x1d5c1f680f914fe)) (q (w 0x35443a387410e86 0xf2e0dd8d530742 0x17041e5830709e9 0x41a584e509c6) (w 0xc1e1d186850086 0x10c2388f411c2d 0x1d0c3ab8bf48797 0x12405880ab0096))) (q (q (w 0x2ae77081bb14fe 0x194c07e81ef0531 0x1d047bd8045008e 0x2ac3d887ad0f82) (w 0x12541de83cb0956 0x170427b84f50852 0x41a584e509c6 0xe8c32d86850086)) (q (w 0x30ea022c1bb060e 0x1d34232846b06aa 0x1141cd83a1074a 0x41a58641060e) (w 0x79c34a40458086 0x31bc00e812b0e92 0x3e453f8aab0136 0x11e3a387410e7e))))) (q (q (q (q (w 0x2ae5378cf7118d 0x26f467e8cdd032a 0x137427184e5136a 0x11c02180491362) (w 0x11437d86850cb6 0x139427185c10002 0x139426e817f0003 0x11621a84f68087)) (q (w 0x20ba023c4ad07b9 0x99400f8a6f14ce 0x1bc4659839b0b12 0x2c627185c10cfa) (w 0x13943208e6f0f99 0x1624537881681fb 0x1bc465980fd0162 0x273a058c39b0cfa))) (q (q (w 0x1ec452d858914de 0x15b45ed41958b82 0x32cc3798731189a 0x65478080fd095a) (w 0x138c2e084e50162 0x29bc3d140b18736 0x2c61cd80b10b12 0x29bc07ec5890f01)) (q (w 0x2c61cd80b1032b 0x10fc00e8a2d0edd 0x1d943b380f914fe 0x7be27184e50eda) (w 0x1bdc3d9801f0f99 0x33cc123856d15ea 0x3c046cd87b707f2 0x13dc37d86850d6a)))) (q (q (q (w 0xfe430b87e684cb 0x23842c489cf034a 0x13943d888091baa 0x1bec34f84e30b82) (w 0x28fa183c0b109ee 0x273c1fc81a5048e 0x1e5c05188e10b12 0x7bc18382651c2e)) (q (w 0x138c2e084e508e2 0x1bec32d869f0d0a 0x101a058c0b109ee 0xe3427741ef98be) (w 0x71c4294265950e 0xaa40b58072860f 0x21ec0568f0f0b32 0x13ac3fd87dd09ce))) (q (q (w 0x126c18388170b0e 0x1904429807f1e4e 0x2b60dd888b0a2e 0x126c0568f9d0f89) (w 0xc1c40b807f1e4e 0x222c28b864110a6 0x162c59c892e815b 0x1c221a5c8bf14f2)) (q (w 0xdbc01881d90ca2 0x5043138069002e 0x1cc40a68b3b08f2 0x1abc33e86e30cee) (w 0x5e0dd84a30d5a 0x303a034c8e71c3d 0xd0a1d1c24f0142 0x250434a4343848e)))))))) (q (q (q (q (q (q (w 0x44457a43a594fe 0x126c49b8bb88223 0xf2e1278af4877b 0x30bc10b833900c5) (w 0x1bc42f885f309e6 0x2a54340867d11ae 0x108210bc14d11c2 0x6ec21643dd817e)) (q (w 0x10ae0dd865287f7 0x1afa216c1bb0d75 0x6ec34644438376 0x129e0dd86c2892f) (w 0x1922255c1bb0c89 0x6ec62844ed8376 0x11b60dd846c89df 0x2cb229fc1bb0a7d))) (q (q (w 0x6ec70045558376 0x16360dd8e028b17 0x6221f6c1bb07d9 0x6ec1f541898376) (w 0x7460dd81d087d7 0x3dea223c1bb088d 0x6ec69e45918376 0xe7e0dd839e8b43)) (q (w 0x2720f8c1bb03e1 0x6ec26b409d8376 0xb8e0dd82e289af 0x19320ddc1bb0cc5) (w 0x182c42a45af8956 0x171600e8bfc8b63 0xf5a2e6c01d1809 0x6f42e0407780ee)))) (q (q (q (w 0x98e09d826287af 0x74a2eac1491af1 0x181c4d941d389c2 0x17d630389e28bc3) (w 0x2c922a0c60f0a81 0x184c03c46058c1a 0x184e304892080f3 0x27f21cbc5b1072d)) (q (w 0x21fc06c4617803a 0x169e2d885a681b3 0x19622d8c60d1a99 0x63c317400b8016) (w 0x876320821c8c57 0x1fa2fbc5f70a29 0x1b7c43a407f8c12 0x1d603a88528c5f))) (q (q (w 0x2aaa0e6c4030399 0x276a322c0b312d6 0x179c4604649895a 0x230c3fe88311032) (w 0xba411d87e88ca3 0x103436e86b50d3e 0x83e1078a008ca7 0x1966441806b1005)) (q (w 0x1964331c1a51e4d 0x1f34271887109ee 0x10a426e88a109ca 0xa1433a8789064e) (w 0x13943e684e31106 0x14ac26e88a110e2 0x19645ba42859e4e 0xa1414e88a110e2))))) (q (q (q (q (w 0x13943e6866309ba 0x14f44fb428589c6 0xc9e2558496853b 0x237c13388cf15c9) (w 0x71c40f4659949a 0x2c2a339c28f1e8a 0x1514055467784a2 0x273c2c48cb08157)) (q (w 0x1a3631a8c850d17 0x3a8234ac4b71425 0x74413468d8d1a 0x102c00a809c8d77) (w 0x1a0c36d80e900c2 0x28456a869d0cde 0x4c24c83ea80c3 0x39c27984f70676))) (q (q (w 0x1a74337893301d2 0x28411d8a95005e 0x4c08481ba813b 0x3a40a684f309ee) (w 0x28433786831266 0x4c34e823c8027 0x8a009c4450142 0x1dd2011c33b00aa)) (q (w 0x2a0a02ac86f04aa 0xee45fb423d8a26 0xe6428685131d2a 0x183c79643eb8166) (w 0x55235fc011168a 0x2cc3b987b7004a 0x28c2012c09b014e 0x252445488430c2a)))) (q (q (q (w 0x2144783813910b2 0xa4c2c380f7054a 0x1a6435187110532 0x2c52361c9c303da) (w 0x214478386131266 0x161c3538157129a 0x1dcc14c816302be 0x2cc05380f70f6e)) (q (w 0x1b04361823f004a 0x444e181ed05fe 0x21642de8620804b 0x125426083fd1292) (w 0x1c7426e84910182 0x3dc08580f91086 0x1a6435187310532 0x15ac059856d047e))) (q (q (w 0x190401a8f2d0df2 0xc0418486c1004a 0x7b400882ff061a 0x100c4a789730d7e) (w 0x23a42f64025846a 0x2f5404d8429047e 0x282414c40359332 0x15b424d810b0c42)) (q (w 0x15ac4a1894d0df2 0x190427184df09ce 0x21644a485bd006a 0x3cb429e8f070c26) (w 0x7b401285c11cf2 0x444a782ff0d82 0xa5c49f89a8804b 0x940d287ec806b)))))) (q (q (q (q (w 0x69435f40258022 0xdfc1fa8025804a 0x4dc26081328603 0xc2634f8732826f) (w 0xc74205837f8dba 0x2dfc28c83f58706 0x31fc377456b814e 0x16f47a246999b5e)) (q (w 0x1a644ab871f0be2 0x175a34cc99f04aa 0x16f43778c35008e 0x26d47a2800702ce) (w 0x267c12a86990142 0x15ae00e856b00e2 0xc02005c0cf0015 0x7044da400f801e))) (q (q (w 0x175e2b989b4819f 0x1fc09c85c31d59 0x1a663d989b1136a 0xa943d884950a0d) (w 0x7841c48a1317b6 0x26d42eb813905e6 0x24b471887b71362 0x35921c4c32d0c82)) (q (w 0x26c44da83890b86 0x1a643d78641125a 0xe242eb84fa8713 0x138c320892d010a) (w 0x3e8a1c4c4e709be 0x10dc55f450789ce 0x35ac3d946998c62 0x33443c588b902d6)))) (q (q (q (w 0x1a643e589ed19fe 0x91c11681c70f62 0x1efc68487bd0f6e 0xcb43d783890f9a) (w 0x1afe27384df09c6 0x1ecc1d081750e81 0x1ad449988eb09ea 0x2e0439c87371172)) (q (w 0x3502360c7cb1a52 0x1b0e15282f1038e 0x1b063e689ed0d81 0x1b0c36089bd0fe1) (w 0x330428386bf0f5e 0x26c44da80cf033a 0x1efc1c48d090f9a 0xcb43db87bd0f72))) (q (q (w 0xe2626f84e709c6 0x3c1c2a286b70fe1 0x139c271832d0a0f 0x111a35bc61d09be) (w 0x13cc1db836b066e 0x143c5628cf109ea 0x1a9c34186e91266 0x42c3f781ed0532)) (q (w 0x68c6b1444790ca 0x1fc42a884471b0e 0x18d408586611076 0x214c0e081c9038e) (w 0x138c19684030d6e 0x17a41c484df09ce 0x4478c3a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8228234247457905778832),(1,1035949972367810657),(2,2056429),(3,14429937823),(5,8671010166568364794003),(7,13087359110),(9,2454419179369517882660587839938585),(11,6510962999821899348599552132489242),(13,1121525515335147634),(14,1581239),(15,16980582593),(16,571996610391470020608471343159),(17,1188994835135143942),(18,1040433778302992518),(19,619045283207979944098961768562),(22,9187518997881440100524),(26,34760011924705550203838490),(28,75566497802060897743159500),(29,1058472921126355058),(30,8523359635189951357043),(31,1121518917392867442),(33,1004423125910388880),(34,1585320400987488281),(35,37783396492990288788676637),(39,123709487775768),(42,1116976275706552375),(45,136904970084545),(47,16980467913),(48,122516275364204734410660073199990443573273),(49,2515308503280075556285756197109812),(52,1292599620019126359),(53,13023797680640209903647),(54,2028471242300489109506482273075206),(55,1135035759427330109),(56,14362787926),(57,1004408282235002969),(58,15704948908),(59,1017936123883069554),(60,8338910223695779127410),(61,76170849999863175491092535),(63,139103993348314),(65,113643639274792353150722073),(66,1139547606466412574),(67,139104597401788),(68,238054401105946),(71,1117021365481447511),(74,856729468851422489244722987090),(76,1135035759427559515),(78,16617317566374688207582504735411003417),(85,76171514154725019084783731),(86,569519823729318576528397443151),(88,5050872178762338730506949111775311),(90,75264192600711141422186648),(91,128658296782878),(92,118477903405421912725274630),(93,1040454124100288602),(96,8523404687681718485192),(99,824242854582894678),(100,8523395679932774555783),(101,9261387039519393898649),(102,873798943695364234),(103,11611127838),(104,8191327264458348617875),(105,136904768463029),(106,9298127374490807648380),(108,9187514500331140153544),(109,30409132992828971659703177040223264794),(110,8043600154838469697559),(111,9298280536465590632563),(113,14832836802),(114,11437274089915626496022),(117,1013416022721683479),(119,3579082731498452017181),(120,136355214311597),(121,16979959863),(126,126454038388760),(127,569519521498012310903213572211),(128,9298276029017134923869),(135,8634085138928023609435),(136,34759015656393339046174742),(138,999886538987978891),(141,37783396443450693088903193),(142,986406528176349318),(143,842259452384034894),(144,139103322169458),(146,9298280536464785105011),(148,1135012671697158205),(149,1121496924475826326),(150,69823546725023105737212018),(151,8265145765399077544083),(152,9335052420824926757018),(153,75566055066678583721443484),(154,6369280797389296321104462620360763),(155,76473782462581676963217566),(156,16980467900),(159,581898013867880926772034002967),(162,1135043453391888462),(165,1013416029231218712),(167,8486511197882950475807),(168,1121523315171066008),(169,127008559587443),(189,270248415315836950),(193,8228112634874803667008),(196,14351814606019314769930),(199,16980386015),(201,41376988307058068531616606807097933938),(202,1121510666625736728),(203,128658364301432),(205,9150296712869919252510),(207,1121499123834855559),(208,8302039234853792448591),(214,136904298979497),(216,12654984380961251581974),(218,136904701386936),(221,3122240456195116118808366857724225041658363910),(223,16711999569),(230,8701708382996231959396763923308599),(232,3568508561317665567577431767834423411974782986),(233,1013432524591038578),(239,1441253593973268539),(240,76473228934124586282786871),(242,9335174020214560358581),(245,9335174026811563065458),(247,856757873700763987041237721114),(248,143617366974359995321851920390),(249,15235244147),(250,136904701567090),(252,5111781304270628294481474390442040),(253,100617462112370),(255,4381495708741934918596408827347078),(256,75565021904880422557532294),(257,15705358442),(258,37056023646223041410304920798164672537),(259,100617327632498),(260,37783396492986988307562525),(261,139102583791803),(262,36574249087246450819530807),(263,9298212961577774424220),(264,36574249204354882658844697),(266,97024930938033243708383254),(267,164715609117155299606559870837244756705302),(268,1008923974476439630),(269,14020966716625669070901),(270,856730375250625764442864574490),(273,138555177124071),(274,12550848566),(280,1117016414861123641),(283,981886983951990811),(286,623997346814201106350957019250),(288,1058468522609770664),(289,1058472920992137396),(292,1012665177679264895597375979554),(293,123617129618052973334986786),(294,1441187618577784849),(297,136904701386933),(299,1441187618846318617),(305,981886975428763675),(306,871614364352427296577523671066),(308,129207246733370),(309,9150449851754554531870),(310,75566497811066994398191647),(311,1058452577342365849),(312,1135043461982560371),(314,106115490029721),(317,66497856869814173953056908),(318,9187487472684585263256),(320,58639802157844183668277362),(322,138553432170620),(323,1116998273120780440),(324,15939103901042480971832),(325,36573843362474465589395478),(326,3357676757270472679446),(333,1099002568859426930),(334,1049405239469727769),(339,8043618185727237677083),(340,8486511197880870289497),(346,1693419986251030584),(347,623997044066219332790608076914),(349,106115557187752),(350,309521583664748076134960439321),(351,16980385906),(355,5132068675007412683628227620937880),(356,3579064714901121007638),(359,34760233285631685872205855),(360,36574249231378683204689949),(365,9298276034515633184920),(366,170980568399952),(367,940931153109909574209830920251),(368,37783174906860529969733654),(369,517249969361716922252418954640481151582236),(371,623987673119747942697870286870),(373,1917111),(375,16712024297),(377,11807055747080574738487),(378,13873536877025380991032),(379,15201702450332468707384),(380,12655403249813537955865),(381,14899961970),(382,68613440120125278458691698),(384,9799024774),(385,1139531113858744375),(386,70730462486697256642904178),(387,1884347),(388,1950125164943826969),(391,129756600746129),(393,41875712459459914017266282041876889655),(395,37783396492984790827851801),(396,539798078894022058797917528086),(397,116561924391106),(399,15772401778),(400,1099004767009914994),(401,7626810007714493832351594782195768),(403,247613398103517339262421909510),(405,581901642158441222295295934578),(406,1008928926708514930),(407,117661167575174),(408,126457260597382),(409,1139527816330846322),(417,6825588074235742601238),(418,977399330331181209),(419,1008928922748739680),(420,1135044009322422387),(421,4584366846802286467535990459908150),(423,309520072913274905323253260317),(424,12618117929805699014681),(425,1121523315909173362),(426,1139532216458084546),(427,1917097),(428,127006613602450),(429,123709286916290),(431,12175328513094859710474),(434,121510666264714),(435,1121520016837673154),(440,16711999661),(443,8633945507542929629215),(446,9224435015574619898065),(447,1544801198480482329),(449,571996609764109550677863374870),(450,409860555399225366),(452,14967037982),(458,9187518997882446651507),(459,1139539913442287817),(463,123323420671525002857349199),(465,37783174906860529969782809),(466,2398342469450127876118),(468,623978001565770236149292228686),(469,75264118786712700204892274),(470,7896075761092322623542),(478,37782510941179012280967224),(479,12470512453668838203410),(481,9150233632238566301727),(483,120410819158130),(485,11806208973589176360985),(486,15436283928),(488,9187582042779671871669),(489,120410684416114),(490,8080642294216836841666),(491,14362714198),(492,963886882650996851),(493,9298276029012705771609),(494,8191327264458147045523),(495,623996738956549883844738269240),(496,4746623647146921537925904060579895),(500,252231817783099414),(501,4766938253766190357722830500978719),(502,309515236545769524621889232925),(506,571996606923162343989133385750),(508,9187518997882044088472),(509,14942407690241203429452),(510,9298280536465255104627),(514,436943330768375441550184389349291197915186),(519,9150449853955188408377),(520,5050872178461140509467297585733746),(521,14564114486),(522,129208120000658),(523,76473745632143924931395778),(525,842273745968218226),(526,76473782453564032280920245),(527,792356586808465621361402019936),(531,16980303986),(533,1841990940500246534),(534,1787984033285242952),(536,9150643533480057020530),(539,1121515618656944322),(543,963870386419859479),(545,1824012830304206920),(547,616561545111491575228784148571),(548,1950121864529903671),(550,1139539912905294018),(551,127003793997848),(556,63145470000320874737957369572219166779),(557,15201053931985456078873),(559,9335110974767915237570),(560,860241),(563,995415927595483293),(565,1121515617918664857),(566,7626493056676983223126425174900808),(567,3579082731499056414794),(573,1126024163602899058),(576,73752629421246646180028530),(577,136904701657302),(580,127004196651038),(581,8670992131822111735862),(582,9187537022178238865602),(585,5071152112486502116943268841971734),(587,1747451636638908488),(591,1013431976714698841),(595,1837523629186318408),(597,1751918947952836614),(599,1053962170041901149),(601,1139532215182966941),(602,9003029044096224927858),(605,8302034753247350784194),(606,9187460452737296728210),(607,75264155229776005848113212),(609,139103657795805),(610,1013431425616593053),(611,127558450053314),(612,842273747646120104),(614,710612342524821478048868286486),(616,6789226072426199376019),(618,309521584070553912365539541018),(619,14315123814493904920648),(620,8265123215508995792923),(630,1769933346462318598),(631,15089702383366206349318),(632,1013393482733314071),(636,9335174018013792149618),(637,16644931767),(638,1139527267917562050),(639,16644497528),(640,436897548205678614),(642,1917123),(643,1135044010798678131),(648,194620672491619),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(657,846779545558401138),(658,1013431426891710658),(659,9150566931048664883227),(660,139102919172151),(662,15772057768),(665,1134992873239355453),(668,193520556802127),(671,299613227610234533879222730786),(672,1121525514999603314),(673,1621353597059530792),(677,86447346691911527884062751),(681,8302016704205768220703),(682,4021867635813772754988),(683,9224362949182877229083),(685,1121530463406317793),(687,94905288935630121780789279),(688,136901614207129),(691,116562259886225),(693,38884604663038806070625242565396848665),(695,9335151500016058122428),(696,1639370194860736556),(699,75264303285687431120363634),(701,122058072596577),(704,1121512869408030893),(705,4464634540573453680695),(709,14942425704640249831496),(710,15053106169082507141192),(712,15052993577442018517068),(715,129757876076745),(716,309519770017741720812610314319),(720,2877845207782699122694),(722,1139539911764361404),(723,9335065931624144855244),(724,14362796118),(725,986394981693612166),(726,10551947467966604615705),(727,517282369375206677371253632727808938688518),(728,9335151504415446753448),(729,1126034061355532402),(730,9335110970919355957363),(731,16712040682),(732,1126024165750882418),(735,1121515068632694968),(736,14362820694),(737,139103993389225),(738,869298643206905910),(739,74962071767705884943982685),(740,12618117929806302994457),(741,139104933027954),(742,869298644482064438),(743,136905640812658),(744,842273747176202390),(745,139104664068210),(746,981886983817388059),(747,139104127008798),(750,1135044009792184435),(751,103916399558813),(752,1139531664957284466),(753,9335174026810556432462),(754,1135041810433212531),(755,11806479223652350386231),(757,1414193508939948087),(762,1139531664151781490),(763,15436898512),(764,1022573837773095336522956595222),(765,15436636239),(770,1139544860908806301),(771,16980598898),(775,16846250098),(776,16846119026),(777,139103993348298),(779,106113408614416),(781,9298289545313575714931),(783,103670001262959567227592760),(788,74960485185550224135405628),(789,76473598035676636458385602),(790,136902151200936),(791,6937138747480824195424324179132471),(792,16711999693),(793,127008626868320),(794,15436562490),(795,1135026959375114318),(796,1040454671305900128),(799,1044956624149086402),(802,3210102802481504575514),(803,76171514154723368744009843),(804,37783211944467164335374365),(805,8671010165468115255410),(806,7870515857365382719099762832277538),(807,1139539913911894204),(808,792357796619918106011788296298),(809,3894673280372582757749171467730966),(810,15089887040847405711394),(811,9187523495984113295513),(812,75567051186365409569185906),(813,3547451),(814,15637840044),(815,3285257),(816,436899747497369626),(817,16912932988),(819,136904970133697),(820,986394433817034909),(821,1917031),(823,3514649),(824,3547417),(825,16912965756),(826,436896997912600601),(827,7626953570371634206016490975977494),(828,3514653),(829,3547421),(830,3383583),(833,3514655),(834,3547423),(835,31738066224962816346259490),(836,32947139636544433371283490),(837,1035930179481075739),(838,69520319015321884592406576),(839,963220717485135060304172531784),(840,70424541223559463946354717),(841,1396182409300860978),(842,1139539913442287797),(843,2892087),(844,1121530463137751234),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,3394610782212651966495),(853,16644907207),(858,3547457),(860,136904970133677),(861,1499200),(862,846825948315481241548315213846),(866,136904701649119),(868,8265105218154795892800),(869,3187019),(871,3187027),(874,3383639),(876,34760196396652087829258262),(877,3514711),(880,15772344434),(881,3383643),(884,3514715),(887,15704997946),(891,4612172460518827057181),(892,711649014735487006),(899,58334913813285427541655574),(902,1053966020815699996),(903,14899699826),(904,3416435),(913,1135037413930401964),(914,287236849089221411937397956634),(920,3416445),(921,1396182410777255961),(925,3383667),(936,15033884768),(973,12618009843414642122777),(976,810742502202245148),(979,12886433856),(1001,15503794321),(1016,9298280537013198717100),(1030,309519770017737215012013072406),(1041,126035128862779262621941786),(1043,12886401088),(1046,8633941003390794833979),(1049,16980361330),(1060,37783396492987538466070557),(1065,1917158),(1075,6899906522572792053874),(1078,15570853990),(1083,1666451723256750181),(1084,9187514500331140169928),(1102,170978017951770),(1106,3579078226246335963158),(1108,916113412467674390415538610231),(1109,29319698108435135673352214),(1110,1414199008578461725),(1116,9150296712870456139806),(1123,9298280537014675341427),(1126,37782289463144991978414102),(1127,116010826260627),(1128,1288079525166702614),(1129,86447346669393529881427990),(1131,3449209),(1133,8264979067335235330075),(1134,1058473471284658290),(1135,9224493548622994382962),(1136,3579064711049407315990),(1137,1139540463198052466),(1138,4464634536726706651192),(1141,1441218405574606903),(1142,2892091),(1144,137454793089219),(1147,10551947485560669921311),(1148,8043645190834743615543),(1149,129203219939358),(1152,76473782579684614801621107),(1153,11585118278274758623261),(1154,1121530462734844057),(1156,66498779238556251163148428),(1160,139105000128685),(1161,2629947),(1162,176475643273266),(1163,562985691509096498),(1164,8154325639884241059904),(1166,1121523864993988761),(1167,136902151053427),(1169,12953493683),(1171,209463475404880),(1173,1139513522008596634),(1177,3514721),(1178,2892097),(1180,100617394946126),(1184,2580767),(1187,29319845686888028321480733),(1188,1134987379708313724),(1190,1008886590141939808),(1192,6862904954082770862138),(1194,3579082729848245289008),(1195,3383607),(1196,4464634540572849659926),(1197,4464634531777360658488),(1199,176475374805014),(1200,126458467663951),(1201,284752808613717738307371589654),(1203,9335178522162168692904),(1204,3449175),(1208,139105067139265),(1209,819735405792378934),(1212,9150593984536427307062),(1216,9150593972441799458873),(1220,16980361403),(1221,15705047104),(1222,1139540462795399282),(1223,1004406083547447435),(1228,122060220686486),(1230,69823657419017042332819571),(1231,16980361435),(1232,8302030243596516425758),(1233,3416411),(1235,1135044010932404326),(1236,12765664863547799822362),(1238,12987070844371909402653),(1240,15436333086),(1242,15704768542),(1243,1135009371148263485),(1244,6937198168602709920719459677266008),(1245,9298212941231439749181),(1246,136904835317790),(1247,16644882552),(1248,15436791894),(1249,80273610948686),(1250,5071181823954803706365797377605747),(1251,137455329632370),(1252,9150621011629736468569),(1254,136355281420456),(1256,64987511238522682488291475),(1257,842274297670262931),(1258,1777865),(1259,1135030266030686301),(1260,37782326473739374294351901),(1261,4612208486566060326968),(1262,15704719384),(1263,1126002723596443802),(1265,9335178522162302787698),(1266,138554170048684),(1269,13872496542762679066649),(1270,9298275992726473170974),(1271,9150639008432972570679),(1272,55917431253058330896359446),(1275,544992735355396121),(1276,1116976274834137143),(1277,708177872841491411419981119575),(1279,86445059002895919177457742),(1282,14020088512500852293692),(1285,129757406134416),(1287,554661820739554943554306932761),(1289,139103993299125),(1290,7084369466306188484638),(1293,6369280797389296321101713841291323),(1294,37782510941179011878084630),(1296,1139548160517701813),(1298,11585073225236054728730),(1299,13651694059681800183858),(1300,12282396844),(1307,1116998270905163831),(1312,13872496542762007986201),(1313,684627416971264024),(1315,9039449585005080797240),(1317,4611951758295274070038),(1318,1121515066753458290),(1319,1139544861244612796),(1322,238048025960470),(1324,1589839392301080632),(1325,1288077324264357913),(1326,8043748796172604792967),(1327,1121520564580032626),(1328,1135041810500395123),(1335,16711999696),(1337,3579064714900986707990),(1338,15201053931985523187737),(1339,1810637),(1344,3579060201952221806617),(1345,76171551124775457600716914),(1347,12765709902292852490266),(1348,3579082731499056414746),(1349,1139539913509396685),(1350,9224430507025579278504),(1351,14698143858),(1352,1396214294534086678),(1353,3209985700644520189978),(1354,2066283061724846440470),(1355,1585333595798102089),(1356,9335178537555935469683),(1357,15705260122),(1359,4612122915974116999197),(1360,1121530462130856089),(1362,8486502191785355919560),(1363,1121523865061089449),(1365,1288077325875011610),(1366,9298140883638609731611),(1368,9298212941231439978587),(1369,1139547059865100403),(1370,3579082729847909736474),(1372,136904701575337),(1373,9224493557419087405170),(1374,1116998272918601785),(1375,136905574113496),(1377,1135044561695432818),(1378,12765561280205473407007),(1379,1117021360649674841),(1383,15772262545),(1384,8486340029207381065789),(1386,11437373169657520209951),(1388,873801142584434822),(1389,9187518998982025470131),(1390,1126029664987136075),(1395,136905037242576),(1396,869297543963803801),(1397,64684320575458384909893778),(1398,4464575984432851640345),(1400,1121511768487010418),(1401,842260551895662620),(1402,1441187618846343197),(1405,1292599620488855608),(1408,15237447501882203758617),(1409,1135031908989550671),(1410,1017936124017287282),(1411,1022417731398590602),(1414,1116958684795772945),(1416,1121530463137849528),(1419,1035948325248360595),(1420,3394610782210705539094),(1421,37783396492986989851140125),(1422,1558296054712623130),(1423,940939013525403965817992208413),(1427,12618009843415447429145),(1428,12618117929806504124441),(1429,626472621359793256983292190835),(1431,10589367913558135283737),(1432,37783396497488939070218296),(1433,1139548157631635571),(1435,873798945171775626),(1437,12765709898993713274909),(1438,1139539913509388492),(1440,1126003273486254131),(1441,16644915320),(1442,1126007121710071922),(1443,9298280536464919519347),(1445,16778977439),(1447,972895731106177177),(1449,1441218405574606873),(1450,9335178537558418759795),(1451,1139548157698744477),(1453,127008761372873),(1454,1121524412534538294),(1456,999917878962077834),(1459,626468390340871114055342456947),(1460,1121515067424546930),(1462,1121523863517569138),(1464,846853145309220565352855535686),(1466,193520556769359),(1467,15772377247),(1468,129207784661197),(1469,1004418178309595250),(1470,15772377303),(1471,15772401883),(1474,36573585126071831024336951),(1475,15436316700),(1478,9224493557421100908658),(1479,8523395679932774531207),(1480,139103993274569),(1484,1121515066619011186),(1485,824258247879999602),(1486,1044962122311319752),(1489,8486322015906839584791),(1490,1139548161054572749),(1499,9150548930945954291766),(1500,1441220604597854264),(1501,1441220604597854256),(1502,1121508470421790873),(1503,1139547609687875765),(1504,3579060207452397232153),(1506,1121515068766740661),(1507,8228090130622240235674),(1509,1139539913106366621),(1510,16980467934),(1517,1933393),(1520,75264155229776005848113211),(1523,235851754438736),(1528,8597218688323234226386),(1529,106665178448006),(1532,139104597401820),(1542,1585333595798167632),(1543,37783174906860530037088278),(1547,1121523315305160857),(1548,12618090910408166268950),(1549,12618090910408166268998),(1550,37783396492985339442855992),(1555,9150296712868308394014),(1558,138003206561927),(1559,1585335794821455960),(1560,74961333740315296645193758),(1561,12550651934),(1562,15705309280),(1566,10552519497145680912406),(1571,12214689846),(1572,15704965174),(1573,1116992773347090489),(1574,14020088505352482938909),(1578,15436529718),(1579,819754099772031030),(1581,4612208495362153349176),(1584,16980467920),(1588,1715985815358570584),(1589,37783175050993312446734415),(1590,1414199006430732314),(1591,100065222246431),(1592,123707273224246),(1593,123707272380444),(1597,1121523315976642774),(1598,571996609764109550677930729494),(1600,75264192533143952200892568),(1604,41542715769455781328310738345587310726),(1605,1139547610426384589),(1606,8486502191235264069766),(1607,13909362977973501091862),(1610,128652524994591),(1613,1396179110363332663),(1615,37783396492987538466111544),(1616,176475374805042),(1621,8191178614880360022102),(1623,12617969311018801094687),(1624,837756402579128347),(1628,837768498281513018),(1629,34760196396652087829258266),(1632,810742502202261534),(1633,864790096045736000),(1636,138554170474668),(1640,4464634536726975152184),(1641,128655344107655),(1642,139104865796269),(1643,9150566928848098377817),(1646,16980467944),(1647,118208171556999),(1657,16712040679),(1660,15503990985),(1662,10604134430),(1663,37783396492986988307603485),(1665,16711811241),(1666,75264155639667350325084312),(1670,9335174027362191507637),(1673,138555177124009),(1675,1117015867252736089),(1677,3394610782212584628246),(1679,4464634536726975143992),(1680,8634085150470546735193),(1684,14020088509750865256508),(1685,1058472916629209118),(1688,36574286205931623916429337),(1690,1139535512979595432),(1693,1008925627905581208),(1695,1121530462734835865),(1697,4612208486566060294173),(1701,235851754471512),(1703,968375087236817043),(1705,702640713217220636),(1706,15906463930),(1708,1008905284121591904),(1712,12802603403636021887036),(1714,8670974137219241312424),(1719,136905574113464),(1720,106664910012554),(1722,114852565094406981922807837),(1723,1116991675178483832),(1729,37783211917454912755327005),(1731,1004422575752052904),(1733,1139548159443574941),(1736,309521584070549423607439925273),(1737,309521584070549423609117614102),(1738,124806650757288),(1740,9150566931049000927325),(1742,9150404784419448447030),(1747,113643639274792352479641625),(1751,11437499272096421175318),(1752,1121521114201645228),(1753,1139513522210095258),(1754,1004423126850265222),(1755,810742502202212376),(1757,1053941280395296874),(1759,98967590600782),(1760,981870484633411611),(1761,1053969318478708842),(1762,1121523315909263513),(1764,3039519),(1768,1116998272919207993),(1769,139104127189160),(1773,864776895597092923),(1774,12081004712),(1775,136902151184556),(1778,1035926881885814886),(1779,1396163716999208991),(1781,1441187618913443865),(1782,968380582781444234),(1787,1121498023584800846),(1788,15827824379233628250182),(1789,12765664862997775466522),(1791,15705227350),(1802,138551015473231),(1805,4612203968122623295543),(1807,1585333595798208599),(1810,194067829317658),(1812,104576695600647841765384221),(1813,1445718706264408119),(1814,4243043903918284668983),(1815,1896078669001457719),(1818,106394770402113081545195617),(1820,75264635291046463315312792),(1821,37783175050993312446734358),(1822,2398346975798534291481),(1823,12765583798204147130397),(1824,128653061644312),(1829,1139547609419391129),(1831,29319808829440772280672285),(1835,1860053170920022066),(1836,1445722005201936434),(1838,193521093714008),(1839,9298140900131283918875),(1840,1008927826593251472),(1843,9150593984536695742522),(1845,1121524414950457434),(1846,981870485908709403),(1848,206716307021912),(1849,1008885487811289119),(1850,136904701575352),(1851,8043744286519219970071),(1852,15571148995),(1853,9187500967539139477657),(1856,136903694672041),(1858,122601586933790),(1860,136903694557337),(1862,113643491624268673533354039),(1863,6973711527561803710492),(1865,1139514620849135674),(1866,111829881506892948957519927),(1868,9298212975316300472413),(1872,15436611648),(1877,1053948423999258730),(1884,7158165463548002771082),(1886,1116976276981882958),(1887,9150566947541339070491),(1888,981883686357368922),(1889,9150422813660022513722),(1890,12987624804171660402780),(1891,1139547609419407541),(1893,122601586999374),(1894,9150589446846235230297),(1896,9298275991627162722397),(1897,1134992874514653262),(1901,8043649714780571410522),(1902,34759975017706603835285526),(1903,1121530462198112440),(1904,837748700830187551),(1906,15503851719),(1907,138554170466473),(1911,10552519480646496935958),(1912,12987642820769193140312),(1913,7896044216647773003834),(1914,579403091104695404658374082619),(1918,3579078226249758760989),(1922,9150548933144977547322),(1923,16711999683),(1924,8043618171438351753274),(1926,8634040080387332194393),(1927,8486484144393913065499),(1929,126453501706271),(1930,15906275496),(1933,981871590654828571),(1935,15436873824),(1939,16913318012),(1940,9298167937122211668057),(1943,128658297274458),(1945,1035907085978165279),(1946,7084369463005371957271),(1947,8486484127351483146333),(1948,1414190210337841178),(1954,16913350780),(1955,34760196392146838866862102),(1957,37783396411922745173434393),(1960,1396179110363324438),(1961,139104060203114),(1963,203417369329699),(1966,15436824666),(1974,1884333),(1976,36574286124867380446683161),(1979,15436898491),(1982,126456051654710),(1985,9150593970242776203321),(1987,284752808613717738307371589657),(1992,1540279456911450134),(1994,12617964804669589348383),(1995,9298167939323516395550),(2001,12282216478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21842c485071115 0x138c196861d088e 0x39d2223c4df09ce 0x143e7838631086e) (w 0x214c28b807f1e4d 0x138c19684470a1e 0x3d72223c4df09ce 0x276c48b859b0d52)) (q (w 0x71c7508635055a 0x1fc79381c11bbe 0x166e12388530a2e 0x1ae4354c19d1bb9) (w 0x3d140db8dd28d6f 0x1bcc39886210d6e 0x15b42dd822d09ea 0x29bc67986990736))) (q (q (w 0xe24223859b1e0e 0x138c26f84e7065a 0x166e0508a94888f 0x18dc79385891e6d) (w 0xd5c0ce8cdd0d6f 0x8b434c45518aa2 0x1ada287c50f1e0e 0x361c28788531426)) (q (w 0x111c24a84e30aa2 0x21b45ab86368aa3 0xbbc33584af04da 0x190422385510382) (w 0x111e1c484df09c6 0x3c7c0e0850f0c71 0x111e26f8447186a 0x8bc3528f831c5d)))) (q (q (q (w 0x253404984010532 0x7240d3831b0832 0x163c2b28b5b0a76 0x22140858447108e) (w 0x71c40881ed0712 0x1fd4273832d092a 0x7040ce8d87034a 0x137c61a8f1f09c6)) (q (w 0x1c1c51b8a948127 0xf14211809b017e 0xcb40f684470712 0x105426f84e709c6) (w 0x24c2a3831b0a6e 0xe24442810b108e 0x6943fa81c71022 0x137c61a8f1f09c6))) (q (q (w 0x2fe5678e728127 0x1dec1e2c2550b35 0x7b405f8093068a 0xcb40e388110216) (w 0x227c423838909ce 0x6943fa8885088e 0x30d44318f1f09c6 0x5ac415409389be)) (q (w 0x33fc26a879f055a 0x14d466e40bf83da 0x1dec05f88a100fe 0xcb408581ed078a) (w 0x138c442838909ce 0x2fe26f81a50fea 0x2fc20ac1c71021 0x3c7c223889f0126))))) (q (q (q (q (w 0xf12049c4df186a 0x15cc42940bf83da 0x7e427d83c5834a 0x21bc3ba8ebd04be) (w 0x214a20cc01d104a 0x6940ee8ddd04de 0x20ec20c819909f6 0x137c2238093065a)) (q (w 0x1982137c4e709c6 0x145c445807f0d6e 0xbac0d284198b12 0x137c049832d04de) (w 0x222a137c4e709c6 0x8dc26ac589034a 0xe24147826f0216 0xb72137c4e709c6))) (q (q (w 0x3b3412a823b0722 0x1fcc44880dd0ef2 0x10f4254849685bb 0x30744ed81890882) (w 0x397c2de82ad181e 0x5ac414825103c2 0x22443f981ed05ba 0x210c54d88870fb2)) (q (w 0x42c6e08237020e 0x244c47544fb851e 0x4e44494551944a 0x15962a882a5055a) (w 0xb343ce83ed1125 0x1594414827502d6 0x6740f68ec105ba 0x1f6444887f30382)))) (q (q (q (w 0x16240568a9b110e 0x1e240b5883685bb 0x6746c38a130f56 0x5ac3c145658382) (w 0x12542b2898b0f4a 0x67420e8d868acb 0x9b47a2885116b6 0x138c19686410a32)) (q (w 0x18e62c384df09ce 0x12c54b818909ad 0x126c3f288b31266 0x1a4e34e86928cd7) (w 0x18e434981390cd5 0x9442a88a95054a 0x161c0f680bf0aca 0x126c24a8589015a))) (q (q (w 0x13ec16e8661093a 0xcb41c4844704de 0x24c27184df09ce 0x6745098c568acb) (w 0x18e640187fd0382 0x90a349c19d1b0d 0x18e42b28b430b8e 0xb7433084950936)) (q (w 0x13ec2c38589015a 0xe24223809304de 0x139c27184df065a 0x2af444e8c9a85bb) (w 0xc9a2b2c7ef03da 0xc4193c3b70882 0x38fc27984f506d6 0x12743748933158a)))))) (q (q (q (q (q (w 0x7b435382988c73 0x1afe0b587988533 0x2bc05482990c72 0x2fc3ba85650e0e) (w 0x21943ea886f0fde 0x9bc27d82dd1d96 0x139c271832d0806 0x24c223838909be)) (q (w 0x1e6408f82a284df 0x2ba40c0411f9d1e 0x1f435584228303 0x10a41cd82a30b2a) (w 0x50427984f5054a 0x1bac371867b0de2 0x1684015803108f2 0x26c3ba818100a2))) (q (q (w 0x139c320814d0b5a 0x1f54223838909be 0x24c765849d0276 0x138c6c381fd00ba) (w 0xae201826f1016 0x13d41b5835d064d 0x1bc423c847709e6 0xac33f867d1346)) (q (w 0x137c27384e3065a 0x111c43787d510ca 0x24c2018ecb093a 0x2340ff402b80ba) (w 0x3af41238abd1bda 0x2bc45283e90852 0xe240e28bf30056 0x3b2c41d8093088e)))) (q (q (q (w 0x8d4201826f1016 0x21ac5ad84e31b0e 0x9bc40581a7038e 0x139c271832d03e6) (w 0xae137880b09be 0xc1a018c1c706ad 0x9bc40581bd0056 0x2fcc0fe811e8057)) (q (w 0xac0e38853034e 0x20ec32081bd1b0e 0x138c137880b0062 0x361c0fe8bf28057) (w 0x214c0de82a3034e 0x3ec3cc81c70bbe 0x3b2c41d864101ee 0x17627180310806))) (q (q (w 0xac3f781a5060d 0x9bc405838900ba 0x2ac407787a48057 0x1762c382c10586) (w 0x3dc56c84af0cc1 0x1745f981fd0546 0x9b442881a71b0e 0xe2432081c71536)) (q (w 0xac01885870126 0xc618384e309be 0x20747618f710ed9 0x236499853880bb) (w 0x1c9c17686870bdd 0xacc077c08d0d66 0x334440f844113b6 0x5ac402840f03c2))))) (q (q (q (q (w 0x20243e8858900ba 0x47e3f38213103a 0x16f472f8e93010d 0x203c330811f0b76) (w 0x284c40f411f903a 0x17520c0c4950936 0x6940c08661023e 0x1bbc0e0819d1b0e)) (q (w 0xac018880f0c6a 0x137c27384e3065a 0x9bc04984470712 0xb54259841c8057) (w 0x42c5e3881c8063 0x42c402409381ee 0x13b405c411f9052 0x13602588d1009a))) (q (q (w 0x16ca05cc49b1409 0x1dea0f0c22d0442 0x34007404f809e 0xca418d400d8012) (w 0x7fe0158bcc83e7 0x17ba137c103052d 0x43c446424b8496 0x190c4c486191186)) (q (w 0xcd400c806c8583 0x2cc4b18caf09ee 0x24cc36d8a93005e 0xbe0f68ad50d3a) (w 0x5843e381751929 0x214c0b780aa85bb 0x1f7c3e383ed0f4a 0x7b430588c3114e)))) (q (q (q (w 0x743fe86111032 0x111446086430c32 0x10a427582dd0f06 0x83c05581aa864f) (w 0x30b4193815b02ca 0x190c308860b0c32 0x10a469084451182 0xb743c1801d09d6)) (q (w 0xc9e4998044841f 0x88c42943298736 0x16ca1aec6430c16 0x1bec2dd869f1522) (w 0xbea1b5c4f31a3e 0x83c1ae88c10ad6 0x743fe82dd0f06 0xe4402242038406))) (q (q (w 0x1f1c435820f80d6 0x138c272887d1a42 0x743fe84eb0406 0x1cca101c2dd0f06) (w 0x56c25784f30d2e 0xe2629e811a86bb 0x80c107835d0f8d 0x1ff416e878310fa)) (q (w 0x56c77a43e9803a 0x43c1cd856d1032 0x2304755819719e6 0x22dc10787c707d2) (w 0x80c44684eb0b12 0x1ff416e878310fa 0x3c542c743e9803a 0xd461bf83508847))))))) (q (q (q (q (q (q (w 0xaf21bfc3e910d5 0x230c16d88c10a7a 0x24cc14c842703ea 0x1e94257810309e6) (w 0xb743c1801d0ffa 0x214c1608819111a 0x13ac101837f0056 0x56c1bb87c6857b)) (q (w 0x108a15ec86b057a 0xb0430d82ef16d2 0xac00f8d130c86 0x34843c184451182) (w 0x80c15e842905ba 0xa94475420389d6 0x1bec2dd86b50c76 0xbd215ec4f711ca))) (q (q (w 0x1ac435988d71266 0x255c49982f68583 0xbd664d82dd8d3a 0xe6c2ca854710a5) (w 0x206430682bd083a 0x80c418885105ea 0x123c27183d885eb 0xe2c1c0827b0922)) (q (w 0xe6c2c98723062a 0x16f4091861911ca 0x230c74c89bb0ca2 0xa9424a819105ea) (w 0x8d4160883111d6 0x194217ac2030bd2 0xb046dd80f3037a 0xbd411a82030bd2)))) (q (q (q (w 0xbd60dc85948583 0xaf43068c9b1031 0xe6c47285bd1186 0x125416e82c105ea) (w 0x2d0215ec2031062 0x202c3cc80610246 0x1f541278c0f153e 0x137443184710c82)) (q (w 0xb06015885f0146 0x2e7216ec5030b29 0xac28c885319f2 0x17f42ed88c685eb) (w 0xc562c482a885ef 0x190411782671911 0x67c0fb86010056 0x277c300419f84ce))) (q (q (w 0x190457885cf090e 0x29844c78d7086ef 0x7dc0cf89d30c02 0x1c41338ec7178a) (w 0x7de015883f0b82 0x96c5dc8af50961 0x10b412b86550dda 0x19f41b686ad094e)) (q (w 0x28c14688d11a36 0x1ae41168ddc84af 0x2afc12dc19d1cea 0x16242c382a91a42) (w 0xac68b84290432 0x2244049854a8553 0xac2e0843b14b6 0xa341c986bc8127))))) (q (q (q (q (w 0x224443789690772 0x24c21d80a30d02 0x17040cd8f0509ba 0x24e15484e10056) (w 0xdb62c481a50f01 0x24e049837f8eea 0x42c14683930c89 0xa36448886f0772)) (q (w 0x1e2447b8dc91151 0x10fc146843b0ef2 0x17040cd8093176e 0x13840c784dd1e0a) (w 0x16a2049c02b0552 0x10ec1bf419b8056 0x2d0a1c0c19b09fe 0xac038843b038e))) (q (q (w 0x161c0e38f0c8717 0xe041c587870eea 0x2702049c02b0126 0x137401583d70d26) (w 0x7040ce81a08703 0x2d0c43789bf0717 0x1e041c58f0c87af 0x10ec3ba85890b0e)) (q (w 0xaa41c0802b07ae 0x7dc1c040938126 0x7de04982a90852 0x20bc31a82ad0709) (w 0x63c2c489a7034a 0x5ea1c0c0a3003a 0x21c44058825055a 0x13840c78381046e)))) (q (q (q (w 0xe06051801d09ba 0xe044308e7512c1 0x63c26e82f704ce 0x42c53786348703) (w 0xe2c2668a5a8717 0x361a1c5c3b90146 0x209412b8d03039e 0xe2c43287d51016)) (q (w 0x137428184eb0772 0x1624537888a839f 0x13741c081cf10c2 0x6820e7c01d0a06) (w 0x33c3dc82f7154e 0x686270818f137a 0xaa42708429033d 0x95e17782f4833f))) (q (q (w 0x3a040cf8d870382 0x137421481a1039e 0x10bc21c80930552 0x151431a419f83ee) (w 0x268c6fd41a18216 0x296c322867f0726 0x2d7473583b90342 0x14c416741a18b12)) (q (w 0xee40f688690c8a 0x218440587ef0a8a 0x137427081a1046e 0x340c6ee41a185ba) (w 0x33e4de80cf05ee 0x73e17b81c705dd 0x180c0db862d0505 0x6840e783070a8a)))))) (q (q (q (q (q (w 0x67c28184e1019e 0xaa40c7809303ee 0x6543ba419f8852 0xaa42818093033e) (w 0x2d0c01d89be8127 0x37fc01d89c0832b 0x37742fb8540833f 0x6b453788530382)) (q (w 0x67c281843b032a 0x1e0a0cfc02b09ba 0x16242c387810076 0xaa426e819f0eea) (w 0xac27440938126 0x6860a989be833f 0x24ac30281e7144d 0x3dc24a81010f52))) (q (q (w 0x1c4436c8f4711a6 0x1b5c051868514b6 0x6844dc87cb0dba 0x66c015889f1122) (w 0x19c40e841ad8126 0x41c0dbc6b50d0a 0x73e02288e10df6 0x3c9a0fbc2ad1839)) (q (w 0x1fc154c6b71e96 0x145c42986351d42 0x6b400e819f02a6 0x67c0a98306859f) (w 0x6dc36e42cf859e 0x84412f84090212 0x1efc41583b90146 0x1f6c44a8885068e)))) (q (q (q (w 0x66c00e81ad059e 0x19d43e541ad8126 0xf142c941b790de 0x13042b38042859f) (w 0x14bc31d886d0972 0x2d4c2f982a50a7a 0x1bd42dd86b511ae 0x11453988e50df6)) (q (w 0x97c32082cf0736 0x1ec433a880a860f 0xc1c1428c1d055a 0xa8a183c25f09ca) (w 0x21c23f83570992 0x2d4c1528a990c76 0x239437d85bb0d6a 0x1904167839b008a))) (q (q (w 0x13940db830704be 0x8c32f8664859f 0x102c032808b002a 0xbb407380e90812) (w 0x1ad433886d5094a 0x1c7c66888e50562 0x16f460e8a9f0e52 0x97c16782851b4e)) (q (w 0x3e8a00ac4e5036e 0x6b427280150146 0x1aec3a880930336 0x79c6e8809c802b) (w 0x3dc40e892b0416 0x1ea40808aab11a2 0x1b7472786d90d0a 0x6844dc87cb014e))))) (q (q (q (q (w 0x224445787e31002 0xac00a80710126 0x255c1cd845a8047 0x842032cdaf039e) (w 0x4a045c829023e 0x42c28e83190fa2 0x1b64108828b08e6 0xdcc017409d8772)) (q (w 0x1a7449981cd008a 0x221c3f9880f1b5e 0x3062017c09d0fb2 0x1624056409d8362) (w 0x1fc12a81f9015b 0x54c28b885318aa 0x540498023033e 0x1a140e886c88047))) (q (q (w 0x1b7440886ad0cda 0xc5c08581090bf2 0x34c421f82550c5e 0x227c3fa83b90422) (w 0x225444283470f7e 0x1c404980230fb6 0x21ba011c02b002a 0x68640087cb041e)) (q (w 0x1f9c07c88ab1501 0xbc42e285cd0f1e 0x1ebc2c487fb033a 0x91c12a8dd10fde) (w 0x8c27281a1087e 0x24c015801500e2 0x1fbc032880a835b 0x24c33a88650faa)))) (q (q (q (w 0x196015843f00e2 0x6c63f3820f1015 0x2ccc09c82cd18ad 0x1e3c1d086168517) (w 0xa146ce804711ca 0x1fec3fe819d0516 0x1fbc3f485890b0e 0x6ec279428b8c82)) (q (w 0x19bc4998019008a 0x21943ea869d020e 0x83c7c38daf017e 0x10fc03281b10516) (w 0x1c401184e50342 0x6b4049802b002a 0x164c19486b2808b 0x1e6a032c57305e6))) (q (q (w 0xa2e18e833f05f2 0x2cac145838310a5 0xd5c28c8dbf0586 0xb3e41d852900ca) (w 0xa1460e82a50581 0x10fc33a87ef059e 0x1c401184e50342 0x6b4049802b002a)) (q (w 0x79c03042cf808a 0x82c1ef813b0cd2 0x89410787d5104a 0x24c022828f059e) (w 0x11c4015801500e2 0x1a72022c1ad0046 0x3e1c6d7838f064e 0x1ee44da88fb00c3)))))))) (q (q (q (q (q (q (q (w 0x24c0d680450f5e 0x8c272843f00e2 0x3e1a011c0150056 0x218c12a84150732) (w 0x8c44f87f5186a 0xac049801500e2 0x8e52c8c2e802b 0x812022c0150659)) (q (w 0x6644e641ad84be 0xbac03f85730a26 0x21c431b8f4a840b 0xaa431a42259016) (w 0xaa610281a5051f 0x2c1c20d81a315e5 0x19cc54f82eb0396 0x97c1548079040a))) (q (q (w 0xac27f80450d76 0xd2a03cc0150126 0x20fc11a85130352 0x6a601585c10396) (w 0x27020dbc1b71101 0x6a60158dff0352 0xefc1f183e51a3d 0x102c00c842b0da6)) (q (w 0x1b5408381051652 0xe6c597845b14b6 0x21943ea880b039e 0x6a40518675035a) (w 0x1aec67e81b704be 0xac03c847109ca 0x1e63a880150126 0x1fa0d4c51318f9)))) (q (q (q (w 0x2d0c4df81b78a26 0x224440e80231192 0x1e462580150126 0x204c00987b08397) (w 0xd42009c7e70fa2 0x144c1fa4205863a 0x1c43f38635014e 0x162424542a98056)) (q (w 0x1c403287ef00fe 0x29c1fa40658056 0x200c112828f1606 0x24c154802300ca) (w 0xcba032c02b00e2 0x69c28983830516 0x1fcc2c480a71116 0x54049806510c2))) (q (q (w 0x1e4625802b00e2 0xecc58040658396 0x1904279836b0de2 0x12542fa84ae844b) (w 0xa2c05382248517 0x3d1462480f31bba 0x2a6c1ab86ef0046 0x24c62581cb00ca)) (q (w 0xac03c8071002a 0x2c1411e82f080cb 0x1fc12181cb9246 0x190441a89bf0a26) (w 0x1c142978542847b 0xed424c844308da 0xcd420484f3185e 0x238446b89690de2))))) (q (q (q (q (w 0x42c340867d1502 0x1fcc3f387af11a2 0x98612a82610fee 0x1a0410b88d71ce1) (w 0x1b72147c8d10216 0x315a167c79b14aa 0x6741788513160a 0x1fbc2c487fb0382)) (q (w 0x5412382551ba2 0x1fc0e542eb80f2 0x7040ce851318ae 0x1fa43f785890ff6) (w 0xcec03142f98c82 0x30bc7388a41043e 0x1c7c07380e909e6 0x1b7436a86710de2))) (q (q (w 0x18e053879b14e6 0x4e466e82cd0cb9 0x2a1a074c1c101cf 0xe4c11d86270522) (w 0x1a7c37187310ada 0x1bc4379858f10d2 0x30bc29e852f0df6 0x3a479386b70236)) (q (w 0x18c18e81a91d42 0xac03880a70552 0x3a428981ca8237 0x20a42c4888b0176) (w 0xbac17c811b10c2 0x540498641047a 0x377205dc06500f2 0x1254080857f0bea)))) (q (q (q (w 0xe6c279819d0b26 0x19f43d488e10de2 0x2344452810b1176 0x207446087cb0b0a) (w 0x235c15a411b9122 0x2344085868111c2 0x72e3f987e70f5e 0x6742f08d8b1b29)) (q (w 0x2dc7cb878b18fa 0xa3c24e831d0f66 0x72c320801300c6 0x1254015807104c2) (w 0x3cc2f08ddc8027 0x87e29a82da816f 0xc7463e819d016e 0x4c4148f2f059e))) (q (q (w 0x9840e58225092a 0x54049843f0236 0x194015807900e2 0xd744c540138176) (w 0x2ec0098b431892 0x1e4038809300ca 0x1960e380138056 0x45c7a28d350a45)) (q (w 0xc74257849b18fa 0x312403180a7044a 0x2a6c5a1885306ae 0x24c6258065008a) (w 0xac03c8071002a 0xeb43f440458026 0x2322031c7e9021e 0x2de41a820b021e)))))) (q (q (q (q (q (w 0x126c4c5820b1e89 0x29c05b8255044a 0x54049806500c6 0x4c015807900e2) (w 0x69c56c4063808a 0x3b9c4eb82bb0a46 0x82c0e38f2f044a 0x1fcc4148255014e)) (q (w 0x11403188431122 0x1c400a80930026 0x6a2009c02b00f2 0x1c40538f1f040a) (w 0x30d43fa82550056 0x540498013113e 0x19d43f7401380f2 0x139467e802b00e2))) (q (q (w 0x6a45768868808b 0xb3a031c255063a 0x1b4593406584aa 0x2aac36a81070032) (w 0xcd41b98b2f14ea 0x1b612a81cf0736 0x87c2f083031bb9 0xd5c0d8806d1316)) (q (w 0x125418e885318fa 0x1f540328063044a 0x95467e820f10ca 0x139421f80450342) (w 0xac03c80710026 0x36fa036c093002a 0x2de18185b10ba6 0x2ee17e82c50a45)))) (q (q (q (w 0x1b405b8ed30246 0xd5c1128c7d092a 0x19418e806310a6 0x684022820f04aa) (w 0x1c400a809319fa 0xac00984e5087e 0x1f4c18d404580f2 0x1242188755078e)) (q (w 0x6745bc81c11ab2 0x1efc61a8f1f0a26 0x1394022884710c6 0x1c2009c0150026) (w 0x207200ac02b0336 0x28c34288d1038e 0x22444dc87cb0dba 0x12604587b2808b))) (q (q (w 0x1e3a031c8271ba1 0x1fcc3d788031b22 0x97c031406d98e2 0x30646d3889280c7) (w 0x203a03cc6dd0e52 0xba44fd82ad1b26 0x1ad434281c70092 0x1140c7806300f2)) (q (w 0x4c26e84e1002a 0x12600e802b0126 0x309c60e82ad11f5 0x12405187cd0f66) (w 0xac022806d003a 0x54270818f09ba 0x8da024c0930026 0x6b452d86d51f22))))) (q (q (q (q (w 0x3a8467e8b2f14ea 0x140c0498c55003a 0x22e26e803b09c2 0x26fc04580a319f9) (w 0x138426e80490076 0x1e2024c013002a 0xac02282550612 0x29c270818f09ba)) (q (w 0x24c00980150092 0x71c2e48236808b 0x2cbc53a8a5b0daa 0x1384281809319fa) (w 0x14f457d407989ba 0x18d40b985951dde 0x1e47508cfd038e 0x11401d89bf04aa))) (q (q (w 0x24c00a8049014e 0x4c270850309ba 0x1260318d92808b 0x3d1203cc02b1bfd) (w 0x1265a18a9b0092 0x124045c0a31369 0x3d1412a8d928093 0x7421f806d1536)) (q (w 0x13740158b430092 0x11403c84e1031e 0x13740ca40498026 0x1bba036c0490026) (w 0x3d144c58281119a 0x68c54d89b506ae 0x138418284dd031e 0x116c4ab8de6816f)))) (q (q (q (w 0x2dc6388cfd1316 0x1904561850300c6 0xc1403c806d031e 0x11400984e10092) (w 0x138402280790116 0xa7416d40498026 0x1e4036818f1892 0x4c024801d008a)) (q (w 0x17c40d28c4a8027 0x30642de86d50e3e 0x1e1c2c487810076 0x4c1b640458ef2) (w 0x1e243ba8045087e 0x1ddc049819f031e 0x116009876f0056 0x12601581a5029d))) (q (q (w 0x1022031c06b16e9 0x235c34d89690cee 0x18c024876a80db 0x1d9c01587770126) (w 0x11426e877b0eea 0x71c3b640458026 0x16240a987808093 0x144c07e40798eea)) (q (w 0x1e43ba84e500fe 0xdfa045c013008a 0xe6c5f340b78026 0x43e17985930d66) (w 0x22c3c480230091 0x1dec3bc80b71ba2 0x1dbc02284e109ca 0x3a4022c0130126))))))) (q (q (q (q (q (q (w 0x268c59d814a8093 0xec1dc8c190dae 0x10fc27485890f02 0xac3bb80930ece) (w 0x1de43c48045003a 0xbc2045c0130092 0x377458289231506 0x1e040e0819d0a26)) (q (w 0x190404580790b12 0x22e0098049008a 0xe843b2816f0e79 0x1e1c03584f7135a) (w 0x1dec3b3801d0ed6 0x1ddc024878909ba 0x139404980130056 0x4c3ba80450116))) (q (q (w 0x4c3ba80131c82 0x11fc4ef8e388027 0xac3208bbf0bb2 0x12f2022c4dd0026) (w 0x237c1338d3b119e 0x4c0158641149a 0x22e2898c348093 0x37742e78b111575)) (q (w 0xb60158641005a 0x17fc1e3834d0635 0x173c46f82671a76 0xb46f2884d149a) (w 0x1374009802b0c82 0x2de56d831a805b 0x3a6009802b07f1 0x54208dcc7103a5)))) (q (q (q (w 0x19620a7c0130056 0x3b7a0a8c02b0c82 0xfbc243846913be 0x19042e7837715e2) (w 0x65626e80130056 0x66e015854d0aed 0x6864078e3b103d 0x3d720d4c149033d)) (q (w 0x24c0d286351dba 0x6b601585c10146 0x4a0d8cb910c9d 0xd4c7b641cb94de) (w 0x544102cddd0352 0x6b600981ad007e 0x93c52d810903a1 0x204c35a86850ce2))) (q (q (w 0x1b743f388050fa2 0x4260518c191dba 0x19bc34186ad03a1 0x2a5434e8957020e) (w 0x203c12781ed1b5e 0x1f6444388290fe6 0x104a084c0a30212 0x16cc30081e701ca)) (q (w 0x25a420483b303c2 0x173c04986410d36 0x27c454d40e58026 0x35bc4c586ef1e8a) (w 0x1ac417441d18076 0x18d4072824f055a 0x46c0e88ea11e4e 0x4c2e781a9031e))))) (q (q (q (q (w 0x17040d681090146 0xfc10280930056 0xac2e081ad0212 0x71c084c0130126) (w 0x46e00981a904ae 0x14b40d6cf7714bd 0xfc0d486c510a6 0x42600981090236)) (q (w 0x204208dc2c11049 0x46c107882b05c2 0x32040d88413050a 0x4c049854501a6) (w 0x1704051810909ba 0x31ea08dc18d0056 0x151408d8c810a32 0xac009818d034a))) (q (q (w 0x3c1c14180e88237 0x4c08d81a5033a 0x46e015812481d3 0x3772022c013008a) (w 0x1140ce8125837a 0x1682022c10901d2 0xe6c0288bc1064a 0x12442b485931416)) (q (w 0x5ec07b8107020a 0x21a43ea86410146 0x2de42f18285055a 0x19d441d88530a2e) (w 0xac4e084dd1e3e 0xfdc08480451d42 0xc6c0098bc507de 0x214c28b8b790a9e)))) (q (q (q (w 0x137478f86751076 0x424022802b1382 0x3db413387f10026 0x4c28b8b790bc6) (w 0x3c7c33a883b10a6 0x11401589c109ba 0x1fbc0cc8dbf0212 0xa147b686350746)) (q (w 0x4c28b8b790bc6 0x3c7c33a883b10a6 0x3a8401589c109ba 0x214c0e38109008a) (w 0x17d41424045808a 0x1a0423e8bb913fe 0x19d412781e10d62 0x30d462485ff01ca))) (q (q (w 0xb4177898b0dde 0x6340c885cf0036 0x13740a480130c82 0x28c29580450212) (w 0x64a016c02b0b82 0x192c5c685b9016e 0x2a3417f8361090a 0x146320819b0a26)) (q (w 0x39e46ee84f90445 0x4c02882ef06ae 0x114084802d016f 0xb40ca80b6805b) (w 0x2baa016c0450212 0x237c0fd8db107a6 0x644009802b0c82 0x3943588dea816f)))))) (q (q (q (q (q (w 0x4c2a080b70fde 0x24e205bc0a30292 0x14b2074c8530382 0x93c0e7839b1a06) (w 0xab405b80e90fde 0x1f5443280a30126 0x19d441d81eb050a 0xac4e084dd1e3e)) (q (w 0x202a05bc8530026 0x3a8433a80b7038e 0xb44e08f1f10a6 0xac08484dd008a) (w 0x10fc1278060805b 0x6943df87b10f5e 0x21417b848d0236 0x24c0c889b5137a))) (q (q (w 0x1edc01587bb0026 0x3302022c1530f72 0x1144da819d0d72 0x54c3d981530026) (w 0x31ac4454045805a 0xa4432640858b12 0xcc2d184ab03e2 0x2c9c04f80a50a62)) (q (w 0x306460d846f1352 0x1f5474288690772 0x1cc410d8877010a 0x1ad436a86e30e76) (w 0x13cc37d86f10de6 0xd1c03f86b71e4e 0x214c75084e109ca 0xb404989b11382)))) (q (q (q (w 0x11601580450a2e 0x7841f789d508d1 0x6c1778c810bfe 0x138401586410b9e) (w 0x4c67e84e5007e 0x27e0168045034a 0x69404f8283029d 0x4c67e84e5007e)) (q (w 0x104204fc045005a 0x173c4e3802b174a 0x38e205bc1e50c82 0xac05b80870452) (w 0x104a05bc0130b9e 0x1cc407282df014e 0x1bec37986f50d6a 0x2dc79386b709e6))) (q (q (w 0x377402481ad0c6a 0x139478f803f0382 0x27044298ea109c2 0x24c015809f1362) (w 0xb6022802d0026 0x140c06789bd0919 0x11612b84e1031e 0xac3208277058d)) (q (w 0x68440840498026 0x2db400d82ee813f 0x33e1298012816f 0x9f400940e5805a) (w 0xd241ca40e98056 0x3774015801f14de 0xb400980e501d2 0x3a60cd835681cb))))) (q (q (q (q (w 0x3a4084c3711bb9 0xb400980e5016e 0x104c0e68298816f 0x275c04f86011e36) (w 0xbc416582b9045e 0x4c13b80710126 0x74015843f0092 0x29c36c886081cb)) (q (w 0x315479380850d6e 0x24c02480e5068e 0xac016801d00e2 0x9f41204049816e) (w 0x4c015804910a6 0xea2024c0b7005a 0x71c17882cb0162 0x9f40e08ddf1bba))) (q (q (w 0x13944298f1f003e 0x4c049802b0092 0x12605b802d003a 0x34ec4e3841105e1) (w 0x19045b485cf04ee 0x16da058c0130056 0x2c46ee81c103ba 0x1240168013007e)) (q (w 0x11a41e383208163 0x2da42e7892313aa 0x214c13e81c11bba 0xac05b80490162) (w 0x95a024c02d0026 0x124016801300b6 0x2de01d81968163 0x2c405b805b10a5)))) (q (q (q (w 0x17a402484dd0a06 0x113a016c02d0026 0xac3bb809300c6 0xb43ba80790ece) (w 0x67435c8db68093 0x1dd400985870f06 0x1243bd405b805a 0x12601683cd005a)) (q (w 0x12400dc01b1c81 0x1e601687750026 0x1e40a781a50505 0xf340098049007e) (w 0x6c0094079805a 0x1dd407e802d0eea 0x1443c1401b805a 0x6c3ba80130b0e))) (q (q (w 0x3f4016804900f2 0x16a009c02d0eea 0x1dd407e8013019e 0x140c0e54013805a) (w 0x4c3ba85890f02 0xac2414013805a 0x6c35c8e7a8037 0xb60098c171cea)) (q (w 0x17aa024c8db1109 0x71c047405b85ca 0x100423f808080f3 0x4c04b822d0442) (w 0x11c14240818792 0x5a402c878f18c2 0x25cc04b808101ea 0x69c0e48acf0636))))))))) (q (q (q (q (q (q (q (q (w 0x104c0098c6f0fa6 0x70462b40598fda 0x1f9c280809b00b2 0x31243f7819d038e) (w 0x13a440087f512f2 0xac0d2807102a6 0x399c031880a80b3 0x69c10087988103)) (q (w 0x387c0ce80f7027a 0x1a0437a82e9029a 0x21bc55e806d0d62 0x2cc32080631076) (w 0x1e43d3802b00e2 0xac0d2807100b2 0x1ea40b483c28127 0x4c2198835074a))) (q (q (w 0x24c04081ed0166 0x16401581a500e2 0x303402985a0812f 0x64082810705da) (w 0x258c54a86b10dea 0x1f544378abd00da 0x7b403880b300c6 0x1ac1c88c0c80a7)) (q (w 0x25c0298835104a 0x1c402c80930102 0xbca035c02b034a 0x36bc14289570d5a) (w 0x30d40e38811181e 0x1ac44f882b1302 0x69403880590166 0x1660a9802b09d2)))) (q (q (q (w 0x6e01685190035 0x1ae47085570591 0x1174232802b0181 0x15e451040938026) (w 0x24c00d40978c82 0x18c4235401b80b2 0x1ac4179828480b3 0x43a036c06d181e)) (q (w 0x1eec21989b50bae 0x2cc414240938056 0x9ac3d7809313da 0x10cc0e387b1034a) (w 0x1eec4da87b30f96 0x302049c02b02a6 0x24c016846508ba 0x13a400d89b50f7e))) (q (q (w 0x6e0a980130056 0xac2e080c70ba1 0x3ec58c40938026 0x2de5098cc08163) (w 0x24e015809300e1 0x4c59b81990a59 0x3060e481a3001e 0x31e0098b371451)) (q (w 0x33e0e481a3001e 0x1402072c0b31ea1 0x26fc2c484331746 0x1b207ac1490036) (w 0x1fbc55e84330166 0x24c07a882510de 0x71c06786350392 0xac0a484e901e2))))) (q (q (q (q (w 0x1b600d8f1f0036 0x195c300854f07a1 0x17741e88dbe8127 0x178c5de846b0c02) (w 0x33e009883b1bee 0x11ac6ee85610125 0x3a049c013177a 0x2de404940098012)) (q (w 0x724004806d0382 0x145c015814909d2 0x2af40fc400f8036 0x1cc03f80ad10de) (w 0x145c060802b09d2 0x1b600d8f1f0036 0x1b4060c4e51361 0x270a036c00f0036))) (q (q (w 0x21478f40f58392 0x89c550842901ea 0x6641228d6509a2 0x9cc0d180c30cc6) (w 0x13a42e080130382 0x3d628b807f0056 0xee42ba8add08dd 0x2b443080cf0c6e)) (q (w 0x170428b807f0c82 0x3d40398f1f0056 0xac00d81c109d2 0x6c00780c100da) (w 0x2cc76e400f838e 0x3c00d885280db 0x200c47b881e801f 0x1e3a00dc1c71126)))) (q (q (q (w 0x2b663887f31c52 0x4a060c1c9018d 0x385417340c782ee 0x1a044b4840d0726) (w 0x694401801b0166 0x3c26e818f10e2 0x2c200dc0150772 0x20043d48d990166)) (q (w 0x2b41cc8f948163 0x167438a86db0dd2 0x2b61dc80b10b7a 0x1c5436d83990819) (w 0xfec036878e819f 0x1b625084a31e12 0x1bfc0368d611351 0x1754094851b0a22))) (q (q (w 0x1b61dc80b1015a 0x2b6059828d1039 0x3b82058c0b3019d 0x2b405888a9018e) (w 0x63c0e3806d18e2 0x541dc800f09ba 0x69400d85590a56 0x6c231802c8037)) (q (w 0x14ca00dc00f0026 0x15140a2862902da 0x6c41282dd0a7a 0x694007818f0026) (w 0x2cc12889588037 0x16f429e81a51892 0x3d144c58b4305ea 0x3c0c7801b04ae)))))) (q (q (q (q (q (w 0x2459b401b802a 0x4c0cc8d650392 0x6c26e88530382 0x15446394009801e) (w 0x31ca016c2ad1636 0x24142dd8d830e4a 0x26fc6818d6504f2 0x18d408582ad005a)) (q (w 0x3a840e08009038e 0xee400d88531e4e 0x63c28184dd0026 0x2182004c015001e) (w 0x6e00784dd09aa 0x2242056cc0f04d1 0x2b412382511b8a 0x222c00d87f31cee))) (q (q (w 0x2a6c43088930b12 0x4c01580091052 0x26007818f09ba 0x6e00784e11f46) (w 0x23ea056c5e711f5 0x2b4356873b1152 0x26d43d9801b0f5e 0x1f2c00a87bd0f9a)) (q (w 0x63c26e87b7008a 0x2600784e10012 0x4a007c1750025 0x5e4009401582d6) (w 0x2022c0090037 0x2c600980ad82ea 0x76c4e6827f05e1 0x31e0098ddd1e2a)))) (q (q (q (w 0x5ac00780430351 0x2792007c0130012 0x82c574818d038e 0x4c0de802b0012) (w 0x1f2a007c045001e 0x1f3421484331c96 0x7b424e89d91dfa 0x1ebc3d8878b0772)) (q (w 0x7403887bf0f7a 0x240b5800f0056 0x4c00481610026 0x38fc3748298808b) (w 0x1ec43c583b91e36 0x1efc3de87af02d6 0x2400e807102a6 0x33e009800f0056))) (q (q (w 0x1ec43c582d10f95 0x58448f87bf0f7a 0x2400e8071018e 0x114009800f0056) (w 0x4c004816b019e 0x1140b580ac808b 0x4a022c0130012 0x2b60cf800902c2)) (q (w 0x11405684e51865 0x26004801b001e 0x4c13c85cf1add 0x1a447b400f8012) (w 0x9444af85e6808b 0x2b600481b680d3 0x2d0c257882d1709 0x31e4c58c490dde))))) (q (q (q (q (w 0x69401585c1015a 0xcac23d85ec815b 0x101c18e88dd0a7a 0x10c40d383b3012a) (w 0x1b5437188d70a26 0x13cc37886f5018e 0x245a280ad13ae 0x1cc01585c10c82)) (q (w 0x10c204ac19f034a 0x1b8c0f78c350766 0x204435684d90daa 0x25420f8863110a) (w 0x1cc01585c10012 0x170204ac19f034a 0x90c0d2802b018e 0x25604a8633012a))) (q (q (w 0x67c04a81570025 0x174c14d863a812b 0x2b60048b050c82 0x2400980c31735) (w 0x134c1f88b7a818f 0x174c509808714ee 0x2e1462a40cf8012 0x3ee75089bf01eb)) (q (w 0x31c01580950b82 0x33c4eb8129033e 0x174c16a8086819f 0x1adc15680f481fb) (w 0x3a8431a89bf1e4e 0x254063802b0b82 0x2406780fd033e 0x25442980951e3e)))) (q (q (q (w 0x275c09480fa818f 0x377416c81990272 0xac04a85c10382 0x3c7c04a8853018e) (w 0x67c0098157012a 0x256009819f02c2 0x25401f8109001e 0x38c04b40c78012)) (q (w 0x2e64056846b0a2a 0x172c4e380c70026 0x25e3208009012a 0x172c04b89111bb9) (w 0x2404a803f0c82 0xa4c0c28688812f 0xba431381af03aa 0x255435a865b0e62))) (q (q (w 0x18d479386fb0de6 0x275c09484f31d42 0x67c0398213012e 0x5445a2846b06d2) (w 0x12d428a85590c82 0x2540098b990b9e 0x4c0ab80c70012 0x31c7b64073833e)) (q (w 0x25401f80731bba 0x5840638f1f0012 0x16c2039c013033e 0x1dc16185d30902) (w 0x2e1204ac0090056 0x262c5a18c4900de 0x25428989d7012f 0x1cc004818d00ee))))))) (q (q (q (q (q (q (w 0x2560d2802b00e2 0x2b60ce812500e5 0x2ec03b4095812a 0x2b405dc009031a) (w 0x1cc0cf8095022e 0x31e0078124812b 0x1cc04a8009007e 0x247bb8076807f)) (q (w 0x1d2067c125012b 0x254067818b038e 0x1da01fc073007e 0xfc03980090116) (w 0xfc78f4073815a 0x5840cf403f80e6 0x9201fc013007e 0x10c40e483d3034e))) (q (q (w 0x16ca012c03f0012 0x174c2b38967078e 0x1904664859506aa 0x31f2039c1910012) (w 0x3124059808b84a2 0x14d467e808f1686 0x1f4c6698db500e6 0x13940c1802b0b82)) (q (w 0x240d28b450322 0x4c00080250c82 0xc3a039c00f007e 0x242bf8095931a) (w 0x18c76940ad807e 0x33f40478c49012e 0x170401f84e50012 0x2b46ee40978056)))) (q (q (q (w 0x14b40d28b45012e 0x2400980010c82 0xada04bc073007e 0x2d140d28009015a) (w 0x377404b8051034a 0x4c000864100e6 0x1ca000c03f0012 0x14b461a4051833a)) (q (w 0x6028819d0002 0x2432084c113c5 0x262c0458b4280a3 0x170463780b3011e) (w 0x14d467e81a50056 0x13940048cc90d56 0xfc00080510322 0x94009800102d2))) (q (q (w 0x3c5431e400f801e 0x190401f84c105ae 0x1bbc0598068804b 0x33f44c58b431892) (w 0xac2e0800909ca 0x694012803f050a 0x4007852d1bba 0x400781088003)) (q (w 0x15cc4e64001833a 0x302007c1990002 0x243208ac301e2 0x33f2007c00f0002) (w 0x3372012c4e50012 0x13042fa8bcb0cba 0x14601f80090086 0x1ce059813f0fdd))))) (q (q (q (q (w 0xfc00485730129 0x240078b4500a2 0x1a443740518c82 0x10cc28040699016) (w 0x1a401585c1137e 0x3154750803f050a 0xac2e0800900e6 0xfc028800f0002)) (q (w 0xfc272800919fa 0x3ae2007c0011e3e 0x240e48011040e 0x4c13980130346) (w 0x3772028c00d001e 0x2f6c035406984f2 0x11ac23383610aea 0x4c320842908ca))) (q (q (w 0x144039800f001a 0x10c004802b0b82 0x3a242964043807e 0x10c00980091732) (w 0x2b3c0494043801e 0x3c021800d0382 0xfc272800919fa 0x442980011e3e)) (q (w 0x3e00488668003 0x3c05e812f0835 0x2401581c50346 0x70c6ee400f8026) (w 0x262c09180bb033a 0xfc27280090306 0x1dc6ee40438002 0x24289819d0386)))) (q (q (q (w 0x1ae72e828880a3 0x2cc1288a550df6 0x1e40218c491686 0x144007802b00e2) (w 0x30d401f80250002 0x31a007c00100a2 0x4007800901d2 0x214c0e38000801f)) (q (w 0x2c401f4001801e 0xd5c574400f8002 0x5400781bd00a2 0x2012c0010026) (w 0x214c0e3800f002a 0x5b40e94001804a 0x2600480010026 0x6004801b0001))) (q (q (w 0x266c58a211b29 0x170c304857300fe 0x4e000831e801f 0x200446482ad1449) (w 0x5b42784015906a 0x9600088328037 0x1702015c1711dc1 0x198201fc8f70242)) (q (w 0x1982021c89f0202 0x232028cc351d32 0xbcc65c86b30302 0x161c40c80f30b86) (w 0xacc22080ee80e7 0x126c4ed8cd10562 0x103c039881f0b7a 0x1f44402881d0fce)))))) (q (q (q (q (q (w 0x35da039c52b1022 0x19842e180f30b8e 0x1de44f8b431002 0x243d080f30f1d) (w 0x198424a849d1426 0x2672004c5730c12 0x17043cf803108aa 0xfac155877b1b2a)) (q (w 0x1fd42a880bf01e6 0x1fc2e188f10012 0x408586090ae6 0x135c02581888013) (w 0x94454a82bd0882 0x229c624866103da 0x161c0048c350fbe 0x125451040098216))) (q (q (w 0x18242b985c31986 0x20ac4c580f30cc2 0x42c03b80090fd2 0x326a004c1a500e6) (w 0x94454a866b0d3a 0x198424d880303da 0xab42a840318216 0x42c01888a10fea)) (q (w 0x12e24d86608063 0xc403bc82b106e 0x1cc08580090086 0x16d45094009834a) (w 0x170c0798d950063 0x3c24424407380fe 0x1cc40f802b0f22 0x201440e88190fce)))) (q (q (q (w 0x69400485871012 0x2d0c03988008057 0x76c62b407990b2 0x1cc2da8a130c7a) (w 0x18242b985c311e2 0xf840b687828117 0x22c62489ef017e 0x2c7203cc58700f2)) (q (w 0x1e1c374816d1b32 0x232400a83a30d4e 0x5608588351002 0xeec39c86850099) (w 0x1e3c036802d1aea 0x94463887cf1006 0xb6085858704be 0x1f3c40180170f1d))) (q (q (w 0x42c094855105d2 0x7b400d8a94809b 0x161c016804d18e2 0x1e4a00dc0150216) (w 0x2fc67f876f02da 0x5400d87e9106e 0x694015810b00f2 0x1702004c0090a56)) (q (w 0x1f9c37088110102 0x240d285871032 0x19841458dc2802b 0x181c0db826d186a) (w 0x5408580090b0e 0x1fd402588028037 0x85c3708f288057 0x1702016c8b31142))))) (q (q (q (q (w 0xb2026c0b30dc2 0x944085804d119a 0x1462c38050805b 0xac028802d00ed) (w 0x54085801b0086 0xfa00ac009034a 0x6e57a86ad0cfa 0x15241528333098d)) (q (w 0x278c3c18dbb1c7a 0x6c3d284cb02da 0x42c428860701e6 0x5b43d2401b8dde) (w 0xab446684f1002e 0x42c00d8f450ca2 0x1bbc3ef8c4913de 0x69400a803b1316))) (q (q (w 0xbca004c0090b0e 0x1fcc00ac2511c56 0x13bc2c682e2802f 0xcf41f3873104c6) (w 0x276c35780af0aa2 0x303c156858312b6 0x5c44985bd0bce 0x1f640d287f304a2)) (q (w 0x4c448880f110e 0x2600488291536 0x21c200bc0011799 0x202c43787ef0bce) (w 0x8dc2b2401b904a 0x69400481491016 0xfe0008833005b 0x1e6431b816d10c5)))) (q (q (q (w 0x1a8443588ad1046 0x1ab43578775009a 0x2af400d8e3d119a 0x21c415681a50fde) (w 0x524412880b046e 0xb601f802d0012 0x164c2b68c690c45 0x218201fc5bd055a)) (q (w 0x190a004c009005a 0x45bf402d8002 0x13d2026c0090087 0x1c12028c39d0952) (w 0x11040d985430b16 0x16f460e89db0b06 0x7b448a8bba80db 0x15cc4804077855a))) (q (q (w 0x362c2e18d5880f3 0x182c26d40819426 0x4186830b0266 0x30d404780528117) (w 0x24e2e0808d9892 0x2d0c7a28251193d 0x2d6c1aa81291892 0x13428c86ef0126)) (q (w 0x524004808b092a 0x234377408b834a 0x14645ad81a50b82 0x22c2828467009a) (w 0xe7a045c04d0012 0xf5401c408d8b22 0x430581371566 0x14a049c51916b6)))))))) (q (q (q (q (w 0x3d12029c5c10866 0x9440298093122e 0x1bbc0d28c4903da 0x240a48b43186a) (w 0x1344c5808b009a 0x14c17d800880a7 0x417d40538002 0x33e428285248117)) (q (w 0x25602680530012 0x2cc65883990ca5 0x31240f682510aa2 0x293c1528b430dde) (w 0x27142e083b307e6 0x182c55980930072 0x69402680090292 0x25e000809500a6))) (q (q (w 0x2b60f6891511d5 0x4a45a186ef1892 0x25e0d2804d012e 0x2712058c21505d1) (w 0x24c527803907e6 0x24e000860b1566 0x24c3778c0f1e89 0x374427880b1054a)) (q (w 0x52404b8c7102da 0x69402680530012 0x400482fb012a 0x214a004c04d1316) (w 0x18d2029c009002e 0x400140938012 0xc7be801a8007 0x276c39c82510d6a)))) (q (q (q (w 0xab44df85bd140a 0x3c7a001c6351e4e 0x1b204ac0010af6 0x228c3fd807704a2) (w 0x395a036c2ad0b12 0x1fbc03bc6ad03da 0x3c7c04a806d0036 0x2431a8f27137e)) (q (w 0x244df401b80a6 0x1e8c0b6878080a7 0x18f41cb836480db 0x18242b988f10b4a) (w 0x50c09840958392 0x142c16c83f306fa 0x130c5fc8a1300f2 0x704478844d012a))) (w 0x18242b9861316aa 0x400d80090a2e 0x3cc0091e4e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,5111781307900025510749298422939713),(2,2056429),(3,14429937823),(4,1117019714067316767),(5,8671010166568364794003),(6,195),(7,9335110974217823928477),(9,1925234),(10,76473228605338719982411831),(11,2072811),(13,74961665822245421465477151),(14,1581239),(15,16980582593),(16,571996610391470020608471343159),(17,37782510941183410327478328),(18,2072690),(19,619045283207979944098961768562),(21,76170591596771825148149786),(22,250),(23,167636614816232281719457502895606133460501026769674262),(24,9335110970917543911539),(26,34760011924705550203838490),(28,75566497802060897743159500),(29,1058472921126355058),(30,8523359635189951357043),(31,62868754850977927209164859),(33,1925339),(34,299610809352798466244438581279),(35,37783396492990288788676637),(36,8265123232001669980187),(37,563003285842812954),(38,9150643533478849101855),(39,118207701319704),(40,1585335794821357645),(41,1116998273187381279),(42,1116976275706552375),(44,1121523315372474521),(45,94904919883651758609063985),(46,614074480144493365903556558903),(47,16980467913),(48,19109620051043463850678202755841204246),(49,3579064714900919476255),(50,36573585103544486367272982),(52,1121498023584923801),(53,130576976143229199351218232),(54,1035951616198672408),(55,1135035759427330109),(56,14362787926),(57,626468692793713970392729542711),(58,15704948908),(59,11843354694102725124151),(60,614089290961838437826577309727),(61,76170849999863175491092535),(63,139103993348314),(64,626473226413138502739855384672),(65,113643639274792353150722073),(66,569518309140647909460374380623),(67,139104597401788),(68,238054401105946),(69,1794162),(70,1010265462141132823407337529420),(71,1117021365481447511),(73,1116998273186873375),(76,1135035759427559515),(78,284753715345052498620337020950),(79,5111721883151140672952913604591638),(85,76171514154725019084783731),(86,4464630015533014016055),(88,579412157679213952827497308182),(90,75264192600711141422186648),(91,76473229051226426086506526),(92,114852565094406982325723196),(95,36574249060222102396944409),(100,8523395679932774555783),(101,9261387039519393898649),(102,873798943695364234),(104,8191327264458348617875),(105,136904768463029),(106,9298127374490807648380),(108,9187514500331140153544),(109,30409132992828971659703177040223264794),(110,8043600154838469697559),(111,9298280536465590632563),(114,11437499287489785290783),(115,139103993077932),(117,1013416022721683479),(121,16979959863),(127,569519521498012310903213572211),(136,34759015656393339046174742),(138,999886538987978891),(142,986406528176349318),(143,8043645209524696244251),(148,1135012671697158205),(149,1121496924475826326),(150,69823546725023105737212018),(154,6369280797389296321104462620360763),(156,16980467900),(165,1013416029231218712),(218,136904701386936),(221,3122240456195116118808366857724225041658363910),(223,16711999569),(239,1441253593973268539),(249,8523364152535621886146),(250,136904701567090),(251,37783396492985339442847800),(252,5111781304270628294481474390442040),(255,16980467927),(257,128655813328993),(260,37783396492986988307562525),(262,36574249087246450819530807),(264,36574249204354882658844697),(268,1008923974476439630),(270,856730375250625764442864574490),(273,138555177124071),(280,1117016414861123641),(292,1012665177679264895597375979554),(293,8296436495377361965758123587502114),(294,1441187618577784849),(301,1121531013162131672),(306,871614364352427296577523671066),(311,1414180314800414749),(312,1135043461982560371),(314,106115490029721),(317,66497856869814173953056908),(323,1116998273120780440),(324,15939103901042480971832),(332,1927603866393042970),(339,8043618185727237677083),(349,106115557187752),(351,16980385906),(359,29319661174406346881310742),(365,9298276034515633184920),(369,517249969361716922252418954640481151582236),(377,11807055747080574738487),(381,14899961970),(384,9799024774),(391,129756600746129),(393,41875712459459914017266282041876889655),(394,8486511197880870182991),(397,116561924391106),(399,15772401778),(401,7626810007714493832351594782195768),(408,126457260597382),(417,6825588074235742601238),(418,977399330331181209),(423,309520072913274905323253260317),(425,1121523315909173362),(428,127006613602450),(429,123709286916290),(431,12175328513094859710474),(435,1121520016837673154),(450,409860555399225366),(452,70424541223559464147681305),(459,1139539913442287817),(465,37783174906860529969782809),(469,75264118786712700204892274),(478,37782510941179012280967224),(485,11806208973589176360985),(486,15436283928),(493,9298276029012705771609),(494,8191327264458147045523),(496,4746623647146921537925904060579895),(502,309515236545769524621889232925),(510,9298280536465255104627),(514,436943330768375441550184389349291197915186),(519,9150449853955188408377),(521,14564114486),(523,76473745632143924931395778),(524,71032878386481317603303450),(526,76473782453564032280920245),(533,1841990940500246534),(539,1121515618656944322),(543,963870386419859479),(548,1950121864529903671),(550,1139539912905294018),(556,63145470000320874737957369572219166779),(559,9335110974767915237570),(560,860241),(565,1121515617918664857),(577,136904701657302),(580,127004196651038),(582,9187537022178238865602),(585,5071152112486502116943268841971734),(587,1747451636638908488),(591,1013431976714698841),(595,1837523629186318408),(601,1139532215182966941),(605,8302034753247350784194),(607,75264155229776005848113212),(609,139103657795805),(610,1013431425616593053),(611,127558450053314),(632,1013393482733314071),(638,1139527267917562050),(639,16644497528),(642,1917123),(643,1135044010798678131),(647,136904701567157),(649,129208120270962),(651,15436898419),(652,15705333875),(659,9150566931048664883227),(671,299613227610234533879222730786),(680,36574249087246450819522586),(681,8302016704205768220703),(682,4021867635813772754988),(685,1121530463406317793),(687,94905288935630121780789279),(693,38884604663038806070625242565396848665),(695,9335151500016058122428),(696,1639370194860736556),(704,1121512869408030893),(715,129757876076745),(716,309519770017741720812610314319),(717,2066283061724846440473),(722,1139539911764361404),(723,9335065931624144855244),(725,986394981693612166),(727,517282369375206677371253632727808938688518),(735,1121515068632694968),(736,14362820694),(737,139103993389225),(746,981886983817388059),(750,1135044009792184435),(753,9335174026810556432462),(754,1135041810433212531),(755,11806479223652350386231),(757,1414193508939948087),(765,15436636239),(775,16846250098),(781,9298289545313575714931),(783,103670001262959567227592760),(789,76473598035676636458385602),(792,16711999693),(794,15436562490),(795,1135026959375114318),(799,1044956624149086402),(803,76171514154723368744009843),(804,37783211944467164335374365),(813,3547451),(816,436899747497369626),(819,136904970133697),(823,3514649),(826,436896997912600601),(828,3514653),(835,31738066224962816346259490),(836,32947139636544433371283490),(837,1035930179481075739),(838,69520319015321884592406576),(839,963220717485135060304172531784),(840,70424541223559463946354717),(842,1139539913442287797),(844,1121530463137751234),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,15503622316),(858,3547457),(859,1135033564565086301),(860,136904970133677),(863,106113140375580),(869,3187019),(871,3187027),(874,3383639),(876,34760196396652087829258262),(880,15772344434),(881,3383643),(884,3514715),(887,15704997946),(891,4612172460518827057181),(892,711649014735487006),(899,58334913813285427541655574),(902,1053966020815699996),(903,14899699826),(920,3416445),(925,3383667),(1030,309519770017737215012013072406),(1041,126035128862779262621941786),(1049,16980361330),(1060,37783396492987538466070557),(1065,1917158),(1084,9187514500331140169928),(1110,1414199008578461725),(1116,9150296712870456139806),(1128,1288079525166702614),(1131,3449209),(1137,1139540463198052466),(1138,4464634536726706651192),(1141,1441218405574606903),(1142,2892091),(1147,10551947485560669921311),(1148,8043645190834743615543),(1153,11585118278274758623261),(1156,66498779238556251163148428),(1162,176475643273266),(1164,8154325639884241059904),(1166,1121523864993988761),(1167,136902151053427),(1169,12953493683),(1171,209463475404880),(1177,3514721),(1178,2892097),(1184,2580767),(1187,29319845686888028321480733),(1188,1134987379708313724),(1192,6862904954082770862138),(1195,3383607),(1197,4464634531777360658488),(1201,284752808613717738307371589654),(1208,139105067139265),(1220,16980361403),(1221,15705047104),(1228,122060220686486),(1231,16980361435),(1232,8302030243596516425758),(1233,3416411),(1240,15436333086),(1242,15704768542),(1243,1135009371148263485),(1247,16644882552),(1249,80273610948686),(1252,9150621011629736468569),(1256,64987511238522682488291475),(1259,1135030266030686301),(1260,37782326473739374294351901),(1261,4612208486566060326968),(1262,15704719384),(1269,13872496542762679066649),(1270,9298275992726473170974),(1275,544992735355396121),(1276,1116976274834137143),(1282,14020088512500852293692),(1285,129757406134416),(1287,554661820739554943554306932761),(1289,139103993299125),(1290,7084369466306188484638),(1293,6369280797389296321101713841291323),(1294,37782510941179011878084630),(1313,684627416971264024),(1315,9039449585005080797240),(1317,4611951758295274070038),(1326,8043748796172604792967),(1335,16711999696),(1348,3579082731499056414746),(1349,1139539913509396685),(1351,14698143858),(1357,15705260122),(1362,8486502191785355919560),(1366,9298140883638609731611),(1369,1139547059865100403),(1370,3579082729847909736474),(1372,136904701575337),(1375,136905574113496),(1379,1117021360649674841),(1384,8486340029207381065789),(1395,136905037242576),(1402,1441187618846343197),(1414,1116958684795772945),(1419,1035948325248360595),(1421,37783396492986989851140125),(1423,940939013525403965817992208413),(1438,1139539913509388492),(1441,16644915320),(1443,9298280536464919519347),(1445,16778977439),(1447,972895731106177177),(1450,9335178537558418759795),(1453,127008761372873),(1456,999917878962077834),(1459,626468390340871114055342456947),(1464,846853145309220565352855535686),(1467,15772377247),(1468,129207784661197),(1470,15772377303),(1471,15772401883),(1474,36573585126071831024336951),(1475,15436316700),(1479,8523395679932774531207),(1486,1044962122311319752),(1500,1441220604597854264),(1501,1441220604597854256),(1510,16980467934),(1517,1933393),(1520,75264155229776005848113211),(1528,8597218688323234226386),(1529,106665178448006),(1542,1585333595798167632),(1543,37783174906860530037088278),(1547,1121523315305160857),(1550,37783396492985339442855992),(1559,1585335794821455960),(1560,74961333740315296645193758),(1562,15705309280),(1566,10552519497145680912406),(1571,12214689846),(1572,15704965174),(1574,14020088505352482938909),(1578,15436529718),(1579,819754099772031030),(1581,4612208495362153349176),(1589,37783175050993312446734415),(1590,1414199006430732314),(1592,123707273224246),(1598,571996609764109550677930729494),(1600,75264192533143952200892568),(1605,1139547610426384589),(1606,8486502191235264069766),(1607,13909362977973501091862),(1613,1396179110363332663),(1616,176475374805042),(1621,8191178614880360022102),(1624,837756402579128347),(1628,837768498281513018),(1629,34760196396652087829258266),(1632,810742502202261534),(1633,864790096045736000),(1636,138554170474668),(1642,139104865796269),(1643,9150566928848098377817),(1647,118208171556999),(1657,16712040679),(1662,10604134430),(1663,37783396492986988307603485),(1666,75264155639667350325084312),(1670,9335174027362191507637),(1684,14020088509750865256508),(1685,1058472916629209118),(1695,1121530462734835865),(1697,4612208486566060294173),(1701,235851754471512),(1703,968375087236817043),(1705,702640713217220636),(1706,15906463930),(1719,136905574113464),(1722,114852565094406981922807837),(1738,124806650757288),(1742,9150404784419448447030),(1747,113643639274792352479641625),(1751,11437499272096421175318),(1753,1139513522210095258),(1755,810742502202212376),(1768,1116998272919207993),(1773,864776895597092923),(1774,12081004712),(1775,136902151184556),(1788,15827824379233628250182),(1805,4612203968122623295543),(1807,1585333595798208599),(1810,194067829317658),(1814,4243043903918284668983),(1818,106394770402113081545195617),(1836,1445722005201936434),(1839,9298140900131283918875),(1840,1008927826593251472),(1846,981870485908709403),(1850,136904701575352),(1862,113643491624268673533354039),(1866,111829881506892948957519927),(1872,15436611648),(1886,1116976276981882958),(1887,9150566947541339070491),(1889,9150422813660022513722),(1890,12987624804171660402780),(1896,9298275991627162722397),(1897,1134992874514653262),(1901,8043649714780571410522),(1906,15503851719),(1907,138554170466473),(1912,12987642820769193140312),(1913,7896044216647773003834),(1922,9150548933144977547322),(1923,16711999683),(1924,8043618171438351753274),(1927,8486484144393913065499),(1929,126453501706271),(1935,15436873824),(1939,16913318012),(1945,1035907085978165279),(1946,7084369463005371957271),(1948,1414190210337841178),(1954,16913350780),(1961,139104060203114),(1963,203417369329699),(1966,15436824666),(1987,284752808613717738307371589657),(1995,9298167939323516395550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e603c800910a5 0x1a542d28cd505b1 0x15b462d4095872e 0x2ee12f83cc812f) (w 0x4ec79c810b05c5 0xebc19e817d0aaa 0x1cc446b850b0bde 0xf9c28f83790d42)) (q (w 0x1ab435786b1092a 0x2ee44ed8c5b0852 0x13ac0a480bb03ee 0x415685bd0ab2) (w 0x424f803e8177 0x2f6156868c807f 0x196c0a4868b052d 0x6140c3859e8183))) (q (q (w 0x18941bc81d50d12 0x30438b87390c46 0x16f42ac8149017a 0x2403c8093055a) (w 0x2f6029825d04b2 0x6140f4853f1e25 0xa542f783af1e72 0x1a8446b803f0d16)) (q (w 0x1ab4358849506f2 0x2ee44ed8c5b07ce 0x2ec0b680bd03ee 0x14c2de8093055a) (w 0x1e400d80090292 0x155200dc00910a6 0x6c750403f866e 0x147c311401b8012)))) (q (q (q (w 0x238c25d40538a42 0x214a03cc0010986 0x2ee0008093863e 0xd6c22f834d09f9) (w 0x15cc7a988e300f2 0x2404940798ab2 0x2aa004c0010036 0x3c1c5738575086e)) (q (w 0x24e1338d4e8037 0x16542ba854f004d 0xff2013c60f0b26 0x108205ec64708a6) (w 0x18c434c84370bca 0x112c55240c18002 0x1772063c0010782 0x23445e40cf88a6))) (q (q (w 0x15fc62b408d9146 0x39d4640827919e6 0x38e2a284131572 0x91c2dd809719e5) (w 0x200c73a8abf055a 0x16fc5f840978826 0x282a074c0010c06 0x1e62077c5731516)) (q (w 0xf040f940f1915a 0x3d60008421084a 0x24cc76281bb09ed 0x1a7400c816f0cde) (w 0x1dd402a823f00ca 0x21943ea8cb102d6 0x52410184330b0e 0x1c1c08381ed1686))))) (q (q (q (q (w 0x1bbc00e8c490166 0x1960bc814a8033 0xc7463e40fb84aa 0x10ec03240fd92c6) (w 0x6461a80fb01fa 0x3124059870701f2 0x745a186ef0a32 0x3d200cc5c10086)) (q (w 0x11c35f4065868a 0x1dd40328ab310e2 0x21bc41d809b0142 0x32c207ac01d0fde) (w 0x15ac383877502d6 0x22c00c80f516fe 0x21bc00e87ef0292 0xa421540f58002))) (q (q (w 0xda41e784a71386 0x2bc0328b8f0842 0x20ec432809b0152 0x1c1a014c0010faa) (w 0x10f4014816b1962 0x3d42148ebd0882 0x6400e87ef10de 0x80a014c1490116)) (q (w 0x196000858716fe 0xa603280291015 0x13c05f81731961 0x1fbc437886302f2) (w 0x22c00c8029003a 0x292c38640198292 0x3d140f6817909e2 0x267c5bf8c49186a)))) (q (q (q (w 0xa400e80190b0e 0x1bba00cc0010116 0x66000801916fe 0x5ac3bc8255005d) (w 0x3afc2ea810b0866 0x2cc275801d0e0e 0x95464789ea8053 0x22443bc88930b7a)) (q (w 0x1274007878e805f 0xa9c330802b092a 0x7462487ef0fe6 0xb3413a400f89d6) (w 0x2fc0dc8ddd0eea 0x42c2c380f312e2 0x2a6c5a182030c36 0x13e06e802e8057))) (q (q (w 0x24cc3ba82650f11 0x1c1c14c80a10dd2 0x13e00e804f0216 0x17544eb8d4b0531) (w 0x13e275804f02d6 0x335c1ed810b0095 0x2182054c4eb1d7a 0x24cc10e84f50722)) (q (w 0x1c1c14c809b0dd2 0x2a40b585d513ae 0xac5e6804f0852 0x13ac01485c10c86) (w 0xa60008019001e 0x198402e816b0ba9 0x2f3440f849b0b7a 0x2074407880b0dde)))))) (q (q (q (q (q (w 0x400c800f0052 0x1dd402a83888053 0x3b94212402b85b6 0x13d404d84290736) (w 0x19fc379814d09e6 0x5ac3cc82af1046 0x126c02285c10056 0x80c7a2810b0b0e)) (q (w 0xc7c54d8b430dde 0x64014800f1066 0x33fc3cf400f8002 0x1dec5e6816b1142) (w 0x12461a889f017e 0x6400e87f5110a 0x1daa014c001001e 0xae00e821102f2))) (q (q (w 0xecc39c80890841 0x2f344018b1b1aea 0x31c43c7802b0b82 0x104c40087f3054e) (w 0xa400c801d1892 0x154c3ce402b8002 0x1cc44980eb1496 0x7b442188611536)) (q (w 0x42c0758706808b 0x64014802b008a 0x1c2c29e824a8053 0x15b40eb85710b1e) (w 0x11e4310862506de 0x1a044d1873111ae 0x17547848c3d0cfe 0x207c2de80eb02e6)))) (q (q (q (w 0x2044377858700e6 0x2074407880b0fce 0xa440488130fa2 0xa60078019003a) (w 0xae000831f1869 0x1e92022c6a301e1 0x1a8c022858718da 0x5cc07588d10cfe)) (q (w 0x312408582bf1e8a 0xac01d8a9b0dde 0x7400c800f0052 0x6600f8222801f) (w 0x3c00f8b7f0445 0x199c30d40298002 0x3c00f80290c86 0x287401540298002))) (q (q (w 0x3d1454d843f06a6 0x377c0fa839b0dde 0x29bc33382fb04fe 0x3c014801f036a) (w 0x3e0008149003a 0x214a014c2031135 0x5ac1e6402b801e 0xee00781490d16)) (q (w 0x355424940498142 0xec5be85c1086a 0x2de402480f71416 0x400785170c2a) (w 0x377c76d82f08077 0xb4c09c404f923e 0x1cc027802e80e7 0x1240e085d502d6))))) (q (q (q (q (w 0x5bc345402f8216 0xac0a4802f0076 0x4015831f001e 0x13d41f68d52805f) (w 0x18dc793816b02ea 0x1fc43287d50eea 0x17045be85170832 0xa6405980a11266)) (q (w 0x3c01581ed0e0e 0x4015831f005e 0x740078c54805f 0x3c78f402f805e) (w 0x3c31a402f805e 0x1c1a017c02f0077 0x3c0758f5d0216 0x7401d8c55005e))) (q (q (w 0x418f8043001e 0x21840228870801f 0x3e007802a805f 0x31341bd81d9007d) (w 0x1cbc0a084f309ea 0x1a841db86791266 0x3c3c48189d90d4e 0x126c40b87a315a2)) (q (w 0x2d3c2e0402b9116 0xfe00789b08077 0x7e2022c433008d 0x1264378ebd00aa) (w 0x13e00083cf07b9 0x123a039c0010191 0x13c37c8363006e 0x3c4da40378002)))) (q (q (q (w 0x3b4c62687988113 0xbc40540a190e2 0xde0398036805f 0x1ee2030c25500c1) (w 0x22e412a88e50742 0x1d9c69587cb13da 0x5ac0b787410cce 0x1ce007803f002e)) (q (w 0x33fc3de80650f71 0x1e2c01f8d2b0f96 0x5c3e687b100e6 0x1ce01f8667001e) (w 0x207425685bd00b9 0x2e1a02ec81f0f22 0x3c9c4df89c9008e 0x1cc0ad816100ba))) (q (q (w 0x11e000831f002e 0x1763b28b1f0ef1 0x6aa015c02b1179 0x745be891f14ba) (w 0x862054c04700e6 0x24cc77880af862a 0xbc415282930d4e 0x18d40f681c11bbe)) (q (w 0x56c0b281610152 0xc7c023801700e6 0x3cc07340478002 0x149c041805c8153) (w 0x1cc446b8299155a 0x1bd4499865b0dc6 0x38d437d86f10de6 0x21c4053806080bb))))))) (q (q (q (q (q (q (w 0x172030c7891192 0x5940b0831316fe 0x1cc18f80a902b6 0x11e02386670002) (w 0x55202ec0010849 0x421040738002 0x2fe00089988107 0x1c3a01cc0010071)) (q (w 0x44c440c98002 0x39e0008a1a81bb 0x2d82075c0011955 0x464640f18002) (w 0x3e600080fe81eb 0x4d2068c00101a1 0x408a40fb8002 0x3f602388528003))) (q (q (w 0x3fe00780471369 0x1a7434f893300d5 0x91c3778ebd1936 0x6746ee82cd05e2) (w 0x3fc0b080250b0e 0x3cc07e80470052 0x154348401f803e 0x3d1475e82db1686)) (q (w 0x6fc2b686f680ab 0x3d143cc805519e6 0x5840ad85870dde 0xa407e801f01fe) (w 0x2a461a401f808e 0x33fc0218884808f 0x199c0098811113e 0x1e7c78f80471142)))) (q (q (q (w 0x7c3df8c3502b6 0x59c01f401f801e 0x143474a8512807f 0x1fd403287ee808f) (w 0x13d202ac01f003a 0xabc3f783a11c4a 0x40c24e80171006 0x1f9c3fe80550fe6)) (q (w 0x1d140ad878f0fea 0x7c00787af02ca 0x7400f8c47003a 0x26843158086803f) (w 0x2d5450982cd089a 0xfc30485c31982 0x7c007861d01e6 0x33fc02187bc80ab))) (q (q (w 0x1543e681730f16 0x3c3e587b1003e 0x156007808919fa 0x15602a8167003d) (w 0x15401f86670031 0x1eba00cc00d003e 0x6400f800f02ce 0x244d8400f803a)) (q (w 0x3e5c4ed4019801e 0x3a8200ec7cd055a 0x2f6c606401f801e 0x15600b8f26807f) (w 0x21a2032c0770bcd 0x1b3c5b8852f071e 0x12a42528339092e 0x387c6068e8d0046))))) (q (q (q (q (w 0x19437080710866 0x1cc446b893300a6 0x1abc35886b30daa 0x1542f382ad0d5a) (w 0x7c31a8251046a 0x1fa02ac9bf1e3e 0x1e40ae8517012a 0x6402a800f001a)) (q (w 0x26dc056801280cb 0x19400f863502ba 0x1564df80550032 0x157a032c24f0b35) (w 0x1162035c8f71282 0x1a8449986ad0e5e 0x29c04f40778d4e 0x8d4038876d1de6))) (q (q (w 0x17c20b40799022 0x17e0068b790ae6 0x10dc2ee80c70635 0xc441878f328113) (w 0x15cc2f184170b12 0x39204fc00d16f2 0xab414986a50d36 0x2de4006808900e2)) (q (w 0x145c0f6809f1e4e 0x18d475089b1046a 0x157a044c055001e 0x3d7435b8f2700ee) (w 0x7b400f8f1f1362 0x22403f80550c6a 0xab414940898a2e 0x145c0f6805f1e4e)))) (q (q (q (w 0x27e0078ea100aa 0x282c2b681570141 0x57c04f86a10e5e 0x145c02f8f1f16f2) (w 0x27e31a80550112 0x28612780a7181d 0x3c9c050809f0ee9 0x3c750851700be)) (q (w 0x1545be80710c6a 0x78c124409f846a 0x2eec5dc824d011a 0x1a8449986ad00a2) (w 0x57c3ad85eb0d4e 0x16243ee88a30f02 0x3c9c15680a1013e 0x18d478f8ea100be))) (q (q (w 0x8d40078b7d00e2 0x146044851700aa 0xab40f680770525 0x3a847ae86b71e4e) (w 0x14403f86351e3e 0x4c28b8055001e 0x17e02f807e80a3 0xe9c2df82471c59)) (q (w 0x114406780d910f2 0x1dd2044c51700be 0x1b42c4879902da 0x26c40598a4a80db) (w 0x2841e6806d02c6 0x3c9c156808900e2 0x7c31a81ed00be 0x145c0288055046a)))))) (q (q (q (q (q (w 0x9e1d5802680a3 0x1dd2028c0510025 0x1e6408880a702c6 0x27b400e405584a2) (w 0x17e49a803e803b 0x125401b408980e2 0x18544ed84291172 0x27b400e82ad03ee)) (q (w 0x1f2c50a80170f9a 0x763df87b3046a 0x1f342b9805f05e5 0x1c201bc43303ee) (w 0x1f2c50a8037003a 0x763df87b3046a 0x3cc26585c3016d 0x179c1568914806f))) (q (q (w 0x1f2c01b87cd00bf 0x396457a403783da 0x7b43e580370f16 0x28543d887b3003a) (w 0x14402682350f96 0x7fc044401d801e 0xde11a857305e6 0x3b0c47283a11015)) (q (w 0x20440ac874702ae 0x3c11a840f103a 0x4a43248790809b 0xdc40f85bd009a) (w 0x204440e8805081e 0x21a026c00f046a 0x284c16a8495148e 0x170c0ff8cc300e2)))) (q (q (q (w 0x3cd2043c23501e6 0x1ca434f8daf02ae 0x1c42de84330be2 0x8d4043807b106e) (w 0x21c0ab8dd0810f 0x1c2043c835046a 0x5c03d8837008a 0x20d441580870f26)) (q (w 0x1340078051046a 0x11c59e4087803a 0x1304267873b110a 0xdc04086ad00e2) (w 0x8d430482f303fe 0x11e0e48948806f 0x111404d80011485 0x337c02381f7181e))) (q (q (w 0x55c128800b0232 0x1bec34f82388017 0x7b400582511c6a 0x17c450400b82ae) (w 0x2e0f681590016 0x10cc0fb815700c1 0x10140fb404784a2 0x1c402388a10bce)) (q (w 0x7b411a80370016 0x4a4106400b84a2 0x144128800b002a 0x21c00e804d001e) (w 0x5670d88c88017 0x5c00a815713f1 0xde1558e2c802b 0x251c27a88ed00b5))))) (q (q (q (q (w 0x27e40af8761161a 0x5c4648ed11c36 0x2c44f80150f52 0x2e00e804d010e) (w 0x56005815d0039 0x3cc2e180311971 0x3c12023c00b00a2 0x3c240b186151696)) (q (w 0x4a440f8849183a 0x103c00a8791008e 0x8d4007881d100a 0x246200ac00b003a) (w 0x330c21d8a13013a 0x187411a876f1e6a 0xc46db404781e6 0x1ab44ab8daf014e))) (q (q (w 0x58c118804705e6 0x3cc2e181ff00e2 0x369a018c4eb046a 0x37443b78f35191e) (w 0x20dc03d807102c6 0xc409480ad046a 0x2c00a815d00a2 0xda018c00f003a)) (q (w 0x5743d482350462 0x2c00a8031106a 0x4c006800f003a 0x2afc1168d948017) (w 0x1db42148c171cea 0x202c3d8867500c6 0x5600580511022 0xba200ec02100e5)))) (q (q (q (w 0x51a018c24f1942 0x2ac53783ff00ae 0x2f421b831b157e 0xa9431880cf1e0e) (w 0x3c24d84bf0252 0x1c400a80de806f 0x8d433080f7006e 0x3c402800b00a2)) (q (w 0x207c408849b1016 0x56021880f002e 0x4a401b81a712a1 0x207c408849b097e) (w 0x2aa01bc00f100a 0x1e4635815f0852 0x202c00a803700e2 0x8d4408881f101e))) (q (q (w 0x1440058043002e 0x209408f804a802b 0x1ecc41588371052 0x5a40554037801e) (w 0x275c3c48059008f 0x224c72f866100ca 0x3c1c3e688a110e2 0xdc00a81ed00a2)) (q (w 0x12e00580170086 0x10a422b806300e1 0xe8c3ce8779008e 0x22143ec886107da) (w 0x7b411a88870f7a 0x13624d8be0808f 0x1c435681df1239 0xe8c03586a10ef6)))))))) (q (q (q (q (q (q (q (w 0x11c02687bf0abe 0x5c11a80370096 0x2c02885450086 0x33ca01bc01503da) (w 0x1ec023c0df0ac6 0x72406a404b805a 0x10da02bcb470106 0x11c78380570c62)) (q (w 0x2c00b8037005a 0x112437d405780a2 0x10a422b84f711f2 0x56400d80ab0736) (w 0x2f8402689d7008e 0x115c055401b805a 0xc43bd405982be 0x11c15681ed00b2))) (q (q (w 0xb402580570036 0x1440078015006e 0x560058043002e 0x11ac73a8c1700d1) (w 0x1ae4005401b9e0e 0x156a00ac01500a2 0x3c1c00a848d04b6 0x4c028800b0a8a)) (q (w 0x5622b804e8017 0xc63c183cb0f49 0xde005800f1315 0x12dc55985a70071) (w 0x2c37740398c16 0x3c00489b4808f 0x2c429404b8016 0x376c7368550809f)))) (q (q (q (w 0x55c028c3e10b0e 0x2c007802d0c16 0x1184606405784a2 0x1a7434f89330512) (w 0x944023800b1936 0x2c61a808f006e 0x15f41c3859280b3 0x44089827b0082)) (q (w 0x4600081590966 0x4401885871bb5 0x255c35682e9054a 0x3c0ce8c9b1bba) (w 0x2fc5ad81a701e6 0x15c00585190042 0x8d4128805900e2 0x13c0258047006e))) (q (q (w 0x142008c00b1686 0x86128800b001e 0xa943c180a70161 0xc4402a841d0b0e) (w 0xe45b3807100ea 0x8430584b71566 0x8d4128815d00ae 0x12c005850501e6)) (q (w 0x2d0c01b80470022 0x35ba008c0250016 0x37742ec8c9b048e 0xb3a010c0f3033a) (w 0xc6408876d014e 0x3e1c34e8df90ef1 0x10dc03880310042 0x15bc31f8d0d0afa))))) (q (q (q (q (w 0x10a41a0824704f2 0x17640698abf1ade 0x14ec0ce831d1bba 0x3cc00582350a32) (w 0x9400885451e0e 0x6c05a4021809e 0x3c1c2a28c8b06ce 0x8d40078021009e)) (q (w 0x302008c01101e6 0x11442878d0501da 0x3c1c2418507098e 0x9445a1401b8a8a) (w 0x447a2800b1c36 0x8602380370016 0x9600580111e89 0xcc2ae838d06bd))) (q (q (w 0xecc365847708ea 0x11041ba8b4f092e 0xef43138429087a 0x4b454d849b185e) (w 0xc61568053018a 0x2a6c2dd849501f5 0x2b1c011895b09e6 0x1b8c39889330062)) (q (w 0x1ab435786b30d42 0x30d45a182510bce 0x1a3a018c2ad046a 0xce42038497071e) (w 0xa240738c0d0766 0x14842dd86a11266 0x187c25284a91536 0x1ab435986b5092a)))) (q (q (q (w 0x179c5c2802312b6 0x30d45a1808f04a2 0xab4025803100e2 0x8d401b8047004a) (w 0x13c010852b0016 0x161c13787a48047 0xab4008815d005e 0x2c5478a9b006e)) (q (w 0x179c35686af0d42 0x12c01b80251686 0x8c0058021008e 0x5413c83588043) (w 0xe8c06f89dd123a 0x842a28f070a32 0x26d40088f45009e 0x2c377800f1316))) (q (q (w 0x1bbc0268a9b0116 0x3c7a2898b186a 0x8402780110016 0x69c2d5801c802b) (w 0x2a6c547851901be 0x262c61a86ef009a 0x2c00780151e8a 0x13c0108f070022)) (q (w 0x6e28c801a802b 0x5400d83531991 0x4402780210a8a 0x2e00782350016) (w 0x35c0d2811d01f1 0x2c62a40118346 0x6e58b8010802b 0x2c00780090911)))))) (q (q (q (q (q (w 0x26c06d40098032 0x203415683b90216 0x3c9c7ae86b70b82 0x4c00b80430196) (w 0x18d478f8015005a 0x170200cc01f10a6 0x32c2dd8f5d069e 0xb469f8f270086)) (q (w 0x1b400a8013002e 0x2400c801f10a6 0x1dc14b401981c2 0xab47ae86b70216) (w 0x3c7c00b8f270086 0x2400f88530c6a 0x3a404d8342803b 0x3d741d3805d0216))) (q (q (w 0x10c15680d90662 0x68c00b8f270bba 0x214c31a8015004e 0x7c00e800908a2) (w 0xab41c28f5c803b 0x5c0518f270086 0x17044298635079a 0x26c400f8019003a)) (q (w 0x2c0d287e68033 0x3c0d287e8803b 0x694071401f8016 0x25a010c00b001e) (w 0x7400f8021034a 0x64004801d8016 0x3a840018f1e8013 0x49c03f801993ae)))) (q (q (q (w 0x334180815900e6 0x68c28b800f0392 0x864298009002a 0x2e1a011c0ef00fd) (w 0x26fc78f8f27008a 0x6c0ab85c10c6a 0x55c00c4025802a 0x283a00cc00f004a)) (q (w 0x3c9c1e682ad0b7a 0x3c7508635137e 0x6600c80150036 0x3a8478f86b70005) (w 0x145c00780230032 0xe42980090042 0x6940058b771891 0x2ad200cc0030012))) (q (q (w 0x1114155849d0206 0x20043f9876b0f1e 0x5640d287e70fea 0x7c004800b02be) (w 0x126c4938d288043 0x3122011cd9d055a 0xe8401188030c12 0x1fbc3a287f3005a)) (q (w 0x69400587e70fea 0xc00f80190042 0x2c0218c488007 0x3c00f8ea08033) (w 0x10ec60e8f26803f 0x170404a82ab04be 0x214c31a8b87079a 0x5740b1800f0036))))) (q (q (q (q (w 0x7c00480030032 0x6427f8019034a 0xc0ae80088033 0xee401d8dd08007) (w 0x128c58d8d430766 0xb430488031b3a 0x104c3f98c490f1e 0x7c005800f0fce)) (q (w 0xee461885c08037 0x82458d8d4303ce 0x1fc79385bd0946 0x214c31a8f5d170e) (w 0x52400f81a50a2e 0x6400180090036 0xc27f88008007 0x44c07540038016))) (q (q (w 0x100c06b80110002 0x24001801d002a 0x1ad439885ae8003 0x2194033810d014a) (w 0x1b6437d86f30faa 0xee427985991512 0xf3400085c1015e 0x3c9c7ae8157055a)) (q (w 0x214c00b8b770d6e 0x7478f801f0c6a 0x6001800902ba 0xa5200ac01d0029) (w 0x21c4736886100ee 0x214c00b8b7713ae 0x202c43188251bb6 0x2ddc015400f801e)))) (q (q (q (w 0x214c2c48587002e 0x30c09581e7001e 0x400a8163034a 0x69478f80090006) (w 0x24001801502c6 0x3d403e8072801f 0x660d180d70022 0x275c7368cbb10c1)) (q (w 0x864429801716ee 0x13ac00c85c11016 0x21445e401b802a 0x2bc2c4801716ee) (w 0x642e0801b10a6 0x24000801509d6 0x3e78f800f0006 0x3446ee835b0b01))) (q (q (w 0x66400884510126 0x460018009002a 0x3d7425181030069 0xaac00b8b771e4e) (w 0x7c5c3863510a6 0x442e080090002 0xc00a81a5001e 0x3122001c0bb0003)) (q (w 0x600580010026 0x600081a50005 0x2c3f681a50bf5 0x71c000c0011076) (w 0x260fe80008007 0x2005c2a10001 0x1864000400f8546 0x4e14f80008023))))))) (q (q (q (q (q (w 0x200ac1bd0001 0x3240004017838a 0x6e06e80008033 0x200ecdb30001) (w 0x2fcc000401f8576 0x1e00380008043 0x214a000c03d0001 0x161c02440238006)) (q (w 0xebc61a80291892 0x39841c38146804b 0x2772013c17f0762 0x1c46248b4313ee) (w 0x14dc013850901e2 0x440028593004a 0x3c29e85470456 0x332417882751246))) (q (q (w 0x6c7738ddd003e 0xc00b80150046 0x7e0d38020801f 0x7600a801d0d51) (w 0x2a6c7a280991409 0x262c47586af0e62 0x2a6c05c8f44804b 0x23ac3578731186a)) (q (w 0x9c402040279316 0x1314143827b0466 0xa6048817102da 0x9e5a180271891) (w 0x1a1a015c0031e89 0xecc17685ef1eae 0x274435a873b11ae 0x2b1c37d86f10dea)))) (q (q (q (w 0x126c472844109ea 0x164c1cd8c351536 0x84c29585bd0566 0x5400e8ee71bba) (w 0xc01181a70042 0x262c01382510056 0x4c00285970052 0x3b9c6ee8091002e)) (q (w 0x440d38021002a 0x8c28c801d005a 0x3122010c003001e 0x845a140278006) (w 0x92010c003004e 0x844c5802580de 0x8c00e802d0022 0x31245a18003001e))) (q (q (w 0xfc61a40218006 0x94419187271266 0x10448440279316 0x5c42c983a706b6) (w 0x9c6244029898a 0x3122013c0710052 0x2d0c013898b004a 0x165c0108b9d0a7a)) (q (w 0xb400880050026 0x8c00e8ee71bba 0xc28c8017002a 0x2400f4005801e) (w 0x540118ee71bba 0x64001801b000a 0x14005802c800b 0x88a002c023034a))))) (w 0x8c002801b0006 0x8c00a80008007 0x3400c8003000e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h87 h88 h95 h103 h120 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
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
  have u85 := (R (R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95) u119 119)
  have u83 := (R (R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95) u119 119)
  have u81 := (R u83 (R u82 (R u65 Z859 65) 82) 83)
  have u19 := (R u83 Z917 83)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1271,Z2166,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1440,Z2309,Z3463⟩,⟨Z627,(R u98 (R u65 Z1694 65) 98),(R u80 Z2468 80),Z3774⟩,⟨(R u80 Z827 80),(R u98 Z1937 98),(R u120 Z2795 120),Z3934⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4065,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,(R u82 Z1316 82),(R Z2219 u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z518,Z4140,Z518,Z518⟩,(R u85 Z1493 85),Z2337,Z3589⟩,⟨Z653,Z1763,(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R u83 Z952 83),Z2020,(R (R Z2935 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4083,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u83 Z1369 83),Z2240,(R u127 Z3255 127)⟩,⟨⟨Z543,Z4160,Z543,Z543⟩,Z1532,Z2365,Z3639⟩,⟨(R Z695 u16 16),(R u98 Z1827 98),Z2656,Z3897⟩,⟨(R u87 (R u85 Z1053 85) 87),Z2091,Z2971,Z3973⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4104 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1414,Z2267,Z3385⟩,⟨Z565,Z1552,(R u127 Z2418 127),Z3730⟩,⟨(R u80 Z809 80),Z1886,(R u55 Z2712 55),Z3916⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),Z3013,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1280,(R (R Z2193 u47 47) u59 59),(R u127 Z3152 127)⟩,⟨⟨(R Z483 u2 2),Z4126,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1444,Z2323,Z3489⟩,⟨Z633,(R u98 Z1730 98),(R u80 Z2479 80),Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R u63 (R u55 Z2823 55) 63),Z3939⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,(R u82 Z1325 82),Z2223,Z3208⟩,⟨⟨Z524,Z4144,Z524,Z524⟩,Z1502,Z2343,Z3596⟩,⟨Z658,Z1780,(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u83 Z963 83),(R u120 Z2053 120),Z2947,Z3959⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4090,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1395,Z2250,Z3319⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,Z1536,Z2370,Z3651⟩,⟨Z724,(R u98 Z1837 98),(R u120 Z2680 120),Z3903⟩,⟨(R u87 (R u85 Z1065 85) 87),Z2097,Z2991,Z3978⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4108 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1425,Z2271,Z3424⟩,⟨(R Z590 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2430 u103 103),Z3739⟩,⟨(R u80 Z814 80),Z1905,(R u85 Z2736 85),Z3920⟩,⟨Z1242,(R u34 Z2132 34),Z3071,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4056,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R Z1287 u81 81),Z2198,(R u127 Z3162 127)⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,Z1453,Z2327,Z3496⟩,⟨Z643,(R u98 Z1736 98),Z2511,Z3835⟩,⟨(R u82 Z910 82),(R u55 (R u7 Z1968 7) 55),(R u120 (R (R Z2908 u88 88) u119 119) 120),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4074,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1334 82),Z2228,Z3221⟩,⟨⟨Z530,Z4150,Z530,Z530⟩,Z1513,Z2355,Z3616⟩,⟨Z664,(R Z1795 u103 103),(R u55 Z2606 55),Z3874⟩,⟨(R u18 Z982 18),(R Z2059 u103 103),(R Z2960 u123 123),Z3965⟩⟩,⟨⟨⟨Z353,Z4094,Z353,Z353⟩,Z1401,Z2255,Z3325⟩,⟨Z554,Z1541,Z2376,Z3703⟩,⟨(R u80 Z754 80),(R u98 Z1841 98),(R u120 Z2691 120),Z3907⟩,⟨(R u18 Z1087 18),Z2106,Z2997,Z3985⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4113 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1429,Z2276,Z3439⟩,⟨Z607,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z2457 u16 16) u47 47),Z3758⟩,⟨(R u80 Z818 80),(R u34 Z1912 34),(R Z2776 u56 56),Z3926⟩,⟨Z1256,(R u98 Z2148 98),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1302 18),Z2207,(R u127 Z3166 127)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,(R (R (R Z1473 u21 21) u31 31) u61 61),Z2331,Z3574⟩,⟨Z648,(R u98 Z1742 98),(R Z2539 u81 81),Z3848⟩,⟨(R u87 (R u83 Z948 83) 87),(R u55 (R u7 Z1977 7) 55),Z2912,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4079 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1363 u19 19) u31 31) u59 59),Z2232,(R Z3225 u128 128)⟩,⟨⟨Z536,Z4155,Z536,Z536⟩,Z1527,Z2361,Z3632⟩,⟨Z669,(R u34 Z1811 34),(R u83 Z2636 83),Z3879⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2076,(R Z2964 u123 123),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u80 Z397 80),Z4100,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1407,Z2261,Z3337⟩,⟨Z558,Z1547,Z2380,Z3719⟩,⟨(R u80 Z805 80),Z1866,Z2700,Z3911⟩,⟨(R u18 Z1095 18),Z2114,Z3004,Z3997⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1436,(R (R Z2300 u47 47) u61 61),Z3456⟩,⟨Z621,(R u34 (R u1 Z1668 1) 34),(R (R Z2461 u16 16) u64 64),Z3763⟩,⟨(R u80 Z822 80),(R u34 Z1922 34),Z2787,Z3930⟩,⟨Z1264,(R u98 Z2157 98),Z3113,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4049,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1273,Z2170,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,Z1441,Z2311,Z3465⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),(R u80 Z2470 80),Z3794⟩,⟨(R u80 Z828 80),(R u98 Z1942 98),Z2804,Z3935⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4066,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1319 82),(R Z2220 u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,(R Z1496 u95 95),Z2339,Z3591⟩,⟨Z654,Z1764,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u87 (R u83 Z960 83) 87),Z2026,(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4084,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1370,Z2241,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z544,Z4161,Z544,Z544⟩,Z1533,Z2367,Z3641⟩,⟨(R u80 Z700 80),(R u98 Z1828 98),(R Z2670 u56 56),Z3898⟩,⟨(R u85 Z1058 85),Z2093,Z2972,Z3974⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4105 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1421,Z2268,Z3412⟩,⟨Z568,Z1606,(R u127 Z2420 127),Z3733⟩,⟨(R u80 Z810 80),Z1898,Z2731,Z3917⟩,⟨Z1196,(R u34 Z2122 34),Z3015,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4053 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1282 u81 81),(R (R Z2195 u47 47) u59 59),(R u127 Z3153 127)⟩,⟨⟨(R Z484 u2 2),Z4127,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1445,Z2324,Z3491⟩,⟨Z634,(R u98 Z1731 98),(R Z2482 u128 128),Z3817⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R u120 Z2897 120),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4070,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1328 82),Z2224,Z3211⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,Z1503,Z2344,Z3613⟩,⟨Z659,Z1782,Z2594,Z3866⟩,⟨(R u83 (R Z967 u81 81) 83),(R u120 Z2054 120),Z2948,Z3960⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4091,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1398,Z2252,Z3321⟩,⟨Z548,Z1538,Z2371,Z3661⟩,⟨(R u7 Z735 7),(R u98 Z1838 98),Z2681,Z3904⟩,⟨(R u85 Z1069 85),Z2100,Z2992,Z3979⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z4109 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1426,Z2272,Z3427⟩,⟨(R u80 Z592 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2435,Z3741⟩,⟨(R u80 Z815 80),(R u34 Z1906 34),(R Z2747 u119 119),Z3923⟩,⟨Z1247,(R u34 Z2135 34),Z3087,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4057,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1288,Z2201,(R u127 Z3163 127)⟩,⟨⟨Z495,Z4132,Z495,Z495⟩,(R (R (R Z1469 u21 21) u31 31) u61 61),Z2328,Z3553⟩,⟨Z645,(R u98 Z1737 98),Z2525,Z3837⟩,⟨(R u82 Z912 82),(R u55 Z1970 55),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4076,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1337,Z2229,Z3222⟩,⟨⟨Z531,Z4151,Z531,Z531⟩,Z1515,Z2356,Z3618⟩,⟨Z665,Z1799,Z2623,Z3875⟩,⟨(R u18 Z983 18),Z2064,(R Z2961 u123 123),Z3966⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4097,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1403,Z2257,Z3327⟩,⟨Z555,Z1542,Z2377,Z3706⟩,⟨(R u80 Z757 80),Z1852,(R u120 Z2692 120),Z3908⟩,⟨(R u18 Z1088 18),Z2109,Z2998,Z3990⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1430,Z2285,Z3445⟩,⟨(R u80 Z610 80),Z1659,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3759⟩,⟨(R u80 Z819 80),(R u34 Z1916 34),(R u120 Z2781 120),Z3927⟩,⟨Z1259,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1303 18),Z2209,Z3175⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R u85 Z1478 85),Z2332,Z3575⟩,⟨Z650,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u87 (R u83 Z949 83) 87),Z2011,Z2922,Z3950⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R Z4080 u103 103),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,(R (R Z1364 u31 31) u59 59),Z2233,(R Z3226 u128 128)⟩,⟨⟨Z539,Z4156,Z539,Z539⟩,Z1528,Z2362,Z3633⟩,⟨Z671,(R u34 Z1812 34),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨(R u82 Z1011 82),Z2083,Z2965,Z3970⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u88 88),Z4101,(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,Z1411,Z2262,Z3339⟩,⟨Z559,Z1549,Z2381,Z3722⟩,⟨(R u80 Z806 80),Z1867,(R u55 Z2701 55),Z3912⟩,⟨(R u85 (R u82 Z1107 82) 85),Z2115,Z3007,Z3999⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1437,(R (R Z2302 u47 47) u61 61),Z3458⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),Z2462,Z3764⟩,⟨(R u80 Z823 80),(R u34 Z1924 34),Z2788,Z3931⟩,⟨Z1265,(R u98 Z2160 98),Z3117,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1274,Z2174,(R Z3123 u128 128)⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,Z1442,Z2313,Z3467⟩,⟨Z630,(R u34 Z1719 34),Z2472,Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R u63 (R u55 Z2817 55) 63),Z3937⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4067 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1322 82),(R Z2221 u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z521,Z4142,Z521,Z521⟩,Z1500,Z2341,Z3593⟩,⟨Z656,Z1766,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u87 (R u83 Z961 83) 87),Z2029,Z2944,Z3956⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4085,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1390 u95 95) u123 123),Z2242,Z3317⟩,⟨⟨Z545,Z4165,Z545,Z545⟩,Z1534,Z2368,Z3642⟩,⟨(R u80 Z713 80),(R u98 Z1829 98),(R u120 Z2678 120),Z3901⟩,⟨(R u87 (R u85 Z1063 85) 87),Z2094,Z2989,Z3975⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4106 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1423,Z2269,Z3417⟩,⟨Z575,Z1617,(R u127 Z2424 127),Z3735⟩,⟨(R u80 Z811 80),(R Z1900 u103 103),(R u85 Z2733 85),Z3918⟩,⟨Z1199,(R u34 Z2125 34),Z3016,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1283 u81 81),(R (R Z2196 u47 47) u59 59),(R u127 Z3154 127)⟩,⟨⟨Z488,Z4128,Z488,Z488⟩,Z1446,Z2325,Z3493⟩,⟨Z638,(R u98 Z1732 98),Z2488,Z3823⟩,⟨(R u82 Z907 82),(R u55 Z1961 55),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3941⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4072,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1329 82),Z2226,Z3212⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,Z1504,Z2345,Z3614⟩,⟨Z660,Z1792,(R u55 Z2595 55),Z3868⟩,⟨Z970,(R u120 Z2056 120),Z2957,Z3961⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4092,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1399,Z2253,Z3323⟩,⟨Z550,Z1539,Z2374,Z3670⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1839 98),Z2682,Z3905⟩,⟨(R u85 (R Z1074 u81 81) 85),Z2102,Z2994,Z3980⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z4111 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1427,Z2274,Z3432⟩,⟨(R u80 Z597 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2446,Z3745⟩,⟨(R u80 Z816 80),(R u34 Z1910 34),Z2753,Z3924⟩,⟨Z1248,(R u34 Z2137 34),(R (R Z3092 u59 59) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1290 18),Z2203,(R u127 Z3164 127)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3559⟩,⟨Z646,(R u98 Z1739 98),(R Z2537 u81 81),Z3840⟩,⟨(R u82 Z914 82),(R u7 Z1971 7),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3947⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4077,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,Z1341,Z2230,Z3223⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,Z1516,Z2357,Z3619⟩,⟨Z667,(R u34 Z1800 34),(R u83 Z2624 83),Z3876⟩,⟨(R u18 Z985 18),Z2065,(R Z2962 u123 123),Z3967⟩⟩,⟨⟨⟨Z372,Z4098,Z372,Z372⟩,Z1404,Z2258,Z3328⟩,⟨Z556,Z1545,Z2378,Z3716⟩,⟨(R (R Z776 u71 71) u95 95),Z1854,Z2693,Z3909⟩,⟨(R u18 Z1089 18),Z2111,Z3001,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1432,(R (R Z2297 u47 47) u61 61),Z3451⟩,⟨Z615,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3760⟩,⟨(R u80 Z820 80),(R u34 Z1917 34),(R u120 Z2782 120),(R Z3928 u103 103)⟩,⟨Z1260,(R u98 Z2152 98),Z3111,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4063,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,(R u18 Z1305 18),(R Z2217 u123 123),Z3177⟩,⟨⟨Z513,Z4138,Z513,Z513⟩,(R u85 Z1481 85),Z2333,Z3578⟩,⟨Z651,Z1746,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u87 (R u83 Z950 83) 87),Z2013,(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z249,Z4081,Z249,Z249⟩,(R (R (R Z1366 u19 19) u31 31) u59 59),Z2235,(R Z3227 u128 128)⟩,⟨⟨Z541,Z4157,Z541,Z541⟩,Z1529,Z2363,Z3635⟩,⟨Z681,(R u34 Z1813 34),Z2647,Z3895⟩,⟨(R u87 (R u85 Z1051 85) 87),Z2088,Z2966,Z3971⟩⟩,⟨⟨⟨Z406,Z4102,Z406,Z406⟩,Z1412,Z2265,Z3341⟩,⟨Z560,Z1550,(R u127 Z2411 127),Z3724⟩,⟨(R u80 Z807 80),Z1872,(R u55 Z2703 55),Z3913⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2116,Z3010,Z4005⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1438,Z2303,Z3460⟩,⟨Z624,(R u98 (R u65 Z1689 65) 98),(R u80 Z2465 80),Z3769⟩,⟨(R u80 Z824 80),(R u98 Z1932 98),(R u120 Z2793 120),Z3932⟩,⟨Z1267,(R u98 Z2161 98),(R (R Z3118 u123 123) u128 128),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1277,(R (R Z2191 u47 47) u59 59),(R u127 Z3151 127)⟩,⟨⟨Z472,Z4125,Z472,Z472⟩,Z1443,Z2315,Z3488⟩,⟨Z632,(R u34 (R Z1729 u2 2) 34),(R u80 Z2476 80),Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),(R u63 (R u55 Z2820 55) 63),Z3938⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4068,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1323 82),(R Z2222 u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,Z1501,Z2342,Z3595⟩,⟨Z657,Z1769,(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨(R u87 (R u83 Z962 83) 87),(R u120 Z2051 120),Z2946,Z3958⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4086,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1394,Z2247,Z3318⟩,⟨⟨Z546,Z4166,Z546,Z546⟩,Z1535,Z2369,Z3644⟩,⟨Z722,(R u98 Z1836 98),(R u120 Z2679 120),Z3902⟩,⟨(R u87 (R u85 Z1064 85) 87),Z2096,Z2990,Z3976⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4107 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1424,Z2270,Z3418⟩,⟨(R Z588 u16 16),(R (R Z1628 u31 31) u64 64),(R u127 Z2427 127),Z3737⟩,⟨(R u80 Z813 80),(R Z1901 u103 103),(R u85 Z2735 85),Z3919⟩,⟨Z1235,(R u34 Z2128 34),Z3017,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1286 u81 81),Z2197,(R u127 Z3161 127)⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,Z1447,Z2326,Z3495⟩,⟨Z639,(R u98 Z1735 98),Z2499,Z3833⟩,⟨(R u82 Z909 82),(R u55 Z1964 55),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4073,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1332 82),Z2227,Z3220⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,Z1510,Z2351,Z3615⟩,⟨Z663,(R Z1794 u103 103),(R u55 Z2600 55),Z3873⟩,⟨(R u18 Z981 18),(R u120 Z2057 120),(R Z2959 u123 123),Z3964⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),Z4093,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,Z1400,Z2254,Z3324⟩,⟨Z551,Z1540,Z2375,Z3697⟩,⟨(R u80 Z751 80),(R u98 Z1840 98),(R u120 Z2690 120),(R Z3906 u103 103)⟩,⟨Z1076,Z2103,Z2995,Z3983⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4112 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1428,Z2275,Z3437⟩,⟨(R u80 Z598 80),(R u80 Z1644 80),(R (R Z2456 u47 47) u64 64),Z3756⟩,⟨(R u80 Z817 80),(R u34 Z1911 34),Z2762,Z3925⟩,⟨Z1254,(R u98 Z2145 98),(R (R Z3093 u59 59) u64 64),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1297 18),Z2205,(R u127 Z3165 127)⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,(R (R (R Z1471 u21 21) u31 31) u61 61),Z2330,Z3572⟩,⟨Z647,(R u98 Z1740 98),(R Z2538 u81 81),Z3841⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u55 (R u7 Z1974 7) 55),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3948⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4078,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,Z1344,Z2231,(R Z3224 u128 128)⟩,⟨⟨Z533,Z4153,Z533,Z533⟩,Z1520,Z2358,Z3620⟩,⟨Z668,(R u34 Z1810 34),(R u83 Z2630 83),Z3878⟩,⟨(R u83 (R u82 Z998 82) 83),Z2070,Z2963,Z3968⟩⟩,⟨⟨⟨(R u80 Z394 80),Z4099,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1406,Z2259,Z3333⟩,⟨Z557,Z1546,Z2379,Z3718⟩,⟨(R u80 Z804 80),Z1860,Z2697,Z3910⟩,⟨(R u18 Z1094 18),Z2112,Z3003,Z3995⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1433,(R (R Z2299 u47 47) u61 61),Z3452⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3762⟩,⟨(R u80 Z821 80),(R u34 Z1918 34),(R u120 Z2783 120),Z3929⟩,⟨Z1262,(R u98 Z2154 98),Z3112,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1308 18),Z2218,Z3196⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,(R u85 Z1482 85),Z2335,Z3579⟩,⟨Z652,Z1751,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u83 Z951 83),Z2016,(R (R Z2934 u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨Z262,Z4082,Z262,Z262⟩,(R (R (R Z1367 u19 19) u31 31) u59 59),Z2236,(R Z3229 u128 128)⟩,⟨⟨Z542,Z4159,Z542,Z542⟩,Z1530,Z2364,Z3637⟩,⟨(R Z694 u16 16),(R u98 Z1826 98),Z2655,Z3896⟩,⟨(R u87 (R u85 Z1052 85) 87),Z2089,Z2968,Z3972⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4103 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1413,Z2266,Z3355⟩,⟨Z562,Z1551,(R u127 Z2414 127),Z3726⟩,⟨(R u80 Z808 80),Z1875,Z2706,Z3915⟩,⟨(R u82 Z1120 82),Z2117,Z3012,Z4007⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4121,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1439,Z2306,Z3462⟩,⟨Z625,(R u98 (R u65 Z1692 65) 98),Z2466,Z3773⟩,⟨(R u80 Z825 80),(R u98 Z1936 98),(R u120 Z2794 120),Z3933⟩,⟨Z1268,(R u98 Z2163 98),(R (R Z3119 u123 123) u128 128),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
