import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2575691 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123158187999296) (lf 90119) (lf 90119)) (lf 62125695688745) (lf 999917328870719638) (lf 3350935)) (node (lf 936836693155217544) (lf 66524816023593) (lf 14832738461) (lf 3244363)) (node (lf 7969822186296669536392) (lf 1728707) (lf 136355080093896) (lf 3391869)) (node (lf 106113677861009) (lf 1712209) (lf 134156727894194) (lf 639006))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 132504104607889) (lf 123709622509781) (lf 3473695)) (node (lf 12013756563) (lf 11584825526706189451290) (lf 1585320401323098192) (lf 3318163)) (node (lf 12550627467) (lf 56630151012359) (lf 130857051963562) (lf 9664503824)) (node (lf 88858040197222780681601030) (lf 123709085524113) (lf 138555110105330) (lf 15435874339))) (node (node (node (lf 106507) (lf 123159664394326) (lf 106507) (lf 106507)) (lf 4094074931) (lf 8265118743802991411352) (lf 3359023)) (node (lf 30238247673863) (lf 68723839311901) (lf 860261) (lf 3506535)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 16175194343) (lf 117657945423896)) (node (lf 1342104577679573002) (lf 133605092909203) (lf 136904768684216) (lf 133052584837166))) (node (node (node (lf 2080514055) (lf 16912449637) (lf 2080514055) (lf 2080514055)) (lf 101167352135830) (lf 120960373571738) (lf 3350935)) (node (lf 819738705199775878) (lf 1441187618913386528) (lf 1071984270166769830) (lf 3309941)) (node (lf 18143888220177) (lf 6241787981) (lf 1085498367919587504) (lf 10469621788)) (node (lf 1941681) (lf 16443449557) (lf 139104664395965) (lf 105565599039546)))) (node (node (node (node (lf 1597575) (lf 133053792796736) (lf 1597575) (lf 1597575)) (lf 35737416572945) (lf 48934106603545) (lf 3547567)) (node (lf 7674638256168252833928) (lf 136902151184567) (lf 139103322218701) (lf 3440975)) (node (lf 17044376608787) (lf 1646787) (lf 16040960171) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 62128917192783) (lf 2007157) (lf 15435874334))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 136904298930391) (lf 3195173)) (node (lf 29139004497941) (lf 102816351084699) (lf 12986944727638820388896) (lf 3473761)) (node (lf 51131384569883) (lf 127007083520135) (lf 1639378441399468108) (lf 136349106503696)) (node (lf 127005875298439) (lf 1008921229187940496) (lf 2039929) (lf 16912449571))) (node (node (node (lf 614411) (lf 133055269191766) (lf 614411) (lf 614411)) (lf 7852236853) (lf 14967087307) (lf 3522863)) (node (lf 47832446984211) (lf 12685107357) (lf 57731273252903) (lf 3244397)) (node (lf 1288047087694594070) (lf 14027399305) (lf 16040911023) (lf 131951596797976)) (node (lf 1532075) (lf 5973385299) (lf 207816020082746) (lf 105565330604086))) (node (node (node (lf 3154370571) (lf 138553901154406) (lf 3154370571) (lf 3154370571)) (lf 1515577) (lf 53332555767837) (lf 3473729)) (node (lf 31338296188951) (lf 869298094524989600) (lf 62129454243913) (lf 3424633)) (node (lf 53328528777233) (lf 14027432139) (lf 1990771) (lf 126454307012636)) (node (lf 1062952877965000844) (lf 16443416725) (lf 139104597278908) (lf 117660227125306)))) (node (node (node (node (lf 106662426919046) (lf 1597518) (lf 106662426919046) (lf 106662426919046)) (lf 11879702673) (lf 66526426882121) (lf 3490073)) (node (lf 5570224147) (lf 136352328261814) (lf 139103053652125) (lf 3277139)) (node (lf 32437673615371) (lf 1745097) (lf 16040878283) (lf 100065222246416)) (node (lf 352291) (lf 53331750395921) (lf 68727597867093) (lf 16912449566))) (node (node (node (lf 1122313) (lf 14362001486) (lf 1122313) (lf 1122313)) (lf 133603213631667) (lf 136903762043033) (lf 3162407)) (node (lf 117108525703317) (lf 846779546229620890) (lf 1013431976714698912) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 16980484301) (lf 10200834072)) (node (lf 126456052375686) (lf 63227757748243) (lf 1693419988130267192) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 131956428636256) (lf 13624500363) (lf 13624500363)) (lf 1396146674501828630) (lf 14832722075) (lf 3424565)) (node (lf 47832446984199) (lf 16980123837) (lf 1612345298024710182) (lf 3375473)) (node (lf 35736342749213) (lf 1663051) (lf 62129454063665) (lf 10469228572)) (node (lf 11745452171) (lf 5973385237) (lf 8389566525) (lf 117659958689846))) (node (node (node (lf 5301854215) (lf 136355683172466) (lf 5301854215) (lf 5301854215)) (lf 35737953558553) (lf 12839492372788570325020) (lf 3178821)) (node (lf 101715631349909) (lf 106115221553312) (lf 108807456308923179341512744) (lf 3539321)) (node (lf 53330676293657) (lf 14832771277) (lf 64329148424243) (lf 138548935098396)) (node (lf 96768768688294) (lf 1540279456911474710) (lf 1958111) (lf 131953878499386)))) (node (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 132503030849681) (lf 53332287332377) (lf 3391773)) (node (lf 12013707411) (lf 4094124083) (lf 1827031) (lf 3473751)) (node (lf 102814874558603) (lf 47834058006599) (lf 130857723248842) (lf 13087408144)) (node (lf 1368103) (lf 132506252353741) (lf 139104933028083) (lf 12885426211))) (node (node (node (lf 110511187435657) (lf 16107044942) (lf 110511187435657) (lf 110511187435657)) (lf 133053390700723) (lf 136904298930377) (lf 3326247)) (node (lf 30238247673875) (lf 35738222026781) (lf 13060808269526108487714) (lf 3342691)) (node (lf 121508719763613) (lf 7047159881) (lf 16980517101) (lf 105563317338136)) (node (lf 7046832169) (lf 118211795902611) (lf 136905641107641) (lf 123156980039726))) (node (node (node (lf 10537279629) (lf 15435874405) (lf 10537279629) (lf 10537279629)) (lf 101717107957911) (lf 14161633435) (lf 3506487)) (node (lf 118207768879239) (lf 35738222010417) (lf 131407143526567) (lf 3482023)) (node (lf 53328528793625) (lf 1663115) (lf 1657386792259289136) (lf 102265050841116)) (node (lf 1400973) (lf 14564368595) (lf 68727329366109) (lf 131953610063926))) (node (node (lf 1187857) (lf 35737953542169) (lf 15101304989) (lf 3342661)) (node (lf 119309428072601) (lf 680003) (lf 132506789404873) (lf 3277179)) (node (lf 123705863938201) (lf 14832738445) (lf 134706483716307) (lf 12482723870)) (node (lf 130853696299174) (lf 999917878962176198) (lf 3227907) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885729344) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 1777753) (lf 3449251)) (node (lf 936845489248239752) (lf 66524816023577) (lf 16980353181) (lf 3293515)) (node (lf 7969822190145161576584) (lf 1859779) (lf 136355549880520) (lf 3416479)) (node (lf 123705863905425) (lf 53331750412365) (lf 134156727763122) (lf 14362001438))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 136903762043093) (lf 3490079)) (node (lf 14161240211) (lf 103916399648939) (lf 1585320401323098144) (lf 3375457)) (node (lf 837755303000948874) (lf 98531217821732469624815622) (lf 1941613) (lf 126453501706256)) (node (lf 100617059360903) (lf 132505178546321) (lf 136355885498580) (lf 16107044899))) (node (node (node (lf 2885787659) (lf 14362124374) (lf 2885787659) (lf 2885787659)) (lf 7852171315) (lf 9150562459341049888920) (lf 3440943)) (node (lf 47832447000599) (lf 12953559227) (lf 893029) (lf 3539303)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 16175194287) (lf 123155503644696)) (node (lf 12550791339) (lf 16309182611) (lf 1024115) (lf 136351119769646))) (node (node (node (lf 3154370577) (lf 131956831289446) (lf 3154370577) (lf 3154370577)) (lf 828762948696850582) (lf 122059885199514) (lf 3375425)) (node (lf 963853893275631750) (lf 1441187618644951072) (lf 1071983720075411622) (lf 3342709)) (node (lf 35736342732825) (lf 7315529805) (lf 1085498367919390896) (lf 117658213859356)) (node (lf 1548429) (lf 14564368533) (lf 139104127525053) (lf 12482797626)))) (node (node (node (node (lf 1204363) (lf 136352327729216) (lf 1204363) (lf 1204363)) (lf 62126769446953) (lf 53332287348809) (lf 3244301)) (node (lf 1204243) (lf 136901614297241) (lf 123709890863261) (lf 3457359)) (node (lf 17044376608779) (lf 1679555) (lf 15906660555) (lf 9663922192)) (node (lf 1008911880453062808) (lf 53331750412305) (lf 68727597867123) (lf 16107044894))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 123709622509721) (lf 3227941)) (node (lf 46731190542357) (lf 103366643826858) (lf 123709890896033) (lf 3490145)) (node (lf 51131384569877) (lf 127008023044231) (lf 16980517101) (lf 138548129792016)) (node (lf 100067236438150) (lf 1080978823225868432) (lf 66528306077753) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 136353804124246) (lf 11476770955) (lf 11476770955)) (lf 93091568025198314593337364) (lf 14967087259) (lf 3277107)) (node (lf 30238650327047) (lf 16980091067) (lf 1612345848116297798) (lf 3309933)) (node (lf 1318945) (lf 15638143177) (lf 1974385) (lf 133051108442136)) (node (lf 1400971) (lf 6241820755) (lf 2072701) (lf 12214362166))) (node (node (node (lf 5301854219) (lf 133057014022256) (lf 5301854219) (lf 5301854219)) (lf 35737953558581) (lf 68725987057741) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 106115490054320) (lf 62129454243881) (lf 3449251)) (node (lf 53330676293661) (lf 14832738507) (lf 7852679267) (lf 131951865233436)) (node (lf 1433647) (lf 1761367) (lf 139104060407996) (lf 123157785346106)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 16174686383) (lf 48934106505241) (lf 3522841)) (node (lf 3422773267) (lf 136351858475160) (lf 9298167940976408625308) (lf 3342675)) (node (lf 10404224881745549475850) (lf 1745101) (lf 16040878251) (lf 102264245534736)) (node (lf 417827) (lf 62128917192777) (lf 68727597867061) (lf 11677319203))) (node (node (node (lf 84122371432583) (lf 15033172046) (lf 84122371432583) (lf 84122371432583)) (lf 133602945163411) (lf 136904298930389) (lf 3211559)) (node (lf 116558702747794) (lf 102816283967642) (lf 1013431976446263456) (lf 3228003)) (node (lf 88521223397525) (lf 5436416071) (lf 2072813) (lf 95667712540696)) (node (lf 7046766631) (lf 12470512450370236071954) (lf 1693419988130136120) (lf 13087653934))) (node (node (node (lf 1207006482650996746) (lf 133055940280416) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1396146674501730326) (lf 14967005387) (lf 3359031)) (node (lf 100615582834835) (lf 139101174472861) (lf 131407277777123) (lf 3408241)) (node (lf 53328528793629) (lf 1486229663507824650) (lf 1657386792527921232) (lf 10469269532)) (node (lf 12550758539) (lf 7852499029) (lf 8389501021) (lf 123157516910646))) (node (node (node (lf 5301985287) (lf 138554706460786) (lf 5301985287) (lf 5301985287)) (lf 66524816023607) (lf 15101305045) (lf 3227973)) (node (lf 101715094446217) (lf 1597507) (lf 108807751456828358694338600) (lf 3187075)) (node (lf 53330676293649) (lf 15906513101) (lf 7718330451) (lf 286750)) (node (lf 1071953480082866342) (lf 1540279456911376406) (lf 1949918) (lf 133053390143546)))) (node (node (node (node (lf 188423) (lf 1597541) (lf 188423) (lf 188423)) (lf 12953460881) (lf 66526963769417) (lf 3359007)) (node (lf 10403111059) (lf 4094124059) (lf 1843297) (lf 3490135)) (node (lf 10537361547) (lf 56630151028807) (lf 130857723248810) (lf 9664315408)) (node (lf 56628003282983) (lf 123709085556881) (lf 136905641320661) (lf 1597475))) (node (node (node (lf 109960827576454) (lf 16241279054) (lf 109960827576454) (lf 109960827576454)) (lf 133053122240658) (lf 123709622395033) (lf 3162411)) (node (lf 47830433718291) (lf 68723839311931) (lf 16309346531) (lf 3359079)) (node (lf 121506572181645) (lf 99135754527527676485877768) (lf 16175177933) (lf 10201096216)) (node (lf 7046897705) (lf 16309199059) (lf 136905574121688) (lf 11677769774))) (node (node (node (lf 112710479126669) (lf 16107044965) (lf 112710479126669) (lf 112710479126669)) (lf 100617327796375) (lf 122060556353738) (lf 3522871)) (node (lf 118209782161559) (lf 35737953509409) (lf 127008828350631) (lf 3506545)) (node (lf 35736342749201) (lf 1679437) (lf 132507057856721) (lf 105563585773596)) (node (lf 1941675) (lf 14832804051) (lf 68727329235005) (lf 133053121708086))) (node (node (lf 44533509398541) (lf 66524816023605) (lf 16980353237) (lf 3162439)) (node (lf 6789122479188201341064) (lf 811075) (lf 136904835915977) (lf 3309947)) (node (lf 106113677893777) (lf 8707854109071898132620) (lf 134706483716275) (lf 12885426206)) (node (lf 130853629149350) (lf 8191327264458147414166) (lf 3260675) (lf 13087801408))))) (node (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 62126769446959) (lf 53332287348821) (lf 3482023)) (node (lf 936845490254913676) (lf 94298575369917379513745432) (lf 139103322218709) (lf 3342667)) (node (lf 7969822190145161560200) (lf 696397) (lf 16040960227) (lf 3383707)) (node (lf 123708011454617) (lf 62127843434573) (lf 1099011914909499570) (lf 15033171998))) (node (node (node (lf 11208302727) (lf 16241279043) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 119311441764505) (lf 3522847)) (node (lf 14161436819) (lf 103916399648923) (lf 1585320401323032608) (lf 3408225)) (node (lf 1286173) (lf 127008023060679) (lf 68727060930637) (lf 131951059927056)) (node (lf 127005875364007) (lf 132506252353681) (lf 138554908754132) (lf 16241279011))) (node (node (node (lf 221195) (lf 126458199326806) (lf 221195) (lf 221195)) (lf 7852204085) (lf 9150593986187708924056) (lf 3457327)) (node (lf 30238650327059) (lf 106115557187741) (lf 958565) (lf 3309929)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 1958119) (lf 10201374744)) (node (lf 1433771) (lf 8929188018558074372242) (lf 1024059) (lf 138550143057966))) (node (node (node (lf 5301854225) (lf 133056342933606) (lf 5301854225) (lf 5301854225)) (lf 101167352037526) (lf 1810525) (lf 3408193)) (node (lf 963870386017198226) (lf 106115557105825) (lf 1908841) (lf 3252619)) (node (lf 53328528777241) (lf 5436448781) (lf 1085498367650955440) (lf 123155772080156)) (node (lf 1941693) (lf 16443482325) (lf 139104597410012) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 138551351017536) (lf 1597579) (lf 1597579)) (lf 62126769446929) (lf 66526963769431) (lf 3293455)) (node (lf 1812111379) (lf 136902151184537) (lf 139103322218653) (lf 3490127)) (node (lf 32437673631771) (lf 1745091) (lf 15906660523) (lf 9663963152)) (node (lf 1008911880453062800) (lf 62127843434513) (lf 66528306159701) (lf 16241279006))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3309861)) (node (lf 46732801187861) (lf 103366643826842) (lf 1013431976714764496) (lf 3514795)) (node (lf 85835946946058649289785356) (lf 963880284776317062) (lf 16175177933) (lf 85772107743256)) (node (lf 126456052433063) (lf 1728595) (lf 66527500640313) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 1499191) (lf 14832787659) (lf 3309875)) (node (lf 47830836371463) (lf 139100906021021) (lf 1612345848116297766) (lf 3342701)) (node (lf 18144022470681) (lf 14564270217) (lf 62129722695761) (lf 136349643374616)) (node (lf 102816082649227) (lf 7852433491) (lf 8389566573) (lf 13087719478))) (node (node (node (lf 5301985291) (lf 136355548954736) (lf 5301985291) (lf 5301985291)) (lf 66524279136309) (lf 53332555702301) (lf 3522881)) (node (lf 84628054252200188107210760) (lf 106115490054304) (lf 66527500754985) (lf 3473785)) (node (lf 35736342700049) (lf 15906480331) (lf 7852679251) (lf 133051376877596)) (node (lf 3288719399) (lf 48934106488855) (lf 1139544861982818492) (lf 12483076154)))) (node (node (node (node (lf 73735) (lf 14362894422) (lf 73735) (lf 73735)) (lf 106114751783057) (lf 66526426882073) (lf 3244315)) (node (lf 5570256915) (lf 136352328261784) (lf 1843423) (lf 3359063)) (node (lf 102814874558611) (lf 116561924391106) (lf 16040681643) (lf 105562780467216)) (node (lf 811043) (lf 53331750363153) (lf 112434528969722038816768052) (lf 12214255651))) (node (node (node (lf 110510650499207) (lf 827470) (lf 110510650499207) (lf 110510650499207)) (lf 133603213598867) (lf 123709622493337) (lf 3227943)) (node (lf 1237015) (lf 1548349) (lf 1013430876934635680) (lf 3260771)) (node (lf 121506840682651) (lf 7047028807) (lf 1941709) (lf 100065759117336)) (node (lf 3825606697) (lf 14430150867) (lf 1693419987324829752) (lf 11677581358))) (node (node (node (lf 9731940491) (lf 136354475212896) (lf 9731940491) (lf 9731940491)) (lf 1396146124410372118) (lf 14967005339) (lf 3424567)) (node (lf 118207768879251) (lf 16980091037) (lf 128108608643271) (lf 3441009)) (node (lf 18144022437905) (lf 1679563) (lf 1657386792527921200) (lf 95667980976156)) (node (lf 1450155) (lf 6241820693) (lf 8389500989) (lf 12214640694))) (node (node (node (lf 5301985311) (lf 138555109113976) (lf 5301985311) (lf 5301985311)) (lf 66524279136297) (lf 15101305037) (lf 3260741)) (node (lf 119309428007061) (lf 581699) (lf 108807751488355205353373736) (lf 3219847)) (node (lf 88521223381137) (lf 14027432077) (lf 7718199347) (lf 11677319198)) (node (lf 1071953480082866342) (lf 1540278906820018198) (lf 3162371) (lf 136351925076026)))) (node (node (node (node (lf 319495) (lf 15435874371) (lf 319495) (lf 319495)) (lf 16174817457) (lf 53332287234073) (lf 3408159)) (node (lf 12013723795) (lf 3959840811) (lf 53332555800657) (lf 3539287)) (node (lf 12550643867) (lf 56630687948871) (lf 130857723052202) (lf 117657408552976)) (node (lf 30239724199943) (lf 132505178579089) (lf 139104664576213) (lf 639011))) (node (node (node (lf 109961364447366) (lf 16643981390) (lf 109961364447366) (lf 109961364447366)) (lf 133053390676114) (lf 136904298930329) (lf 3244331)) (node (lf 30238650343447) (lf 35738221977629) (lf 133056343859394) (lf 3424615)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 16980484301) (lf 13087473688)) (node (lf 1400875) (lf 16309215443) (lf 136905574121656) (lf 126455514972206))) (node (node (node (lf 13758603405) (lf 16241279077) (lf 13758603405) (lf 13758603405)) (lf 828762948696850582) (lf 122060556353690) (lf 3211577)) (node (lf 118209782145171) (lf 1441187618913452080) (lf 1071984270166999238) (lf 3539313)) (node (lf 53328528793617) (lf 6241755211) (lf 132506789224625) (lf 10469531676)) (node (lf 1548465) (lf 16443416787) (lf 14020088509751603462204) (lf 136351656640566))) (node (node (lf 114910844559501) (lf 66524279119897) (lf 14832803997) (lf 3457353)) (node (lf 7969714099905612644488) (lf 1630403) (lf 136905372803273) (lf 3342715)) (node (lf 123705863938193) (lf 5436465223) (lf 134706483585203) (lf 548894)) (node (lf 1450033) (lf 999917878962176150) (lf 3293443) (lf 12885540928))))) (node (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 66526426882133) (lf 3514795)) (node (lf 936845490254913672) (lf 106115288719513) (lf 123709890928797) (lf 3359055)) (node (lf 1269787) (lf 11953940565911115726914) (lf 16040960203) (lf 83572547584016)) (node (lf 123708011454609) (lf 53331750412361) (lf 133605831098546) (lf 827422))) (node (node (node (lf 13355786375) (lf 16241942642) (lf 13355786375) (lf 13355786375)) (lf 30240126951443) (lf 123709622509769) (lf 3178789)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 1585320401054597152) (lf 3440993)) (node (lf 33537051025429) (lf 118210990497927) (lf 1639371844329701452) (lf 133050571571216)) (node (lf 127005338427527) (lf 1080987069898653896) (lf 138555110105300) (lf 16643981347))) (node (node (node (lf 352267) (lf 131955757547606) (lf 352267) (lf 352267)) (lf 4094074901) (lf 14967087315) (lf 3506479)) (node (lf 47830836371475) (lf 139101174472891) (lf 1892455) (lf 3342697)) (node (lf 2080595991) (lf 15638077641) (lf 1958063) (lf 126454038577176)) (node (lf 12550758539) (lf 1744981) (lf 942139) (lf 102266795671606))) (node (node (node (lf 5301985297) (lf 136354877866086) (lf 5301985297) (lf 5301985297)) (lf 100617260679318) (lf 68725987057749) (lf 3440961)) (node (lf 1253401) (lf 106115288670369) (lf 66528037642343) (lf 3375481)) (node (lf 35736342732817) (lf 7315628109) (lf 1085497268139327664) (lf 10469810204)) (node (lf 1941645) (lf 14832803989) (lf 139104597409980) (lf 12482887738)))) (node (node (node (node (lf 1597587) (lf 639043) (lf 1597587) (lf 1597587)) (lf 12953460911) (lf 53332287348761) (lf 3424537)) (node (lf 3422724115) (lf 105565532897432) (lf 139103053717661) (lf 3539279)) (node (lf 32437673615379) (lf 1679561) (lf 15906463915) (lf 95667175669776)) (node (lf 319523) (lf 62128917192781) (lf 66528306159669) (lf 16643981342))) (node (node (node (lf 891803995751907463) (lf 16913031292) (lf 891803995751907463) (lf 891803995751907463)) (lf 102816619585683) (lf 119311441666201) (lf 3326245)) (node (lf 86321931657363) (lf 103366643761306) (lf 1013431976714764448) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 1035937878814244998) (lf 1974509) (lf 10200793112)) (node (lf 126455515504774) (lf 47834460741651) (lf 1693419988130267224) (lf 105564793733166))) (node (node (node (lf 13624369291) (lf 126458870415456) (lf 13624369291) (lf 13624369291)) (lf 1396146674501828646) (lf 14832787611) (lf 3326259)) (node (lf 47832447049751) (lf 12953559197) (lf 1612345848116068390) (lf 3285391)) (node (lf 18144022470673) (lf 15638012041) (lf 62129722499121) (lf 138548666662936)) (node (lf 12550791339) (lf 6241853525) (lf 8389566557) (lf 12214452278))) (node (node (node (lf 3154370567) (lf 138554572243056) (lf 3154370567) (lf 3154370567)) (lf 35737953558569) (lf 68725987057693) (lf 3547567)) (node (lf 101715631349911) (lf 106115489988768) (lf 66528037642281) (lf 3506553)) (node (lf 53328528744465) (lf 13758980237) (lf 7852679219) (lf 136349911810076)) (node (lf 1360113478899417126) (lf 1540279456911474758) (lf 1139544861982818492) (lf 126456320278586)))) (node (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 132504104607919) (lf 66526963769429) (lf 3326235)) (node (lf 10403094675) (lf 1531963) (lf 15101321431) (lf 3424599)) (node (lf 10537361555) (lf 1630279) (lf 15235375275) (lf 9664225296)) (node (lf 1315106070263562274) (lf 62128917192721) (lf 112434676543674628493180980) (lf 12482723875))) (node (node (node (lf 110511187370119) (lf 15435874382) (lf 110511187370119) (lf 110511187370119)) (lf 102266796662930) (lf 136903762026649) (lf 3309863)) (node (lf 17044108140563) (lf 35738222026805) (lf 1859683) (lf 3309923)) (node (lf 103914386186381) (lf 5436416009) (lf 139104396091597) (lf 102264782405656)) (node (lf 3288670217) (lf 133605092925651) (lf 136905641238713) (lf 117659421818926))) (node (node (node (lf 13758472331) (lf 138553498501216) (lf 13758472331) (lf 13758472331)) (lf 101717107957927) (lf 14966939803) (lf 3473719)) (node (lf 100615582834823) (lf 1581121) (lf 128108608643239) (lf 3457393)) (node (lf 35736342749209) (lf 13758980235) (lf 1657386792527724592) (lf 100066027552796)) (node (lf 1548459) (lf 7852433429) (lf 8389369917) (lf 126456051843126))) (node (node (lf 9961448981879765155846) (lf 66524279136281) (lf 16980386013) (lf 3293509)) (node (lf 101715631349897) (lf 614467) (lf 136905372803303) (lf 3244411)) (node (lf 106113677893785) (lf 15906611405) (lf 13651113095330339110962) (lf 12214255646)) (node (lf 130853696299178) (lf 119311441748167) (lf 3187075) (lf 138550948364346)))) (node (node (node (node (lf 581639) (lf 15436636262) (lf 581639) (lf 581639)) (lf 16174686353) (lf 66526963769369) (lf 3440927)) (node (lf 14161207443) (lf 3959840795) (lf 53332555800609) (lf 3244381)) (node (lf 12550627475) (lf 47834057990151) (lf 129757540335786) (lf 123154966773776)) (node (lf 56628540203047) (lf 132506252353737) (lf 139104933028053) (lf 14362001443))) (node (node (node (lf 1138699) (lf 16912449614) (lf 1138699) (lf 1138699)) (lf 3825639475) (lf 136903761928345) (lf 3309867)) (node (lf 47830836387863) (lf 68723839311925) (lf 827491) (lf 3457383)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 1974511) (lf 10201186328)) (node (lf 1342097980609806346) (lf 14430134419) (lf 136905573990584) (lf 131953073193006))) (node (node (node (lf 2080514059) (lf 16643981413) (lf 2080514059) (lf 2080514059)) (lf 101167352135846) (lf 122060556288154) (lf 3359035)) (node (lf 118209782145159) (lf 1441187618913452064) (lf 1071984270166999206) (lf 3359091)) (node (lf 53330676293663) (lf 7315497035) (lf 1085498367919587536) (lf 13087506460)) (node (lf 1450125) (lf 14832836821) (lf 139104664527069) (lf 138550679928886))) (node (node (lf 792721505079361672) (lf 35737953443865) (lf 16980353229) (lf 3162443)) (node (lf 7969822190145161576596) (lf 1663171) (lf 131957033582792) (lf 3375485)) (node (lf 123708011454621) (lf 1504246261309063238) (lf 134156727894226) (lf 1597470)) (node (lf 35737416622121) (lf 999917878962077846) (lf 3326211) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a243bc3bd07f1 0x8343d748798986 0x81438a487b840e 0xdfa43dc87b0e1e) (w 0xd1418a487d8712 0x220643d855890ff 0x198c441c7050d75 0x186e382861a910b)) (q (w 0x22260a488878cc6 0x222e42784e710a9 0x1d22446c7050cc5 0x223e4368851083e) (w 0xb8c336c6090cd9 0x224e08382ac9123 0x199c44ac6eb0dd1 0x1ba437586d4912f))) (q (q (w 0x137244dc5591133 0x10bc18a489d8976 0x22863828640913f 0x1ba4451c6eb0d4d) (w 0x16cc453c4a7114b 0x22ae0af84a69153 0x1a8a456c4e70b5d 0x1c1437348af8c36)) (q (w 0x180c37485b29163 0x22d638286a29167 0x132c45bc8830dcd 0x197a45cc4e7115a) (w 0xe5c385465f8e0a 0x1a8431648bb8f16 0x22f618381970cee 0x190245fc6050d7d)))) (q (q (q (w 0x22c43294641911a 0xbfc1818518911b 0x230e1b4887e9183 0x16ca462c7050da1) (w 0x182431248c7914a 0x232637286c88c4b 0x232e0cb85290c56 0xc1c29488c90ce5)) (q (w 0x23260e781fa8a53 0x992466c19f03dd 0x1462467c0d70346 0x81417148d18af2) (w 0x1dd40e7877891a7 0x235e06c83fe91ab 0x1c7a440c4e71101 0x156246cc15f02b6))) (q (q (w 0x1b4417184a70b5a 0x422d6c6630d46 0x9cc12748db846a 0x154c46286ba91bb) (w 0x16d444c855491bf 0x238e10981f691c3 0xad444948e5838a 0x75c0ed85e69127)) (q (w 0x200423b880c91cf 0x23ae295855e91d3 0x12bc25883d91185 0x23b624a845f08ba) (w 0x150427b81a509bd 0x23c62cc858291df 0x16ea479c52b0a31 0x205400848f589fa))))) (q (q (q (q (w 0x23e635686aa91ef 0x23f625288fb8cd6 0x12ca47fc6d90d15 0x1ab43464901873e) (w 0x180e30186548d1b 0x4232ac8af0949 0xb82481c1170236 0x20bc008490591fa)) (q (w 0x24263fd8010920f 0x42485c8190021 0x121418a490d8fca 0x78417744898912) (w 0x244616885eb121f 0x191244fc425113d 0x3c09146458c0a 0xc0422d4913801a))) (q (q (w 0x1c14329491585fe 0x246644b85b2922f 0x94c48dc9170cc5 0x247e3038658923b) (w 0x1a5a490c62304a6 0x249630f89238dd6 0x1c1434a492787e6 0xfcc495c6e71253)) (q (w 0x24be301861e925b 0x1922498c7cd0021 0x248c34446098c12 0x24ce10782ee8c93) (w 0x9cc425493585a2 0xc5249bc7ff0fa2 0x10343ee493988fe 0x1a8a49dc7d30fa2)))) (q (q (q (w 0x1c0c380493d9252 0x181e30386228e03 0x1f4c400827310a9 0x24fe33883068c47) (w 0x18ba4a0c2d105dd 0x7ea300c1970c02 0x16642df462f839a 0x251609082ae9287)) (q (w 0xb0c17581d50555 0xab402682aa928f 0x252e47d82e09293 0x10024a6c3bf07f9) (w 0x14724a7c2fd0602 0x12ec28d4951839e 0x25560d281f892a7 0x1a8c4abc7050d0d))) (q (q (w 0x256e20183f292b3 0x158a4aec5990b75 0x22fc34c495f8a6e 0xb4410e82ee92c3) (w 0x25960ee82f092c7 0x1bac344496785da 0x6942a484e092d3 0x25b60d281fa92d7)) (q (w 0x17143c682310ef1 0x1dc24b7c7910b86 0x1da24b8c2bb0572 0x1f124b9c7ef0572) (w 0x138a4bac7550582 0x133a4bbc2fd0606 0x17c4317497989ce 0x25ee3d980108c5f)))))) (q (q (q (q (q (w 0x424bec94f0021 0xee41fe497f9022 0xd1c28043b9884a 0x1da24c0c5630ac2) (w 0x1da63f78789021a 0x260e069822f04c1 0x26161a2834b0ac9 0x1f0a4c3c6050dad)) (q (w 0x14724c4c7b7081a 0x16d24c5c1d703ca 0x80c171498d9132 0x1b7e38286de931f) (w 0x12a24c8c5630f15 0x70c0fb44a9914a 0x265637985f49327 0x265e0cb80030c4e))) (q (q (w 0x16ca4ccc4e50b61 0x107c2d9458d8b1a 0x17dc2fa80029337 0x94c44685b48beb) (w 0x9c4139874c8bef 0x267e13987ae933b 0x9dc2d949a18f56 0x266e13b899a9347)) (q (w 0x1342254c41f0952 0x181432b49a5833e 0x26a627385b4934f 0x1a1a4d5c52b0a35) (w 0x181433448c5918a 0x26b62c485e48c0b 0x17a2302c6050dad 0x179236bc589056a)))) (q (q (q (w 0x9cc3bd49af8a56 0x24e623d89389363 0xefc23149b388b6 0xf842d149b5823e) (w 0x26e648d8250936f 0x3541fd49bb85be 0x26b24dec00f113e 0x113c15749bf8a46)) (q (w 0x2706031871e889f 0x16242f449c38f0a 0x47c22e49c588ca 0x27260ee81f6938f) (w 0x269c35f49cb83ae 0x27361ee83c4934f 0x273e15a85230bd5 0x17aa4e8c19f049d))) (q (q (w 0xc0423149d387ca 0x139426549d585fe 0x19fe379867e93af 0x17a24ecc58b107d) (w 0x9dc40549db858e 0x277e1de846293bb 0xc524f0c6eb0d79 0xb420049e388ea)) (q (w 0xf7c18a49e58052 0x22c6458868693cf 0x157a4f4c0670ff9 0xf8418a45018a02) (w 0x1084213831493d7 0x27be21c831493db 0x16ca4f8c47313c5 0x13fc2dd49f3882a))))) (q (q (q (q (w 0x27de1ac846293eb 0x424fcc1af04cd 0x180c12849fb8e7a 0xc4ca867093fb) (w 0x160c41d4995860e 0x894114899693ff 0x28062f085a6844b 0x280e1fe83db095d)) (q (w 0xc52502c29305d9 0x8c4133439f873e 0x12cc1b884ae940f 0x282e11882b29413) (w 0x12ba506c2c3055d 0x1792507c4b1068a 0x9c43994a1187c2 0x252c2514a138f56))) (q (q (w 0x28561cb84a69297 0xff250bc6ad0db5 0xd5422f4a19877a 0x227c46b4a1b88fe) (w 0x28761f2857e91af 0x128a50fc3bb08ba 0x11dc2f44a21881e 0x100419f83fc9447)) (q (w 0x254e2a28952944b 0x289e0a4892507e1 0x28a62f2850b0afd 0x524515c8af0945) (w 0x277c22d810708ca 0x1172516c3bd0932 0x48a517c46306d6 0x522518c0a1054a)))) (q (q (q (w 0x8c42c34a33817e 0x61c1cd84b0946b 0x28e625d857e946f 0x168a51dc2c105bd) (w 0x246416f4a3d8afa 0x12bc0be83aa9233 0x28fe1898311095a 0x15fc27285890b5d)) (q (w 0x13dc2b24a4189ba 0xfcc49e84a69487 0x10ec21a8314948b 0x7f42728564948f) (w 0x292614182e30b6a 0xe7a219c43313dd 0x14ec18a439f8732 0x129a4c2c9850ac2))) (q (q (w 0x4340a449ef915e 0x107c45385b49497 0x103c49348a789ce 0x1cb2526ca33017e) (w 0x1462527c707029e 0x285c3554a518a62 0x13a41c98552942f 0x170c1de87c089d3)) (q (w 0x166c297850294a7 0x295e1ac852094ab 0x8da52cc4bb0be2 0x12ec52c858703a6) (w 0x262c1764a5b8016 0x25641bf4a5d8be2 0x247c34d4959894e 0x1c3a52fc251123f))))))) (q (q (q (q (q (q (w 0x262c4874a6180ca 0x88c128490f8be2 0x24be497825094c7 0x14bc4fa4a658292) (w 0x16f4134825094cf 0x196436084cb09ca 0x29a61f9869b0d5a 0x1cca535c2230f56)) (q (w 0xc7453584370186 0x299c20184230f6e 0x166c2bf8583096e 0x128a535c7bd0f56) (w 0xfcc0a986971146 0xc744c480cf0eaa 0x1ee43ba846508fa 0x126424a84610f6e))) (q (q (w 0x296c3de87b514d6 0x189451948a38f56 0x16244cd4a6d8d5e 0x27be4f7814894df) (w 0x29c62cd842314cd 0x29a2539c3890aa5 0x100c21b87330186 0x166c2c1822314ce)) (q (w 0x522534c7ab0f7a 0x29de0678a75924e 0x1dd253cc1070eea 0x240c3aa4a7b82b2) (w 0x240e3ba87b302a6 0x29e63db898914f2 0x29e453ec4950f71 0x12643db831d14d2)))) (q (q (q (w 0x13429084b70f56 0x1ef43da85f11146 0x28e453848a394b6 0x74c5054a5b8b36) (w 0x29c60e58a5894d3 0x1f1253cc387094d 0x118423d8a7f8b8a 0x1d52541c7ad1503)) (q (w 0x29a45414a8582a6 0x29343ba4a879146 0x10dc3dc873314f6 0x1ecc2cd8a670866) (w 0x1ef418e81070626 0x6cc0d04a7b94e2 0x1ab436084d10996 0x1a4c1d983ef0d36))) (q (q (w 0x17fc35086610c6e 0x33406380030bfa 0x1dd453a87930f62 0x1ed418e8107007e) (w 0x15a453e89890f6e 0x148425b824d078e 0x29c43de85f1009a 0xfc4818a7c807f)) (q (w 0x1edc54387b514f6 0x1cca01fc8a30932 0xd6401f41b382b2 0x161c28682b2807f) (w 0x228e3d98a8311b6 0x47c481c5c50f59 0x2842c1859d0f8a 0x1ecc01f80111146))))) (q (q (q (q (w 0x161c46d89029147 0x142c2bf859d0f8a 0xfe01f88a30f66 0x5c43d7828914b9) (w 0x41c52648a38296 0x1ee445184610eea 0x29ac3db87b5063a 0x10dc1ef87330f6a)) (q (w 0x166c52d8a670866 0x228e3de83130f66 0x1ccc3d7828714b9 0x240e0a5815902be) (w 0x143452dc98b0555 0xc1a52eca350462 0x3fc39946798cf2 0x299e2ce8a7e81ff))) (q (q (w 0x5d44c581e70289 0x194399870f0162 0x41c091844b149a 0x1c00285f11502) (w 0x297448187ad0eea 0xc742f887ab0eea 0x522481c7b50f6e 0x2976083811d150a)) (q (w 0x119423e8a850945 0x57c48787ae94d7 0x118408381490296 0x1bac351861f14d6) (w 0xfcc34a86970e0a 0x26244818775019e 0x29f43da87b7063a 0x1ef401f88a30932)))) (q (q (q (w 0x28d453387ac9147 0xb143aa49038afe 0x16cc2ee89a108de 0x1a5438286e70dfe) (w 0x33c15783f3056a 0x262448187ab046e 0x1ee43da8775063a 0x126424a84570f6e)) (q (w 0x166c2ce87c30f8a 0x143c2bf85870b12 0x148c3de88a30a16 0x137a37fc03f000e) (w 0x295426e88a3805a 0xfc37f84bb0afe 0xa0c3d7403f8be2 0x240e06d87328dff))) (q (q (w 0x139c26588b70b69 0x194a487c7bd0f7e 0x9442518653916a 0x299e1c084a494ab) (w 0x17ca46fc8df0995 0x2912535c57f0a0a 0x237a538c0c302e2 0x1a6a53dc4e70712)) (q (w 0x60c1d54a818d5a 0x14fc25684af1507 0x2a1e0c184b2950b 0x2a2638780650ee9) (w 0x17ca545c8af0291 0x19b451d4a8d8a0e 0x19bc32d4a8f8d5e 0xfe401583fc8cb7)))))) (q (q (q (q (q (w 0x116c1f28a6a9523 0xfe01f8a8d007e 0x29ae2a98a170941 0xfe2549c65b04a9) (w 0x155a54aca91065e 0x10a44fa4a978712 0x2a6e21484ac9533 0x97c1308029035d)) (q (w 0x2a7e29a8314953b 0x27d201fc7b3007e 0x3a407f4aa187ba 0x3fe29f85f281d3) (w 0x2a82551c0cf0291 0x1cca550c3150866 0x1bcc3384aa58306 0xc52338c3070d62))) (q (q (w 0xbbc3d74aa78776 0x2a9a554c14b02be 0xfe01f87b30a6a 0xfc2555c4e70995) (w 0x17ca556c6a71246 0x19cc1834aaf8a8a 0x137c016832c8ce7 0x140c26e4ab189ba)) (q (w 0x2ad62d385809567 0xb7a55bc4f70b75 0x16642f24ab992ea 0x6ce0d987749577) (w 0x2af63d9801101aa 0x10043ba80b51459 0x1ecc54a8403065e 0x2b0651d87ae957f)))) (q (q (q (w 0x2d405e8a070f55 0x27943d68775145a 0x2a542018abf0b8a 0x10c439981650f66) (w 0x1d543e287b3152a 0xd5422d84811272 0x2a52516c7b3062a 0x1ecc51687b90852)) (q (w 0x54c32a4a2d8932 0x1eb43ba80cf14ba 0x1d543da83890b8a 0xd5422d84650902) (w 0x1efc3d98315145e 0x116a55fc7ab0f6e 0x1ee4561c35508ea 0x1ecc18a8abf158b))) (q (q (w 0x24e455d4abf945a 0x2afc564c7c5158f 0x98255fc03f0f66 0x2934399828b01ae) (w 0x8c4008877502a6 0x17143d68121023e 0xc5451781070f6e 0x1d543da831d0f66)) (q (w 0xc541aa845b0902 0x1ef451687b70f66 0x1ecc18a8ac5157e 0x28b601f87b31592) (w 0x2afe1f980bf0e65 0x2b161f9893d0941 0x1714565c1c90f59 0x1ecc18a83550a3a))))) (q (q (q (q (w 0x2b2451685f1007e 0x1112516c7b3007e 0x2b261fc840101b6 0xc6c33bc677060d) (w 0x12dc31684cb0d42 0x164c0da857f032e 0x16d42ac85890b22 0x1bbc36086db115a)) (q (w 0x139c25086ab0d5a 0xd5422d431b8712 0x100c18d8465159b 0x1ec43dc87b5152a) (w 0xd6c3de87bb0f26 0x1f0c3df87b3062a 0xa0c3994acf945a 0x2b4e2d3857e95a3))) (q (q (w 0x2b3a56ac9e504c9 0x2b3e3d983151586 0x1ee43da89890635 0xd5422d846508ea) (w 0x1eec3c987b1159e 0x1ecc18a835b0f7a 0x2b3e51687c30f7e 0x1a8c25084650bc9)) (q (w 0x22e435d85890e0a 0xe243de84e70996 0x11944d64ad78f7e 0x1b9c25088ad135b) (w 0x58c16f4ad98d46 0xd544d94adb8506 0xc5456787c515bb 0x105c2944acf8f66)))) (q (q (q (w 0x1b4456c85530836 0x1f1427387bb0f62 0x2b7e45285ae95b3 0x179c23285890942) (w 0x54c2514ae18bd6 0x2b642ec84a095c7 0x22e435d87050d46 0xc741c484cb14f6)) (q (w 0x14643da8989096e 0x1edc24a83550f72 0x139c56785f10932 0xfc3df8a2d0f86) (w 0x1ecc18a835b0f7a 0xff406a8732945b 0x1dd2567c403083e 0xe745304ad982be))) (q (q (w 0x2b940ea856295cb 0xd5428e87b50eea 0x1ecc18a8a2d0a7e 0x8843874a2d807e) (w 0x2b960af815d0f5e 0x27d4573c3df08b5 0x118a574c53f0a22 0x11ec55d4aeb8242)) (q (w 0x15fc57485f295db 0x1eba574ca2d0b36 0x5645224aef85a2 0x10dc3998af1817e) (w 0x1efc4fa83890806 0x275a579c7bd063a 0xe04356855f0d82 0x5641f98a450d36)))))))) (q (q (q (q (q (q (q (w 0x100c21b8733017e 0x275e06782508d37 0x17143d682310f56 0x1afc36c86570446) (w 0x16fc27282690996 0xc74579869b0b76 0x1edc3dc87b50eea 0x2bb424c84950f8a)) (q (w 0x160c25b8ae90be2 0x1ef401f859b0afe 0x14fc280469b945a 0x21f445888ac95d3) (w 0x9a405a80e89163 0x1b9c34c85b307e6 0x1a2c0a587050db2 0xe041bf89590d0e))) (q (q (w 0x22c43df853f0a02 0x2a543db8989063a 0x1ecc22d83510f6a 0x1ef434d87c3007e) (w 0xf941f483e10b12 0x1ecc54a40e9945a 0x2fc49685ae8d17 0x1dd418e84e7082a)) (q (w 0x2a143da87bf0e66 0x1a2c3db85f30a7e 0x1f0c18980e90f72 0xf842c487bd0d36) (w 0x29aa074ca2d07ca 0x144422d468b8a4a 0x17cc1ef857f125b 0x1282542c0e9145a)))) (q (q (q (w 0x11cc3dc89890712 0x1c14351845b08ca 0x139c18e84cb0d76 0x1ed454a87bf0f6e) (w 0x1ef43d9853f0a22 0x12dc34d87c3145a 0x3a654280e90afe 0x17ca542c47b0bc9)) (q (w 0x2a3c25140e981d2 0x1ef455587be951f 0xc6c1c4868a95db 0xa0c481431b89ce) (w 0xb7a345c7af1342 0x22e2481c5b5112e 0xc7418d8a7b0bb2 0x21f44b486bc8637))) (q (q (w 0x179235ec7bf15da 0x2982242c59d090a 0x2b5c3e248b9874a 0x1e4c3d887bf0636) (w 0xc742bf84b70f76 0x17943e249698f7a 0x22d645a86ba94c3 0x14041d4821f1301)) (q (w 0x1ee44c4896915af 0x1f0c18987b5092a 0x1a6c07487b70be2 0x14624b4c03f145a) (w 0xc6c45884b706a2 0x2b5c3df431b863a 0x1e4c3d887b50636 0x26242f887bd0f76))))) (q (q (q (q (w 0x16743e284950f72 0x3a43db89690b12 0xfc51683130f86 0x2b944c0431b8d36) (w 0x3a424c831a8d37 0x12c41ef84b281d3 0x1bbc2e688ac8637 0x29ac25086ab0d5a)) (q (w 0x1aae24485e48b9b 0x17ca4b4c31d10f9 0xd5418a4a2d892a 0x3a42a28a2c95af) (w 0x262427285ae95e7 0x2bd63e187b31562 0x2a4457bc09d0021 0x1b9c57a849907fa))) (q (q (w 0x1ed443e86870e0a 0xc5c3df83510f66 0x129a343c0511566 0x1a9c55485630702) (w 0x1dd437486eb03aa 0x17cc24c898915ea 0xf842cd868703ae 0x161c2bf85890f72)) (q (w 0xfc25d851912a6 0x2b5c57980e90a8a 0xfc25d85190f66 0x157a074c0e90a8a) (w 0xeec074468789ee 0x2bce3d989e30dd3 0xe041cd81851101 0x105425684af0e66)))) (q (q (q (w 0x1b4434c83ef0806 0x1aec35f87050db2 0xef43db831d15da 0xeb4374831515e6) (w 0x12dc3da85f10f7a 0x14fc3df87b301d2 0x2fc0a681488d77 0x1eb408e87750eaa)) (q (w 0x117c08386bf8b8a 0x1a5c375861f08ea 0x1edc399831d07de 0x2a645508403087a) (w 0x1f1435d87c313ea 0x1ecc2bc85110d56 0x1ef407483ad007e 0x1aee29f87b50be2))) (q (q (w 0x2462374c92b07dd 0x29fc3d64a998506 0x1ecc2be82a90d56 0x984014825e94ff) (w 0x12b41cd8a889543 0x1afc3994af388ea 0x1f0c2cc843d0f8a 0x1bac373861f115a)) (q (w 0xfbc34a86970e0a 0x16042c48af30806 0x147c22f810714fe 0xc5418e835508ea) (w 0x1ecc1de83bb0f6e 0x1ef407483ad007e 0x14fc3df87b50be2 0xc0c25e46958d76)))))) (q (q (q (q (q (w 0x1a5e04c80b2897b 0xf12196c2fd0659 0xbf419743c58602 0x1aee17f88c2865f) (w 0x273235fc49913bd 0xf9450047058602 0x273624b8a9a9187 0x13c20dfc191037d)) (q (w 0x13142cb44f18982 0xc8e17a83228b2f 0x7021a9c2f706a5 0x130427941918322) (w 0x13ce26084f48383 0x8b227ac4c50b29 0x63c0d0422d8326 0x149e26185268343))) (q (q (w 0x12e21d9c2f90765 0x3541dc44b9832a 0x16562a188e48773 0x29c2472c487147d) (w 0x17f400149df881e 0x17fe2ff80028bfb 0xa2fcc5f90005 0x189c0cb40038bf6)) (q (w 0x189e31481968bf7 0x65a314c62b032d 0x194412541978c5a 0xc1e33a83068497) (w 0x172219dc67d0675 0x1be42e4462b8dee 0x194637d85c88c5b 0x18622e4c6fd0b91)))) (q (q (q (w 0x1bac30746198e06 0x92e375824a8c1f 0x184219dc6d90675 0x19bc30946118d5a) (w 0x19be37986b08c27 0x18c233ac6f30cf5 0x1bcc31d46318de6 0x189e37a86268c77)) (q (w 0x18d233dc6e50d65 0x1b942fc46358dca 0x18a637286288bf3 0x1ad2339c6e50ce5) (w 0x1b3c001467d8d9e 0xc1e36783068007 0x1a0a306c6a10c19 0x1a842fe46838d42))) (q (q (w 0x19de35086768bfb 0x18e230bc6610c2d 0x198432746398cc2 0x17fe33085fe8c9f) (w 0x12e625f82fb0971 0x4225fc3dd1479 0x1e6c00846618606 0x1ab617980108d43)) (q (w 0x42358c81b0021 0x207c00846b38efe 0x1b3e41380108d6b 0x4236cc8230021) (w 0x20ac00846e58ebe 0x1bce38c80108dd7 0x132a37ac1591499 0x1ecc55346f792c2))))) (q (q (q (q (w 0x101c33b46f981d2 0x1ba445644078822 0x1a5634a8a2c8823 0x8da374c3550a31) (w 0x2abc34a46fb8352 0x96411b4695892a 0x1c0e16c85b08dfb 0xb7a3cdc025035d)) (q (w 0xa0c171481b8572 0x1c04f89f8903f 0x280633682e0904f 0x1932516c1871511) (w 0x24ac1f84a3d8bfa 0x196c1284a3f8b66 0x28761ed8a1c949b 0x29c62c083dd0b0d))) (q (q (w 0xb8253fc5410be5 0xbba54dc87b12ea 0x6a41324aa7859e 0x2bd62ff86b895e7) (w 0xe6c57cc17d0961 0x225c2da4afb8916 0x139457fc2e315fb 0x2c062b1855f03fa)) (q (w 0x1382581c5ff0d25 0x6a44bd4b058332 0x2c2616385ea960f 0x1172585c1570ee9) (w 0x2c361f88107075a 0x1002587c0bf144d 0xc5c1bf4b118656 0x2ae63368ab89627)))) (q (q (q (w 0xc5251fc0c3147d 0xdfa58ac7b308e6 0x1462462c553118a 0xf742f44b178a46) (w 0x2c4e58983f89633 0xfc258dc1db0a41 0x148c2a94b1d8186 0x28fe13b8a3e963f)) (q (w 0x16ca590c6770d89 0x19b437382df0dae 0x1b2a591c69d1252 0x1cca293c5270cee) (w 0x25ea365c4151506 0x2a0e1fe8a910136 0x2c9622d845d009e 0x1ecc18a8b27876a))) (q (q (w 0x22ca594cb15092a 0x28cc587861f0ada 0x1a745918ab89167 0x41c22e83ad07e2) (w 0x1ccc05f82831166 0x61c0c187750f5e 0x1ecc18a83ab11ca 0x1b2c0a586950f82)) (q (w 0x12bc2568b290f6e 0x1b2e3e18b15092a 0x12b43da88b90ee9 0x2ae62e387ac9173) (w 0x125458a88b90d95 0x288c1638ab88d97 0x1dd255cc5c30f8a 0x41c1418b0b1166))))))) (q (q (q (q (q (q (w 0x2c2c55c87ae9617 0x2ae6201849508ba 0x1cca585c5c30f89 0x10d41f087b71572) (w 0xc54365842107b2 0x1f043e18b150f66 0x3644bd46cb8d2a 0x1a341bf49bd937a)) (q (w 0x1d54169813e9573 0x2cae29288bc9653 0xbba596c2b505d9 0x2cc610e8b2f8586) (w 0x1792599c495095d 0x2cde2cf8b358a66 0x2c2a59cc1070291 0xc5458a86cb166e))) (q (q (w 0x1b2e34a87c10f66 0x1582585c59f0bc9 0x18142ac4b158a5e 0xc742654b3785c6) (w 0x16242c58a609677 0x209e052882694c3 0x1ebc43d881f0e65 0x5f40a5817f02f2)) (q (w 0x2cf6272855e903f 0xbb259fc5a30bc9 0x1ebc39982d3050e 0x252a5a0c15f02b2) (w 0x7c1914b4382d6 0x6ee0dd84f0968b 0xc52278c2df0f5d 0x17ac5a3c48f0922)))) (q (q (q (w 0x57c3aa87af05a6 0x1eba5a4c7b302a6 0x156456c81fd1282 0x25061c484e7094a) (w 0x28425a5c0950bfd 0x2d3659f8a1187be 0x16c25a7c17105bd 0x13be2778559036a)) (q (w 0xbba5a8c4f909b9 0x1d541698b538442 0x5bc0b287af0e1e 0x1d525aac14b02e2) (w 0x2d060a581531682 0x2d5e1a0833d0abd 0x2d662b183470ac1 0x22725a2cb4506fd))) (q (q (w 0x8842b2489d8a8a 0x2d7625d8ad296b7 0x15145afc4bb0a31 0x16d4122859696c3) (w 0x1ac2ff4b638b5e 0xd741bf4b658cf2 0x87c1d44b6786c2 0xc4c29f855f0ac2)) (q (w 0x16bc2728b3f0622 0x2da63e185e50b12 0x17fa5b5c1a109a1 0x2db61bf80490036) (w 0xfbc1f980910765 0xecc5b6869296df 0x2461f783f30122 0x2dc601f84f91139))))) (q (q (q (q (w 0x14ac2f581d712a5 0x3a4198830696e7 0xfbc5b783ad0d22 0xc1e3e087b10f76) (w 0xf0c348c32912f5 0x87c3874b75913a 0x2dde1c0838b0ac6 0x129c5bcc16b15dd)) (q (w 0x19cc34f847116ee 0x11c63e287b10f76 0xcec27281dd0ac1 0xfcc05a80fd0062) (w 0x52c5aa87330632 0x1dd2018c387094e 0x11c41b084a71692 0x1bbc49488f90062))) (q (q (w 0xfa418886e70dda 0x179459f8b6907c2 0x126c3e2852b0bd6 0xc64c487b708ca) (w 0x6ee2d781bb0b65 0x16ba19dc50b08c1 0x2a0a238c5530bb2 0x11741ac8355113e)) (q (w 0x176624c87b308b6 0x17ca34fc52d0dd1 0xf8459346e98932 0x126429589af167e) (w 0xdfc0248352964f 0x2d561b780809693 0x6ca475c53f11d5 0x2c420d9cabd01b2)))) (q (q (q (w 0xd9c2944abd81be 0x146a1b3c4e70aa6 0x14fc29585eb03ae 0x1ec43dd83670f7e) (w 0x12f43e284650f86 0xef45924529898e 0xd5437c4b118932 0x2dc427c8b5f164b)) (q (w 0x2043874b71913a 0x25ec1c5814b0096 0xcf419484a10946 0x248c01f86a70686) (w 0x11341f78b5f0a42 0xc5c25d83ad0786 0x2dee1bc80808097 0x2df635f811b0925))) (q (q (w 0xb7c5bfc8fb0945 0x2d7418880e89703 0x22741a583f89707 0x2df25c2c0e9064a) (w 0x3a41ac830f0622 0x26f41fd4b7d877a 0x17641928938937b 0x176624c87b307f2)) (q (w 0x28625c3c11b0d7d 0xc645b24b8981b6 0x4c4f78959018e 0x25ec234846d02a6) (w 0x47408f87550eea 0x11741a88359020e 0x1ec43dd846508b6 0x260c5834b8b8f26)))))) (q (q (q (q (q (w 0x27de09089f6960f 0x13825c6c5c70f5a 0x16bc13484e5160e 0x2c1446e4b8f8b66) (w 0x16cc2da856f09ca 0x117a582c7ab1342 0x2e4e0908b9186b2 0x2c163d785451609)) (q (w 0x22541f7856d1159 0x2e5635186a71252 0x1a642b588bf15d9 0x2e2c1d683ef0822) (w 0x1efc1c48b950942 0x2abc3de831d01fe 0x1eb44c487b70f86 0x2dda5c5c7c10b8e))) (q (q (w 0x2cfa5bbc52b0be2 0x17c42328031078e 0x1f042e187c50a56 0x2e5e0e4851c8063) (w 0x22545b48b998892 0x2ddc01884a10d4e 0x1f144c4849b0a56 0x1f042e387ad0b86)) (q (w 0x1eba018cb8b0be2 0x22ac0a58b699222 0x14cc5304b77894e 0x1182530c5c30f8a) (w 0x2e3a5cdc12106b2 0x2e762e387ad14c2 0x17ac230850f055d 0x2c1406782c714ba)))) (q (q (q (w 0x170c3e28b9d0f56 0x2c162e387ad1736 0x2d245cecb6d0d09 0xfcc5b383b1173f) (w 0x2254582831707de 0x189432d89571252 0x2ddc35786a30d4e 0x1f143c987b108ca)) (q (w 0x9925d0c3890b86 0x1eac2d98269160e 0xfbc05a80cf0ada 0x2e6c5828317158a) (w 0x196c31285c70f5a 0x225435189290d5e 0x1372582c4a10d4e 0x154c15784e50a1a))) (q (q (w 0x2b2a583c5230bc6 0x1f14583851d0b8e 0x1f042e387ad0b86 0x98434b81009597) (w 0x15b43d585b304d2 0x2b141f780b5019e 0x2b2c18b833f0686 0x24e424184490896)) (q (w 0x261c44a8b0508f6 0x1a8c35486a71252 0x1f0c3d98ba10942 0x170c3e289890f6e) (w 0x2e2c3ba85f10f82 0xd0e01887bf0712 0x13bc2d9827d0bf5 0x1142b683b10bea))))) (q (q (q (q (w 0x24a44c3889507e2 0xc7c35186a90d4e 0x56452289ef094e 0x15da13ec389017e) (w 0x148415984b70446 0x1eac5308b8f03a6 0xfc41f780cf062e 0x1a9c49486df112a)) (q (w 0x114c22a8b770d46 0x1ccc1a183ad088e 0xc43df838904fa 0x1f0c3c987b10f76) (w 0x170c3e289890f6e 0x17c43e085c70f5a 0x2cfa018cb8b0eea 0x140428c83110892))) (q (q (w 0xe041c487bf0a56 0x256213ec4bd0be2 0x14ac34d851906a2 0x12842328b76863f) (w 0x9f418f87bf172a 0xc43de84bd063a 0x1f0c5c585f10eea 0x170c3e289890f6e)) (q (w 0x33c3ba40318f82 0x117452e877484fb 0x24a413e83f1075a 0x9f635786a30c4a) (w 0x1a4218fc56d07e1 0x2d7c290803f03a6 0x1be21a1c5450976 0xd0c1aa83590d22)))) (q (q (q (w 0x2e0c2e283c30f5a 0x15145b88b730f8a 0x13be58d8b5e8687 0x15de2a285018976) (w 0x173c1f8892b0b5d 0x9f43ba84a1019e 0x138c27281a90f56 0x1be44bd8329113a)) (q (w 0x15dc229835506b2 0x17141d683c30f5a 0x1edc3e187c51706 0xe242a284bb1312) (w 0x9f601883430f7e 0x22722fac32909c5 0x6a42fa469189ca 0x12ec119897b0beb))) (q (q (w 0x2ca43d746df8a8a 0x129c455814b02a6 0x21f418b8a409257 0x1a8c3538957112a) (w 0x26423083511256 0x161c1c485450142 0x134230492b8976 0x8dc36f8a5906b2)) (q (w 0x12ec07485871256 0xc5c34846df8eea 0x24a44c383ef0aa6 0x2d7a348c6a30d52) (w 0x2abc36f84530a66 0x66454946df8a8a 0x33c52084e30de2 0x88c46d87ab0652))))))))) (q (q (q (q (q (q (q (q (w 0x3a42c38a351736 0x24ae2a284bb0f66 0x2d7c291869116ed 0x1dd449583ad08a6) (w 0xe242a286df155e 0x1f0c1a187bf04fa 0x9f601889890f6e 0xd0e5c1844d0aed)) (q (w 0x1a46271834109bd 0x177c5af84490be5 0x1b7e25d85450afe 0x13943df838914d5) (w 0x2d7c44e8b710a46 0xd0c36f844d0096 0x1edc2a2827d08ca 0x522025c0311312))) (q (q (w 0x2c8a13ec0b50c4a 0xd0e3d789a102be 0x9a4463c8c70941 0x1efc2c4825f0712) (w 0x28d453f858309b2 0xab2495c5f30462 0x128a520c5830bc2 0x16244584a59955a)) (q (w 0x17cc29f87bf1452 0x28a63de88b186a2 0x22c63de88b108b5 0x14ac2f581dd16b1) (w 0xd4a530c3890f7e 0x244342806b060a 0x31c4ab892916da 0x25642538a450d46)))) (q (q (q (w 0x52c0af8b68955b 0x17c43ba8a61155a 0x17143e280e91162 0x15a43c987b10f5a) (w 0x169a458c7bd063a 0x160c0748a290622 0x1eaa514c7c30462 0x1dd40a98a2914ee)) (q (w 0x116c083811d0eaa 0x22c43de831d08ba 0x1edc4c480310096 0x29845564a298f86) (w 0x3a418885a71682 0x1e4c3d882310b06 0x22c43de831d0ad2 0x1edc4c480310096))) (q (q (w 0x28a43ba85f10f86 0x142c59e84ca955b 0x3a41888ad3096e 0x2c1629585ea9597) (w 0xe045658343058e 0xd444b4837f0f7e 0x23fc45f8a5d08c2 0xfcc34e86990c4a)) (q (w 0x1dd455687ab019e 0x1f0c4588a290be2 0x1ef418e80311312 0x22b21a1c7b70096) (w 0x225404883ef079a 0x1a8c35389571252 0x22c618e83890942 0x124c461811d0559))))) (q (q (q (q (w 0x8c418783110b06 0x1f142e287ad01d2 0x22c407f87be9453 0x12c3de8465155b) (w 0x1f0c3db89890ad2 0xd0c01887b10f26 0x2cf615c8b429653 0x7f459e821d0f5d)) (q (w 0x2d0629f852b16b2 0x128c2728ae50ac9 0x22fc35384b70996 0x1a64491838115a6) (w 0x3a41f98ac50622 0x126c51487ab019e 0x2d0e23289890f6e 0x24a43d580cf07e5))) (q (q (w 0x128c52086a30462 0x1d545a081530f5a 0x1dd45a189390906 0x1efc59485f10896) (w 0x1ecc1a184651162 0x26243e187930f62 0x1ef418e80310ad2 0x2ad21a1c7b70096)) (q (w 0x8c422f82b30a2e 0x1dd42378ae29483 0x21a55ac11d0eaa 0xb7c16e814b03fa) (w 0x1ebc4d085b30ba2 0x24a4373869d0cda 0x8842978b5895c7 0x14fc387803515c6)))) (q (q (q (w 0x1be43df83810716 0xd441aa896906fe 0x2e4c4bd845f1482 0xc41e183bb0f86) (w 0x1eb455a869911fe 0x248c35387c50b8a 0xc741a183ad07de 0x26243db804b0f7a)) (q (w 0x129c1c0855e9483 0x2bb4265869b09ca 0xacc2c084b70a1a 0x1ef43e182310b4e) (w 0x13945ad4ae38be2 0x16cc2d7870f1342 0x129c2e783810716 0x1b9c49186a70946))) (q (q (w 0x14bc34d49a19252 0x1dd42f887c31342 0x139c23888b08d37 0x2b8c34d87bf0712) (w 0x1eb455a8a410eea 0x1e4c3d887c50b8a 0xc41dd85690f86 0x1a9c34c8987117e)) (q (w 0xfbc49486e71246 0xc744c48343075a 0x11c63db804b0f7a 0xdfc3df853f14c1) (w 0x286c1a886f912d2 0x26ba34dc31d08be 0x234629f852b11a2 0x2d9c35b86831691)))))) (q (q (q (q (q (w 0x2bb41c488b10972 0x1a6c22c88d10f7e 0x23fc2b487930f62 0xeb41f78699117e) (w 0x2d9234dc7bd063a 0x2c5c2a948b1870e 0x2bb41c484e7096e 0x114c3de88d10f7e)) (q (w 0x1f0c238869b0be2 0x1a644c388bf0062 0x26241a183ad07de 0x1edc02587bd063a) (w 0x11942238aac88e3 0x12c3de834308e2 0x1e4c3d880310ad2 0xc64c487b70f86))) (q (q (w 0x27bc18b80b50801 0x1d543ba815312b2 0x116c083811d06a2 0x2cfa025c49908ba) (w 0xe2402583b50a66 0x171c3d68b270f7e 0xc43e085c30f8a 0x1b4429484a48687)) (q (w 0xdfc47f89570d52 0x54c06c83fb062e 0x1ef43aa877512f6 0x176408e811f06a2) (w 0x1efc1c4845d08b6 0x1f1424c8b93164e 0x11c619583fe87f7 0xffa294c23b0565)))) (q (q (q (w 0x14c418a869b864e 0x100c2e187c50f66 0x171c3d68b9312f6 0x36459f87c10932) (w 0xfec1df83b512f6 0x106c20b841f0e66 0x1eb45c983430806 0x1f042e185c70f8a)) (q (w 0xd0e01884990f86 0x1efc1c489ef0ee9 0x100447580b50366 0x3a419f83450696) (w 0x41c20185c50f8a 0x186c3518ab487f7 0x2d447581490f8a 0xd2c1c484010f7e))) (q (q (w 0x3a4025833f068a 0x54c0838b110806 0x11743ba811d0eaa 0x17aa025c499077a) (w 0x12c3d648d1854a 0x117422d804f07f6 0x12641a183bd1622 0x2d5c1fc404b8062)) (q (w 0x2d0429584030687 0xfee2e287c50a7e 0x1b8c43c830516c5 0x6d412286010d9a) (w 0x22542ac88ad0b6a 0x29ac35486a7130e 0x5224c4c4e70942 0x4340a986558caa))))) (q (q (q (q (w 0x100c1fe80b50eea 0xfec3df83891312 0x24e424187bd0eaa 0x1f043e283bd0dbe) (w 0x1eec3d985c70b8a 0xfee23284990f26 0x1b7e1a2834b11d5 0xc44d0c49901fd)) (q (w 0xb1c4cf81a09483 0xc842fd8ae10c62 0x2bb42668523036a 0x163c2ac85530b6a) (w 0x1ef445684e70ad6 0x1f143c987bb155e 0x22543df83890b86 0x1aa43538883130e))) (q (q (w 0xe240dac4a10d46 0x52c4a043218f7e 0x255c35486d1094a 0x118c1a8887d11fe) (w 0xc5c193897b023e 0x1ccc2ec87bd137a 0x2e341908403083e 0xe242e187c50932)) (q (w 0x11940da43218f7e 0x6d63df83890f82 0x1dd22c7c65b14c5 0x235c4bd45d982a6) (w 0x154c291851f03a6 0x2abc3de84bd09ce 0x129435489870f66 0x147a4a0c4650bb2)))) (q (q (q (w 0x12f40e984e7163e 0xc9c192897b0f7a 0x129435489871282 0x6d420f87330bb2) (w 0xe2419083bf089a 0x120c3aa8a410f7e 0x170c3e2893908fe 0x119424c87b30f82)) (q (w 0xc402583fb0f5a 0x236c15941b58f86 0xd2c2af4321864e 0x142c19083f9068a) (w 0x124c08e86bf0a2e 0x2df4187831115a6 0x126c3d980e90a7e 0xd0a2ecc3bd0932))) (q (q (w 0xd0e29f852b0dbe 0x8c43d5827704a1 0xd0c49c49418446 0xef424c87b30bb2) (w 0x1ccc13b88a68bb3 0xfe4200842f0366 0x1afc1a886bd062e 0x2b4c24984b7023a)) (q (w 0x2df418783110f7a 0x28a43d580e9170a 0xef424c849b0f86 0x1eaa0d9c7bf0712) (w 0x22b425487bd1256 0x22544a085830b12 0x1abc35381650cb6 0x10bc05a84a10e66))))))) (q (q (q (q (q (q (w 0x11941fc84010806 0x1eec4c444a98712 0x1efc3de83890f26 0x4841ac86be8d7b) (w 0xc9435e8acf12f6 0x120c3aa84a9064e 0x1efc0d985cb1272 0x6d42b483bd0bb2)) (q (w 0x12c23283fb0f5a 0xc43e187b30932 0x74c08c82ae8063 0x29e05780a68097) (w 0x6ce22f80a30789 0xc4c23a83551586 0xe7c25841b5892a 0x100c21d8abe87f7))) (q (q (w 0x176618e83ee8953 0x1eba35ec3ad07dd 0x25d456d492b9536 0x59c49549418eaa) (w 0x24ae38787550f5e 0x1ebc49589411549 0x267e44e87bc9313 0xe841a3833d1102)) (q (w 0x26224dec6950702 0x125407f481f903e 0x2d724c4c0310f72 0x2502514c577089a) (w 0x16d439986f10cda 0x22024a0c4030876 0xe041d0892b0c0a 0x10ec56889409483)))) (q (q (q (w 0x1ef42738a410966 0x1f0c50784791452 0x1efc34a8311092a 0x2dd45ae4a418f5e) (w 0x24a435e4a618622 0x474373845d0d7b 0x1ccc14189410b6a 0x250624a84030876)) (q (w 0x12dc37386bd15a5 0x1ef4273890f0b6a 0x148235ec7c30f7e 0x29043e0490f8392) (w 0xc43dc87c50b86 0x7241574a419312 0x2a2254dc2c314c7 0x12542598a898742))) (q (q (w 0x259a552c0310f72 0x2a9420186bd04d2 0x283c51487bd063a 0xc4424a87b71482) (w 0x1f142e187c10d2a 0x1af64c480310f72 0x29844de834b0959 0x26f634a84950f86)) (q (w 0x12b41c083a11101 0x1ef418e84e71282 0x1f0434a87b7137a 0x19a44c387af0b86) (w 0x26243df86bd103e 0x1ee424a8b930f86 0x1f142e287ad0062 0xe1429285529103))))) (q (q (q (q (w 0xc1c2c888ac9283 0x12e435b8941080e 0x1ef418e84e715da 0x22544c388811452) (w 0x199c33489291106 0x1ec43dd881f0cc6 0x1a5418887b70f86 0x1ee43e285c30f82)) (q (w 0x1af44c487bf0062 0xc43dc86bd145a 0x1f142e187c0880f 0x1a542138b108b23) (w 0xc43dc84070b22 0xcf452983f88d7b 0x12cc34a8427092e 0x1a5421384970f8a))) (q (q (w 0xc43dc84070b22 0x26260908a829103 0x2b2c2e286bf0f5a 0x1ef4331853f1106) (w 0xc5c192868b1476 0x11e41fc83fd0eaa 0x125c3e287c3077a 0x164434a84270f5e)) (q (w 0x2204255814b080e 0x12ae01887b90d7a 0x12dc18b832515d9 0x1f0c1de8ad307f2) (w 0x207c33188830622 0x109c44084ab0f7e 0x125c3e185910d2a 0x101e01887b9080e)))) (q (q (q (w 0x1ee42038a2d1101 0xc4c59f44078062 0x283c25886cb06e6 0xc43dc840708ee) (w 0x16462988b3e8957 0x1ee43658313080e 0x2a24256468b8062 0x1a2c01887b90d7b)) (q (w 0x2fc58688b2903f 0x1ebc1418b230eea 0x10ec39984070296 0x100c01887b90d16) (w 0x1f043e184ab103e 0x12ac01887b9145a 0x109c35e44ab8f6e 0xc43dc868b0956))) (q (q (w 0xc43dc840708ee 0x12ae01887b9092a 0x12ac34a8477141d 0x1a2e20380310f72) (w 0x23aa40fc23104bd 0x1254345488189f2 0x29f2345c0310f72 0x1b5c16f48b38062)) (q (w 0x22cc36f88b88daf 0x1ee42558695080e 0x2a2434a48b38062 0x12b401887b90956) (w 0x22e601887b9092a 0x1c3c2da81870dfd 0x12a449480650dce 0x100c3ba84e7063a)))))) (q (q (q (q (q (w 0x1f0c34588b30f7e 0x10ec39984270f6e 0x1ee425586951172 0xcfc1a5899f0062) (w 0x1ee425586951172 0xc43dc84770062 0x9a416f4031880e 0x120423e8314880f)) (q (w 0x12a658d851888fb 0x2d24255c67f127d 0x102c18e835d0d17 0xf3e1e7838912d2) (w 0xe243df84fd11d5 0x2c840e046ff8702 0x22ce14482ea8383 0x6aa45cc2210ac5))) (q (q (w 0x26f626f84dd005a 0x16fa514c23d04cd 0x31c1fa4a418806 0x13f418a43b18762) (w 0x10b4211831494a7 0x119c20284a08847 0x137419f8ab094c3 0x10fc21b831494fb)) (q (w 0x2ab614682f0954b 0x21fe1ef837110fd 0x2ad61a8844d1625 0x2aba0d9c1b308b5) (w 0xa342e04abf8932 0x2b3e15d82de9597 0x155c19c81b90381 0x45c22e41c18aa6)))) (q (q (q (w 0x2b4616985ea8673 0x17aa528c35514a1 0x2aba56dc5330596 0x16ec2ef85451732) (w 0x1ecc56d893909f6 0xa9c28f4ae18062 0xd5450d85310bd6 0xabc050823a95c7)) (q (w 0x2b6c3d64aed8556 0x1f042e187c50b8e 0x13f42a987be961b 0x72428f4b1389ca) (w 0x2c6e2dd85df162f 0x1a145a4835f1626 0xd4403580710bfe 0x1ec418e837f0762))) (q (q (w 0x255c57087bd0f26 0x1aa44c386a31252 0x120c3aa8153094a 0xc43d989390dfe) (w 0x148c58b4b2188ca 0x2ad458d80311626 0x261c59087b70932 0x129435186a912ae)) (q (w 0x120c37f875502a6 0x12f458684651272 0x1dd43dc87b315c2 0x170c3e285c70f5a) (w 0x2b8a570c0310f82 0x12f2571ca510be2 0x2b8c2f98b0d8a8a 0x2abc5838b9895c7))))) (q (q (q (q (w 0xc7452e87bd0a8a 0x2fc5788625130e 0x1ccc3db86af0d52 0x10fc21684a10f7e) (w 0x24e437f86df067e 0x2b842018adb08ca 0x170c2e387c50f5a 0xc43d987b90eea)) (q (w 0x17fc3424a5d8f82 0x2d24035807115c3 0x1b2a1d8c31d0762 0x11dc2568ae31512) (w 0x170c2e387c50f5a 0x2c1e52e84950f82 0x2c1c21984290369 0x297601887b314ba))) (q (q (w 0x17aa583c22f04cd 0x23aa58dc53305aa 0xc4c3654b2189ca 0x52c04046cb8622) (w 0x29f41fb80e8964f 0x227425d8545067e 0xd041fc43f78f66 0xef424c80e914fb)) (q (w 0x13ec59285769653 0x2d061e18586964b 0x2d0e3d9803f158d 0x12925aec8fb094d) (w 0x2de43aa4b5f942e 0x2f40a44b6785aa 0xddc1b6845a96d3 0x2dce23f8aba96e3)))) (q (q (q (w 0x108a579c0d715e5 0x2dd61de849916e2 0x24e25bbc2310559 0x2c441de849914fa) (w 0x10b40744a7d8f66 0x2de652e8031077a 0x1a0c3df83891691 0x12e428c86b70a7e)) (q (w 0x23fc45f84cb096e 0x1ef418e83ef0d32 0xeb41ad835516c2 0x15a4074803f0df2) (w 0x100c3dc84e50696 0x14665bc87b714ba 0x10fc3998af10ee9 0x12aa341c40301d2))) (q (q (w 0xd742e98b4909d2 0x1a9c4b484a114c2 0x1a6449188ff130e 0xe2434183ad07de) (w 0x100c3dc87b10f76 0x14641fb87bd063a 0x2de43db8a5d0062 0x1ccc05f87748957)) (q (w 0xfcc1d680e9087e 0x157a341c40307de 0x3a41a28b838a5e 0x26125c2c53f14ba) (w 0x1ecc253877515ca 0xe045c149858806 0x1a9c5c283d9130a 0x1efc29f86831246)))))))) (q (q (q (q (q (q (q (w 0xfdc3de831d0956 0x1edc52e87b90062 0x2aa2255c51916f2 0x57c57287af059e) (w 0x298404845198eea 0x12ae25587c48d07 0x12ac018842d1685 0xc145a4498594ba)) (q (w 0x24a45b680910d0a 0x2b1435180bb12ae 0x14cc55d4aa98942 0xc74554846515cb) (w 0x1bfc39983f70f7a 0x1edc5a1843f0696 0x15a43c987b1130a 0x12ac01884030f72))) (q (q (w 0x2dd45b943f794ba 0xc744cf44ab8846 0x102c33946ff862e 0x1bfc5a483070d02) (w 0x26162b487b10f76 0x1bfc4c2849d060d 0xebc5ce449d8ad2 0x24a41838b4907de)) (q (w 0x29ac351852512ae 0x1e4c3d884a1158a 0x57c03b49858712 0x1294306801d02e6) (w 0x220c47c86b7099e 0x237c36886db0972 0x12434585251282 0xe243d887bb12d2)))) (q (q (q (w 0xc744c284050816 0x250433884b880ef 0x255c4f086d10996 0x2cb42ee460d8d12) (w 0x16fc25285890296 0x1b4c14688f90e02 0x14944a087af0db6 0x1ccc306868b00ee)) (q (w 0x26142058405081e 0xe2459287bd063a 0x1f142b487b10f76 0x1de59487b709ca) (w 0x1be401f8355172d 0x1a0a01fc4fd0a7e 0x255c49488f9079e 0xc742a986d10db6))) (q (q (w 0xe2403b87bd0ba6 0x1edc01f87bf164a 0x1ec43dd84e51652 0x17143d685690f26) (w 0x145c190403f8f8a 0x2a0c46d86bf0b0e 0x2df454880e907f2 0x1ecc58883bd0932)) (q (w 0xebc570835280ef 0xfbc024801b060a 0x255c494887d0122 0xe242508ac50d46) (w 0x3a64c582ae8037 0x5d4190c05900fd 0x1ebc43d89750072 0x17742e081fd051a))))) (q (q (q (q (w 0x1c042ab85bb0b12 0x1f1435486a5130e 0x149456c86f9094a 0xe243dd868b06b6) (w 0x2b2c3d784050816 0x1bfc00d840f0e66 0x1edc3d887930ad2 0x1f142e287ad00ee)) (q (w 0x29741fb87b9007e 0x2b64252435b8062 0x1ebc1ad88ff0d52 0x6c20787331596) (w 0x15a43c987b10712 0x1eb403b87b70dfe 0xfdc01f87c50b8a 0x1de52e80310f72))) (q (q (w 0xaaa1adc53f1705 0x146c2b0857b03ba 0x14fc2dd852f0392 0x17143d680770f7e) (w 0x1ee41fb803f0f8a 0x1ef203bc03114ba 0x1a2c1a884e90aee 0x1eec47f898710fa)) (q (w 0x1eaa1e7c3890f62 0x1804134826b103e 0x13ac26882df0332 0x154c0e084b90f5e) (w 0x278436886b71596 0x255c33c86770e66 0x102c207849f0d12 0x19a434c8307093a)))) (q (q (q (w 0x1ec43dd8389079e 0x1eb42b485a90f26 0x119c2e985d70b8a 0x2c443db86ff08d6) (w 0xfc3e2807708ca 0x297401887b907ee 0x1a9c28c84a68383 0x13c2183c3071246)) (q (w 0x1ccc3478acb0cda 0x102c207849f0d16 0x9a41ad8381060e 0x1bfc0e087bf0b82) (w 0x11ac58887550f6e 0x11942eb846f08ce 0x1eec3e2803f00ee 0xc452e85690f62))) (q (q (w 0x2bba01fc3f70f72 0x179c15a8b6705be 0x29ac35785230cda 0xb7a03bc2690942) (w 0x9a415a8b6711fa 0x154c0b58b5e8383 0x179c24185230eaa 0xa343d781c10bd2)) (q (w 0x1edc03b840f0e66 0x16fc3dc838914fa 0xfdc2cc85bb09ca 0x1de018803f14ba) (w 0x2d0a0e0c5390bcd 0xfdc2cc85bb09fa 0x1efc018803f14ba 0x7942f4407780ee)))))) (q (q (q (q (q (w 0x166403b84651576 0xfe0188a5d007e 0x132c1a884b7162d 0x1de4ab888306fe) (w 0x19a403b8987163d 0x28b43d78a3b0cc6 0x1a5421c85bf04d2 0x52c018803f14ba)) (q (w 0xd4425b851e80ef 0x255c441837f0996 0xf3e16182ea860f 0x284a1fbc2311539) (w 0x1ebc4958a3b0306 0x1b442ac81fd079e 0x1d540a587c50cc6 0x1b74336892a893b))) (q (q (w 0x79c58983cf0106 0x1274183852303c2 0x1dc2db81c907ee 0x12cc1a784e50f8a) (w 0x1ef459487b7063a 0x12b423c875509f6 0x1a5421c8347092a 0x1de01f803114ba)) (q (w 0x42400e84091329 0x28cc1f984cf008a 0x2fc30d89291106 0x9a41fb8a12860f) (w 0x1ccc18386631476 0x61c0c187af0eea 0x1dc1c2838d0e1e 0x52c23c831d0eaa)))) (q (q (q (w 0x2ca425984ad0f6e 0x1ef42e287ad092a 0x1eec27284fb068e 0x10e419887930f62) (w 0xc401f8a5d0d2a 0x262435f40778f8a 0x28ec3318957156a 0x12cc516814b0f5e)) (q (w 0x21dc23c833d0eaa 0x1a5421c83bd1622 0x92a24ec49504d2 0x6842ff80ad044e) (w 0x1344275801d0c52 0x19ec31a84b90996 0x2d2434586810d0a 0x199c38085dd0a4a))) (q (q (w 0x1ebc4ba8a3b0cca 0x52c23c8755145a 0x1ec43dd84b3095a 0x162419885690f26) (w 0x2abc3de82690b76 0xdfc0248883092a 0x12743db86ff12ae 0x10e42e085c50f5a)) (q (w 0x1f14018803f0d2a 0x1a545448a5d00ee 0x2b02024ca5d007e 0x52c23c8755145a) (w 0x125413484b3095a 0x170402486631512 0x297434a843900ee 0x12601f87c50062))))) (q (q (q (q (w 0x12e4022810915e9 0x133c2658149003a 0x21dc1fe8317016a 0xc1a056c569077a) (w 0x153405687b70dfe 0x186c44187010bba 0x25d451d86630cca 0x1d543ba87330f5e)) (q (w 0x52c23c8183030e 0xe3425984ad0e1e 0x1ef40248381070a 0x16241348495155e) (w 0x1eec03b85bb0b82 0x10e419887930f62 0xc401f8a5d0d2a 0x13f41ad40498f8a))) (q (q (w 0x1ecc02487bf073e 0xfc52e86950d96 0x125435e40498062 0x1a5421c804908ca) (w 0x1260188a5d007e 0x1de25c866f0bf5 0xd1c056c4770959 0x1a5421c85990b76)) (q (w 0x12401f803114ba 0xc424a803e8063 0xc442cf89f48063 0x12629985e6807f) (w 0x89e297821f0ac5 0xc52125c40f1639 0xc52183c9391616 0x2294251435b8b22)))) (q (q (q (w 0x127e1058600893b 0xbb2274c57104a1 0xa2417644eb82f6 0x19dc37084f489e3) (w 0x14661de857e89eb 0x1382292c36b13cd 0x86c17744e189ca 0x29a22b8c2c70a9b)) (q (w 0x3741fe45918242 0x166c2bf460d8782 0xf0c08f84628c53 0x19be1dd857e8c6b) (w 0x14ac36f8a110629 0x1a0611a82b28ce3 0x17a42c282a508b9 0x1ed2341c59d0776))) (q (q (w 0x19dc37040318062 0x1a5650b84a68d0b 0x103425346a58aa6 0xce61e183388d7b) (w 0x2cfa365cadf094d 0x1562369c3130a6e 0xe5c50a86f9942e 0x1cce27385588dff)) (q (w 0xd6a3aac58b1231 0x21fc2dd435b8912 0x7f417547938bca 0x1ece1f085a48f5b) (w 0x423ddc4bb1565 0xaba3dec029013e 0x73415747bf83a6 0x237e2378a8e90f7))))))) (q (q (q (q (w 0x24ae160846f1295 0xaca4a0c2830fb9 0x1340084975839e 0x262625d8520930b) (w 0x1f3a4cfc5c50f8d 0x1d43bb4a1380ea 0x107c1418b80945b 0x29ae03a87aa94bb)) (q (w 0x29f608781110bfd 0xc52541c51703f5 0xb7a544c48b090e 0x257a547c2b704f2) (w 0x7fc0cb495f873a 0x2ace03287109553 0xaba55ac2810c01 0xf642bf4ac1823a))) (q (q (w 0xb342f54ac587c2 0x2b6603287ce9597 0xaba56fc21903ed 0x12ec5624ae1839e) (w 0x2bd649e88aa95df 0x116a4f1c3df13c5 0x7e2585c45f0146 0x11942514b118432)) (q (w 0x1a163428b629627 0xab258ec21b154d 0x139c57f4b25846a 0x22dc2674aff840a) (w 0x25c0a248b78b6a 0x22544564b298282 0x173627385cc965b 0x2d0259fc3890f9d)))) (q (q (w 0x2d0e3e6893111b6 0x2d2615780a10555 0x165a5afc1dd0ac5 0x1934370822d0b8a) (w 0xd7c2a9464d8486 0x1b04346838506fe 0x214a1afc8830da2 0x17142e187eb0462)) (q (w 0x2d8e0b487508dc3 0x2d9e0cc81fd03e9 0xffa5b9c93908b9 0x17da3dec3f90f7a) (w 0x137427184e50332 0x2de6109898096eb 0x1d4c3690751 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(13,18943791092408439989870880025708347426),(24,1425454),(31,9335174029561080512725),(36,16980541628),(37,103366643654795),(59,4206308063197830381602),(72,465561775529080436816030842123767861755938),(83,63475173277808086433841299),(86,1139534415682797776),(116,1071967774539333786),(127,1974494),(200,163831125205002),(203,1819509228529057826),(208,10846928735012546469894),(217,8929224051753341321418),(218,133056008208589),(221,931039717331005828323848421448),(223,163830319898634),(224,139104597450940),(274,2028404386284037923460473700827142),(275,132507124760721),(278,11289920815357093109778),(293,12618009843415447429145),(318,1950141653927059482),(387,9335174027360312295618),(397,1013431976244936864),(399,12618099930801560543254),(400,792721505884709000),(401,12027736550504451858438),(406,117661167575174),(407,126457260597382),(412,1094496770006950035),(413,1067477921022230682),(417,9335137990867450216649),(425,181424519471114),(429,76473708765680674348269762),(431,13245271208861257801798),(435,500916249596007452038377671161135122415682),(463,1085491219483205826),(468,1008921229120831632),(472,465561775549399984620713495498123246845983),(473,1522279351851835410),(476,999917329071677587),(482,1089988771796639890),(487,106115422945456),(507,8966153550553824026798),(509,72846082666534654858248352),(515,1441253589946695712),(520,299616552525258930575983132742),(529,1121515618656944322),(537,1121520016837673154),(551,995411528743608490),(568,8523395679932774531207),(574,121509458231453),(578,1139544312227045589),(580,1139534415615557826),(590,1697910392007360544),(591,123616834470152191827386402),(596,15973761226),(597,9335174031209475530946),(604,23757471843),(606,16242229475),(607,136355885244595),(624,1071983718196101225),(628,93696068076206599713513494),(629,869298094524833937),(631,1094505566838735050),(632,1121502422705299616),(633,13282196226605859799080),(634,2434178864865468816033824912195636),(640,133606636576970),(652,134156727894231),(658,995414828285231298),(659,33853944789823832900304962),(660,8929066404872709161106),(678,106115489857681),(696,1139516821147484305),(699,16309346506),(710,13872496542212319518776),(711,1950157048700657686),(712,133603213631627),(714,1974447),(715,13724936101522781667380),(726,1020099166546597742856454406176),(740,224308694499386),(742,309521583996816496009782427728),(748,12618036865563303231567),(762,8781690634857973473415),(763,36573843362457421347078166),(764,14647012050793696149510),(765,1747451634491129890),(766,14942159955973048975366),(767,15089733908562725388294),(768,1842027226665910306),(769,3449143),(770,3023169),(771,3514655),(772,3547439),(774,8966117537701804040339),(775,3449113),(776,3514649),(777,3547417),(779,3350811),(780,3416349),(781,3383583),(785,9150593972441799458873),(786,3547423),(787,1769969632627982370),(788,1121529913046376658),(789,217711624732730),(790,219910647988282),(791,1004405532986228875),(792,3186983),(794,1094496768799236243),(796,3350823),(797,3186987),(800,2629935),(802,3481903),(804,2810191),(806,14905496195391520399378),(807,3350835),(808,222109671243834),(809,2892087),(810,29319845686869884500394006),(813,3547447),(815,3383611),(816,124804368777350),(822,3547457),(823,134156727894229),(824,1139543211440177346),(825,14647165200672710262850),(826,3187015),(827,14942313105852063088706),(828,15052993570294320398402),(829,3252579),(830,3285347),(831,3187019),(832,1094477525197996179),(833,76473524226180694484361403),(834,511805285337479959051515661745160391819330),(835,9187564047075276284112),(837,6774572421017909044438524787998786),(838,3514703),(840,1071983720075436198),(842,1661881594719895584),(843,116560246309013),(845,8191327264457543041159),(847,132507124908237),(848,80273610948643),(850,34156139369260888915312672),(853,9335151509363584729282),(854,80273610948675),(856,80273610948709),(857,80273610948638),(858,1035908187906162790),(861,119311240405195),(862,12987052816778589241376),(863,133605092835482),(869,36574286156395326617550880),(871,1089951383434608754),(873,9335169527061703000269),(875,96723400612527874823880736),(876,1080944184179867760),(879,139104395927753),(880,1008906933858443360),(882,702641815480746012),(884,1949911),(885,1116972981198831736),(889,657604719695413264),(890,3579060201952221806617),(891,1544791853705740358),(892,1589832797848731696),(893,8523233530002002821255),(894,837771247530205330),(895,34155991763778151360233489),(896,3416445),(897,113643491678315715876069425),(898,1103514963975757970),(921,13577348635934461657136),(938,309521584070535900715876286496),(948,1035930179346415643),(969,76473745668182069678317762),(973,126455515504777),(982,106115490054193),(985,138554908754137),(989,74962367014721599630278854),(990,67103352950434546278785162),(991,103366643630219),(1037,11806208973589243494429),(1039,1094477526137757862),(1043,1035943925054292115),(1083,1094496769738989766),(1084,200119438647372),(1085,846779546028163211),(1086,12322934001327489499206),(1087,121510599205058),(1088,1139543212379734217),(1089,3383655),(1090,2941249),(1091,2629919),(1092,1445673074652561430),(1093,9150621011627119288416),(1094,3088695),(1095,9150666047626010296409),(1096,1950094376537817120),(1097,102816283074587),(1098,3449209),(1099,3088705),(1100,3088753),(1101,1697919188905623600),(1102,133606233923782),(1103,977399330331181209),(1104,3383599),(1105,8781695141208057766023),(1106,3088737),(1107,299615645461932312132019552281),(1108,36574286124865180886564896),(1109,12986944725439260139551),(1110,13872496542763753201752),(1111,2892063),(1112,136129065361747254362502488593815186849798),(1113,1121502422705299632),(1114,2941281),(1115,36573843430029008950460454),(1116,8892402629995650359441),(1117,1080943081916342302),(1118,247613398103517356856889901090),(1119,3481959),(1120,15973843139),(1121,136355885326525),(1122,34156139369251542462447686),(1123,36574286124867380446887992),(1124,130854434496678),(1125,37480722248663320767037474),(1126,11142297321521979711530),(1127,828762948495417479),(1128,9335115471767922434203),(1129,11806425149669892284448),(1130,94012136865822),(1131,67103316007406802958491783),(1132,1008885485730537503),(1133,8965991420966902775942),(1134,11437526296992653131814),(1135,37782510927659966457446429),(1136,36574175493949131160223792),(1137,132507124490410),(1138,8855450587357031080093),(1139,16980541611),(1140,995401079087431744),(1141,139104396050640),(1142,1013430875457847450),(1143,9187564043226314105007),(1144,1139547611231568050),(1145,1139543212849643722),(1146,1121530463808848073),(1147,963850593868234838),(1148,3514721),(1149,2892097),(1150,1445708812874547232),(1151,3481935),(1152,8892344075504450085024),(1153,36573843362462369485094944),(1154,29319845686888028388589600),(1155,1134987379708313724),(1156,864771402066083904),(1157,1008886590141939808),(1158,837749804301860922),(1159,130857051963579),(1160,139102986444960),(1161,107214867234971),(1162,14899970243),(1163,3383607),(1164,36574286084320138514333728),(1165,2629943),(1166,1445686270402805782),(1167,2810167),(1168,1292563883072208918),(1169,3449175),(1170,2810143),(1171,1292581477405999126),(1172,3383639),(1173,37782510927659965920575517),(1174,1076485120411271378),(1175,1292563883072307222),(1176,819735405792378934),(1177,106115489980576),(1178,139101174358176),(1179,9150548936445525671993),(1180,139103053611202),(1181,9150593984536427307062),(1182,2892119),(1183,14315123807345938333762),(1184,9150404751430072582169),(1185,1139547611231617208),(1186,103366643761291),(1187,106115422945458),(1188,103366643826827),(1189,29319845722916825407553568),(1190,999917878961684627),(1191,122060220686486),(1192,1071986467243778223),(1193,133606502359210),(1194,1071983717189550255),(1195,3383631),(1196,29319698112943136233275424),(1197,1540350375411367958),(1198,1139547611231748312),(1199,9335137999662871871633),(1200,2941271),(1201,139104395731104),(1202,106115557163168),(1203,12953518240),(1204,100949475365906288218857546),(1205,1044962120432017583),(1206,1071983717189542058),(1207,138550747488286),(1208,1134992872366907451),(1209,8486340029205837258813),(1210,102816284008602),(1211,130857387450534),(1212,13208413754460270542886),(1213,783706608773414958),(1214,8191322725120096682118),(1215,80273610948686),(1216,9150670558927857172656),(1217,842274297670213779),(1218,873792346357121158),(1219,3481969),(1220,1094505566838538410),(1221,15973564605),(1222,1661894789933236280),(1223,11806208971939372072977),(1224,8781713142958827372574),(1225,130854434504879),(1226,2028448957264014187361744988487686),(1227,247607957051741242705001398278),(1228,1693481561117065272),(1229,13872496542762679066649),(1230,1116976274834137143),(1231,102266796220470),(1232,1974487),(1233,13872496542762075086873),(1234,13208332681418425950255),(1235,2941239),(1236,13872496541113814548536),(1237,1139543212849643690),(1238,139104059564125),(1239,139104597450972),(1240,864757652734271518),(1241,9335052415876587913410),(1242,999917328333758611),(1243,136355885498585),(1244,1445686270402904086),(1245,19647258430258388293386262),(1246,8781695141208057626798),(1247,139102985822317),(1248,1008885487811026975),(1249,123154966773807),(1250,139100838338653),(1251,999920077649698963),(1252,130854568714410),(1253,15973458095),(1254,1121520017039089872),(1255,139102985756733),(1256,11437445227251558137903),(1257,1139545411738575036),(1258,14899765402),(1259,11437373169657520209951),(1260,1134973634403524686),(1261,1139544860908855483),(1262,9150449786876590481433),(1263,29319661219450040407744537),(1264,3449191),(1265,1013431426757492930),(1266,999917328870465671),(1267,995414828352340162),(1268,105557411618833),(1269,1103501219409232066),(1270,1013429227600052418),(1271,29319698112917294823981078),(1272,123709890822338),(1273,13872496542762007986201),(1274,9187577558973267247304),(1275,122059885076619),(1276,8486326530506415587462),(1277,684627416971264024),(1278,1896046233139953686),(1279,1098993769745629262),(1280,1950094376806252576),(1281,68010268680587349425651862),(1282,9150454358654328242328),(1283,1094477526070509718),(1284,1013431976446238880),(1285,1094477526070542490),(1286,106115422830746),(1287,1013431976714641568),(1288,139104060383445),(1289,100059182391327),(1290,12987016787981636993041),(1291,3023201),(1292,1094496769738989718),(1293,139103120760986),(1294,133605831188693),(1295,1094498969164882074),(1296,12986944727638752886809),(1297,139104597319868),(1298,999917328870744214),(1299,26599578134303431016529942),(1300,8929061901822569136274),(1301,1292586425544015904),(1302,100060860170287),(1303,122059885224090),(1304,851278746333962378),(1305,10551929440923711389721),(1306,1094498968359362743),(1307,8302034753246612430993),(1308,134156727935186),(1309,11806479192865420607517),(1310,11326598117525976858630),(1311,36574286084332234618626073),(1312,136905573728345),(1313,9187564047074940551344),(1314,29319698144468883111936022),(1315,1013429226861772953),(1316,62480206769723252257225476491819876377),(1317,10551803340134145040406),(1318,1950089428668399638),(1319,5756068777307792465944),(1320,139104194674893),(1321,9187564044324886380738),(1322,240188176162094098593387642902),(1323,130857051701387),(1324,29319845722928921511723030),(1325,1071967774539399338),(1326,36573585126059736060657689),(1327,1544765462205054998),(1328,12987070831177098764368),(1329,12617998490),(1330,16926990841650492131721238),(1331,1585381974309830688),(1332,1094477526070411403),(1333,819750794995089439),(1334,13023793146800791306265),(1335,13873054991865252077593),(1336,133605831123122),(1337,13577312604388730871887),(1338,26599578080260235488083990),(1339,26599578080272879938953242),(1340,12986944725439193096224),(1341,299615645646426784365235789894),(1342,123615100291544634567647238),(1343,16175128798),(1344,3514711),(1345,1071981519508463782),(1346,139104597410005),(1347,8302034751047790174353),(1348,1013431425616593053),(1349,1589788262728417302),(1350,15906619595),(1351,11806208973589042167833),(1352,999917878962176135),(1353,1950088878576943126),(1354,69521425955105635693035714),(1355,13577312604388260962352),(1356,36574286084320138514137113),(1357,12953542810),(1358,1035929081647349934),(1359,130306356609218),(1360,101167352135815),(1361,10551929453568162258970),(1362,1121515617918664857),(1363,106114684551325),(1364,122105197422654854925770786),(1365,13208413754460270772294),(1366,1121502421899804825),(1367,1892574),(1368,71939646596776410226426050),(1369,819734302320672799),(1370,123617129618057371515781154),(1371,1121530463808970968),(1372,1932088225909260358),(1373,1139547611231781084),(1374,8523395679382683443335),(1375,1892567),(1376,103366643761309),(1377,123709958013133),(1378,133605831155925),(1379,9335174031210750476482),(1380,5030592245946530158944270576828599),(1381,1139540462862295197),(1382,122060556353741),(1383,11806479192865622130720),(1384,1139540462862344349),(1385,9298276039463033012434),(1386,67103316034420703403098247),(1387,116561857282242),(1388,100059182260241),(1389,16980345019),(1390,9335052415876789240002),(1391,1085498363825438865),(1392,103366643802266),(1393,9335142494467413090491),(1394,139104933011676),(1395,999918428583772362),(1396,9150670557827942711496),(1397,999914579554689163),(1398,1089974476467519658),(1399,133606166700245),(1400,29319698144468883111927833),(1401,1040432681274515591),(1402,12654903332112488210463),(1403,873796744135131270),(1404,8302034753246813462673),(1405,1013431975707648145),(1406,1445722007819452472),(1407,299615645461891771489036132384),(1408,4888650045273050160963861810184224),(1409,12507189738243388162054),(1410,139104395952316),(1411,842273746773524627),(1412,1139540462862344379),(1413,122060556288147),(1414,16242303203),(1415,26599578134303431016529945),(1416,1085498363825406097),(1417,1585388571379564576),(1418,132507124957360),(1419,129757540335803),(1420,1139531666299707580),(1421,16980344989),(1422,106113610784913),(1423,1657454962584387664),(1424,139104395853929),(1425,849303339624973870246088081440),(1426,1094478076094660755),(1427,936828446482432033),(1428,8117414157133615882380),(1429,20771479616325677961960456857401491490),(1430,15532703509397612847192),(1431,106115422879904),(1432,132504104689824),(1433,123709823844512),(1434,16980541660),(1435,34155991687204313848217632),(1436,1288114707726852118),(1437,13208337187768711700559),(1438,29319845722916825340444701),(1439,819717261098623030),(1440,133605830836371),(1441,73450582312183234219262006),(1442,827042477460455760500823244872),(1443,1139532215182966941),(1444,103366643761299),(1445,123615727512368337815420934),(1446,9335169527061367455961),(1447,11806353092076122865689),(1448,8892402627248079315142),(1449,1085473625686147217),(1450,7674768884197953249416),(1451,1085498367919333575),(1452,1085498367919333552),(1453,8892402627796627103889),(1454,1445708812606111776),(1455,1085498367919390909),(1456,133606502359242),(1457,702614870398582801),(1458,16617053865335653605904364094353457158),(1459,1071952929990516775),(1460,10551785325735635533849),(1461,7261830577983853547571568783458310),(1462,8296332496021207130562548075782162),(1463,103375628089503363965288518),(1464,130307027779789),(1465,9335052415876453646490),(1466,4827785482278861670450123736801302),(1467,1094478076094898330),(1468,9150670558927857172655),(1469,8154397742012795330696),(1471,1445708812874612768),(1472,29319845722916825407619104),(1475,1094492920508293259),(1476,8966117537701804040345),(1480,122060555894923),(1481,122060556165259),(1485,120960373448843),(1487,6774522901905032740218755923238930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575691,get4 s2575691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df618a83df08b9 0x161a48ec91d05c5 0xcfc1974b83846e 0xefc197c40107fa) (w 0x2e2e1de8586970b 0x2df25c6c3bd1705 0x6941324b7d945e 0x2476138891c971f)) (q (w 0xb820d5c1ab09c5 0x1d8a5cac2b902ce 0xc9418a4b978906 0x2e760d78a289733) (w 0x7ba31dc63b0bf5 0x144457346418c82 0x2e8629f84a895cf 0x2df25d1c5e10b49))) (q (q (w 0x253c20083fd064a 0x2df620a88ac864b 0x213a1edc3db0789 0xeec5b94ba5833e) (w 0x2c645b94ba7862a 0x2c664ea831108f6 0x147a5d4c53d0bd5 0x17942f3844d0546)) (q (w 0x113e2f1844e9757 0x2eb629085f108bd 0x2ebe28384530be5 0x113c2f482a51759) (w 0x17cc22385e8889f 0x2ebc22785090546 0x15fc05282371756 0x1482227c5990b02)))) (q (q (q (w 0x1de2284c51b06da 0x2eae3f3871300ca 0x2eb641c80670e49 0x2ec603380750e15) (w 0x2ec43c080630e35 0x15625dac0831767 0xe243524bb7871a 0x2ee603a87848d4b)) (q (w 0xfc25d2cba50fa5 0xd2c27f4bbb819e 0x2efe1608764977b 0x20043bd815d0e29) (w 0xd5423a845e9783 0x14d428f4bc3892a 0x10cc1aa8bc30552 0x160405282370602))) (q (q (w 0x14d458b4bc38afe 0x29411b831506aa 0x3940174b178602 0x2f1603a878281cb) (w 0x297c1254bc78f6e 0x1f5c3a3824b8186 0x3925e4c845109e 0x17cc0088547035a)) (q (w 0x294180845306b2 0x20cc125873e81cb 0xc2125c7cf1062 0x11ac34549d193a2) (w 0x1f7c1c4801b14c2 0x1f2c3ea87d90fa6 0x23fc35189d10f2a 0x1a7434c89290cb6))))) (q (q (q (q (w 0x2986201831d07de 0x23e425381590f05 0x21044e883890cb2 0x29843a087d1108e) (w 0x243c2a38bc90496 0xcfc21f834d01ca 0xef45e18b170662 0xeb4111844f0ad2)) (q (w 0x8dc1348ac50806 0x15fc0528bbd0b7a 0x4343b040e58b02 0x1daa125c7e70f02) (w 0xcc63f8878b021a 0x27463f585c510ad 0x1402530c46f0945 0x15fc557854508a6))) (q (q (w 0x8da072c0e5162f 0x3fc29f8453121e 0x16042bf80a501ca 0x14fc297851a81cb) (w 0x243e5da803088a7 0x148428d8baf0afd 0x15fc05282370392 0x2ecc0184baf8b02)) (q (w 0x147c22c82ae9787 0x2f260e481e703c6 0x116415781dd121d 0x2f2e05282370392) (w 0x1d425e6c2050ff9 0x7844874bcf82d6 0xd1c5e48bcb0a3e 0x151c2a289f5069e)))) (q (q (q (w 0x8dc0e48453175e 0x15fc05280e50b76 0x79415740e58b02 0x1ff403a877a921f) (w 0xfbc2b984ca975f 0x15ce18e89291106 0x20225e4c5fd0c7d 0x6c25e5c727042a)) (q (w 0x6c60fb81f10a92 0x7c62f383e50b45 0x99a471c54311c5 0x169a5e8c1a301ae) (w 0x7da5e9c58114e2 0x150c0f94bd58a8e 0x2f661c584a497af 0xaba24ec49d0b65))) (q (q (w 0x75c1564bdb9396 0x12ec2714bdd8566 0x201418e87fe97bf 0x2f8e25d84de97c3) (w 0xb2c29981f115b5 0x2f9644184cc83e3 0x168a5f3c2cb15d9 0xdc07e49d393a6)) (q (w 0x2fae0e281fa97d3 0x146a5bcc54316f1 0x151c0e28bed8a66 0x2f6e0e18bda97df) (w 0x20e22d0c9d30b41 0x15821cbc38b072e 0xdd40a249d38a56 0xcba5f8c48b0962)))))) (q (q (q (q (q (w 0xe2c2534bf38782 0x27664ec883a97eb 0x1f3a5fbc5990bcd 0x69c0fd4bf9863a) (w 0x2fee2a388c883f7 0x2fea5fec1cf0a41 0x2a440704bff8052 0x69c0fc4c0187fa)) (q (w 0xe6c1d083149807 0xd1c2ad83a6980b 0xa40fc455b86e6 0x99412f8af70be2) (w 0x302649c85ea980f 0x302e2e281c90ef1 0x784606c5471325 0x30460e28452981f))) (q (q (w 0x117a609c233097a 0x1dd260ac3590236 0xe242524c179766 0x306e3bf89f09833) (w 0x81460ec4e70aa9 0xfbc324837e983f 0x30861668ac08c93 0x155a611c2c705d5)) (q (w 0x19b44c382e1139e 0x273e25386af0d52 0x309627b85410ac1 0x309e1d18213182d) (w 0x309c5ac8543182d 0x7d260bc5390746 0x75c0fb4c2789ae 0x7745d987750a86)))) (q (q (q (w 0x1dfc29c8c171812 0x30ae02781229853 0x12641dc845b16e6 0x103420f87830e5e) (w 0x1dfc2b084e50d96 0x17941ee85890f1e 0x5ac183853f08f6 0xe941ce8785062a)) (q (w 0xb443a8877b1852 0x302416582d503ba 0x14e43bf8381182e 0x305e27e893896e7) (w 0x1e32614c39f0959 0xe8c18a4c2d8b8e 0x22460fe8890985f 0x2272618c11d08b9))) (q (q (w 0xc92619c34b067e 0x30d619683258932 0x2740e289bd0682 0x1c05282330142) (w 0x8da61bc4bb0a8a 0xeec2bf859d12de 0x1acc1948355062a 0x14425d877f186e)) (q (w 0xf0c3594c378392 0x161c5388ad70652 0x12ec3bf8051186e 0xf0c1ac86b2986f) (w 0x30e42998ad29873 0x30dc28d83110652 0x30d261dc4bb0a8a 0x30d600380a1013a))))) (q (q (q (q (w 0xcac55884530a05 0xd641dd8c350d66 0x142461d831514e2 0x12ec3bf8545186e) (w 0x76c5b04c358aee 0x30de2e2879096c3 0x13ba51fc415147d 0x12ec2a283291872)) (q (w 0x2b5c5b0850889df 0x1dfc2778b61862a 0x30d42cd84bb0a8a 0x15143bf8b6089df) (w 0x2d8625d8c350b36 0xca446d85c50ef1 0x1dfc277858716c2 0x2c5a194c7910976))) (q (q (w 0x254a194c3290976 0x13be2cc853311ce 0xca40e5854514ad 0xca625d8c3509de) (w 0x6aa37dc6fb0d65 0x138c37d80070466 0x2c5e23285ea8df7 0x1e025b0cb730ac5)) (q (w 0x7bc45086d1176e 0xd3c041870b040e 0x2d843c58503068e 0x160460587910b32) (w 0x7140e487750df6 0x72c0ed81d503b2 0x138c0cc84e5037a 0xca444e84bb0a8a)))) (q (q (q (w 0x151425d8bed0df7 0x694607823696e7 0x30d45da8774986b 0xd1c1a785a70b02) (w 0x227427185030622 0x2dcc0f381e10652 0x151425d86fb0a36 0xc542cd866e89c7)) (q (w 0x22743bf84e309f6 0x151437d85090652 0x12ec37d84530976 0x12ec37d845289c7) (w 0xc442cd87ba8cdf 0x13ec18a47758a8a 0x15fc299877515a6 0xca444e877f014a))) (q (q (w 0x151437d85090a36 0x138e33784e30976 0xc5427d85330b4d 0x1424271858114e2) (w 0xca444e86fb0a36 0xca63bf85450976 0x17ba271cc370ef1 0x7da284cb4705aa)) (q (w 0x105439b45ef841e 0x105439a466f8fea 0x10543a146fb8fba 0x103c42a4775881a) (w 0x1d02538c7750e9a 0x1cba5b9c841083e 0x29411e4bb5883e 0xc4c1d5457d8afa))))))) (q (q (q (q (q (q (w 0x2dcc4254c358622 0x103c4184c3994e2 0x25f447b4c3b8e7e 0x25b62a4896c92fb) (w 0x30f61fc83411529 0x30fe3a5840f10a5 0x99412f809d0479 0x310e2a385f29883)) (q (w 0x7da01dc3490075 0x7440fb4c45838a 0xc3c5238900988f 0x312e194878c9893) (w 0x17025b4c14d16d1 0x1172626c3f90682 0x5cc3c24c4f88ca 0x1f6246cc8d90e16))) (q (q (w 0x11e44764c51967e 0x31564f684b298a7 0x129a56ccad90e21 0x5ac4824c578712) (w 0x109c4f149058572 0x2e8e1f28ba293c7 0x1a7a43bc49910ed 0x151c4a8469f8a7e)) (q (w 0x1a1e2a0868692a3 0x2dca46cc8d91781 0xbfc29247758eea 0x2a162ce8a848a4b) (w 0x274a326c56f0c99 0x151c62349d38a7e 0x2f062168c4c96e7 0x13d246bc00911ad)))) (q (q (q (w 0x103c57844f5898a 0x24ae0b5892a95e3 0x1a0a595c4c31655 0x1254561468388f6) (w 0x29760b88a5c9587 0x2b8a3ddc5450f75 0x54c3b84ae388fe 0x1c0914c4790ae)) (q (w 0x228c1964c4d800a 0xbaa451c89d0976 0x840d04c598526 0x20fc1c5872a98b7) (w 0x1c241c5876098bb 0x318618e84ce98bf 0x21a2631c19903f1 0x2602632c83f063a))) (q (q (w 0x140a633c543034a 0x25aa26fc4df0d22 0x61c3854503862e 0x139c43a46918f0a) (w 0x7544a9496b90d2 0x2ae05588bc98d3 0x22f638f838d1065 0x139427385bd0f1d)) (q (w 0x238e0e188e298d7 0x3825b0c53916c1 0xd3c01e4c6d8136 0x31c624a845e98df) (w 0x2f4a639c09b0559 0x16840e04c758462 0x76c1554c778a72 0x31ee10783ce98f3))))) (q (q (q (q (w 0x16c237dc6fb0fa1 0xb940fb4c7d89ce 0x31fe1de8a9085cb 0x42e08581090bfd) (w 0x1562640c11d08bd 0x233c3594c83930e 0x150c56f4c859306 0x321e4b684bc95bf)) (q (w 0x147a644c2c9055d 0xaaa586c51d161a 0xa41304c8b8462 0x179a40fc231103e) (w 0xcfc4f34c8d8b42 0x279e1fe8401129e 0xb0c0e48c8b03e1 0x2400686b2991f))) (q (q (w 0x167c1ef85be9923 0x325606b81009927 0x325e1a383450b81 0x148264cc2310b49) (w 0x78428d4c9b8a8e 0x327e0d2825e993b 0x1182627c3ad189d 0x170c3c64ca18a2e)) (q (w 0x11bc24a87849947 0x329e18e8780994b 0x1e0a048c31d0121 0x133c18b831d10ee) (w 0x312a654c5c109ca 0x1ecc2e04cab8b86 0x30c2fb4cad8b7a 0x9422fbc277082a)))) (q (q (q (w 0x12641964caf8456 0x13402886be865b 0x20dc0cf87ce9963 0xb4410e82ea9967) (w 0x32de2cc85bc996b 0x243265cc39d0629 0x26aa65dc6cf0b8e 0xb1c2f34cbd8a7e)) (q (w 0x179c2db89d2997f 0x14ac168821d196a 0x1c9c033883a9983 0x33c05e87409987) (w 0x5a40b28706998b 0x1de405f87e8998f 0x2fc3e84cc98e6e 0x1c7a662ccc50e6a))) (q (q (w 0x219a665c15502b2 0x1e3a666c7dd033e 0x1172667c72900c6 0x12641de8a2f13ce) (w 0xd041a5887699a3 0xcf41a288768683 0x21dc26a8c3c99a7 0xd0418a8525143a)) (q (w 0x117451789d50d7e 0x94a66ac3bd0932 0x4345b44cd7819e 0x336e06b8af699b3) (w 0x20ca5f6c1c917d9 0x7246454cdd80ea 0x269e4d384cc99bf 0x20ca670c1bd03dd)))))) (q (q (q (q (q (w 0x8141704ce39772 0x9c40ab82de99cb 0x327664e81f699cf 0x214a3dccce30f71) (w 0x1b8a674c8570b86 0x55c3c4464f8c9e 0xc345694ceb8e8e 0x160a676c3030602)) (q (w 0xf842214cef8462 0x14fc29588b899e3 0x1c7403187829173 0x19da67ac7b719e7) (w 0xa0c5a74cf788ce 0xafe15f8600969f 0x1da67cc1cf1841 0xd9c25240778b8e))) (q (q (w 0x106c33c8cfb871e 0x33ec33b4cfd882e 0x106c2b584b90d6e 0x23e42da85b1082e) (w 0x19a43358895130e 0xadc27382df0cce 0x11c0c8456b84f6 0x165c24f86e299f7)) (q (w 0x16d42d884170492 0x33ec0f746e385be 0x11ac233867899f7 0x29e620d8a7899ff) (w 0x137a67bc46b19ed 0x6645fd4d01834a 0x336e1ac8cda9a07 0xb8446982b71569)))) (q (q (q (w 0x9b43004ab5840a 0x2f14418426d84ea 0x2f160cf84cc84eb 0x20c2682c1a517f5) (w 0x174c2524d078712 0x23e433489870aae 0x74c4a24d098cd6 0x34361e189c69a17)) (q (w 0x139c5558c5b0999 0x16d431c8cfc98b7 0x22544c388f918b6 0x199c334866b1106) (w 0x316a31cc4e70cc6 0x1b9c2fd88830c62 0x18e416f86e3056e 0xade273820b040a))) (q (q (w 0x23e43688cfd094d 0x18c462d86c11106 0xadc13d849f0bf6 0x33fa105c20b040a) (w 0x13dc2de42b78bfe 0x18c603288308bf7 0x147231cc1fd03ed 0x3012371c52d06aa)) (q (w 0x121e25984af090e 0x1d8c67ecafb148e 0x56c0a888410e3a 0x1d0440a814b02be) (w 0x8345db4d0f82ae 0x344e0cc82549a23 0x2a9a68ac5c50fd1 0x150c2f94aa782ee))))) (q (q (q (q (w 0x2a9e1078aa69a2f 0x54c0ac87630e82 0x9c44dc8ce69a33 0x26e63e88741198a) (w 0x155c2528523162d 0x19a4335898711f2 0x26662c48998962f 0x12ba68dc1e10bd5)) (q (w 0xb544264d1d948e 0x3472690cd151a3f 0x17aa68ec531092a 0x34544268d238a66) (w 0x349e20b86789a4b 0x213469084831a49 0x18c438e4d219a2a 0xe4c1e889948c63))) (q (q (w 0x252c06280cb0082 0x21045258b17071e 0x186c3cf88431026 0x43409781310cc6) (w 0xae417086650c32 0x211c68d846508ee 0x21343e881dd0426 0x34843b187ff1a2a)) (q (w 0xf460fe87e90f06 0x24e268dc5310d55 0x34ae2f18d2996b2 0x272a696cd071209) (w 0x60c3184d2f8a8e 0x2c142958d289a63 0x160a694c8150a86 0x348c2f98d33888e)))) (q (q (q (w 0x34de68384a49a6b 0x24dc16f866b11f2 0x11944208d350b32 0x1ffc3b182b91a46) (w 0x34a669488470a8e 0x34544268d2f1a62 0xf443f487831a42 0x17ac40a8d1c9a63)) (q (w 0x34c46978d2908ee 0x21343f48d2107a2 0xa7c0a443d19a2a 0x198c4dc8d1d8c36) (w 0x9c43c18cc505be 0x27f24dcc7d10e82 0xa660a4861f0532 0x1f4413889b90536))) (q (q (w 0xf443a08783198a 0x26521e8c7e90ffe 0x171c42449b986ca 0xf44690c7e913fb) (w 0x213468f8d229a53 0x17f431f81be9a3f 0x292c06280cb008e 0x347c3b1810d0542)) (q (w 0xb84331861b0cbe 0x7ac3e8879f1026 0x88c0fe87830ffe 0x23742a38c629a3f) (w 0x24dc16f8663122e 0x88c3ff87d11096 0x166416a85e89a47 0x347c4268d211a46)))))))) (q (q (q (q (q (q (q (w 0x348e3f48d151a52 0x6640de854703e9 0x245c32f88dd0542 0x212c49b82df0cc6) (w 0x2b9408687ff0fa2 0x2134691876313fa 0x34a468f82230f06 0x50a0fac7e91a2a)) (q (w 0x28404c81e783ce 0x17ac2bd857d1706 0xae43b182390bd2 0x1fa469481f5056a) (w 0x2663ff8d15109a 0x88c11583d11091 0x11720fac7d10fd2 0x32c5e4422b892a))) (q (q (w 0x10c52581bf018a 0x197c30c82a10262 0x43433186650c36 0x16fc23f8aa48087) (w 0x24dc4fe88150b32 0x10c3ff82df04d2 0x1e7c40984830ec6 0x11943c181eb0fa2)) (q (w 0x10c15c8b968087 0xae44dd40438ffe 0x331413884830ec6 0x7d404c80430e82) (w 0x345442687d10fd2 0x2102021c7830ffe 0x10c0af8d0f092a 0x4fa021c7ff0f06)))) (q (q (q (w 0x16244d74099815e 0x12c421a8c04818b 0x16642f440cb895e 0x6fe5338562827f) (w 0x2c7a0fac389114d 0x162425685e50702 0x33645cb42a18806 0x30e425186af0c4a)) (q (w 0x210423287d10e82 0x15f65ac8c0887a3 0x2132318c1810c61 0x10c692865f85a2) (w 0x18c417747d19a2a 0x83c68c83d105a2 0x345442680430fa2 0x12543c188410fd2))) (q (q (w 0x345432f43d19886 0x341c32a46318086 0x33142418763021a 0x83c31882eb051a) (w 0x211c3f488411a32 0x119402183d11982 0x345442687d10f06 0x1f4468a884d08ee)) (q (w 0xf462998bf68087 0x20c2318c5c71092 0xcd4279465f80ea 0xcd625c84cd09a2) (w 0x12c4259848b0865 0x1fa42e2884c8917 0x1f4629589ac89e7 0x10c46ec2750f6d))))) (q (q (q (q (w 0x2a942988ac68087 0x57c3c14937887e 0x299e25d844e935b 0x2d6458fca851971) (w 0x14ac29f8b978ac6 0x1bc03485fc9793 0x336605282369973 0x158a68ac59d0bd1)) (q (w 0x2be268cc52b0a7e 0x33143c14d1f874a 0x349624484ae9a47 0x1472694c1c50a39) (w 0x294a698c1d503c2 0x14ee2b185650a76 0x14ec529c39d185d 0x2f665ec88308a77))) (q (q (w 0x84c0e28c6717ad 0x13cc42380430a56 0x12942328b3497af 0xae416f866b11f2) (w 0x16dc1c085090ec6 0x14e42b0856316b2 0x1fa440a82690426 0x12f434f83068a13)) (q (w 0x2d44f784031286 0x1d8c609810d04c2 0x30240d182d511ee 0x2dcc5ac8381180e) (w 0x14ac10989551a32 0x10c3f4881501fe 0x2f5c3c188470a12 0x142627987ff1082)))) (q (q (q (w 0x23da2dbc4bb13f9 0x18cc62d48f781a6 0xa0413d862700ee 0x220c36e866d05c6) (w 0x210c68385ad0ab2 0x10c12687e90f3e 0x15ac24f407789ce 0x341c10584b90d72)) (q (w 0x204c42280770b8e 0x9343f4879f1086 0x340203bc84b0086 0x21043f480770b6e) (w 0x172c2a580430f6e 0x1edc28484f30ffe 0x82e4e58bf680ef 0x71428d8c870a66))) (q (q (w 0x32da284c0430a66 0x2d1a2b5c943177a 0x250c65b813f0696 0x100c27285c08b6f) (w 0x1edc28480768c67 0x11945ec407789e6 0x87c0ee871d0bd6 0x7f4171866b11f2)) (q (w 0x14ac4c0852b04d2 0x1ede0ee8c768a13 0x26ba5a3c52b18d2 0x1f442524bbd88ca) (w 0x19ac44a88f90b62 0x302415a82df0cce 0x274c5ac838109ca 0x14ac2848b471a32)))))) (q (q (q (q (q (w 0x1426134884b102a 0x139c3e8cd070ab1 0x261c102884b108a 0x142442388d30cd2) (w 0x254a5a3c2691082 0x137c299819919c2 0x22845a389fd0976 0x211c10288d30cc6)) (q (w 0x21043f482690a12 0x7042bd8a9c8a13 0x7ac0ea81dd1356 0x2604021807709e6) (w 0x13cc29587ff0a12 0x75c63b41c180ee 0x70425e89ab168f 0x75c60441c189e6))) (q (q (w 0x31a44a98bd796b2 0x1edc5ecc52b102a 0x26ac26b8c408f6f 0x274c5ac8c0903ae) (w 0x14ac0e08bd90f6e 0x1dc2848043102a 0x1f420e0c7ff09e6 0xad41708669130e)) (q (w 0x120c69687628a13 0x133a3dbc5eb08ca 0x14243db47d18332 0x1fa442284e70a66) (w 0x814279884b1082 0x1dc3ff81c1108e 0xe3c1c98d268a13 0x198c2d684a3156a)))) (q (q (q (w 0x191c450846511f2 0x6f40eb81ef0bd6 0x14cc26f89530332 0x1e7c42188130976) (w 0x211c102884b0fd2 0x1fa40e0850913fa 0x1dc27987ff1082 0x13e41d185648383)) (q (w 0xe040ee8d188a13 0xb8433588f9094a 0x2fdc55d82b508ca 0x16b63f489fd0a56) (w 0x2d6438e839d060d 0x16b40fe82031a32 0xe7642088150a56 0x155423285231575))) (q (q (w 0x32dc20184e51296 0x119469b45ad9286 0x171c42485331576 0xb8433588f9108e) (w 0x81442087e9056a 0x1ffc0e0839d108e 0x1fa203bc4f300ee 0x13cc0e080770c62)) (q (w 0x7064d6884080ef 0xa2c27d843f0b81 0x1ffc0e08076873b 0x20c42a38bc680ef) (w 0x2be203bc0770c63 0x8cc5a0479f88f2 0x17cc24a80768f6f 0x139c3818c1c80ef))))) (q (q (q (q (w 0x210e21984ae8e07 0x1da065c1830195 0x141c0d940778c62 0x1640a241838b3e) (w 0x18c658e8076828b 0x1dc4d5c2d10a99 0x2ad613982de935b 0x8b257cc2730ead)) (q (w 0x1943fe4a3d947a 0x173c48c4b418ef6 0xb7c2ed85b2978f 0x264c5e14bd98dce) (w 0x1abc15a8a00980f 0xe2c0e784a7055e 0x1f2408e81fd0f9e 0x2a8c5a58bba9403))) (q (q (w 0x1e0433c805f00c2 0xe2c1ca880f0f3a 0x129c26083d308d6 0x23e42da85b30946) (w 0x19ac30d8929112a 0x9cc17186630cce 0x17e0fe8a011682 0x1e44030c065107d)) (q (w 0x280402f8bc29403 0x1e3c032883c80bf 0x280202fc05f1403 0x52c603805f081a) (w 0x194642405f831a 0x7dc0d181cd12fe 0x260c5d9803103f2 0x73408c8c889403)))) (q (q (q (w 0x4740ea8c889683 0x170c4044a019402 0x634500805e9697 0xb7c2ed84a280bf) (w 0x198c35185db8b66 0x280630f861b112a 0x23e433186e70bb5 0x8b22edc659122e)) (q (w 0x192c3aa89190b26 0x24c1568003056a 0x41c022801d0446 0x33c5518cd704a2) (w 0x9cc50085db0e16 0x1c5c0a582970e22 0x103438a872b0e1a 0x164e5a086f28007))) (q (q (w 0x164a325cbb30e1d 0x6343258983119e 0xe02f87290006 0x50a02fc2c90559) (w 0x50e1648c8903b2 0x1294206838b1079 0x4740a141d98946 0xe00180f1031a)) (q (w 0x2a8c251812905bd 0x245c30388f90cc6 0x8444c940f18cb2 0x7f42b2886e8287) (w 0x16d417184e50aa2 0x186c1c088950cc6 0x164e0a489ef0c3e 0xa325c1fd1325))))))) (q (q (q (q (q (q (w 0xf1c569470f8286 0x170c1d988090976 0x42c3fe869317c2 0xfcc08483ad003e) (w 0x18944948aa31776 0x33c25186af0d46 0x1d6c3e4840d08de 0x1fe43bd880d1016)) (q (w 0x44a00fc3eb0f32 0x24c084c5f90c2a 0x1d4c0ce861580d2 0x335c12881490eba) (w 0x33c50085db11be 0x6762068a1304e6 0x1ddc3a8827311bd 0x20fa3aac40d033a))) (q (q (w 0x301e3c88b4180ea 0x20f23aac2970eaa 0x30be3c78c1380ea 0x7c38780310eaa) (w 0x1c3e00181750296 0x7da3aac1210565 0x31a60e68c5b8422 0xaa40fb4ce18dca)) (q (w 0x41c0a480b504c2 0x34040908c849a03 0x7f4357862517b6 0x3384237892b0946) (w 0x241a642c8cf1306 0x260c2068c8518d2 0x2d459c4c85919e 0x321463486ea9673)))) (q (q (q (w 0x1db2634c983119e 0x2f741188c858b86 0x340603a876099c3 0x341e63480310ea2) (w 0xc0c26b8cdb04c9 0x114c58689810ac2 0x8c4435852f0392 0x17f45544cdb97ba)) (q (w 0x8c43d2885d104a 0x1bc05a80c704c2 0x1aca3d2c14900d2 0x1e943c68121103e) (w 0x18942e18cdb020e 0x7f4102827b0d5e 0x11bc49588df0946 0x31a401889831a0e))) (q (q (w 0xeb467747a5881a 0x336e0ed82ae9553 0xd644c54d0783ca 0xc2693c1d3055e) (w 0x1e446348d2d9682 0x29a400847a58f4a 0x21c2534c82b103e 0x260c5348c698b86)) (q (w 0x52c0ba87a510ea 0x34d6090801094d3 0x29a4634882b103e 0x5d40a587a510ea) (w 0x8c45a54a699306 0x98459c8bdc9697 0x128c35786251696 0x20343ad846f081a))))) (q (q (q (q (w 0x29a43bd8b399016 0xc0ba814b0e1e 0x338646f8ce08e1f 0x225416f85d10b65) (w 0x9a435786a70cda 0x1ac1c382b69a6f 0x34dc25184a70ec2 0x41c0a480cd018e)) (q (w 0x1d4c3a8829119c2 0x237c500875d0ece 0x33ba15bc40d04d2 0x16242c5880908aa) (w 0x2f7435388950b66 0x7c2378b4b0946 0x103413482b70eb6 0x41c1118bdc856f))) (q (q (w 0xad45314b4b84a2 0x1abc3368ce185be 0x34e668385629a6f 0x20fc1c4886f043e) (w 0x203469b84a70702 0x32e44c987c49a6f 0xaf40fe81b9032e 0x225416f82e30b6a)) (q (w 0x20b435786a70cda 0x20fa0dcc7a910c2 0x129c234846d1162 0x33406381b90946) (w 0x1e4469b81070b26 0x218440687a90ee2 0x9a420682b7105a 0xd9402089948373)))) (q (q (q (w 0x52409880cd018e 0x31a41188bdd020e 0x186447c84a50522 0x19ac20584050c36) (w 0xb0446f86630cca 0x1dbc3c78a3b08de 0x217c3d3880b10ea 0x1c3c13481b91052)) (q (w 0xe0a5800302ea 0x1e1415bc0651065 0x164e00182bd8e3e 0x186c48b8b4b1545) (w 0x188c0678a3b0cc6 0x20043b287850fa6 0x1b845ee470f90ae 0x115c52d47c590ae))) (q (q (w 0x1f1437088b18392 0x215c2c981750e1e 0x1a4a001c14b0006 0x2541d981130c2e) (w 0xbd417c83f48227 0x185e0e780308b27 0xc2370cd0905c1 0x7f40cc81ed03f2)) (q (w 0x64c0498a3c8e1f 0x185e5d986168127 0x12942a783630a4d 0x185c15745278bba) (w 0x4740ba82c90a9f 0x33c4978aa28f8b 0x4042cd8696947b 0x14d428e4b4b8b7e)))))) (q (q (q (q (q (w 0x148269bcaa51a13 0x2469b85bf0af6 0x28411d84570552 0x34dc33085209a6f) (w 0x48422b80a10552 0x115c4c54d378006 0x34f616087609a77 0x149e2ee84c30a4d)) (q (w 0x73c69fc0750061 0x350e18e89a49a83 0xc2458cd371161 0xaac3b581c3040a) (w 0x166c0fe82b50a76 0x28ec17182df0606 0x88c33185870b06 0x34de5518a3d0c36))) (q (q (w 0x1294063806b1371 0x186447c81490262 0x198c332866b0c36 0x28ec009840b080a) (w 0x1f3c23782c111be 0x1e543e587571262 0x47c69b89b98faa 0x34de083812108aa)) (q (w 0x186c3318a3b1909 0x48408f89b91546 0x21a24dcc1071a6e 0x8140cf886f184a) (w 0xaac0e181db0062 0xb8c16f81fd056a 0x88c301866319ae 0x2a8c51e861f0c36)))) (q (q (q (w 0x22c413489b90fbe 0x63408380030296 0x14b43c548b18f8a 0x16fc2018aa50036) (w 0xaa4290851d0af6 0x15a43bf877d0ee6 0x26e40e48a5a9373 0x32946558789063a)) (q (w 0x328c3c087910ea2 0x14a4dcc79108ae 0xd94339860b0082 0x186447c8131094a) (w 0x102c20286650cd6 0x26e413488df1476 0x1e443a88ca50582 0x1e4458877d0f0e))) (q (q (w 0xc0a58107031a 0x1c3c54940418f8a 0x100c251894b0d5e 0x1d45ed803080a7) (w 0x182e6a082ae80f3 0x1e43b04673856a 0x101427a85269163 0xb8425183650816)) (q (w 0x198c35181310b26 0x186c30c87011246 0x2a8c32a861d0c3e 0x149a098c2c1019e) (w 0x102c20285bf0b12 0x164c17084a30806 0x1c0449186630d46 0xd9630e861f0c36))))) (q (q (q (q (w 0xabc27ac1e50a35 0x16fc2bd85278392 0x22c4160805317ba 0x14e0678bdd0446) (w 0x14c2e180791075 0x14c23788b080a7 0xc3e280410296 0x2a4e03c87ce9163)) (q (w 0x3382458c0411162 0x33c12889170cc6 0x89c3ec4c858446 0x23e42528381167e) (w 0x1d5c2378a3b0cd6 0x22c41348bdd190a 0x1043e2814b031a 0x15ec55285be9163))) (q (q (w 0x7944c5851b06aa 0x302c652cbdd055e 0xc2e1878d0efe 0xc2670c8b10082) (w 0x6640cf88c99192 0x245c655824f0f12 0x88c3a88a3b0cc6 0x52c670826917ba)) (q (w 0x338645880410f8a 0x1dda69bc46f0ea1 0x3092458c8b119c2 0x20fa670c1e503ba) (w 0x35041594d4580f2 0x102c1c38a449a83 0xd5455243198632 0x1044588d449a8f)))) (q (q (q (w 0x2f72020c8b10f22 0xcc64a48b18462 0x326418683e90022 0x325614589830b7e) (w 0x35263b6881f0dc9 0x10fc21b8009153d 0xaa464a86cf161a 0x2a7e14589830462)) (q (w 0x1acc0a4846f06c9 0x2a7c13080b501ae 0x48422b8d490582 0x260c0a58107031a) (w 0x262a1b2c5c30516 0x325415780091a8e 0x63469381c90d9e 0x170c1b288b117ba))) (q (q (w 0x241a1b2c28b1306 0x260c13080d70242 0x12f254fc3650516 0x115c290890715e6) (w 0x2a7c11882a90242 0x2a7e1b2828b1306 0xd546a4c1c91a11 0x241c64a8009154a)) (q (w 0x2a7c5ee8d27031a 0x104145898306ca 0xc2020c0030f8a 0x29041f94365975e) (w 0x9a45f0857b1246 0x28f44c485210c3e 0x41c15484570292 0x88c3fe80cf07d6))))))))) (q (q (q (q (q (q (q (q (w 0x1f163fe877b00f2 0x20145f089a50061 0x12dc25d89e1039e 0x5242c3861f14b6) (w 0x1ff4083845708aa 0x170c40487c517ba 0xfac3e4877b019e 0x10440680030296)) (q (w 0x22c409089088f8b 0x260c2e18809103e 0x10440687c50516 0x10615e80038006) (w 0x1d43e2c1430061 0x1e1452dc8331483 0xaba001c0030082 0x18c384404185ca))) (q (q (w 0x128c206872885cb 0x317c35e41d983b2 0x317435e4a9f8ede 0x76454f846f10ea) (w 0x2a7e10b899283b3 0x1c92030c0610e55 0xe5e1cb871b0712 0xa345d98c7b0061)) (q (w 0x10345154c7b8302 0x41c0208030992b 0x52c5518bb30c2e 0x764357862515b2) (w 0x2a7c3c540418296 0xe2c03385cd0062 0x32ac20687890f02 0x1e443c78d370e16)))) (q (q (q (w 0x6040bb8c7b0082 0xf3c0ea8a0c8083 0x20ec03287268c2f 0x60403082310b86) (w 0x1b3a030c0030082 0x31ee4838a9f8b86 0x1041438061128d 0x35c4c240618006)) (q (w 0x25bc13082ad0556 0x260c03082c30efe 0x1860018041050e 0xaf215bc2b70e3d) (w 0xe001818100c2 0x63409c81350a9d 0x194c12840618006 0x10341398a548a9f))) (q (q (w 0x20343ef8875019e 0x73c48789508ca7 0x20440e48ca4928f 0x20ea4c2c44b00ea) (w 0xc44c28a5580ea 0x170c2258449128e 0xc2258d450006 0xa5c0ce87c4928f)) (q (w 0x1e441e401f803e 0x112c4a38653003e 0x11940a5806102ea 0xaba00fc2230006) (w 0x18609c81351816 0x32a20cec791031a 0x196445f8a8112b6 0x1e0418e82550cae))))) (q (q (q (q (w 0xddc0fe89908ca7 0x21fc552892b0036 0x194c05a8b4b0806 0x1acc46a8033033e) (w 0xc7411a8ca51a4e 0x32ac3c0878d0f12 0x5d44dc87510b86 0xc2328297033a)) (q (w 0x1dfc3bd87910446 0x7c3bb877d0ee6 0x7f44c98030833b 0x19b40ba82e31766) (w 0x128c46f86af0ea2 0x6743c7840d04e6 0x7c3c8877b0eee 0x7e00184650296))) (q (q (w 0x2f720cec5c30f21 0xc00f86538896 0x321403c87fc803f 0xc0a5844b1526) (w 0xc329801f04d2 0x186030879080f3 0x30641c082270f15 0x1e0433588f9094a)) (q (w 0x1840c687511476 0x9a403c87910ef6 0xc232814b003e 0x1861f28c98803f) (w 0xc09a813914c5 0xf7c6a4849280f3 0x7c030828b0b7e 0x18600180790892)))) (q (q (q (w 0x7c0a58a691671 0x4e60308079031a 0x4e40dc8c6910e9 0x63400f82310296) (w 0xc329806100f2 0x1844b7801e80c3 0x185a00fc0030ca6 0x7c02082870896)) (q (w 0x296c0c640038006 0x7e03c80030f0a 0x1e1400f8181056d 0x30c4dd40038006) (w 0xd2c220401f84e2 0x1062df85bd07be 0x20e2030ca130eed 0x250439a407980ea))) (q (q (w 0x277439c4139933a 0x30c3974617933a 0x114a329c3eb198a 0x170c3a747c58392) (w 0x25062e1874a91ab 0x1c524a3c5c314a9 0x9fc0cb495b93d2 0x261603a873e84ff)) (q (w 0x20ec4c8c0750f19 0x277601885c31373 0x15524f4c0750f21 0x2f943514a5b8c0a) (w 0x16cc4e284a294d3 0x199c335889511f2 0xa0413d8196938b 0xb8a59cc8d31527)))))) (q (q (q (q (q (w 0x2d2e2f8866d0e1e 0x12725f2c2cb18f1 0x179c2f5858908ca 0x2cd422582ae98d3) (w 0x204263cc2cb03b6 0x14cc0014c8580ea 0xb2c5fb4ca58be2 0x35161658a629953)) (q (w 0x3294654823b023e 0xa652c5f10006 0x32a665285f117ca 0x35262f5844b0559) (w 0x34ce2cc8d331575 0x329465482cb1a91 0x273a652c5f10006 0x336a654c2050712))) (q (q (w 0xb2c5824cdb8596 0x1ca413987109a97 0x353e28784609a9b 0x17a415685eb097e) (w 0x12fe24182cd023a 0x16244ff4d519842 0x2eec2d983ad0aea 0x2d2c111869d0de2)) (q (w 0x1034078825304a2 0x20f43b080cf04e6 0x234a078c7810f9e 0x27fe1028389162e) (w 0x27fc58bc0750f15 0x2c5a4ffca2d04e6 0x178c5a5c40d1952 0x1e3a2f1cc2f13fe)))) (q (q (q (w 0x87c2b24d5380ea 0x16d425384e50702 0x199c335889511f2 0x10342f8827305be) (w 0x3c429585e29aab 0x2dfa2f1cd510062 0x9cc5a582df08ca 0x11944e74b4b881a)) (q (w 0x1f6410283891296 0x10344ff82b51696 0x35524e7c0f11aa6 0x10341398c69056a) (w 0x273c0788d53145a 0x3544018814b0bc6 0x6346718031175e 0x17c40018ca51aa2))) (q (q (w 0x1c146a745e38062 0x4742f4813f0bd6 0x273e6108483059a 0x2bda4ffc205152d) (w 0xe408080d7038e 0x28b61458aa5062a 0x2cc5168c851921 0x112c23f83e5055e)) (q (w 0x273c2f585e71a92 0x28b61f5828b1306 0x129a54bc3590a39 0x261c47c85590c66) (w 0xe2417086690cd6 0x17c454b4633840a 0x14cc1658a2c952f 0x260c4e7818d0062))))) (q (q (q (q (w 0xc1f585e30516 0x336c6464a2d8be2 0xb2c5bfc2ad0462 0x321603a897e98d3) (w 0x112c56d4c918d66 0xb2c5bfcb7f194b 0xc2f18a2d19b7 0x285c60c45e38be2)) (q (w 0x8145d74a1793fe 0xe2437c8c18945b 0x306447d88d28df3 0x9d624c82749a9f) (w 0x15f22f1c0310bc6 0x11a433c457d8be2 0x11942524d5388da 0x12dc2728bc49aab))) (q (q (w 0x355e03a8778978b 0x171441f4d598fce 0x356c03a8c369ab7 0x2f1441b4d5d9ab2) (w 0x299c22782690b7a 0x198c41d82df0b32 0x187c30d85c713c2 0x1d43b082b91496)) (q (w 0x2d843c545bd819e 0x2f162f881fd040a 0x113c3c484b71a85 0x198c3c6888314ce) (w 0xae45e282e10b8e 0x16f62de87510f02 0x52c6ae8d5900c2 0x1dc5e181750062)))) (q (q (q (w 0x18c3894d5f8bc6 0x10341398b809ac3 0x359603a87e69ac7 0x1dc66e807501e1) (w 0x23e45de84a29acf 0x1e4433585891696 0x9cc46f82df1232 0x1e043bc82b9081a)) (q (w 0x1d443c787850eee 0x357c5e181751ace 0x178c03b80310296 0xc25a5c031175e) (w 0x357e2f18bbd9ab2 0xc46b3c0751ab5 0x20e429b8ac69ad3 0x250c2d6843f154a))) (q (q (w 0x19a44c385c71076 0x20443b082b905c2 0x2b1a29bc0750516 0x20ec4a1852b087e) (w 0x1d440888390b8e 0x5d429bc537040a 0xc40a58d691786 0x16b66af8b4b0516)) (q (w 0x32dc20184e50dfd 0xb545824d699286 0x35a44d7878a9ad7 0x2f143c684830b32) (w 0x171c0a5818d0e16 0x357c2d6828b186e 0x2d820c6c0311696 0xae4319878b043e))))))) (q (q (q (q (q (q (w 0x6340ba87510f02 0x17c46af85ad186e 0x2d2c14580310296 0x16b666e8030831b) (w 0x6360c68785031a 0x1a4c6a9833316dd 0xae46804b4b8bfe 0x31c2e38b4a9a03)) (q (w 0x2cf452588ab08d2 0x1e7441a8761081a 0x1d4034883d101e 0x186c49488f900de) (w 0x340417086630cd6 0x20ec2958b969697 0x20e42e285c7107e 0x7f42f880751022))) (q (q (w 0x340668c8838972f 0x131626284c10b5d 0x5d45a58205172d 0xc40a58d651786) (w 0x2e5e0c685e300ee 0x33726afc0650e3d 0x2c825cbc031172e 0x129c3c586850702)) (q (w 0x225447c8ca914f2 0x19ac232846d08d2 0x252c3c885c70cce 0xae420685c505c2) (w 0x1d443c7877d0f0e 0x1e040a58bc302ea 0x1dc0c68b970ef2 0xc520c6c5e30062)))) (q (q (q (w 0xe8c58f4b21950a 0x2f243c64b1f8a56 0x1e2c2e287910b8e 0x814101870b0efe) (w 0xc43bc818d03fa 0x2e5c3c28b970bc6 0x178e49b8942831b 0xea20c6c18d06c9)) (q (w 0x14ac28e8d1916b2 0x12640c649378be2 0x2e5e27b85c0831b 0x2f2618182fd09b9) (w 0x346248dc91b19ad 0xcc03f4ca9843e 0x2c940e381d50022 0x35a61648059055e))) (q (q (w 0xb8a6b6c05b0101 0x2f1a6b7c15f1236 0x35a441d4bc78bae 0x20fc408811d0b86) (w 0x120c04c89ce9ae3 0x26608e8d71059a 0x9ac098810700a5 0x16a40af85f104d2)) (q (w 0x2f72029c5c308de 0x88c30d8aa3020e 0x14c16f89bb0cc6 0x33c0af883f0582) (w 0x2f92029c7610f9e 0x4c609f85eb0476 0x2640298ca51a89 0x14e418818d1786))))) (q (q (q (q (w 0x2a8c128806f0c29 0x354441f8a010bb6 0x3c42068273024a 0x1f3c0678053107a) (w 0xc4418880f0f3a 0x1efa029c29702be 0x1640a040998596 0x5062f8852681e3)) (q (w 0x40c07d83e30d2d 0xcc06b8aa101f7 0x17e118805e87c7 0x47402f85c31075) (w 0x8bc4e7405f907e 0x17c1668d51055a 0x336c0dc405f823a 0x17c41f1828b107a))) (q (q (w 0x48408f897e8373 0xf8c2f88d2687c7 0x17c0dc898312fe 0x57c5e180531062) (w 0x237c41f4527831a 0xa2c41e840d18d2 0x6e41f1852704d2 0x14c418805f0ec2)) (q (w 0x34fc0af818d1786 0x99401280fa80a7 0x1fc2012c0d71542 0x1f9a02fc86f0b8a) (w 0x6e602980fb9ab6 0x149e2f8821f1629 0x23c42edc5c71075 0x1f9c08b8455046e)))) (q (q (q (w 0x115416a80f088ab 0x6340dc84831766 0xc403a80530062 0x2a7412d810281e3) (w 0x167c18a839d069e 0xa2c55285c10b7e 0xb542488ba888ab 0x340078cba8923)) (q (w 0x16dc62046158012 0xa2c16a849108aa 0x6340dc881108ab 0xc403a80f100a6) (w 0x6e66ae803081e3 0x57c3f385bd0f9d 0x1dc01881b900ea 0xc2248c0f100a6))) (q (q (w 0xa2c0dc85371aca 0x57c01880f10922 0x359c6b240f180a6 0x14de4e282e28923) (w 0x2c6a2dbc89d106d 0x2d2c6ad85bd8906 0xc403a815f0062 0x20ec58f8d008d2f)) (q (w 0x1c6c2e2883f0b8e 0x8140fe88111072 0x359434b80750406 0xc4029807701e2) (w 0xb2c66f40538932 0x14cc16a8bf681e3 0x257e2f8895e8d2f 0x25264a48aa10021)))))) (q (q (q (q (q (w 0x16b2113c5f1044d 0x2d64590405380a6 0x7a22d6c95f0a56 0x7a602c81c90a5e) (w 0x1b824afcc990b7d 0x35a2370c16b0582 0x1b843a889c5823a 0x1e343bf87810712)) (q (w 0x2712500c7910b86 0x12dc22949c58efe 0x220c0f784d1037a 0xb0417086631142) (w 0x1e2c4e2875102d6 0x1e240cf831d1402 0x2ecc2e18cab0f1a 0x1e0c3bc87770f22))) (q (q (w 0x63402980310f02 0x280660c87d8938b 0x4c6225811f0261 0x9cc3a8816b0a6d) (w 0x14de3c78d51081a 0x1e0c29b81311a89 0x4c6029877700a6 0x14de0b581730e11)) (q (w 0x14c4e281310ef1 0x1dfc4b789488263 0x298a4a4c28b1306 0x10344958751023a) (w 0x25243c187910f1e 0x9468586b29293 0x961458983139e 0x1d4447c816b094d)))) (q (q (q (w 0xe244ff8d510db6 0x148c295878b0f02 0x1e3c2068cdf191a 0xc44a48783004a) (w 0x4c43bc818d00a6 0x149a012c49900a6 0x67c18e84cf09ca 0x4c63c083290f12)) (q (w 0x14bc15784570a39 0x14c3c885f11816 0x255c49480908a4f 0x814293878a8db7) (w 0x3022293c0530062 0x149c68c852b0746 0x1de43bf878b0e16 0x94101820503fa))) (q (q (w 0x3182012c0530062 0x10342da4527833e 0xc74268494984e6 0x273e0f684ce938b) (w 0x328a531c16b11bd 0x2c7e3c88b1599be 0x1b84590c2c90ea1 0x1e2c3c887810712)) (q (w 0xb245e782e08dc3 0x2ecc09886c30cda 0x1e4415a85c30f1a 0x1ddc37080310f06) (w 0xe0455c46e180a6 0x262c11386c106a2 0x1e343c48131063a 0x17c43c085c31956))))) (q (q (q (q (w 0x1c2c3c187770f22 0xc4102878b0406 0x14c3bc86e100a6 0x19c3954131804a) (w 0x2be43b746e1907e 0x1f3c139883c9573 0x2d2e058810495f3 0x353a5d4c40d1701)) (q (w 0xb2c3bc4bcf84d2 0x1264098802500a6 0x25bc6558a9c8263 0x14c098828b0f22) (w 0x1e444958b2097cb 0x2c863c1878f081a 0x5ac46f82690f49 0x10343c885f10ea2))) (q (q (w 0x80c38582c90f1e 0xc45f287831642 0xb2c098802500a6 0x12640298779004a) (w 0x171c1e8878c804b 0x16cc44c89fe8263 0x17a42f585890a46 0x103413987810906)) (q (w 0x237e24185ea8f4b 0x1ddc3d2878b0a56 0x15f6295857c8f4b 0x1e3c14b87a500ed) (w 0x23e458985e88f4b 0xb7c48c866b0b12 0x1e943a8816b0572 0x4c43c78273081a)))) (q (q (q (w 0x14c0188777186e 0x4c6012829700ee 0x923d2c16b0ec1 0x1152590c053186e) (w 0x14ac3c544558efe 0x1e043c6863317ee 0x1d440b582b90b8e 0x115614b828b08aa)) (q (w 0x24a436d83cb07dd 0x139c00d85590da2 0x6e18e840d0712 0x11942418b3d0ea1) (w 0x6c3c5852b0bd6 0x1e04206877d0ee6 0x18ce3c683290f12 0x7f4102857d0f15))) (q (q (w 0x11543c785c70c66 0x63402980310efe 0x4c4012829700ee 0x9a42f141319642) (w 0x350c361866d05ba 0xca42278789096e 0x1ddc2e387810f1a 0x1dc098877f056a)) (q (w 0x2c845e28025052e 0x1e320c6c0530062 0x63414585c70bc6 0x14c0128b210efe) (w 0x1e2c0ee8b60831b 0x1df43b985f10036 0x1e3419487890f02 0x1e2c2d6870a88ab)))))))) (q (q (q (q (q (q (q (w 0x11540fe82050406 0x6343c785c70f1a 0x14c01885f10efe 0x4c4012829700ee) (w 0x33642c040259642 0x126401241318afe 0xc0c17f8ba0804b 0x940298784831b)) (q (w 0x1ae403685fe804b 0x941b240538972 0x115622485ea804b 0x1f822bec1530eb5) (w 0x17143f045ad8b8e 0x18ce0c08bb28bc7 0x1e22590c2d118ed 0x5743844ba180ea))) (q (q (w 0x2c5c41c4bc582a6 0x2f960c082ee962f 0x1fd4620c5c510e9 0x31a6623879098c3) (w 0x1c2a651cd550bd5 0xc25b1cbc516c6 0x259c0124bc580ce 0x33660a98a4a994b)) (q (w 0x329601886331949 0x2f5c49b4cdb804a 0x14ac4b1818105ce 0x21ca173c18d0be2) (w 0x1fca49bc5c70b8a 0x24de49b87f70b86 0x75c22989810976 0x60411082ef0a5e)))) (q (q (q (w 0xc45d9828d0be2 0xb9e0128cdb05ce 0x1fc1b48039074d 0xbbc4c581e3010a) (w 0x9417385f10302 0x1943c842e79786 0x20fc685c72b17af 0x2eca693cbab0b8a)) (q (w 0xc41738d558436 0x60459842e7804a 0xb140bb82ee9acf 0xc46b38bb282ef) (w 0x29ea6b3c2e7004a 0x212c4208845062e 0xc01788471062 0x198429180ef01ee))) (q (q (w 0x147417781ad096e 0x2b6c69889890a42 0x126422584570242 0x2a6c0e48aed1692) (w 0x17c466d828d0586 0xe6b382e7004a 0x42077c14f0ec9 0x3de1308aa101a6)) (q (w 0x9400182871949 0x1e2400d878e8007 0x1dcc3be878b0f06 0xb0c2a640258f02) (w 0xb9e02085e8835b 0x29ee0af81590e71 0x2a860af81710e5d 0x5740ac821b0e0d))))) (q (q (q (q (w 0x336e10d8188994b 0x359e0ac81530e59 0x359c39781650ea1 0xbac11081889acf) (w 0x1a8c589422185da 0x139427385b69627 0x20ec51084690d0a 0x171c18b88950d46)) (q (w 0x187c30d8393071e 0x92c66c89ef0dea 0x20d44078761107a 0x16de05f80750fce) (w 0xbaa03cc98500f2 0x336c1754d698436 0xc1688cdb85da 0x218a6b8c49b03d6))) (q (q (w 0x16dc41c4d73863a 0x7ac00180788b6f 0x340203cc5cb0936 0x2fc4f7821d0702) (w 0x1d42a5873f0496 0x126c0f5800300f2 0x7ac0018c3916fe 0x35c414482d10936)) (q (w 0x107c41e40798cbe 0x340603a8b7f8e7e 0x323a03cc49900f1 0x22944f94c8f8512) (w 0x179c23285890946 0x9a43c185330bd6 0xa243c7841f05a2 0x1de2452c4990e5e)))) (q (q (q (w 0xc66d4d71985a 0x139c4e74d758936 0xca43c48025063a 0x1a8c2e388830f1a) (w 0x1e043c58389094e 0x963c1878f0ef2 0x35d2194c523158d 0xc03c88a505a2)) (q (w 0xc6b3849b03d6 0x153203cc49b03d6 0x273e5d988a582f6 0x107c3fa4d7585a6) (w 0x1e66ba80789aef 0x35d6176817b1765 0x1c2203cc079175d 0x331e663872d02de))) (q (q (w 0x1c2a6bcc4e71009 0x107c43a4d7b914a 0x35dc39b4d7d8e9e 0x35fe24c88309aef) (w 0x360624d84991871 0x355e4f485c51aad 0x360e39f824b1465 0x18946ab8d858f02)) (q (w 0xc6c3c2750d5e 0x34da6c4c49b03d6 0x21ba6c5c9e900ea 0x11bc41f4d8d844e) (w 0x362e6c58d8f8ec2 0x36044e78d890946 0xa2424d81eb0006 0x5bc6bd8750939f)))))) (q (q (q (q (q (w 0xbbc652872f02ca 0xc4e78d7b8296 0x1c724e7c49b03d6 0x36466bf838b0932) (w 0x363a6bac9cf1ae9 0x30ea6c9c4a300ea 0x7ac0018d9300ea 0x30626c9c3eb0936)) (q (w 0x1e443c0878b1a6e 0x9d66c982749b2b 0x35d41108d891b2a 0xc4e782ed0296) (w 0x129a110c49b03d6 0x35a45d949cf872e 0x1d3c207884c9aeb 0x8742f88d389b13))) (q (q (w 0x273c6c881d9023a 0x273e25383810512 0x128c4e788a51b15 0x126c0f580031b02) (w 0x22966ba82890442 0x1d439f80bf1afd 0x2a6c0838b1f0292 0x189424d81eb0006)) (q (w 0x35ec11088a50d5e 0x88624d81eb0006 0x1e446ca8d37037d 0xc6c385f104ea) (w 0x774167849b03d6 0x884161822103ca 0x6fc1678d66837f 0x88424d81eb0006)))) (q (q (q (w 0x2dfc1c4888e837f 0x88624d84a3094a 0x5be0ae816f0e5d 0x5bc38581590e0d) (w 0x229603a87fc84eb 0x2eba4e7c5e31019 0x259a03cc079037e 0xb4c27541bf82f6)) (q (w 0x2c7e2898a3489d7 0x38c413809b0d02 0x104168813e8d03 0x171c6b24d378b32) (w 0x357469b8a551a73 0xa241f580e70936 0xb5c03c8aae94ab 0x56458d85b69acb))) (q (q (w 0x16dc24185cb081e 0x103c0ac80ff00ea 0xb5c03c85cb14aa 0x237c0c445b79aba) (w 0xbb4175821b03c2 0x29561618cde91bf 0x251c5a04d758b6e 0x2c7a6bacd75128f)) (q (w 0xab40838b0f075a 0x56411885f31916 0x2c8258fc2c7081e 0x86c4594b219982) (w 0x1e458f82c703e2 0x16dc6ba8bb305ae 0xb1c14488de8b6f 0x330616388de963f))))) (q (q (q (q (w 0x1a8c01e8bc10441 0x5241c0861b0106 0x15419780b50caa 0x6240918c4d0436) (w 0x116c0838465026a 0x2b5201ec49b08c6 0xbfc1ac801101be 0x197c1de8967007a)) (q (w 0xf65578a9d0466 0x994200802d065d 0x524457822080ab 0x118c22d810708ca) (w 0x52403a824a8443 0x22be5628ad28cab 0x14442d383e508b5 0x2b1256acbd30b06))) (q (q (w 0xc9c222847d125a 0x10041fe832f189a 0x2abc56a825919a2 0x2b561de85f319da) (w 0x5642db80ff0079 0x7ac16b807901ce 0xa2424d8ad4807b 0xb5c03c803d09e6)) (q (w 0x18c201ec5b701ce 0x171441744f382f6 0x5ec58e46318fca 0xf652a803c95ab) (w 0x2c766bb85c51af9 0x2f0643785c310d5 0x128c25383891b1d 0x20ec2e1883e9aeb)))) (q (q (q (w 0x28a40168b9c9aef 0xf44a34a29904e 0x35dc1c48bc0807b 0x35de1de8054973b) (w 0x35ee16b807901fd 0x88422e804f15ed 0x2b941de8915153a 0x128c23280df016a)) (q (w 0x13ac32a861b0d46 0x1e40f5865f1766 0x237a6c0c0b505ae 0x144411048df85a2) (w 0x39c32f83bd1716 0xa2412c80b502b2 0x16dc0ac80e71b02 0xb5c03c85f31af6))) (q (q (w 0x197a6c0cd65007a 0x197e16b80791aee 0x197a024c2d10091 0x197e6c08d650b6e) (w 0xff4200833f0889 0x20c40fa884a888b 0x2c6a422c845108e 0x334419f8c4d1272)) (q (w 0xef419783fd0802 0x360416b8079129e 0x9a41448845007a 0x16dc6bd8d650cbe) (w 0xa24680465f82b2 0x100c4a18d00908b 0xf4073865f108a 0x37411e8a9c8cbf))))))) (q (q (q (q (q (w 0x209c11e484583d6 0x1e4422826100aa 0x12202ac1eb05ae 0x8f616885330b42) (w 0x16dc69080550512 0x1566b2865f007a 0x355445945a194aa 0xf402a81f1058e)) (q (w 0x156271803d8b42 0x1c2c0bd82cf09e1 0x1a922d0cd6702de 0xd2c3c0877f0652) (w 0x32dc4a18c6b0806 0x32d43c585a10b32 0x359461687890512 0x15401e877901ce))) (q (q (w 0x5bc56a870a8653 0x126c46f416f9ace 0x1e0202ac0e700aa 0x3fc3c588a70712) (w 0x1e402a826902de 0xca43c780e705ae 0x15601e8d650f12 0xf43c882c31629)) (q (w 0x126c660403d80aa 0x129c2b986a282df 0x5bc01e43298712 0xf464780e700aa) (w 0x17143a7403d80aa 0x171438940558e6e 0x20fc00d886882df 0x1ea4416886f10ea)))) (q (q (q (w 0xb40d7401b8b8a 0x16860c089668ae7 0xf42dbc9850e5d 0x15ae143856a807b) (w 0x20f432fc0650e51 0xc0449c8ae4908b 0x15ac27d84d30afe 0x134e1438cb70b32)) (q (w 0xf414385a11765 0x32d426985f2807b 0xf6c4fb44d3850e 0x114458643db9726) (w 0x31742378c5e8ad7 0x1cdc20787e88b43 0x11145738ac49167 0x31fa46fc3bd18fe))) (q (q (w 0x15144c449678932 0x194e12686529313 0x1422279c4f300ed 0x151445145098a82) (w 0x2a7604e8c729147 0x2552573c3091891 0x17c40fc49558a92 0x7a610f81e8962b)) (q (w 0xf6a616cca514f5 0x5d467e43db8016 0x64e0c982249893 0x1a12112c451055d) (w 0xb240f44685898a 0xf6e1ed893683d3 0x22b229dc21f0a75 0x276641c883713b2))))) (q (w 0x237e1de88df065d 0x33a2635c5c70fd5 0x170c3704c73807a 0x1b8663981871986) (w 0x215c2e28a550fd5 0x63fc03d0dc2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(13,5111781310923741688066403838943280),(15,26296534923593984359268377),(18,5030631857608865222746496219480094),(24,1425454),(29,114908629901446),(30,106115153797167),(31,9335174029561080512725),(32,75264635291046463315312792),(33,117660227911766),(36,16980541633),(37,103366643654795),(41,282280252785984991811395010566),(42,138550948593688),(47,138554572750960),(48,12214255663),(59,117660630597718),(60,1004403328727646255),(72,465561775529117575319551556915063255744546),(73,282270278373146871828672757766),(76,139100771532939),(83,63475173277808086433841299),(85,16616891588724640790009755555990806549),(86,1139534415682797776),(98,139104395952245),(101,8302034753245873905809),(114,1121530463943147702),(116,1071967774539333786),(119,8264843959342521901073),(120,139104529899703),(123,7158165463548002771082),(125,16912957518),(127,1974494),(132,163425615864559321056148537350),(133,123615100178952994481725446),(137,34457485285851971472023562),(152,1099011914909302966),(156,1116992773347090489),(159,1139547611231649980),(160,124259780747418),(161,130854434496657),(162,8117414157133615890577),(183,102264246083600),(187,869297544232149145),(193,5132066197919072488653884682371286),(198,1974467),(200,163831125205002),(201,247607957310063223078670909446),(203,1819509228529057826),(206,16912375838),(208,10846928735012546469894),(213,71939609680754869359984774),(214,106115422748817),(216,819751900950118534),(217,8929224051753341321418),(218,133056008208589),(220,16912957614),(221,931039717331005828323848421448),(223,106115221397649),(224,1008923970047057953),(236,871585959133831136440144814112),(243,8744747586220979339412),(244,132503701790865),(248,139104865894587),(250,299615645461932311582263738393),(253,1071983716652630151),(261,9335174031210884989103),(272,41210936197346121962327582546363408406),(274,995407130697097386),(275,132506118127761),(277,123709823795354),(278,11289920815357093109778),(286,139104865894593),(293,102265051004955),(310,15089981642828732096546),(314,83572548182049),(318,1950141653927059482),(319,122105197422657603906060313),(332,151046518514938761147261861910),(336,7464553199813961816979552584138841),(347,123154966773791),(350,15033565280),(351,123617277192009961460531234),(370,702640709861367836),(371,626472924513693461712236642456),(387,9335174027360312295618),(396,3579060206902842753046),(397,1013431976244936864),(399,12618099930801560543254),(400,792721505884709000),(401,12027736550504451858438),(402,1040449725516693654),(404,2332756910304692370853152015638560),(406,122608969900166),(407,8486502191235264069766),(408,1080966175620202523),(410,7302553929377092452842147573727270),(412,1094496770006950035),(413,1067477921022230682),(416,133606300901577),(417,9335137990867450216649),(425,181424519471114),(429,76473708765680674348269762),(431,13245271208861257801798),(434,12886327360),(435,500916249596007452038377671161135122415682),(459,131951059804241),(462,1121523314298642585),(463,1085491219483205826),(468,1008921229120831632),(472,465561775549399984620713495498123246845983),(473,1522279351851835410),(476,999917329071677587),(482,1089988771796639890),(487,106115422945456),(488,139104933011644),(493,1135040161904246923),(497,102814740168782),(507,8966153550553824026798),(509,72846082666534654858248352),(515,1441253589946695712),(520,299616552525258930575983132742),(529,1121515618656944322),(537,1121520016837673154),(546,614085967522769794793001386134),(551,1139547611231699126),(553,16175087786),(554,1139540463063752892),(568,8523395679932774531207),(574,121509458231453),(578,1139544312227045589),(579,68010268680575800996765841),(580,1139534415615557826),(581,75263934305757314929655965),(584,138550947733535),(590,36574286124867380446691360),(591,123616834470152191827386402),(596,15973761226),(597,9335174031209475530946),(604,23757471843),(606,16242229475),(607,1139547057717338269),(610,206716307021912),(617,76473745663670770852094105),(623,9150666055327894225062),(624,1071983718196101225),(625,16912957470),(628,93696068076206599713513494),(629,1139516820946133137),(631,139104933011687),(632,1121502422705299616),(633,963872585375948886),(634,130857051857066),(640,133606636576970),(641,1044962119425318983),(644,1085494517279621265),(652,134156727894231),(658,121510599155912),(659,108202698242195238399959087),(660,8929066404872709161106),(667,702640713217089569),(669,9187564047073665368209),(678,106115489857681),(679,1589801458478759958),(685,130307766091985),(693,1090000867028189339),(696,1139516821147484305),(697,126457193283751),(699,16309346506),(702,7084252339176946802719),(710,13872496542212319518776),(711,1950157048700657686),(712,133603213631627),(713,188022327369750),(714,1974447),(715,13724936101522781667380),(720,9297861653862831333457),(726,105565599457344),(731,10200932376),(734,2072733),(740,224308694499386),(742,309521583996816496009782427728),(748,12618036865563303231567),(749,16240984123),(753,105565599539264),(759,130854837149866),(762,8781690634857973473415),(763,4464580488031405129753),(764,14647012050793696149510),(765,1121530463808970936),(766,14942159955973048975366),(767,15089733908562725388294),(768,1842027226665910306),(769,3449143),(770,3023169),(771,3514655),(772,3547439),(773,846779544618262559),(774,8966117537701804040339),(775,3449113),(776,3514649),(777,3547417),(778,16241942714),(779,1116998270905163831),(780,3416349),(781,3383583),(785,9150593972441799458873),(786,3547423),(787,1769969632627982370),(788,1121529913046376658),(789,217711624732730),(790,219910647988282),(791,1004405532986228875),(792,16913031354),(793,106113677860911),(794,1094496768799236243),(796,130853629149233),(797,1346631267655155746),(800,1445681871819456550),(802,3481903),(804,26599578134329822517215302),(805,130854434496561),(806,1819518576525467666),(807,3055923),(808,222109671243834),(809,83568722632727),(810,86445058993828788485480470),(813,3547447),(815,1116971880478793759),(816,124804368777350),(822,3547457),(823,9150422813659485626426),(824,1139543211440177346),(825,842257798015721503),(826,3187015),(827,14942313105852063088706),(828,15052993570294320398402),(829,3252579),(830,3285347),(831,3187019),(832,40380148437379194891215309930411253894),(833,9335147000266197999803),(834,62476231120297846563851675032787419202),(835,1121528814205984976),(837,6774572421017909044438524787998786),(838,3514703),(840,869283245211238416),(842,1661881594719895584),(843,139104933011613),(845,8191327264457543041159),(847,16175087821),(848,80273610948643),(850,34156139369260888915304480),(853,9335151509363584729282),(854,80273610948675),(856,80273610948709),(857,80273610948638),(858,1035908187906162790),(861,119311240405195),(862,12987052816778589241376),(863,133605092835482),(869,36574286156395326617550880),(871,1089951383434608754),(873,9335169527061703000269),(875,96723400612527874823880736),(876,1080944184179867760),(877,68623707732133345900019043124610875426),(879,139104395927753),(880,9298248990374591995951),(881,132507124736170),(882,702641815480746012),(884,1949911),(885,1116972981198831736),(889,657604719695413264),(890,3579060201952221806617),(891,1544791853705740358),(892,34155991763780352463994912),(893,9150548930945954291766),(894,837771247530205330),(895,34155991763778151360233489),(896,3416445),(897,7627097171416228316220263823319101),(898,1103514963975757970),(903,15972311079),(921,13577348635934461657136),(938,102816283967627),(948,1035930179346415643),(954,1008923974476701785),(969,76473745668182069678317762),(973,126455515504777),(975,1013431975908974737),(978,702614873418768417),(982,106115490054193),(985,138554908754137),(987,133605830877331),(988,15033811040),(989,9150679567226287751366),(990,67103352950434546278785162),(991,103366643630219),(994,16175087803),(1000,1612380482799722566),(1037,11806208973589243494429),(1039,1094477526137757831),(1043,1035943925054292115),(1057,75263934305763912670789792),(1058,136349106503711),(1083,133605160050886),(1084,200119438647372),(1085,846779546028163211),(1086,12322934001327489499206),(1087,121510599205058),(1088,1139543212379734217),(1089,3383655),(1090,2941249),(1091,2629919),(1092,1445673074652561430),(1093,9150621011627119288416),(1094,3088695),(1095,9150666047626010296409),(1096,1950155949793017888),(1097,102816283074587),(1098,3449209),(1099,3088705),(1100,3088753),(1101,1697919188905623600),(1102,133606233923782),(1103,977399330331181209),(1104,3383599),(1105,1094502268303753416),(1106,105557411618847),(1107,299615645461932312132019552281),(1108,36574286124865180886564896),(1109,12986944725439260139551),(1110,13872496542763753201752),(1111,9298276039463033053394),(1112,133603213631642),(1113,7896044216647773003834),(1114,2941281),(1115,36573843430029008950460454),(1116,1139543210836107409),(1117,1080943081916342302),(1118,1008885488952279121),(1119,3481959),(1120,15973843139),(1121,136355885326525),(1122,34156139369251542462447686),(1123,36574286124867380446887992),(1124,130854434422830),(1125,37480722248663320767037474),(1126,11142297321521979711530),(1127,828762948495417479),(1128,9335115471767922434203),(1129,11806425149669892284448),(1130,138548666589208),(1131,8191322754810400415879),(1132,123158188392481),(1133,8965991420966902775942),(1134,14362722390),(1135,5030639292806511193128895627067542),(1136,36574175493949131160223792),(1137,16174768303),(1138,8855450587357031080093),(1139,16980541611),(1140,995401079087431744),(1141,139104396050640),(1142,1013430875457847450),(1143,9187564043226314105007),(1144,1139547611231568050),(1145,1139543212849643722),(1146,1121530463808848073),(1147,64684283546847403920375894),(1148,3514721),(1149,2892097),(1150,1445708812874547232),(1151,3481935),(1152,8892344075504450085024),(1153,36573843362462369485094944),(1154,29319845686888028321480733),(1155,1134987379708313724),(1156,864771402066083904),(1157,1008886590141939808),(1158,837749804301860922),(1159,130304678641818),(1160,139102986444960),(1161,107214867234971),(1162,14899970243),(1163,3383607),(1164,36574286084320138514333728),(1165,11843201539279130247199),(1166,19647073926779507122053142),(1167,2810167),(1168,1292563883072208918),(1169,3449175),(1170,2810143),(1171,1292581477405999126),(1172,3383639),(1173,4612122915974116933661),(1174,1076485120411271378),(1175,1292563883072307222),(1176,819735405792378934),(1177,106115489980576),(1178,139101174358176),(1179,16913416378),(1180,139103053611202),(1181,9150593984536427307062),(1182,2892119),(1183,14315123807345938333762),(1184,133051108532248),(1185,1139547611231617208),(1186,103366643761291),(1187,138554705829919),(1188,113643491624268673533354039),(1189,29319845722916825407553568),(1190,999917878961684627),(1191,122060220686486),(1192,129755929600175),(1193,133606502359210),(1194,127005875372207),(1195,3383631),(1196,29319698112943136233275424),(1197,105562780467247),(1198,1139547611231748312),(1199,623997043402050974995499638963),(1200,2941271),(1201,139104395731104),(1202,106115557163168),(1203,133605160050823),(1204,100949475365906288218857546),(1205,9298276032309361516649),(1206,127005875364010),(1207,138550747488286),(1208,1134992872366907451),(1209,8486340029205837258813),(1210,102816284008602),(1211,130857387450534),(1212,13208413754460270542886),(1213,783706608773414958),(1214,8191029988944757440598),(1215,80273610948686),(1216,9150670558927857172656),(1217,842274297670213779),(1218,83566038081560),(1219,3481969),(1220,133606166577322),(1221,15973564605),(1222,1661894789933236280),(1223,11806208971939372072977),(1224,133048558018607),(1225,130854434504879),(1226,2028448957264014187361744988487686),(1227,247607957051741242705001398278),(1228,1693488165703065656),(1229,13872496542762679066649),(1230,1116976274834137143),(1231,102266796220470),(1232,1974487),(1233,13872496542762075086873),(1234,13208332681418425950255),(1235,1400676665629884454),(1236,13872496541113814548536),(1237,139101174235281),(1238,9335016373882610393174),(1239,139104597450972),(1240,864757652734271518),(1241,9335052415876587913410),(1242,999917328333758611),(1243,136355885498585),(1244,16241279023),(1245,19647258430258388293386262),(1246,8781695141208057626798),(1247,139102985822317),(1248,1008885487811026975),(1249,123154966773807),(1250,13208332681419566997542),(1251,999920077649698963),(1252,130854568714410),(1253,15973458095),(1254,1121520017039089872),(1255,138551351525440),(1256,138553499009120),(1257,139104396050608),(1258,14899765402),(1259,11437373169657520209951),(1260,931007080798546810400097894478),(1261,1139544860908855483),(1262,16241770621),(1263,29319661219450040407744537),(1264,3449191),(1265,1013431426757615810),(1266,999917328870465671),(1267,8191349782456284315798),(1268,138546787246127),(1269,1103501219409232066),(1270,1013429227600052418),(1271,29319698112917294823981078),(1272,123709890822338),(1273,13872496542762007986201),(1274,9187577558973267247304),(1275,122059885076619),(1276,8486326530506415587462),(1277,684627416971264024),(1278,133055268962363),(1279,111225344855148633803726895),(1280,871582329921136333856434470944),(1281,68010268680587349425651862),(1282,9150454358654328242328),(1283,1094477526070509718),(1284,1013431976446238880),(1285,1094477526070542490),(1286,106115422830746),(1287,1013431976714641568),(1288,139104060383445),(1289,100059182391327),(1290,12987016787981636993041),(1291,279807093454708262015361998880),(1292,1094496769738989718),(1293,139103120760986),(1294,133605831188693),(1295,1094498969164882074),(1296,12986944727638752886809),(1297,139104597319868),(1298,999917328870744214),(1299,26599578134303431016529942),(1300,599232500034174211926862971030),(1301,1292586425544015904),(1302,105560699969583),(1303,122059885224090),(1304,851278746333962378),(1305,10551929440923711389721),(1306,1094498968359362743),(1307,8302034753246612430993),(1308,134156727935186),(1309,11806479192865420607517),(1310,26296202859679909463449626),(1311,4464634531228745654297),(1312,1071959525382807583),(1313,9187564047074940551344),(1314,29319698144468883111936022),(1315,1013429226861772953),(1316,62480206769723252257225476491819876377),(1317,10551803340134145040406),(1318,1950089428668399638),(1319,5756068777307792465944),(1320,139104194674893),(1321,1085484072456175761),(1322,133603616317623),(1323,130857051701387),(1324,29319845722928921511723030),(1325,1445717610041507888),(1326,4464548965583463874585),(1327,1544765462205054998),(1328,12987070831177165439005),(1329,4612122915974116999197),(1330,16926990841650492131721238),(1331,1139547611231740086),(1332,1589827849979445286),(1333,819750794995089439),(1334,13023793146800791306265),(1335,13873054991865252077593),(1336,1117015863091470423),(1337,13577312604388730871887),(1338,26599578080260235488083990),(1339,26599578080272879938953242),(1340,12987052816778052313120),(1341,864774697848676383),(1342,123615100291544634567647238),(1343,16175128798),(1344,3514711),(1345,1071981519508463782),(1346,139104530301141),(1347,8302034751047790174353),(1348,1013431425616593053),(1349,1589788262728417302),(1350,15906619595),(1351,11806208973589042167833),(1352,999917878962176135),(1353,14905514202092173467682),(1354,69521425955105635693035714),(1355,129757338747019),(1356,36574286084320138514137113),(1357,12953542810),(1358,103366643605651),(1359,1089951383434608765),(1360,83569393803297),(1361,10551929453568162258970),(1362,1121515617918664857),(1363,106114617417881),(1364,1099011912292032595),(1365,13208413754460270772294),(1366,1121502421899804825),(1367,1892574),(1368,71939646596776410226426050),(1369,819734302320672799),(1370,11806461178467179749408),(1371,1121530463808970968),(1372,9150404801458388541468),(1373,1139547611231781084),(1374,8523395679382683443335),(1375,1892567),(1376,103366643761309),(1377,15101214925),(1378,133605831155925),(1379,9335174031210750476482),(1380,5030592245946530158944270576828599),(1381,1139540462862295197),(1382,122060556353741),(1383,11806479192865622130720),(1384,1139540462862344349),(1385,9298276039463033012434),(1386,12953297041),(1387,116561857282242),(1388,100065222246431),(1389,16980345019),(1390,9335052415876789240002),(1391,132502896590993),(1392,103366643802266),(1393,1139543761531543739),(1394,139104933011676),(1395,8892344075503443116185),(1396,9150670557827942711496),(1397,999914579554689163),(1398,1089974476467519658),(1399,133606166700245),(1400,3579060207452397232153),(1401,1040432681274515591),(1402,12654903332112488210463),(1403,873796744135131270),(1404,1116992768381034553),(1405,1013431975707648145),(1406,1445722007819452472),(1407,299615645461891771489036132384),(1408,4888650045273050160963861810184224),(1409,12507189738243388162054),(1410,139104395952316),(1411,842273746773524627),(1412,1139540462862344379),(1413,122060556288147),(1414,133056746307754),(1415,26599578134303431016529945),(1416,1085498363825406097),(1417,1855604549021794336),(1418,122607359090854),(1419,16107044911),(1420,1139532765811146906),(1421,16980344989),(1422,9298276008121984622681),(1423,76473745578086434610798744),(1424,139104463233217),(1425,849303339624973870246088081440),(1426,1094478076094660755),(1427,936828446482432033),(1428,8117414157133615882380),(1429,2535581007851665260734022372622370),(1430,15532703509397612847192),(1431,106115422879904),(1432,132504104689824),(1433,123709823844512),(1434,16980541660),(1435,34155991687204313848217632),(1436,8194885798074592952549515871928352),(1437,13208337187768711700559),(1438,29319845722916825340444701),(1439,819717261098623030),(1440,138546786983967),(1441,73450582312183234219262006),(1442,827042477460455760500823244872),(1443,1139547061408899243),(1444,103366643761299),(1445,65289853400915678606860424),(1446,9335169527061367455961),(1447,11806461196059701379097),(1448,8892402627248079315142),(1449,1085473625686147217),(1450,7674768884197953249416),(1451,1085498367919333575),(1452,1085498367919333552),(1453,8892402627796627103889),(1454,1445708812606111776),(1455,1085498367919390909),(1456,1139543212849233950),(1457,85771571437601),(1458,16617053865335653605904364094353457158),(1459,1071952929990516775),(1460,10551785325185745502233),(1461,7261830577983853547571568783458310),(1462,8296332496021207130562548075782162),(1463,103375628089503363965288518),(1464,130307027779789),(1465,11812593803),(1466,4827785482278861670450123736801302),(1467,1094478076094898330),(1468,1117025214578606255),(1469,8154397742012795330696),(1470,113643491678320666228744217),(1471,1116976276981882958),(1472,29319845722916825407619104),(1473,8966135548799832473746),(1474,8486502191231237513350),(1475,1094492920508293259),(1476,8966117537701804040345),(1477,133605831139506),(1478,8966135551548611543186),(1479,1040432681274695830),(1480,122060555894923),(1481,122060556165259),(1482,11806208973588706598929),(1483,1121528813870317752),(1484,8523364152535621886146),(1485,120960373448843),(1486,1135040163111247953),(1487,6774522901905032740218755923238930),(1488,126450682945583),(1489,134706416558269),(1490,8486511180284925698087),(1491,76473524208156399027896474),(1492,299610809352780439751368310816),(1493,12483428410),(1494,131951059927087),(1495,12885426223),(1496,9664323631),(1497,1179695),(1498,684613670324084766),(1499,13577312602188029493265),(1500,123151745409071),(1501,12617969311018801094687),(1502,12483674170),(1503,8264843975289668640829),(1504,138554707411056),(1505,1425552),(1506,11677589521),(1507,37783396393906147640672288),(1508,130857454854339),(1509,8929021365024385925136),(1510,864753256096997423),(1511,458071970269077539887304269856),(1512,824256600088977543),(1513,1135043461848514738),(1514,11812593834),(1515,138546787246097),(1516,8357145076113027251948350610014240),(1517,130854434496666),(1518,12550815898),(1519,1094505566838505638),(1520,8486466149785069477952),(1521,1094505566905884838),(1522,869298093987930257),(1523,1139543759182545066),(1524,65289410570967669760229511),(1525,15973343398),(1526,139104194674875),(1527,16980394159),(1528,68010268631032906560807060),(1529,73450730043779953600913542),(1530,12986944725439192760337),(1531,1139547611231781052),(1532,819711762869313590),(1533,12550791334),(1534,1071980969685639343),(1535,102816082485383),(1536,67103352950441142543122578),(1537,1071983716719779975),(1538,1013426478418247825),(1539,16912449583),(1540,1139540461520175292),(1541,11476639774),(1542,12550799535),(1543,15906332847),(1544,16175087791),(1545,136347495292959),(1546,122060555919499),(1547,9335174030111037694146),(1548,12987016787981905813536),(1549,123709890822174),(1550,13577348635934797389872),(1551,111225640025577860217970735),(1552,139100771664029),(1553,1139516821147680944),(1554,1121528814205984944),(1555,71939683490265104851001514),(1556,72846082666534655126831298),(1557,914332989407846546),(1558,797220703438118943),(1559,16643981359),(1560,999920077649698973),(1561,133606166700233),(1562,131955691233424),(1563,16911917086),(1564,1117015867252736089),(1565,963853889651286094),(1566,70428415494743934782554306),(1567,8929233021562488823895),(1568,138555109081147),(1569,1818799),(1570,15973351599),(1571,9298167905236373741599),(1572,8302034738949739716753),(1573,15503081502),(1574,102265051635847),(1575,122056126210131),(1576,1080963972637270070),(1577,1013416579524960410),(1578,68010268676079900903882912),(1579,12987016787981637378080),(1580,9150454358654328373400),(1581,130853629149329),(1582,1134986279256858705),(1583,702640713217220636),(1584,138555109621880),(1585,130853696299047),(1586,1135033558256771143),(1587,74962293209700666021634215),(1588,1135030261869674529),(1589,123157785501792),(1590,819740354534367366),(1591,128103306305670),(1592,123709823729818),(1593,9298249007417693495343),(1594,9298276039463032807607),(1595,1139547061408899260),(1596,1139544862049951931),(1597,1135040156803350662),(1598,13872496542763753201720),(1599,9298167925581299327023),(1600,999920077112828061),(1601,1914091971019407408),(1602,657601420891381791),(1603,1089995916675768490),(1604,102815746990234),(1605,1094478076094898346),(1606,1139547061408858300),(1608,80273610948655),(1609,1139547609755197624),(1610,10588976087196683132960),(1611,136903225057464),(1612,9298262511619103187123),(1613,124258371362986),(1614,130857051742378),(1615,1040432681274720431),(1616,1022438075786420378),(1617,106394807241541537069924384),(1619,56630687883294),(1620,139104395853969),(1621,15503171614),(1622,1135044011537268920),(1623,11437499272096421175318),(1624,133605092581515),(1625,1035927975088218151),(1627,1139547611231748280),(1628,14942159963120948469778),(1629,1089973374204067974),(1630,139104396001450),(1631,1139544861982597307),(1634,963870386016215063),(1635,702645114417979425),(1636,963872585039691799),(1637,1008885483583037465),(1638,9150620988537844391975),(1639,136349106503727),(1640,133605092442262),(1641,133605092892873),(1642,133606300901530),(1643,11437373169657520111647),(1644,10551974491763392094230),(1645,8265010643116403949720),(1646,123151745146911),(1647,133603280773303),(1648,136905372786877),(1649,15033172015),(1650,11806425149670160719904),(1651,11806208974138932191257),(1653,1035911484024561697),(1654,138555110088899),(1655,1099011913835569335),(1656,9150688561780017922200),(1657,117657408553007),(1658,117659422294102),(1659,122408351372412926619615298),(1660,139100771704989),(1661,11143175525098584399910),(1663,123315045737123898500644930),(1664,9150269661035584938015),(1665,12550791207),(1666,127006143865007),(1667,15906332826),(1668,130855642677418),(1669,138548129792079),(1670,1094496770007195795),(1671,8191318186330660544543),(1672,13577312602188029632529),(1673,1396207697397170198),(1674,1139544311153205436),(1675,16175055023),(1676,139104395854000),(1677,9335151503314928599234),(1678,15237276345301798739990),(1679,8892344075504718160017),(1681,963870386016665623),(1682,76472860125376342553804960),(1683,16912957584),(1684,130857723052207),(1685,76473450493247043673759920),(1686,138550143057951),(1687,1548463),(1688,15973564593),(1689,9335174031210750664882),(1690,873801142450143366),(1691,626472924476799973565153083544),(1692,102262299287583),(1693,130856850530459),(1694,702630266581557309),(1695,11677589535),(1696,842270997188567071),(1697,108202661326189092844003375),(1698,16980074650),(1699,1121515617851555993),(1700,9335115473417257050290),(1701,139104395952315),(1702,9150404794861318774800),(1703,279803768724178326555694850080),(1704,139104865443997),(1705,123314123386407213708361757),(1706,12953460783),(1707,138550947995695),(1708,12482723887),(1709,16912072763),(1710,16912957487),(1711,1008885487811289119),(1712,837748699420811295),(1713,299610809352780439751368302624),(1715,85772108308513),(1716,106115490054289),(1717,139104395952285),(1718,7674768860558251925640),(1719,240186664156269352916145717279),(1720,16241868830),(1721,8855473044873370263623),(1722,106394769987724187775205408),(1723,73450730043779955882909846),(1724,8486367031562886520896),(1726,9298275989428407902297),(1727,14965981262),(1729,708157923277918343473653874719),(1730,86445058993886516537311264),(1732,9298122867041077305433),(1734,9298163430225458724976),(1735,1134992874514653262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1a647cca70f11 0xc743f34ca5882a 0x61c5d94ca78fde 0x1de2660cc7f196b) (w 0x32d43c24cc38b8e 0x4346b04ce9807a 0x337467442e585ca 0x30d42564cfd807a)) (q (w 0x11dc51189b70b46 0x61c66082c701fe 0x171c38945a399fa 0x1cda690c727186b) (w 0x35963a58d618b8e 0x61c2d180631a41 0x30aa2d1cce919fa 0x161c22e845b0466))) (q (q (w 0x10541728b0e9a43 0x116c2888d2085cb 0x20f2587c3ad08ee 0xb941fa8867063a) (w 0x195430f8923161e 0x19439f42e5817e 0x295467982e50e0e 0x5fc0c38185155e)) (q (w 0x33a42d185f319fa 0x270a172ccc10296 0x2c7c3f545a3807a 0x31cc2d181810b8e) (w 0x168e01e82e510a6 0x34da587c0bf1495 0xa242d18c7f09a6 0x15fa172ccb505ca)))) (q (q (q (w 0xe0444d44d38602 0xc6c22145a38b6a 0x19bc3f4431b8966 0x2c7e0aa87089137) (w 0x1dc2527ca4f0e5d 0x1daa639c791029a 0x2eca63fc78b029a 0x2b0265ac2e5035a)) (q (w 0x32d449b4ac1858a 0x330652384b2996b 0x2c7e527814d163d 0xfee257843507f5) (w 0x3232674cc6b10a5 0xb4465a8c8d8a66 0xb442784cf3996a 0x32d61728cb519e6))) (q (q (w 0x2eda679c1d51915 0x1f9c273898d931a 0x1fc433787130fde 0x26325dbc7e90fea) (w 0x1cac4b5883f082a 0x171442688750e9e 0x2abc5db8bad131b 0xa1c67981fd0436)) (q (w 0xb9417782ed04d2 0x204a5d6c0ff196a 0x7745d645938b26 0x2b4c56284b2976f) (w 0x15641d684b70702 0x220c4c383ef1556 0x16d437386ed1252 0x1fbc3f384e7063a))))) (q (q (q (q (w 0x1fa43f587f50cde 0x21420a85a28ddb 0x1714426874f12d6 0x78c376898d1882) (w 0xb0c1438269007a 0x2eb41728bb705e2 0x22da2d1ccb5155e 0x1f9c273831d03da)) (q (w 0x1fa43fa866f0fde 0x1b9c1e386da83db 0x2142da8381180a 0x21a441f81e3082a) (w 0x2134395874f12d6 0x171441688570f52 0xbc414382690ad2 0x81c0f68c2f19da))) (q (q (w 0xa1c134803d0b46 0xb945db82f10586 0x17c65a8aaf175a 0x7b607f8bad0586) (w 0x2442103c21b1385 0x2df439f45a388ee 0x19be41c883d106e 0x81a376c4770961)) (q (w 0xb9401e82ef0b46 0x7b60f682d103da 0x81e60e88991159 0x1faa172c22f0021) (w 0xc244cc7e9081a 0x2554018498d9886 0x2cb62068b2c96fb 0x2d8c38f80ef0f09)))) (q (q (q (w 0x2d8e2a3851a81df 0x1fba5d6c5c50fe9 0x21325dbc8690b8a 0x24ca620c857081a) (w 0x33241f84933859e 0x31fc3a447e98fd2 0x32d62e1886e98ff 0x1d92679c5c310e9)) (q (w 0x1b845974cfd829a 0x1b8652a80311aaa 0xc3617e830d1591 0x20e2564c0650e45) (w 0x310c3704b2f80ca 0x34de03287248dc3 0x35562a3820f1889 0xef456189ed1529))) (q (q (w 0x2e865d088369af7 0x310c01885c51ab1 0x310c0188c070dc2 0x35661de845a8dc3) (w 0x253c60289ed1405 0x8f4370439b8736 0x1b841638c8c847b 0x11dc6904a0394aa)) (q (w 0xef423b892d077a 0x1d440b0870a925b 0x7b20b0cb1f149e 0x2c6a0f6c031125a) (w 0x338c0f6892d891a 0xc411e85f3007a 0x1fba0f6c6e11406 0x171c3f8423d8b8e)))))) (q (q (q (q (q (w 0x211c20688509407 0x171c3fa4a4f90da 0x226258fc87114ab 0x33a458f840d13fa) (w 0x1a1644a868493fb 0x28520f6cc4303d9 0xc041864a1582ba 0xd64110430d8612)) (q (w 0x32c40fb4b1f877a 0x160c1f08444991b 0xf04306823301ba 0x253606e894c99d3) (w 0x27ec690c28315fd 0x360635a89090db2 0xa0c4fd4d8787b6 0x2a843bd4d8b9212))) (q (q (w 0xf6c54f4d9194f6 0x30e46c38030953f 0x7b46c881ed0936 0x27642e189909b0f) (w 0x128c3538895180e 0x27e04f89c708ca 0x27624c8ca2d03dd 0x191c44a88f918ae)) (q (w 0x9740cc89910c86 0x47c15981bd013e 0xc411781ed1782 0x364424d8c391b0e) (w 0x35e42da409f83da 0x1a9c336889511a6 0x36440dec4a70d5e 0x9a40188bc1173a)))) (q (q (q (w 0x30e40f68937013e 0x2a7c483409f8936 0x47c4ba425d87b6 0x27e04f825d045e) (w 0x9763f081710e6d 0x281a04fc09f126d 0x151c34083db835e 0x1fa2321c09f0be6)) (q (w 0x1a8c6ab89291ab6 0x117c1d684650946 0x126c61c835908c6 0x2612323c6430062) (w 0x46c0128d7514da 0xc403b849b1872 0x190c02f8647020e 0x355c337464783da))) (q (q (w 0x119425186a7112a 0xf0c2c1858908ba 0x18946c1466f8466 0x35d401286af1aae) (w 0x191c6c0866f022e 0x7b403b803100be 0x126c61c809f0c86 0x27e0f68d911886)) (q (w 0xd640e9890f1619 0x3744fc46438242 0x190c6c04647845e 0x25046be466f8062) (w 0x7b4323866f083e 0x7b46218d91013e 0x19be2c88d808c8f 0x19bc20f859113f5))))) (q (q (q (q (w 0x36442a38ce90062 0x7b424d86470be6 0x25c452e4647813e 0x11943bc872f0ef6) (w 0x1afc22d82210236 0x360446f8359016a 0x126c37483bd19d2 0xc404f893703da)) (q (w 0x310c0f68d910c8e 0x2c1a04fc647163a 0x190c63d4221835e 0x88606982208c87) (w 0x190e621809f0c86 0x191e2e885cf1295 0x8842c8866118e9 0x27c32185f30a8e))) (q (q (w 0x252a321c9370443 0x1fbc10385d50ba6 0x1da103c5c50c8e 0x1fdc0f680db0036) (w 0x6c6bb80768c8f 0x9a4323856903da 0x81c43487f715fe 0xc44e782050ad2)) (q (w 0x88404f864303da 0x81e0af84e28037 0x7b411089cf0036 0x6e110805f1886) (w 0x100c2068b8900ed 0x27c11086430036 0x7343aa401b83da 0x8bc0258010813f)))) (q (q (q (w 0xd92110c2cd055a 0xa0c2db464383da 0x2e4a2dbcba115fe 0x191e102894b08ca) (w 0xc432382b50f7d 0x8bc5ee46478c86 0xc40f686471b02 0x48408f8d808cdf)) (q (w 0x19be01881ed0cde 0x1a0620f8d010e5d 0x7b46c880310cde 0x22b44df8c1e8cdf) (w 0xab617282ac8eab 0x1efe2538389106d 0x22544c388f90eaa 0x199c334866b08ca))) (q (q (w 0xab415a82e11296 0x81400d864713aa 0x484323c0310c86 0x128c1e986768eab) (w 0x198c35188ad1672 0x186c1c78393112a 0xf4e0a489ef0c3e 0x25f4367832912fd)) (q (w 0x139c1e980b507b6 0x1ac435086ad0d66 0x41c3aa811f0d6a 0xca601886430c8e) (w 0x23da1edc0990035 0xb2c156464781b6 0xf6c323897d001e 0xca4206866f0036))))))) (q (q (q (q (q (q (w 0x191c08f897c87b7 0xca420683db0242 0x1dfc11043298cde 0x57c0b5801b0ea2) (w 0x1d42110c6430652 0x45435941198232 0x57c11081190ea2 0x466321832902d6)) (q (w 0x464110cb170061 0xca632082e08233 0xf6e090811f0db1 0x7b45d786810b6d) (w 0x119452c45b78062 0x1906231845f075a 0x36c03b840d06b2 0x4640f680b50b6e))) (q (q (w 0x19be34a85588b6f 0x11942418b3d0ec1 0xe243f3835908be 0x1a0627382050cde) (w 0x28a22edc5db0fcd 0x1a561fe83ff077a 0x1a04201840d00ee 0x25cc4a546818062)) (q (w 0x2e82350c4650906 0x7b42db8baf0d02 0x16de08c80310036 0x1d6c340c4831721) (w 0x1d42358c77b02a6 0x1ac40b5815f0d02 0x16de00d81ed0b6e 0x98a340c0d312fd)))) (q (q (q (w 0x171c41d8233035e 0x1cfc34080110fce 0x9a4141838913aa 0x139c1028aff0cde) (w 0x253400842638062 0x100c2068077061a 0x98e24d81ed04c6 0x100c206860d00ed)) (q (w 0x21941e1845d0d42 0x98c3f786b50b8e 0x16dc08c801b03da 0x98e0188643040a) (w 0x1d446b884830671 0x98c0b5815f0d66 0x46400d85b70c86 0xc361c487fc84c7))) (q (q (w 0x32e432e80b70509 0x91410081970c4e 0x1b2c0de866f13de 0x1e6440187f9061a) (w 0x1ce20dec80509ce 0x103420f80771712 0x20243bd81bd0806 0x41c018824d0b8e)) (q (w 0xff403b41bd8fc2 0x1d6a122c403081a 0x6f43bd81530236 0x15f62be877a850b) (w 0x6f41428909022e 0x1cec1e9872e837b 0x2bfc14187450e62 0x186c589845a850b))))) (q (q (q (q (w 0x945138149075a 0x2d414280db00ee 0x6bc132402583da 0x41c57f8269004a) (w 0xc408c81bd009e 0xc45d0826303da 0x1cbc58f8d64804b 0x1dc34a80b501b6)) (q (w 0x94201840d083e 0x199a012c1ed0232 0x2cf417084690d0a 0x203c3b085c70572) (w 0x4206dc4e70fce 0x36c08b8483122a 0x19bc1c4838f0726 0x2e8410285cb09ce))) (q (q (w 0x191c4fd40db8062 0xef465d42858136 0x1dc14282450146 0x9406d840d083e) (w 0x6c08c8263037a 0x46c3a8401b83da 0x1acc08b8750804b 0x6c0b5815f004a)) (q (w 0x4640f68263037a 0x14442f9401b8442 0x36e28585ea804b 0x295a08cc25b17f5) (w 0x6f62a3811b83a2 0xaca00dcc430035 0x1f9a122c1cf045e 0x57c3a842638b8e)))) (q (q (q (w 0x1e02142c57d02d6 0x11721c7c7fd02be 0x57c35943938906 0x120c3b743d39212) (w 0x304c62187c28afb 0x4200dc01b0f1e 0x9140e7852105fe 0x14865a38cbc848b)) (q (w 0x2de22dbcadf0e4d 0x75c65e460d8a5e 0xab643d82ac8c4f 0x329a321cbe10ff9) (w 0x1d6a323cc650b8a 0x161a32ec80d08de 0x6a051c0a10146 0x5c4383468181fe))) (q (q (w 0x171c404468582e6 0x5a438a46958fc2 0x2cd229bc5370eb6 0x1cba350c59908ee) (w 0x1cfa358c78b1a42 0xc3c68d46b582ae 0xc0417e83f88e4f 0xc4c1b681b285fb)) (q (w 0x1d1606e8b8486db 0x116a3aac3bf138d 0x194c69147c386b2 0x27b41de8ac28ca7) (w 0x1cfa3f4c42106b6 0xbf45cc487b882a 0xcf41fc48df90ee 0xc040078b8291ef)))))) (q (q (q (q (q (w 0x185c3e4490f8606 0x253603287089283 0x1c224b8c5c51019 0x1e124b9c15b02a2) (w 0x9d613a87431996 0x1c6a1c7c38f1065 0x5ce41987fd02e6 0x1d6c39c814d0ef5)) (q (w 0x25fe0ab872c92fb 0x1fea4c8c27716e9 0x2f444449bf82ae 0x19438a49c799ce) (w 0x1d0c0b6871e939f 0xc2f946858d0a 0x14fc297856293b3 0x28b61d084b29453))) (q (q (w 0x25fa37ec09d0df9 0xe84543497f82a2 0x1e040ad871a94af 0xc9c46b4a598ffa) (w 0x1d940a8878491af 0x522142c2851002 0x86428449219242 0x2bc06a80fc8a13)) (q (w 0x14ac29f8b5894db 0x1e041c4878a950f 0x1a6e06f869a953f 0x1bca56fc20505b9) (w 0x61c5164b07829e 0x293668e8a4c945b 0x1222589c6af0d46 0x1e943fe4b1d884e)))) (q (q (q (w 0x1cbc0b187508f4b 0x20fa4bec97d12fe 0xe3459b497f9a7a 0x1dc40a8880c871b) (w 0x2ce647c8c18963f 0x310a59ec1cd0021 0x67c3ec4b47892e 0x59c3854b7990c6)) (q (w 0x18e41714b858ea2 0x1e963d288328c73 0x12e443c867b0d91 0x1f4c0af87768d93) (w 0x29a625b8a689713 0x322a5c8c52b1811 0x2e12026cb77009a 0x2d9c129497392e6))) (q (q (w 0x2d9e336865b05c6 0x2dde41d80750f81 0x1dda269c30309a5 0xfba329ccc50ca6) (w 0x24941fa46f78dee 0x2e4e03a877e970b 0x2042489c91313a9 0x107433c4b939726)) (q (w 0x1c458144198832 0x33940fe8b7c883b 0x7140f9467985c2 0xd3c2e04b038422) (w 0x20c02c818a96fb 0x1d1624c87449733 0x26525cec11d1911 0x265204ac3cb012a))))) (q (q (q (q (w 0x290a1eac3d5011a 0x14e45af49958a82 0x2d7e5cc80869487 0x26522cfc59f156d) (w 0xcba4cac68703c2 0x522413c007104e 0x23605b80eb011a 0x2c3255bc4790961)) (q (w 0xe245ae4b9986e6 0x198c36b89f296bb 0xa0c30f861b112a 0x2f061aa84228daf) (w 0x129c5f0c3891075 0x165c327822c9827 0xb061608ce4845b 0x21922cbc4991091))) (q (q (w 0x24a41f9831d12da 0x2e743b6464f8d46 0x2fc327886594c2 0x73c429874b187e) (w 0x24dc0e78864983f 0xf945cd48658b96 0x260c38286cf0b4a 0x21c414585bf119e)) (q (w 0x12644248403081a 0x1b3c25e811a87cb 0x17c44678983171e 0xa1c51d88088b4b) (w 0x2e743b685a504d2 0x1abc327866d016a 0x1e3460f83e510ca 0x12640e7883b1092)))) (q (q (q (w 0xa1e24d85cb126e 0x46a1f2c28b03e1 0x233c4c186cf190e 0x46e0e785f107ca) (w 0x288423684690ced 0x30fc05f864f0632 0x1e343b6811b0e96 0x126461086511092)) (q (w 0x21cc24d882510ba 0x46e0e78297050e 0x5da143c44b1a89 0x1d2c3b688091796) (w 0x5640a9815f02ba 0x20ec3c688530236 0x69425e411b892a 0x71429981f316c6))) (q (q (w 0x5de08d89370be2 0x14cc69881dd08a9 0x24dc0bb83e58be2 0x26c159411b8236) (w 0x55439c4177845e 0x8bc0bb826088ab 0x169649e83f282ef 0x2002327c5891551)) (q (w 0x7740d8407980f2 0x7740f180888363 0x1b3e09c89408ca3 0x12ba412c0751319) (w 0x2f1242ec48d02fa 0x67c01848659886 0xbf440a49419886 0x24064808d249553)))))))) (q (q (q (q (q (q (q (w 0x1a1a5cdc53f1181 0x328a5cec59f073e 0x1ed44c7866b11f2 0x1c6c41981730426) (w 0x33845ce8c250702 0x1ff429c89950a76 0x13dc2a08bc90b3e 0x1d920b9cb9704d2)) (q (w 0x167e40087eb1036 0x263e29588c11811 0x1a1666386851001 0x20442dd8c170bc9) (w 0x72465e48118a72 0x12f441d85c70fce 0x5ce0b988110b32 0x239c59a844d0a3d))) (q (q (w 0x11362cc857f0a66 0x2b6c16582250a3d 0x20ec2e387e70392 0x55c48e444d889a) (w 0x14cc2264811817a 0x32cc1458c3a889b 0xd0441984cd0946 0x1a843d2888311f2)) (q (w 0xb7434b86630cd6 0x2fdc55d82b508ca 0x20dc3fe82050a66 0x139413484bd096e) (w 0x14cc2a3820a8d2f 0x16644fa86970f6a 0x113425e894312ba 0x2aba0b9c1731072)))) (q (q (q (w 0x72456d8b0d0892 0x20ec2e387e70a66 0x271a0b9c17309de 0x81459b420b82ae) (w 0x2ac419e84dc889b 0x13be57c87fc89bb 0x1a5e20a80bf07e1 0x316a350c5f109bd)) (q (w 0x55c51947a5838a 0x189416f88930f6b 0x1d82449c1570cda 0xad416482df02a2) (w 0x17c40fb8d3e938f 0x17c40e284f493eb 0x25360c3894c89eb 0x1b822aec55d184d))) (q (q (w 0x10c0a98841092a 0x13cc4d687830ec6 0x13ce0a581ad0296 0x1ffc3c184951a1d) (w 0xcc59346e189e6 0x1ffc37081c0935b 0x2a9c67a41c189e6 0x1c743c1815b0ffe)) (q (w 0x53c3c144f38382 0x70438e84f30ec6 0x1d040aa878289e7 0x7060e0871d09e6) (w 0x13ce5738a8907f5 0x50e2f881430005 0x16d41718551094d 0x186c44a86630d46))))) (q (q (q (q (w 0xf9c05945518c3e 0x70e0e185ee87cf 0x17022f7c0030881 0x125400146e1851e) (w 0x34c422b8ae09563 0x7dc02185f103ba 0x10e2f88043039e 0x250a57cc2051021)) (q (w 0x29411d4b27954a 0x295e21d8a568477 0x2bb2244c0cb0912 0x2cd60ea81e117ee) (w 0x10e46e80431885 0x18e60e785470c71 0x2376298835512a1 0x1c0a4a8c9c915d9))) (q (q (w 0x13ca381c5890a46 0x1ecc5cb44f382f2 0xd5464045fb8bf6 0x27264f884ae8f67) (w 0x2bb63ee89a90fad 0x292633186e71491 0xfbc1e6856d16dd 0x75417746938d26)) (q (w 0x2dbe20784a6966f 0x2e7a5cec5c70f8d 0x1b6c1f78305075e 0x129c35189571252) (w 0x91c4cb4305863a 0x23407581b7002a 0x1fa20dbc0ed05c6 0x30ac22e4247884e)))) (q (q (q (w 0x208c15643af88b6 0x68c1ed8d2f0346 0x6dc16f47e997f6 0x222644482de836f) (w 0x265e3fa82730fc1 0x26025cfca7b1001 0x8140f74bcb8a72 0x13c64b284f083df)) (q (w 0xf241d949658512 0x27fa1d9c3f307ea 0xda45aa46058c0a 0x2d566218b7693ff) (w 0x402302c60519c9 0x2d543c64b77806e 0x239647283a696ab 0x35c4604c8250fcd))) (q (q (w 0x235a60bcb550b8e 0x5e425848d7861e 0x2a1c4c74c1f891a 0x192a613c53f131f) (w 0x45409e464b8a8e 0x4f618f89f2822b 0x28fe2b78575147d 0x202615c27104a5)) (q (w 0xd2c4af4c3f806a 0x8c465684ff0622 0x2ff62a38bfc92bf 0x1acc5fd8c8512f5) (w 0x62a12dc22f04b6 0xabc2f58081026a 0x2d7c0ea81e103be 0x86c61141df8596)))))) (q (q (q (q (q (w 0x32b40efcbc303be 0x46401182310696 0x96c06b8259192e 0x16fc0ef8c9892f7) (w 0x325c08c802312f6 0x96c06b831104b2 0x55c5cf4023892a 0x36443a1878503bf)) (q (w 0x2e7e49c8ada92f7 0x2e7c4b789dd1681 0x8c408c80230062 0x257a011c25b0012) (w 0x8c12c85f30a8a 0x1c1a08cc02301fe 0x141c2f249dd881e 0x141e22e845f0e0a))) (q (q (w 0xf14157851508c5 0x141c64980410bc2 0x1042ef856a8a0f 0x17ac0c185e88a2b) (w 0x141c15282a90a2a 0x8bc11885f30232 0x8c06f80d704b2 0x5f4421411984b6)) (q (w 0x2b20c1ca8915f6 0x10cc01f8315192e 0x2e6201fc1b50012 0xfc4af450786d2) (w 0x8c06f8231155e 0x3fc12d82590232 0x19c45cb40238046 0x14ac58684bd06ae)))) (q (q (q (w 0x3411881d3197a 0x114a01fc2590046 0x8c2fd84bd038e 0xfe12c8231007e) (w 0x3400281210559 0x257a08cc0310046 0x73401f825912da 0xa9404c41cd8046)) (q (w 0xc40e681190046 0x7364a280228233 0x8c0e682a90131 0xbac5af8bb2839b) (w 0x15140018d3118de 0x156c4af81eb155e 0x74c157804f161a 0x1411881cd195a))) (q (q (w 0xfc08c82590046 0x7365e68838807f 0x8c408c894712dd 0xaa40288c708233) (w 0x8c4a28023007e 0xfe01f811908ee 0xfc15280990231 0x2efc40040238046)) (q (w 0xe5c45e8850807f 0x52c03f88d880a3 0x4846838a968133 0x73c5b14119838e) (w 0x966223857e838f 0x96e10785f11889 0x96c018803d0f72 0x6942a48bea84b7))))) (q (q (q (q (w 0xab610a82f08553 0x103c175c0c307e5 0xe5e6218bc286af 0x20cc1cb818709e1) (w 0xa246218031007a 0x125412d428983da 0x992144c289072f 0xac50340238046)) (q (w 0xeb4513402b805a 0x114e35a8780888f 0x4433083011469 0x1ce2278ca9d0603) (w 0x198c16f880b13e6 0x145630f861b112a 0x1cfc41880f90f79 0x52403f80b7018e))) (q (q (w 0x17e43c08bb302a2 0x7bc67d80470c7a 0x198c3b0861b1142 0xb7416481e303ba) (w 0x1ff46458205056a 0x144c407879d1072 0x1e6c2b980050026 0x151c26c8031035e)) (q (w 0x3fc14b82890606 0x98413481990be6 0x22c4083823104ce 0x79422c851e800b) (w 0x337c51a88b1054e 0x9a440f4005800a 0x186c33189c707c6 0x1d843c081510292)))) (q (q (q (w 0xb245ee81070ffa 0x1405a82890462 0x2a945bb400599be 0x103445640478516) (w 0x3e65be8100816f 0x97a080c40d0945 0x24a418f40238046 0x7be24a8488835f)) (q (w 0x13c212fcb151a7d 0xef4071404d809a 0x28842cf40e38786 0x1e5c3f18108854f) (w 0xa6c0228015024e 0xb7c04680ed01d6 0x1a7433686250c26 0x2fc0ab8a2707e2))) (q (q (w 0x7b61cb81ec824f 0xb761a3843b0959 0xc7e24a8c9f0005 0x1c521cbc3930509) (w 0x25cc3ad877b029e 0x10ee24c8d5887c7 0x1d52244c54517c5 0x39c0ef44d98932)) (q (w 0x77e0a68b0e81cf 0x1d12278c47f0da5 0x15246014513800e 0x156e24a86ec8a3f) (w 0xdb22b5c53f0dc5 0x303c0e3436d86ee 0x15ce17e8a94838f 0x9122efc2fd1879))))))) (q (q (q (q (q (q (w 0x2f2426e42458a8e 0x178624b8c5489bb 0x15722fcc1dd1669 0x125c1cd455d8a82) (w 0x25617c80948737 0x11a2fdc31111c9 0x125c6bd40478612 0x16a62d486808c7b)) (q (w 0x237a185c30b0e4d 0x10a412346b58932 0x37606e8826848f 0x11a2fdc3130bf5) (w 0x10c44b3404781ae 0x1bb61a8887c8dc7 0x160a382c0450211 0x23c11647279186))) (q (q (w 0x3ac128824307ae 0x105406182771346 0x1b9c34e865b0c26 0x2c8c1f8408f9252) (w 0x90e206849c845b 0x2ca093c415024d 0x26c43bb40b38266 0x1dec5d487848267)) (q (w 0x1d1662b878487af 0x12ba3aac2cb0bd1 0xe64338475b82fe 0xe662ad8495122a) (w 0x1e6e03a8c450061 0x1e2c3c48c8f12f1 0x138a3dcc7830f1e 0x7b23dec1ad1356)))) (q (q (q (w 0x2ec414441ed92ca 0x12544c681ed030e 0xc401e8bb883db 0x96c621828903da) (w 0x103c4ac403d83da 0x96e12e87ea83db 0x9766b38cfd0e85 0xa2639b82830fe9)) (q (w 0xf061e082350b0d 0x209e5208bb31191 0x9d2421c23f0125 0x4cc3c748a18006) (w 0x22f64cb87c68267 0x1f64403827310d9 0x229e14188a69193 0x202c39c81f5100d))) (q (q (w 0x237e40087fd100a 0x1ac63c486b10f1d 0x52c56a89331141 0x23961398ace9143) (w 0x1c2a4a2c21116e5 0x34824a3c78b041a 0x20e439f883d16fe 0x9dc0fa495f906e)) (q (w 0x25be31c8d3e92cb 0xfd24b9c2731375 0x20e248fc255123e 0x33c3c449799ae6) (w 0x1a8c62b498d8fae 0x17c41f2879a932f 0x176e49b8d710bb6 0x305a2bac57507e1))))) (q (q (q (q (w 0x267c3ef45db8bb6 0xc44184853a933f 0x191c37b43098a7e 0xf4021453b976e) (w 0x134c49c407780ee 0x176a37bc5db0b32 0x77c3c243d187a2 0x23e425187eb0eca)) (q (w 0x100c331866b0c36 0x26c621680770872 0x271e1c4830507e5 0x24a440287fd0c86) (w 0x1fe43cc86a3155e 0xb7c2cf82a7100e 0x9a42ed85691362 0x10b403b84390806))) (q (q (w 0x52c3288684854f 0x1ce45c087428b3f 0xb54168859f054e 0x10fc1a28439069a) (w 0x1bdc07f84650806 0xa9e1e88269056a 0x310c0b98d4f0061 0xd363a487390e86)) (q (w 0x132c2aa83850d91 0xc418e8205089a 0x21444278c4302e6 0x220c4c388f91442) (w 0xb7c33186690cd6 0x257427285cb0ad2 0x24a44e343858bb6 0x103c35181730c86)))) (q (q (q (w 0x23a43cc88051442 0xd341c288070ff2 0x3fc23285690b3e 0x13ec13482b50b96) (w 0xb4416a834f068e 0xd0403b847707a2 0x176c153895d0dee 0x306445a84ca869b)) (q (w 0x113c25b81730c86 0x119440388e9100a 0x176c4ae84e50b96 0x12940418050870b) (w 0x10e459d884e8873 0x198c335888311f2 0x1394232838505be 0x12dc03b847712ba))) (q (q (w 0x5ce0b985db089e 0x1d9440081670e3d 0x52c32883858a6e 0xd041a6828b02e6) (w 0x9a415a80ff08ee 0x25741a7834709f6 0xb440f181dd05aa 0xf442ed86f7054e)) (q (w 0x32dc1a5894282e7 0x5ce2ed86f702e6 0x1caa0f1c0bf09c5 0x310c0dc416f82de) (w 0x21842e287ec854f 0x12ec2658bb6869b 0x5c44b8434f896e 0x201a12dc05504b6)))))) (q (q (q (q (q (w 0x10b443b430d861a 0xc5c44e864700ee 0xd645c343d18bb6 0xb842ea85568873) (w 0x12a425b84d10e1e 0x220c4c3887d06a2 0x1a8c354866d12ae 0xe241038c190d5e)) (q (w 0x11943fb87f10fc2 0x11361c4805e840f 0x151c227c9e90061 0x5cc07d85f30b8a) (w 0x5cc6218bbc82e7 0x14de146805482e7 0x1da2cfcd570061 0x194618b864710ee))) (q (q (w 0x57c0ac85370fc1 0x1a1643280fa8a6f 0x2edc3288ad5040d 0x11242f883090aee) (w 0xc4424980650e26 0x138c24a89d1061e 0x81e2ed817301f6 0x5642d2c5a51441)) (q (w 0x30cc02a8cc90c8e 0x11941038403087e 0x138c2ed849900ee 0x81e0b9849513a2) (w 0x17bc18a83771a51 0x112424c85f107be 0x5cc24a87e5040e 0x16fc2bd84a88d93)))) (q (q (q (w 0x33244cf828b04c2 0x1dc2f880b5019e 0x1bde27185db0932 0x7140fbcd3103ed) (w 0x1c3e24a85f10006 0x1dc02a88b30b49 0x54c24c84650e1e 0x1f94103847d0eb2)) (q (w 0x1bdc271849513a2 0x81e0b984490d92 0x112410385010c8d 0x5cc24c80770be2) (w 0x262c5fb42078bb6 0x5cc280c5f10a66 0x5cc22485db040e 0x5cc2248500840f))) (q (q (w 0x13ec44e45018bb6 0x1dc418b864708fa 0x18944948cd907e6 0x56425186af0d46) (w 0x119402a8d89017e 0x18c42ed849900ee 0x274427182070b8a 0x81e2808173092a)) (q (w 0x81c0b984490e1d 0x1546a3870e82e7 0x138c4e8838915e2 0x125403b80fb0c8e) (w 0x25c2103c6310932 0x33c513853702be 0x1406146828b133e 0x203463481bf0e55))))) (q (q (q (q (w 0x1d640df87128a6f 0x57429b85c50fc2 0x6fe4e8815302be 0x1a8c494864707dd) (w 0x15c0914537894e 0x14dc1c0837b00ba 0x15dc4e88501037e 0xeb458585350bb6)) (q (w 0x5cc22f810708b6 0x1dc20184e306aa 0x18c4552843d0862 0x17bc0e28d0880af) (w 0x10fc21880570be2 0x2a941aa843d086e 0xd3c34f40578c62 0x6e202ec4e509fe))) (q (q (w 0x12541534123838a 0xe242ca805e837f 0x3ec02a84e315e2 0x1104577864713a2) (w 0x176c02b83eb037e 0x310a02bc0fb0b3e 0x15c2ed8c33040e 0x15920dfcd5d0062)) (q (w 0x151c0df805f0426 0xd2c1a28d5d0062 0x2f0421d405780ae 0x5cc2ed805700ee) (w 0x19842c340578c62 0xff422e8af70136 0x10ec1de8a9106b2 0x2cc08141bf8932)))) (q (q (q (w 0x96c0f64037806e 0xc2422640b380aa 0x2194256816f13a2 0x15c0b9837f0702) (w 0x2ca081c0fb06a2 0x2ce4e880fb06a2 0x11c06b828b006d 0x5bc184805e806f)) (q (w 0x2cc023c38b0712 0x15c0df807713a2 0x3ec2ed81730c62 0x1bf412b802e8167) (w 0x12b41a4833d192e 0xf40b980570166 0x191c27d83d0805f 0x18c402b81bf00ee))) (q (q (w 0xbc059c5db02e6 0x2e0c18a8011006e 0x15c01286290b0e 0xd641aa85db0c62) (w 0x5ba012c17308ba 0x274403284ad180a 0x6fc03b80550dea 0x138c08380fb0c62)) (q (w 0x194405085830b36 0x117401280a30976 0xbe2ed805702e6 0x15c017828b01f1) (w 0x166c18a80970136 0x117401280a10b06 0xd5431885db02e6 0x27844a084d0805f))))))))) (q (q (q (q (q (q (q (q (w 0x2edc25b81030d12 0xc5405184bb0ca2 0xd5405085830b36 0x1174012802f133e) (w 0x176c0b9863100ae 0x248c0f183f4804b 0x6fc03b81030d12 0x2cc1d6817300ae)) (q (w 0x176c01283bb062a 0xbe02a83550c62 0x2edc01bc4e50fa1 0xa2c1ce85c104ca) (w 0xbec029409780ae 0x3e66a18053832a 0x310c0188aaf176e 0x25c4cf80c901a2))) (q (q (w 0x248c4f083f5016a 0x2cc01781030d12 0x941d683bb062a 0x15c0df80770ad2) (w 0xd542ed81730c62 0x1940b7402581f6 0x167c3cd84e30422 0x9427185f101f6)) (q (w 0xeec02e8314804b 0x17c23088bf09ee 0xfcc1c481070d32 0x138c05f8af10dea) (w 0x1dc207802501f6 0x5cc3188057037e 0xbe02a89d10bb6 0xe2402ecaf109c5)))) (q (q (q (w 0xbc27e805f01f6 0x15c0df807713a2 0x1542ed81730c62 0x1d642e28770805f) (w 0x138c0238af0812f 0x15c0df807701f6 0x11e2ed81730c62 0x16ec296859b0629)) (q (w 0xe2402f853f0abe 0x15c31885db0702 0xbc023805d01f6 0x15c0df807713a2) (w 0x1542ed81730c62 0x3014342816e805f 0x1254256845b0776 0x5cc3188057005e))) (q (q (w 0x42017c0250bb6 0x15dc3284047834e 0x15c017802500bb 0x15c02e402f8bb6) (w 0x176a02ec0250bb6 0x16fa059c0250aee 0x9422d857900ae 0x1a2a081c5db02e6)) (q (w 0x78e1bf835d05ee 0x2a041fa80cf09c5 0x18c402b81bf00ee 0x9422d83ad00ba) (w 0xa2c4cf85db02e6 0x151c0fb405d805e 0x1743608d430062 0x1dc081828b133e))))) (q (q (q (q (w 0xbc3188057037e 0x12dc0598bb701f6 0x15e2ed8173004a 0x48c02b8c9b0371) (w 0x94017870f004a 0x962ed817315ca 0xfbc5dd8bf91319 0xbe1f78c8f07e2)) (q (w 0x15e62b893d0bb1 0x128c253838719fd 0x1cbc141878e80bb 0x10344b380768167) (w 0x125462141038806 0xb1c166897c8247 0x6e608e8c5282e7 0x60e24583a10305))) (q (q (w 0x125452b89f10961 0x2be057811483db 0x17ea08ac0330641 0x27aa0fbcc05074a) (w 0x81e246885d141e 0x2bec2f089ed03ed 0x1dfc58386e483ef 0x95e004800d001e)) (q (w 0x201c40287331015 0x1d7c0a887fa84b7 0xc2620a8a48854f 0x281219ec97914ed) (w 0x1c421a2c03d05a6 0x1daa1a5c7c902b6 0x1cba1a7c78b02a2 0x1ff21aec78f082a)))) (q (q (q (w 0x12645f9437b88a6 0x2cdc157439d800e 0x245c27483f08743 0x12ec05143d19252) (w 0xedc21283fc886f 0x123c68a43b78932 0x1f4c51e8784887b 0x11062788670887f)) (q (w 0x1c12226cd030fc1 0x2341298caf003a 0x1894309865b0292 0x162c53085b30de2) (w 0x129c1c088eb101a 0x39c20f87990ff2 0x1132229c0bd0936 0x2f432d8253195e))) (q (q (w 0x1394229830c889b 0x1abc37884a70b6a 0x1f24405841f089a 0x1ce424d80e70d9e) (w 0x2034475830c889b 0x266c2da858b09ca 0x114e1c0841f0de2 0x1a419bc33707a9)) (q (w 0x3b40758253003a 0x1894309865b0292 0x129c251836108a6 0x107c3cc87f91006) (w 0x7605e849b01ce 0x266c2c68cb90c99 0x196c44a808d04a2 0x1abc35386250c26)))))) (q (q (q (q (q (w 0x2f42268031003a 0x126c3cc87f901ce 0x1f244058739083e 0x15145ef401d8d9e) (w 0xf5646d897481cf 0x3a2226ca5713e1 0x102074c4a90a1a 0x166459389430866)) (q (w 0x1c940ad878a8083 0xd2c3bb4453900e 0x1c5427984548697 0x1c6427944558ff6) (w 0x11540ab815b0e0e 0x2bbc619831488ab 0x122e20683ee88c3 0x13fe3a681570f1d))) (q (q (w 0xa0c20a8afd11a5 0x143644881f88a03 0x1dd454c452d8de2 0x24240a886e48a6b) (w 0x125452b89c88a6f 0x163618b83568b17 0x137a2cdc8af1521 0x6a426f41a7834e)) (q (w 0x24a43368bd889bf 0x2d74469459f8d3a 0x146446182ae8b4b 0xef424c845d1706) (w 0x178611b87268bb7 0x30322b9c8f70ae5 0x17dc42a45ef841e 0x7da2fdc7d30e86)))) (q (q (q (w 0x151c0fd41f782fa 0x103453041fb839e 0x2da413b892e8c9b 0x33c4244651817a) (w 0x1b264dc87c08d0b 0x125457389f107f5 0x291c21581b487f7 0x41609d8104836b)) (q (w 0x1b9618e840d07e5 0x232a37bca4318ed 0x150c588436386c6 0x1c3e13b82528dfb) (w 0x26ba175c41505d5 0x75c2ae44159a56 0x34644c7898117de 0x14ac364854313a6))) (q (q (w 0xa5c3648213004a 0x24122a1c5c510e6 0x120c429876d17c2 0x1714439846508ee) (w 0x17ac404854310d6 0x171443981dd03c2 0x83e364820f03fa 0x9822aec02510e1)) (q (w 0xa5c01247278516 0x21cc5f786c88e67 0x1f6a3bac4bd0b8a 0x1b2408d84990d0a) (w 0x7e40d287748d0b 0x83c3648aa30fb6 0x944fe8c12841f 0xfac107861b0d46))))) (q (q (q (q (w 0x21ac24a88530be2 0x73c2cb87f30a86 0x2544364420f8d92 0x83c364811b0be2) (w 0x315c206855c8237 0x1b2403285b68a87 0x189434281488abb 0x150c43545978d5e)) (q (w 0x21242cb883b0aba 0x214c107811b0932 0x2a9c3b6411b892a 0x57c0a9874b1012) (w 0x44a107c6c902b2 0x2b8449b4113808a 0x17c44e586c88a87 0x1db42de85428abb))) (q (q (w 0x1b244c987f3021a 0x83c08d81070be2 0x150e2ae849510a6 0x1fcc2e283e510e5) (w 0x15742a181d5055e 0x214c107811b020e 0x13dc26e411b892a 0x46c3c6420f932a)) (q (w 0xfa40f3411b96aa 0x2d14000835283cf 0x1a2c33a867f0646 0x105c2368367127e) (w 0x23e425384a514f2 0x19a43358957130e 0x3302000c3890cc6 0x341434a4323830a)))) (q (q (q (w 0xd4e01e87af007a 0x25540ea81e112a5 0xd4e01e87af06a6 0x5221f4c21312a9) (w 0x334c4f8446d8e0a 0x16c416d855889ef 0x1cbc412873e85b7 0x28442214543892e)) (q (w 0x46a2aec52b0dbe 0x165e18b80e781ce 0x46a2d8caa10e85 0x30b417745b79716) (w 0x16c439c872f0296 0xb1402a46758e86 0xbfc5fe46758cea 0x7ec008467f8606))) (q (q (w 0xf40e48be683f7 0x7542cc8c588d0b 0x1a2e163803d11ce 0xf417785f91409) (w 0x78462c45f9858e 0xb1c01e8b09027e 0x1b2634284770d2b 0x168e36481850b45)) (q (w 0x90c3ee8a3d0f1d 0x57442a443f887e 0x275a364c78f0e52 0x1c44382c5b3111a) (w 0x1d2e4e0815d081a 0x1e1445d840d118d 0x162421f86c90e96 0x119415585e70446))))))) (q (q (q (q (q (q (w 0x9a414681e1020e 0xe840d68911166e 0x10c17682ef1662 0xf401885a3058e) (w 0x17bc01886330bde 0x1a5409a8188851b 0x17e42d18c230436 0x1a14146868b141a)) (q (w 0xa4c2cc8048826b 0xf4342828d026a 0x4d601e8a048093 0x213c42884e70bf5) (w 0xc2146c855174a 0xe2c522443f80c2 0xe6448045a3863a 0x150a1ccc477092a))) (q (q (w 0x8aa2fcc653017a 0x161c08d45fb88ee 0x125423b89148b0f 0x1a16478811a8c67) (w 0x6e2345c54717b5 0xe7408d41b982fe 0x1a56215858a873b 0xf8c3fd81ef12e1)) (q (w 0x1a52364c28512fa 0x1a561f584971552 0x25f414282a70b15 0x162a3a5c14b07c6) (w 0xf8c0a5874b0efe 0x7b23a5c28512fa 0x52c3bf876d980a 0xa143a5843507c6)))) (q (q (q (w 0xa9c3b6477592fa 0x52c3a584350eea 0xa9e142897d07c6 0x51c08583191aa5) (w 0x1e9438a410b80e2 0xd942f887fd00ca 0x10741d943658ef6 0x104001828e8767)) (q (w 0x179c0f0853d1326 0xc0c2f882cb0eaa 0x10624a84990092 0x359a0f0c5b10e71) (w 0x2ab220ec49b1142 0x2b643bb4435842a 0x1b2636487e08a7b 0x1d2e38581570e0d))) (q (q (w 0x1d2c0b6815b0e5d 0x1a5c32789f282db 0x8c4449869d0de2 0x254c08d464f8236) (w 0x1d565da878e8e97 0x46a1dec3bd0235 0x15fc08d45818b02 0x160e2c1811a8aff)) (q (w 0x46a2c2c5850235 0x236c08d44bb8976 0x15ee2bd811a8edb 0x46a2bcc5790235) (w 0x167408d45998b32 0xeee1dd811a8b3b 0x46a1e2c5690789 0x8c408d43c38786))))) (q (q (q (q (w 0x8e62b482388463 0x46a11ac2350235 0x1afc08d42338466 0x12f62b484bc8d7f) (w 0x46a3bac569136d 0x287c08d478d946a 0x1ebe569811a8f37 0x46a3e0cabb0235)) (q (w 0x121408d47d1940e 0x1f6e44e811a890b 0x46a3f2ca1d0235 0x21dc08d47f3950a) (w 0x12ae255811a8ff7 0x2b8a0d9c5690365 0xfdc08d48038ad2 0x18d631a811a87ef))) (q (q (w 0x2d321adc56906b5 0x15a436948098ad2 0x1eee3dd811a8da7 0x46a41dcac50235) (w 0x1a0c08d484995de 0xce619c811a8d07 0x46a429cb8d0235 0x15dc08d40e581ca)) (q (w 0x21765d3811a8aef 0x2e8a432cb430235 0x2c9408d486b8ad2 0x7c62b481f090e3) (w 0x46a439cbd30235 0x259c08d48779146 0x146628c811a911b 0x46a448c56918ed)))) (q (q (q (w 0x322c08d481f903e 0x22765fb811a9127 0x46a451cced0235 0x2e0c08d48af99de) (w 0x22d6658811a9167 0x46a45dcac70235 0x335408d48c799be 0x236e669811a9197)) (q (w 0x2c32473ccd10235 0xd0408d48e98ad2 0x4fe09f811a8683 0x46a478c9430235) (w 0x262408d48f794ce 0x2416686811a9203 0x46a497cd330235 0x28e408d41318262))) (q (q (w 0x24de2b48936927f 0x2c8231ec63d0235 0x1edc08d49418ad2 0x14862b485208f6f) (w 0x13c21b6c56906d9 0x323408d44f18ad2 0x25462b489fc9287 0x46a051c0a30235)) (q (w 0x3c408d443b8876 0x1ad635a811a81e3 0x46a487c90f0235 0x134c08d49539416) (w 0x1226244811a89a7 0x46a002c0050235 0xc0408d425984b2 0x22c6458811a8603)))))) (q (q (q (q (q (w 0x141a026c04d0235 0x15a429445078ad2 0x1b8e371811a8a53 0x46a071c0e30235) (w 0x15a45f3402b8056 0x18a6314811a92ab 0x46a4aecae50235 0x15a460b41bf837e)) (q (w 0x40e081811a92cf 0x46a21cc4390235 0x15a430a43c18782 0x10f621e811a8c2b) (w 0x46a21bc4370235 0x178408d446188c2 0x1bde2b486f68bc3 0x46a0dac5690369))) (q (q (w 0x164408d43d587aa 0x25c650c811a8b23 0x8ea1dbc3b70235 0x166c08d423b8ad2) (w 0x176e2ed811a8b37 0x46a220c5690881 0x10408d44f789ee 0x46e6a687148083)) (q (w 0xaba226c44d0195 0x12b2157c871167a 0x60415645698856 0x21c61c48958855b) (w 0x1f7a4c4c2d30289 0x108c23f898f8b86 0x18e401849958f9a 0x26c63e486cf1a9e)))) (q (q (q (w 0x139c13487ad0df1 0xb1c55787d715da 0x10bc3ec87cf1362 0x225449c847f0ce2) (w 0x1abc35384990cda 0x1f7420184650946 0x1be63e68b1d0fa6 0x5a43e485710e21)) (q (w 0x1f4c37c814b02d6 0x26544c787cd163a 0x1dd44ed41698eae 0x1be60b48571931e) (w 0x1f7c3e688dd113d 0x43e747758b86 0x91c31c87d90fa6 0x1f343e587d50882))) (q (q (w 0x170c3ef87dd07d6 0x4e43ab877702a2 0x637c87c90eea 0x108c2e188dd0fbd) (w 0x200a000c7cd0002 0x263c3e684230932 0x10841ad898e8df3 0xd6e37c87cd084e)) (q (w 0x1cd469086710fb1 0x1f7420187cd113e 0x2cfc33747758f92 0x1b4c3ec820509ce) (w 0x5ac2e187df0eea 0xd6c3e985710f92 0x1be43ee8abf0fae 0x100c0b480010062))))) (q (q (q (q (w 0x2e72000cb9d0eae 0x1f1a0b4c0010092 0xd6e23285c715b6 0x7ea2b8c1530eed) (w 0x2b845a487d70242 0x252c2ac82b509ce 0x128c35489870f9a 0xc432581cf0806)) (q (w 0x1f643ee838900ea 0x2e743e68671154a 0xd6c0b487c902d6 0x11fc0d941fb8eae) (w 0x2b820d9c31306aa 0x28cc08383138596 0x2e7446e81fb0e6a 0x1abc31280010086))) (q (q (w 0x5a43e4816b0946 0x1ddc1ad84030eae 0x1ddc3e78d3f0f9e 0x5ae0f7871082d3) (w 0x1f4c3e681b50ca5 0x1dda0dac00102d2 0xeb411581070292 0x1b3c0b186d7045a)) (q (w 0x10c5ce80490f92 0x291c39a87dd08ee 0x100c3e6880906da 0x1f4c24a84770eae) (w 0x58e0da800102d2 0x12540b181b30865 0x43e681690fa6 0xdb45654001931e)))) (q (q (q (w 0x1f34214843312ce 0x1f7c24a8001091a 0x29415841638b86 0x30c42878b19078a) (w 0xb3408e8c81048e 0x125424689671012 0x1f7c00087cd02c6 0x19c41d340018b86)) (q (w 0xda418a81bf0842 0x1d5a0b1c43b11b6 0x6ce0b281698906 0x1cd40d984770fa5) (w 0x53c0b587d28367 0x5ae3bb87cd02a6 0xc820b4c1690366 0xbb44c4821b01e6))) (q (q (w 0x52c5c487c905a6 0x6ce3e681ef02d2 0x5ae0d9816b0ead 0x1cd43ab814d0eed) (w 0x81c2f441b382d6 0x1f2424a8afb05a6 0x1ddc0ac81570fa6 0x1f340b587350366)) (q (w 0x2fc20b5c1690296 0xbb424a8a4701ea 0xb4c39a87d31666 0x1ddc1a5815502ba) (w 0x1c440b4814b0f9a 0x24443e440f582d6 0x1c4407a875702ce 0x3d60a5816902d6)))))))) (q (q (q (q (q (q (q (w 0x1f4c38884950195 0x5340a9814f0e6a 0x59e3ab87cd0eee 0x5a63ab85710fa5) (w 0x162a0b5c7cd0899 0x1c440a587cd10fe 0x7b40a68735029e 0x1cd40a7871102ce)) (q (w 0x52c0b487cd029a 0x12d20b3c7770eae 0x1f22082ca47020a 0x1f220b4cb890436) (w 0x4140b441b39712 0x1f34040808700b6 0x1f22082c1670296 0x1f40a58b8905e2))) (q (q (w 0x291c5a58c0480fb 0x52c3e6837500fa 0x31240b4407d82ce 0x1f34082807d00fe) (w 0x59a03ec1670296 0x60c148410580b2 0x2e240b3814b0f9a 0x1fa03ec07d05ae)) (q (w 0x6d60a581698436 0x4140da807d0f91 0x59c16781b280fb 0x11f40b3410582d6) (w 0xe63e6807d0072 0x52c079821b05d1 0x3cc01c814481e7 0x5ac0828b890f92)))) (q (q (q (w 0x14f40b3814b00fa 0x59c0a589328073 0x125401c80030366 0x55c3bb40398072) (w 0x1f601c87350f92 0x1f3403e81b9133d 0x1dda03ec16701ea 0xe439a87d302b2)) (q (w 0x1b3c0db403980fa 0x5f4243407d8f92 0xf6443f8c3081e7 0x1f3424a80f3180a) (w 0xb7c44b8aec81eb 0xb4c42487c90d9e 0x3d44cf843d056a 0xe41d28c050fb2))) (q (q (w 0x5f40c18c490df6 0x1254079800103ee 0x5f424a8ab70f9a 0x17ac2988a468003) (w 0x5fc169875b140a 0x17aa07ac48d092a 0x12541668c1f06e6 0x1ddc0008ad8820b)) (q (w 0x51625d81c68003 0x59e0bd82c50741 0x5ae1a088db0abd 0xe14121827312b5) (w 0x10c66789c30062 0xc42f3858902d6 0x87c10e821303ba 0x14e4126853f16b2))))) (q (q (q (q (w 0x24e423b848308ca 0x2f2a0b5c5391736 0x5ac2f581dd0a7e 0x17ac0eb874b0a72) (w 0x159a0b5c53902d6 0x77418384fd0f26 0x166444e847f09a6 0x5ae29c816b12ba)) (q (w 0x5ac25e87c50049 0x84c4ec86e082f7 0x15043438c2510fe 0x24e427e824d02f6) (w 0x250423b85391736 0x352c012417b82d6 0x12f4290417b82f6 0x272a0d9c16b02f6))) (q (q (w 0x5ec44881b30a82 0x2ac428a41b582d6 0x2d8406785f30caa 0x162416a82cb056a) (w 0x150429c88c1082a 0x5ec44881dd0366 0x5ac4a081b50062 0xfe20dac24d0086)) (q (w 0x171c45e41b98932 0xe6414241ed849a 0x6e40f681b50296 0x135420a831507ba) (w 0x158428d88c10882 0x75c0d9854116b2 0x224416582d503ba 0x5ac4a0817b09e2)))) (q (q (q (w 0x2d5c5a8416b8a72 0x87c02c808882f7 0x6ce6b387848113 0x296a0dac5fb072d) (w 0x14620dccce5040a 0x2aac45684b70b12 0x1fec35a83170fae 0x179c04e85e083af)) (q (w 0x16242918583197e 0x1b3c27388ad0d4a 0x227c3eb8aed0f9e 0xd0c3ec81d708c2) (w 0x11ec23f83bd13ce 0x1a8c44187cd1272 0x119425186a7112a 0x17620ebc7dd0072))) (q (q (w 0x24a41c486db079a 0x28c04e88e683db 0x7ee42980a38b6e 0x1f64388821f0105) (w 0x28ba103c3890716 0x1ebc23a8b7111a2 0xef424c842913da 0x17aa109c83b0b6e)) (q (w 0x16dc152843b151a 0xef424c81fb08ba 0x1f7c5458a60848f 0x1d5c0838777048e) (w 0x2d401c8c3108ba 0x100c1de84990802 0x7ec3fd82130fa6 0x27dc49842478f9a)))))) (q (q (q (q (q (w 0x1f345178423111a 0x16dc11a83bd0932 0x86c0c5429183f6 0x9c56c80810106) (w 0xe40a480b50802 0x128c351861b0eee 0xde444686e30806 0x484249886506e2)) (q (w 0x1ebc1488107023a 0x7ec1de84990072 0x2063f284650936 0x11fc357827d13cd) (w 0x84c3e980810946 0x21943bb888d0806 0x12643e680390242 0x20623281fb077a))) (q (q (w 0x1264446840303ad 0xa443d784770fa6 0x176a041c3bd0fca 0xa440418931116a) (w 0x20e0fd85b7046a 0x20604181070101 0x1f4c1b7820712b1 0x84c35d83150f9e)) (q (w 0xc9c01384031076 0x48418b8865111a 0x10ec22e824706a2 0x1f3401c81fb0102) (w 0x1f3a040c3bd0932 0x2fec21f408394d6 0x12641de818b93ca 0xe2457487d8840f)))) (q (q (q (w 0x1f4c21189590702 0x1f3c31e83550a16 0x100418b83270656 0xef424c87cd0072) (w 0x100c21d83510102 0x19c44cf4213911a 0xd543e78c570fb2 0x2234201843b0f9a)) (q (w 0x1c1d780010fa6 0x1ddc0a4861b0d46 0x84c05a8039040e 0x12641de845d020e) (w 0xcfc1f08ad6840f 0x28420089710b06 0x13c10389310136 0x12643e6843b08ba))) (q (q (w 0x62c330404f877a 0x1afc4cf86350242 0xef424c89390a4a 0x62e3e6804f0102) (w 0xf7c09281d70925 0x100c3e689e30fa6 0x13c0c5830f085a 0x17343eb41258932)) (q (w 0x1d5c24187df08c2 0x1f4c1c48465024a 0x100c3e787cd13c6 0x10b43ee804f061e) (w 0x75c4cf41258316 0x100c3e689e30fa6 0x1264027818b085a 0x49609287d88317))))) (q (q (q (q (w 0x1143888b5b00f9 0x2d439a814900ca 0x232c4738423113e 0x1e543ea845106d6) (w 0x1894336887f0f96 0x1f4c25186af0c26 0x100c01c87cd13c6 0x1ddc3e7804f08ca)) (q (w 0x1eaa03ec1250a7e 0x279438880611622 0x18d4575866100ca 0x14fc0c5877700fa) (w 0xef424c87cf024a 0x28043e9407d8102 0x17143ef847711d6 0x1d5c525861b0d46))) (q (q (w 0x27dc21c87c70eee 0x119401c809b1262 0x25c405a888d009e 0x12ec2b985df0f9e) (w 0xef424c807d0102 0x1ac2ff8418824b 0xdfc251838300e2 0x188430d88ff0d46)) (q (w 0x1d5c241899e8317 0x1eac1ea87c71496 0x1e543ea818b00ea 0x13c23280390f96) (w 0x1fec3e780b5062e 0x35439a808b06a2 0xd6404086610eee 0x25c43e681250d7e)))) (q (q (q (w 0x20603e888d0932 0x1d43d583d5133d 0x1ddc04087d308ee 0x1f3409286bf06b2) (w 0x1f3c03e888d009e 0x1f342268ab2809f 0x2062a3808280fb 0xc14041c0251275)) (q (w 0x10c01c87cb0f2a 0x4961c4849b009e 0x62e43e83510aed 0x255c351808318ad) (w 0xe409287d70316 0x2d92041c49b009e 0x1f7a066c0c7019a 0xf1c23383151102))) (q (q (w 0x129c1b08381019a 0x1e543ea810114f2 0x10c3e680390f96 0x33625d869f009e) (w 0x14ac3f9817b0629 0x21da092c4bb0d3e 0x16bc3d784e50622 0xeb449f8589024a)) (q (w 0x1a9c494889507de 0x1f7449d80cd0d46 0x10c3e684bb041e 0x1762066c49b009e) (w 0x1b7c47a417b8796 0x62e29588bb0b32 0x3464388821914d5 0x24ec18283810716))))))) (q (q (q (q (q (w 0x3343eb899f0316 0x1e5424d80830fb2 0x2043e680390f96 0x1f2041c04f0086) (w 0x194c04187d3092a 0x11dc16e407d809e 0xf0c11b4083892a 0x1b2c2c4893f0b02)) (q (w 0x1eec04187d30712 0x1f644cf88f70fba 0x12ec1f686530072 0xc743eb87db09ca) (w 0x1f418b804f0086 0x1c60881aa8107 0x13e418a83bb1166 0x12ec3ed80830d3e))) (q (q (w 0x1f418b831d0fae 0x13c04080430f9a 0x25dc0e8801080fb 0x20e61d88328103) (w 0x1c7a03cc07906a5 0x119460c40cd93ba 0x74616282ee8357 0x1e7a0ebc63303dd)) (q (w 0xf4c4854207892a 0x84e259897a841f 0xfc211acc4110e9 0x56439b423795ea) (w 0x88c2c042478ef2 0x66418b84db123e 0xa462118c0084fb 0x3b2152c0c30e1d)))) (q (q (q (w 0xb361b080eb066e 0xb5640980cf0b25 0x160a16bc0750ef9 0x1d43d842dd9186) (w 0xbb6407859505d3 0x2ad40fe82b5184d 0x1df2177c27305c6 0x171441642ed85da)) (q (w 0x13945fd88eb0fc6 0x134426581990702 0x1a6447f88bf06fe 0xbc617d82f705ea) (w 0x203a183c0251051 0x1cea16bc7b105ae 0xc3e38b881703de 0xbcc0ad815f02ae))) (q (q (w 0xcde37480488643 0x122a19fc2d50ef9 0xcfa1a0c2f905ea 0x944148aab12c2) (w 0xbb441082fb05ea 0x11dc4f681be8697 0x1a3443e88171586 0x2aac1a586c1077a)) (q (w 0x942e28829105a 0xbdc17a87e30b8e 0x208440e82fb05e6 0xb5a1a5c80f05da) (w 0x151c374435b968e 0xda65fd82d686c3 0x1a244f084d10332 0xbd41ad881710fa))))) (q (q (q (w 0x208440e82fb05ee 0xd6e1a5880f05da 0xd6e1ad8a81067d 0x13440cc83690695) (w 0xbd417d835b0d82 0x21f4187434b903a 0x2d9c47f827100ca 0x33c190869d0d32)) (q (w 0x17bc3fc877d05aa 0xbcc17b82f51026 0xd2c2a482ed1042 0x20b41a58abf05ae) (w 0x171c3f181cf0b86 0x2b216ac80f05ae 0xdfc40b8381092a 0x203c17b82f510fa))) (q (w 0xcfc230869911fe 0x171441681fb14a2 0xbcc25d81450fc6 0x15241768821049a) (w 0x2b61a582d505ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123707273224246),(1,123160269013145),(2,999901933895303246),(13,74962256289212361784475745),(14,614076294640189571752417296415),(15,26296534923593984359268377),(17,1121499123901980838),(18,2039994),(21,896319142465953906),(23,12618608874393092939858),(24,1425454),(27,1612416770911297606),(28,12214255649),(29,114908629901446),(30,1581239),(31,8265006121920630620221),(32,626472924513706977458853953650),(33,14362787926),(35,8523269556599998529674),(36,139102583791803),(37,103366643654795),(38,6936818045460558168178),(39,118209714733110),(40,131956428898385),(41,4206303548602751008774),(42,138550948593688),(43,279805582297415733729571758112),(46,8276094665860160089353458796740640),(47,138554572750960),(48,12214255663),(59,14362820694),(60,8523404690978776735808),(62,56221765740376878754291735),(64,71939609451056443883143302),(65,1008923974476439630),(68,8892267480221964443784),(70,708186330525489717430808944659),(71,6957173539756478022558477596229657),(72,465561775529117575319551556915063255744546),(73,282270278373146871828672757766),(74,2028471242300489109506482273075206),(75,138550948626460),(76,8265006132916753858593),(79,102816284008587),(81,124259243548786),(83,63475173277808086433841299),(85,16616891588724640790009755555990806549),(86,548919),(87,56826413324833400894414988),(89,1116976274834137118),(91,113643491678320666228826199),(98,139104395952245),(101,8302034753245873905809),(102,8264825971336050040848),(109,1139535515060101308),(110,8486502191233452327059),(113,950343094393421938),(114,1121530462801936498),(115,127006881923186),(116,1071987016999592090),(119,123155772473377),(120,139100771770482),(121,8302034751046850683025),(122,76473708689102436977524893),(123,7158165463548002771082),(124,7261384919569305022835929957679110),(125,16912957518),(127,1974494),(128,12987052816778924843040),(129,6862796847897752903769),(130,76472860116363095112392857),(132,163425615864559321056148537350),(133,136129065544303796075469867974877459488795),(137,4206235996808101986331),(138,6493974576208073072775),(140,14966808715),(141,9150449851753615007760),(145,1843375),(146,9335137999664616849522),(147,460550267830307604527801688089),(152,1099002566376079474),(153,1116998272918429726),(154,1116998823077740696),(156,1116992773347090489),(158,7627032798534148470356282938957846),(159,1139547609687883890),(160,124259780747418),(161,1008928924628099217),(162,127006143799410),(176,85772108693537),(177,9335043411426581954674),(179,869297542957056145),(180,869282698744660104),(181,16980516919),(182,83572547919905),(183,138550948528144),(185,1139514622124163105),(187,842274297670353043),(189,103366958025213128301256783),(193,75263934305749616066535569),(197,1139547611097219186),(198,1974467),(200,163831125205002),(201,247607957310063223078670909446),(203,1819509228529057826),(206,16912375838),(208,10846928735012546469894),(211,74962256325246109491781767),(213,12987503185538090393632),(214,106115422748817),(215,15237537589268316872726),(216,851280396876595334),(217,1008892088638775326),(218,9335052415875916447777),(219,239478555724302879372056982676053456799775627191435274),(220,34156139369243294849949728),(221,931039717331005828323848421448),(222,15168037003),(223,990910679707304050),(224,14362001441),(225,130854837248175),(227,15168135343),(230,1080969468920078383),(232,869297544232173725),(235,139103321661585),(236,871585959133831136440144814112),(239,10551929455767118389273),(240,1008911879848075288),(241,826974172819597133426425659462),(243,74055451198996003905839258),(244,132503701790865),(246,562165912425303196434723913719253702295586),(247,1139534413803233425),(248,139104865443955),(250,299615645461932311582263738393),(251,8302034750497094869137),(253,1017931725769457778),(259,123709018054801),(261,2398346975798534291481),(263,8265006116423945207841),(265,67103352918906048070484001),(272,16107552880),(274,995407130697097386),(275,132506118127761),(277,123709823795354),(278,42041297796418856933272514776873041942),(280,102816619585650),(281,100617327632498),(282,9298276029016866521177),(283,240186967199498103152007438358),(284,102266796662899),(285,116010692010099),(286,126456320385126),(289,36574286124867380379582496),(290,68311208714765065155330182),(291,837753100084658209),(293,102265051004955),(299,107212853870625),(300,1099002568859426930),(301,911198831170329078187952701488),(302,1008892088638775327),(303,1004399485067583519),(305,12483190862),(310,15089981642828732096546),(314,123155504037921),(318,4949479931739378680936744920473622),(319,122105197422657603906060313),(322,123158188490785),(323,139103188000955),(324,9150422813657874776121),(326,5030631862445970836595770831593519),(328,5050869701674220000043185760043154),(332,151046518514938761147261861910),(336,7464553199813961816979552584138841),(338,11437526309087280939033),(339,12886179873),(340,15503646895),(342,869295894897565841),(343,58639839069350577686233202),(347,123154966773791),(350,15033565280),(351,123617277192009961460531234),(352,96718677764131256539545629),(358,209530010150096005081521412084636491548285924710367238),(363,1425475),(365,7627097171416228316218063256559649),(366,9150580471538992431218),(370,7158178974346951868550),(371,626472924513693461712236642456),(372,95662813765663),(373,12618117929805699014681),(375,96723400707105666021908512),(376,12655551898289128988739),(382,122060287959235),(384,6899906522572792053874),(386,155185875094005305429377127046687840534551),(387,12483231811),(388,8356949515742184425547256006180889),(389,139104597319885),(390,1080969470195408960),(393,139100771704986),(396,3579060206902842753046),(397,614086269754220192650973413528),(399,8523400165938068603033),(401,68010268644552503817937049),(402,1040449725516693654),(404,19647258394225192691089440),(406,122608969900166),(407,8486502191235264069766),(408,1080966175620202523),(410,7302553929377092452842147573727270),(411,139104194404539),(412,999920074092601458),(413,1067477921022230682),(414,4868347791147642144683789977378842),(416,1540297599524462659),(417,9335137990867450216649),(418,9335169500118231785624),(422,16912957541),(423,1080949679992610849),(425,127005874454574),(427,12618009843414642122777),(430,1116976276444995614),(431,13245271208861257801798),(432,1761455),(433,37480722248666069546106914),(434,14966849600),(435,500916249596007452038377671161135122415682),(445,105563317452833),(454,279805883864684250897179738129),(455,123158187851809),(457,1139532765609566362),(461,8302003221998886633617),(462,1035946121862733938),(463,1085491219483205826),(468,1008921229120831632),(471,8191345276106266869906),(472,465561775549399984620713495498123246845983),(473,465525221211549004271624725797284287234058),(475,968391028141899890),(476,999917329071677587),(477,14295916658),(478,14430134386),(480,1017931725836279922),(481,14161174642),(487,106115422945456),(488,1022573837773095336522956595222),(491,4543735156766460397087997332553758),(493,1080966725309087856),(497,105563586428961),(498,16980369585),(499,121506505072786),(500,132506654793903),(507,8486344548204064129138),(509,1085491218274844825),(515,1441253589946695712),(520,299616552525258930575983132742),(524,123314123386405014953541657),(526,1004408829977042977),(529,1121515618656944322),(537,1121520016837673154),(538,9187347839653445312657),(539,127003996086386),(540,118208037216370),(541,120960709116018),(542,1139527816330846322),(546,614085967522769794793001386134),(547,63774084003459423694700566),(550,1013431974969417873),(551,138550143057999),(553,1080969473349779489),(554,596755109204125761569277878303),(560,1040450824625995890),(566,47521239631955905073861166860389728262),(568,8523395679932774531207),(574,121509458231453),(578,1139540463198052466),(580,127558852329586),(584,138550947733535),(590,36574286124867380446691360),(591,123616834470152191827386402),(596,15973761226),(597,9335174016915689980018),(604,23757471843),(605,15504007282),(606,15436898419),(607,1139547057717338269),(610,206716307021912),(620,120960708993171),(622,8781695141208057888977),(623,74962256325246109491847303),(624,1071983718196101225),(625,16912957470),(628,93696068076206599713513494),(629,1139516820946133137),(631,1116998272918601785),(633,8892344075502973329561),(634,124259780763823),(635,8302030246898474434674),(639,1116976278525190177),(640,299615645498780756036223762457),(641,1044962119425318983),(643,114912723812467),(644,1085494517279613073),(646,130875001411683892525989920),(649,126458267099283),(652,134155586953330),(655,127005405601927),(656,1139547061341667443),(658,121510599155912),(659,108202698242195238399959087),(660,6899902032168378056819),(662,113950039937079084080103456),(666,4543789635498434097596882393235481),(667,58034195383254618657267743),(669,623991299897116723389880000594),(673,123709487775768),(678,106115489857681),(679,1589801458478759958),(680,710614156725252678529719926816),(685,139103322112160),(686,9335169526510336524440),(692,8302034753247283642521),(693,16174915754),(698,12618090908758831423510),(700,134705409843314),(701,134705409581170),(702,1139547059998621724),(703,134155586912370),(704,134155586650226),(705,134154512908402),(706,1099002567986659442),(707,124258908258418),(710,12618469216075332902937),(711,1950157048700657686),(712,102816619257970),(713,188030850195478),(714,1974447),(715,127004734013511),(716,139104933027954),(717,623996741539576004203577925746),(718,139104664330354),(719,849264650346164774728439889952),(720,9297861653862831333457),(721,255044967790932804960025493521),(722,279803768576604373966018437152),(724,8486502173637977514081),(726,105565599457344),(728,1008889883777048600),(731,124259243802738),(734,2072733),(740,224308694499386),(748,12618036865563303231567),(751,8597218688323234226386),(753,105565599539264),(759,12953542831),(762,8781690634857973473415),(763,4464580488031405129753),(764,8301854571868054609943),(765,139103322128538),(766,14942159955973048975366),(767,15089733908562725388294),(768,1842027226665910306),(769,3449143),(770,279807093454649707523289243680),(771,3514655),(772,3547439),(773,846779544618262559),(774,136355616964783),(775,3449113),(776,3514649),(777,3547417),(778,13087752307),(779,1116998270905163831),(780,3416349),(781,3383583),(785,9150593972441799458873),(786,3547423),(787,139104396001469),(788,1121520566325100658),(789,217711624732730),(790,219910647988282),(791,1004405532986228875),(792,16913031354),(793,16980385987),(796,11806758476516061282336),(797,1346631267655155746),(798,8486515702033475453042),(800,549706433878633453079281008662),(801,1035945574924869696),(802,3481903),(803,1135033562417520711),(804,26599578134329822517215302),(806,106390084357094681826557981),(807,3793263718511453111298992850067481),(808,36572035410387666330664985),(809,117659959230487),(813,3547447),(814,9298023790046486437952),(815,1116971880478793759),(822,3547457),(823,34155991763778153507848224),(825,842257798015721503),(826,76170591646347709831716888),(827,14942313105852063088706),(828,96722588789153246367678496),(829,3252579),(830,3285347),(831,13087760559),(832,9150621010532305518689),(833,9335070436872905252978),(834,1139547609016713330),(837,12550791322),(838,3514703),(840,869283245211238416),(841,15054083459546891345990),(842,8302007728897048912017),(843,12618117929806504124441),(845,8191327264457543311495),(848,9150666051479267958950),(853,9335151509363584729282),(854,80273610948675),(856,5030631862443314082062959638741022),(857,80273610948638),(861,119311240405195),(862,12987052816778589241376),(863,118211057238130),(868,864793393506025505),(869,36574286156395326617550880),(871,1116998272919207993),(875,710654055225011278907630157849),(876,1080944184179867760),(879,139104395927753),(881,1121514514984001650),(882,103367622153040725921095702),(884,1949911),(885,1116972981198831736),(886,12323339334091253866566),(889,657604719695413264),(890,3579060201952221806617),(891,9335169526511745761395),(894,132502896558225),(895,34155991763778151360233489),(896,3416445),(897,7627097208897392872371151748735037),(898,299616551602849651702133833759),(915,1121496924475826326),(921,2039867),(930,106393736776387530959618078),(933,129757875617906),(938,1116976276981882910),(941,8302034753247350628509),(948,1035930179346415643),(950,7158178972145177116786),(966,1017928977057505394),(973,1017935575871864946),(978,15973343377),(985,999920077314154653),(986,10551929459065653248025),(987,124257096065138),(988,108208011521560239841525790),(990,106113610686494),(991,106393958137324113264050208),(992,1139547610761887858),(993,122060556353675),(1000,842273746773524594),(1012,1080966727188471920),(1017,139104060350578),(1032,2398324453952576544793),(1037,11806208973589243494429),(1039,842274297670066290),(1042,14898815007),(1043,1071959526792093727),(1057,282270278373169389826809610246),(1058,136349106503711),(1070,76472749363838310507823218),(1077,134705007009907),(1080,34155733468823776722993184),(1081,1135043460707270770),(1084,200119438647372),(1085,684613669787197518),(1086,12322934001327489499206),(1087,121510599205058),(1089,3383655),(1090,2941249),(1091,2629919),(1092,19647258430245742634549270),(1093,9150621011627119288416),(1094,118761685311602),(1095,9150666047626010296409),(1097,846779546565165170),(1098,3449209),(1100,8265105217604838694970),(1101,9150548933144977547322),(1102,1139547610761625714),(1103,977399330331181209),(1104,1008928925030785057),(1105,138555109695602),(1106,105557411618847),(1107,299615645461932312132623532057),(1108,36574286124865180886564896),(1109,12986944725439260139551),(1111,1098993770350174322),(1112,102816619380850),(1114,118208976740466),(1115,36573843430029008950460454),(1116,1139543210836107409),(1119,3481959),(1121,136355885326525),(1122,34156139369251542462447686),(1123,103366643867762),(1124,9150666030035837517881),(1126,11142297321521979711530),(1127,828762948495417479),(1129,11806425149669892284448),(1130,138548666589208),(1131,999917328266371207),(1132,123158188392481),(1135,5030631862445970881631764957560864),(1136,36574175493949131160223792),(1137,16174768303),(1138,96718677800160054364004384),(1139,118207835979890),(1140,129755929460851),(1141,139104396050640),(1142,1013430875457847450),(1143,9187564043226314105007),(1144,1139547609419415666),(1145,1139543212849643722),(1147,1139547610426032242),(1148,3514721),(1149,2892097),(1150,1445708812874547232),(1151,3481935),(1152,127007150391410),(1153,36573843362462369485094944),(1154,999920076105867378),(1155,1134987379708313724),(1156,864771402066083904),(1157,1008886590141939808),(1158,837749804301860922),(1159,107214867447922),(1161,122058878435484),(1162,14899970243),(1163,3383607),(1164,36574286084320138514333728),(1165,11843201539279130247199),(1166,19647073926779507122053142),(1167,26297162157928486757777430),(1168,16926990787607296603275286),(1169,3449175),(1170,2810143),(1171,1292581477405999126),(1172,3383639),(1173,4612122915974116933661),(1174,16980385949),(1175,9335174027361587183730),(1178,139101174358176),(1179,16912957555),(1180,139103053611202),(1182,2892119),(1183,134155922456690),(1185,8781618549774399660146),(1186,11745239179),(1187,1080943079768596510),(1188,113643491624268673533354039),(1190,68009198521700650179616796),(1191,122060220686486),(1192,9150593984536695955545),(1193,842273747041992818),(1194,1139513522277138547),(1195,3383631),(1198,139104932823154),(1199,5030631862443314122602504318738464),(1201,139104395731104),(1202,299615645461932311582196629529),(1203,14899691635),(1204,100949475365906288218857546),(1205,9298276032309361516649),(1206,127005875364010),(1207,96720965007274009797328927),(1208,999917878961684594),(1209,36572404390318332344270870),(1210,102816284008602),(1212,1080990361923018823),(1213,123158188458017),(1214,105563586494497),(1215,1134992873239355453),(1216,9150670558927857172656),(1217,842274297670213779),(1218,83566038081560),(1219,3481969),(1221,15973564605),(1222,1035927976699158551),(1224,4827785482278861670450123669446678),(1225,130854434504879),(1227,15200626076826783572000),(1228,1693488165703065656),(1229,13872496542762679066649),(1230,1116976274834137143),(1231,138550948839478),(1232,1974487),(1233,13872496542762075086873),(1234,13208332681418425950255),(1235,1400676665629884454),(1236,13872496541113814548536),(1237,139101174235281),(1238,7674534665130150518817),(1239,139104597450972),(1241,9335052415876587913410),(1242,999917328333758611),(1245,19647258430258388293386262),(1246,8781695141208057626798),(1247,878307482668359705),(1250,13208332681419566997542),(1253,15973458095),(1254,1121520017039089872),(1255,864770298594459679),(1256,138553499009120),(1258,14899765402),(1259,11437373169657520209951),(1263,29319661219450040407744537),(1264,3449191),(1265,1013431426757615810),(1266,999917328870465671),(1267,8191349782456284315798),(1270,1013429227600052418),(1271,29319698112917294823981078),(1272,123709890822338),(1274,1004399485336018975),(1275,122059885076619),(1276,8486326530506415587462),(1277,684627416971264024),(1279,923349534779777160),(1281,131953878524016),(1284,1013431976446238880),(1286,106115422830746),(1287,1013431976714641568),(1289,100059182391327),(1290,12987016787981636984849),(1291,279807093454708262015361998880),(1293,139103120760986),(1296,12986944727638752886809),(1297,139104597319868),(1298,999917328870744214),(1300,16174940336),(1301,1292586425544015904),(1302,8302034751047320739985),(1303,122059885224090),(1304,851278746333962378),(1305,10551929440923711389721),(1307,8302034753246612430993),(1309,11806479192865420607517),(1310,26296202859679909463449626),(1311,4464630027627306311705),(1312,1071959525382807583),(1314,29319698144468883111936022),(1315,1013429226861772953),(1317,10551803340134145040406),(1318,1072180897788982561040507330582),(1319,9150666047630171045977),(1320,139104194674893),(1321,1085484072456175761),(1322,136351925076083),(1324,105562780581921),(1326,4464548965583463874585),(1327,1544765462205054998),(1328,12987070831177165439005),(1329,4612122915974116999197),(1330,16926990841650492131721238),(1332,1589895470011703334),(1334,65289927079803932852248712),(1335,13873054991865252077593),(1336,1117015863091470423),(1337,13577312604388730871887),(1338,26599578080260235488083990),(1339,26599578080272879938953242),(1341,864774697848676383),(1342,123615100291544634567647238),(1343,16175128798),(1344,3514711),(1345,1071981519508463782),(1347,139104395796656),(1348,1013431425616593053),(1351,11806208973589042167833),(1352,999917878962176135),(1353,14905514202092173467682),(1357,12953542810),(1359,131947905556510),(1361,10551929453568162258970),(1362,1121515617918664857),(1363,106114617417881),(1364,122060287795286),(1365,13208413754460270772294),(1367,1892574),(1368,14966702233),(1370,11806461178467179749408),(1372,9150404801458388541468),(1374,8523395679382683443335),(1375,1892567),(1376,106115422830749),(1377,15101214925),(1380,1035907085978165279),(1382,122060556353741),(1384,1139540462862344349),(1386,12953297041),(1387,116561857282242),(1388,100065222246431),(1389,16980345019),(1390,9335052415876789240002),(1391,11806425149670160793647),(1392,103366643802266),(1396,9150670557827942711496),(1400,3579060207452397232153),(1401,1040432681274515591),(1403,873796744135131270),(1404,34154552728566677006180377),(1407,299615645461891771489036132384),(1408,4888650045273050160963861810184224),(1409,130853629116561),(1410,139104395952316),(1416,1085498363825406097),(1417,106689880549023540245159958),(1419,16107044911),(1421,16980344989),(1423,9298023790048297885727),(1425,849303339624973870246088081440),(1428,8117414157133615882380),(1429,2535581007851665260734022372622370),(1430,127243907148985244444270679),(1431,131948911779857),(1435,106115489947808),(1436,15827815375333176762400),(1440,138546786983967),(1447,11806461196059701379097),(1449,1085473625686147217),(1460,10551785325185745502233),(1461,7261830577983853547571568783458310),(1462,8296332496021207130562548075782162),(1463,12986944724889504055321),(1466,4827785482278861670450123736801302),(1468,8855473083357954695207),(1469,8154397742012795330696),(1474,1292580927314640918),(1479,1040432681274695830),(1480,1139543210299244732),(1481,1597487),(1482,11806208973588706598929),(1485,16175169731),(1486,102266796138550),(1488,15435874351),(1490,8486511180284925698087),(1493,12483428410),(1494,136351925117048),(1495,12885426223),(1496,9664323631),(1497,1179695),(1499,138553901662310),(1501,12617969311018801094687),(1502,12483674170),(1505,1425552),(1506,11677589521),(1507,37783396393906147640672288),(1509,9335169526511745941680),(1511,458071970269077539887304269856),(1512,824256600088977543),(1514,11812593834),(1515,138546787246097),(1518,12550815898),(1522,869298093987930257),(1524,65289410570967669760229511),(1526,139104194674875),(1527,16980394159),(1530,12986944725439192760337),(1533,12550791334),(1534,124258371461295),(1535,102816082485383),(1536,67103352950441142543122578),(1538,1013426478418247825),(1539,16912449583),(1540,122058273407007),(1541,11476639774),(1542,12550799535),(1546,122060555919499),(1548,12987016787981905813536),(1549,123709890822174),(1550,13577348635934797389872),(1552,139100771664029),(1555,139104395690160),(1556,72846082666534655126831298),(1557,11437274089914821189654),(1559,16643981359),(1562,102264246001680),(1563,16911917086),(1564,1117015867252736089),(1567,7674750846158937096327),(1568,9298167937122211668057),(1569,1818799),(1570,15973351599),(1571,9298167905236373741599),(1572,8302034738949739716753),(1573,15503081502),(1574,102265051635847),(1575,122056126210131),(1576,1080963972637270070),(1577,1013416579524960410),(1579,12987016787981637378080),(1582,1134986279256858705),(1583,702640713217220636),(1584,138555109621880),(1585,130853696299047),(1586,1135033558256771143),(1587,74962293209700666021634215),(1588,1135030261869674529),(1589,123157785501792),(1590,819740354534367366),(1593,1134992876326101017),(1596,1139544862049951931),(1598,13872496542763753201720),(1599,1080949682677350433),(1600,999920077112828061),(1601,1914091971019407408),(1607,126449676247070),(1608,80273610948655),(1610,10588976087196683132960),(1614,130857051742378),(1616,1022438075786420378),(1618,5608458783280471924752),(1620,139104395853969),(1621,15503171614),(1625,1035927975088218151),(1626,138554572169328),(1628,14942159963120948469778),(1631,1139544861982597307),(1633,12483190814),(1636,963872585039691799),(1638,9150620988537844391975),(1643,11437373169657520111647),(1644,10551974491763392094230),(1645,8265010643116403949720),(1646,123151745146911),(1649,15033172015),(1650,11806425149670160719904),(1653,1035911484024561697),(1656,9150688561780017922200),(1657,138555109081203),(1659,122408351372412926619615298),(1660,139100771704989),(1661,11143175525098584399910),(1666,127006143865007),(1669,138548129792079),(1672,13577312602188029632529),(1673,1396207697397170198),(1675,16175055023),(1676,139104395854000),(1678,15237276345301798739990),(1679,8892344075504718160017),(1683,16912957584),(1684,130857723052207),(1686,138550143057951),(1688,15973564593),(1690,873801142450143366),(1691,1080943082922958879),(1692,102262299287583),(1693,130856850530459),(1695,11677589535),(1696,842270997188567071),(1697,108202661326189092844003375),(1698,16980074650),(1700,9335115473417257050290),(1702,9150404794861318774800),(1704,139104865443997),(1706,1581231),(1710,16912957487),(1711,1008885487811289119),(1712,102264782872600),(1713,299610809352780439751368302624),(1715,85772108308513),(1716,106115490054289),(1717,139104395952285),(1718,7674768860558251925640),(1719,240186664156269352916145717279),(1727,14965981262),(1730,86445058993886516537311264),(1732,9298122867041077305433),(1733,58034047809302028981575737),(1734,9298163430225458724976),(1735,1134992874514653262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30a216ac12305ad 0xc4424a84770dbe 0x20a405a872685db 0x103c20685930e76) (w 0xe2434486491246 0xbe417b82f510fa 0x203c40980ad0f96 0x205c05687cb0462)) (q (w 0x103418342f385aa 0xbdc17a83890c92 0x205c179880f05f2 0xbce410881305aa) (w 0x1edc35683590951 0xc1e55e85450976 0x2b43e583bd0932 0x1f8c66c875c861f))) (q (q (w 0x2d42c884390efa 0xb5440b832f0d5a 0x1f2c28983bd0932 0x5c44384311815a) (w 0x223437184030e76 0xf43fc82f705ea 0xb5440b80ad0f96 0xbca0b8c82105e6)) (q (w 0x21f434786250622 0x208417b82d5102e 0xbcc187817105ea 0x2aac183881c82e3) (w 0x1a244f081711052 0xbec17b82f510fa 0xb5440b80ad0f96 0xbcc1de84991042)))) (q (q (q (w 0xbce4d08171901e 0x34a217bc0ff02e1 0x203a17dc5f10a5e 0x12ec477430785d2) (w 0x233c11986ac861f 0x2d439d828b0e4e 0xbc41f78593081e 0xc3c17d881d06b2)) (q (w 0xc1c40782f905ea 0x205c05687cb05ee 0x204c3be817105aa 0xbc440742f585e6) (w 0xd040b883e9103a 0xb5440b82f31026 0x1df418380ad0f96 0x5c417a882882e3))) (q (q (w 0x171c0e387e282e3 0xb5c0b884bd02e2 0x5c42e387e31a0a 0x203c17480ad0f96) (w 0x47c00840ad8efa 0x68c0de867f048a 0x1cdc0f78c6a82e3 0x330c1d887b50712)) (q (w 0x24dc2e38797020e 0x1b0c312835f0c2a 0x30d43608a810d1a 0x133c44186d11a22) (w 0x29542738199063a 0x330a122c0ad004a 0x17ec39b83ad0d2e 0x185449b85c703de))))) (q (q (q (q (w 0x1a4a16ac02514aa 0xe2405b86e516da 0x91416a8c6b12a2 0x1b443738d11186a) (w 0x1b04441868d1502 0x1dc273831d099e 0x1f84045851314aa 0x1e5c486802504c6)) (q (w 0x171c0cc81a302e2 0x131c25e81bd007a 0x15b436541bd815a 0x9161c484e700ae) (w 0x2544122815f1985 0x29542e387e118d6 0x98c0918077004a 0x6f45fd8361007a))) (q (q (w 0x12c427983aa837b 0x125450781ef020a 0x8444fa4105891a 0xb5e529856285ab) (w 0x17b2174c49703ed 0x20c2178c3e1091e 0x1fc2179c73f0f6a 0x19461a42f58fd2)) (q (w 0x2eaa17cc26305ef 0x2fea17dc5c71a0a 0x12f417c817182e2 0x6f417a42fb85f6) (w 0x7e20dec23d0b8e 0x86417b41f998ce 0x24dc0de852b03f2 0x12f40b8802504c6)))) (q (q (q (w 0x151c58141f98a8e 0x7e60fc82fb034a 0xbde0fc8d390061 0x34fa17dc4790969) (w 0x241c238879117fe 0x100c41f89370932 0x3a449b43078b86 0x74c09083590a3a)) (q (w 0x3a62a28937060e 0xc9457b8d410f21 0x1c005811f077e 0x20bc49b883f01d2) (w 0x56442b40e98b86 0x71c603803083a7 0x170c07484bd126e 0x1e445ff8d2c81d3))) (q (q (w 0xc1e0908528838f 0x20fc3c881f91a7d 0x301425a41f98b86 0x8ec4f384d8861f) (w 0x12641598529013a 0x8ee1aa81f9126e 0x12644f28bfb1a7d 0x170c3c8883f126e)) (q (w 0x8ec08f8459120e 0x8ee2e18359126e 0x187c2b788951345 0x26d40fc83068567) (w 0xc1e24c89370476 0xc5419381c707fd 0xc1c4838a91076a 0x8ec4da85c3105e)))))) (q (q (q (q (q (w 0x19420e3c499126e 0x1dc43c88b690566 0x24dc2e18107023a 0x235467985290567) (w 0x20bc0e3889f0846 0x170c0fc87df01d2 0x126449b823b136a 0xc40fe8bd4838f)) (q (w 0x1aa44c380750aae 0x215c6348c570712 0x15a43a743078f22 0xc1c4e68cf30566) (w 0x32d43d9845f107e 0x3a42b5850706ee 0x148c2e181f90fbe 0x126449b823b11d2))) (q (q (w 0x15bc2a740e9838e 0x2f40ac849d0946 0x9b436641c784ee 0x73c22741f990f2) (w 0x20fc2e1893701d2 0x1d435840e98b86 0x107c0e3423b92be 0x9b60e48954838f)) (q (w 0xace298835511d1 0x25ec4be81f702d9 0x335c0228842860f 0x189432d8aa304aa) (w 0x5543bd4311815a 0x5b60b687390e2a 0xc863bf89bf0e79 0xc9605a82650ca5)))) (q (q (q (w 0x21ca193cbc50e55 0x28dc4f6433f8976 0x12540e987908683 0x215c0fb872a83a7) (w 0x1e44639815902aa 0x2b0c4f64155905e 0x16020fbc3bd037e 0x66425d84891332)) (q (w 0x225412882530446 0xef4200434b8c06 0x921adc4990656 0x34c40ee845715c2) (w 0x1e821b4c5f1188a 0x63e0c78195138a 0xdae24d83690005 0x260215ec4950579))) (q (q (w 0xdb62f8852b024a 0x17c425d81c51939 0x4341828a7486df 0x1c34384840d063a) (w 0x19442287230e26 0xf43fe4373815a 0x1bfc067820d0f9e 0x20e420684e713de)) (q (w 0x20dc125871b107a 0x3bc24c807706e6 0x168a1bbc49500a2 0x1c2c2068379860a) (w 0x1e243c0878f0ee6 0x3bc24c807706ee 0xdde056849500a2 0xaf424a800306de))))) (q (q (q (q (w 0xaf417c8cc2857b 0x5bc0928372857b 0xbe60328719186a 0x1c2c62583790f11) (w 0x103417c8cc30ee6 0x165400142f9815a 0xaf601282bd092a 0x1e04397838b16dd)) (q (w 0x2ac096436f8f0a 0x2e54547807b0412 0x198c30e86190572 0xada03dc0ad0c36) (w 0x3bc15e836f16de 0x2ae24c8077092a 0x361403d89630ff9 0x20d43ce87e70496))) (q (q (w 0x76462f8391072a 0x2ac02882b70716 0x624077807706de 0x126424a82bd004a) (w 0x2ae2e38c4a80f7 0x171c05582f906ed 0x1e143bc878f0716 0x1abc3128d8500ca)) (q (w 0x9407780770be2 0x2ae24c8495057a 0x1ec3a18bf50e7d 0x12640128c390156) (w 0x1ee15e849501de 0x1ca437280c50375 0x27bc1c3838900ee 0x11a433b86c5004a)))) (q (q (q (w 0x1a8c25184650b42 0xe1c1c188951246 0x27bc30f861b00a2 0x1c2408680bf03be) (w 0x1c1c389870b0e42 0x1ec38f871b019a 0x1dc24a80ef057a 0x9fa028c0ad0932)) (q (w 0x2a3c0db80710bfa 0x1d41a9810f0222 0x1d4c3ab80bf13de 0x1dc3a887670eb2) (w 0x184c312866d0932 0x1ee05684a70d5e 0x2902055c1810869 0x41c34540c58be2))) (q (q (w 0x2402096caa3019b 0x23a20ddcaaf08ae 0x2b6c0e4853308a2 0x77e4ba822083b3) (w 0xd6c014832b01cd 0x39e10a88068053 0x280a104c9790de9 0x7ac4fc427f823e)) (q (w 0x286050809b000e 0x151c3d28b2f0e49 0xadc0508030856f 0x26c1ce40a18f16) (w 0x25e403583b2856f 0x2a8c30f89231072 0x22c15b8847019e 0x1f643c581070f46))))))) (q (q (q (q (q (q (w 0x22e056827f0142 0x1c94050c4950899 0x31fc0a9814f10a2 0x22c13fc76b0f16) (w 0x280c21b8117001e 0x56424e408b823e 0x278c436885104ee 0xbe62328403085a)) (q (w 0x21b4428888f0939 0x119403a80310246 0x1d2443682770f16 0x56423c885086a7) (w 0xd4a1adc78b04fe 0x162441c835b004a 0x35404e87490b06 0x22c22e800f11ce))) (q (q (w 0xe4c02f409d8786 0x292a1a9c3c30116 0xd4c3b5827f192a 0x1174232800f10a2) (w 0x21b43f883c30116 0x274423878b019e 0x2742fd805e813b 0x943ec83c30116)) (q (w 0x214425d801a813b 0x1c02f868508ee 0x8cc04587b708ba 0x77a04ec3c3013a) (w 0x27400780070eda 0x77a04ec00b0116 0x2c3b681df8116 0x32821a9c00f000e)))) (q (q (q (w 0x2fbc558436f9186 0x1f6443682770e92 0x8cc2bd87d90e0a 0x21b43c588470446) (w 0x125424c8025149e 0xd4c02f8589013a 0x1d2455388c886e7 0x268c2d9876b0062)) (q (w 0x22fc3738cd91a86 0x1a7434c89290c4a 0x21b412680cf0dca 0x3dc3a44377896e) (w 0x2c00782690506 0x17aa07bc03d100e 0x90c15a84650676 0x201c0af80f71232))) (q (q (w 0x218c1bb87d9007a 0x16241b985870976 0x211c41c83c30116 0x17c3f8878b10a2) (w 0xd4c0128a4f10da 0x17e04e84950932 0x22fc4eb85ab0995 0x1b9434e86990cb6)) (q (w 0x25e43ec80cf06ee 0x88c11984b710c6 0x17c2c1857f127e 0x1fc4012886d149e) (w 0x211c428878b06a6 0x27424c84951072 0x12465a405f8786 0x232411c849900be))))) (q (q (q (q (w 0x16ca04ec24d00be 0x2a043738bbb0ada 0x2744eb8659122e 0x88c02f886d149e) (w 0x1264423878b092a 0xd5c1be8b6e813b 0x23e45408749083a 0xc46068a0281ef)) (q (w 0x57c171807503fa 0x1254428883900be 0x1e2c4eb89170cc6 0x34da19dc499108e) (w 0x201c07b8ab10156 0x20e44eb86590676 0x211c3c5849510a2 0x264c11c40f78932))) (q (q (w 0x9340328725042a 0x73c15942159a7e 0x9c43a48ab1196a 0x20e43c58215100e) (w 0x27407b805f0be2 0x1d245528a030446 0x16fc10a880704e2 0x3c04e80f704d2)) (q (w 0x20e42f8822300be 0xb94501409d8f16 0x3c02f809d0fb2 0x17a04ec0070016) (w 0x255465a40f79406 0xa8c28785e6842b 0x8bc65a8463042a 0x22c052809d01ee)))) (q (q (q (w 0x2b84110409d80be 0xb5439240f78116 0x20e458b803100ca 0xa8c435845d0f16) (w 0x3dc0ef80a5013a 0x17c501805f0116 0x22e0cf82a480bf 0x17f204ec0d507f9)) (q (w 0x2b42ff40a5815a 0x77e056836681ef 0x29f210ac0ad1655 0x2b467b4221815a) (w 0x2460568090845f 0x64a11cc0ad1971 0x2b40844193815a 0x24e05680928213))) (q (q (w 0x6da151c0ad0831 0x2b418241b7815a 0x176056805c8567 0x42a182c0ad08d9) (w 0x2b40f6410b815a 0x2b605682cc83db 0x1b62166c11d12a5 0x22d4506433b80be)) (q (w 0x2dea19dc33b07b6 0x6044ff843b06e2 0x208c44f80650e4a 0x10040138839111a) (w 0x1112013c499077a 0xb1c25585e90b3a 0x2984251886f08ca 0xef424c88230936)))))) (q (q (q (q (q (w 0xd4e19d888d0806 0x1a8c1a9863d10a1 0x9c3a48b690c36 0x208c51284010656) (w 0xef401e87d90932 0x27c40fb40278676 0x2234411832b884e 0x29bc43643538676)) (q (w 0x119416384ab0bd2 0x214453084a310de 0x186c44a86a306a6 0x3640a487490c3e) (w 0x9fc2018027016a 0x1f64411876b111a 0x474083833b007a 0x163c2c140278f16))) (q (q (w 0xbe425185890d5e 0x2144436835b04ee 0x278c14887490f16 0x2d406c84650a4a) (w 0x239c22e8a2f0806 0x9c1de888d08c6 0xf43ec833b000e 0x522013c4991046)) (q (w 0x189430981b7008a 0x128c4ce86af0cda 0x119414887d90e92 0x28bc05a80df01b2) (w 0x1e8c42d88e708ba 0x17c1de84991046 0x9fe0af888d0806 0x1a8c075812b0945)))) (q (q (q (w 0x2da430f861b0c1e 0x57c13880bd0416 0x8c406f826681d7 0x298c56e886e8257) (w 0x235c371889f1192 0x4743b580eb0e92 0x201c411827f020e 0x22342018851004e)) (q (w 0xef44f2812b0fb2 0x250a013c78b0932 0x1d401882110a8e 0x20e43c580650e4a) (w 0x9e02f80270db2 0xc44a981b1055d 0x1b6441c8075116a 0x208c22e89e3111a))) (q (q (w 0xef4013805f0932 0xf6c195888c80bf 0x1e2c013882300be 0x17e24a8a0e804f) (w 0x1e2075c49912e1 0x9740d94079807a 0x6c62a387a48257 0x31120d9c63305d9)) (q (w 0x15240d3420b8a8e 0x62e0c5836c834f 0x97646c845507c5 0x99e0678b851545) (w 0x9fe09983d70f1d 0x1dec3c882c10ea1 0xe041c48d8c8523 0x171c3d482b3055f))))) (q (q (q (q (w 0xb041578a448583 0x126403b849510ae 0xacc2d142af852e 0x171c157872b18ba) (w 0x126403b883f0f52 0x310424a8857052e 0xfca157c499092a 0x21d4184892906fa)) (q (w 0x94160c381017e 0x17c441f838910de 0x362401e880d02be 0x21d2176c0770e9e) (w 0x184c0db8283004a 0x1abc088866d0c4a 0x2fc17688ab13de 0x1ea4430874f1b12))) (q (q (w 0x20340af829700ee 0x46400842ed807a 0x2ac414588cf1306 0xa2c39987f68517) (w 0x2ac406428b905e 0x5640af872b0e9e 0x238c43740ab82ba 0xc26312812c85f3)) (q (w 0x20fc17c8c570d5e 0x13842ac40ab8156 0x2bc40fe8987062e 0x315c1c4825f0d52) (w 0x33437a425f8be2 0x362405542f998ca 0x1a72055c791109a 0xc2606783f30612)))) (q (q (q (w 0x2aa195cc5710dd 0x1f7c012844f06d6 0x125442b883f0932 0x238c357832a8157) (w 0x69401182690a1a 0xbe401e880d107e 0x1fdc69f884d0be2 0x29ec3a78d8905da)) (q (w 0x1264055803d0516 0x125442b883f0f22 0x1abc0d2850c8047 0x57c5788b6f18ca) (w 0xbd2055c03d101a 0xa0c05583890582 0x21342f8874f05da 0x20340af8875107e))) (q (q (w 0x140c34940ab807a 0x92424f84e512d6 0x22a416f82e30b6a 0x203443a87a910c2) (w 0xa6c3fb4249807a 0x2d457b89ef0c5e 0x69433c8b8f063e 0x92413488cf105e)) (q (w 0x1a8c49486a7112a 0xe2462b86af0cda 0x34fc055884d02be 0x8d441f803d101a) (w 0x1e4424a88570046 0x9140f640ab8932 0x22540558869016e 0x1ea462b86a30d4e)))))))) (q (q (q (q (q (q (q (w 0x8d443a883f109a 0x20340af84990046 0x125442b8791007a 0xabc47187f68157) (w 0x2ac437815f10ea 0x215c4268c6510d2 0x8c01e880d1a7e 0x126424a8791107e)) (q (w 0x194588872a816f 0x21bc05b81a5107e 0x1e442f88d3f0156 0x135c29640ab907e) (w 0xcb42728b751292 0x864284851f0aca 0x8d42f8838118ba 0x57c24c884d019e))) (q (q (w 0x9cc24a88570f22 0x8c43a80ab0fbe 0x1a9c1e8834a816f 0x92625388a90d46) (w 0x215c0af8273016e 0x1254011823510ea 0x1e4405587df019e 0x92205bc499109a)) (q (w 0x92642687df019e 0x158c0c081e516a5 0x1fda0f2c38118ba 0x9240868269079e) (w 0x1dc462381e513de 0x33c42b85f1154e 0x79610b884d0fbe 0x13942fb81990df9)))) (q (q (q (w 0x9241c08c5d0aca 0x7943a7815904ee 0x17c405b880d042e 0x21d442b8791109a) (w 0x125424c8023046a 0x203205bc0ab0fbe 0x1e440af8c691142 0xab468541e590ae)) (q (w 0x9cc13b880d0e9e 0x21bc1c4824904d2 0x20fc3c88d3f016e 0x8c11a887510ae) (w 0x79405587df0932 0xdc2b240b7892a 0x1d401882190dfa 0xe041c488bf10de))) (q (q (w 0x19452286990e56 0x2dc4348c650dca 0x2ac3ef80cf03ca 0x215c0118875046a) (w 0x12544268791107e 0x1172011c5f10932 0x9dc0564037877a 0x2de1e081fa8157)) (q (w 0x2034019805b02d1 0x31a40ae815f0e56 0x5a63c8814b10ae 0x5543a7842b1411) (w 0x2ca211ac14b092e 0x52c0b48907059e 0x5643a7815f101a 0x215c0ae872b00b6))))) (q (q (q (q (w 0x2141b88c690f22 0x574395805b0296 0x16e634879110ae 0x57c02d821b1019) (w 0x8d442b815d0e56 0x2b54634405b8f22 0x125c1cd8322810b 0x16c0a5882f010a)) (q (w 0x5a624b81e4810b 0x2c7c0af80f310ad 0x227c3c88085101a 0x16c0b481550e9e) (w 0x11e43ad4085905e 0x5743b8880d10ae 0x214395814f02b6 0x5a40aa874f113e))) (q (q (w 0x16e3c8882f00b6 0xaaa042c1c90599 0xc42a381cf1396 0x1e443fb82311682) (w 0x207c0268260829f 0xa5c0a7404d8462 0x9cc27485b2829f 0x2144624874882ab)) (q (w 0xd3c229815f02ae 0x576403878b1046 0x23e41f88c4f0945 0x5a6331866b1252) (w 0x2341f980190609 0x18443038a8101da 0x6605e89d70cb2 0x3b404680150211)))) (q (q (q (w 0x9dc39f4015808a 0x125425841e5907a 0x39e10c80e6846b 0x9263f0815f0ef1) (w 0xa2e3c8815f1019 0x253c17e842b01c1 0x18cc31842ad8932 0x24542418912855f)) (q (w 0x1d244bc82ea8583 0x9dc05e8a6485db 0x59e08e816685f3 0x2b5413a42fd89c6) (w 0x259a182c49b1ace 0x150c3a1431f852e 0x10ec06d81fa8647 0xc7c4e882d30906))) (q (q (w 0x36e01e8499052e 0x52c06d81d10fd5 0x3c15640db860a 0xf406d82e90012) (w 0x12ec4de400f8436 0x306c51b40db8a8a 0x1dfc24c842713da 0x12bc5168c1a83a3)) (q (w 0x27c20e8c49903a2 0x4ac0e8814d0ebe 0x3c18283230296 0x12642138a2c855b) (w 0x12641a084ae85a7 0x7440a6875f055a 0x3c09582d30296 0xc45d983050646)))))) (q (q (q (q (q (w 0x32ac31e400f86c2 0x11e425741d181d2 0x12ba156c4990856 0x126421584b309ee) (w 0xc1423b80e8860b 0x10ac25782ad04ae 0x1a5424c814b001e 0x95e0a5800f0856)) (q (w 0x86c00782cf17c9 0xc160a5854c859f 0x274218fc14b0f79 0xc8e12b830505a2) (w 0xc8c0a982d1012d 0xb0c18f8305059e 0x3645f442cf860a 0x2a9c5e142d1885e))) (q (q (w 0x95c16780ef001e 0x21c1ba807e801f 0x26b425988d880ff 0x21e007814b0932) (w 0x5b425a8c3f1511 0x3c0a5808712f6 0x126410940878012 0xb42077c00f0296)) (q (w 0x2425a8a890276 0x4ec02c88d88277 0x3c0a5808701de 0x21c2598284810f) (w 0x21e007814b0932 0x35b2077c2490fd5 0x227c14288d90066 0x24007814b0856)))) (q (q (q (w 0xba40b64087810e 0x21c4bd813b92fa 0x12ba043c009001e 0x23641f1842b1512) (w 0x3c0a5849902da 0x84e04383490012 0xcc4bd82e912f9 0x84e004800f0426)) (q (w 0x926004800f0275 0x12ba12bc14b055a 0x10ac07e825707ce 0x52c24c824901b2) (w 0x2232003c213000e 0xc5403f81d50a0e 0x36407e80b111ae 0x24142897b0426))) (q (q (w 0x3c46c8499010e 0x320203fc0070296 0x21fc21284990d76 0x1fc14280870012) (w 0x2c6007800712f6 0x1aec05889670875 0x25ec03f887f084a 0x12640048087000e)) (q (w 0x6d402d4007801e 0x2c06a83bf022e 0x3c142897b0932 0x2e14588568013) (w 0x12644a78a250629 0x1fe00682e880b7 0x1c0a5803b14d9 0x56c484403b8856))))) (q (q (q (q (w 0x202a043c6b30de6 0xc8409d40b189fe 0x4ee007897b01fb 0xc206ac0d50739) (w 0x11e40df41d58432 0x12641f582a71552 0x4ee09d842b001e 0x17140048439041d)) (q (w 0x259c153813b01de 0x26003800f0932 0xb24057804b041d 0x24003814b00b2) (w 0x3c46c828512f6 0xee460284b28097 0x12641f58aa90296 0x3cc29b40598856))) (q (q (w 0xfac55480590d66 0x10ac003800f0932 0xec25940598096 0x10ac02c83e3010e) (w 0x1c007814b0932 0x12c00780fd0096 0xa9c025807f000f 0x273c52c403b801e)) (q (w 0xee007803b0ef6 0xc1c08281ef07c5 0x24007814b0932 0xec003800d0096) (w 0x12bc07484f68013 0xec183842b0966 0x340a58499001e 0x1e004804b000e)))) (q (q (q (w 0x2dba004c1df1831 0x268a006c38111f2 0x1a8c530400f8b9e 0x12e56d80248077) (w 0x16624c80251871 0x179c02081db1125 0xb92020c2590596 0x262c463407f8232)) (q (w 0x17c4043cbdd08ae 0xda401840af8462 0x30e4397873f00ea 0xb2430540e98932) (w 0x70c69f40fd823a 0x36240ec8d44820b 0x1264074840f00ee 0x2f7408f8d348233))) (q (q (w 0x170c08c407f80fe 0xc40d188268233 0x1e1402c8ce300fe 0x46440c85f11066) (w 0x170c13688568277 0x46461c813b004a 0x166402041198932 0x10c05780768277)) (q (w 0x4640748499081e 0x4ee09d895c815f 0x474134803f1111 0x20045ee881f020e) (w 0x206401e823100fe 0x4b201fc0230f0a 0x1d433180310c36 0x20020e1c2711476))))))) (q (q (q (q (q (q (w 0x3f43b281c3020a 0x4ec011803f0fa6 0x1e1405f88330be2 0x164057884101d2) (w 0xfe24c8c390232 0x25ec02cc8a10255 0x297201fc495007e 0x2be232844b0ce6)) (q (w 0xc438e81cf05a9 0x35fc03b807500ca 0x21b2074c4990f06 0x2dbc62b83810dee) (w 0x4162f8861b0d46 0x1d451980cd0061 0x1e3c3fa8105019b 0x171c01f8855107a))) (q (q (w 0x330a082c5c30046 0xdf4454411985ee 0x2c8c11683f30ada 0xa0c2e18023015e) (w 0x90c0d786a28277 0x2c1454f41af9442 0x15b429a88a9056a 0x4ec0d78465045a)) (q (w 0x170c011803f0932 0x248c09e413b8506 0x25bc3c2413d912a 0xa0c09e86670276) (w 0x4a43b0413b807e 0x1e041798d51035e 0x4ee16f813b1066 0x46409e86670c3e)))) (q (q (q (w 0xfc03c81050506 0x4162e180230932 0x219c066831d124d 0x46641e878f0fea) (w 0x1b940d784651645 0x98c2d6823d0512 0x6be2e3803f18d6 0x6bc2e181f10045)) (q (w 0xf401f81050232 0x4162e180230b8e 0x8c08281f11991 0x126407485c30b8e) (w 0x248c2ba8250820b 0x12430f86cf0c06 0x1e3c3fa87dd019a 0x171c3298043107a))) (q (q (w 0x6408582f8835f 0x1fb451f81c704ee 0x98c5ce8cc30f2e 0x1dea085c5c718d6) (w 0x187c09d8801003a 0x124367813d0cce 0x170c01181af0216 0xfc08280430ca6)) (q (w 0x91c635401d8932 0x170c2e381d30092 0x7624c801d12f6 0x19b43128613036d) (w 0x2dbc4f786af0222 0x42e1c08b00820b 0x19aa056c0ad0945 0x14ac1778b01001a))))) (q (q (q (q (w 0x88c00c400d8be2 0x14cc0e5874a8277 0x6be1598a44827b 0xad4357866d169d) (w 0xa0c32741b796de 0x1d40d380308387 0x4943db86eb034f 0x20ac2f884bb027a)) (q (w 0x62a0e3c78f107a 0xc41c4886d0432 0xc7403a8af1108a 0x20f441581c710ce) (w 0x7424c884b0f1e 0x62c2e280228317 0x314394418b8fea 0x186c3518b6f0716))) (q (q (w 0x212c3c7883d019a 0x44a062c18b0932 0x1894519829b0252 0x14d424e86f10796) (w 0xeb449f85890b66 0x312c089c283024e 0x4a601f849900f2 0x1442c48483135d)) (q (w 0x2c041c08a531152 0x17c42958b9b0fe6 0x21643d0810480a3 0xa0c0fa83890fde) (w 0x120c591418b817e 0x25e4104833107e6 0x36120e3c0bf0506 0x71c2a8818b0b7a)))) (q (q (q (w 0x3a414180510252 0x72e01f801d018a 0x1e2c54f88a70f11 0xfc14180510396) (w 0x7406280e90252 0x90a094c03d06ca 0x2f1c52e81cb8ba2 0x8c2f181d38506)) (q (w 0x31401e803f0252 0xe040db412981d2 0x1e2c2958b011a92 0x1e04625878903ea) (w 0xa0c0e981c3029e 0x4a41b282310be2 0x31401e801d007e 0x17d418a40c581d2))) (q (q (w 0x1edc528859d1216 0x17c425d813d127e 0x120c3b240e99032 0x29d4591810d0253) (w 0x1e1424c884107e6 0xc74074884e836f 0x274409383ad036e 0x1e1405f81c30fd6)) (q (w 0x210400e803f1066 0x200442a82830932 0xf44bd803d018a 0xd5c14f8a5e817f) (w 0x264430f83171546 0x30c2f884bb0696 0x293437340c584ee 0x12ec5ba40e98de2)))))) (q (q (q (q (q (w 0x128c00b80aa824f 0x196c35180ed04a6 0x1a7449481110c26 0x5e1ab8a7715e2) (w 0x52055c5f1024d 0x184430388f90c9a 0x3b604589210cb2 0xc5c1118a5f06ad)) (q (w 0x30c25d80ab10e6 0x17bc01840c384ee 0x18e4443812c824f 0x1441c481c6836f) (w 0x4e44cf81050226 0x194c021801d007e 0x1f743ea87950932 0x2fc3e787770f8e))) (q (q (w 0x1ec2758ad88387 0x1f641c489ef021a 0x1f1c48785f1024a 0x1f6203dc7cf0eee) (w 0x1c441c083891172 0x76618e85a315e2 0x7643eb829300f5 0x1ddc00e81c30f92)) (q (w 0x10c329899f0f9e 0x1ee01f80bf0932 0x8c3948ca910d9 0x17141c0838b0712) (w 0x1fd441e878f020a 0x26a2082c85f0f4e 0x62c3f3883701d2 0x3424c8113038e)))) (q (q (q (w 0x44e01f81d30046 0x62e6478a9f1489 0x8c00681131896 0xfc09c810503a6) (w 0x12643298043003a 0x952082c07b017e 0x1a8c0cc865b1a3a 0x21b462b825f0d5e)) (q (w 0x8c41e85f1024a 0x21b2089c78f0b8a 0x1ca41c083891172 0x219c18e85a315e2) (w 0x1e3c2e280230226 0x44e40587f5107a 0x314055808f0b19 0x1b943f740c584ee))) (q (q (w 0x5a0e1c7e7011e 0x5e13b89790f46 0x5c58984e70f7d 0x3a426285b502d6) (w 0x172c13b80c50386 0x2a7c45c870a802f 0x1e2452285a30702 0x1e046258c8f0ef6)) (q (w 0x184c00a4017802e 0xd5c53b864d0d3a 0xd2c18b861f0d4e 0x562e282770156) (w 0x1c430986a30159 0x2bc434e892900d6 0x54323835714ee 0x3ec1a685c50f2e))))) (q (q (q (q (w 0x9dc00b802309c6 0x10c01f81050226 0x7448784990ca6 0xc200ac07b017e) (w 0x28cc03a81070626 0x2bc0e980230dae 0x1f7424c8043007e 0x34fa00bc7cf0eee)) (q (w 0x3032035c7cf028a 0x1c44018838901ce 0xc742d1807515e2 0x7400b806b0fae) (w 0x194c3bb87cf002a 0xfc24c80bf0086 0x1ae1088c0c802f 0x49430d899710d9))) (q (q (w 0x314415883d019a 0x4ea03dc5f10b96 0x30c19f8a630f4e 0x2b614b807b0046) (w 0x1544096823b0061 0x8c047800d05da 0x4e4056811903a6 0x194c021801d007e)) (q (w 0x5414b80bf0932 0xfc03d400d802e 0x12643298043003a 0x1ee00b8015017e) (w 0x9541ab81990b2d 0x88c30f86031246 0x30c19f883d019a 0x10c00e803f00f6)))) (q (q (q (w 0x5405f84990ca6 0x190c1ab407b802e 0xa5c2e58049011e 0x66430182a4815b) (w 0x85c09681f30c3e 0x49a057c5f1039e 0x3b2061c36500ea 0x20dc3ce82771966)) (q (w 0x20e444a89a8818b 0xc409680af0c3e 0x30c3fe8837018a 0x46413b80ad0046) (w 0x7401f800d00f6 0x2fc24c86530086 0x3600b8015052e 0x1a8c373800f0945))) (q (q (w 0x323c1ab8929011e 0xfc006878f1896 0x2fc24c8043003a 0x3600b8015052e) (w 0x24fc24483ad04f9 0x5ac428400f8156 0x1624272800f1116 0x274407489a30b6a)) (q (w 0x215413b87850fd6 0x560968d3e801f 0xa9417584c9109d 0x180c491834b0b6a) (w 0x3a00bc277112a 0x187c3c28833002a 0x343e98855002e 0x10c00e803f0ca6))))))))) (q (q (q (q (q (q (q (q (w 0xbf2006c499017e 0x1d444bd8275068a 0x340b281590296 0xd140b389d0801f) (w 0x52c4bd812b04ea 0xbaa006c00d001e 0x1254006400f924a 0x340f88d60801b)) (q (w 0x248c0aa83f0802f 0x187c00ec8950c06 0x3400b88d480f7 0x1d40ea8d188157) (w 0x1c1c1c083890e92 0x2b618e85a3148a 0x4f43db81a713f5 0x2b43a384bb024a))) (q (q (w 0x1d0439e803f0be2 0x12543a1873f0932 0xdbc0bb40af801a 0x27ec3c688af0136) (w 0x207c026826101c6 0x1362c88231001a 0x1d1c251893d0dc9 0x134134833f178e)) (q (w 0x2bc01180550462 0x12643a0874d007e 0x16c43a1873f0e5e 0x26e055800d092a) (w 0x4943538c570e91 0x1cf405687470696 0x2f1c5158014815f 0x1b3c057802300aa)))) (q (q (q (w 0x17c4055809b0e6a 0x12643a0874d007e 0x16c43a1873f0e5e 0x26e0068739092a) (w 0x2ae09e81a91b15 0xe243838ca90e91 0x1d1c15983810716 0xc9413082330156)) (q (w 0x1d04398803f04d2 0x16c43a1873f0e9a 0x2d40068739092a 0x5c24c809b0ca6) (w 0x1edc26f89fa8157 0x17c425d8125027a 0x132057c00d0e7a 0x1d3401f8051052a))) (q (q (w 0x1ce424a85b10e86 0x126404d8653001a 0x22a2028c0ab002e 0x315c1c486a303da) (w 0x2bc3a380510e92 0x1cc401f80170156 0x1d0c39f87410e9a 0x3439c84950b62)) (q (w 0x5e24c809b0ca6 0x152028c00d11a9 0x194c0288269009a 0x152026c00d0932) (w 0x134531872d010a 0x194c00b802300a2 0xfc24a87430136 0x5e00687390932))))) (q (q (q (q (w 0x196c68e8d130d41 0x1d2462b86af0d46 0x1d1c6b084bb024a 0x17c43978653015a) (w 0x1cd43a0873d007e 0x1cdc24a8743007a 0x3424c80170092 0x4aa026c00d0e7e)) (q (w 0x1340a58495068a 0x59c383404d802e 0x1934253872d0716 0x15400a861b0d46) (w 0x1d3c01e87350e9a 0x19d409540518e5e 0xfc24a874300a2 0x13400b84990e82))) (q (q (w 0x36006873f001a 0x5e1348a630ec5 0x12a026c0250019 0x134006804b850e) (w 0x2162e1802280a3 0x31e4497405180a2 0x1dc118800d0b32 0x5a04dc4990086)) (q (w 0x1fc5ee881f023a 0x1254420809b029e 0x1dc1188815007e 0x12643ff84990086) (w 0xeec314401780a2 0x134118808680ff 0xb9a026c0510be2 0x3424c85990596)))) (q (q (q (w 0x186c01d8756810f 0xfc3e780cd01fa 0x198c138896e8077 0x26e066861b06ca) (w 0x1d84111811d17b9 0x1ff41388a630032 0xa5c01d809b0f3a 0x9414780870046)) (q (w 0xfc00b804d092a 0x1f4a00cc051001a 0x9400c88330136 0x3400b804d092a) (w 0x14340cc8252802f 0x1a2c22b8bfc8033 0x170c0258022810f 0x5c625404b804a))) (q (q (w 0x104012409b80a2 0x106006859912ba 0x302c4638d3b12a5 0x17c40208791004a) (w 0x1060288017001a 0xe0454f82270e15 0x323c32989df0b46 0x1ddc3c2877b0f12)) (q (w 0x10402184950f02 0x26c00b803f0932 0x5c24a897a802f 0x340248024802f) (w 0x5c04280418932 0x7240dd8140810b 0x21404dc0250976 0x1240114085801a)))))) (q (q (q (q (q (w 0x9a453240ab8b86 0xaac6988223079e 0xb0c0e4810708ae 0x942f88a9b0076) (w 0xf40218653001a 0x5c02080230932 0x2a7c10d8a288077 0x168c522870b0702)) (q (w 0xec3c08789191e 0x12643298043007e 0xee00b8085007a 0xc7401283090061) (w 0x1e14427883300ea 0xfc042803b0fa6 0x5c01e8043001a 0x5a01dc4950932))) (q (q (w 0x5e24a803b00b2 0x14401dc09b0019 0x1a74312801480a3 0x194c02cc3f3004a) (w 0x1d1c18e804d0e6a 0x78439f872f00a2 0x12643a0800d007e 0x10446a404d802e)) (q (w 0xee01d8017009a 0xec3a3831d00b1 0x1cfc397841d0ca6 0x1d0c026803d0e6a) (w 0x5c3a0800d007e 0x202006c4950932 0x25b45798b8f01a6 0x342f8850d04d2)))) (q (q (q (w 0x34140014017834a 0x484023403b801a 0x19fc3458bfb023e 0x198c3118638807f) (w 0x2542020c12d0c36 0x340018499007e 0x10c01d8076807f 0x5c35740478932)) (q (w 0xbd4635826318ae 0xc03c83e90076 0x1fc200bc5c7001a 0x199c35382ef18ae) (w 0x2e7452a85ad003a 0xb5456c403b8b8e 0xea026c1cf002a 0xee2e1802303e2))) (q (q (w 0x1f3c131807b0259 0xee01d883d0ffa 0xec06781f11739 0x199a01dc5c30046) (w 0x1fac31c80cf003a 0x215440086230fa6 0x3400180170076 0x5e02385c7007e)) (q (w 0x170c01181f11985 0x3ba00bc04b002e 0x170c2e3802319f2 0xc00b801d850a) (w 0x221c31c4017801a 0xee24c8043009a 0x5c006860d0005 0xc0b881bc807f))))) (q (q (q (q (w 0x1fc2023c4bd001a 0x1fd43f38899048a 0x3400180870fde 0xfc0238043097a) (w 0x1f4a025c499002e 0x12c40087eb0082 0xc24c80470086 0x171c01f8017001a)) (q (w 0x9425e8086807f 0x5c0068003007e 0x3400180871986 0xa00bc017097a) (w 0x125400b800d003a 0x6044d58936802f 0x2a9c00b800d057a 0x2ac0068003002e))) (q (q (w 0x5e24a8499002e 0x25200cc65b0031 0x94c25383330042 0x245c47c83f31776) (w 0x19ac2cf846b0222 0x23946b188890cc6 0x6200ec2730576 0x86416b40198be2)) (q (w 0xaf40d880028043 0x79c2d3403f801a 0x2fbc28d84570892 0x714154813109ea) (w 0x5c2f884bb0952 0x9401f800d0006 0x11e2de803e8083 0x45c053404b9a4e)))) (q (q (q (w 0x441e1823301a6 0x5d41088945022a 0x34001803f0096 0x11e00b80471146) (w 0x12e067807d0f9d 0xb8416f820d0235 0xc1f2820a80a3 0x40441e4059801a)) (q (w 0x103400e40799832 0x20d43ce87e7107a 0x1a743728bb6803b 0xc5d682730032) (w 0x8c24c8077001a 0x8c24c8077003a 0x5c025899f0bc6 0x11c020849900ee))) (q (q (w 0x16427180590046 0x642e280ee8033 0x1644e880590046 0x5c1804019804a) (w 0x10608f88b0803b 0x8c404f8bd1003a 0x760068003002e 0x3400180170289)) (q (w 0x50c00640178032 0x1b94492804c808f 0x74021800d0006 0x11c56c404d8932) (w 0x1c8a02cc019003a 0x1ac32f8065009a 0x33c00b800d0006 0x6400e804300b2))))))) (q (q (q (q (q (q (w 0x13bc0db40178932 0xc00b87fd0f9e 0x7424c8043001a 0x23ac01140178032) (w 0x13942e78381153e 0x16d42d986bd0202 0x199c335889511f2 0x103400680030c72)) (q (w 0x4cc24c801d0086 0x7400b877b0f1e 0x188c01d40178032 0x5c40087851066) (w 0x6400e800d0006 0x5c1b5800c802f 0x20cc0d88d5e802f 0x3400180170f0a))) (q (q (w 0x5c02388d8802f 0x2a9c00140178032 0x6601f8017001a 0x3400185ef002d) (w 0x3dc35c40038032 0x1254001400d8972 0x29fa00bcc430007 0xc55740198006)) (q (w 0x20f417787ce803b 0xc07f40238ffa 0xfe17587388077 0x11e1c1846b0949) (w 0x1804026c2a300b9 0x209202cc04704f2 0x5c018405d8006 0x1ee00185f280d7)))) (q (q (q (w 0xc54256834709b9 0x151423b8a5108c2 0x199a040c0030976 0xe9411a40858696) (w 0x21e001814b04ba 0x1e6080807910d9 0x25626084c314e5 0x228a04dc8e700ed)) (q (w 0x2eca04fc0030582 0xc4b340a78142 0x4342be845e8157 0x347a056c003020e) (w 0xd8c2ac40af8006 0x9ec14082d9183a 0x7745e540bf89ce 0x30e0d9853f1722))) (q (q (w 0x261c63e82a10b69 0xb7c3338669112a 0x17a2062c00309ce 0x33615a85eb0e06) (w 0x5f4602805f0635 0xc24681ef05d2 0x34e177804e80bf 0xc2fd83930ec9)) (q (w 0x39e23b812881c7 0x16a2074c0031811 0x291206fc00301be 0x3b62068389028e) (w 0x1dbc077c4831ad5 0x40606f88e681fb 0x41c170814702d1 0x2a1c42e41058006))))) (q (q (q (q (w 0x4140fe80031436 0x16a4081810100ee 0xc14d810713aa 0x17ac2bc8626820b) (w 0x39c089c52b135e 0x41c07e810501c6 0x5d404440fd821a 0x29741d180350e9e)) (q (w 0x2daa01ac46508fa 0x1a6427688bf00ea 0x11741d685d90a76 0x1ae431b84b9006a) (w 0x884052864702de 0x4c081807717ae 0x41c4ea85a90202 0x93414d810f0222))) (q (q (w 0x4343b887a910d2 0xc9a01ac00301f6 0x215c23c8d17015e 0x21d43b880fb006a) (w 0xd6001810d01fa 0x35c336840704c9 0x15c4b48a710d1e 0x1bac0d1812310aa)) (q (w 0xce41d6803100ee 0x120c1c98075006e 0x20f4436835106b2 0x41c43380ad0ede) (w 0x15e001829b021a 0x92c3b5831d01d9 0x51c11b40898ed2 0xa040d040ad8712)))) (q (q (q (w 0x22fc16f807509a2 0x1a7434c84b90cda 0x2942ec86b90c6e 0x1e8c43189790442) (w 0x2b60878111015a 0x139c0528a931205 0x20e441b88350f3a 0x2241c983ad015a)) (q (w 0x404081801300ee 0x44408681070b52 0x226001824d021e 0xc428081790e7d) (w 0x20cc62184e718a6 0x17441c88370ec2 0x22407183bd00ee 0x43408389d500ae))) (q (q (w 0x3ea02bc0030536 0xd402b8089904a 0xc07480ab003a 0x2d4067809a806b) (w 0x1d5c04dc9bb00af 0x9cc04d40ad9572 0x25a204dc875133e 0x75c34c885511fe)) (q (w 0x19418e872907ea 0x7c067883d0e9a 0xd44433886d0fba 0x2ad462886bc803f) (w 0x1a74494866d0d46 0x1f4a017c40d005e 0xbc02589730002 0xdc1d68077003e)))))) (q (q (q (q (q (w 0x120c1c980ef08be 0xa6c01a80ad0136 0x41c074810d053e 0x7e00180ab003a) (w 0x106c4c388f90011 0x240c334866b082e 0x261c484e7156a 0x213c3a381ef0e45)) (q (w 0xd614c8888805f 0xc295834315d1 0x26e23b81f6806f 0xd5428582f100b5) (w 0x24e44d982b5075e 0x3ac51282b7156a 0xef402781fb11ce 0x116a056c0030582))) (q (q (w 0x24e41cf83a90226 0x14fc5438d1905ae 0x2be001852b0fe6 0x16540188bb3043e) (w 0x16a071c0ab013e 0x37c1db88d715ba 0x338c41e895f0036 0x26c00b803100ea)) (q (w 0xb8202dc003077a 0x186c4c38663017e 0x8e40cb40bf8c42 0xa0405f8149018e) (w 0x6c0818aff04f6 0x140439f81d719c6 0x5c01882051766 0x20dc41a879d09ce)))) (q (q (q (w 0x1dc02e883d1072 0x38c001809f00b6 0x224055801f003a 0x84018405b8006) (w 0x14fc3f98075108a 0xc05582c10a56 0x1b9406187d28043 0xb04177804b0fae)) (q (w 0x34c03b861f1246 0x74055861b0cc6 0x5ac03e40898006 0x8404481490156) (w 0x58a010c05b003e 0xef451280371272 0x12c03b40378006 0xc05a82c1006e))) (q (q (w 0x8c331861b0292 0x7c055801d0042 0x11940df402180b6 0x8e62b8c190806) (w 0x1d3401bcadd113d 0x2d405e80eb144a 0x8c35786250292 0x26c1de886d10aa)) (q (w 0x8c3f8407d8006 0x2b405a80350fd6 0xb0404d86630d46 0x226001804f04e6) (w 0xcbc4d9802d1505 0x52405a8a250802 0x151c03e80890c36 0x13c0fd80750062))))) (q (q (q (q (w 0xb600182c1077a 0x1e418c838903c5 0x35341e481d710aa 0x1941338a770c2e) (w 0x21b43ee831d006a 0x7442f88670fea 0x188447f802100b6 0x7c0a4861b0d46)) (q (w 0x1b9462b886280f3 0x188c01a407d881a 0x142044c7eb0fa6 0x1f6439a80cd0196) (w 0x127a028c0030fae 0x1fb43f885c90482 0x2ad401a8a3d05c6 0x11dc36b805104e6))) (q (q (w 0x63c03c807d0112 0x27844c386630d46 0x188430d88951246 0x1dc02581490c3e) (w 0x16c00f801d005a 0xc01080ab0582 0x289401b873e8043 0xd405a80bd01d6)) (q (w 0xef402782730fce 0xd2016c0030582 0x1f3c3f384ef0096 0x20f401680770156) (w 0x2ac02d801f0042 0x1abc336881a8043 0x119424084a3012e 0x227c42b83550876)))) (q (q (q (w 0x1d3c07584030856 0x2d406780bd00ee 0x20bc3ef8273006a 0x16c01087f710ea) (w 0x3a200fc0ab003e 0x30a200fc01f0b8a 0x2ebc0354021890a 0x18f200fc01f005b)) (q (w 0xd600183bd144a 0xb6a01bc00302b9 0x225436885e50b12 0x231434489570a46) (w 0x39c58d405186fe 0x57c4e882a702a2 0xbc5db405b803e 0x11e458d816e805f))) (q (q (w 0xd440284079854e 0xeec273831d08b6 0xdc1c080b106f6 0x52c2ad81d700be) (w 0xa9c23c80070382 0x312402a40518006 0x11e4043807900a2 0xabc0178967054e)) (q (w 0x56c0ab815f00b6 0xbe001801d003e 0x1b4436a81ed1659 0xeb40da405b881a) (w 0x17ac2c481370822 0x120c00381c10bca 0x7f429180990006 0x139c02d825b0aa6)))))))) (q (q (q (q (q (w 0xcc0778807061a 0x120c19c8c151212 0x190c4b385c50016 0x1b243f087990ffa) (w 0x23644bd801d100a 0xbc4058801081a 0xc00f80070382 0x171458d880c8017)) (q (w 0xbc36487e108f2 0x94005c00b003e 0x12ac2ef85ba803f 0xbe00183bd0b32) (w 0xce2578a2d13e1 0xca03cc17f18a5 0x2b32019c003030e 0x6141fd40878006))) (q (q (w 0x26643d883c8113 0x27e42280651949 0xc2588a0f0755 0x2fe2418ad0815b) (w 0x64a063c0751965 0x32065c8cd0402 0x139c4d3400d832a 0x32cc41e800d04aa)) (q (w 0x1d40378b17106e 0x43c0a3829f004a 0x1d3a066c5c70222 0x21c285889f017e) (w 0x2fe1de847d0876 0x289405f8c4d065d 0x15c0fd83bd01d6 0x253c05e801d007a)))) (q (q (q (w 0xc0678077016a 0x32ca02bc5c50b8e 0x32a05fcb790046 0x2c5c14e8837106a) (w 0x95403a806f00d2 0x180c2e380bf0197 0x1a8c31086450c3e 0x171c48781490c36)) (q (w 0x333403e8cb2817f 0x187c49186030196 0x186c35186210c8a 0xc405f80770292) (w 0x8a4006407d804a 0x954266806f00d2 0x213c4288ba51116 0x180c4f0807d0b8e))) (q (q (w 0x33402b81490c3e 0x7400b8031007a 0x5c0188a13004a 0x16f43b04057807a) (w 0xc40a980751aba 0xc467180571aaa 0xc68b80579aaa 0x124410e80ae80fb)) (q (w 0x1f40c680310b8e 0x8fc049405780ae 0x67c037825504a6 0x5c5de4045808a) (w 0x1140a4405780ae 0x24da022c6250cb6 0xc4203ec4bd0a42 0xd403b409398c6))))) (q (q (q (w 0xf405a82af0096 0x5ba025c057003a 0x310c169803100c6 0x171c00e863d0136) (w 0xc02b82af01d2 0x29dc07a8646815f 0x1e425781070806 0x7401e817f08f2)) (q (w 0xc02b82af004a 0x39c4a688ec80f3 0x41c086824b012e 0x1e402b82af0936) (w 0x100c2238ac2817f 0x2b600184af015a 0x2b423b8d0b01f5 0xabc2e281850142))) (q (w 0x2bc03b80bf00ae 0x28607485c70096 0x116c518850b0b09 0x288c35583bb0f86) (w 0x12bc5078cf10886 0x2b6001847711da 0x20f40f280991351 0x65c839106e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123707273224246),(1,223),(2,999901933895303246),(3,1761313),(4,1382810917751923145259970856114177030834544672),(5,136352328269855),(6,513464784553852934),(7,10588976081697648336921),(10,86445095576586155345575967),(11,175),(12,1974503),(13,74962256289212361784475745),(14,231),(15,12886425631),(16,5132046388157733562567524611539058),(17,871574774577562172932867350560),(18,2039994),(19,1080982120619196528),(20,127008022519922),(21,896319142465953906),(22,1572928),(23,9335174024062515560562),(24,1425454),(25,1013428676434862225),(26,8486515702033072439410),(27,131954281152545),(28,12214255649),(29,241),(30,1581239),(31,846809020918896792027456340023),(32,102816619323506),(33,14362787926),(34,8782565639842110285384908540207126),(35,12987070831176561827872),(36,139102583791803),(37,869296990314553367),(38,8276094665860160089348510792810521),(39,118209714733110),(40,344406966260194493951060897729307520540705),(41,4206303548602751008774),(42,138550948593688),(43,123158255845407),(44,479138343840596640478417246262981797609497),(45,7484508759695528735564744922619938),(46,647199),(47,76473708689112332649078929),(48,12214255663),(53,46),(59,14362820694),(60,58337533692314251576999967),(61,238),(62,1117025214175592563),(63,136904366006386),(64,76473081499814927244214386),(65,1008923974476439630),(66,97024819964834275916177430),(67,14765670605),(68,1085491218275115161),(69,93696215596118192817561625),(70,708186330525489717430808944659),(71,6957173539756478022558477596229657),(72,56831271426894235268499945912483307554),(73,4828435313541754254785113618575940390154846214),(74,1657386792058101839),(75,138550948626460),(76,1116976276444995662),(77,1139534415212855410),(78,8191327264458147045523),(79,74959009274872696983379999),(80,72542670457843849390981151),(81,124259243548786),(82,1823976541990764550),(83,123708078497839),(85,1523827),(86,5132063715993331599447742416617586),(87,118210453520415),(88,1116998270905679905),(89,1116976274834137118),(91,1017931725500735602),(95,477901073424768077809880129563),(97,9335169526511209029826),(98,42041399453588977567467017059187490848),(99,1035927973007777823),(101,931005871798895140596576010295),(106,1035946122064060530),(109,1044962119358201970),(110,8486502191233452327059),(114,1121530462801936498),(116,12482723871),(117,118761685434482),(120,139100771770482),(121,8302034751046850683025),(122,76473708689102436977524893),(123,1841990940500246534),(124,7261384919569305022835929957679110),(127,1974494),(129,6862796847897752903769),(132,17530678889124769464139782),(133,4888650045269840278872400354279456),(145,1843375),(146,9335137999664616849522),(153,1116998272918429726),(154,1116998823077740696),(159,1139547609687883890),(167,1135009922716500082),(176,85772108693537),(181,16980516919),(182,105563317993505),(185,1139514622124163105),(189,103366958025213128301256783),(193,75263934305749616066535569),(197,594280735670675088026890387478),(200,163831125205002),(206,16912375838),(213,12987503185538090393632),(214,106115422748817),(215,18943588268311194510422012579209822240),(216,1433745),(220,34156139369243294849949728),(223,990910679707304050),(224,14362001441),(229,309521583406471140555536924704),(230,1080969468920078383),(232,76170628638938691372294174),(241,826974172819597133426425659462),(244,132503701790865),(247,1139534413803233425),(252,307045703770658260524204482594),(253,1017931725769457778),(259,123709018054801),(266,309519165997517732022256468002),(274,995407130697097386),(277,123709823795354),(279,14942425704640249831496),(280,102816619585650),(319,5030592236878368486226102289956894),(326,5030631862445970836595770831593519),(328,792357794553531445545344958494),(339,12886179873),(343,15101092026),(351,123617277192009961460531234),(358,842273747042017394),(366,9150580471538992431218),(371,626472924513693461712236642456),(373,12618117929805699014681),(375,96723400707105666021908512),(377,86446091993499562355712026),(381,1013428677374115997),(389,139104597319885),(391,68010194893609404044935313),(396,3579060206902842753046),(404,19647258394225192691089440),(407,8486502191235264069766),(410,7302553929377092452842147573727270),(411,139104194404539),(414,4868347791147642144683789977378842),(427,12618009843414642122777),(430,1116976276444995614),(431,13245271208861257801798),(445,105563317452833),(454,279805883864684250897179738129),(455,123158187851809),(477,14295916658),(478,14430134386),(481,14161174642),(507,8486344548204064129138),(529,1121515618656944322),(537,1121520016837673154),(542,1139527816330846322),(560,1040450824625995890),(584,138550947733535),(596,15973761226),(604,23757471843),(605,15504007282),(607,1139547057717338269),(625,16912957470),(631,1116998272918601785),(652,134155586953330),(659,108202698242195238399959087),(686,9335169526510336524440),(712,102816619257970),(716,139104933027954),(717,623996741539576004203577925746),(718,139104664330354),(722,279803768576604373966018437152),(724,8486502173637977514081),(731,124259243802738),(764,8301854571868054609943),(770,279807093454649707523289243680),(772,3547439),(775,3449113),(780,3416349),(781,3383583),(789,217711624732730),(790,219910647988282),(792,16913031354),(797,1346631267655155746),(800,549706433878633453079281008662),(801,1035945574924869696),(803,1135033562417520711),(809,117659959230487),(813,3547447),(814,9298023790046486437952),(822,3547457),(823,34155991763778153507848224),(829,3252579),(830,3285347),(832,9150621010532305518689),(833,9335070436872905252978),(838,3514703),(840,869283245211238416),(845,8191327264457543311495),(857,80273610948638),(862,12987052816778589241376),(863,118211057238130),(871,1116998272919207993),(881,1121514514984001650),(884,1949911),(885,1116972981198831736),(886,12323339334091253866566),(896,3416445),(915,1121496924475826326),(930,106393736776387530959618078),(938,1116976276981882910),(966,1017928977057505394),(973,1017935575871864946),(985,999920077314154653),(988,108208011521560239841525790),(992,1139547610761887858),(1000,842273746773524594),(1017,139104060350578),(1032,2398324453952576544793),(1039,842274297670066290),(1089,3383655),(1090,2941249),(1094,118761685311602),(1098,3449209),(1101,9150548933144977547322),(1102,1139547610761625714),(1103,977399330331181209),(1106,105557411618847),(1111,1098993770350174322),(1112,102816619380850),(1115,36573843430029008950460454),(1123,103366643867762),(1129,11806425149669892284448),(1132,123158188392481),(1135,5030631862445970881631764957560864),(1136,36574175493949131160223792),(1139,118207835979890),(1140,129755929460851),(1144,1139547609419415666),(1145,1139543212849643722),(1147,1139547610426032242),(1148,3514721),(1149,2892097),(1150,1445708812874547232),(1151,3481935),(1154,999920076105867378),(1157,1008886590141939808),(1163,3383607),(1165,11843201539279130247199),(1166,19647073926779507122053142),(1167,26297162157928486757777430),(1169,3449175),(1172,3383639),(1173,4612122915974116933661),(1174,16980385949),(1178,139101174358176),(1187,1080943079768596510),(1193,842273747041992818),(1195,3383631),(1199,5030631862443314122602504318738464),(1202,299615645461932311582196629529),(1213,123158188458017),(1215,1134992873239355453),(1218,83566038081560),(1222,1035927976699158551),(1229,13872496542762679066649),(1231,138550948839478),(1232,1974487),(1234,13208332681418425950255),(1241,9335052415876587913410),(1270,1013429227600052418),(1275,122059885076619),(1290,12987016787981636984849),(1291,279807093454708262015361998880),(1296,12986944727638752886809),(1297,139104597319868),(1303,122059885224090),(1309,11806479192865420607517),(1314,29319698144468883111936022),(1315,1013429226861772953),(1321,1085484072456175761),(1324,105562780581921),(1329,4612122915974116999197),(1332,1589895470011703334),(1337,13577312604388730871887),(1338,26599578080260235488083990),(1344,3514711),(1359,131947905556510),(1362,1121515617918664857),(1375,1892567),(1376,106115422830749),(1380,1035907085978165279),(1386,12953297041),(1387,116561857282242),(1389,16980345019),(1391,11806425149670160793647),(1403,873796744135131270),(1404,34154552728566677006180377),(1407,299615645461891771489036132384),(1408,4888650045273050160963861810184224),(1419,16107044911),(1435,106115489947808),(1436,15827815375333176762400),(1440,138546786983967),(1481,1597487),(1488,15435874351),(1490,8486511180284925698087),(1495,12885426223),(1496,9664323631),(1497,1179695),(1506,11677589521),(1507,37783396393906147640672288),(1511,458071970269077539887304269856),(1526,139104194674875),(1536,67103352950441142543122578),(1538,1013426478418247825),(1548,12987016787981905813536),(1552,139100771664029),(1555,139104395690160),(1557,11437274089914821189654),(1559,16643981359),(1563,16911917086),(1564,1117015867252736089),(1573,15503081502),(1579,12987016787981637378080),(1584,138555109621880),(1586,1135033558256771143),(1590,819740354534367366),(1598,13872496542763753201720),(1601,1914091971019407408),(1607,126449676247070),(1608,80273610948655),(1625,1035927975088218151),(1631,1139544861982597307),(1633,12483190814),(1645,8265010643116403949720),(1646,123151745146911),(1649,15033172015),(1650,11806425149670160719904),(1653,1035911484024561697),(1661,11143175525098584399910),(1697,108202661326189092844003375),(1706,1581231),(1716,106115490054289),(1719,240186664156269352916145717279),(1735,1134992874514653262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575691 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2b2418e809f14e9 0x225406580ad030e 0x15204fc1490c3e 0x27c630864705d6) (w 0x52430f89230142 0x2bc03b8079017e 0x171c0258025003a 0x1e602b82af01d2)) (q (w 0x19420180330e21 0x1dc086831d14ea 0x43e7804f0eae 0xf415780790fae) (w 0x171c0258057003a 0xf407a400181d2 0x400e807c8067 0x85c0494065804a))) (q (q (w 0xfcc018869d00e2 0x1f9c44d831d00ea 0x1dc012801d0fde 0x14ac2ae802080e3) (w 0x522010c00308ee 0x1dc03880bf001e 0x31843238055133e 0x2244d080770042)) (q (w 0x15c00e803d0096 0x19401280010a7e 0xbfc4798630801f 0x429f800f0606) (w 0x3e09180568003 0x15c01280330921 0x25c0a680548097 0x52c02b804b015a)))) (q (q (q (w 0x2ac0128001000e 0x15c0078031014e 0x330c000c057055e 0xc7404a81e2801f) (w 0x102c20283891832 0xc1df809c8097 0x8c53481fa80ab 0x323c20681ae80af)) (q (w 0x15e02b806580ee 0x1c634e865b0115 0x1e043b984e700ad 0x1e2c6258789007a) (w 0x1dda02bc001153e 0x19203bc03d0002 0x67c01885470dd2 0x2a7c3c7878900ae))) (q (q (w 0x43bf87730f02 0x15e00e8025001e 0x3fc02b80010f09 0xc20040578006) (w 0x1e6001846280cb 0x28ba03ec00308b5 0xc3cd40898006 0x24e00186828117)) (q (w 0x300204ac0031365 0xc19740978006 0x27e00189f6813b 0x16a2050c0031209) (w 0xc00d40af8006 0x2fe00186408037 0x1a02065c0030d35 0xc06e40cd8006))))) (q (q (q (q (w 0x16001800481a7 0x166a06ec0030305 0xc07940df8006 0xe00187b281c7) (w 0x1c2c0338d550061 0x19e000877f03de 0xcc033809b0159 0x43bf8781001e)) (q (w 0x1e0400b8bc48067 0x424d80330d22 0xce0f583f6802f 0xc2033c1eb01a5) (w 0x7ac06d40ad926a 0xc60d8803081a7 0x7e206dc0070381 0x67c29388b706be))) (q (q (w 0x323c02d8a73015a 0x1dcc0a585cb0f02 0x139c06d840d0f0e 0x3c3c4878f0f16) (w 0x138c02b80010f0a 0x5ac271400f8002 0x740128001001e 0x4271801700ee)) (q (w 0x7bc5d94001804a 0x36c0bd8090801f 0x24a447c8c570942 0x16d437386ef12ae) (w 0x120c3a8401789ce 0x1e0c00481bf0572 0x5c201840d01b6 0x1e2c6618781153e)))) (q (q (q (w 0x1dfc3c387730ef2 0x1dec3c4878f0f0a 0x934000800b0266 0x2c271816b0b96) (w 0x42c35e40098002 0x2d40324057881a 0x220c12989a5062e 0xe3203bc19f122e)) (q (w 0x167402f870b128e 0xad415c8a230ea2 0x1dfc3c584e7018a 0x1e04061809188ee) (w 0x1de400484e31986 0x4cc3bd87890efe 0x2b612680010016 0x2b4271892d054d))) (q (q (w 0x26000800b0012 0x1e3a01fc643007d 0x94000800b0012 0x2b60008bae8013) (w 0x15a004c01d0011 0x15202bc2ef11f6 0x6ac3e040558862 0x1814335852311f2)) (q (w 0x148c50b40c399ca 0xad409f889d08ca 0x1e143c587810186 0x7c3bb40c38ef6) (w 0x1aa004c0090002 0x40c33740ad815a 0xe243c7801b09ce 0x6e3c4878b0f02)))))) (q (q (q (q (q (w 0x30da062c8f90045 0x312c102801b0186 0x7c3bc878b0f0a 0x1ac0558009015a) (w 0x3c05940098002 0x1dec3c08c370122 0x2c3c787890ef2 0x2ac03580090002)) (q (w 0x740358b93004a 0x1564055805a8013 0x236454f8031040a 0x1dcc00480db0f0a) (w 0x1e2427387810ef6 0x3e000800b0f1e 0x1e243bd80510011 0x2ac00780010016))) (q (q (w 0x2ecc000800b09c6 0x2ac625400980d6 0x2600480010016 0x24000800b0f15) (w 0x7c3bf4009804a 0x132000c0090002 0x2bc4854009808e 0x601d80008017)) (q (w 0xcdc000400f852e 0x7e25f80008037 0x2012cac10001 0x47400040318392) (w 0x1361628000808f 0x2028c2b10001 0xb1c000405b8462 0x2ae16580008123)))) (q (q (q (w 0x2056c2c90001 0x1f4400040af8f1a 0x39e007862a8187 0x2074c00f0c59) (w 0x2b6c00040338066 0x24e049800081db 0x2077cc210001 0x3c67d409f813e)) (q (w 0x3d665f800081e7 0x207dc8af0001 0x231c00040fd8586 0x286050800081ff) (w 0x2080c00f0211 0x894000410383d2 0x4260d68000820b 0x2085c9530001))) (q (q (w 0x2fb40004005800a 0x43e4588000821b 0x2047c00f011d 0x5cc000402b8056) (w 0x44e2c880008223 0x2024c0490001 0x207c00040f181e2 0x45e0078190822b)) (q (w 0x2001c0030001 0x1040004119859a 0x46e0a780008083 0x2013c0270001) (w 0x3c0224001802a 0x2dc06f8010801f 0x103400b4015877a 0x1e243c78a9f0266))))) (q (q (q (q (w 0x5e3c587730f02 0x315a005c00b0dd5 0xeec11540458096 0xfc405404b88e6) (w 0x2de48d82de807f 0x2861e182dd0141 0x45a06fc07509dd 0x2c5c03541178c76)) (q (w 0x23e43688044823b 0x27b43a240458d1a 0x7c077411f8806 0x3b408288e8803f) (w 0x3b601880ab0a66 0x3be03585c31682 0x3b607780ed0339 0x7fc02c82bf05bd))) (q (q (w 0x16633186a30012 0x2002071c40301c5 0x2cda066c03d019a 0x142012c025009a) (w 0x2b4028404d8a2e 0x103c52240518062 0x2e9459c8cb2815b 0x81467283290cd6)) (q (w 0x32cc615873e81df 0x166414782e6820b 0x23dc01780ab01da 0x3b4078412181da) (w 0x49e14788f08247 0x10ca090c1230241 0x48c09381210616 0x132090c0ed0b32)))) (q (q (q (w 0x38457b80a30142 0xef435f88e7013e 0x47a026c12101da 0x223405a810500ea) (w 0xef4473804f0112 0x23e448b806b01da 0x237c46986630cd6 0x1b3c035804d0052)) (q (w 0x3b4013897b0242 0x31b41de809c809b 0x13602680ed157e 0x19ec25c80771741) (w 0x1ac1de804f01ce 0x237c469866301da 0x3b4013804d0052 0x25ec09086cf0b96))) (q (q (w 0x169458b402980d6 0x1b3c46f828d12be 0x12ec086404d92f6 0x10c61c804d0a8a) (w 0x484076806b0052 0x14fc07681248053 0x1e3c0478356809b 0x1cbc3c28777191e)) (q (w 0x294c58040898b96 0x1d438d883d0fe6 0x1345d7808900c6 0x14ac4d080431872) (w 0x1ac4bd80290a7e 0xa609086cf01da 0x12ec049809b0101 0x32cc57c404d81da))))))) (q (q (q (q (q (q (w 0x3b404d408180ea 0x1d404c40898052 0x1d4082408f86ba 0x234c331891700c2) (w 0x2bfc3c74093962e 0x23c049878b0f12 0x17a047c6cf175e 0xa9c0b68111087a)) (q (w 0x84047405f81da 0x224021865300be 0x3b40358029009a 0x9a408a40218242) (w 0x1692014c0cd11be 0x1403a87850eaa 0x2ca026c06b01da 0x14035804d00ea))) (q (q (w 0x25ec0148b1701da 0x12014c0ed00d6 0xa2026c0ed00ba 0x3b401d801d0136) (w 0x2bfa044c1210042 0x1e0c1ae878f0166 0x2ebc026878b0f12 0x74014805f0112)) (q (w 0x1ac09080210076 0x23453181008043 0x1cfc041883f05e6 0x338c30d860f0f3a) (w 0x199c034806f00ea 0xa658b88d30cc6 0x17439f82710f9d 0x1ac452802900bf)))) (q (q (q (w 0x3b455f8c4b0042 0x2b5a014c03b12f6 0x1fc06984a909f6 0x3b425d854500d6) (w 0x20f404288d280df 0xb402e88390f9e 0x1fe0768c4b00d6 0xc0458461061d)) (q (w 0xa9c0b6804708f2 0x21607684bb0296 0x1b3c042801900fd 0x2afc329802900de) (w 0x1cfc04087ce8033 0x8c3c2402980ea 0x19ac47c80290f02 0x1ac00c8baf11a6))) (q (q (w 0xa6076802712f6 0x1be39782710eed 0xa4016807f80be 0x1b1c4cd83348053) (w 0xb7c15f85d10d72 0x7fc36186f10cc6 0x94c408800f122e 0x32cc41b883f017a)) (q (w 0x1e74419873f0f9e 0x1ac076805d106a 0x245c02c40818a96 0x16da042c91d04a6) (w 0xef41118077096e 0x3b402c8917049e 0x67c3c887870ee6 0x1b407b405980d6))))) (q (q (q (q (w 0xb8c33588f90012 0x21405c80c100b2 0x1ddc3c48791033e 0x1e1c39787810f0a) (w 0x1fc03580810ee6 0x645d7897b0052 0x2882004c06b0042 0x3c05b86af0bae)) (q (w 0x1f3c6598837107e 0x3b403a88330e7e 0x67c042402980d6 0x1e143bb87890f22) (w 0x1dcc3c3872f0f02 0x194c03f806b0052 0x25ec5d780090086 0x2600c802100d6))) (q (q (w 0xe9416f820712fd 0x73448b871b0cc6 0x17e4408825300c6 0x17439f87cf1966) (w 0x24016806b0042 0x81c3a840298032 0x1c2c33183a51476 0x81410189170f16)) (q (w 0x1e44035891d04a6 0x2d401a865280b3 0x1ddc3c4819f00b2 0x8407680290e5e) (w 0x64004802d00d6 0x1bc016805f0053 0xfa014c02d0052 0xd639c880500e2)))) (q (q (q (w 0x196454080e307e5 0x33ac0cf831d04a6 0x37436780b1006a 0xe40b6837b0ca6) (w 0x52c00380db054e 0x1ac00c80090052 0x234c062866a800f 0x1e2a004c0ed00d6)) (q (w 0x1400480198076 0x62004c78501da 0x3b4002840f0b4a 0x243c1401980d6) (w 0x263c2872f0032 0x2400cc2690065 0x3b44bd802d009a 0x26003801d00d6))) (q (q (w 0xa6003804d0ef5 0x74435984270195 0x3b408d806b00ce 0x4bc05482148067) (w 0x1f40cd84650bba 0x12dc288858909a2 0x104c1d680af01f6 0x1ac1f983f50812)) (q (w 0x186433188831252 0x1418e86650e02 0x14c268403581da 0x2d405d80c30332) (w 0xad40838751006a 0xc407f810b0232 0x1ec02086b30026 0x234c33188830ee6)))))) (q (q (q (q (q (w 0x44c035803b0f16 0x1e0c0768005063a 0x1cbc08d81130066 0x64076801d0f12) (w 0x740358029009a 0x3b400380090042 0x17543368ade8027 0x139c2da88e10de2)) (q (w 0x1e2c059835d040a 0x2c40148ceb009a 0x36c153816d01ba 0x2401d80130296) (w 0x84003811b003a 0x1e3a003c0ed00d6 0x14ac3bb878500ae 0x4e04881348013))) (q (q (w 0x146200ccba100d5 0x12400d80f50a0a 0x1b9c63e8c2e8043 0x9a46b4402980ee) (w 0x6401085890052 0x19f425c80130312 0x1ac00f83bd01d2 0xec01380910b96)) (q (w 0x6c2a28049005e 0x1ac030800701da 0x122009c007007a 0x4c07680070136) (w 0x1afc28880a28027 0x3ac446809718da 0x3b41de8007007a 0x7e2518ce28037)))) (q (q (q (w 0x3b405e800f0d5e 0x12dc072402180d6 0x336c13485b900ee 0x3f43c280230d46) (w 0x9c00c803d0f02 0x1204035801d0076 0x1ec00d8423010e 0x8e07683bd000e)) (q (w 0x119401180211309 0x6c2018423010e 0x1ac00e83bd0032 0xf403080ed00f6) (w 0x20f200dc00700d6 0x1b0c26684e700ba 0x67c07680bd001e 0x5425b898500d6))) (q (q (w 0xf41de809f0032 0x9c035801d0026 0x6c07680070076 0x1e3c4b287848043) (w 0x8439787810f12 0x3b401d8027003a 0xf4076804f0036 0x2b546c7401b800e)) (q (w 0x1abc50a8a210e36 0x20dc4198083001e 0x3b4035805d1072 0x2614003803d0086) (w 0x2a7c056402180d6 0x8e3978c8f0f0a 0xec011802100c1 0x194c021801300d6))))) (q (q (q (q (w 0x74003803d0036 0x2ecc0c381088027 0x4e003801300d6 0x52c012810902c1) (w 0x2272003c0070026 0x4e07680ab0a66 0xef402a809f1921 0x3b4003806b0dc6)) (q (w 0xa4444289a48037 0x33c4c68c8f0f16 0x8e0638d6e8043 0x8143b0892b107d) (w 0x6e2012c8a500ea 0x1e7441f897f042a 0x9ac2e084e500ea 0x1014011826904de))) (q (q (w 0x229401282050816 0x2a7c23788fc804f 0x9c3c887510522 0x9e0358ce3162e) (w 0x34401080530f01 0x3b403580cf0192 0x62c012833c8043 0x2a941aa80bf020e)) (q (w 0x8467180270806 0x6c021800700d6 0x1ac030801d0026 0xe2464186208043) (w 0x45c07740018002 0x1b742aa85d30baa 0x1e7441f800f00d2 0x13940008837106a)))) (q (q (q (w 0x9a4137826b0b82 0x1ac01682050046 0x74021801301da 0x1b0444180448003) (w 0x17041178bce804b 0x149c25c84e50d6e 0x1e0418c80251a86 0x1e1c3bd87910f12)) (q (w 0x1ac0768ce30002 0x74009801b0086 0x1e0401280f88003 0x263406480d10f0a) (w 0x1ac0768001019e 0x600d8043003a 0x472001c4810005 0x840018aa50002))) (q (q (w 0x60358061000e 0x44c02080d70021 0x3b4003805b0e4e 0x4c01d80008027) (w 0x1ac4468c908003 0x4e07683bd013e 0x269436088f9003d 0x12dc06c8065062e)) (q (w 0x25423280150022 0x227c2178355010e 0x27c00c80130806 0x1c07683bd01aa) (w 0x4600e806b0002 0xb410280df0045 0x4e021806b19c6 0x47400980170f09)))))))) (q (q (q (q (w 0x7407680110086 0x4603580610002 0xfcc61385d118c9 0xad434e86f10b66) (w 0x2dc007840d03fa 0x32cc41b883d0046 0x1ac452805d09de 0x268402180cf01da)) (q (w 0x337400e80010022 0x72c13f400f80d6 0x242068791178e 0x1dec09987850f1e) (w 0x2684021853f001e 0x1ac03080010022 0x201c32e8c188013 0x198c35182df1002))) (q (q (w 0x1ee41de8064801f 0xad40078883009a 0x66402380f101fe 0x35c13480c3021e) (w 0xec005802b022a 0x2400281130082 0x1c076801d0002 0x1ac05380068003)) (q (w 0x338c03540018002 0x16000802d02be 0xeb447f86ed00f1 0x2612a891f0cae) (w 0x67c004822300a1 0x323c023806b0f12 0x3ca004c0ed1896 0x350c31f86c30c12)))) (q (q (w 0x24064800d014a 0xdc102806d00e6 0x67c3bd877301b6 0x1ac01c8c4b0f12) (w 0x40c0768001054e 0x446c82a7071e 0x462002c0050f0a 0x2962004c0ed0062)) (q (w 0x291c17d8c051762 0x1ac02380030096 0x1c00480050296 0x60768001054e) (w 0x1c00081810211 0x1ac5c9806b1766 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h79 h86 h90 h95 h103 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575691 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4070,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1189,(R Z2222 u123 123),Z3328⟩,⟨(R Z401 u71 71),Z1412,(R u109 Z2364 109),Z3665⟩,⟨Z615,(R u98 (R u65 Z1694 65) 98),(R (R Z2697 u84 84) u114 114),Z3874⟩,⟨Z820,Z2011,(R (R Z2960 u123 123) u125 125),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1228,Z2250,Z3464⟩,⟨(R u65 Z449 65),(R Z1468 u31 31),(R (R Z2456 u47 47) u64 64),Z3756⟩,⟨(R u109 Z664 109),Z1765,(R (R u117 Z2752 117) u125 125),Z3910⟩,⟨Z938,Z2055,(R (R Z3013 u90 90) u114 114),Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4115,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u18 Z1293 18),Z2271,Z3536⟩,⟨Z520,Z1516,(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨Z721,(R u98 Z1828 98),(R u127 Z2837 127),Z3929⟩,⟨(R (R Z1048 u22 22) u53 53),Z2106,(R (R Z3122 u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4151,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1390 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3613⟩,⟨(R Z559 u79 79),(R (R Z1630 u31 31) u64 64),(R Z2645 u123 123),Z3848⟩,⟨Z788,(R u34 Z1916 34),(R Z2907 u128 128),(R Z3949 u103 103)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2157 98),Z3222,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1199,Z2227,Z3339⟩,⟨Z405,Z1427,Z2369,Z3683⟩,⟨Z619,(R u98 Z1730 98),(R u117 Z2730 117),Z3896⟩,⟨(R Z825 u79 79),Z2019,Z2965,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,Z2255,Z3489⟩,⟨Z471,Z1490,(R Z2461 u64 64),Z3761⟩,⟨Z681,Z1782,(R (R Z2778 u22 22) u53 53),Z3916⟩,⟨Z963,(R Z2059 u103 103),Z3071,Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4121,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1306 18),(R u109 Z2304 109),Z3543⟩,⟨Z528,(R u86 Z1534 86),Z2604,Z3813⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1838 98),(R u127 Z2850 127),Z3936⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u34 Z2119 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4035⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4157,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1394,Z2342,Z3617⟩,⟨Z571,(R Z1653 u95 95),Z2653,Z3860⟩,⟨Z792,(R u98 Z1932 98),Z2912,Z3955⟩,⟨(R u86 Z1126 86),(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4080 u103 103),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u86 Z1211 86),Z2231,Z3437⟩,⟨(R u1 Z421 1),(R (R Z1442 u84 84) u90 90),Z2375,Z3703⟩,⟨Z632,(R u98 Z1736 98),(R u117 Z2738 117),Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,Z2977,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4103 u103 103),Z141,Z141⟩,Z1274,Z2259,Z3498⟩,⟨Z498,(R Z1498 u125 125),(R Z2485 u128 128),Z3765⟩,⟨Z695,Z1799,(R u117 Z2787 117),Z3920⟩,⟨(R (R Z967 u81 81) u84 84),Z2080,(R (R Z3093 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4137,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1364 u31 31) u59 59),(R u109 Z2311 109),Z3566⟩,⟨Z532,(R u86 Z1541 86),(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨Z780,Z1852,Z2878,(R Z3940 u79 79)⟩,⟨(R u117 Z1065 117),(R u34 Z2132 34),(R u61 Z3184 61),Z4039⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4165,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1400,(R Z2354 u45 45),Z3632⟩,⟨Z603,(R (R Z1657 u95 95) u128 128),Z2670,Z3864⟩,⟨Z796,(R u98 Z1942 98),Z2922,Z3960⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2193 u47 47) u59 59),(R u127 Z3260 127),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1218,Z2236,Z3452⟩,⟨(R u65 Z440 65),(R u61 Z1454 61),(R u127 (R u109 Z2420 109) 127),Z3721⟩,⟨Z652,Z1751,(R (R u117 Z2747 117) u125 125),Z3905⟩,⟨Z917,Z2051,Z2992,Z3987⟩⟩,⟨⟨⟨Z185,(R Z4110 u103 103),Z185,Z185⟩,(R (R Z1283 u81 81) u90 90),Z2266,Z3506⟩,⟨Z515,Z1503,(R Z2513 u53 53),Z3774⟩,⟨Z713,(R u34 Z1813 34),(R u86 Z2794 86),Z3925⟩,⟨(R u18 Z983 18),Z2094,Z3113,Z4025⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4141,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1370,(R u109 Z2320 109),Z3578⟩,⟨Z547,Z1617,Z2633,Z3830⟩,⟨Z784,(R u117 (R u109 Z1898 109) 117),(R (R Z2884 u55 55) u64 64),Z3945⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2145 98),Z3194,Z4046⟩⟩,⟨⟨Z353,Z1406,(R u109 Z2359 109),Z3641⟩,⟨Z610,(R u34 (R u1 Z1668 1) 34),Z2679,Z3870⟩,⟨Z816,(R u98 Z1949 98),Z2946,(R Z3965 u79 79)⟩,⟨(R (R Z1180 u71 71) u95 95),(R Z2217 u123 123),Z3321,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4071,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,Z2223,Z3333⟩,⟨(R Z402 u71 71),Z1413,(R u109 Z2365 109),Z3668⟩,⟨Z616,(R u98 (R u65 Z1695 65) 98),(R (R Z2699 u84 84) u114 114),Z3875⟩,⟨Z821,Z2013,(R (R Z2961 u123 123) u125 125),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2252,Z3465⟩,⟨(R u65 Z450 65),Z1478,(R (R Z2458 u47 47) u64 64),Z3758⟩,⟨(R Z665 u79 79),Z1770,Z2753,Z3912⟩,⟨Z960,Z2056,(R (R Z3015 u90 90) u114 114),Z4009⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4116,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1297 18),Z2273,Z3539⟩,⟨Z522,(R u86 Z1528 86),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨Z722,(R u98 Z1829 98),(R u127 Z2841 127),Z3931⟩,⟨(R u86 Z1051 86),(R u109 Z2109 109),(R u63 (R u61 Z3125 61) 63),Z4032⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4154,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1391 u123 123),(R (R u109 Z2328 109) u125 125),Z3614⟩,⟨(R Z560 u79 79),(R (R Z1631 u31 31) u64 64),(R Z2646 u123 123),Z3849⟩,⟨Z789,(R u34 Z1917 34),(R Z2909 u128 128),Z3950⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2158 98),Z3223,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4077,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1200,Z2228,Z3375⟩,⟨Z406,Z1430,Z2370,Z3684⟩,⟨Z620,(R u98 Z1731 98),(R u117 Z2732 117),(R Z3897 u79 79)⟩,⟨(R Z826 u79 79),Z2020,Z2966,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,Z2256,Z3491⟩,⟨Z472,(R (R Z1495 u95 95) u125 125),Z2476,Z3762⟩,⟨Z690,Z1792,(R u117 Z2781 117),Z3917⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2060 u103 103),Z3086,Z4017⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1311,(R u109 Z2306 109),Z3559⟩,⟨Z529,(R u86 Z1535 86),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z777,(R u98 Z1839 98),Z2859,Z3937⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u34 Z2122 34),Z3177,Z4036⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4162,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1395,Z2343,Z3618⟩,⟨Z588,(R (R Z1654 u95 95) u128 128),Z2654,Z3861⟩,⟨Z793,(R u98 Z1936 98),(R u61 Z2917 61),Z3957⟩,⟨Z1129,Z2170,(R (R Z3227 u125 125) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R u86 Z1212 86),Z2232,Z3439⟩,⟨(R u1 Z423 1),(R (R Z1444 u84 84) u90 90),Z2381,Z3706⟩,⟨(R Z643 u45 45),(R u98 Z1739 98),(R u117 Z2739 117),Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z2978,Z3981⟩⟩,⟨⟨⟨Z172,(R Z4105 u103 103),Z172,Z172⟩,Z1277,Z2261,Z3500⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1499 u95 95) u125 125),(R Z2486 u128 128),Z3769⟩,⟨Z698,(R u34 Z1800 34),(R u117 (R u86 Z2788 86) 117),Z3922⟩,⟨(R u18 Z974 18),(R Z2089 u45 45),(R (R Z3094 u59 59) u64 64),Z4021⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4138,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,(R (R Z1366 u31 31) u59 59),(R u109 Z2313 109),Z3572⟩,⟨Z541,Z1542,Z2621,Z3827⟩,⟨Z781,(R (R Z1877 u45 45) u53 53),(R (R Z2880 u55 55) u64 64),Z3941⟩,⟨(R u117 Z1069 117),(R u34 Z2134 34),(R u61 Z3185 61),Z4041⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4166,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1401,(R u109 Z2356 109),Z3635⟩,⟨Z605,Z1659,Z2671,Z3866⟩,⟨Z797,(R u98 Z1943 98),(R u61 Z2929 61),(R Z3961 u79 79)⟩,⟨(R Z1177 u95 95),(R (R Z2195 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4089,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u86 Z1222 86),Z2240,Z3460⟩,⟨(R u65 Z443 65),(R u61 Z1457 61),Z2435,Z3722⟩,⟨(R u109 Z653 109),Z1752,(R (R u117 Z2748 117) u125 125),(R Z3906 u103 103)⟩,⟨Z924,Z2052,Z2994,Z3990⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4111 u103 103),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z1285 u81 81) u90 90),Z2267,Z3517⟩,⟨Z516,Z1504,(R u117 Z2525 117),Z3784⟩,⟨Z715,Z1824,(R u86 Z2795 86),Z3926⟩,⟨(R u18 Z985 18),(R u109 Z2096 109),(R (R Z3118 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨Z288,Z4145,Z288,Z288⟩,Z1381,(R (R u109 Z2323 109) u125 125),Z3579⟩,⟨Z548,Z1623,Z2636,Z3831⟩,⟨Z785,Z1905,Z2897,Z3946⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2148 98),Z3196,Z4047⟩⟩,⟨⟨Z369,Z1407,(R u109 Z2361 109),Z3642⟩,⟨Z612,(R u34 (R u1 Z1669 1) 34),Z2681,Z3871⟩,⟨Z817,Z1955,Z2947,(R Z3966 u79 79)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2218,Z3323,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,Z2224,Z3335⟩,⟨(R Z403 u71 71),Z1415,Z2367,Z3670⟩,⟨Z617,(R u34 Z1723 34),(R u117 Z2727 117),Z3881⟩,⟨Z822,Z2014,(R Z2963 u125 125),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,Z2253,Z3467⟩,⟨(R u65 Z452 65),Z1479,(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨Z671,Z1780,Z2767,Z3914⟩,⟨Z961,Z2057,(R (R Z3016 u90 90) u114 114),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4118,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1303 18),Z2275,Z3540⟩,⟨Z524,Z1529,(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z723,(R u98 Z1836 98),(R u127 (R u117 Z2843 117) 127),Z3932⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2114,(R u63 (R u61 Z3128 61) 63),Z4033⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4155,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3615⟩,⟨(R Z561 u79 79),Z1646,Z2647,Z3854⟩,⟨Z790,(R u34 Z1918 34),(R Z2910 u128 128),Z3952⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1202,Z2229,Z3388⟩,⟨(R u1 Z411 1),Z1439,Z2371,Z3686⟩,⟨Z621,(R u98 Z1732 98),(R u117 Z2733 117),Z3898⟩,⟨(R Z827 u79 79),Z2021,Z2968,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1260,Z2257,Z3495⟩,⟨Z478,(R (R Z1496 u95 95) u125 125),(R Z2482 u128 128),Z3763⟩,⟨Z692,(R Z1794 u103 103),(R u117 Z2782 117),Z3918⟩,⟨(R (R Z965 u81 81) u84 84),Z2064,Z3091,Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1341,(R u109 Z2307 109),Z3560⟩,⟨Z530,Z1536,(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨Z778,(R u98 Z1840 98),Z2871,Z3938⟩,⟨Z1063,(R u34 Z2125 34),(R u61 Z3182 61),Z4037⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1398,Z2344,Z3619⟩,⟨Z590,(R (R Z1655 u95 95) u128 128),Z2656,Z3862⟩,⟨Z794,(R u98 Z1937 98),(R u61 Z2918 61),Z3958⟩,⟨(R u7 Z1135 7),Z2179,(R Z3228 u125 125),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1216,Z2233,Z3445⟩,⟨(R u1 Z424 1),(R (R Z1446 u84 84) u90 90),(R u127 (R u109 Z2411 109) 127),Z3716⟩,⟨Z650,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u117 Z2742 117),Z3903⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,Z2989,Z3983⟩⟩,⟨⟨⟨Z174,(R Z4106 u103 103),Z174,Z174⟩,Z1280,Z2262,Z3501⟩,⟨Z512,Z1500,(R Z2487 u128 128),Z3771⟩,⟨Z701,(R u34 Z1802 34),(R u117 (R u86 Z2789 86) 117),Z3923⟩,⟨(R u18 Z981 18),(R u109 Z2091 109),(R (R Z3096 u59 59) u64 64),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4139,(R u86 Z276 86),(R u86 Z276 86)⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2315 109),Z3575⟩,⟨Z542,(R u86 Z1546 86),Z2623,Z3828⟩,⟨Z782,(R u117 (R u109 Z1886 109) 117),(R (R Z2881 u55 55) u64 64),Z3943⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u34 Z2135 34),(R u61 Z3186 61),Z4042⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4167,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1403,(R u109 Z2357 109),Z3637⟩,⟨Z607,(R u34 (R u1 Z1663 1) 34),Z2673,Z3868⟩,⟨Z814,(R u98 Z1944 98),(R u61 Z2931 61),(R Z3963 u79 79)⟩,⟨(R Z1178 u71 71),(R (R Z2196 u47 47) u59 59),Z3317,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u86 Z1223 86),Z2241,Z3462⟩,⟨(R u65 Z446 65),(R u61 Z1465 61),Z2446,Z3724⟩,⟨(R u109 Z654 109),Z1763,(R (R u117 Z2750 117) u125 125),Z3907⟩,⟨Z934,Z2053,Z2997,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4112 u103 103),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R (R Z1286 u81 81) u90 90),Z2268,Z3521⟩,⟨Z518,Z1512,(R (R Z2538 u81 81) u114 114),Z3787⟩,⟨Z718,(R u98 Z1826 98),(R u86 Z2799 86),Z3927⟩,⟨Z1023,(R u109 Z2102 109),(R (R Z3119 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4147,(R u86 Z293 86),(R u86 Z293 86)⟩,(R Z1388 u95 95),(R (R u109 Z2325 109) u125 125),Z3582⟩,⟨Z554,(R (R Z1628 u31 31) u64 64),(R Z2641 u123 123),Z3832⟩,⟨Z786,(R u34 Z1910 34),Z2904,Z3947⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2151 98),(R Z3203 u64 64),Z4048⟩⟩,⟨⟨Z395,Z1410,(R u109 Z2362 109),Z3656⟩,⟨Z613,(R u98 (R u65 Z1689 65) 98),Z2690,Z3872⟩,⟨Z818,(R u7 Z1965 7),Z2948,(R Z3967 u79 79)⟩,⟨Z1182,(R Z2219 u123 123),Z3325,(R Z4067 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,Z2226,Z3337⟩,⟨(R Z404 u71 71),Z1426,Z2368,Z3680⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R u117 Z2729 117),Z3895⟩,⟨Z823,Z2016,(R (R Z2964 u123 123) u125 125),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4098,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1238,Z2254,Z3488⟩,⟨Z455,Z1481,(R (R Z2460 u47 47) u64 64),Z3760⟩,⟨Z677,Z1781,(R (R Z2776 u22 22) u53 53),Z3915⟩,⟨Z962,(R Z2058 u103 103),(R (R Z3017 u90 90) u114 114),Z4013⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4120,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1305 18),(R u109 Z2303 109),Z3542⟩,⟨Z525,Z1530,Z2594,Z3800⟩,⟨(R u7 Z735 7),(R u98 Z1837 98),(R u127 (R u117 Z2847 117) 127),Z3934⟩,⟨(R u86 Z1057 86),Z2117,(R u63 (R u61 Z3137 61) 63),Z4034⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4156,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3616⟩,⟨Z565,Z1649,Z2652,Z3858⟩,⟨Z791,(R u34 Z1922 34),(R Z2911 u128 128),Z3953⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128),(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4079 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u86 Z1210 86),Z2230,Z3434⟩,⟨(R u1 Z414 1),(R (R Z1441 u84 84) u90 90),Z2374,Z3688⟩,⟨Z630,(R u98 Z1735 98),(R u117 Z2736 117),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z2969,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4102,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1273,Z2258,Z3496⟩,⟨Z486,(R (R Z1497 u95 95) u125 125),(R Z2484 u128 128),Z3764⟩,⟨Z694,(R Z1795 u103 103),(R u117 (R u86 Z2783 86) 117),(R Z3919 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),Z2068,(R (R Z3092 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4135,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1363 u31 31) u59 59),(R u109 Z2309 109),Z3561⟩,⟨Z531,(R u86 Z1540 86),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z779,(R u98 Z1841 98),Z2875,Z3939⟩,⟨(R u117 Z1064 117),(R u34 Z2128 34),(R u61 Z3183 61),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4164,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1399,Z2345,Z3620⟩,⟨Z597,(R (R Z1656 u95 95) u128 128),Z2665,Z3863⟩,⟨Z795,(R u98 Z1938 98),(R u61 Z2919 61),Z3959⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),(R Z3229 u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1217,Z2235,Z3449⟩,⟨(R u65 Z437 65),Z1447,(R u127 Z2414 127),Z3719⟩,⟨(R u109 Z651 109),Z1746,(R u117 Z2745 117),Z3904⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2031,Z2990,Z3985⟩⟩,⟨⟨⟨Z176,(R Z4108 u103 103),Z176,Z176⟩,(R (R Z1282 u81 81) u90 90),Z2265,Z3505⟩,⟨Z513,Z1501,Z2488,Z3773⟩,⟨Z705,(R u34 Z1812 34),Z2793,Z3924⟩,⟨(R u18 Z982 18),Z2093,Z3112,Z4023⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4140,(R u86 Z283 86),(R u86 Z283 86)⟩,Z1369,(R u109 Z2317 109),Z3577⟩,⟨Z546,Z1606,Z2624,Z3829⟩,⟨Z783,(R u117 Z1888 117),(R (R Z2883 u55 55) u64 64),Z3944⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u34 Z2137 34),(R u61 Z3187 61),Z4044⟩⟩,⟨⟨(R u7 Z321 7),Z1404,(R u109 Z2358 109),Z3639⟩,⟨Z608,(R u34 (R u1 Z1666 1) 34),Z2678,Z3869⟩,⟨Z815,(R u98 Z1948 98),(R Z2936 u59 59),(R Z3964 u79 79)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2198,Z3318,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u86 Z1224 86),Z2242,Z3463⟩,⟨(R u65 Z447 65),(R u61 Z1466 61),Z2448,Z3745⟩,⟨(R u109 Z663 109),Z1764,(R (R u117 Z2751 117) u125 125),Z3909⟩,⟨Z935,Z2054,Z3003,Z3995⟩⟩,⟨⟨⟨Z194,(R Z4113 u103 103),Z194,Z194⟩,(R u18 Z1290 18),Z2269,Z3524⟩,⟨Z519,Z1513,(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z720,(R u98 Z1827 98),(R u127 (R u117 Z2834 117) 127),(R Z3928 u103 103)⟩,⟨(R (R Z1046 u22 22) u53 53),(R u109 Z2103 109),(R (R Z3120 u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4149,(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R Z1389 u95 95) u123 123),(R (R u109 Z2326 109) u125 125),Z3589⟩,⟨Z558,(R (R Z1629 u31 31) u64 64),(R Z2642 u123 123),Z3833⟩,⟨Z787,(R u34 Z1911 34),(R Z2906 u128 128),Z3948⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2154 98),Z3220,Z4049⟩⟩,⟨⟨(R Z400 u71 71),Z1411,(R u109 Z2363 109),Z3661⟩,⟨Z614,(R u98 (R u65 Z1692 65) 98),(R (R Z2696 u84 84) u114 114),Z3873⟩,⟨Z819,(R (R Z1979 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),(R Z3968 u79 79)⟩,⟨Z1187,(R Z2221 u123 123),Z3327,Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
