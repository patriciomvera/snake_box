import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2209577 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3825541145) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 188435) (lf 50033081278475) (lf 68727597867061) (lf 14362001475)) (node (lf 88521223381137) (lf 63228026216531) (lf 3473695) (lf 88521223381137)) (node (lf 15906218155) (lf 1135030266031145164) (lf 3514795) (lf 15906218155))) (node (node (lf 10134610055) (lf 1548349) (lf 68726792233005) (lf 10469810204)) (node (lf 5838675991) (lf 7315529805) (lf 13872528070710125199448) (lf 138552290541646)) (node (lf 1400995) (lf 7852433491) (lf 3522863) (lf 1400995)) (node (lf 62125695688745) (lf 12987084341976450662480) (lf 3178861) (lf 62125695688745))) (node (node (lf 13624254603) (lf 1450145) (lf 62129454063665) (lf 15033172003)) (node (lf 6789122479188201341064) (lf 114363102478534) (lf 16980549869) (lf 136354072559706)) (node (lf 88859811084653856798556166) (lf 14430027926) (lf 3440955) (lf 88859811084653856798556166)) (node (lf 7718002739) (lf 860261) (lf 3219847) (lf 7718002739))) (node (node (lf 43433863553039) (lf 98531217785703672605851654) (lf 1666395641519685682) (lf 14630469678)) (node (lf 103914386137229) (lf 132505178595533) (lf 3227907) (lf 131956831289446)) (node (lf 1400875) (lf 15101288661) (lf 3359055) (lf 1400875)) (node (lf 12148170901) (lf 62129454243913) (lf 9664151568) (lf 12148170901)))) (node (node (node (lf 1204363) (lf 12416622745) (lf 130307900334283) (lf 131951596797976)) (node (lf 12013707411) (lf 120410416455883) (lf 136905641320629) (lf 16107044931)) (node (lf 123705863938193) (lf 102158438020455122562727954) (lf 3195173) (lf 123705863938193)) (node (lf 15906218125) (lf 1135030265628426396) (lf 3342691) (lf 15906218125))) (node (node (lf 13356032135) (lf 11658900734476825231388) (lf 132507057873069) (lf 133051376877596)) (node (lf 712727) (lf 1712333) (lf 136905641238713) (lf 126458199326806)) (node (lf 10773348927599370633250) (lf 14295916693) (lf 3162419) (lf 10773348927599370633250)) (node (lf 16174686381) (lf 15101206689) (lf 3375473) (lf 16174686381))) (node (node (lf 909820592747806859) (lf 614467) (lf 13577380161131920359472) (lf 15704342563)) (node (lf 828750302635278472) (lf 113813011087502) (lf 139104597409980) (lf 128657893703776)) (node (lf 3288670247) (lf 66526963769431) (lf 3309885) (lf 3288670247)) (node (lf 98968060313746) (lf 57731273482279) (lf 3539325) (lf 98968060313746))) (node (node (lf 5301985295) (lf 127007486173319) (lf 134706483585203) (lf 13825065018)) (node (lf 270359) (lf 132505178595473) (lf 3449251) (lf 136355146301546)) (node (lf 32438747488267) (lf 16980336853) (lf 3539279) (lf 32438747488267)) (node (lf 16443187381) (lf 108807456308923179341512744) (lf 119856431841296) (lf 16443187381)))) (node (node (node (lf 1105927) (lf 16711622809) (lf 129758144315562) (lf 10940022812)) (node (lf 14161436819) (lf 129206375243915) (lf 139104933028053) (lf 119860592590926)) (node (lf 15100813465) (lf 133605361361107) (lf 3211559) (lf 15100813465)) (node (lf 1360113478899417126) (lf 6376087639) (lf 3457383) (lf 1360113478899417126))) (node (node (lf 92368641532038) (lf 16980091053) (lf 132507057627309) (lf 475171)) (node (lf 117657878806662) (lf 15906480269) (lf 16712007864) (lf 136353804124246)) (node (lf 1417385) (lf 48934106587207) (lf 3473719) (lf 1417385)) (node (lf 132503030800529) (lf 106993846205060452603936802) (lf 3391859) (lf 132503030800529))) (node (node (lf 112709673787531) (lf 1745101) (lf 132506990739664) (lf 16241680498)) (node (lf 6107389981) (lf 53331750412361) (lf 8658067569) (lf 138553498501216)) (node (lf 7046897705) (lf 66526426865689) (lf 3227973) (lf 7046897705)) (node (lf 3825639475) (lf 1612345298024710182) (lf 3441023) (lf 3825639475))) (node (node (lf 113259362508938) (lf 126458200121478) (lf 133605831098546) (lf 827450)) (node (lf 1318945) (lf 132506252353681) (lf 3383707) (lf 138555109113976)) (node (lf 90068884532266470469812234) (lf 16980336797) (lf 3490135) (lf 90068884532266470469812234)) (node (lf 3825524759) (lf 132506789404841) (lf 128652524994576) (lf 3825524759)))) (node (node (node (lf 79187223900077411688054791) (lf 4094124083) (lf 68726792478797) (lf 113260167282716)) (node (lf 117108525703317) (lf 981897982156300426) (lf 1135043461982617780) (lf 128656685744206)) (node (lf 352291) (lf 981902380739747986) (lf 3408175) (lf 352291)) (node (lf 1450033) (lf 778327) (lf 3342697) (lf 1450033))) (node (node (lf 352267) (lf 1548465) (lf 1135039063399170220) (lf 13825761358)) (node (lf 84122774184073) (lf 12322848423588720590862) (lf 1711438235534524524) (lf 126458467762266)) (node (lf 1368103) (lf 118211661586583) (lf 3211577) (lf 1368103)) (node (lf 3959857203) (lf 128658297348258) (lf 3252619) (lf 3959857203))) (node (node (lf 112710479126669) (lf 56630687948871) (lf 1085497268139327664) (lf 16912769148)) (node (lf 745483) (lf 62128917192781) (lf 8657969249) (lf 16241279077)) (node (lf 15637815465) (lf 1794139) (lf 3211591) (lf 15637815465)) (node (lf 7852204085) (lf 127558852591782) (lf 83572547584016) (lf 7852204085))) (node (node (lf 6493974569610265067656) (lf 1663051) (lf 66528306159669) (lf 16241279034)) (node (lf 2214797329) (lf 50033618231379) (lf 3244315) (lf 2214797329)) (node (lf 7315267629) (lf 15101173917) (lf 3375457) (lf 7315267629)) (node (lf 170427658059798) (lf 136355080093864) (lf 85772107743256) (lf 170427658059798))))) (node (node (node (node (lf 1138823) (lf 8120639529) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 417811) (lf 58829174300683) (lf 112434528969722038816768052) (lf 14630469699)) (node (lf 10805813401) (lf 50033618214931) (lf 3490079) (lf 10805813401)) (node (lf 12685025453) (lf 1135030266031145116) (lf 3539297) (lf 12685025453))) (node (node (lf 13355835527) (lf 68723570860085) (lf 110016824881924623227781164) (lf 126454307012636)) (node (lf 5838675991) (lf 14027432139) (lf 13872528070710125199416) (lf 119861129461846)) (node (lf 1466531) (lf 7852466261) (lf 3178801) (lf 1466531)) (node (lf 62125695688721) (lf 12987084341976450662432) (lf 3244397) (lf 62125695688721))) (node (node (lf 11476787339) (lf 12685090993) (lf 13577380161132188991568) (lf 15033720928)) (node (lf 720660063086346376) (lf 936862535504150670) (lf 139104664527037) (lf 138553095848026)) (node (lf 127004935774343) (lf 118211594469526) (lf 3473723) (lf 127004935774343)) (node (lf 7717937171) (lf 893029) (lf 3375485) (lf 7717937171))) (node (node (lf 3154239499) (lf 98531217821732469624815622) (lf 1666395090623021106) (lf 15033172014)) (node (lf 10537312397) (lf 114912858316945) (lf 3293443) (lf 136354877866086)) (node (lf 32438747504683) (lf 15101288653) (lf 3440975) (lf 32438747504683)) (node (lf 16443154611) (lf 62129454243881) (lf 9664225296) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 16711622837) (lf 129758144512202) (lf 136349643374616)) (node (lf 14161191059) (lf 129206509478091) (lf 139104664576213) (lf 16643981379)) (node (lf 15100813469) (lf 120410953392339) (lf 3227941) (lf 15100813469)) (node (lf 8707709976289488486540) (lf 6510338139) (lf 3359079) (lf 8707709976289488486540))) (node (node (lf 13745036271623) (lf 12685058205) (lf 139104127639757) (lf 136349911810076)) (node (lf 118207768879251) (lf 15906513101) (lf 16712106216) (lf 128657222615126)) (node (lf 1384611) (lf 2007253) (lf 3309875) (lf 1384611)) (node (lf 132503030833297) (lf 15101198496) (lf 3457393) (lf 132503030833297))) (node (node (lf 9887797121271134789642) (lf 680003) (lf 132507057856721) (lf 15704809578)) (node (lf 828750302635262088) (lf 1712209) (lf 1056863) (lf 131956428636256)) (node (lf 3825541159) (lf 53332287348761) (lf 3350935) (lf 3825541159)) (node (lf 133052988022946) (lf 1612345848116297798) (lf 3359103) (lf 133052988022946))) (node (node (lf 113809185431691) (lf 127008023044231) (lf 134156727894226) (lf 14362001466)) (node (lf 270351) (lf 132506252353741) (lf 3482023) (lf 138554169589866)) (node (lf 58827831894059) (lf 14698586269) (lf 3162451) (lf 58827831894059)) (node (lf 16443220149) (lf 108807751456828358694338600) (lf 123154966773776) (lf 16443220149)))) (node (node (node (lf 2617368583) (lf 136901614182553) (lf 129207784521898) (lf 10469359644)) (node (lf 86321931657363) (lf 129207314800843) (lf 139104933028021) (lf 123159127523406)) (node (lf 15100813457) (lf 133605361377491) (lf 3309863) (lf 15100813457)) (node (lf 1360113478899417102) (lf 6376087631) (lf 3539303) (lf 1360113478899417102))) (node (node (lf 92369178402950) (lf 16980091037) (lf 139104127393965) (lf 1335354)) (node (lf 1253401) (lf 1695823) (lf 2072701) (lf 138552827412566)) (node (lf 1482921) (lf 12617996333166656897046) (lf 3506487) (lf 1482921)) (node (lf 16174686353) (lf 106994141352965631956762658) (lf 3424627) (lf 16174686353))) (node (node (lf 95118293049483) (lf 1736908) (lf 132506990739632) (lf 16643981347)) (node (lf 483347) (lf 62128917192783) (lf 8658067553) (lf 15435874405)) (node (lf 11879653543) (lf 66526963769417) (lf 3260741) (lf 11879653543)) (node (lf 4094074931) (lf 128108608643271) (lf 3473791) (lf 4094074931))) (node (node (lf 113259362508934) (lf 7047028807) (lf 2007157) (lf 15435874362)) (node (lf 2214830105) (lf 1008921229322190992) (lf 3424519) (lf 2214830105)) (node (lf 94569476931722) (lf 16980386005) (lf 3391835) (lf 94569476931722)) (node (lf 170428060811302) (lf 136904835915945) (lf 131951059927056) (lf 170428060811302)))) (node (node (node (lf 9597689991) (lf 4094124075) (lf 68726792478765) (lf 117658213859356)) (node (lf 954862087519248530) (lf 1053962173263995018) (lf 2039929) (lf 131955220676686)) (node (lf 417827) (lf 1089990970819895442) (lf 3440943) (lf 417827)) (node (lf 26941189365777) (lf 778319) (lf 3391851) (lf 26941189365777))) (node (node (lf 614411) (lf 1548449) (lf 1974385) (lf 14362001443)) (node (lf 101715094462613) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 128657491050586)) (node (lf 3154452519) (lf 14430126278) (lf 3277113) (lf 3154452519)) (node (lf 7717953587) (lf 133056343859362) (lf 3375481) (lf 7717953587))) (node (node (lf 1171471) (lf 47834057990151) (lf 1990771) (lf 475182)) (node (lf 745531) (lf 62128917192777) (lf 3162371) (lf 16643981413)) (node (lf 12416524425) (lf 1558297154224275530) (lf 3342663) (lf 12416524425)) (node (lf 7852236853) (lf 127008761233574) (lf 85771570872336) (lf 7852236853))) (node (node (lf 7674638256168252850316) (lf 50033081294923) (lf 68727329415253) (lf 16643981370)) (node (lf 6509830169) (lf 63227757764691) (lf 3359007) (lf 6509830169)) (node (lf 7315365933) (lf 16980385949) (lf 3408225) (lf 7315365933)) (node (lf 1515577) (lf 136355549880488) (lf 10201022488) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 8120639513) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 679955) (lf 99740291179273090748661770) (lf 139104933028083) (lf 15435874371)) (node (lf 123705863938201) (lf 102157552558725185994768402) (lf 3522847) (lf 123705863938201)) (node (lf 15906250925) (lf 1135030266031079580) (lf 3162467) (lf 15906250925))) (node (node (lf 11208417415) (lf 68723570860077) (lf 139104396091627) (lf 128653330300956)) (node (lf 188435) (lf 1679563) (lf 13872528070710125068344) (lf 123159664394326)) (node (lf 1859747) (lf 1745107) (lf 3211569) (lf 1859747)) (node (lf 11216124826914660876304) (lf 12987084341976450596896) (lf 3342701) (lf 11216124826914660876304))) (node (node (lf 13624270987) (lf 103366442483872) (lf 13577380161132188991536) (lf 1335397)) (node (lf 828750302635278484) (lf 114363102478478) (lf 16980549821) (lf 15033213024)) (node (lf 92370185240710) (lf 53332287348821) (lf 3506491) (lf 92370185240710)) (node (lf 92487031319405306755432466) (lf 958565) (lf 3391869) (lf 92487031319405306755432466))) (node (node (lf 3154239495) (lf 127008023109831) (lf 134706483716307) (lf 16643981358)) (node (lf 12684861589) (lf 132506252353743) (lf 3326211) (lf 138553901154406)) (node (lf 58827026571307) (lf 16980386011) (lf 3457359) (lf 58827026571307)) (node (lf 12685090997) (lf 66528037642313) (lf 113259361976336) (lf 12685090997)))) (node (node (node (lf 1335443) (lf 12416524441) (lf 129758144512170) (lf 138548666662936)) (node (lf 12013723795) (lf 113813212455051) (lf 139104664576181) (lf 16912449603)) (node (lf 10805780625) (lf 133605092925651) (lf 3309861) (lf 10805780625)) (node (lf 26941189349415) (lf 6510338127) (lf 3408231) (lf 26941189349415))) (node (node (lf 84122371432583) (lf 16980091061) (lf 139104396091597) (lf 138548935098396)) (node (lf 118207768879239) (lf 1941709) (lf 136905574121656) (lf 131955757547606)) (node (lf 1417379) (lf 1745045) (lf 3408183) (lf 1417379)) (node (lf 11879653521) (lf 1859683) (lf 3482023) (lf 11879653521))) (node (node (lf 86321394720907) (lf 811075) (lf 132507057856689) (lf 16107044899)) (node (lf 483357) (lf 53331750412365) (lf 25636634718) (lf 133055940280416)) (node (lf 3825606697) (lf 66526426882073) (lf 3547567) (lf 3825606697)) (node (lf 1089970077883973778) (lf 1612345848116297766) (lf 3383707) (lf 1089970077883973778))) (node (node (lf 113809185431687) (lf 117661570228358) (lf 134156727894194) (lf 14630469690)) (node (lf 188431) (lf 123709085556881) (lf 3514795) (lf 136355548954736)) (node (lf 58827026554891) (lf 16980336845) (lf 3342675) (lf 58827026554891)) (node (lf 9002857885867424759956) (lf 108807751488355205353373736) (lf 9664503824) (lf 9002857885867424759956)))) (node (node (node (lf 4764852231) (lf 1116994424494424216) (lf 1941613) (lf 10469457948)) (node (lf 117108257235091) (lf 120410416439435) (lf 136905641074869) (lf 13825253454)) (node (lf 1335331) (lf 120410953375891) (lf 3309867) (lf 1335331)) (node (lf 1360113478899384334) (lf 778331) (lf 3178857) (lf 1360113478899384334))) (node (node (lf 122891) (lf 1135011022027194524) (lf 1080994218401956012) (lf 1335363)) (node (lf 31338296188951) (lf 44535523106831) (lf 70926889558125) (lf 123159932829786)) (node (lf 1482925) (lf 12617996333166656798742) (lf 3522871) (lf 1482925)) (node (lf 1080961228892078224) (lf 106994141370980030466244642) (lf 3506547) (lf 1080961228892078224))) (node (node (lf 112710479093899) (lf 1630279) (lf 132506990543024) (lf 16644333688)) (node (lf 745491) (lf 53331750412305) (lf 8658034801) (lf 15704342629)) (node (lf 12416524455) (lf 66526963769369) (lf 3293509) (lf 12416524455)) (node (lf 7852171315) (lf 127558852821190) (lf 3506559) (lf 7852171315))) (node (node (lf 82209907429036952849072140) (lf 5973352521) (lf 68727597867123) (lf 15704342586)) (node (lf 2214830097) (lf 1080978823360118928) (lf 3244301) (lf 2214830097)) (node (lf 3288703019) (lf 15101239453) (lf 3490139) (lf 3288703019)) (node (lf 170428060811286) (lf 136905372803241) (lf 136349106503696) (lf 170428060811286)))) (node (node (node (lf 11208302727) (lf 3959840811) (lf 68727060930637) (lf 119857237147676)) (node (lf 1237015) (lf 1679437) (lf 66528306077785) (lf 133054732320846)) (node (lf 811043) (lf 1744981) (lf 3457327) (lf 811043)) (node (lf 62125695688749) (lf 1843297) (lf 3457387) (lf 62125695688749))) (node (node (lf 9597722763) (lf 1515697) (lf 62129722695761) (lf 14630469667)) (node (lf 101715094462601) (lf 114912858300615) (lf 1711438235534524476) (lf 131956025983066)) (node (lf 3154436103) (lf 14430126230) (lf 3309881) (lf 3154436103)) (node (lf 63225475784723) (lf 133056612294818) (lf 3449251) (lf 63225475784723))) (node (node (lf 3154255887) (lf 56630687883271) (lf 1666395641519816786) (lf 548910)) (node (lf 10404369013426366857226) (lf 62128917192721) (lf 3187075) (lf 16912449637)) (node (lf 15637881001) (lf 14698569931) (lf 3162443) (lf 15637881001)) (node (lf 12416622771) (lf 1908841) (lf 9663963152) (lf 12416622771))) (node (node (lf 7674638256168252850312) (lf 58829174317131) (lf 68727329415221) (lf 16912449594)) (node (lf 6509830161) (lf 63228026200147) (lf 3408159) (lf 6509830161)) (node (lf 11879686315) (lf 16980287645) (lf 3473761) (lf 11879686315)) (node (lf 3825639449) (lf 1925227) (lf 113259898847256) (lf 3825639449))))) (node (node (node (node (lf 1335431) (lf 11511308765289616048152) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 10134659219) (lf 99740291233316286277107722) (lf 136905641320661) (lf 15704342595)) (node (lf 10805813393) (lf 102158438002440724053245970) (lf 3178789) (lf 10805813393)) (node (lf 15906349229) (lf 1135026967093543068) (lf 3309923) (lf 15906349229))) (node (node (lf 13355901063) (lf 68723570860061) (lf 132507057873101) (lf 131951865233436)) (node (lf 188423) (lf 15906480331) (lf 13872528070709319761976) (lf 14362124374)) (node (lf 368681) (lf 16443416787) (lf 3244337) (lf 368681)) (node (lf 11879686289) (lf 106390194929471083827036192) (lf 3285391) (lf 11879686289))) (node (node (lf 13624500363) (lf 581699) (lf 13577380161132188794928) (lf 15436374118)) (node (lf 828746454143238280) (lf 114363102445710) (lf 16980484285) (lf 126458870415456)) (node (lf 1384489) (lf 53332287348809) (lf 3522875) (lf 1384489)) (node (lf 133602810945683) (lf 1892455) (lf 3416479) (lf 133602810945683))) (node (node (lf 5301723143) (lf 118211393151111) (lf 134706483716275) (lf 548922)) (node (lf 846764701413179532) (lf 123709085573265) (lf 3350935) (lf 131957099724906)) (node (lf 58827831877675) (lf 15101288605) (lf 3490127) (lf 58827831877675)) (node (lf 12416622741) (lf 66528037642281) (lf 117657408552976) (lf 12416622741)))) (node (node (node (lf 89070240874630) (lf 16711622825) (lf 1062978719843958954) (lf 10469269532)) (node (lf 14161207443) (lf 129207314784459) (lf 134706483601589) (lf 117661569302606)) (node (lf 123705863905425) (lf 118211795902611) (lf 3326245) (lf 123705863905425)) (node (lf 25841409253391) (lf 794719) (lf 3424615) (lf 25841409253391))) (node (node (lf 92919001391241) (lf 12684992669) (lf 139104396091565) (lf 1335342)) (node (lf 83573018345606) (lf 1679501) (lf 16712106168) (lf 133055269191766)) (node (lf 1482915) (lf 1761367) (lf 3424567) (lf 1482915)) (node (lf 16174686377) (lf 63229100089443) (lf 3359091) (lf 16174686377))) (node (node (lf 95117487743115) (lf 11953940565911115726914) (lf 132507057660081) (lf 16107462768)) (node (lf 745501) (lf 62127843434573) (lf 8658067577) (lf 136354475212896)) (node (lf 7046832169) (lf 66526963769429) (lf 3178821) (lf 7046832169)) (node (lf 1482805) (lf 1612345848116068390) (lf 3408255) (lf 1482805))) (node (node (lf 79174434898054) (lf 126457663250566) (lf 134156727763122) (lf 15033172026)) (node (lf 1288081172622131214) (lf 132505178579089) (lf 3547567) (lf 138554572243056)) (node (lf 58827831861259) (lf 14698520733) (lf 3424599) (lf 58827831861259)) (node (lf 3825623063) (lf 136905372803303) (lf 126453501706256) (lf 3825623063)))) (node (node (node (lf 4765048839) (lf 33539064487979) (lf 68727060930667) (lf 10469531676)) (node (lf 99516339658901) (lf 129206509461643) (lf 1135041812513849524) (lf 126457662455886)) (node (lf 319523) (lf 133605092909203) (lf 3359023) (lf 319523)) (node (lf 1360112928808026126) (lf 6376054863) (lf 3309929) (lf 1360112928808026126))) (node (node (lf 5033287691) (lf 1548473) (lf 1135037413930401964) (lf 13825064995)) (node (lf 48932092911641) (lf 12322848423588720623630) (lf 68727329366077) (lf 14630559834)) (node (lf 98967590600866) (lf 12617996332616565440534) (lf 3178809) (lf 98967590600866)) (node (lf 1466419) (lf 133606435250403) (lf 3309941) (lf 1466419))) (node (node (lf 95118293082253) (lf 47834058006599) (lf 132506722107568) (lf 16912449571)) (node (lf 483339) (lf 62127843434513) (lf 8658034785) (lf 16107044965)) (node (lf 15637749927) (lf 66526426767385) (lf 3342661) (lf 15637749927)) (node (lf 4094107701) (lf 127558852821158) (lf 3539327) (lf 4094107701))) (node (node (lf 97316510998665) (lf 7047094345) (lf 66528306159701) (lf 16107044922)) (node (lf 6509830173) (lf 1728595) (lf 3457297) (lf 6509830173)) (node (lf 4094042157) (lf 16980385997) (lf 3318163) (lf 4094042157)) (node (lf 170428060712982) (lf 131957033582760) (lf 138548129792016) (lf 170428060712982)))) (node (node (node (lf 13355786375) (lf 1414163272303001642) (lf 68727060930605) (lf 123155772080156)) (node (lf 204823) (lf 7315497035) (lf 66528306077753) (lf 136353267253326)) (node (lf 1368227) (lf 5973385299) (lf 3506479) (lf 1368227)) (node (lf 26941189333009) (lf 53332287299617) (lf 3539307) (lf 26941189333009))) (node (node (lf 11476770955) (lf 1515681) (lf 62129722695729) (lf 14631067738)) (node (lf 101715094446217) (lf 114912858267791) (lf 1711438235534458940) (lf 133055537627226)) (node (lf 6912598055) (lf 118211594469526) (lf 3391803) (lf 6912598055)) (node (lf 3959840787) (lf 827491) (lf 3187075) (lf 3959840787))) (node (node (lf 5301739535) (lf 98530627489893313900199942) (lf 1666395641519816754) (lf 14362001454)) (node (lf 1286173) (lf 123709085573325) (lf 3195139) (lf 128658296356966)) (node (lf 15637749897) (lf 14698561738) (lf 3342667) (lf 15637749897)) (node (lf 12685058227) (lf 66528037642343) (lf 10939924496) (lf 12685058227))) (node (node (lf 7674638256168252833928) (lf 58829979639883) (lf 68727597867093) (lf 13825065027)) (node (lf 18143888220177) (lf 63227623530515) (lf 3440927) (lf 18143888220177)) (node (lf 12684992683) (lf 16980222109) (lf 3490145) (lf 12684992683)) (node (lf 8120639541) (lf 59930564976683) (lf 117657945423896) (lf 8120639541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x198a379c3130675 0xf2a37ac5eb0346 0xf3237bc247049a 0x162a37cc117023a) (w 0x173427d458b8b9a 0x1bee2de851a89f7 0x10c03746fd8b1e 0x1c0617182c48dff)) (q (w 0xf52381c0db0cdd 0x173428b4705876e 0x1c1e1ef84a08a2f 0x1c2635c80db0ce5) (w 0x13c627885cb0999 0x15e42e5c5cd0b95 0xe9c386c4cd0e17 0x1c4627585908e1f))) (q (q (w 0x172c2dd471387a2 0xfea38ac4cd0b97 0x84163471782ae 0x1c6e17182528e33) (w 0x141238ec28d04a5 0x4fc0c8471f89de 0x145e28b85a88e43 0x175a391c5d50999)) (q (w 0x141628284cd09de 0x1c9628e85ad0a01 0x1c9e1c783950d69 0x1ae2394c16b0325) (w 0x14a2395c6a304ca 0x7a424c45298b7e 0xb8617082528e5b 0x1cbe07d809f01dd)))) (q (q (q (w 0x1142398c1dd0391 0xa4c3124733884a 0x102a39ac61d0c32 0x8cc33e4737884a) (w 0x1cee17283aa8e73 0x159239ec5810afd 0x1cfe2e985658b5a 0x14ba2b3c5810acd)) (q (w 0x171c29f44e989d2 0x18fe31f800e8e83 0x3a3a1c643001d 0x139c2ab46338c66) (w 0x94a3a2c50f049e 0xb021b9c37706e6 0xd8c129437784ca 0x17462e884cc86c7))) (q (q (w 0x7da3a3c4eb0a39 0xb7c129474983f6 0x7dc276853285bf 0x16f42b745338a06) (w 0x1d2e27484fe8adf 0x133428e85ad0ba5 0x14823a6c1950a3b 0xdb4129452189de)) (q (w 0x1d462e385c48e9f 0x1422281c4ed0a05 0x142609485390b82 0x13b6276857f0749) (w 0x4da29cc54f049d 0x139c287457f8cb2 0x121425744e78252 0x1966242846c8a1f))))) (q (q (q (q (w 0x15823a9c3b70819 0x15ca2b0c5790b9a 0xb9437745738b8e 0x159428047558d42) (w 0x1ab41f786a88eaf 0x134c26786ce8eb3 0x135426c86ce8eb7 0x14be37d852e8ebb)) (q (w 0x1bee30684d10c11 0xb1c160804500dd 0x158e2de85628ebf 0x1d861cc83950d45) (w 0xf3a3b1c3950d81 0x18bc007476587be 0x18e631c800e8c5f 0x1d9e1cc838f0d49))) (q (q (w 0x1b223b4c38f0d8d 0x1b361c786cd075e 0x1b8a321c38f0c85 0x3ba3b5c6c709ae) (w 0xcf23b6c1950e4a 0xfe4229430f861e 0x19cc06686228edf 0x17562c085d48ee3)) (q (w 0x1bb2282c50501dd 0x1d763ae86cb09ae 0x10423b9c4eb0b55 0xb1a3bac17f030e) (w 0x4d410a477784d2 0x16f42d947798262 0xfc02180788b67 0x16be2e685ae8ef7)))) (q (q (q (w 0x1ae22e6c41508a5 0xb2c163477d827e 0x1e0629781f28eff 0x14bc0cb4783832e) (w 0x1e1e2df84da8f0b 0x1e2609480010a0e 0x16c20b6c16502da 0x1154365478b8b8e)) (q (w 0x1e3e0b581968f1b 0x136e26e84db0001 0x12ea26ec027058d 0x11d4230479188e6) (w 0x9c613882c88f27 0x14fc3cac5c70a31 0x19ec0b586648a7f 0x13be27785468ccb))) (q (q (w 0xeea2a3c13f07a1 0x13ac29843bb824a 0x1e5e14982c889d7 0x1e6602180450825) (w 0x1a4a3cdc4250819 0xa4c3cec38f0736 0x704231479f8e4e 0xda61b4874e8f43)) (q (w 0x16c2321c643001d 0xe3c33145b18f2a 0x16762d6859c8cc7 0x7cc275c4eb0b21) (w 0x5ac202459187a2 0x166e2e3859a8f2b 0x113c21a47a38a5a 0x1e96277821e889f)))))) (q (q (q (q (q (w 0x1e0228bc5170325 0x16fc2b54781827e 0x16fc2ae456b8a9e 0x1e9e23a86a08abb) (w 0xd7a3d4c36106c5 0x105c25f47ab8526 0x1ebe19282528f5b 0x111a3d8c31306bd)) (q (w 0x16f42c747b3882e 0x1ede14482528f6b 0x114422a815907f1 0x14be29781908f73) (w 0x12ac25881e9092d 0xf3c27581f68f77 0xf7423984aa89d7 0x1efe1ee84b08f7b))) (q (q (w 0x12ac257815d07ed 0x43c3854e87ef 0x6fc3c4454f849e 0x7ac24c47878372) (w 0x8bc07347c1898a 0x4ac00747c380a6 0x1f1615483aa8257 0x7e23a2c7450251)) (q (w 0x9441c2452f8a5e 0xc4c19e43838706 0x1f1e195846a870b 0xa4c16047c98622) (w 0x1f36152835e8f97 0x172e26685cb0949 0x1c341d147cf88ea 0xd6c2b985ce8fa3)))) (q (q (q (w 0xe2c2698573899a 0x9ec140854e8717 0xa061db846a84f7 0x1d2e0fa874b01dd) (w 0x114a3e9c2ad086d 0x105c20047d5835e 0x7e00f80328faf 0x153a3ecc3ef08ad)) (q (w 0x94a17cc30305f2 0x6143e9430385d6 0x17e22a7c45708a2 0xca3edc5d901ea) (w 0x6e03f807b0036 0x110a019c42b0815 0x110a1f0c3e105b6 0xb441d347dd85a6))) (q (q (w 0x13342ea85708fbf 0x173c26645d5866a 0x17142e385ce8fc3 0x12e42e3c4cd0b8b) (w 0x155e2ab824e8b9f 0x13323f1c02d0181 0x1f962d685d38ba6 0x17522b8c5810ae1)) (q (w 0x171425f45d58152 0x127425c45c5899a 0x1c1e38a87068fcf 0x175c29ac54d0a69) (w 0x8142a6c4cd03ea 0x89c2e247e98146 0xcec013833c8b8b 0xb1401182c08fd7))))) (q (q (q (q (w 0x1c3638683a08fdb 0xcea3f7c53503f1 0xcea3f8c7eb04de 0x1ed41e547f384aa) (w 0x16ae3f285aa8feb 0xf2a3f2c0a90665 0x55425847f787be 0x93a3fcc3f307ae)) (q (w 0xa413645518aa2 0x1c5c1ed47fb87ae 0xfbc255471787aa 0x10c15482c48ffb) (w 0x93a3ffc28b0822 0xe5426645558aaa 0x200e1d6846a9003 0x11ac23881e30931))) (q (q (w 0x15ae2b5824e900b 0x7d22bac5810ae9 0xe5433045818152 0x102c0238298900f) (w 0x158c2c74299881a 0x200438583a48ac7 0x1c2e15282528b1f 0x1332400c2650675)) (q (w 0x4941dc473f8e7e 0x73609181cc8773 0xef20a2c11f0289 0x4840b943bd824a) (w 0x72e09181ca82e7 0x1cc20e4c1230391 0xcac3e047318246 0xfa61e083e88f83)))) (q (q (q (w 0xa1a131c24704c5 0x92414242878492 0x5c608c8170850b 0xfb21f5c3c107d5) (w 0xf1424143ed8782 0x71608d81c48907 0xc22211c3c30845 0x92c18243098496)) (q (w 0xc1e1258306860b 0x9820a0c1170281 0x91c12f4261848e 0xece08e83b284bf) (w 0xed21d8c11d0761 0xe3c39743b5823a 0xc3e055830e8e5f 0x9ea0b6c11902d9))) (q (q (w 0x92c17c427b8492 0x163e1c7858e85f3 0x2271c4e30001 0x137c00044e589ca) (w 0x6270800089bf 0x4a200cc4f30031 0x142c09444e18a0e 0x4a6286812889e7)) (q (w 0x1332127c553049d 0x16f400c44cd8bae 0x13de2d684f68033 0x137a283c5bf0b09) (w 0x16e400044df8b82 0x13ce2dc84f28003 0x93a285c5b90aa1 0x15dc271424f8b4e))))))) (q (q (q (q (q (q (w 0x14362bb855489c7 0x3a272c54b09c9 0x4bc007411f823e 0x496092800e825f) (w 0x3a08ac115001d 0x48c00741218242 0x4b6096800e8247 0x3a2a5c635001d)) (q (w 0x191c00745518c8a 0x1556328800e8aa7 0x3a2bbc64f001d 0x195400745858c22) (w 0x16b6325800e8b4f 0x4da007c5df001d 0x2c09b4007800e 0x3600681368017))) (q (q (w 0xec209bc24d0765 0x9341da43b1849a 0x4de1df81368767 0xeca1d8c3bf0761) (w 0xaac22743b3877e 0x113e1cc85d4876b 0x12ba2c7c4d30b1d 0xa943d745b98e62)) (q (w 0x4c41fc84568b7b 0xfe63dc8437030a 0x16fe00580070245 0x14aa2e0c2ad08a9) (w 0xc943e3452b89c6 0x11b419384708bab 0xa6e022829a8baf 0x7222efc2c70582)))) (q (q (q (w 0x121c3fe461183be 0x191617b88028c6b 0x18ba323c4e50ad9 0x18be005800d000e) (w 0x10e2325c3ef0a9d 0x2741a0464f8302 0x96c12b827a8ca3 0x165e286859684f7)) (q (w 0x195620f841d0e89 0x98211fc23f0961 0xcf2130c4e50ab6 0x1564131474585ee) (w 0x95417b833a8f5f 0xc1e2b583068f8f 0xfa22b5c27f0ae5 0x6cc22a43e982a2))) (q (q (w 0xdf41bf82528ae7 0x169627385a49007 0xf9c224814d0945 0x202e20b84b89013) (w 0xd0419d808f0635 0x203e1d8845e901b 0x115a408c17d02e5 0xedc40248138366)) (q (w 0x205e1db840a902b 0x2066245830d08d5 0xfa625083e90949 0x206e213828f0815) (w 0xd0240ec22b0015 0x1754402481f84aa 0x202e23a880a9043 0xa62411c1e30391))))) (q (q (q (q (w 0x20961db8817054a 0x110a413c26b0681 0xb3e1678829883a 0x26a415c2f708c1) (w 0x21e06480cb010e 0xdbc04dc36b04a5 0x104c156864e905b 0x13b4391464f8816)) (q (w 0xf54014814489db 0x7ec257402987ae 0x20c63fc8028905f 0x102a419c1b308a5) (w 0xcac3dd4835884e 0x32a3fec3ef0ffa 0x20b4309483781ca 0x20e610884b08c27))) (q (q (w 0xa3c019483b87ba 0x17442d9845c8067 0x20fe17b87cc907b 0xf3a420c3dd07a9) (w 0x1ef4221484387ba 0x1d442be87730972 0x7ac24b457b8af6 0x1dce10784b08afb)) (q (w 0x117a3dec02f0191 0xedc41848458382 0x211e15482529063 0xeaa424c42f0991) (w 0x109c129484b8226 0x213e23984ac909b 0xf2a428c18102e5 0x12542574853875e)))) (q (q (q (w 0x99c38c8340892b 0x215624883f68e33 0xa1629c855d0509 0x94a2aec211095d) (w 0x10c16248578656 0x216e14b841310b3 0x12f241ac28b1069 0x2a4077485d88ea)) (q (w 0x218613c82c490bf 0x120e28685b70905 0x120a2dbc3dd07b1 0x11aa0edc1db0646) (w 0x76c25c4323890e 0x127422141db897e 0x171c27884b90b52 0xa2c3804483882e))) (q (q (w 0x1c061748812893b 0x20c2431c28b0581 0xa6c163483187de 0x1f5214dc26506ee) (w 0x184c330486587e2 0x184e32d80db019a 0x101a32dc3ef0051 0x23c400416f82de)) (q (w 0x1282330c2650682 0x15c42da48678b76 0x84e10984b08b6b 0xaac129486987e6) (w 0x21b615382c090d7 0x129a437c3010665 0x215c26444a78e2a 0xcac25547158552)))))) (q (q (q (q (q (w 0x21c604f874a90af 0xc0a439c48d0991 0x614264487586c2 0x21e61d683cc90ef) (w 0x1206240847f0ca9 0x21ee012808f023d 0x12fa43ec3b70825 0xf9c32a487f844e)) (q (w 0x35c272488187ca 0x364271488381a6 0xdd4129488581aa 0x19143eb437986f2) (w 0x94c155885a8c8b 0x102c3b382670c86 0x1f2a133c79f0f3a 0xeec205826710d6))) (q (q (w 0x1d9c18a83130616 0x99e3cf87270f3a 0x1e7e19d887b0681 0x187a3ebc3b90ba9) (w 0x19bc066885b86d6 0xd7a443c38f0e4e 0x1c9c44382530512 0x5ac28b48878f3a)) (q (w 0x1bd43c645178f66 0x164c29081950332 0x198c156813f07a2 0x95402d806b04a6) (w 0x1fb416082c50c86 0x1da41858315071e 0x221c1ae879d06ee 0x99c36687670e4e)))) (q (q (q (w 0x1e741bb87690626 0x1d9c393888706ba 0x221c185884684cf 0x99e13387270ece) (w 0x211a18ac08d0245 0x11aa1c7c35f064a 0x11c2321c4711046 0x78c23846638626)) (q (w 0x11c2366c31308d6 0x1b3618986cd0392 0xf541ed81570289 0x19bc0b586c882af) (w 0x14fe29f821e87ab 0x1bd620988510815 0xf6a393c1c10c65 0xe3c162476784ca))) (q (q (w 0x1e3613281568ed3 0x17823cec3af08b9 0x1e2c23047b38346 0x211e29081908fdb) (w 0xd02428c1c103e5 0xefc3c4488784ca 0x9941ec4889849a 0x16362cd858c9117)) (q (w 0x65a446c4c50af9 0x4fc363453f8a7e 0x6e4111821e911f 0xeac1ba82de9123) (w 0x11ac04885b89127 0xa9c20945b988da 0x1742f24895881a 0xb5c224489780d2))))) (q (q (q (q (w 0x226e03485049133 0x227633480cd0c31 0x227e33b80cd0c4d 0x1d2a450c4290819) (w 0xb4c15b48a38152 0x1f7626c87dc914b 0x15523d2c7a50999 0x18ca2aac00b000e)) (q (w 0x229e006800b000e 0x22a623685d70e59 0x114c22b82ab086d 0x22b61db83da9157) (w 0xc62457c3b707ad 0xb7434d48b1864a 0x10a43b748b385aa 0x1b041aa8600916b))) (q (q (w 0x22e62c48136916f 0x22ee105820f000d 0xe1a34ec7a70d39 0xab421a47a78f8a) (w 0xbb412944358992 0x22f616983a485db 0x91245fc3df0889 0x114a460c15502a6)) (q (w 0xb2c27648c387de 0x1dce1fa8772918b 0x12ba463c4250991 0x83c25648c98416) (w 0xf2e2b183ca9197 0x5ca2b1c16b0805 0x240e448cd808e 0x23460018156919f)))) (q (q (q (w 0x1bc2294c52909c1 0x1d6e3ad86d109ae 0x1c4e1d787130ba5 0x234e33d834d0bf5) (w 0x23561a4834d0c05 0x2354305834b0d9d 0x1a941aa85fe91ab 0x11a404881cc86ab)) (q (w 0xd5435841cd83c6 0x9fc375435591aa 0x17f41a5868e88d3 0x1b241a5860691ab) (w 0xb94178889691af 0x11ac046882291b3 0x208e2eb830d067a 0x16b246dc3f51155))) (q (q (w 0x82c45d800b001a 0x136438648bb841e 0x32a386c2d3071a 0xcac25748dd812e) (w 0xed60c283b491bf 0x16fa446c32b1119 0x133c42e45bf801a 0x1eb626887ac90bb)) (q (w 0x21ba3f2c3990fc9 0xe6442f43918722 0x21be08e888890bf 0xc1a444c4d91179) (w 0x92414243078496 0x22d609888b4850b 0x1c1a45ec13111b5 0x133c3e7470789aa)))))))) (q (q (q (q (q (q (q (w 0x202626a88088f9f 0x220232ac3c30ca9 0xf0c24043c18782 0x15ee268857a8903) (w 0x1c6038800300e5 0xb3a039c4d907c1 0xe3445242cf89a2 0x22061c6888887c3)) (q (w 0x15aa405c4d51015 0x134428b456b8726 0x1b4407b862c8a2f 0x175c24c846c9113) (w 0x1c141db87fa914b 0x1fee1d783cc8e0b 0xf5a46dc2930ed1 0x233420548e187f6))) (q (q (w 0x11c40848cd881a 0x1a4a408c753102e 0x10e2471c5eb05ae 0x169a472c40d112a) (w 0x169e003800b001a 0x9c2136c26d07b5 0x1aca138c003052e 0x1172473c6af08ea)) (q (w 0x34092445d8602 0x47a474c0070016 0xc9c24b411f801a 0x23ae1ef84a2892f) (w 0x12ba476c3130fd5 0x16d423048ef8922 0x23940c2840c8b6b 0x133c2e3885c91e3)))) (q (q (q (w 0x83c1f984b08b8f 0x23d60e081f491e7 0x12b4465820b11d1 0x1c8c2b382ba9197) (w 0x23e63d4826691ef 0x23e447dc3950c01 0x2c00385ac91fb 0x1c09048ff801a)) (q (w 0x1c31c4901801a 0x1a5a481c00d0016 0x130c2294905827e 0xfd425844c3895a) (w 0x242638a8454920f 0x12462488253085a 0x132421688ef04a5 0x1872248c491085b))) (q (q (w 0x242e06d88ef819a 0x16c622f85b10321 0x196c2a983af027e 0x5ac47481990382) (w 0x23fc31981a90c5e 0x1c2aa81210f36 0x124c474800d0016 0x241c2168473090a)) (q (w 0x213a216c4910352 0x16cc1e6845f07ba 0x15041d7813f0e22 0x196c10f85530a86) (w 0x23fc31781c102d6 0x48445382210f36 0x23a42df86590aaa 0x8c4006800b000e))))) (q (q (q (q (w 0x1892248c42d045a 0x9fc35a4541819a 0xfd426149078d26 0x10b62168491035e) (w 0x4fc2b187a303e5 0xda406d863e8923 0x2c0068007114e 0x10b4105820f085e)) (q (w 0x7041d784908987 0xa7c19085968923 0x117c139814f07da 0xf341e8840708c6) (w 0xebc0b584910322 0x14c42ce87110e8e 0x7040f9852d0f16 0x1e6c45d4491827e))) (q (q (w 0x19642aa88a70922 0x4842a8854b0aa6 0x7ec24d843b0246 0x10b4105820f11d2) (w 0x10b4107820b000e 0x10b4105820f0016 0x10b4107820b001a 0x82c10788e90cb6)) (q (w 0x83c105862f085a 0x12a44244491885a 0x8c40d4842d08a6 0x17fa216c4c30922) (w 0x13aa248c0a9013e 0x27419e44a9827e 0x3400387428987 0x33c30a44eb8016)))) (q (q (q (w 0x17ec050866a8a5b 0x3e407d85ea8a97 0x3400385528aab 0x4fc3b645978016) (w 0x1784339809f00ba 0x211c266462f8bf6 0x115a3d1c13f0cb3 0xa543f8484785d2)) (q (w 0x11bc1e9808d0246 0xcac2ea88ed0de6 0x1f341c287b104a6 0x13442e941238626) (w 0x212605481f68de7 0x7e218ac3150679 0x10e245dc081037e 0x76409442b18562))) (q (q (w 0x1a4a476c3c50296 0x1641c0490d80d2 0xf24428405981ce 0x13342dd85350946) (w 0x4fc36f43c989e2 0x158a487c1950e52 0x96415c4911882e 0x245608583aa9227)) (q (w 0x20a225bc4b70945 0x7ac452482985b2 0x1f7e1a987de922f 0x139a3f3c7e70741) (w 0xf3248cc20303fe 0x211248dc3df027e 0x1dda422c6af11ce 0x16c430406d80da)))))) (q (q (q (q (q (w 0x21862ce84028eef 0x136a48ec9190aad 0xfbc256491f81ae 0x105c43086f29243) (w 0x249617884549247 0x249e14980db0d45 0x10422e6c3dd0b99 0x1042494c4270516)) (q (w 0xbb2495c427051e 0xc62496c3ab06ea 0x186a497c4710bae 0x36c35180cd06ce) (w 0x232624488c89263 0x136a176c2ed0755 0x9c0584933814e 0x20ae239882a926b))) (q (q (w 0x1e423acc7590961 0x1e463a985b9082a 0xf341e8827307d9 0x133429a88ba87db) (w 0x211e1ee88469177 0x117a3c8c3b70f21 0x162409483b108fa 0x4ec04084e509c6)) (q (w 0x70442888f5027a 0x11f6066861a8103 0x6cc42349378206 0x24e62268028908f) (w 0x29c49dc2030f11 0x5e43c4493d814a 0x65c25f813d0276 0x1a8c3b4805b0326)))) (q (q (q (w 0x22440df80db01ae 0x18ec3538681043e 0x24fe20a84be8f13 0x249c3c481610822) (w 0x7ac122494189a6 0xedc23688a9114a 0x6dc0cc813f0d52 0x87c0c98197126e)) (q (w 0x29c0ff893a926f 0x22ec10e81f903e6 0x5a42668535027e 0x24fc3a9493b82c6) (w 0x24dc0b0893b0d52 0x1a3c034872f0bfe 0x18ec35386811282 0x1c8c28186b10cbe))) (q (q (w 0x170c26684ef0a42 0x1a94269826709e2 0x1fdc35649378d66 0x1bd41748255075a) (w 0x179c13882c50592 0x4fc0cb805b00ba 0xc6249dc65f0d52 0x1e6432187690baa)) (q (w 0xc661db86f50012 0x85c0fc893d03e5 0x1aa449d813f02d2 0x1a9c34089270632) (w 0x88c112865f0c76 0x1cc210bc66b0d66 0xedc13688a5000a 0x4fc12286a90412))))) (q (q (q (q (w 0x64c0cb81990272 0x17fc10d81030cbe 0x85c34780690e5e 0x24dc11082270c36) (w 0x1c8c28186b10cbe 0x1ed426685350a42 0x1a9426982670ba2 0x229210bc66b0d66)) (q (w 0x41c0fd82450456 0x17407685e703ee 0x4fc0c881970332 0x94a136c6a90772) (w 0xa2420383ad0bae 0x87c0db878904f2 0x5ac06d86a30d66 0x5e42b142898d56))) (q (q (w 0x136c2c484e1026e 0x65c09e813b1106 0xa2434780690e52 0x6dc30d826d078e) (w 0x87c06980cd01ae 0x116c31d86a70d02 0x1acc355816b1122 0x7cc0db88a884db)) (q (w 0x179c083824503f6 0x6440cb819900ba 0xc6635483b9027e 0x105407e88c508a9) (w 0x24442b186ad034a 0x13cc2c48527026e 0x65c0cc813b09ce 0x148431d86a70e52)))) (q (q (q (w 0x5ac44887e10b36 0x89426984cd09de 0x158c0a784b68a4f 0x22a426d83ad09c2) (w 0x7ec0f981b7037e 0x5ac0c88199048a 0x41c09d82250442 0x17426d85e709c2)) (q (w 0x34c293806300ca 0x89430d8319078e 0x22441368221044e 0x116c10b86ab02d6) (w 0x197c31d86a70d02 0x13bc29a85210d62 0x13c42e185bb099a 0x1a9426987e10b36))) (q (q (w 0x85e33582670d66 0x9b60cb80ed03f1 0x9b409e813b10dd 0x34c10f80d7044a) (w 0x13bc29a85211122 0x29c4374319899a 0xf240fc8203014a 0x7042668535027e)) (q (w 0x139c09d88508793 0xf241d885891232 0x1a9c1fe85c70446 0x5a426685350c76) (w 0x88e0e0831902c6 0xc64111816b0d55 0x1abc47388450382 0x1ac42e885b3042e))))))) (q (q (q (q (q (q (w 0x134c133866b0cbe 0x1da210bc6b30d4a 0x16c034868f124e 0x1d62111c0db0d46) (w 0x84426d84e1033a 0x4fc18cc13d0276 0x1cbc0c981970bfe 0x1a9c34080d70446)) (q (w 0x140c069865f0c76 0x13bc44885210e46 0x19ac35984d3099a 0x105c20d81a48793) (w 0x7dc25d8525029a 0x174076847309be 0x6440cb846d00ca 0x12de1e3813f0772))) (q (q (w 0x1cbc0cb83190bfd 0xa2434780690e52 0x87c06b81b7096e 0x134c31d86a70d02) (w 0xa2635586b31122 0x9140fb82110921 0x179c2708107029a 0x18c032805d09b6)) (q (w 0x1a040c881970332 0x138218cc63b0d4e 0xc6409e813b123e 0x88411382250c36) (w 0x166c44883c90512 0x148429a84ef0b86 0x13c43f080d30a06 0x1a9c3408723099a)))) (q (q (q (w 0x134c335865f0c76 0x34c48f42278d66 0xf3421f83ec8513 0x161c0ec83b30976) (w 0x136c271859509c2 0x7e40f980a7029a 0x1a9c3408195043a 0x5a40b5849b0c76)) (q (w 0x133429a852102c6 0x17443da84f10b86 0x134c133813f1176 0x1e4435482230d4a) (w 0x5ac355816108b6 0x134c13384f10b86 0x89c359821b0d4a 0x197c33582670d4a))) (q (q (w 0xc6614484e0844f 0x9b4112813d0276 0x14d4290821f1122 0x12f21e4c4cd09de) (w 0x29c14484e103b2 0x21440fc8195029a 0x13c42e185350a42 0x18ec0e083c902c6)) (q (w 0x124626686810d4e 0x138c2c488ed101d 0x4fc09e80811106 0x14d406982230922) (w 0x5a42e885b3099a 0xf240b586ab02c6 0x1a9c31d84d30382 0x7041e4821b0d02))))) (q (q (q (q (w 0x134c10b82270d5e 0x1a9c34082670d4a 0x19ac359865f0c76 0x24ca040c66b1262) (w 0xecc1f64217814a 0x4f409d87868447 0x212a113c16302d2 0xd4c1d0449185e2)) (q (w 0x14960b587a4896f 0x11f2293c1a10901 0x11e422f447d9006 0x11e62c381290762) (w 0x206040847d0cd5 0x138a1f9c3f31195 0x161c23ec06500c6 0x9dc1f545e7826e))) (q (q (w 0x5dc0bd8447088a 0x9de212845482f7 0x64a1f5c3bd07ad 0x1e643b445ff8e4a) (w 0x5f40c284108c77 0x11542188252830b 0xbbe17782528863 0x5ac10f465f8862)) (q (w 0x1ee02b807a8d03 0xb0a2d2c5a50845 0x9fc3ca46a384f2 0x1ab63bb84048d4b) (w 0x712357c4750c59 0x9541ec452b8a56 0x427c80dc8d63 0x3bc39281968003)))) (q (q (q (w 0x46c041852a81bb 0x14ae12c854689f3 0x1ace0c381831185 0x17ca392c05d0bb5) (w 0x179645985e505a6 0x115a397c4d10d95 0x6c617483f50362 0x24023acc06901dd)) (q (w 0x16ac22447778016 0x1d3609f874c8b57 0x12c2137c26f067d 0x6ac03d433f87de) (w 0x1e260f185be80f7 0x1ba23c8c32b0701 0x25c06246658cca 0x1e163c281f88f2b))) (q (q (w 0x3023d2c9070d91 0x5843d1480f805e 0x12de16884b68f47 0x211634c84170d35) (w 0x2c003800d0b09 0x1c00685768b0b 0xc0423145778016 0x61c455484b8382)) (q (w 0x142410348b388a6 0x22ee24484ac8a13 0x1852462c17d0eed 0x4fc3fd48cb81ee) (w 0x1b9c21686e891cf 0x36c33a49018dd6 0x247e485866c920f 0x176a493c1a911d1)))))) (q (q (q (q (q (w 0x10d2498c0f701fa 0x2382499c135045a 0x16fc4974937828a 0x24ee066862a925f) (w 0x3f42f0493d8cf6 0x136426986ee927f 0x19dc0b586e69283 0x25160e4846e9287)) (q (w 0x251e09981350369 0x14fa4a4c0690cd1 0x1ecc33b453f82d6 0x252e07a861e8f67) (w 0x1f42483c9070d75 0x23a4497494d8696 0x1c31f492f801a 0x17e24a7c00d0016))) (q (q (w 0x21924a8c0fb01ee 0x36c33d4953884a 0x60440b49558d82 0x1742f0487d90fa) (w 0x69c0d9857692af 0x3f407d85d88aef 0x41c0d382448bb3 0x256e14986f492b3)) (q (w 0x2576117822b129d 0x23324afc89b1139 0x1e641384961884a 0x258e152804884e3) (w 0x1b0a4acc22f12b1 0x259e33e896581b6 0x17824b4c2a90701 0x1744b5c5e901b6)))) (q (q (q (w 0x8bc40e496d81de 0x19f40b586ea903b 0x1c5e132871692df 0x47e0058007023d) (w 0x1a44a480db0d21 0x21dc21a497181de 0x21de1f888aa886b 0x9124b9c131035e)) (q (w 0x19b24bac103103a 0x9124bbc615019e 0xf7c2d549798332 0x25ee20b85ce8b57) (w 0x19aa46bc8d70d55 0xac24bec5fb0696 0x45c47641898312 0x15de0d685768563))) (q (q (w 0x20a21cbc3971225 0xe343ef482989a2 0x22fe26a88be8fbf 0x228a25bc4d7096d) (w 0x46c11343998732 0x228e080892c844f 0x5ea2d2c3c30b49 0x46c3c34127824e)) (q (w 0x1e1e1cd889a82f7 0x1f9a1c9c39311ed 0x135c3ef47e789ae 0xe361c684b68fbf) (w 0xada0d5c1ab0cbd 0x6043bb44b785aa 0x19a403084b68303 0x105c36444b78bc2))))) (q (q (q (q (w 0x250c0d185f08cbf 0x3e42ed489b82d6 0x23de11584ea91db 0x1f6e3ed80f311d9) (w 0x19ba472c18711c9 0x17aa335c66b0692 0x32a476c9311296 0x3cc30f49138062)) (q (w 0x194612a86509263 0x128c22485270885 0x149e1ef86f70df2 0x1bde31480cd0cf1) (w 0x227a335c66b0cf5 0x7ec4bc46f98216 0x25fe16983969297 0x30604981010181))) (q (q (w 0x39a4c0c30d08dd 0x47423149838202 0x11c42c49858236 0x1e6c0bf896090b3) (w 0x261e17082c08f37 0x1f2a4c4c5d50701 0x1a424c5c293071e 0x1ae21cdc3950736)) (q (w 0xe54361498d872a 0x26461ca86bc931f 0x260248fc395123d 0x42c48f448b8916) (w 0xc3419e491f84ce 0x1e724c9c2df1303 0x162c2d787f70f8e 0x1aea2c5c3af0b86)))) (q (q (q (w 0x162c40545af872a 0xe5435f458b88ea 0x1ee415683f88f3b 0x1e7c092876687f3) (w 0x1c64330c2650cc2 0x201a3cfc377052e 0xe5433647c7827e 0x81408888fa872b)) (q (w 0xeec327480b84ce 0x26560d4877691f7 0xfe41bb82a50535 0xe6c3b0826705ca) (w 0x162c4c643f991f2 0xef41fc89910e2e 0x263c3ce87630b5e 0x99c3b0839b06e6))) (q (q (w 0xddc3dc43f991f2 0xe522c5c2a5055a 0x12e42e4853511ea 0x202c3dc809d082a) (w 0xc941d5879f067a 0x132c172858b04a6 0xdcc4c784750ec2 0x23e41cd876304ce)) (q (w 0xdcc152864e872b 0x12a440344b984ce 0x23e413383ab1016 0xcf419d809d04aa) (w 0xf7c25c8253064a 0x1d8c3cf898d0776 0xe6c1fc83951322 0x12e647c879d0ec2))))))))) (q (q (q (q (q (q (q (q (w 0xcec40082bd11f5 0xe5425c82df064a 0x1d84133837307f2 0xaf647c879d0736) (w 0x99c1d588f9123d 0xc3440087d6872b 0xe6c133839505be 0xfe647c8761057a)) (q (w 0x9540db87c70b21 0x175419d846f075a 0x162c129830d0656 0x1e7c4c687631016) (w 0x1d841cd82bd07f2 0x16f432744b991f2 0x23f2265c5d5100a 0x14d40fb8111013e))) (q (q (w 0x99c09f83cd0b26 0x23e44c883df1016 0x12e426583ad100e 0xaf43b1879f131a) (w 0xdcc1cd83f90ec2 0x99c1d588f904ce 0x14d43e381f88973 0x9540db87f70b26)) (q (w 0xedc19d846f131a 0xc34195809d075a 0x264c1b989910996 0xfe425c82e505be) (w 0x1d841338763057a 0xfda15ec8f90736 0xb7c192832b1002 0xaf41ca83f985ca)))) (q (q (q (w 0x99c47c87610736 0xf5c0a988bc84cf 0x10420a9c65b07de 0x133c37741898312) (w 0x841a042bd89aa 0x134437640238046 0xc0c48a4395899e 0x180a25cc3750737)) (q (w 0x17122c5c5d90aaa 0xe5435e861d082e 0x12e4485459184ce 0xf4c05586428973) (w 0x65a2d7c33b067a 0x1476133813f0a3a 0x20941db82ad1311 0x170615485c08b8b))) (q (q (w 0x1726325863512d1 0x176615482ad0f71 0xe0432dc3250fe1 0x170238bc5c50bb2) (w 0x9ba0c2c2a5030a 0x16ba137c005011a 0x6cc2e08381064a 0xb5445b854f0bd2)) (q (w 0x1ad427687d10596 0xc3c4a2454f84ce 0xe0410483250656 0x17a40d985c1048a) (w 0x3c407d80fd0c02 0xe0c4b9895d0a9e 0xe02187c6910d6a 0xc3c1dc85d50bb2))))) (q (q (q (q (w 0x153e0d985c0861f 0x17a416a80fd09d9 0xee42ea83810a9e 0x1a4435a830f0b92) (w 0x1ad4269871704ce 0x15ca187c4b901b6 0xb540ed85e9082a 0x1f4416582cd05a2)) (q (w 0x1d4435b868309da 0x76e13384d30fc2 0x8442a78791095d 0x3ec07e86010bd2) (w 0x1a44187849b03b6 0x12e422d80db0d6a 0x12bc137873083b7 0x9be192832b08de))) (q (q (w 0x16420edc1db12c9 0x1c32187c6bb06f2 0x1ad413382d30906 0x1af436086bb061e) (w 0x76c1ca80db0d22 0x120e1db84ca861f 0x128a25cc37911dd 0x120432a84bd03ae)) (q (w 0x141c1d983cd0292 0xe34224834f0a72 0x1ad4169870d0fba 0x16ec3da82cf0972) (w 0x17443a8873d0b52 0x116c3f0872309e2 0x18f435b868307fa 0x120c35c83df0d22)))) (q (q (q (w 0x76c35e8395061e 0xb3e13380db0d82 0x11aa187c08d0e61 0xcac19d84ab07a6) (w 0x12e61bc890a8907 0x180428b821112f1 0xb4c30980fb00d2 0x220407888f312ba)) (q (w 0x171435d84170af6 0x1ad41698383059e 0x36c35e86910972 0x25ec35d438383b6) (w 0x13443f884650c9e 0xfdc23980db0d7a 0x9bc1c082a503b6 0x99c25c82cf0706))) (q (q (w 0xaf437841db92ca 0xaf632f86ca84df 0x1af2167c061001d 0x13c21c1c69105a6) (w 0x23423844b984ce 0x1ad2265c33d0c86 0x200c485451781b6 0x135c34f41db83b6)) (q (w 0x135c2d345738d26 0x6bc0d4857b89d6 0x199426b86c88b23 0x1ad22d7c61302d6) (w 0x151a32ac6c109ae 0x1cc446e45478f6a 0x11cc322465f8392 0x1f844bd856b0b36)))))) (q (q (q (q (q (w 0x76c4bb456b84fe 0x15ae133856a8c8b 0x21da137c39504dd 0x106420043958262) (w 0xc742ea8307075a 0x2140d985c10702 0x15e42b2838d096e 0x1f8427885d30b36)) (q (w 0xcbc1bc866f0716 0x1914309867108b6 0x133c334867504fe 0x19ec13381db0cfa) (w 0xde42e4430783b6 0x153c39f84b68717 0xe6c337838109a6 0x19d433e861304fe))) (q (q (w 0x1a821cdc2670cd2 0xe6a200c69309a6 0xc1c1c583b90baa 0x76c336864503b6) (w 0x1a644228402860f 0xaf4368438b8d42 0x19dc268856a8737 0x76c33486750cfa)) (q (w 0xc1e0ed866d060e 0x247220cc3790c89 0x16ac293834f033a 0x1ee433b82d30e1a) (w 0xe0414e82a9055a 0x16ec3da838d0cb6 0x13c42e8873d0b52 0x171433786730e46)))) (q (q (q (w 0x19ec26786130832 0x19a433886670cfa 0x99c18381db0c62 0x12de09f86e0871b) (w 0x11963f8846507ed 0x104430981990f45 0x99c15282ad0b82 0x13c4232864e89e3)) (q (w 0x19f4339866f09a6 0x196c1c082a503b6 0xc1c1c684190b8a 0x250439786d083b7) (w 0xe0607d85fa860f 0x76e0ed88030c89 0xe3613385330eb1 0x1a7a20cc1af1329))) (q (q (w 0x99c07744658d3a 0xe9e13383a681df 0xd6a1d1c2670745 0x99c1d2435b84ce) (w 0xe8613383a0874b 0xcda19ac2670669 0x99c199433784ce 0xade13382b68667)) (q (w 0xaea15cc2670571 0x99c28242bb84ce 0x1416133876c89e3 0x1f42293c2670e95) (w 0x99c3e7453384ce 0x1536133854c8a9f 0x172a2b5c2670fd1 0x99c26645ab84ce))))) (q (q (q (q (w 0x171613385d0899b 0x1c8a2e4c2670fc1 0x99c2e945cb84ce 0x174e133870e8ba3) (w 0x20f2322c2670e25 0x99c276465b84ce 0x1a76133870689db 0x18ba2e7c2670b9d)) (q (w 0x99c2e3462f84ce 0x1bc613386f28b8f 0x1492379c2671245 0x99c1e4452584ce) (w 0x1c1e13387e68793 0x1d3232cc2670cb1 0x99c4a6470f84ce 0x1c5e13388708e27))) (q (q (w 0x372391c26712f5 0x99c4b640dd84ce 0x129e13384a68e5f 0x25c239ec26712bd) (w 0x99c3ac473f84ce 0x1256105849484cf 0xcd237bc3790ded 0x4fc3c2474b8ae2)) (q (w 0x10c60d484308e9b 0x1aa2347c3990d1d 0x170412943998732 0x76c2ea873b0482) (w 0xee2354c92f11d2 0x11541f785d50852 0x42c1d4823f070e 0x8fe0d485c106e6)))) (q (q (q (w 0xe641cb82590795 0x1f6c30988d90d1e 0x10a422a82cb05e2 0x2041ee81fb036e) (w 0x12bc23783ad0772 0xc942ea855d0956 0x6a4243863506ea 0x1aa411f873b03b6)) (q (w 0x94c37b87731192 0x1dcc35481a90b82 0x8fe3d486f71192 0xa621bac57d095d) (w 0x242a175c2eb0896 0x14b21c3c7a90216 0xf2e085839981b6 0xf2c3d483870cd9))) (q (q (w 0xf2e02f80ee870f 0xae2011c0230cc1 0x15e41d2444b8ca2 0x1a415c44ab85b2) (w 0x15f616683a48abb 0x3ba328c7570571 0x1a3e02e85ff8bfe 0xe92354c04f0315)) (q (w 0x12e42bc46f78ac2 0x1d6626b83490742 0xae23b0c13307f5 0xe9e16983a70ac2) (w 0x214a2b0c4d90e25 0x19441e547138e22 0x7042d8465180be 0x1d5c15b45b1827e))))))) (q (q (q (q (q (q (w 0x1d8e0e081f88eaf 0x16c23b6c0a10ca1 0x9643b64791875e 0x84e1fa82128edb) (w 0x19ca3cec1c10e2d 0x25da3d1c90f0e1e 0x109438a47b99216 0x1f1e04a80ca8e2b)) (q (w 0xcda3e7c4d10d41 0x1fb42e447d18ae2 0x46408e84068faf 0x1f8617484548fbb) (w 0x22ea3f3c3f108ad 0x16742e847e98416 0x1c6c3db82c48fdb 0x1fde13c82b68f6f))) (q (q (w 0x1742160c38f0581 0x226c3d948058e8e 0x155a403c195032e 0x172a405c345068e) (w 0x173a3a5c2590e96 0xb2c1d5482588ea 0x1be636586f90d96 0x19da203c7ed080d)) (q (w 0x1f4a3f6c6bd01b6 0xc22263c187098e 0xcde19a8337063e 0x1afc066882d0c51) (w 0x18ea314c67901b6 0x1a415d463b8526 0x1afe02e85048cf3 0x18122dac5b50665)))) (q (q (q (w 0xc6a302c6c701f6 0x1b2a193c4af064e 0x18b22f2c5e511c6 0x20f633e87d3819a) (w 0x19ba050c0a101dd 0x16be33285af09ae 0x15ce2b9842d0801 0xae2332c30308a1)) (q (w 0xa8c16342d785ae 0x121421a48458592 0x186c02e80a090a7 0x1a6a050c5db0bf2) (w 0x133c2bf45db8f9e 0x33405045a78b4e 0x17d2050c0ef0a96 0x1a7a2a5c5eb09ae))) (q (q (w 0xd241d1461b899e 0x6b410682448f9f 0x21de242846a90e3 0x12aa438c10d10e1) (w 0x3e43b644ab89b2 0x1c8e26887228edb 0xe9a1d2c4d30749 0x133c41243a789b2)) (q (w 0xbae17282ea904b 0x1a2b0c0fb0ac1 0x24f244dc20d0412 0x37245bc89f09aa) (w 0x133c36148bb82c2 0x133c2fa48e38d82 0x133c33e48ef8bee 0x134431348f98cf6))))) (q (q (q (q (w 0x1141c748fb8c5a 0x23f6187846e871f 0x243e4a889310c05 0x153248ac09f0c01) (w 0x180c3678205013e 0x3140868030923b 0x8142d540c7818e 0x1a4406d8668923f)) (q (w 0x1c0e38186b49247 0x1b0a467c8cf02e5 0x134c3d2446988d2 0x11a6183857308d2) (w 0x1e9607e82d509d9 0x302498c1d109f1 0x27c1c640c18156 0x102c0c08412871b))) (q (q (w 0x250612a83ce8303 0x19da4a2c13f0c25 0x1fe40c0494d85a6 0x12242dc4181876e) (w 0x1fe610482448b73 0x157213fc27f056d 0x114330495184aa 0x11638c8377058e)) (q (w 0xdde0a8814b0799 0xaae46182ab0fb1 0xc5618683150bad 0x249a14dc29b03b5) (w 0x18d4177466192e6 0x134c2e7464b8c96 0x19d41d78672924f 0x25960b5872092bf)))) (q (q (q (w 0xc20b8c51502e1 0x1c54399451582be 0x1b6422e86a68e67 0x11761e283bf0d6e) (w 0x1bd2353c05d0be5 0x8426e46d98516 0x135c269890089bb 0x14442c80489203)) (q (w 0xfea028c06b051a 0x10f4412485982be 0x10f625c85790742 0x188430a82251231) (w 0x74c23c49198c1e 0x128c47583e70782 0x246420f847509aa 0x16cc20e85570a1a))) (q (q (w 0x18842e285c7104a 0x1c8c26a86170c1e 0x12e42dd83e788ea 0x18ac26a834f06a6) (w 0x10f443343538c3e 0x135430f83530972 0x18721a9c62b08ea 0xec432d82fd06c6)) (q (w 0xf04273831d0b12 0x171c41281d7083e 0x135430b860f0c42 0x12840a884750e46) (w 0x11d434e84d5094a 0x54425c85ba82a3 0x546315835309aa 0x7ec0cc81110489)))))) (q (q (q (q (q (w 0x9d42fc84a30892 0x88426a835707ca 0x23ac4a5844884eb 0x138428383b107be) (w 0x18841d582cb1012 0x74c08884d50c1e 0xc7c2fc87d70cb6 0x107c13a83e706a2)) (q (w 0x20942d485bb0442 0x1c8c0a884b90b8e 0xd4c315847509aa 0x74e472840c82a3) (w 0x5ac39487210bcd 0x11f428e813684eb 0x68427081290a0e 0x5ac4888275033a))) (q (q (w 0x18443e0846e84eb 0xaac31a825285fb 0xed41b4829a8557 0x2114129429b855a) (w 0x1161328044863b 0x121c19e88fd095d 0xd4e1298351861a 0x94a18ec2650639)) (q (w 0xf4c26543578906 0x2341a143638676 0xd0e235846f07a6 0x24b21e0c8570f4d) (w 0x8141c641098212 0xf9e43a83aa87cb 0x256a20ec09f0d1d 0xc84184441f8c76)))) (q (q (q (w 0x13c42ce86ac887b 0x27c13344498ba2 0x9e437b82b688f3 0x8140fb448386be) (w 0x9de38a8276894b 0x142c0de82ff08c5 0x16942d085a309b6 0x5e40a7843f0846)) (q (w 0x19641398037002a 0x133429087fb032e 0x17243c585d10e22 0xde1d78407053e) (w 0x6f6195832508dd 0x1802022c2e50089 0xde43d485f9019e 0xbfe3d481da819f))) (q (q (w 0x17e02f844b0795 0xe821e5c8ad0c51 0x5ac1e443a1859a 0x6e40df82748847) (w 0x108c290859d0382 0x18a20dfc4cd0ba2 0x10b430442758cc6 0x10fe26b84d90c16)) (q (w 0x1832225c82d121d 0x138221fc4d3087e 0x10fc30144d583ae 0x17d407e86ce887f) (w 0x7b610581ec8a17 0x255a2d0c68f0bd5 0x13c439284f1019a 0x250c26c83d48b47))))) (q (q (q (q (w 0xf5630985af085a 0x2402287c50f0c51 0xde42a045a589b2 0x16be33a85a50d92) (w 0xf5433784d312dd 0x14b21eac5af02d6 0x19dc1f3866d06f2 0x5ac1ea896f09a2)) (q (w 0xdcc1ea452d8b5e 0x186c350452d8a5a 0x17dc26885f28bcf 0x13ac269857e8bf3) (w 0x1b5c26886dc8c13 0x14b41c383d48c37 0x1b1c26986e487ab 0x1834267860a8a5b))) (q (q (w 0x19663ad81110c6b 0x1a762fb84d30bd5 0x239a2d2c5a50d91 0x12b2356c7210dfa) (w 0x12ba36bc6ad07ba 0x1d6c304820b03c6 0x10fa37bc1a9035e 0x274120809f018a)) (q (w 0x10b42bd81dd03c2 0x1bf60d781a90dee 0xf542fa850b0d1d 0x71c49a450b885a) (w 0xf642c583bd018a 0x132422685a107ae 0x7840f181dd0482 0x14bc09f876b0272)))) (q (q (q (w 0x1bf428584d7036e 0x6bc0d4842d0af6 0x6640d983d50dee 0x113414d83ea83c3) (w 0x4fc3b581e10992 0x78c37e852f0272 0xf5437b842d0af6 0x6a40d78199036e)) (q (w 0x13241da83aa83c3 0x6bc12085bf03c6 0x1c8214dc1e10352 0x169c0a985970f02) (w 0xf540fd81dd11d2 0x6a40d78199036e 0x36c1f388e2876b 0x12bc1c383eb91f2))) (q (q (w 0x7843c4829b076a 0x23ea0f0c1af0352 0x20442f80f506f2 0x24428f833d0a06) (w 0x1740e48193011a 0xc1c0cc85f9128e 0x90411e88df05da 0x7841ea826f060e)) (q (w 0x1d741bd88b6847b 0x10d40f181cb10a6 0x1ee20f0c1e1047a 0x1c5a11ec3691006) (w 0x3c4477865900ba 0x95435142418226 0x105429684a9080a 0x1f842ce87d907ba)))))))) (q (q (q (q (q (q (q (w 0x1a7429882e90e02 0x1a402e81f50802 0xc1c38b809f00b6 0x192c2aa41f58eb6) (w 0x10fc09f81f50a5a 0x77410887830396 0x16940db83d503f6 0x78411e83070eb6)) (q (w 0x248423383bc83eb 0x73419e429b82a6 0x2740548081095e 0x7d414d852d0e9a) (w 0x1d6c18381b707aa 0x163420241cd847a 0x95413c813f079e 0xb1420a83dd0a5a))) (q (q (w 0x1f8438087d9058e 0x174200869d05d2 0x1d6c0e6805b00d2 0x7841ea83070b4a) (w 0xe1c1d541cd847a 0x7a0fac8d903c3 0x914163815b0422 0x17e408982e700fa)) (q (w 0x9bc034805d0bb6 0x1ee200fc1f500b6 0x56e3d4807d86f2 0x7d62ff80cd0f65) (w 0x7d20e6c15b0399 0x17e402e85f901ea 0x2a41bc88fb05da 0x9bc46f833d0102)))) (q (q (q (w 0x2441b982370476 0x7341ea8611011a 0x1b9426886e083eb 0x8fc22d81ca8477) (w 0x8f60fa81cd03be 0xbb607881110141 0xbb406187db0141 0x9540ab84670686)) (q (w 0xb9446c85e70aba 0x249422a85150596 0x1594281876f1166 0x22410f85430a8a) (w 0x23e4002808d0122 0x61c11786110396 0x8840db83d50b4e 0x8f40fa81cd03be))) (q (q (w 0x18440488820800b 0x140e689730772 0x77c0e5823d03ea 0x1b5c2cb4005839a) (w 0x23fc3c4823f0536 0x90c0c181af0b4e 0x77c1ea80050332 0x32002c1f5039a)) (q (w 0xdcc00240a1835e 0x2842638454800b 0x7340ef82310c22 0x1f840c386088143) (w 0x100434e81b30362 0x30e3ad806900ba 0x1742b982e90a95 0x30c21680a100d2))))) (q (q (q (q (w 0x28600281cd03be 0x60e33784d70cf5 0x242c1c2885f0101 0xf5410f85450a06) (w 0x6c60db81cd0442 0x243c476820d101d 0x2240c181b101e2 0x18440e5857b011a)) (q (w 0x77c1198231085a 0x2260508005039a 0x8d409f86b30a59 0x6c63ad82210a7e) (w 0x7d633784d30cf9 0x8bc29689730c11 0x7d429f81b1027e 0x8840db80a10112))) (q (q (w 0x142d281cd03be 0xee41f988e88113 0x72c048848510ee 0x1d7418382310c22) (w 0x734002808903be 0x54c3f483bc800b 0x14d4136408987de 0x173420140918a42)) (q (w 0x2442c9859f0ff6 0x18a41d781f50382 0x24609f85a507aa 0xadc040866308d1) (w 0xb8402e8401072e 0x6ac218869d0596 0x175c45e84890c12 0xee43ad800508da)))) (q (q (q (w 0x17434e40a1878e 0x148430481970356 0x175c45e85690912 0x141ea80a108da) (w 0xf1c1dc813f0eb6 0x134c30f40918122 0x27c28241b18c5a 0x18a20e5c43f0b16)) (q (w 0x7b423984890f22 0x3340d881cb012e 0x1a74304805d03ea 0x6640d781b30352) (w 0x141ea813f0122 0xef2048c75b0b4a 0x54c04486610556 0x8bc45e86088113))) (q (q (w 0x4fc06180dd121e 0x1d6c044852d0122 0x72e21f809f07aa 0x6c60fa80cd0361) (w 0x6cc2c541cd8456 0x73406181cb01ba 0x24409f843f013e 0xf543ad80890a5a)) (q (w 0x8440f584ae8397 0x22429680910396 0xf743fd41cb8eb6 0x8e405088b30c52) (w 0x147c2b3851b0f6a 0x2440e580c3032e 0x1d6c044852d027e 0x11b2044c3d50b4a)))))) (q (q (q (q (q (w 0x87c0e08629122e 0x1740cb85190e82 0xf5447788f9027e 0xf1c1dc8221000a) (w 0x237c22d8374800b 0x22411b8005047e 0x1b9426786e2800b 0x7ac0f284ae8123)) (q (w 0x11641fa85968143 0x188c20a82cb045e 0x18406886a504fe 0x1674050873b0d2e) (w 0x1ae410f85430aca 0x19cc36f83e70382 0x116c1de81530bde 0x8841ea8387047e))) (q (q (w 0x24f2050c089000a 0x238a061c5a70456 0x18ac18180d106c2 0x30c0c3822f08aa) (w 0x244044897311f2 0x30e05084cf000a 0x23e20e5c10b1275 0x8bc2d341cd8fa6)) (q (w 0x25cc06181cd0456 0x1600280a10122 0x22400284c71249 0x2861c38088800b) (w 0xde449e84cf0399 0x17ea0e6c0890187 0x13a442881f7013e 0x8fc1ea81970a36)))) (q (q (q (w 0x3341bc862283cb 0x79409f81ed8ce6 0x84422d83bd02a6 0x9140fd81cd047e) (w 0x224002801f0142 0xef40a981ec800b 0x7e044823f08b6 0x237c33240a1827e)) (q (w 0x12d42d841538416 0x10540a9857f114e 0xebc356840307ba 0x64428c859b047e) (w 0x6bc05085af003e 0x1404481990352 0x11c4314400587aa 0x22400280c2803f))) (q (q (w 0x15ea044c373000b 0x1952050c231045a 0x60c216836901b6 0x160448005085a) (w 0x19ba044c1b31249 0x187a061c67709b2 0x19da0a9c62709b2 0x23ec41e80cd09a2)) (q (w 0x14183810b039b 0x7b60bd821e83cb 0x54a11bc05d0bf1 0x30c4018153819a) (w 0x8f61b980050473 0x792121c48d1265 0x3e420e41e5847a 0x79449681cc84ff))))) (q (q (q (q (w 0x73611e8005060e 0x8443e288df04a5 0x1d0444883188537 0x1a2437784fd027a) (w 0x1ecc07780dd0c9a 0x3e40cf81a30336 0xa6c37d827f013e 0x7940e685f9046e)) (q (w 0x8f4137861b060e 0xc62002c3d5000a 0x1d0406e8891027a 0x1a2432680ef09fa) (w 0xedc1f6823a839b 0x16242cc81d30766 0x7ec31484e7048a 0x7e40fb81c10372))) (q (q (w 0x1bbc0e68161031a 0x68c0cd87b30c9a 0x141fe8199033e 0x13a42fc861b0936) (w 0x8dc07784ff0f6a 0xbd414e804a839b 0x237c27982df09ea 0x149c0fd81fd0756)) (q (w 0x1be41138075019a 0x186c1ce84d10d12 0x65409d811909ee 0x8dc07785010e8e) (w 0x73413f816902c6 0x12e2fc809f01f2 0x89c29381fd0631 0x186c0b1804b0d1a)))) (q (q (q (w 0x4f409d827f0232 0x14043a381cd032a 0x3e404f823701de 0x134433e404b8bf2) (w 0x33447d40758cee 0x1bec03a804b125a 0xbac1e0404b86e6 0x116c3fe83bb0756)) (q (w 0x10b411f87a906f2 0x12e1c380050096 0x1afa03ac7b30c5d 0x23bc0e6c09f01f2) (w 0x79613781990366 0x96c237830d0101 0x7ac0e0817b0c52 0x13a412281f903be))) (q (q (w 0x7ec12381690db6 0x194406e83e509fe 0x67c0cd8479071a 0x179c47781cd01f2) (w 0xb94178830311b2 0x27c0f283ab0596 0x12c137863511f2 0x24412a88ac844f)) (q (w 0xac1e681450032 0x5ec31483b30022 0xf7447c81690382 0x139c2c483a908ae) (w 0x7dc102868b0db6 0x46427487b503f2 0x67c0cd80dd09fe 0x17404f81e501de))))))) (q (q (q (q (q (q (w 0x3c408988ef039a 0xff41378635044e 0xdcc0e7804b000a 0xae3ce88f88033) (w 0xaa07fc62d01fe 0x23bc31a820501f2 0x18a4089c04b0112 0x7961db88cc833f)) (q (w 0x12c09f8091033e 0x7820cfc005026a 0x23bc0cf80610eaa 0x133c21d804b0112) (w 0x7863aa83aa833f 0x18447782f10755 0xe1c21d804b03c2 0xedc2eb884c83c3))) (q (q (w 0x9040db802b0c52 0x4fc048800501e2 0xedc2ea884c844f 0xde407f88ee846f) (w 0x8dc31483ab05e2 0x8140cf81e1044e 0x24431a8005099e 0xdcc0258019027e)) (q (w 0x18ac06688f88033 0x12c1b9801906f2 0x3fe1b9826e8033 0x72a00cc04b0032) (w 0x9e443e86290226 0x11e42808565056e 0x22d431a824501e2 0x184165821511f2)))) (q (q (q (w 0x6a422a82e50bce 0x169c214808911de 0xdcc13780050032 0x1d5c23c41138096) (w 0x18d43ba87db04f2 0x10a40d484550596 0x23bc030826f000a 0xb942f38113045e)) (q (w 0x6a4214808908aa 0x641b9826f0b4e 0x1b6a00cc04b000a 0x8d2030c6dd099e) (w 0x64098813306f2 0x2441db88a88113 0x1c5c3b68629036e 0xb940fd85e70056))) (q (q (w 0x3e41d582450596 0xe1c137849111de 0x18d4044805d0102 0x640d7849111de) (w 0xae025800504de 0x141c2cc81c10445 0x81427084e711f2 0x7e40cd811903fa)) (q (w 0x4fc0e680dd03ee 0x9bc21d800507fa 0x13fc3da84e900c2 0x3e402e809f01de) (w 0x23c0a180ae80c3 0x9541a0833b07b2 0x11416585e70ca2 0x18404887e707e2))))) (q (q (q (q (w 0x23bc04f80f90056 0x9bc31a81af0922 0xdcc00c81470096 0x6408883ea8033) (w 0x44414d837301fe 0x1c2c20840198032 0x13141228159118a 0x6418384930982)) (q (w 0xae257832b000a 0x102c30488c90775 0x94c21382a5030a 0xac2168773067e) (w 0x12bc00280190656 0x23241dd88cc8057 0x12541294045826a 0x84401588388097))) (q (q (w 0x640a980c28057 0x6c2030c02b0206 0xac0818061085a 0xba42b9402b8032) (w 0x6402e80690d3a 0x1c4443c88a080c3 0x7e43a6853102c2 0x18a2044c13f000a)) (q (w 0x6dc0e08091837a 0x14b41ee80610112 0x230c22a845304a6 0x12c30481a90852) (w 0x27c0fa8773000a 0x64015843f085a 0x155445d84108113 0x10c40d582a300c2)))) (q (q (q (w 0xf1c09f80450c12 0x10fc216809f0ee6 0x109c12880190056 0x1eea015c0050112) (w 0x14b4030c83107de 0x10b404482510056 0xc1a015c019000a 0xae00c802b0472)) (q (w 0x27405483410101 0x152c0cc88ed0d1e 0xf4c40182770366 0x10440b087330e6e) (w 0x231c1958253054a 0x1d7421289530142 0x1400c802b0eb6 0x9dc0d488cc8113))) (q (q (w 0xac3ad875d084a 0x143cd80050032 0x64015875b0eba 0x187c26b862a8143) (w 0x1952061c02b0032 0x30c0c1836901a2 0x64015875b0466 0x9dc43985908187)) (q (w 0x22405083bb0186 0xac3ae875b084a 0x1630980050032 0x21641fd815d0195) (w 0xae00287868033 0x46408d81170f09 0x28613d82b68113 0x30e40a848f0501)))))) (q (q (q (q (q (w 0x18a206ec2cf0c71 0x1e542fe40f98ea6 0x87a07fc09d013e 0x63c2cc84e1024e) (w 0x220c144814b027e 0x1a6c07f88f503f2 0x19433f86950c6e 0x82c24d81cf00d2)) (q (w 0x252425c85a90382 0x133427785c509d2 0x1a444e40ff800a 0x27c39e40ff81fe) (w 0x41c08680690bfa 0x18a40d980ff01e2 0x210c25840ff800a 0x3fe07f88968227))) (q (q (w 0x18a208dc3130c51 0x12243144127838e 0x54e24686288287 0x18a20c1c46d0c51) (w 0x11bc314418588d6 0x67e1db86288337 0xc6a0d5c45b0779 0x141d141b188b6)) (q (w 0x71e00284a0837b 0x18a20e5c0050945 0xc4431441cd861a 0x7d618b862883c3) (w 0x110a0fec005088d 0x1425f4215800a 0x89e00284448447 0x12f211bc0050975)))) (q (q (q (w 0x121c3144239800a 0x8f600284f08477 0xeea11fc7b10c51 0x14299424188b6) (w 0x9de3e4862884df 0x15aa13dc0050a99 0x14227427f800a 0xa7640a86288537)) (q (w 0x18a2155c45b1019 0x1425c42cf9032 0xbae00285aa85cb 0x1332176c00507d1) (w 0x142e242f1800a 0xc1e00285c88607 0x1742186c0050b95 0x17543144311800a))) (q (q (w 0xc5e2eb86288627 0x18a218cc8170c51 0x142e9431b8d9a 0xd0e22d888c8657) (w 0x196a1b0c0050c89 0x1444c4375800a 0xe1e452862886f7 0x13b21c6c7050c51)) (q (w 0x208c3144397800a 0xea600285ce8747 0x18a21dac6430c51 0xe1431441238246) (w 0xe4e0028392870b 0x18a21dbc0050a49 0x20c431443bb9022 0xf0600283c8877b))))) (q (q (q (q (w 0x18a21e4c0050e1d 0x1425342818502 0xf96002887e87ab 0x18a21f4c0050e79) (w 0x264c31443eb8916 0x76e0ed862887df 0x18a21f9c0050a39 0x116c23243f58996)) (q (w 0x1006002857c87f7 0x1e8a202c92f0c51 0x2324314440b800a 0x109622d8496883b) (w 0x18a2218c0051009 0x143a54435915e 0x101e0028406887f 0xc9a221c0050f9d))) (q (q (w 0x143eb432788b6 0xc8e1918628888b 0x18a20c0c1810c51 0x1448f44478b72) (w 0x113e002891c889b 0x1e9217ec2fd0c51 0xd5c3144459800a 0xd4e1a9862886af)) (q (w 0x18a222ec45b08b9 0xc54314435186a2 0x11964c08628862b 0x11221b1c3630c51) (w 0x142414449800a 0xde002803688cf 0xe8217fc2ff0c51 0x1421143a1800a)))) (q (q (q (w 0x6fe00281be8847 0x18a2002c0050b45 0x90c314446990e6 0x7960f286288487) (w 0x3fa061c0c30c51 0xebc43040ff88b6 0xd24360445b8622 0x1c4c188446b8d6a)) (q (w 0x11b612a86bb0e56 0xd8633a83610ce5 0x1dfa1efc3df0ff5 0x239c339446f80b6) (w 0x70413d44718cea 0x120e07b862488f3 0xe461c8856f0605 0x8f2242c1b70335))) (q (q (w 0x42c449448780b6 0x122e38f82f08913 0x2422082c1051125 0x10be118842f0352) (w 0x88a246c05d0791 0xb406544218842 0x834005402d9136 0x57c065448f8412)) (q (w 0x1d0c07e800e8923 0x124e4608144801f 0x125e30e80f70d69 0x3dc250c0cd0cdd) (w 0x8a40bb81928947 0x117a114c21b03ae 0x58c158c3b10562 0x1524114821f076e)))))))))) (q (q (q (q (w 0x4fc09e84e30b0e 0x7e406b80eb01a6 0x14d429081c104f6 0xc0c2d982f109de) (w 0x185430980e981d2 0x12cc251860f0c2e 0xe12253c3730453 0x9d618d8275011a)) (q (w 0xc4218dc4730909 0x4441f344858aca 0x1b04102854e87cf 0x12a605183910d86) (w 0x11d42a781ef0889 0x183430583010722 0x16cc18141ef8c02 0x12e646a8692896b))) (q (q (w 0x1eb425dc751060d 0x12fe20b845a897b 0x261a246c1a30919 0x1c6c16144c18e3a) (w 0x1f4418642c380d6 0x17bc47385f0898b 0x9c1ae82c88993 0x9e04780b10042)) (q (w 0x22c21aec1a30d7d 0x94a013c08f004e 0x73419c871b10c6 0x3f42f444cb804e) (w 0x1df407e835c899b 0x10421aec5e90d7a 0x1d7c37f829710d6 0x132c19c81cd00de)))) (q (q (w 0x18ca267c027015a 0xa5c268c63f01b6 0x23c05684cf0592 0xd72267c0270672) (w 0x162c03a870301b6 0xf2c265809d0c26 0x73419c82e1004a 0x23c26780af0e32)) (w 0x121c1634075804e 0x132e19282aa86bb 0x1d6013833900ea 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222849156487367541195234426886),(2,702640709861376022),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,8264798949741574537249),(12,9150666052574349828244),(13,62870636630567371377090700),(15,124258908258418),(17,1040449725315276938),(19,117661905838231),(20,127558852821160),(21,43433863675926),(22,6346400621419037859975),(25,1139539913509396685),(27,1382802750310584181911351040286974821047517218),(34,1121526065359798453),(37,16711778485),(40,936862535705043083),(44,5111721883152100232447106416279697),(47,100955858443749603603120145),(48,9298280541963752890580),(54,1040445877024596103),(56,13825605775),(57,13577312604388663763017),(58,8670978640820949344407),(61,72845455256526777952116878),(62,1843418),(64,1753174),(67,64079857652130375701569672),(68,25840872243214),(72,14295646322),(77,14698512541),(80,454633859402235799525011484646539853447182),(96,64986551913254707258335368),(97,76171477279255118063509618),(99,6789158507985220305030),(103,15100739608),(110,62265066808017147323080719),(116,307043888795324184712236507164),(119,157232310435854),(124,1062978720179241074),(127,75263233144817881511747599),(130,123708950945945),(132,15100780689),(137,13208990254245236752422),(138,80273610948643),(141,120410953375858),(143,98967590600871),(144,94018043199622),(145,128107803238514),(146,124804368777350),(147,99517816004722),(148,14905419600110310195234),(149,92918531571846),(150,95117554827398),(151,99515601338502),(155,194621209362531),(160,10847144907794660253702),(161,136905640812658),(162,11275657350),(168,9150287690829002579996),(169,139104664068210),(171,127008761233542),(173,225),(182,2170465435547780508135207559380998),(183,13355924648406880313355),(184,14905446625006609326090),(185,11544125578),(189,247607957310045204831870730246),(192,9187537021626939244658),(193,134155586650226),(194,134155586912370),(196,9298240006266356580493),(205,134154512908402),(207,129208120270962),(213,15705333875),(216,981901281160478835),(222,193520556769312),(223,309519165923802810023391125538),(226,11289920815357093109778),(227,1693419988130267224),(228,12081062034),(229,1693419988130267192),(230,118211795902578),(233,9298240006267967348906),(237,119861197521010),(240,120410819158130),(242,1062978720179257458),(246,52174227238944534428395219739197128710),(247,623996741244112792066540101656),(250,118211661160562),(254,1657386792527724592),(265,136905372278937),(266,1657386792527921232),(267,1751936541212729354),(273,208915598770236),(275,1657386792527921200),(276,1139533861496971297),(283,1711436585663037500),(284,208915598835772),(285,136905641074802),(286,2147663886),(287,120410953302130),(288,15436898419),(289,1139542662825025650),(295,14794739153262386675778),(303,12027664488512367419398),(304,2068998919981883390543564107759622),(305,12027736550504451858438),(307,1288072927291637782),(310,11438341440278333046822),(311,6510280736),(312,8671005666816961405067),(314,124259512541298),(315,124259512524914),(317,3758506006),(319,66526292361241),(320,1099007517198532722),(322,262473514573395310948597170186),(323,12175328519691929477130),(324,1751936542890541062),(332,8707921672962785788108),(333,5906292806),(334,76171477279255118197964914),(341,981902930495455347),(344,67133519155187911042231414372339908647),(347,1504246261309063182),(348,1504246261309030414),(349,1504245711217672206),(350,8855491120847081283680),(352,120410416431302),(353,7822351843439678726283),(359,1139534964968824946),(363,12322933991431280402446),(367,123709286916303),(368,132505379938511),(370,413),(373,66528238829624),(374,931039717331005828323848421448),(375,132505379938449),(376,432),(380,2028466291749516060052333485178886),(382,1117008168993570930),(383,123709488218226),(385,420),(386,12470404365078758055954),(387,416),(388,12470512453668838203410),(390,428),(391,12416606359),(392,424),(393,15168348274),(394,8338896712343852466290),(395,124259109585010),(396,1062978720179503218),(397,115456573587507),(398,1040449725651345550),(401,1121520566325100658),(403,9187460449436949430387),(405,53332220182560),(409,1540279456911474710),(410,1540279456911376406),(411,846853145309220564801958363154),(415,136905372786872),(417,16443220083),(424,136903627808882),(425,136903627735154),(426,1117015867252736089),(427,9187518998432873807986),(429,190221619183690),(430,936862535234355222),(432,8634112117636982063142),(433,1049465721200459890),(436,2072795),(441,2072801),(442,63779392733266),(443,1612345298024603689),(444,1843357),(445,13577312602188029493265),(448,83569393745953),(449,8855419053355559501905),(450,120410952876146),(451,9298276030114096889970),(453,896344759624742151614636867626),(454,8671014676764995207282),(455,120410550165643),(456,517963990832963606),(457,409871001766641678),(458,9298244509318174343337),(459,6510215200),(460,1278043),(461,9298240005718076661856),(464,1585320401054589005),(465,124259244089458),(466,1585335794821365792),(467,34155733468823776454246414),(468,8389558380),(472,194620672491619),(473,194621209395299),(474,124258907996274),(475,481918149437308975),(476,15705358563),(477,1062978720179298418),(478,1121528814138876018),(480,309515235402071392052769538082),(484,56628070440974),(485,1058472919313989746),(490,66527433523256),(495,108203325485551235583762470),(496,12322934001327489499150),(498,1711436585125765149),(499,132506252435609),(500,927827288299667478),(501,1139528917520367730),(502,891425031574052344718489354278),(503,8302003222002040750194),(505,56628003291150),(506,124259244064882),(507,136905574187238),(508,1121520016703496399),(509,9298276019114752237646),(512,1585320400450592800),(514,8043744285425212391538),(515,58830449360938),(517,11142887389280432676878),(524,132503232192683),(526,16711590002),(527,129207784661199),(528,1711436583045398573),(529,309517352276665844811470069794),(530,1135041810433212531),(534,16980582641),(535,16980517037),(536,303),(538,1058473471284396146),(542,12470525977662262501394),(543,463919145969901590),(545,1585333595798167584),(546,63779392602162),(547,136904365744242),(548,62871780058454819286024214),(549,123160000397345),(550,66528238829593),(551,1117015863091527730),(556,6510206993),(557,517973337956999210),(558,1666451723256750181),(562,118211795402866),(563,66196436693305054948753422),(564,1139540460714762354),(565,9150593986729276547159),(566,579421832480575292013311377494),(567,113812741693455),(568,108207494967626950399967279),(572,63225878478870),(574,14942159963120948363279),(576,2535600817311215543840439949131810),(577,1053928081825996833),(578,335),(579,9596829718),(580,15101190301),(581,287),(582,62129319567377),(583,101716369547403),(584,8597011493599558443156),(585,103365301502086),(586,16711852213),(587,1008926173768138785),(590,1058459725644046478),(592,15033171997),(593,15032655901),(594,1396182407488675862),(595,139098690838561),(596,76171477202630144535748633),(597,1855545175393804320),(602,371),(603,1080990361922691111),(604,8265105228602035347534),(605,381),(606,68727060914236),(607,4612203994514123972650),(608,1085484072321990795),(609,14430126103),(610,47834259308566),(611,15906717885),(612,886435798774930588116126654480),(613,981902930428346483),(614,981863890114265121),(616,119856566452358),(618,117269494126184688160931874),(621,14351864145614343323654),(622,114363102060679),(623,14499438098204019736582),(624,14315123789751604543522),(625,14942159955973048975366),(626,15089733908562725388294),(628,3449143),(629,1008905284121591904),(631,3547451),(636,34456821090472030252384262),(637,3383583),(641,3514655),(644,297135834677144667480610062360),(646,14942313105852063088706),(647,139104932528242),(651,123159932829755),(656,3547439),(660,11326751249810657181730),(661,13208332681419566997551),(666,3547447),(668,14315123807345938333762),(672,128653330300987),(675,1896072074549051439),(680,80273610948709),(681,1035908187906162790),(683,15052993570294320398402),(686,1504246261309030447),(688,62128917241881),(689,13355929156955920621615),(691,3514703),(696,3514711),(698,3514715),(699,98967925956720),(704,170430141235250),(706,810742502202245148),(709,123155504037921),(711,563003285842821152),(717,3416427),(718,3481963),(726,1053922586415644778),(729,3449203),(730,35063091916325800731099158),(731,127006881923177),(734,1728715),(736,16174915760),(739,68727597850684),(748,136355616964813),(751,8634058125577939419334),(754,1080987069696835665),(770,1035951069798907937),(776,12685041810),(777,46),(793,80273610948666),(797,1058470171944542347),(799,981864992377716826),(803,12507189738243388162054),(807,1135039063265132746),(815,6604655040650330390664),(821,1117015867252219962),(828,1504245711217672239),(832,11585037196439035723823),(851,1080943082922696719),(852,71333560125763489681776779),(855,9297861641219789971484),(856,127558852329543),(876,1058470171139219594),(888,28455182449),(889,563012083009732650),(890,129207784521866),(896,132506722099345),(897,15034171488),(899,940940819941246109653683413072),(900,15436824678),(901,1736907),(902,62128917250127),(904,3481959),(909,116562259992721),(911,3547423),(912,1360143715536330794),(913,68727262290027),(915,657601420891938867),(916,11142315338119512449038),(918,1135043461982617785),(919,10552519474048621871126),(920,12416606354),(922,7490080713748104462364),(924,103914385932346),(927,10552519508133482332182),(930,14429634643),(932,170436717756438),(935,16980336852),(936,3416445),(940,66526963753040),(944,136355549880501),(945,1396179110363185174),(946,13208413754460270542886),(947,1040455773166624934),(948,120410416431246),(952,15436316774),(953,16712081577),(954,129206173802669),(955,98967590625448),(956,136351858401432),(957,6494024117452704669832),(958,1035947767102824487),(965,3416435),(966,1040455773166624902),(967,11142315338119445266446),(969,13651153631026661179442),(970,6789217058629136621718),(971,1058466322848465038),(972,129207784038539),(975,1058472920455184591),(976,1666395090623021115),(980,1843419),(981,129207314825423),(983,14462706768234112671750),(985,1080943079298834479),(986,3449191),(987,986404880519405710),(988,1786012),(990,6789163015433339715729),(991,16711614569),(993,779210707002622091),(994,15101173920),(995,7859141725702904242312),(997,1058466322915647686),(998,14698561741),(1002,132506990739625),(1005,85772108693537),(1006,199018785882147),(1007,12987052816778052313120),(1008,1085497266461343889),(1009,55616491349509745386070151),(1010,188022394642514),(1013,14430126215),(1014,16107913328),(1015,238047623168022),(1016,126458267320526),(1017,14430126151),(1018,1896072624640639046),(1019,1504313881341321230),(1020,846776247560437913),(1023,1062978718568915083),(1024,127008023134415),(1025,2072733),(1027,91282754871981364071415822),(1029,123314123386405015691821122),(1033,132506722107537),(1037,1085496717980950733),(1038,103915124400267),(1039,14429634631),(1043,127008022642823),(1044,13577366650333038387277),(1045,1666466566462398514),(1046,1794205),(1047,16712106041),(1049,132506990739601),(1050,1085496717980852429),(1051,6973698010165114249352),(1052,16712007833),(1053,16711360617),(1055,14698520659),(1056,127008761233513),(1059,132505043869801),(1060,170430141235238),(1061,13651108582384393183291),(1062,132507057873108),(1063,136904768422005),(1064,1396179110363332646),(1066,1139547611030405333),(1068,136355549880457),(1069,1008926727349207068),(1070,1711436585998639164),(1071,157236001505294),(1074,132506990731433),(1076,136904701190297),(1078,1067467474789310662),(1079,29922832695026112912244742),(1080,103365435662481),(1082,132506252435665),(1085,116009685147786),(1088,1585329197751590944),(1089,1842008535437950982),(1090,1824007881293578246),(1091,127008023109782),(1092,1135030261869674529),(1093,1044962121573064870),(1095,1035951066040360999),(1096,1414199006430928938),(1097,123708950970525),(1098,129207784546474),(1099,113259361722383),(1102,13825704014),(1103,16107405424),(1105,123705595469969),(1107,98967590600762),(1109,9298244509318241452204),(1112,119861130453138),(1113,9298244509318241558704),(1116,224308023312483),(1118,9298280541963685331113),(1119,13577348635934797389872),(1122,98967926169768),(1125,85768417001505),(1126,129758144512172),(1127,98968060395691),(1128,127008761233547),(1129,1116976276444995642),(1131,8634085150470546735193),(1133,129207314800782),(1134,6789217058629136621704),(1135,16711852216),(1136,9150666051479267508390),(1140,124806650757288),(1142,123155772473377),(1144,9298240006267967250602),(1145,16711999657),(1146,1396179110363332630),(1147,8264992619920727711840),(1151,1053941280395296874),(1153,927840490828922958),(1154,1035941169227751463),(1155,15705260138),(1158,1008919572671488015),(1159,123155772538913),(1161,55616786528941771397922950),(1162,119856968712215),(1165,13208413754460270772271),(1169,14631419982),(1171,68727262249057),(1172,1085496716705767594),(1173,1085496717511073962),(1174,123705796829329),(1176,34456821090474779031453702),(1179,9150666051479267508358),(1180,8892398123648451748008),(1183,79171347234849),(1184,1612398074985766950),(1186,843815),(1188,113253590360079),(1190,1080917242319331386),(1191,981883686357368922),(1192,1504311682318065711),(1194,16644784248),(1195,79168729899023),(1196,101166680875153),(1198,981888633891168346),(1199,1053968764360220730),(1200,1139543212648317100),(1201,923331391629918347),(1202,11142315362309506465839),(1203,16913219708),(1205,14630912016),(1210,6789194545029046280331),(1214,963853889651286074),(1215,100949475365906288218857486),(1217,6936682920978861400204),(1218,203417369329699),(1219,1085484072322023622),(1221,129207314800838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209577,get4 s2209577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a267c0fb0c01 0x104a1c7c7cb071e 0x841c78121024a 0x23c03a87970526) (w 0x118a03ac0270672 0x16b42a983af0e4e 0x49604782f70042 0x1d9c18185b30592)) (q (w 0x1d408d81ab10f6 0x17d2149c0270672 0xf7c1ee8375109e 0x12342f884c9075e) (w 0xdd609f83030f6a 0x1b2c35380fd01dd 0x1d241ba438f8be6 0xdd61788535027e))) (q (q (w 0x1b1c07e805d0479 0xe3c1ba83af8bde 0x1e34186850306eb 0xa4c00182c30c26) (w 0xce417b809d130e 0x9c08d81ab0616 0xdd4309429380ea 0xc3428182f7013a)) (q (w 0xa4c14a887b0ece 0x9c08d80750356 0xb1c007848686eb 0x2741ba82e109ba) (w 0xa541858339011e 0xb1a1bac0270526 0x1c6c18185b3024a 0x1d9c185833906ea)))) (q (q (q (w 0x6ac149829510f6 0x496013811b00ea 0x132a011c0230639 0xa4e01381250672) (w 0x184a161c5bd0585 0x2741ae431d8e5e 0x184c245872e86bb 0x2741ae871b06eb)) (q (w 0xce414981cd024a 0x6fc2fb435d804e 0x178c2f685dd0be2 0x1ca433744138bc2) (w 0x3f402e81a30d92 0x140c290838f12d6 0xb0c309830d05e2 0x130403a8125013a))) (q (q (w 0x9c19c8293039a 0x2b42c542c386ba 0x2741ba400f801e 0x9c161800f024a) (w 0xce4163400f811e 0xa4c0e6800f0e36 0x5ac319400f804e 0x842d6855307e6)) (q (w 0x23c309800f00b6 0x734161802300ea 0x1ba007c0270526 0x8405783ab021e) (w 0x1ba011c08f001e 0x3c010802305ce 0x8c2de82c88047 0xb7a011c0270672))))) (q (q (q (q (w 0x2bc08883ab064a 0x3c04780230006 0x1b2c0d18964801f 0x1b242f586c70cde) (w 0x8e17883970a42 0xd7a013c2dd096d 0x3c19d406f852a 0x11b406d847080eb)) (q (w 0x102c0cc845707ba 0xc0c17887b50a42 0xafc02d82410f32 0x43e17e80e6811f) (w 0x24a412983530132 0xf404783f50772 0x1bc081832f0086 0x40c087403d9002))) (q (q (w 0x23e2a383028087 0x184c1fa83ad0e12 0x70449f866e821f 0xebc397813f03f2) (w 0xc0c274830d0a06 0xb14174810f0223 0x1bc3098489007a 0x19ea01ec2551002)) (q (w 0x70441c86770eca 0x4fc1e781f907ba 0xc0c3da84e90e12 0x200412a8613013a) (w 0x2c4057800f00de 0x197c0cd410f8006 0xcb405c80970932 0x26402140b981ce)))) (q (q (q (w 0x66c119822b0932 0x1fd418140438c22 0x10c41c83dd0e12 0xfe01f81888087) (w 0x1ffa021c2330086 0xfc05c8353055a 0x3c40083f50772 0xeb41dc80431006)) (q (w 0x27401e810f07ea 0x3c03788010206 0x2c4057807504aa 0x43c19d403d8006) (w 0xf414b83b907ea 0xc058800f1002 0x2c24887d4807f 0x8ac11784c7091e))) (q (q (w 0xfc129809901ce 0xf414b828d0082 0xf600180af0206 0xc3449185670571) (w 0xcec12a8613112e 0x32c01785e5007f 0xde4247800b0362 0x39c115822f03b6)) (q (w 0x40c128805506de 0x94c192803e8083 0x2bc01e80b10082 0xde42f2882d0006) (w 0xc057803d005e 0x1060d881da807f 0x39c029804d0369 0x2f401f8975103a)))))) (q (q (q (q (q (w 0xfe00180af0206 0xfc06587c3091d 0xfe00180af0206 0x2564038870b0091) (w 0x40c122805302fa 0x94c02a89628087 0xbc4290819302c2 0x21c43098071112e)) (q (w 0x9140cc80430016 0x25c05d803d0206 0xc057803f0132 0xbca01fc03f01ca) (w 0x115c2138837005e 0x8cc1bc87d51166 0x40c10681af048a 0x1fc419480ca8087))) (q (q (w 0xfc40af85c104a6 0x40c10681af0086 0xc01888dc8087 0x25d40d981a90016) (w 0x14c07340318206 0x207401880bb091e 0x40c01e803f0086 0xe00180b1015e)) (q (w 0x7dc018c53505e1 0xfe056812c807b 0x10e1aa84a903dd 0x1062024c10b0f89) (w 0x17042ec8411008a 0xe4a022c427054a 0x11540d9861301ba 0x9e414582a31206)))) (q (q (q (w 0x18fc1ed840f04aa 0x3447480071256 0x21943bb800b023e 0x6a42e0404d884e) (w 0x202026c045009a 0x10e12882ab0086 0x14e11581e701cd 0x10c00480030f29)) (q (w 0x233420883d302e6 0xdbc15782a500a6 0x794154845106fe 0x114024804d026a) (w 0x10b40304043884e 0x10e12880450086 0x72a022c0a30949 0x33430f404983e2))) (q (q (w 0x191c184404d820e 0x10fc262831f010a 0x8f401a806704b2 0x15605082b880a7) (w 0x184c030c16b080d 0x1be333824d0492 0x1c6400800f110d 0x1d6125824d0f41)) (q (w 0x67c20f80db0d05 0x19e2037c06f0d0e 0x91c037867f090a 0x2582037c65d0492) (w 0x12d403a4085885e 0x1972037c66700de 0x1a141268247011e 0x67c20f406f80de))))) (q (q (q (q (w 0x23e0cf831280eb 0xa2050c19f0769 0xa60e4819f0266 0x111413d8473105d) (w 0x2be17784548147 0x7e442480351261 0x1bc38f853510be 0x99414d80808173)) (q (w 0xa2c0ed40bb84aa 0xe14129842b0632 0xa7206ec19f059e 0x67c00481f5062a) (w 0x7243b0802881cb 0xe1c09989368053 0x209c072819f0052 0x39e23282528053))) (q (q (w 0xc6407384270051 0x209c0728121008e 0xa60cf80e7112a 0x39c14884470301) (w 0xa606e8029033e 0x49c0a28131119d 0x7d41b1801f086a 0x225441380290242)) (q (w 0x85a014c19f01ce 0x982023c06f0072 0xd1c01a80d5002a 0xc041c8823d098a) (w 0x54c140401580de 0xb443d740c38186 0x29c15b82bb09be 0x1bc186823d0ace)))) (q (q (q (w 0x9413583ca81bb 0x10c439440e5904e 0x40e015861281cf 0x152085c221043d) (w 0x65a02ac30d0ace 0xa1427283ff002e 0x5e037829f0aae 0x5b2087c0ab0679)) (q (w 0x1bc271411f80de 0x49603784e48243 0x1432093c06f049d 0x1bc29c413580de) (w 0x5b6037855682bf 0x137a0b9c06f09b5 0x1bc442417d80de 0x62603784808303))) (q (q (w 0xf020d1c06f1105 0x1bc23e41a980de 0x6c60378216835f 0xa220bdc06f02f5) (w 0x1bc00041b580de 0x79603784f88003 0x6fa0f3c06f1015 0x1bc01b41bf80de)) (q (w 0x7b603781ec806f 0x3a20f7c06f0845 0x1bc02940e980de 0x184c25b803c80a7) (w 0xbac18d827a80df 0xe004800283e3 0x64a004c0411161 0x1ac40340418436))))))) (q (q (q (q (q (q (w 0xa543b441f580b6 0x91e20985f2842f 0x1b4430f83e50cdd 0x20b447642498736) (w 0x92e3d4821700d6 0x7d41248027048d 0x92c10b806b0046 0x170c17885210f52)) (q (w 0x184c120863b05ca 0x1702011c295047e 0xbc4290840b0332 0x1d3c41682530046) (w 0x184c03882410c76 0xa5411f821700b6 0x8e14a835f0616 0x95404080a90989))) (q (q (w 0xd7c17b80230582 0xad419a4023852a 0x1ae07d826e804f 0x87a0b7c28302dd) (w 0x24e41dd41f58072 0xb4c2334217833e 0xde01b845a848f 0x9ba124c2cd072d)) (q (w 0xaa125c15f069e 0x2d40fc424d813e 0x2d629a81c110a2 0x17ea127c82d03b5) (w 0x912128c60101b6 0x942130c1ad041e 0x9461ce80fb0896 0x66a132c77912b1)))) (q (q (q (w 0x246a0eec1e903ba 0x33c30141e9875a 0x5cc1e284e0819f 0x7040b1816908be) (w 0x223c0fb426b8232 0x77408d85168503 0xa020eec66f08f2 0x7741224281833e)) (q (w 0x99410284eb0456 0x776067809f0d9e 0x996122895911ed 0x93c1a8871b0035) (w 0x82c275805708f2 0x19bc0ee826503f6 0x944067809f01e2 0x5e410c81ec8037))) (q (q (w 0x2434201816f0326 0xf5c44583ad0d26 0x16740fb888f027a 0xc44290853509de) (w 0x19bc0b5844f05e2 0x1b24067809f0d8a 0x5740aa820f0c26 0xee20a3c14703f6)) (q (w 0x6dc3658387072a 0x1b14320844f037e 0x5be36886c90266 0x190445e81bf0d95) (w 0x77636886c90d8a 0x77422781c102dd 0x51c122866f0466 0x6c309825101e2))))) (q (q (q (q (w 0x14d41408386828f 0xbc410281b70382 0x5be04f86cf089e 0x60c20a8473046d) (w 0x1efc1e641dd919a 0xeb40cf86c7111e 0xc0c2e187b503ba 0x6dc0e086d105ca)) (q (w 0x1fbc178420b8262 0x23cc127c88f041f 0x27c309816f0416 0x8840998251019e) (w 0x19bc07882450466 0x5be0a3801b04a2 0x10d401ec88f0079 0x5740aa866f08f2))) (q (q (w 0x6c0a3816f03f6 0x184c12880cf013e 0xf4309401b8212 0x90c0df86d0807b) (w 0xf407281478d92 0x19bc23c86c50c82 0x13ac0d986130d96 0x1382072c1a7035a)) (q (w 0x7040d481b502c6 0x1b3c20e815581d2 0x4407282050402 0x27c362864101be) (w 0x42433784eb039e 0x184c00d81ad034e 0x2d2008c251019e 0x10740aa82f1027a)))) (q (q (q (w 0x33c10282010d9e 0x73c30986c50c82 0x51a05ac2510cde 0x19bc36586c50c82) (w 0xa419c83ca81cb 0x107401e80e50186 0x440a280b508f2 0x424275809f0cde)) (q (w 0x6c0d981ad034e 0x184c12880cf01be 0x6e3d487b88023 0x1f6a008c011121e) (w 0x46008858b06f2 0x189a014c17d0ab1 0x178201ec62d02a2 0xf407a85e901a2))) (q (q (w 0xeac3e282f507f2 0x1ea4078837906e6 0x2d443a87b8816b 0x2d607883790756) (w 0x1cc40e481331225 0x2ac056832d0122 0xeac17f83ef05be 0x2460788011016a)) (q (w 0x4404888a30035 0x2b4001812a8123 0xbc10680c10192 0x260a05ac0f10022) (w 0x306049800d00ae 0xcf4192880300b1 0x2438d807e80b3 0x26405f833d01c6)))))) (q (q (q (q (q (w 0x91410480c100b2 0x2b400184d08013 0x91410480c10012 0x2d407880110122) (w 0x36c4534059905a 0x164115822f12ba 0x1f8a02cc0b5105a 0x2ac06240ad815a)) (q (w 0xc06240c1812e 0x25c05680c1025e 0x23c42d640ad8412 0x9d407481bf0966) (w 0x23a446288a701be 0x3400581150aa2 0x36c4a74007800e 0x2b44538577000e))) (q (q (w 0x6cc05a80f10022 0x1e02c8613034e 0x2e2c280f709d5 0x1dec0c5843304a5) (w 0xcf409680bd009e 0x244251400d8fd6 0x10543bd86a8809f 0xe7c38380bd007e)) (q (w 0x1cb417581cb08ca 0x7ec078819b08e6 0x170c2dd85790966 0x130c47a403f85ca) (w 0x43c398803e80b3 0x91410881fb00b2 0x14d400880f1034e 0x704222403f85e2)))) (q (q (q (w 0x46c3dc40598d5e 0xfc17b8059016b 0x844315861f0966 0x3c430a81a7048a) (w 0x24400888710016 0x3201fc04f000e 0xcf4055830f07d6 0xfc3168229016a)) (q (w 0x2c07881a7048a 0x1c048801110e2 0x254308400d809e 0xfe04380cb07d6) (w 0x8d2027c4830d91 0x1660068007094e 0x18840e081ef0c25 0x21e07b88cb0c1e))) (q (q (w 0x21c04ac4a10c3d 0x1fdc3ba4087809e 0x186418680eb0ace 0x1154165809501ee) (w 0x61c0d387e1010e 0x8c400380911112 0x12ba043c00d00b2 0x3dc01e82110686)) (q (w 0x16411880070022 0x24404a8087001a 0x1c04a4059800e 0x1fcc1e840878122) (w 0x125c13a811b075a 0x1bc409f871101b6 0x189c07c86230c26 0x12f402740bd81ee))))) (q (q (q (q (w 0x5fc0c38889017a 0x232c11080910462 0xfa05ec0f70c4e 0x2c11a802f041a) (w 0x3c404380bd0017 0x3404880070022 0xf4c3f8403f80b2 0xbbc0e683a30676)) (q (w 0x61c3f0845308aa 0xfc0d98059001a 0x3c400680590016 0x2e04880070022) (w 0x115420a84bb0445 0x360cd81cd05de 0x171c36780f70c55 0x77c44484af001a))) (q (q (w 0x914110822d03d6 0x24400380f10366 0x36008800b0412 0x66c08d80db092d) (w 0x25407b88cb007a 0x3dc313403f8122 0x77c257803e80b3 0x91401fc22d03d6)) (q (w 0x2c104800701e2 0x1b2a043c00d0022 0x82401f405980b2 0x1c00680110016) (w 0x2f60f48622807f 0x120c05a80c3030a 0x18ac18181bf0f6a 0x3402c84af007a)))) (q (q (q (w 0x188430788cb0c26 0x44005820901ee 0x30600380911112 0x2d406180bd003d) (w 0xc0c0df87b50906 0x232c02c803d0c56 0x222407b86210c1e 0x1ee441f8252807b)) (q (w 0x12540a181c1088a 0x30423981e3007a 0x232c3098091001a 0x186201ec00b000e) (w 0xb2c16986230f3e 0xb942d481fd117e 0x90c25784150c56 0xf4114815308d2))) (q (q (w 0x2c10480f7007e 0x3402c81990022 0x2540438091000e 0x25aa003c091000e) (w 0x23b4416870301fa 0x19ba003c091000e 0x88a005c6c901ce 0x4d4113812902ee)) (q (w 0x3623f88290312 0x71c00682db0eb1 0x16a42dd820303fe 0xc1c17283d50ea2) (w 0x24c065400d8692 0x32401080b08023 0xbc00380790022 0x8ac47f820d035a)))))))) (q (q (q (q (q (q (q (w 0x32a008c0f1045e 0x834017801101c2 0x3c4115822f11fe 0x91403b88dc8023) (w 0x3c402b88ff0412 0x312010c01110e2 0x25c4ac802d0162 0x1c078895911fe)) (q (w 0x260a016c01110e2 0x1b9a017c0110042 0x1c6c17786990e1a 0xbc04c80bf00fe) (w 0x1ba447f8349034e 0x3c401682110412 0x4443880070102 0x24c4c1402d8042))) (q (q (w 0x460088021005a 0x4600880fb0c0d 0x120c00880fd0be1 0x86108833e8023) (w 0x36c35d811b08cd 0x19d4008861300d2 0xcfc34c86e705a6 0x241a016c21100e2)) (q (w 0xb601683b904ea 0x3342d680030c49 0xcf4017c7eb0156 0x19d40e0844505ee) (w 0x8442578473005a 0x2ac00185ac805b 0x241a001c33d0fd6 0xbdc3c986eb06e2)))) (q (q (q (w 0x704183878b0006 0x19d406686250cea 0x1112001c02d0dd2 0x44137402d85ee) (w 0x46c0178384807b 0x19d400180db0d76 0x241c1b885408007 0x1084093402f8cea)) (q (w 0x81c284853b044a 0x75c0ec8238807f 0xd141a3803f807e 0x7e422181bd0296) (w 0x1d44274857911ea 0x70427e84ff09f6 0x11ec1a285b480ef 0xd1c137407985f6))) (q (q (w 0x21e00186ab0022 0x21c01f814b041d 0x1bac03c80b30976 0x2a433a81c1005e) (w 0x192436a80030d56 0x7e4009812080f3 0x160c11285350252 0x110c10181ff10ba)) (q (w 0x1dc42f84bb00f2 0x1bac05980d301ae 0x2a433a81c1005e 0x1b5400880030d56) (w 0x19d40e0827b0c92 0xbe00186ab0152 0x79c0d180650c25 0xc35586d50c92))))) (q (q (q (q (w 0x8f41cb89270542 0x1bac05480110cea 0x1ba410884af08e6 0x143c00186ab0692) (w 0x1aac1a486e90422 0xe01e802f0006 0xcec0fd82550225 0x3e04e800f03ee)) (q (w 0x9d40e0809f03f1 0x241c17885350cea 0x1c41dc86df027e 0xbe30980030c0e) (w 0xbc46b806b0c0d 0x932017c39d0006 0x1a6400186070022 0x101a001c613005e))) (q (q (w 0x642017c0390076 0x187a01ec14d0296 0x15c4013406b86e2 0x9e195830d047a) (w 0x1de1c8826f0d69 0x1e621f826f0d25 0x1e434b80270d8d 0x1e600186c8804f)) (q (w 0x21e0a081210a25 0x50428880d702f9 0x70447a81f90406 0x1d8a048c2f10a6a) (w 0x45c0cb40958152 0x5438140978232 0xc1c3c589850152 0x9ba00ac0810602)))) (q (q (q (w 0x14c34f40998692 0x9c1a486530dc6 0x14e0ec8236804f 0xecc055c1250b11) (w 0x2ce06c82f88163 0x20205ac1bf0d75 0x1c433540bd80e2 0xb8c02886d8817f)) (q (w 0x1ec1b582ee80a3 0x159c02f407b8202 0x17e178830d0e3e 0x17a060c19f04ed) (w 0xd3c0de405f85aa 0x30e20087df02da 0x202065c0a701dd 0x8740fc40d1870a))) (q (q (w 0x1c404c808081bf 0x6d435b84e081c3 0x106c20140e381b6 0x5e420140e582ce) (w 0xd9403540e782ce 0x27405480d080d7 0x1bb412386ce81a3 0xf141e1823681df)) (q (w 0x3e64a6866881eb 0xe5a033c0670195 0x79c19a40cb81f2 0x76c04082590152) (w 0x100406c8067024a 0x15e4281857101aa 0x19cc33482e5061a 0x195a07dc6710c62)))))) (q (q (q (q (q (w 0x46408e86490de6 0x140c39f86128203 0x2040548109861a 0x52c08b8086821f) (w 0x43e0ed810e810f 0x12bc10880db1229 0xcf417b846108e6 0x20404e83030b66)) (q (w 0x43c0e081090152 0x31c04583268213 0x844479833d104e 0x2a404f80810bf6) (w 0x4243348103013a 0x4c048408b821e 0x7e44aa80d30c7a 0x140c11e80db0e7e))) (q (q (w 0x70418184e9061a 0x11dc1d382ec818f 0x16640b68263069e 0x1a412481a30ab6) (w 0x1ad434887df0c26 0x36c360863d0d6e 0xf1c06380a9014e 0xb942dd857902b6)) (q (w 0x92a063c08b021e 0x19c06c80d502e6 0x19b433487df0802 0x19c4318867b0cde) (w 0x15e4281808b018e 0x22e0ad82e5061a 0x31e0e087450f25 0x31c36880cd00d5)))) (q (q (q (w 0x19bc04e80a90102 0x99c069809080d7 0x140c2d9806700d6 0x19bc320830d0606) (w 0x22c0ad83c70d9e 0x5dc44081a480d7 0xedc3c787290276 0x157c29180dd050e)) (q (w 0x9240d181b501ae 0x2463098069012e 0xbc402f85790a42 0xd641e381c105ca) (w 0x31e05380a50152 0x204c0cb83dd0091 0x49416580f90072 0x19c40618475074a))) (q (q (w 0xda433e40498c62 0x178430989490092 0x17c2bc85bb0a42 0x29c05282e505e2) (w 0x2a404080c70cf6 0x126081808b00d6 0x117c1d881690155 0x1a841fd81ef0352)) (q (w 0x16cc0e086370d2a 0xdc444e406b8606 0x294053861300d6 0x124334808b078e) (w 0x5041b8806a8157 0x80c009817d0a22 0x7e401a80d3113a 0x13a4055823d04f6))))) (q (q (q (q (w 0x19a431b81c10606 0x22c1e380490d3e 0x40c04580d10093 0x46c3e6809a80d7) (w 0x1a4c44e80990102 0x56c024806b0d3e 0x20ac19e40498116 0x704035c211095e)) (q (w 0x24204dc66f0c06 0x15e41ac83c70382 0x19c178852105ca 0x20402f830d0a06) (w 0x184c07c895080bf 0x17ec108833f0682 0x27c040809b00be 0x56c04e80a9014a))) (q (q (w 0x16cc18685670116 0x7e202fc0490606 0x70447a80d3010e 0x17e02f810280cf) (w 0x27c040806b0bf9 0x19a40e0809d0152 0x98407f890280d7 0x41c10f8221048a)) (q (w 0x19c44b818f12b2 0xd444e81fb0026 0x1ac11e88f503f2 0x13bc02f86690382) (w 0xc0c17884e90b66 0x22a02fc049078e 0x158a033c05f01a2 0x21e33786d1057a)))) (q (q (q (w 0x184c03480670479 0x46c3e6835680cf 0x8444ac890280d3 0x12e444b841d10d2) (w 0x1a4137823d07d2 0x184c033869301a2 0x22c0ad804900be 0x17e05480bc8093)) (q (w 0x12243dc40678092 0x1c0c1a4807680d3 0x255403880690102 0xcaa045c0670092) (w 0x122048c23d08de 0x2ec048409b80e2 0x33442d87b68123 0x1743d4866f0bd6))) (q (q (w 0x22c024823d00b6 0x81a055c61300ce 0xf40d781d70a7a 0x34c0b58653076e) (w 0xd241a581c111ea 0x2441ce80810cd6 0x148402d88db0006 0xc0c178823d09d2)) (q (w 0x19c045809b0092 0x79a045c0ab0c26 0xcfc0d186bd0956 0x23d404a81fb0026) (w 0x1dc381866d0c7a 0x20422e8489002a 0x17c11e87b900e2 0xb9402482b3078e))))))) (q (q (q (q (q (q (w 0x22c18185b309d2 0x7bc1b486d0802b 0x190436286130382 0x5202fc0790cde) (w 0x14dc10340778f52 0x45c0a581d702e6 0x23d40698095076e 0x237c3db40ab8382)) (q (w 0x2ac4be85e10422 0xd2c309806500ba 0x1dc03c805f0122 0xd446d80710102) (w 0x54033823d00b6 0x22c24d830309d2 0x8ec25740158092 0xeb413b87b680bf))) (q (q (w 0x5ac07084070bea 0x1da446d82790006 0x12442f805b00ba 0x184c2458081002a) (w 0xc04c867a8007 0x4dc03040038102 0x236c13c85890d92 0x16c03287690346)) (q (w 0x184c245864110be 0x20400a8049078e 0xc3d4866f0006 0xd2404840038136) (w 0xf52030c0a90092 0x81405d81390b6e 0x414300834d008a 0x1ad418184e90f72)))) (q (q (q (w 0x12406d86c100c2 0x202033c0810006 0x186033867b00c2 0x1140ea801303c9) (w 0x17ec469827f089a 0x13a401a8399020a 0x1843378303047a 0x2a4033867b0cda)) (q (w 0xc00a80490102 0x22e2001c04900e2 0x5ac3ee8407024a 0x1cd2009c3070b36) (w 0x33400980790912 0x11613c82b301a6 0x101c0f083ad0645 0x178433a818f0f6e))) (q (q (w 0x236c13c80450172 0xd4032805d0ed2 0x2a411e82f100b6 0x184c1ac8049078e) (w 0x12405e80150006 0x8444ac831c808b 0x19e300894f00c3 0x36c4be8061114d)) (q (w 0xd2c20e88f300ce 0x140c24487030122 0x204054830d0f72 0x11400180150092) (w 0x94a001c04900e2 0x560cf80c11036 0xd5411a80930031 0x9a405d82450256))))) (q (q (q (q (w 0xf6c099813102b2 0x1c07883d711c2 0x4400540198006 0x7ec00c400b8e52) (w 0x2a404a88f50272 0x20418184e90356 0x3200cc003000e 0x19f433780bb1082)) (q (w 0x18c433d80bf0cee 0x1c04080190ce2 0xd5200cc1ab0006 0x94c42c812b0f8e) (w 0xf5c47082690176 0x23d409c81fb07b6 0x6ac05480f1012a 0x1c040830309d2))) (q (q (w 0x19bc1b888ca808b 0xc00c836d008a 0x11aa00cc7a90046 0x95405d84c50602) (w 0x4e41ed40238152 0x1260d58045812a 0x18633680bf0721 0x13a405480230092)) (q (w 0xc00380810606 0x19e44987b88093 0xc07880190092 0x118c17b87aa8033) (w 0x1260e083030b66 0x12405f80bb1315 0x6420f83ad0f52 0xc0c27480448033)))) (q (q (q (w 0x11600180070102 0x1ad40ec80f702a9 0x1141d6884b08be 0x23d408b813d0276) (w 0x13a405481c1012a 0x20418185b308ba 0x184022c003000e 0x1c04080a90046)) (q (w 0xc07880670006 0x2aa00cc6130032 0xf6c05d80d7016e 0x23d424d81ab00f2) (w 0x25409e81390152 0x1c040830309d2 0x107c1d680488047 0x8e30980030046))) (q (q (w 0x55c012801d0191 0x20b4465401d87b6 0xc01180258cde 0x3a2011c7a90032) (w 0x1ad407b8347007e 0x131418f80b70602 0x95405d81170276 0x2a4022809511ea)) (q (w 0xb942e1849b0c26 0xc0c2d9845d09d2 0x1c04080230032 0xf7410a403f8006) (w 0x12c40e180d9002e 0x1314051821106b6 0x3ac1cf8347068a 0x19bc1c883010702)))))) (q (q (q (q (q (w 0xfc318866d0cee 0x15d42d9852108ba 0xc3418182f10b52 0x1c04080a905ca) (w 0x6430982b30006 0x5e01180690046 0x64c39483b104d5 0xbc429083030b66)) (q (w 0x63408582448033 0x76422f40238332 0x8c39480190762 0x4f409d81a30b12) (w 0x13bc0fd8089012a 0x34c27485b30a42 0xc0c178827b01d6 0x2a407883c70382))) (q (q (w 0x6600180070102 0x12bc0e184730889 0xcc412d82110002 0xec386855d0cd6) (w 0xe04186856707c2 0x252433782d301ee 0x6431886690cee 0x5c00180070102)) (q (w 0x3541a280548003 0x252433780f90722 0x433886310cd2 0x1c04080a90032) (w 0x630980170006 0xb5c09c83dd0d61 0x1ecc2f0819506f6 0x24b400d403b8cee)))) (q (q (q (w 0x16a42b385210076 0x2524172830d05e2 0xc07880190cd2 0x63098001002e) (w 0x58c09085890561 0x7d410f80d30346 0xc0c2d981c10d02 0x4f408b82f109de)) (q (w 0x5c0758040802f 0x25430980178046 0x13a429084ef03f6 0x3c418182f104f6) (w 0x70400380810152 0x25743fc84ce8033 0x3c406d8703129e 0xf1c00c80028037))) (q (q (w 0x8e00180250033 0x19b2010c0210cd5 0x20405480230722 0x6433783810042) (w 0x8e00180070002 0x13bc29080f1002d 0x2a413d81fb05e2 0xc0c27480950382)) (q (w 0x185200bc0070102 0xf9c2fd80f306ce 0x64000802300fa 0x4436440018006) (w 0x6d426a85808023 0x67409e817b03da 0x64c3c786210292 0x3ac06680d70112))))) (q (q (q (q (w 0x148418184e90152 0x1c04082f109de 0x164027801982d6 0x403a8613105a) (w 0x1adc05a40238006 0x36c3f689670112 0x1c04080a901d6 0x5ec0fd85808077)) (q (w 0x6840ce813d048a 0x1e3c35b82330332 0x35c3f6803b0016 0x13a407880eb01b6) (w 0x20417885210606 0x8c01dc011000e 0x8c3dc80030c26 0x23c0288252807f))) (q (q (w 0xfe000803f033e 0xfc06d84cd0e05 0x57a011c0230006 0x1f9413e83c3068a) (w 0xe2c043856304ae 0xd7c09b833705ee 0x68c13c85890ada 0x1e3c09e8013036a)) (q (w 0x3ac06b80d30112 0x15c4008816b0152 0x166c1788521061a 0xd640038081060e) (w 0xdc400c8058807f 0x41e3803f0033 0xc00886130046 0xfc01d87b8807f)))) (q (q (q (w 0x94a01dc6130006 0xfe0cf864f051e 0x67c01f803304a5 0xce000803b0182) (w 0x9e412a88d10de9 0x1c0c1c183e10aba 0x3ac06d87ed1246 0xc18685670c26)) (q (w 0x401d819f0046 0x17041c440238066 0x9e41af882d03c2 0x1e3c0cc813d0026) (w 0x3ac06b80d30016 0xbc42908011078e 0x8c000861306d2 0x4dc07340138006))) (q (q (w 0x68c2918589034a 0x3f40a4813d036a 0x1c0c044800b0f1e 0x148400880a901d6) (w 0x204183859b05e2 0xc1e38013000e 0x184c011843b0002 0x2ec06d846a8017)) (q (w 0x6dc0fc81390796 0xef441a8253062e 0x5418184e90152 0x2c0118001033e) (w 0x4600180070102 0x6c02184290531 0xfc410b80f10f72 0x67c00a8011071a))))))))) (q (q (q (q (q (q (q (w 0x400180070016 0xc012800b8046 0x127c17b81f08023 0x19ec335800d0fca) (w 0x19bc31886710152 0x1c040830d0ae2 0xf740cc8226801b 0x3410884ad048a)) (q (w 0xea411184730442 0xe0400080f1082e 0x170c2d4800b0cde 0xf62006c00305ca) (w 0x1fc24988590176 0x1d6407c871b00da 0x15c108867b0cd6 0xdf42028959034e))) (q (q (w 0x19f439c824310e2 0x3c433b8011001a 0x178400080070102 0x19bc465838101fa) (w 0x36001800b0cea 0xba43f0886d0bbd 0x95c12d80b28023 0x1f9400886690742)) (q (w 0xa6c2bc857104aa 0x20b433682e5061a 0x20400680210366 0x232c3188671000e) (w 0x19bc07e85e10702 0x9ea006c00b0006 0x2340db80c503f6 0x67c050801f0126)))) (q (q (q (w 0x19ac108801c8023 0xbdc26287e504aa 0x3c418685710022 0x67c00380810152) (w 0xc33788cb0702 0x56c000800d0016 0x1b4c0f786e48003 0x7041368117027e)) (q (w 0x148418184e902d6 0xdc4311400385e2 0x70413680cd027e 0x148418184e902d6) (w 0x1e4000800305e2 0x5c09f80948007 0x9b2005c0070102 0xc0e080db0efa))) (q (q (w 0xc0c17884e90a42 0xe03c816b0002 0x3636981bf0dc9 0x8640bd80f50db9) (w 0x4fc0d0819d03f2 0x35c080800d12ca 0x4e1a582068023 0x26401e88910a7a)) (q (w 0x1bc37781af04de 0x5ac008864d0d96 0x13a417285c300f2 0xbc427785210606) (w 0x217c03280d30152 0x46309830d0a06 0x560d0819d02f5 0x259409f81f9113e))))) (q (q (q (q (w 0x441b886230c42 0x217c06680d700ca 0x9d404080790152 0xc3428186130006) (w 0xbc4290830309d2 0x1b82008c0010772 0x5ac1f98089001a 0x44054801901d6)) (q (w 0x41dc82750102 0xe309800300f2 0x1adc13680650029 0x1fb44b2813f07e6) (w 0x5ac38480db01ae 0xbc4290830309d2 0xc30980790002 0x117c19083048007))) (q (q (w 0x236c349400d88c6 0x207c33c401180b6 0x9240d1855f050e 0x3b4053806b012e) (w 0x16cc1868567013a 0x35c17885210606 0xac48281f8802f 0x1a7c01680ee8033)) (q (w 0x53443781ff03b2 0xfcc1e4885102c6 0x15b400683b1027e 0x25c0d180170b12) (w 0xff406b80d301da 0xd6417885210b66 0x640548081014e 0x7040018241083e)))) (q (q (q (w 0x4309830309d2 0x91411981d2802f 0x7ec08683c90332 0x17a4076891502c2) (w 0x12340fc826d10a2 0x1c243f687b90efa 0xc0c274861301b6 0x412082f10a42)) (q (w 0x5e00180170382 0x5610e80150e41 0x6434b86950d36 0xac02d806511b6) (w 0x13a406b80d1047a 0x6e17885210606 0x7fc1e6883b12a9 0x16240f980e30766))) (q (q (w 0x68c10e81630342 0x29c48a83f30792 0xc0c3da84e901da 0x18f4000877d0e12) (w 0x19400a401d81b6 0x1adc00e823d03f2 0x35c38487ed0efa 0x148418184e901b6)) (q (w 0x2c200ac00105e2 0x6c00a401d823a 0xc1fe8017002b 0x99200bc0010c26) (w 0x187c1e481990f7a 0x17ac02680cd01da 0x7ec36386cb091a 0x27c067809d10a2)))))) (q (q (q (q (q (w 0x184c44781c1049e 0x5c000830309d2 0xff40008014802f 0xe3098003002e) (w 0xcf442a842507ed 0xc40054015892a 0x20b43b8400b8c26 0x37c1f940178002)) (q (w 0x3ac00b801b827e 0x13a430980810152 0x5e00180070606 0x20405480eb0035) (w 0x13a4309801f800e 0x184a010c6c70606 0x2a407587090036 0xc0c27480170102))) (q (q (w 0xe0008003000e 0x1dc40f783710dc9 0x45c3be813f0da6 0x5ac0e080db04da) (w 0xbc4290830309d2 0xfcc35c40178002 0x1cba00dc0ed01a2 0x36c00d8005105a)) (q (w 0x4186850302d6 0x4a002c613002e 0x20413780990a6e 0x6e40fb81b5029a) (w 0x241431b896504ea 0x13a434b89230032 0x99c17885210606 0x8f4032830d0a06)))) (q (q (q (w 0x5ac00b80db0036 0x105422440138002 0x6c00982e90fc2 0x5c000816b01b6) (w 0x41dc80050366 0x1600180790c26 0x1114182831f04dd 0x58c0a6812903b2)) (q (w 0x4fc1f983c910a2 0x15b400683bf0762 0x25c0d181210b12 0x36c0e080a701da) (w 0x16cc27480d301ae 0x3617885210606 0x640fc841f0ef9 0x2a400640138c26))) (q (q (w 0x36c18184e90026 0x704120861307fa 0xfb2006c001000a 0x7cc1bb812903fe) (w 0x165418184e90f6a 0x48400e821d02c6 0x1ae435b801b0362 0x35c068877d0c7a)) (q (w 0x405380a501b6 0x4e30983fd0876 0x48c2048833112d 0x16c13a823f11b6) (w 0x17a442383cc8033 0x6e38489230efa 0x19402e801d0032 0x4181823d0f6a))))) (q (q (q (q (w 0x240a00cc02b07fa 0x84c021804b00f6 0xfa401384b9020e 0x446d826f112e) (w 0x8f402d80810056 0x19402e801d0036 0x4181823d0f6a 0x34c00c802b07fa)) (q (w 0x4c30980db01ae 0x160018005001a 0x3603c80170c25 0x1034270841500a5) (w 0x86c0b18851029a 0x170c27483c902c2 0xc0c48681b10352 0x93c44786d105ca))) (q (q (w 0x1c0c3098085083e 0x1b1c32086c501ae 0x340e080010482 0x10da006c003000a) (w 0x6641b787e112b2 0x25941b885eb03f6 0x243402e888f1092 0x184c04084e90a42)) (q (w 0x9d418182f1047a 0x1b1c00183b900f2 0x344066861f0002 0x4e002800d0e06) (w 0x184c01580110479 0x1438180d10026 0x2e0058005801a 0x16240d2813701c9)))) (q (q (q (w 0x6d40d186e50a46 0x1c2409d813d06e2 0x2240c9878f0ee2 0x20405480eb003e) (w 0x148418184e902d6 0x1c183859b05e2 0x10ec03c86130002 0x2c00280fd0006)) (q (w 0x17c42680ae801b 0xbb2008c1b30422 0x68c2ca856d087a 0x36c12d8257036a) (w 0x1eac34b401381a6 0xa6c19982f70026 0x17bc00886e30692 0x13a400f86050e12))) (q (q (w 0xc0c04485bb0ae2 0x2a421d82e5061a 0x184c07e80070102 0xc005800d0002) (w 0x14010800501d6 0xa412f40038002 0x1605480a7014a 0x47a005c4bf006d)) (q (w 0x7e403281c30376 0x3618184e9047a 0x3404f88390bf5 0xf741f1867b0016) (w 0x19c4238836107be 0xc0c3da86750c62 0x360008673027e 0x1cc2208005079d))))))) (q (q (q (q (q (q (w 0x22008c4170b1e 0x664008873910e2 0x3b43dc80d90792 0x16a433a866f0c62) (w 0x4fc18187b505ca 0x27c2fd810d013a 0x19b4339848d0bc2 0xee4054808104ea)) (q (w 0xacc001800d0002 0x19dc309866f0196 0x7440f240098006 0x7dc03280630023) (w 0x24009c23d03f2 0x19cc309813f001a 0x19dc000830309d2 0x21c445340098006))) (q (q (w 0x3633e87390486 0x340c184730e45 0x7e40fd81b712b2 0x13a433a83b91092) (w 0x2a433b80010606 0xe0446580070102 0x19bc00480fd0bc2 0x433989450006)) (q (w 0x97408f400d8006 0xf8c0e181bb0016 0x4fc23881f906c2 0x19d433986310ce2) (w 0x184c18187b509d2 0x1c04080a9001a 0x400186770012 0xf3c12a89868013)))) (q (q (q (w 0x115412983dd054e 0x19b2005c2e108ae 0x2a4040827501f6 0x255c205400d8772) (w 0xbc429081990366 0x119400540178002 0x274054800d0102 0x4fc18187b50cde)) (q (w 0x2400b80010ce6 0x19cc09f80130006 0x4001830309d2 0x3600881f68017) (w 0x12005c00b0c25 0x19d431882b3005e 0x4fc1b0827312be 0xc0c3da84710ce6))) (q (q (w 0x11640d240058002 0x594023814f0a46 0x19a44a483f30792 0x19cc3188471000a) (w 0xc0c3da86750cde 0x400580090876 0x1782002c6130006 0x252402e83dd0e02)) (q (w 0x8f4309800108e2 0xc0c3da800b000a 0xe1a002c0090006 0x22ac45e83dd08e2) (w 0x9141158233114e 0x7dc0db81fb12b2 0x184c0d9813f03f2 0x3f446580a90bc2))))) (q (q (q (q (w 0x1407880070102 0xc0c27487b50012 0x19bc00086730772 0x340fc40058006) (w 0x184c01a813f00ca 0x5d40c081708013 0xfcc1e4866d0072 0x29c30980ed01a2)) (q (w 0xc00086730c62 0x22005c00507fa 0x19cc181823d09d2 0x2600580030002) (w 0x7140ba81a10a51 0x3ac04183f30792 0x4fc0fc81f703a2 0x2a433986310ce2))) (q (q (w 0x19dc00480070102 0x4001830309d2 0x211c334400b8c26 0x7741d6852b079a) (w 0x256412282210e72 0x7e40fb81b703f6 0xc0c2e184e90f6a 0x6cc309813f05ca)) (q (w 0x232c05485e10016 0x3c4003808101fa 0x19bc00086730012 0x5c2004c0050006) (w 0xf2401c81750242 0x29405380ed07e6 0x141fe86730c62 0x2e30980030002)))) (q (q (q (w 0x202006c00f0029 0x229c16c80ad03ce 0x8cc438826f072e 0x19dc33888cd0872) (w 0x94a007c959020e 0x814040867b001a 0x7ec00785fb0ac2 0x1940fb849d024a)) (q (w 0x354309813f0222 0x18c446d866d0f72 0x904002866f0ce6 0x1ed427486770012) (w 0x8f401a805b0606 0x3600080030016 0x34007c9490c25 0x36001800b047a))) (q (q (w 0x19b413c830106b5 0x14138841f0dea 0xc342ba80090482 0x3400380810002) (w 0x3c4bf40118006 0x1c04080110cd2 0x19dc1868567001a 0xc33780010ce6)) (q (w 0xf744a082c6801b 0x1742f0870105d2 0x16c309813f1292 0xc0c3da800b047a) (w 0x3400180010ce6 0x11d43b9867a8017 0x8ac20a8237114e 0x256412288cd0442)))))) (q (q (w 0x170c27481f703f6 0x4fc33e82e50606 0x178430980850366 0x20407e88cb0152) (w 0x3400580f1000e 0x19cc00280090482 0x6001866f0002 0xde400040038f52)) (w 0x30f72 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h13 h15 h27 h55 h59 h61 h95 h96 h97 h100 h108 h110 h114
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u13 Z618 13)
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209577 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u27 Z1402 27),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨(R u13 (R u1 Z417 1) 13),Z1867,Z2978,Z4081⟩,⟨Z814,Z2076,Z3464,Z814⟩,⟨(R u82 Z1109 82),(R u110 Z2376 110),Z3763,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1500,Z2773,Z3953⟩,⟨(R u15 Z519 15),(R u34 Z1917 34),(R Z3092 u59 59),Z4113⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2125 34),Z3543,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1189,(R Z2456 u46 46),Z3810,Z1189⟩⟩,⟨⟨(R u65 Z227 65),(R u96 (R u95 Z1640 95) 96),Z2878,Z3999⟩,⟨Z612,(R (R Z2005 u111 111) u119 119),(R u110 Z3220 110),Z4131⟩,⟨Z940,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3593,Z940⟩,⟨(R u27 Z1248 27),(R u34 (R u18 Z2557 18) 34),Z3868,(R u27 Z1248 27)⟩⟩,⟨⟨Z310,Z1769,(R (R Z2935 u59 59) u61 61),(R Z4024 u87 87)⟩,⟨Z714,Z2040,Z3321,Z4154⟩,⟨Z1023,(R u110 Z2356 110),Z3680,Z1023⟩,⟨(R u82 Z1322 82),Z2653,(R Z3902 u93 93),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1432 96),Z2732,Z3936⟩,⟨(R u65 Z440 65),Z1880,Z2995,Z4095⟩,⟨Z818,Z2089,Z3489,Z818⟩,⟨(R u82 Z1121 82),(R u110 Z2381 110),Z3774,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1526 u32 32),Z2783,Z3958⟩,⟨(R u27 (R u15 Z531 15) 27),(R u110 (R u98 Z1942 98) 110),Z3112,Z4118⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2152 98),Z3553,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1223 96),(R u110 Z2476 110),Z3826,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z244 u77 77),(R u34 (R u1 Z1666 1) 34),(R Z2884 u55 55),Z4007⟩,⟨(R Z616 u108 108),(R (R Z2010 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z4136⟩,⟨(R u18 Z971 18),Z2229,Z3603,(R u18 Z971 18)⟩,⟨(R (R Z1282 u91 91) u93 93),Z2598,Z3879,(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨(R u15 Z320 15),Z1791,Z2948,(R Z4053 u93 93)⟩,⟨(R u15 (R u13 Z725 13) 15),Z2047,Z3333,Z4160⟩,⟨Z1037,(R u110 Z2361 110),Z3688,Z1037⟩,⟨(R u82 Z1329 82),Z2670,Z3908,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1439 96),(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨(R u65 Z452 65),Z1888,Z3003,Z4104⟩,⟨(R u96 Z822 96),Z2096,Z3500,(R u96 Z822 96)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2394 63),Z3789,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u96 Z1541 96),Z2795,(R Z3985 u93 93)⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1950 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4122⟩,⟨(R u82 Z906 82),Z2172,Z3577,(R u82 Z906 82)⟩,⟨Z1227,Z2511,Z3835,Z1227⟩⟩,⟨⟨Z277,(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),Z4012⟩,⟨(R u13 Z628 13),Z2016,(R u63 Z3266 63),Z4140⟩,⟨(R u18 Z985 18),Z2239,Z3635,(R u18 Z985 18)⟩,⟨(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z3883,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z1796 u97 97) u100 100),(R (R Z2964 u123 123) u125 125),(R Z4057 u93 93)⟩,⟨Z777,Z2057,Z3341,Z4167⟩,⟨Z1048,(R u110 Z2365 110),Z3722,Z1048⟩,⟨(R u27 Z1349 27),Z2680,Z3913,(R u27 Z1349 27)⟩⟩⟩,⟨⟨⟨Z113,(R u13 Z1453 13),Z2761,Z3949⟩,⟨Z498,(R Z1900 u97 97),(R Z3017 u114 114),Z4109⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2112 u97 97),Z3538,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R u63 (R u15 Z2401 15) 63),Z3800,Z1182⟩⟩,⟨⟨(R u13 (R u1 Z211 1) 13),(R u96 (R u95 Z1634 95) 96),(R Z2805 u114 114),Z3994⟩,⟨Z593,(R Z1983 u55 55),(R (R Z3198 u46 46) u61 61),Z4127⟩,⟨Z917,Z2211,Z3582,Z917⟩,⟨(R u27 Z1236 27),(R (R Z2537 u97 97) u114 114),Z3854,(R u27 Z1236 27)⟩⟩,⟨⟨Z288,Z1763,(R Z2911 u128 128),Z4016⟩,⟨(R u15 (R u13 Z633 13) 15),Z2025,(R u63 Z3272 63),Z4147⟩,⟨(R u82 Z1009 82),Z2276,Z3644,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),(R (R Z2645 u119 119) u123 123),Z3895,(R u18 Z1303 18)⟩⟩,⟨⟨Z400,Z1852,Z2969,(R Z4062 u93 93)⟩,⟨(R u15 Z782 15),Z2065,Z3445,(R u15 Z782 15)⟩,⟨(R u18 Z1089 18),(R u110 Z2370 110),Z3758,(R u18 Z1089 18)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2697 u100 100) u114 114),Z3918,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1403 27),(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨(R u13 (R u1 Z423 1) 13),Z1868,Z2989,Z4083⟩,⟨(R u96 Z815 96),Z2077,Z3465,(R u96 Z815 96)⟩,⟨(R u82 Z1113 82),(R u110 Z2378 110),Z3764,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,Z2779,Z3955⟩,⟨(R u27 Z522 27),(R u98 Z1932 98),(R Z3093 u59 59),Z4114⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2131 34),Z3545,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1192,(R Z2458 u46 46),Z3813,Z1192⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1643 96),(R Z2880 u55 55),Z4000⟩,⟨(R Z613 u108 108),(R Z2006 u111 111),Z3221,Z4132⟩,⟨Z953,(R (R Z2222 u111 111) u123 123),Z3594,Z953⟩,⟨(R u27 Z1251 27),(R u34 (R u18 Z2560 18) 34),Z3873,(R u27 Z1251 27)⟩⟩,⟨⟨(R u15 Z314 15),Z1770,(R (R Z2938 u59 59) u61 61),(R Z4025 u87 87)⟩,⟨(R u110 Z715 110),Z2041,Z3325,Z4156⟩,⟨Z1025,(R u110 Z2357 110),Z3683,Z1025⟩,⟨(R u82 Z1323 82),Z2654,Z3904,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1433 96),(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨(R u65 Z441 65),Z1881,Z2997,Z4099⟩,⟨(R u96 Z819 96),Z2091,Z3491,(R u96 Z819 96)⟩,⟨Z1126,(R u63 Z2385 63),Z3784,Z1126⟩⟩,⟨⟨Z146,(R u96 Z1538 96),Z2787,Z3959⟩,⟨Z542,(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4119⟩,⟨(R u82 Z901 82),(R u110 (R u98 Z2160 98) 110),Z3560,(R u82 Z901 82)⟩,⟨Z1224,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3829,Z1224⟩⟩,⟨⟨(R Z272 u2 2),(R u34 (R u1 Z1668 1) 34),Z2897,Z4008⟩,⟨(R Z617 u108 108),Z2011,(R u63 Z3235 63),Z4137⟩,⟨(R u18 Z972 18),Z2230,Z3613,(R u18 Z972 18)⟩,⟨(R (R Z1283 u91 91) u93 93),(R (R Z2615 u55 55) u59 59),Z3880,(R (R Z1283 u91 91) u93 93)⟩⟩,⟨⟨Z330,Z1792,(R (R Z2959 u123 123) u125 125),(R Z4054 u93 93)⟩,⟨(R u15 (R u13 Z726 13) 15),Z2051,Z3335,Z4161⟩,⟨Z1038,(R u110 Z2362 110),Z3697,Z1038⟩,⟨(R u82 Z1332 82),Z2671,Z3909,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1440,(R (R Z2752 u119 119) u125 125),(R Z3943 u87 87)⟩,⟨Z486,Z1892,Z3004,Z4105⟩,⟨(R u96 Z823 96),Z2102,Z3505,(R u96 Z823 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2396 63),Z3792,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u96 Z1542 96),Z2799,(R Z3986 u93 93)⟩,⟨Z565,Z1958,Z3177,Z4123⟩,⟨(R u82 Z907 82),(R Z2193 u59 59),Z3578,(R u82 Z907 82)⟩,⟨(R u96 Z1228 96),Z2512,Z3837,(R u96 Z1228 96)⟩⟩,⟨⟨Z281,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨(R u15 (R u13 Z630 13) 15),Z2019,(R u63 Z3267 63),Z4141⟩,⟨(R u82 Z997 82),Z2240,Z3637,(R u82 Z997 82)⟩,⟨(R u18 Z1293 18),Z2623,Z3884,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R u34 Z1802 34),Z2965,(R Z4059 u93 93)⟩,⟨(R u15 Z778 15),(R Z2059 u100 100),Z3343,(R u15 Z778 15)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u110 Z2367 110),Z3735,(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2682,Z3914,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u13 Z1455 13),Z2762,Z3950⟩,⟨(R Z510 u66 66),(R Z1903 u97 97),Z3071,Z4110⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2115 u97 97),Z3539,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1185,(R u63 (R u15 Z2402 15) 63),Z3803,Z1185⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R u96 (R u95 Z1635 95) 96),Z2859,Z3995⟩,⟨Z594,(R Z1984 u55 55),(R Z3199 u61 61),Z4128⟩,⟨(R u27 Z922 27),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3585,(R u27 Z922 27)⟩,⟨(R u27 Z1239 27),(R (R Z2538 u97 97) u114 114),Z3858,(R u27 Z1239 27)⟩⟩,⟨⟨Z300,Z1764,Z2912,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u15 (R u13 Z634 13) 15),Z2028,Z3317,Z4149⟩,⟨(R u82 Z1010 82),(R (R Z2297 u46 46) u61 61),Z3651,(R u82 Z1010 82)⟩,⟨(R u18 Z1306 18),(R (R Z2646 u119 119) u123 123),Z3896,(R u18 Z1306 18)⟩⟩,⟨⟨Z403,Z1854,Z2971,(R Z4063 u93 93)⟩,⟨(R u15 Z784 15),Z2067,Z3460,(R u15 Z784 15)⟩,⟨(R u18 Z1094 18),(R u110 Z2371 110),Z3759,(R u18 Z1094 18)⟩,⟨Z1394,(R (R Z2699 u100 100) u114 114),(R Z3924 u93 93),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 Z1404 27),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R u13 (R u1 Z424 1) 13),Z1875,Z2992,Z4091⟩,⟨Z816,Z2086,Z3467,Z816⟩,⟨(R u82 Z1115 82),(R u110 Z2379 110),Z3765,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1509,Z2781,Z3956⟩,⟨(R u27 (R u15 Z524 15) 27),(R u110 (R u98 Z1936 98) 110),(R Z3094 u59 59),Z4115⟩,⟨(R u82 (R u65 Z866 65) 82),(R u110 (R u98 Z2148 98) 110),Z3546,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1208 u32 32),(R Z2459 u46 46),Z3817,(R Z1208 u32 32)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u96 Z1658 96) u128 128),(R Z2881 u55 55),Z4003⟩,⟨(R Z614 u108 108),(R (R Z2008 u111 111) u119 119),(R u110 Z3222 110),Z4133⟩,⟨(R (R Z964 u87 87) u91 91),Z2224,Z3595,(R (R Z964 u87 87) u91 91)⟩,⟨Z1260,(R u34 (R u18 Z2561 18) 34),Z3874,Z1260⟩⟩,⟨⟨(R u15 Z317 15),Z1789,Z2946,(R Z4032 u87 87)⟩,⟨(R u110 Z716 110),Z2045,Z3327,Z4157⟩,⟨Z1027,(R u110 Z2358 110),Z3684,Z1027⟩,⟨(R u82 Z1325 82),Z2664,Z3906,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1437 96),(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨(R u65 Z446 65),Z1882,Z2998,Z4101⟩,⟨(R u96 Z820 96),Z2093,Z3495,(R u96 Z820 96)⟩,⟨Z1130,(R u63 Z2390 63),Z3786,Z1130⟩⟩,⟨⟨Z172,(R u96 Z1539 96),Z2793,Z3960⟩,⟨Z547,(R u110 (R u98 Z1948 98) 110),(R (R Z3119 u123 123) u128 128),Z4120⟩,⟨(R u82 Z902 82),(R u110 (R u98 Z2161 98) 110),Z3574,(R u82 Z902 82)⟩,⟨(R u96 Z1225 96),Z2488,Z3830,(R u96 Z1225 96)⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1669 1) 34),Z2898,Z4009⟩,⟨(R u15 (R u13 Z621 13) 15),Z2013,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4138⟩,⟨(R u18 Z981 18),Z2233,Z3620,(R u18 Z981 18)⟩,⟨(R Z1286 u93 93),(R (R Z2616 u55 55) u59 59),Z3881,(R Z1286 u93 93)⟩⟩,⟨⟨Z333,(R (R Z1794 u97 97) u100 100),(R (R Z2960 u123 123) u125 125),(R Z4055 u93 93)⟩,⟨(R u15 (R u13 Z735 13) 15),Z2052,Z3337,Z4163⟩,⟨Z1039,(R u110 Z2363 110),Z3706,Z1039⟩,⟨Z1337,Z2673,Z3910,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1444 u91 91),Z2753,(R Z3945 u93 93)⟩,⟨Z489,Z1893,Z3007,Z4106⟩,⟨Z830,Z2103,Z3524,Z830⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 (R u15 Z2398 15) 63),Z3793,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),(R Z1551 u93 93),(R Z2802 u114 114),Z3991⟩,⟨Z571,Z1965,Z3188,Z4124⟩,⟨(R u82 Z910 82),(R Z2195 u59 59),Z3579,(R u82 Z910 82)⟩,⟨(R Z1231 u87 87),Z2513,Z3840,(R Z1231 u87 87)⟩⟩,⟨⟨Z282,Z1746,(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨(R u15 (R u13 Z631 13) 15),Z2020,(R u63 Z3269 63),Z4143⟩,⟨(R u82 Z998 82),Z2242,Z3639,(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),(R (R Z2641 u119 119) u123 123),Z3885,(R u18 Z1297 18)⟩⟩,⟨⟨Z377,(R u34 Z1810 34),Z2966,(R Z4060 u93 93)⟩,⟨(R u15 Z779 15),(R Z2060 u100 100),Z3375,(R u15 Z779 15)⟩,⟨(R u18 Z1077 18),(R u110 Z2368 110),Z3739,(R u18 Z1077 18)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2691,Z3916,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u13 Z1464 13),Z2767,Z3951⟩,⟨Z512,Z1905,Z3085,Z4111⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3540,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1186,Z2435,Z3806,Z1186⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u95 Z1637 95) 96),Z2871,Z3997⟩,⟨Z599,Z1985,(R (R Z3200 u46 46) u61 61),Z4129⟩,⟨(R u27 Z934 27),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3586,(R u27 Z934 27)⟩,⟨Z1245,(R (R Z2539 u97 97) u114 114),Z3861,Z1245⟩⟩,⟨⟨(R u15 Z308 15),Z1766,(R (R Z2933 u59 59) u61 61),(R Z4020 u87 87)⟩,⟨(R u13 Z643 13),Z2031,Z3318,Z4151⟩,⟨(R u82 Z1011 82),(R u110 Z2307 110),Z3661,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2647,Z3898,(R u82 Z1316 82)⟩⟩,⟨⟨Z404,Z1855,Z2972,(R Z4064 u93 93)⟩,⟨(R u15 Z786 15),Z2070,Z3462,(R u15 Z786 15)⟩,⟨(R u82 Z1103 82),(R u110 Z2374 110),Z3761,(R u82 Z1103 82)⟩,⟨(R u27 Z1397 27),Z2700,Z3928,(R u27 Z1397 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1420 u32 32),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R u65 Z434 65),Z1877,Z2994,Z4093⟩,⟨(R u96 Z817 96),Z2088,Z3488,(R u96 Z817 96)⟩,⟨(R u82 Z1120 82),(R u110 Z2380 110),Z3773,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1510,Z2782,Z3957⟩,⟨(R u27 (R u15 Z529 15) 27),(R u98 Z1937 98),(R Z3096 u59 59),Z4116⟩,⟨(R u18 Z890 18),(R u98 Z2151 98),Z3547,(R u18 Z890 18)⟩,⟨(R u96 Z1222 96),Z2460,Z3823,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1663 1) 34),(R Z2883 u55 55),Z4006⟩,⟨(R Z615 u108 108),(R (R Z2009 u111 111) u119 119),(R u110 Z3223 110),Z4135⟩,⟨Z970,Z2228,Z3596,Z970⟩,⟨Z1271,Z2594,Z3875,Z1271⟩⟩,⟨⟨(R u15 Z318 15),Z1790,Z2947,(R Z4051 u93 93)⟩,⟨(R Z718 u77 77),Z2046,Z3328,Z4158⟩,⟨Z1032,(R u110 Z2359 110),Z3686,Z1032⟩,⟨(R u82 Z1328 82),Z2665,Z3907,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1438 96),(R Z2749 u119 119),Z3941⟩,⟨(R u65 Z447 65),Z1886,Z3001,Z4103⟩,⟨Z821,Z2094,Z3496,Z821⟩,⟨Z1141,(R u63 (R u15 Z2392 15) 63),Z3787,Z1141⟩⟩,⟨⟨Z184,(R u96 Z1540 96),Z2794,(R Z3982 u87 87)⟩,⟨(R (R Z559 u79 79) u91 91),(R u110 (R u98 Z1949 98) 110),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4121⟩,⟨(R u82 Z903 82),Z2170,Z3575,(R u82 Z903 82)⟩,⟨(R u96 Z1226 96),Z2499,Z3833,(R u96 Z1226 96)⟩⟩,⟨⟨Z276,(R u34 (R Z1729 u2 2) 34),Z2901,Z4010⟩,⟨(R u15 (R u13 Z622 13) 15),Z2014,(R u63 Z3265 63),Z4139⟩,⟨(R u18 Z983 18),Z2235,Z3632,(R u18 Z983 18)⟩,⟨Z1288,(R (R Z2619 u55 55) u59 59),Z3882,Z1288⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1795 u97 97) u100 100),(R (R Z2961 u123 123) u125 125),(R Z4056 u93 93)⟩,⟨(R (R u15 Z749 15) u31 31),Z2053,Z3339,Z4164⟩,⟨Z1043,(R u110 Z2364 110),Z3719,Z1043⟩,⟨(R u27 Z1344 27),Z2678,Z3912,(R u27 Z1344 27)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1452,Z2755,Z3947⟩,⟨Z497,Z1894,(R Z3016 u114 114),Z4108⟩,⟨(R u18 (R u1 Z833 1) 18),Z2106,Z3536,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2399 63),Z3799,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u95 Z1633 95) 96),(R Z2804 u114 114),Z3993⟩,⟨Z584,(R Z1982 u55 55),Z3195,Z4125⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2196 u59 59),Z3581,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1235,Z2525,Z3848,Z1235⟩⟩,⟨⟨Z287,Z1751,(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨(R u15 (R u13 Z632 13) 15),Z2021,(R u63 Z3270 63),Z4145⟩,⟨(R u82 Z1000 82),Z2243,Z3641,(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),(R (R Z2642 u119 119) u123 123),Z3886,(R u18 Z1299 18)⟩⟩,⟨⟨Z391,(R u34 Z1811 34),Z2968,(R Z4061 u93 93)⟩,⟨(R u15 Z781 15),Z2064,Z3395,(R u15 Z781 15)⟩,⟨(R u18 Z1087 18),(R u110 Z2369 110),Z3756,(R u18 Z1087 18)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2696 u100 100) u114 114),Z3917,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1469 u31 31) u61 61),Z2768,Z3952⟩,⟨(R u27 (R u15 Z518 15) 27),(R u34 Z1911 34),Z3086,Z4112⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2119 34),Z3542,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1188,Z2453,Z3809,Z1188⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u95 Z1638 95) 96),Z2872,Z3998⟩,⟨Z605,Z1991,(R (R Z3201 u46 46) u61 61),Z4130⟩,⟨(R u27 Z935 27),(R (R Z2220 u108 108) u123 123),Z3591,(R u27 Z935 27)⟩,⟨(R u27 Z1247 27),(R u34 (R u18 Z2551 18) 34),Z3866,(R u27 Z1247 27)⟩⟩,⟨⟨(R u15 Z309 15),Z1768,(R (R Z2934 u59 59) u61 61),(R Z4023 u87 87)⟩,⟨Z671,Z2039,Z3319,Z4153⟩,⟨(R u82 Z1012 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3670,(R u82 Z1012 82)⟩,⟨(R u82 Z1319 82),Z2652,Z3899,(R u82 Z1319 82)⟩⟩,⟨⟨Z405,Z1866,Z2977,Z4079⟩,⟨Z788,Z2074,Z3463,Z788⟩,⟨(R u82 Z1107 82),(R u110 Z2375 110),Z3762,(R u82 Z1107 82)⟩,⟨(R u27 Z1398 27),Z2710,Z3929,(R u27 Z1398 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
