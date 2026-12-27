import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2209567 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469690) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 16711868629) (lf 3195139)) (node (node (lf 113809185431691) (lf 136355146301546) (lf 113809185431691) (lf 113809185431691)) (lf 8120639529) (lf 6510338135) (lf 3277117)) (node (lf 3959660571) (lf 127008023109831) (lf 132506789159081) (lf 3244397)) (node (lf 417827) (lf 53331750412305) (lf 2007157) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 1008923978503880856) (lf 3375385)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 15101206689) (lf 3408207)) (node (lf 119857237680266) (lf 13490512009) (lf 129207784521898) (lf 3309941)) (node (lf 6912598055) (lf 1080987069898621072) (lf 139104933028053) (lf 123155772080156))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 63225878437907) (lf 990912328639266970) (lf 3309863)) (node (lf 12013723795) (lf 1135011022027194524) (lf 57731273482311) (lf 3440987)) (node (lf 8117288054694580748428) (lf 99740291233316286277107722) (lf 1974385) (lf 3359103)) (node (lf 15637815465) (lf 120410819158163) (lf 16712114361) (lf 14630469667))) (node (node (node (lf 13624500363) (lf 133055940280416) (lf 13624500363) (lf 13624500363)) (lf 12685090997) (lf 105181121517887267174711324) (lf 3309875)) (node (lf 83573018345606) (lf 11953940565911115726914) (lf 66527500755017) (lf 3359079)) (node (lf 2214797329) (lf 12322848423588720623686) (lf 132506722107568) (lf 119856431841296)) (node (lf 1053936882281627786) (lf 14832804051) (lf 139104127525053) (lf 475182)))) (node (node (node (node (lf 1204363) (lf 15704342586) (lf 1204363) (lf 1204363)) (lf 1360113478899417126) (lf 15101255833) (lf 3326211)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 16711622837) (lf 6376087631) (lf 3178821)) (node (lf 50031738724379) (lf 963883583378350214) (lf 1925227) (lf 3375473)) (node (lf 1466531) (lf 62128917192721) (lf 68727329415253) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 16174686377) (lf 51133398278219) (lf 3359007)) (node (lf 1204243) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 51129237069845) (lf 1646729) (lf 68726792478765) (lf 3424633)) (node (lf 1384489) (lf 63228026200147) (lf 1135043461982863540) (lf 131951865233436))) (node (node (node (lf 5033385995) (lf 123159932829786) (lf 5033385995) (lf 5033385995)) (lf 133052988022946) (lf 120410617757850) (lf 3326251)) (node (lf 14161436819) (lf 1515697) (lf 1612345298024710182) (lf 3244381)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 70926084153393) (lf 3473791)) (node (lf 1400875) (lf 133605092909203) (lf 70926889558077) (lf 15435874339))) (node (node (node (lf 95118293082253) (lf 15704342629) (lf 95118293082253) (lf 95118293082253)) (lf 16443220149) (lf 139103053766869) (lf 3473719)) (node (lf 1253401) (lf 47834058006599) (lf 66528037642281) (lf 3506535)) (node (lf 88521223381137) (lf 114912858300615) (lf 64329148424243) (lf 128652524994576)) (node (lf 7315234859) (lf 2007253) (lf 139104060407996) (lf 14630469678)))) (node (node (node (node (lf 1105927) (lf 16912449594) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 16711950549) (lf 3514795)) (node (lf 97316511015049) (lf 1116994424494424216) (lf 778319) (lf 3293509)) (node (lf 6107127819) (lf 5436416071) (lf 1630362445917470762) (lf 3506545)) (node (lf 1417385) (lf 132506252353743) (lf 112434676543674628493180980) (lf 136349643374616))) (node (node (node (lf 22541666230281) (lf 133054732320846) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 12765570287955625001034) (lf 3490079)) (node (lf 5570256915) (lf 11658900734476825231388) (lf 128658297348258) (lf 3359063)) (node (lf 103914386186381) (lf 58829174317131) (lf 110016824881924623227781164) (lf 3187075)) (node (lf 3825606697) (lf 63227757748243) (lf 2039929) (lf 376867))) (node (node (node (lf 10403029131) (lf 131956025983066) (lf 10403029131) (lf 10403029131)) (lf 4094074931) (lf 68725987057755) (lf 3457327)) (node (lf 86321931657363) (lf 103366442483872) (lf 127558852821158) (lf 3440993)) (node (lf 157236471267354) (lf 6241755211) (lf 13577380161131920359472) (lf 85771570872336)) (node (lf 32438747488267) (lf 1744981) (lf 68726792364093) (lf 16107044899))) (node (node (node (lf 3154255887) (lf 16912449637) (lf 3154255887) (lf 3154255887)) (lf 170428060811302) (lf 123709890928797) (lf 3359035)) (node (lf 101715094462613) (lf 56630687883271) (lf 136905372803303) (lf 3309929)) (node (lf 123705863938193) (lf 114363102478478) (lf 1666395090623021106) (lf 138548129792016)) (node (lf 11879686315) (lf 1761367) (lf 8658067577) (lf 15704342574)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 62125695688745) (lf 15101141145) (lf 3391755)) (node (lf 114910844559501) (lf 32439015923739) (lf 12987084341976450695200) (lf 3342663)) (node (lf 120407060603027) (lf 7047028745) (lf 130307900137643) (lf 3506547)) (node (lf 1368103) (lf 123709085524113) (lf 136905641320629) (lf 10469457948))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 63225475784723) (lf 121510733439179) (lf 3260709)) (node (lf 10403094675) (lf 16980091053) (lf 860261) (lf 3490135)) (node (lf 121506572181645) (lf 58829174300683) (lf 139104396091565) (lf 3416479)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 1693423836756607032) (lf 13825064995))) (node (node (node (lf 11476787339) (lf 15033213024) (lf 11476787339) (lf 11476787339)) (lf 12416622771) (lf 53332555767837) (lf 3211569)) (node (lf 954862087250813074) (lf 811075) (lf 1908841) (lf 3539297)) (node (lf 1318945) (lf 1695823) (lf 132506789224625) (lf 9664151568)) (node (lf 90067113590792198824411146) (lf 7852499029) (lf 14020102025498287898684) (lf 16643981347))) (node (node (node (lf 5301723147) (lf 136354877866086) (lf 5301723147) (lf 5301723147)) (lf 1515577) (lf 1008927827197329564) (lf 3506491)) (node (lf 12416393365) (lf 118211393167559) (lf 136904835915945) (lf 3457387)) (node (lf 15100813465) (lf 53331750412365) (lf 134156727894194) (lf 10200924184)) (node (lf 12685025453) (lf 1540282755446358086) (lf 8658034785) (lf 16912449582))))) (node (node (node (node (node (lf 1138823) (lf 15033172026) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 14430150809) (lf 3227907)) (node (node (lf 113809185431687) (lf 138554169589866) (lf 113809185431687) (lf 113809185431687)) (lf 8120639513) (lf 6510338127) (lf 3309885)) (node (lf 6107144219) (lf 118211393151111) (lf 1080992019110232232) (lf 3309933)) (node (lf 811043) (lf 62127843434513) (lf 68727597867123) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 117661569302606) (lf 10134610055) (lf 10134610055)) (lf 16174686381) (lf 1117010369560772760) (lf 3424537)) (node (lf 7674638256168252850316) (lf 1548349) (lf 123709823778976) (lf 3457359)) (node (lf 119857170497674) (lf 1712329) (lf 1941613) (lf 3342709)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 139104933028021) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 92487031319405306755432466) (lf 120960977617050) (lf 3162411)) (node (lf 14161207443) (lf 1548473) (lf 1612345848116297798) (lf 3473755)) (node (lf 8117414157133615939732) (lf 129207314800843) (lf 70926084186217) (lf 3383707)) (node (lf 12416524425) (lf 133604958691475) (lf 16712016057) (lf 14631067738))) (node (node (node (lf 7453250302387237781643) (lf 136354475212896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622741) (lf 123709890978005) (lf 3359031)) (node (lf 117657945956498) (lf 1745097) (lf 66527500754985) (lf 3408231)) (node (lf 6509830169) (lf 12322848423588720623630) (lf 1085497268139327664) (lf 123154966773776)) (node (lf 1417261) (lf 16443416787) (lf 139104597410012) (lf 548910)))) (node (node (node (node (lf 1335435) (lf 16107044922) (lf 1335435) (lf 1335435)) (lf 1360113478899417102) (lf 16711868617) (lf 3350935)) (node (node (lf 26939175837705) (lf 136355683172466) (lf 26939175837705) (lf 26939175837705)) (lf 12416524441) (lf 778331) (lf 3195205)) (node (lf 3959644179) (lf 1035941177416278150) (lf 59930565173323) (lf 3441009)) (node (lf 1859747) (lf 123709085573321) (lf 68727329415221) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 51133398278171) (lf 3408159)) (node (lf 1812111379) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 51131384569877) (lf 15638012041) (lf 68727060930637) (lf 3449251)) (node (lf 3288670247) (lf 63227623530515) (lf 1117027414004367540) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 14630559834) (lf 5033517067) (lf 5033517067)) (lf 133052920774802) (lf 1810525) (lf 3359023)) (node (lf 7748434236364146507923) (lf 1450145) (lf 128108608643271) (lf 3318163)) (node (lf 2214813711) (lf 119860593516682) (lf 13577380161132188991568) (lf 3506559)) (node (lf 32438747504683) (lf 133605361344659) (lf 68727329366109) (lf 15436374118))) (node (node (node (lf 94567664820362) (lf 16107044965) (lf 94567664820362) (lf 94567664820362)) (lf 16443154581) (lf 121510733455517) (lf 3506487)) (node (lf 1261038684137005076) (lf 56630687899719) (lf 108807456308923179341512744) (lf 3539303)) (node (lf 10805813401) (lf 113813078204559) (lf 1666395641519816786) (lf 131951059927056)) (node (lf 4094042157) (lf 1745045) (lf 1139544861982818492) (lf 15033172014)))) (node (node (node (node (lf 1006706695) (lf 13825065027) (lf 1006706695) (lf 1006706695)) (lf 26941189365777) (lf 15101239449) (lf 3547567)) (node (lf 114908697059465) (lf 33539064487979) (lf 1843297) (lf 3342661)) (node (lf 6107389979) (lf 7047028807) (lf 1630362445917274154) (lf 3359091)) (node (lf 1482921) (lf 123709085573265) (lf 112434676557187076642734132) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 136353267253326) (lf 40133852274697) (lf 40133852274697)) (lf 3959857203) (lf 12765570287955625000986) (lf 3522847)) (node (lf 5570453523) (lf 12685058205) (lf 133056343859362) (lf 3408215)) (node (lf 121506572230797) (lf 58829040082955) (lf 139104396091627) (lf 3219847)) (node (lf 7046832169) (lf 63228026183699) (lf 66528306077753) (lf 1335342))) (node (node (node (lf 11476770955) (lf 133055537627226) (lf 11476770955) (lf 11476770955)) (lf 7852171315) (lf 53332555816989) (lf 3506479)) (node (lf 99516339658901) (lf 581699) (lf 1044962122311188646) (lf 3473761)) (node (lf 1288081172622163982) (lf 7315497035) (lf 132507057856721) (lf 9663963152)) (node (lf 58827831894059) (lf 6241820755) (lf 14020102025498824900700) (lf 16107462768))) (node (node (node (lf 5301739535) (lf 128658296356966) (lf 5301739535) (lf 5301739535)) (lf 20804206642) (lf 139103322218653) (lf 3391803)) (node (lf 101715094462601) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3342697)) (node (lf 15100813469) (lf 114363102445710) (lf 134706483716307) (lf 85772107743256)) (node (lf 12684992683) (lf 1540282755446358086) (lf 8658067569) (lf 16107044910)))) (node (node (node (node (lf 9666409167489381498887) (lf 16107044931) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 62125695688721) (lf 16711950489) (lf 3391763)) (node (lf 114910844690577) (lf 1414163272303001642) (lf 106390194929471084095471648) (lf 3162443)) (node (lf 120407060603019) (lf 14027399367) (lf 129758144512202) (lf 3539315)) (node (lf 3154452519) (lf 132505178546321) (lf 139104664576213) (lf 113260167282716))) (node (node (node (lf 110512261177481) (lf 14362124374) (lf 110512261177481) (lf 110512261177481)) (lf 3959840787) (lf 121510733373595) (lf 3309861)) (node (lf 12013707411) (lf 16980091037) (lf 893029) (lf 3539287)) (node (lf 121508719730837) (lf 58829979607051) (lf 131957302050988) (lf 3441021)) (node (lf 12416524455) (lf 120410953392339) (lf 1693423836756508728) (lf 13825761358))) (node (node (node (lf 13624270987) (lf 126458870415456) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 68725987057741) (lf 3244337)) (node (lf 954862087519248530) (lf 630857) (lf 66528037642343) (lf 3162467)) (node (lf 2214830105) (lf 44535523139655) (lf 132506990739664) (lf 9664225296)) (node (lf 90068884478223274941366282) (lf 6241820693) (lf 139104664527069) (lf 16644333688))) (node (node (node (lf 3154239495) (lf 138553901154406) (lf 3154239495) (lf 3154239495)) (lf 3825639449) (lf 1135028616763703452) (lf 3522875)) (node (lf 12416393353) (lf 127007486189767) (lf 128108608430249) (lf 3506539)) (node (lf 15100813457) (lf 62127843434573) (lf 134156727763122) (lf 10201022488)) (node (lf 15906250925) (lf 14430134471) (lf 8657969249) (lf 548922))))) (node (node (node (node (node (lf 1204359) (lf 827450) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 15101255881) (lf 3260675)) (node (node (lf 79174434898054) (lf 133057014022256) (lf 79174434898054) (lf 79174434898054)) (lf 11511308765289616048152) (lf 794719) (lf 3350935)) (node (lf 32437539397651) (lf 127007486173319) (lf 1117020816129196200) (lf 3342701)) (node (lf 1368227) (lf 62128917192781) (lf 66528306159701) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 1117015867118911640) (lf 3490073)) (node (lf 7674638256168252850312) (lf 33539064504349) (lf 1859683) (lf 3490127)) (node (lf 1286173) (lf 15638077641) (lf 68727060930667) (lf 3252619)) (node (lf 127004935774343) (lf 50033618231379) (lf 139104664330421) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 133602810945683) (lf 120960977551514) (lf 3244331)) (node (lf 12013756563) (lf 1548465) (lf 1612345848116297766) (lf 3490139)) (node (lf 8117414157133615939724) (lf 120410416439435) (lf 62129722695761) (lf 3408255)) (node (lf 15637881001) (lf 133605361377491) (lf 136905574121656) (lf 15033172003))) (node (node (node (lf 15944059559947) (lf 138553498501216) (lf 15944059559947) (lf 15944059559947)) (lf 16443187381) (lf 139103322218715) (lf 3408183)) (node (lf 117657945956486) (lf 1736904) (lf 57731273269289) (lf 3424615)) (node (lf 6509830161) (lf 12322848423588720590862) (lf 1990771) (lf 9664503824)) (node (lf 3288703019) (lf 14295916693) (lf 139104597409980) (lf 13825065006)))) (node (node (node (node (lf 1335443) (lf 16241279034) (lf 1335443) (lf 1335443)) (lf 1360113478899384334) (lf 14430052505) (lf 3449251)) (node (node (lf 44533509398537) (lf 138554706460786) (lf 44533509398537) (lf 44533509398537)) (lf 16711622825) (lf 6376054863) (lf 3227973)) (node (lf 6107127827) (lf 1035945575462789254) (lf 58830516477995) (lf 3457393)) (node (lf 434217) (lf 132505178595529) (lf 68727597867093) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 51133398212635) (lf 3440927)) (node (lf 3422724115) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3293523)) (node (lf 86322065875085) (lf 1663051) (lf 68727060930605) (lf 3506553)) (node (lf 3825541159) (lf 63228026216531) (lf 1135041812513849524) (lf 136349911810076))) (node (node (node (lf 80396297311661228071944203) (lf 126458467762266) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1482805) (lf 53332555817045) (lf 3408175)) (node (lf 29139004497941) (lf 12685090993) (lf 128108608413863) (lf 3375457)) (node (lf 6375563279) (lf 128656686538890) (lf 13577380161132188991536) (lf 3539327)) (node (lf 58827026571307) (lf 981902380739747986) (lf 68727329366077) (lf 15704342563))) (node (node (node (lf 94568470126730) (lf 16241279077) (lf 94568470126730) (lf 94568470126730)) (lf 9002857885867424759956) (lf 139103053766813) (lf 3522871)) (node (lf 1261038684137005064) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3178857)) (node (lf 123705863938201) (lf 114363102478534) (lf 1666395641519816754) (lf 133050571571216)) (node (lf 7315267629) (lf 16443482325) (lf 1056863) (lf 827438)))) (node (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 62125695688749) (lf 16711852185) (lf 3383707)) (node (lf 114909770817679) (lf 33539064487963) (lf 53332555735073) (lf 3162439)) (node (lf 50031738707987) (lf 7047094345) (lf 1630361895557480490) (lf 3391859)) (node (lf 1482925) (lf 132505178595473) (lf 139104933028083) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 138552290541646) (lf 84122371432583) (lf 84122371432583)) (lf 7717953587) (lf 12765570287955624935450) (lf 3178789)) (node (lf 10109185075051814354963) (lf 16980091061) (lf 133056612294818) (lf 3424599)) (node (lf 103914654638221) (lf 58829979639883) (lf 132507057873069) (lf 3375485)) (node (lf 7046897705) (lf 102157552558725185994768402) (lf 1693423836756607080) (lf 475171))) (node (node (node (lf 13624254603) (lf 136354072559706) (lf 13624254603) (lf 13624254603)) (lf 4094107701) (lf 68725718605853) (lf 3522863)) (node (lf 117108525703317) (lf 614467) (lf 127558852591782) (lf 3490145)) (node (lf 157236471267342) (lf 6241787981) (lf 132507057856689) (lf 10939924496)) (node (lf 58827026554891) (lf 7852433491) (lf 14020102025498824900668) (lf 16241279011))) (node (node (node (lf 43433863553039) (lf 131956831289446) (lf 43433863553039) (lf 43433863553039)) (lf 20804206630) (lf 139103053717661) (lf 3440955)) (node (lf 10268893321) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3391851)) (node (lf 10805780625) (lf 113813011087502) (lf 134706483716275) (lf 10200834072)) (node (lf 11611234445) (lf 188022797295698) (lf 8658067553) (lf 16241279022)))) (node (node (node (node (lf 9597689991) (lf 16241279043) (lf 9597689991) (lf 9597689991)) (lf 11215841098488869093392) (lf 16711753881) (lf 3178773)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 12987084341976450596896) (lf 3244363)) (node (lf 85772310036618) (lf 1646791) (lf 129758144512170) (lf 3178869)) (node (lf 6912548903) (lf 132506252353681) (lf 139104664576181) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 126458199326806) (lf 900812294652502150) (lf 900812294652502150)) (lf 7718002739) (lf 120410684874907) (lf 3326245)) (node (lf 14161191059) (lf 139100905971869) (lf 958565) (lf 3359067)) (node (lf 121508719730829) (lf 99739700883462732043010058) (lf 138554371817644) (lf 3506557)) (node (lf 15637749927) (lf 133605092925651) (lf 16712114409) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 128657893703776) (lf 11476885643) (lf 11476885643)) (lf 12148170901) (lf 53332555702301) (lf 3326257)) (node (lf 118207768879251) (lf 696393) (lf 62129454243913) (lf 3309923)) (node (lf 2214830097) (lf 44535523139599) (lf 132506990739632) (lf 113259361976336)) (node (lf 90068884532266470469812234) (lf 7852433429) (lf 139104664527037) (lf 16912449571))) (node (node (node (lf 5301723143) (lf 131957099724906) (lf 5301723143) (lf 5301723143)) (lf 8120639541) (lf 1135030266232471708) (lf 3178813)) (node (lf 6789122479188201341064) (lf 113812943986823) (lf 136905372803273) (lf 3539307)) (node (lf 319523) (lf 53331750412361) (lf 1099011914909499570) (lf 10201096216)) (node (lf 12684992653) (lf 118211594469526) (lf 3162371) (lf 13825065018))))) (node (node (node (node (node (lf 1335431) (lf 15435874362) (lf 1335431) (lf 1335431)) (lf 25841409253391) (lf 16711950551) (lf 3293443)) (node (node (lf 113259295359110) (lf 136355548954736) (lf 113259295359110) (lf 113259295359110)) (lf 12416622745) (lf 6376087639) (lf 3547567)) (node (lf 32437539397643) (lf 127008023044231) (lf 1117024664621220008) (lf 3285391)) (node (lf 1400995) (lf 62128917192777) (lf 66528306159669) (lf 10201374744))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (lf 11879653521) (lf 1794139) (lf 3522841)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 63229100089443) (lf 3539279)) (node (lf 33537319477275) (lf 1908937) (lf 62129722712109) (lf 3375481)) (node (lf 92370185240710) (lf 63227757764691) (lf 1135043461982863572) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 98968060313746) (lf 990912328639266970) (lf 3309867)) (node (lf 14161240211) (lf 1548449) (lf 1612345848116068390) (lf 3539291)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 62129722695729) (lf 3441023)) (node (lf 15637749897) (lf 120410953375891) (lf 2072701) (lf 15033720928))) (node (node (node (lf 86321394720907) (lf 15435874405) (lf 86321394720907) (lf 86321394720907)) (lf 12685058197) (lf 123709890977949) (lf 3424567)) (node (lf 117657878806662) (lf 1630279) (lf 66528037642313) (lf 3457383)) (node (lf 18143888220177) (lf 12322848423038629232654) (lf 64329148555347) (lf 126453501706256)) (node (lf 4094009387) (lf 1810645) (lf 139104597278908) (lf 14362001454)))) (node (node (node (node (lf 89070240874630) (lf 16643981370) (lf 89070240874630) (lf 89070240874630)) (lf 1360112928808026126) (lf 16711868569) (lf 3482023)) (node (node (lf 97316511015053) (lf 138555109113976) (lf 97316511015053) (lf 97316511015053)) (lf 16711622809) (lf 778327) (lf 3260741)) (node (lf 3959644171) (lf 1646665) (lf 1630362445917470794) (lf 3482023)) (node (lf 10773348927599370633250) (lf 114912858284177) (lf 68727597867061) (lf 133051108442136))) (node (node (node (lf 13745036271623) (lf 131955220676686) (lf 13745036271623) (lf 13745036271623)) (lf 1080961228892078224) (lf 50033349713947) (lf 3473695)) (node (lf 3422773267) (lf 11658617006051033448476) (lf 133606435250403) (lf 3342675)) (node (lf 103914386186389) (lf 50033081294923) (lf 110016824868412175078228012) (lf 3539321)) (node (lf 7046766631) (lf 50033618214931) (lf 1135043461982617780) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 128657491050586) (lf 9597722763) (lf 9597722763)) (lf 3825639475) (lf 53332555817037) (lf 3440943)) (node (lf 10182981059645553156114) (lf 12685025441) (lf 127558852821190) (lf 3408225)) (node (lf 157232310468622) (lf 128657491845258) (lf 13577380161132188794928) (lf 83572547584016)) (node (lf 58827831877675) (lf 1089988771796639890) (lf 68727329235005) (lf 15704809578))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 3825623079) (lf 139103322218709) (lf 3309881)) (node (lf 84122774184073) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 10805813393) (lf 936862535504150670) (lf 1666395641519685682) (lf 136349106503696)) (node (lf 7315365933) (lf 14832803989) (lf 25636634718) (lf 15435874350)))) (node (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 26941189333009) (lf 16711950537) (lf 3424519)) (node (lf 97316510998665) (lf 33539064422427) (lf 12987084341976450695248) (lf 3211591)) (node (lf 50031738707979) (lf 5436416009) (lf 130307900334283) (lf 3424627)) (node (lf 98967590600866) (lf 132506252353737) (lf 136905641320661) (lf 10469359644))) (node (node (node (lf 92919001391241) (lf 119861129461846) (lf 92919001391241) (lf 92919001391241)) (lf 63225878454323) (lf 12765570287405265141786) (lf 3227941)) (node (lf 10134659219) (lf 12684992669) (lf 827491) (lf 3473751)) (node (lf 103914386137229) (lf 50033081278475) (lf 139104127639725) (lf 3391869)) (node (lf 7046766601) (lf 102158438002440724053245970) (lf 13872528070710125199416) (lf 1335354))) (node (node (node (lf 10403045515) (lf 138553095848026) (lf 10403045515) (lf 10403045515)) (lf 7852204085) (lf 68725987057749) (lf 3178801)) (node (lf 117110136348821) (lf 680003) (lf 127008761233574) (lf 3514795)) (node (lf 157236471218190) (lf 7315628109) (lf 132507057660081) (lf 9664053264)) (node (lf 58827831861259) (lf 5704933397) (lf 14020102025498824769596) (lf 16241680498))) (node (node (node (lf 3154239499) (lf 133056342933606) (lf 3154239499) (lf 3154239499)) (lf 20804157478) (lf 1135030266232520916) (lf 3473723)) (node (lf 101715094446217) (lf 98531217821732469624815622) (lf 136904835915977) (lf 3441003)) (node (lf 123705863905425) (lf 1712209) (lf 134156727894226) (lf 10939990040)) (node (lf 15906218155) (lf 188022797295686) (lf 8658034801) (lf 16643981358)))) (node (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 11216124826914660876304) (lf 1117015867253227720) (lf 3277077)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 123709890896033) (lf 3342667)) (node (lf 119857237680274) (lf 15638012103) (lf 129758144315562) (lf 3277173)) (node (lf 3154436103) (lf 1008921229322158224) (lf 134706483601589) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 7717937171) (lf 120960977617098) (lf 3211559)) (node (lf 10403111059) (lf 139100905906333) (lf 1892455) (lf 3391835)) (node (lf 6936696433977169445004) (lf 99740291179273090748661770) (lf 138554573168812) (lf 3539325)) (node (lf 11879653513) (lf 133605361361107) (lf 136905641238713) (lf 14362632278))) (node (node (node (lf 13624369291) (lf 131956428636256) (lf 13624369291) (lf 13624369291)) (lf 16443154611) (lf 68725987057693) (lf 3162419)) (node (lf 118207768879239) (lf 696397) (lf 62129454243881) (lf 3342691)) (node (lf 6509830173) (lf 43435743043599) (lf 132506990543024) (lf 117657408552976)) (node (lf 94569476931722) (lf 1745107) (lf 139104664395965) (lf 16912769148))) (node (node (node (lf 5301985295) (lf 133056611369066) (lf 5301985295) (lf 5301985295)) (lf 3825541145) (lf 6510338139) (lf 3244349)) (node (lf 1269787) (lf 127008023060679) (lf 136905372803241) (lf 3178861)) (node (lf 352291) (lf 62128917192783) (lf 133605831098546) (lf 113259898847256)) (node (lf 15906349229) (lf 15101255893) (lf 3187075) (lf 14362001466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22463b1821b0fd5 0xd82297c4bb0a5d 0xb92449c37f0906 0xc6c1b848958646) (w 0x1c4105489786ea 0x226e3a186e09133 0x193a314c7430c51 0x227e372889d8e56)) (q (w 0x1c2a450c72b0e51 0x200a385c7290e56 0xc8c21248a38226 0x229e25784ce914b) (w 0x192a206c40d05c9 0x18a4393464b8e86 0x1ca439586d09153 0x136c2da4729893a))) (q (q (w 0x213408988069157 0x22be31486cc915b 0x22c630a87410bdd 0x1b32459c7430e4d) (w 0x1d0c3a048b58e86 0x22e62f786cd116f 0x226c39348bb893a 0x19c63a18670917b)) (q (w 0x132445fc60f0dcd 0x22de45b87269183 0x22cc33148c38bde 0x23161a1843e9167) (w 0xdca463c1bd0a0d 0x1d0c38448c9912a 0x23361c782e49197 0x54c467c6130c65)))) (q (q (q (w 0x234e0d0820891a3 0x17ba46ac64b0e11 0x184c3a648d78e96 0x18ba319c6330bde) (w 0xdd246cc6510e1e 0xb9c1b948db85ce 0x237e17383f291bb 0x54a470c38f06e5)) (q (w 0x122c42448e38226 0x74c10548e5890a 0x23a61c9837291cf 0x16ba32fc7310cbd) (w 0xa9c2ea48eb84ca 0x1b82476c5f10b1e 0xb92370c54b1196 0x23640a948cb8636))) (q (q (w 0x23c60b1815491df 0x156a479c259048d 0xaec0a248f58a66 0x23e61ef889491ef) (w 0x15ea47dc4430946 0xaec40848fd8b2a 0x1cdc39c86ce91ff 0x240e3df800e9203)) (q (w 0x1b52482c6150e69 0x1c3c35149078dae 0x1a9636b86a49213 0x1834333490b8ca6) (w 0x46408d800e8c1b 0x243e3a186bc921b 0x184433c49118d9a 0x245639c86729227))))) (q (q (q (q (w 0x244c36249178c56 0x1edc48688009227 0x1f0e3e1800e9233 0x3a48dc90f0e69) (w 0x1edc007491d8f8e 0xb8430586928f6f 0xe2c172491f8c7a 0x2486180836c8717)) (q (w 0xb92491c7470bdd 0xb92492c4190826 0x100c206492788de 0x24a623288fa881b) (w 0x47a495c60f0ca1 0x208a08fc1210012 0x198a090c491091e 0x22cc13a492d8e86))) (q (q (w 0x24c6118829c925f 0x9d4499c6110cd5 0x1cac35a49358c62 0xfdc49bc62d0d6b) (w 0x1ac63a186b09273 0x39a49dc60d0c59 0x1c3c3a4493d817e 0x19462f78651127f)) (q (w 0x184c32a4941841a 0x250e35886cc8cab 0x18c24a2c7390e6d 0x1b5424d46318c22) (w 0x1efc0cb46118c22 0x251e34482e08f7f 0x18f23efc7df032d 0x1992305c18f0c16)))) (q (q (q (w 0x9dc14e863d922a 0x252e2ca85789293 0x249a4a6c4af0a39 0x1ce435f494f872e) (w 0x53a4a9c6b312a3 0xe4444449559276 0x24243174957906a 0x2104278883c92b3)) (q (w 0x17d42f8886292b7 0x17dc2fd886292bb 0x199e44e866692bf 0x4ec06d489d841a) (w 0x1f9a06dc26707de 0x16c042413b891e 0x552133c37306da 0x122c41b49399272))) (q (q (w 0xd1421f4961891e 0x259626d84c692c7 0x3a4b3c7b3001d 0x121441c47bb8f76) (w 0x121442d4969891e 0x2184253885c92d7 0x12143e3496d890a 0x216c2fc88788f8f)) (q (w 0x83446c815492df 0x232e465856092e3 0x25ce0dc81bd0ac1 0x157c2ae83250a09) (w 0x201c08087a492eb 0x1d2e36b874a92ef 0x221a4bcc63302a9 0x257e4af885f0bf2)))))) (q (q (q (q (q (w 0x25ee19183270ac1 0x147a4bec60f0e19 0xe824bfc1f303fe 0x1c2c2dd498185c6) (w 0xc141b949838a96 0xab40e9829e930b 0x6440ca8290930f 0x262e39587169313)) (q (w 0x1d0c389498d8cea 0x2646291855c931f 0x21324c9c30306e5 0xeec17249958342) (w 0x24164828712932f 0x9c24ccc37706e5 0x2676107899b8cce 0x17f24cfc667041d))) (q (q (w 0x431a89a18e62 0x7340ea89a3831e 0x75626c85b6839b 0x1c524d2c5850b71) (w 0x74c10749a78e72 0x26ae14187849353 0x24d6c32d0a1d 0xc322fec5ff0bfa)) (q (w 0x245437145ff8636 0x26c62c085d4935f 0x16ea4d9c5830add 0xdc2459c2751166) (w 0x19322ffc3750bfe 0x19ce33989b58e72 0x26de40781d30fed 0xb924dcc05903bd)))) (q (q (q (w 0x8f415049bb871a 0x26fe0d0820e937b 0x16e2309c6130cf5 0x68426449c18506) (w 0x12ce0c584b29387 0x19a24e2c6710e69 0xd0c1ba460f8c1e 0x16402d8520938f)) (q (w 0x272e26d85ba9393 0x15b24e6c5330a39 0x124441349cf8b02 0x23941a189d1890a) (w 0x27562c085e293a7 0x275e2c082a30bcd 0x178a4ecc63d04e1 0x12143c249db8a66))) (q (q (w 0x277e11e857093bb 0x10fc4f0c46905c9 0x1f1e3e3800e93c7 0x9ca4f2c3e90b55) (w 0x18d24aac28312aa 0x279e0c786a90e62 0x275238ac9b50e29 0x1faa4eac56b0a46)) (q (w 0x121442e49e9890a 0x27b638786f893d7 0x26f428a89ef8cee 0x27c6430880303a6) (w 0x27ce2f482690bc5 0xa72307c60f0dcd 0x74c28949f5847a 0x27e639c86f493ef))))) (q (q (q (q (w 0x27bc28849fb8cca 0x89c04e49fd853e 0x28062ab853a93ff 0x1bda501c5230bd1) (w 0xa6a38bc7170e56 0x13cc2ad4a058c26 0x235646a820a940f 0x1bd2504c19909a5)) (q (w 0x145410586f5936a 0x282e291855a936b 0x17a2506c2110ac1 0x6844cd4a0f87da) (w 0x1aa639886a89337 0x1cc434d4a118d12 0xb8419e86890d37 0x28562c188349427))) (q (q (w 0x112250bc4630715 0x13642dd4a198686 0x28762d085e69437 0x9d250fc5ed1395) (w 0x14942ec4a218332 0x289617d83729447 0xb92513c3ff05c9 0xf142244a2987be)) (q (w 0x28b6292854e9457 0xdd2517c72b0dc9 0xb41fe4a318602 0xf9c1724a338052) (w 0xdb251bc323146b 0x7042824a3985f2 0xb9251dc55b0abe 0x10141724a3d87d2)))) (q (q (q (w 0xc0c1fe4a3f87fe 0x199e33382089483 0xe442af4a4384ea 0x291e20b82e4948b) (w 0x15aa524c31d05c9 0xb9230ac6150e26 0x118c172471387c2 0x293631e82729497)) (q (w 0x9d24eac9d50a1d 0xdb2307c4c70c1e 0x1ddc0074a4f8722 0x26f411e8a4c8eef) (w 0x44d0868894a3 0x8ec4d1468985c2 0xe5c17249a18466 0x247e48f818e94a7))) (q (q (w 0x178a52ac3230945 0xf7c21f4a5787d2 0x1f9424687e694b3 0x199e333827694b7) (w 0x29763f384870fd1 0x1faa01dc03b05c9 0xc2252fc7e50906 0xe2424e4a61863a)) (q (w 0x299636b871094c7 0x110c533c3ed0aed 0xd0c1b64a69877e 0x29b623285e694d7) (w 0x14ea537c31d07f9 0x178c2bb81ff0a2e 0x31408e4a718bce 0x29d6247815094e7))))))) (q (q (q (q (q (q (w 0x16e253bc7390c55 0x160c53cc5ef116e 0x29f645c849894f7 0x10c453fc9510e89) (w 0x17d42288a818bde 0xc6c26a4a8388fe 0x12bc2bb4a85864a 0x2a2648b829e950f)) (q (w 0xd32545c1ff0bc5 0x2a36221843f00be 0x2a3e139893b02a9 0x15dc26c85810b69) (w 0x8a42ae4a91899e 0x2a56292850e9527 0xc8601083210079 0x127254bc4f10ac1))) (q (q (w 0x54254cc3f71286 0x29dc35f4a9b8226 0x44c21a8a9b14ef 0xebc1d28688953b) (w 0x291e2088a46953f 0x2a8619a81030869 0x15842ad81fb0a79 0x1be438786c29547)) (q (w 0x2a964bd82e48df3 0x54c457c8af0939 0x542553c0730702 0x5743b94aa98202) (w 0x7401e4aab8e9e 0xff200ec0a70146 0x114421a4aad8602 0xdcc0128266955f)))) (q (q (q (w 0x17c02b83709563 0x10cc48884989567 0x1824342869e9223 0x1b5219fc001067e) (w 0xe1c2a5469f94ca 0x24cc35c4a6589ba 0x24ec139493384e6 0x1fe255bc151156b)) (q (w 0x17dc2f887f30a66 0xfd449b81549573 0x2af645781509577 0x1de255fc15f0f2d) (w 0x1d2c35c4ac182c6 0x2b0e1fb874b8bde 0x17ba562c6331535 0x2b143f04ac78e8a))) (q (q (w 0x2b2e2288a7c9593 0x1cde39b87390e89 0x2b3e2e98acd8bde 0x2b22349c69305c1) (w 0x1b9a564c48b02c6 0x136c26185ef127e 0x22f42dd46e78fe6 0x1fbc3f984db0986)) (q (w 0x126445a8662917b 0x1144331c16304e6 0xb9c45e85330ff2 0xa0c23f823107fa) (w 0x22f606080e0916b 0x15ec2018779116a 0x1fdc1f48577094a 0x17ba45ac7e90802))))) (q (q (q (q (w 0x2b46387893f8e92 0x130a373c6e70fdd 0x1faa370c4db0dc2 0x1de245ac8b5147e) (w 0x1fac569c4151592 0x24042e94ad58822 0x166c3fc8451092e 0x19a413949018b02)) (q (w 0x3f438682790e1e 0x136c04a80930a96 0xddc3f787f30742 0x11440b28a7c8127) (w 0x14cc1ca87f90eae 0x8c424985230126 0x25606080e68127 0x2ec56480930ef1))) (q (q (w 0x22ea049c7b3001e 0x24c040875702ca 0x15ec3fb809506ee 0xdd429183771202) (w 0x24e56a830d06da 0x55c04ac1130fc1 0x1c34387862f00de 0x293c3f984db0a96)) (q (w 0x2b543fb80930fd6 0xc341ba836d06ee 0x1fbc29188b514ba 0xdfc4c140938fd2) (w 0x22f42bd48b589b6 0x22f61fe83e90806 0x1ae2480c4110fd5 0x122456146b98dae)))) (q (q (q (w 0x1cdc2ec498385da 0x260c3f247378bde 0x1f9c564c7ef1307 0x1fa4049830b117a) (w 0x22f61bb83608127 0xa8456ac6130e99 0x27142ec4ad78bde 0x8c43f082ad053a)) (q (w 0x1ecc486879701fe 0x11a41f687f90af6 0x24c224843f0896 0x230c45540938a46) (w 0x91a4e2c7f3121b 0xfa42bb4ad98f66 0x24e049851715b7 0x1d34336c6870cd9))) (q (q (w 0xa0c56ec5ef04e6 0x2b86156879695bf 0x100c3bc82830cc5 0x1fac22884010fee) (w 0xfa42bd8231147e 0x198e51f87eb08fe 0xdb2571c37706d9 0x125a572c371004e)) (q (w 0x2ba61bb8ae79172 0xbb45614aeb95ca 0x114457587e515db 0x14fc0ca824695d7) (w 0x143d98ae50722 0x1fac1f4857b1592 0x1f9c52e85c715d6 0x1fbc04987e90cc6)))))) (q (q (q (q (q (w 0xc0c01183748cc7 0xa0c45a4ac99482 0x1f943f587790fee 0x2b2451f84030802) (w 0x2b4c37087f6916b 0xe84041837505ce 0x1fbc2918ae506ee 0x260c3f585330fe6)) (q (w 0x129445a87e70fde 0x14cc3f9859b0aee 0xe8629187ef0126 0x249c2f3825b048d) (w 0x15ec00283a10f66 0x198c3fc80930b36 0x167c56c43a18fd2 0x167e28b85770afe))) (q (q (w 0xe8604980050742 0x198e00280030239 0x24c224843f08d6 0x24c002859f0742) (w 0x152c34f84968127 0x167e33682768743 0x24e04984af15b5 0x17ec370ca470fd5)) (q (w 0x17d448048b58fe6 0x1fdc45a85330ff2 0xc32049c0931572 0x17ba480c36d15ca) (w 0x2bb43f349838916 0x24e04982e49573 0x1d5a386cad10e19 0x1d2c1f94ad182ca)))) (q (q (q (w 0x24e51480928e97 0x164434886cb0e41 0x136c2614ad385c2 0x2bae35a83f495b3) (w 0x2b9a346c68d05c1 0xb41844aef86fe 0x2bce2678af189a2 0x231e26788c709ad)) (q (w 0x135c57ac02506e5 0x17d43704af7860a 0xa0c0bc877895f3 0x2bf608982a095f7) (w 0x2b0257fc5950bc5 0x1ece3d9800f01ba 0x2c060e4832d0a3d 0x125a581c1130869))) (q (q (w 0xb824a1c3f71286 0x22dc2dd46918d22 0x15da45bc2831306 0x2c162c08983894a) (w 0x15dc2bf825f0b5d 0x2c260b18a7c960f 0x130c26481af09dd 0xbb42fc8942835f)) (q (w 0x284650882e09617 0x1de43fc84511611 0x22d41f3841515fe 0x2c2604a8aae916b) (w 0x126436687430d7a 0x8b43ab4b0d88a2 0x2c34588c165161f 0x22d42af8901065a))))) (q (q (q (q (w 0x2c36049842714ba 0x8c40e48afd0fc1 0x147c1968b089627 0x1d0c33c86bd1626) (w 0x1af636a86cd0dae 0xe543ab81650936 0x297445a8b0d06ee 0x1b562288093084e)) (q (w 0x136419688bd0ab5 0x1a8c58984c30a3e 0x1cac387867b0dca 0x1d343a387490d0e) (w 0x1b543f282ed0bde 0x29743f787e7116a 0x1b1233dc093084e 0xf9c57f46c58dae))) (q (q (w 0x1fe42fa867a8dab 0x291c3f580930daa 0x15ec2bb84a50802 0x10fa33dc2e50b2e) (w 0x11a457f46d587ce 0x296c57c8ac28dcb 0x1b541a187e505da 0x1b563f784010fce)) (q (w 0x1fe23a3cad50bdd 0x19ec3f486e50daa 0x1fba33dc2e50126 0x28ec3f946d5938a) (w 0x22d646287e88dcb 0x22d422886bd0931 0xdfc37248b582c6 0x1d0c366849d06ee)))) (q (q (q (w 0x1f940b185ef0e82 0x10343f58779116a 0x1fe42bd867b07fe 0x28f417283e70bc6) (w 0x44454f46e58126 0x24041968a83155e 0x1afc24b8377070a 0x1d143a187390d9a)) (q (w 0x17bc17582f10e82 0x1ec43f187f30dce 0x11443f387ef0fda 0xddc35e84968d7f) (w 0x24c22886bf1476 0x2b7c3bc46bd8fee 0x1fa435e87eb0826 0x8c42bb84a5118a))) (q (q (w 0x178c3fc86e50af6 0x1fdc51e809307ce 0x2c2a35ec2e50cf6 0x104c1bb87eb08a2) (w 0x2b7c37387791476 0x1afe3f782ed0fee 0x1c3c1bb86a306c1 0x17bc37387491476)) (q (w 0x1afc3f4843f065a 0x1f9c35e87e505da 0xf9c2f187f90dca 0x19ec3fb82e50126) (w 0x8c42bb84a50fde 0x1f82351ca3d0af6 0x1d1c14e46bd8212 0x112402e8a728d7f)))))))) (q (q (q (q (q (q (q (w 0x23141a1846b0a3e 0x297c1ff8a5a8dcb 0x1b9424587e88e1f 0x28f42bd86a30e1e) (w 0xd2a351c2e50126 0xd2e28e851b00c2 0x1b963f78ad90fe5 0x166c387c46f0bc5)) (q (w 0x17e43fc87eb0e83 0x178c3fc47438be2 0x1a8a3a2c44b08a2 0xb9433d87f70e86) (w 0x29fc219467b8126 0xf9c25146a38bde 0x12bc56d82e48e87 0x13642da467b8cf6))) (q (q (w 0x54a3a3c7f715e6 0xa7c3f0474980e6 0x12c60c584b0916b 0x12d20d3c185034d) (w 0x61c0ef44b58316 0x7860c381e083bf 0x922125c1890495 0x62412342498312)) (q (w 0x22f60c488f2848f 0x22aa0edc17f03b5 0x12e427548ab8bee 0x164625e859089d7) (w 0xd0217bc2d305ed 0xb5419e434185aa 0x7760bf81dc867b 0x13ba276c4b909d9)))) (q (q (q (w 0x12f42c944ef8972 0x90e0c082428b27 0xee2298c4bb0a61 0xb5c1da43b985ae) (w 0xede16b83b6876b 0x68a0ecc17f03b1 0xb4c17a41a382fa 0xbce16982f285eb)) (q (w 0x12a2255c1830955 0x60c25644a98306 0x23c624288f0895b 0x2a6a479c5f91381) (w 0x11fc55749c18916 0x296e2fd8a62938b 0xcfa4dcc1871371 0x5fc0e6433f85aa))) (q (q (w 0x29762408a98839b 0x2b2a52fc491154d 0xb5c54f4a6388fe 0x1206240894294e7) (w 0xe824a1c4851579 0x11fc48843a18bf6 0x181e30380009223 0x2304c6090001)) (q (w 0x180c00046018c02 0x630280008c07 0x13200dc6170035 0x186c05a404d8c32) (w 0x181631a818e816b 0x63a30bc637031d 0x18ec0c746198c72 0x186e34582e0831f))))) (q (q (q (q (w 0x17ba170c68f05c1 0x1ce402645ef8e9a 0x2d639c80b4809b 0x6a311c72b0c45) (w 0x1b5c312401b8e56 0x189e34386268c4b 0x1a5231ac7310db5 0x1cc432146378e62)) (q (w 0x180639986008c73 0x180a30dc7330c35 0x1c9430b46038e4a 0x18ee392868c8c2f) (w 0x1862000c7070001 0x1c1c17046198e0e 0x190e36586ac85c3 0x1a42303c6cb0c0d))) (q (q (w 0x1a1432446878d96 0x1976342865c8c93 0x3a304c6850c11 0x62c0074185830a) (w 0x61e0c3800e8317 0x3a0c4c189001d 0x1f5c00746858f96 0x1a363e9800e8d17)) (q (w 0x3a347c795001d 0x1f3c00746918fb6 0x3e3aa800e8d2b 0x65a003c007032d) (w 0x340cb400b8016 0x65e16c84aa801b 0x12b2254c2d90951 0x12dc0cb44ab85b2)))) (q (q (q (w 0x12a625b84a8832f 0x2a72255c4b70955 0x59452f44ad8916 0x1b2e2fa8a628d5b) (w 0x19ea36bc48f1585 0xe8c3a546db9452 0x1af635e86a28e0f 0x91a392c2e706d9)) (q (w 0x2544350472b832a 0x64428285608e63 0x1cce51d853d03f6 0x179a39cc4b10aed) (w 0x17c43fc874b858e 0x2c00381888e9b 0xf3406485788eab 0x1384271891e8f2b))) (q (q (w 0x1f3e15687e08f97 0x153a3e9cae10bad 0xa5c28947d78e1a 0x235c35c83f48fb7) (w 0x1986303866094bf 0x298e46b863114e9 0x299a53fc04114e5 0xf8c2bf4a6787c2)) (q (w 0x17c43fb4a998af2 0x2a6e2cd85970ff2 0x2a8254ec95902a5 0xd3a54fc8d70d8a) (w 0xdcc1b68aa780b6 0x2af608a81d8955f 0x291c3bc8adf0fed 0xfa42bd82310826)))))) (q (q (q (q (q (w 0x27b449f4acb85ca 0x1fc43f98a9515ab 0x2b860b9811c95b7 0x17f2584c25b048d) (w 0x1a1c4a38647157a 0xbbc17481e906ae 0x145421884370086 0x1b141b183610a1e)) (q (w 0x24fc46b890913da 0xcd43d887e30fda 0x2af60ff853a8c8f 0x1c3e3878b0b8bce) (w 0x2b2e17283df1595 0x2b2c09dc3ff0275 0xb9c4634acb85ca 0xbbc1748688961b))) (q (q (w 0x2c5618289669627 0x260a58bc4551541 0x12942874b198746 0x2ac655884d49637) (w 0x1b7a58ec4a51529 0x128a58fc1970c12 0x5cc2514b2182e2 0x2c9617386d69647)) (q (w 0xe8c46f4b278fce 0x2ca6319815091bf 0x259a595cb0f0ac1 0x2cb6005800d000e) (w 0xd8a597c3a30af5 0x2540398a9d953a 0x2cce1418a789663 0x2a7603983831539)))) (q (q (q (w 0x29d259ac06f02a5 0x5cc3cb8b378206 0x149439b4b3982b2 0x2a7239bc7f10fe6) (w 0x13c45514a9d82c2 0x2cf6575862c9677 0xcf23ebc5250fad 0x255259fc5110096)) (q (w 0x1de4039815d0462 0x1e5c3f287570af6 0xe741ef8413012a 0x1fcc2f382bb0722) (w 0x2a6c2f885f70ff2 0x2d043a684a29683 0xf9c54d84110fee 0x1fda5a0cacb05ca))) (q (q (w 0x128a5a1c5f10822 0xefc3a68a8d0722 0x10443fb8b410fd2 0xf9c5a187f90e1e) (w 0x2b2c36d82e51536 0x1af61d686bc8e9b 0xd2a48dc91b0865 0x15ac2e984a50a46)) (q (w 0x1b04487898b0e6a 0xa345964a9b8866 0x246c2eb4acb8512 0x1d5a48dc2ad0212) (w 0xc341b94b418706 0x179a5a1c05b0006 0x8f455b4b4587c6 0x2ade0ac8afb0fc2))))) (q (q (q (q (w 0x2d1e29081f70a7d 0x231c3f74b498a36 0xeb459e8b389697 0x178c291854a9673) (w 0x13a40f5891e967b 0x153c2ea88ed09ce 0x2d3638487350a96 0xfd4141823d1265)) (q (w 0xeb420987790fc2 0x1fd417283ff0fce 0x1bc25a7c7f70e9a 0x58455d4b518d0e) (w 0x2d4e30486f29577 0x11125aac07302a9 0x1bc46e4b578686 0xbb45a548dd87ee))) (q (q (w 0x129c3f74b4b85ce 0x1fc425a8adb118e 0x10fc462832d06d2 0x2b944b34b598fea) (w 0x16e2572c43d1566 0x2bee57d82730ad2 0x2d6e3bc80731575 0x2d7e1d18b5d82f2)) (q (w 0x268a599c5831665 0x8dc0f280430032 0xd8c1b084e90482 0x152c2a7829d053e) (w 0x235c38486130d4a 0x148c3f088b10bde 0x1fe453685e30546 0x1ec43f187ed1666)))) (q (q (q (w 0xddc25142418fe6 0xcb43f2824116c3 0x2d8e22180ff087e 0x1d5c5b2c16114e9) (w 0x17bc46784a30726 0x2d8e22180ff16c6 0x1f940bd8b410481 0x110c07f843f065a)) (q (w 0x298a120cb630fe6 0x110c07f8b6302b2 0x1cbc4678b6494c7 0xe743ab82830b72) (w 0x2adc2514b4181fe 0x1fe42c180ff1682 0x2ade2218a8d13b6 0x1ad44508afb07e9))) (q (q (w 0x56453a862d0c1a 0x298c55b83910946 0x1f9c221877901fe 0xffc1ef841307d2) (w 0x28d41728b4f0fd2 0x4ec3a687f50fee 0x4043a4413b85ca 0x5ec0b987570f2e)) (q (w 0x115448d4a6382b2 0x2bee15d81429237 0x2d06296852b123d 0x178a5a7c5250a95) (w 0x2d8e2d08b0b9616 0xb925b2c5a10bc5 0x10fa5b3c13b0822 0x2dae1d18b69865a))))))) (q (q (q (q (q (q (w 0x17a25a4c3431691 0x2d6c3ab4b6d84d2 0x16aa0b6c17102da 0x9c1fe4b5b84d2) (w 0x2dc626c855a96df 0x2d6c2f44b738b6a 0x24c55e4b5b8bc6 0x166c22587450bce)) (q (w 0x10c5394abd85ca 0x1454449836305de 0x1ec43f683350c8e 0x1a9456389f906fe) (w 0xaec3cb464791ae 0xfcc08a8b1296eb 0x15dc11883a3053a 0xb940eb84a51532))) (q (q (w 0x1f8415185130a1e 0xf643a285e70a46 0x1f8c3f6844b089e 0x45619a85810f62) (w 0x145428781e90a61 0x18ec252870116ef 0xe941be83790aee 0x45421884970746)) (q (w 0x1ad44a889f9120e 0x248c56388d70c26 0x1f8c3f683350bde 0x4562c085410ff2) (w 0x179a5bcc2bb0bd1 0xb942cd8b7b8576 0x112c229879716fb 0x2e0615a8b2c96ff)))) (q (q (q (w 0x2d2a5c1ca11076d 0xfcc17687ef095e 0x297a5a5c67b0746 0x2a0252fc7e7075a) (w 0xd6c24b4a81866a 0x254448383f30862 0x248c56388d70d6a 0xbde00c82f6970b)) (q (w 0x2e1e1bf83631126 0x1f8415181e5053d 0x16042c385e7031e 0x2e2622587b10fda) (w 0x12a45c484290ad5 0x1b745c38335085a 0x139c30d86870d2e 0x152c2a784db09d2))) (q (q (w 0x113422787e30fda 0x262c2f7861306fe 0x1c2446b86a51246 0x148c5bc4b879162) (w 0x10c03e86889713 0xb9c1b0836706fa 0x159c2da84d9099e 0x1fbc04a84370766)) (q (w 0x148c2878513094e 0xcd43d887e30fda 0x1f62b28509096a 0x13aa1d9c5330fe2) (w 0x2e362da8b8b836a 0x129c2b38b8f94f2 0x2ddc5c8c9231142 0x186c31d86ef0e02))))) (q (q (q (q (w 0x27e419a8a810752 0x8b42af4b77958e 0xe04587855e9727 0x2cb2587c49706ee) (w 0x143a5cac1f91526 0x14cc3f88335094e 0xeb45c24b978a46 0x2e6e23a82e49733)) (q (w 0x57c3cb82bb0bd2 0x2e7e1d18430973b 0x146c5d0c32d0861 0x2e8e33d84af0746) (w 0x2e963f98aef0fd5 0x297a5d3c60b0e09 0x1fdc3f58b8707e2 0x2d6a5d4c7e50fe6))) (q (q (w 0x148c3a28bab87d2 0x112c3f585651752 0x1d1455e87f48e8b 0x1fe43f287eb174a) (w 0x125c1bc807c8e8b 0x1b1448388a113f2 0x235c4918ac70d4a 0x14cc17287f107a2)) (q (w 0x2c3a03ec7f70ff2 0x295a55ec8d7120e 0x1f455e4a5787ce 0x260c287407d8fd6) (w 0xf7c19a8ac713f2 0x24c3f882e50b36 0x2e8c51d49838a46 0x2e965ce8a7c961f)))) (q (q (q (w 0x2ea611582251659 0x1f43fa89831749 0x1d143fc87e50fd6 0x27e41d9407d8fd2) (w 0x2b1c35286c51142 0x2d6a1d9c8d71246 0x15941d9898394ae 0x2df43fa43b38fee)) (q (w 0x114c3cb83b30ff2 0x1f4225844f089a 0x1fa43f287eb0e8a 0xde45bb407d8ff2) (w 0x16da1d9c49706fa 0x1d1627485510362 0x1f25bbc45115dd 0x2ddc213849306b2))) (q (q (w 0x2eb61d683f4974b 0x15945ad8523170e 0x235c5d282e30d72 0x2ddc3fc8aef0896) (w 0x13cc2674b778fee 0x14cc55e4b8785fe 0x13645054abd8ff2 0x160c2da85d31417)) (q (w 0x251449188a1157a 0x241c24b8377158e 0x14a40c74abd91ae 0x174c2eb8255036a) (w 0x160c53d86870b6a 0x1fc454083b30752 0x125c1be8379157a 0x2b1c48388a1128a)))))) (q (q (q (q (q (w 0x1f8c3f688d71246 0x2ddc3f987f70f62 0xece254856c8753 0x12d43f78b8700f9) (w 0x124c1ac8533172e 0x2af63fc8565084e 0xd6403e82e316b5 0x109c55e87f90926)) (q (w 0x2eb43f34abd8aca 0x1ae44fc8abd172f 0x114422588d7158e 0xea65bb87f30752) (w 0x12bc55ec2ff099d 0x2e9619a87f096ef 0xeda5d7c4af170d 0xc6c2ad4bb18162))) (q (q (w 0xc942ae4bb3863e 0x7c40ef4bb58abe 0x2ee65d78092976f 0x2ec64e28bb10861) (w 0xbde1b182f706c1 0x13645ddc22d0ac1 0x12ac1ad84c3177b 0x1d5c35586dd1762)) (q (w 0xde41c082e10d0e 0x174c24b858d06ee 0x28bc4a88945120e 0xc3c4918ac711ae) (w 0x2ee404987f90fde 0x1f8c3f685090a66 0x2ec629183f10fea 0xd9a5dfc3d105c9)))) (q (q (q (w 0x2e1c3f784c10296 0x2e0c1ea8bbf0b6a 0x2c4252837d06f2 0x241c21a850f092e) (w 0x22844a889f90d4a 0x248c56388d714fa 0x2ec43f883351502 0xfc43f187ed0a46)) (q (w 0x125c1bb8b0e9763 0x2b1c46b8951120e 0xea43fa87f71762 0x2ed2587caef0fe6) (w 0x125c1c08757045a 0x2ec458788d7120e 0x1fdc1d48aef0fe6 0x2e0c1ea8b72961f))) (q (q (w 0x2c41bb837d06f2 0x25444838435092e 0x248c56388d71142 0x2c3c3f883351502) (w 0x1f8c3f683f11762 0x2bbc3f983a90fee 0x2c3e2578b069503 0x2c3c5b9caed0fdd)) (q (w 0x1fd4299809305c6 0xe8c57787f30752 0x2e0e54087e7170a 0x29cc5d8c2ef07ed) (w 0x125c023837d06f2 0x27e448384350a26 0x2b1c46b86b512a2 0x2e0c3f883351246))))) (q (q (q (q (w 0x2e143d887ed0a46 0x1fba5c1ca810fce 0xd641a58aed095e 0x65a5e0c7f5084e) (w 0x2f0e1b3851505da 0x2ec42fe8041008e 0xde434389470dba 0x241c21a849706fa)) (q (w 0x1ad44a889f90d4a 0xcd44918ac711ae 0xe945c18bc10fe2 0x2a043f38b85075e) (w 0xea43d887e30fda 0x2e0e45387f09503 0x24a5e0c4af0a35 0xbdc19a87f116ee))) (q (q (w 0x1364273861b0d2e 0x1f8c3f685230a96 0xd2a5bbc7ef07e2 0x2e941ac8bc5895e) (w 0x1fdc3f78b7705ee 0x1fcc1bf83f1084e 0x1f8c3f6861b0d2e 0x16ec12b859085ef)) (q (w 0xbdc26d88ab16ef 0x1f418782e10e3e 0x24fc45086a512fa 0x1fb43f9892311ae) (w 0x124c3fb83590fc6 0x1144226844f084e 0x1f61d487f51502 0x2dfa17bc3bd0aed)))) (q (q (q (w 0xcd428784a5170e 0x1fe42918bb90fe2 0x2b1c4fc8b7908a2 0x1fe422987970896) (w 0x1f41d487f508a2 0x166c17b4b7f9502 0x2dde5bb85b485ef 0x1fe453c858116f5)) (q (w 0x2ee615d82d0974b 0x2e9413c816f045a 0x13041b083810eae 0xc3c170871f16ee) (w 0xcd428782f705ca 0x148c29987f10962 0x112c3fa87e30fda 0x114c3cb844d089e))) (q (q (w 0x248c45084510ff2 0x235c3528ac713f2 0x1f45bf8b790fde 0x114c3cb844b0fee) (w 0xea454084510ff2 0xfcc214889280fb 0x65c3238b8296ff 0x1a1c36e87f50fde)) (q (w 0x136417687e30fda 0xba4170871f16ee 0x22843528b7f05ce 0x1fb449188d70d6a) (w 0x1134228844f0fc6 0xc3c08a87468c8f 0x12940cb86dd0d0e 0x14cc3f883350a1e))))))))) (q (q (q (q (q (q (q (q (w 0xd643f187ed0a46 0x11443fc844d089e 0x191c3f987ef0fea 0xea4540807d0fce) (w 0x27e449188a10fee 0x1e5c2258b79158e 0x2a0422887f908a6 0x14cc28987f0822b)) (q (w 0xa8c45a47478a46 0x29cc02187470bd2 0x2ec41b0836706fa 0x1a941f984290856) (w 0x235c30986b513f2 0xbb42f78923158e 0x1f9c32387f3022a 0x1fdc3d887ed00fa))) (q (q (w 0x11443fc844f0896 0x15e203ec3a91502 0xd441b041158b3a 0x2ea41cf43a986aa) (w 0x2d6c171855b0aba 0x160413485b509b2 0x10a63fb85e90bc6 0x6340da859114f1)) (q (w 0x1bbc3908b7709d6 0x248c450861b0d0e 0xd6c58d84ce831b 0x179a215c4f305ce) (w 0x16d45968581056a 0x8b42b084d909ea 0xfd2275c7570896 0x14e4275464787a6)))) (q (q (q (w 0xddc49188a10fde 0x2c3c46f88a689d7 0x22d617184f31546 0x1fc4287835b07ed) (w 0x1fd40cb88b50126 0x22d61bb85230fde 0x22d42c18b8d14f5 0x186c34386ef0dba)) (q (w 0xe0427587f908ae 0x1f8c3f6837d06f2 0x2ae42a087e70fee 0x27e449188a10d6a) (w 0xba41fb44eb958e 0x1184364863b116b 0x1f8c3f6864711bf 0x57c2e389230d6a))) (q (q (w 0x2a0646b8907093a 0x133c38e84d916ed 0x12943f781970c6a 0xec45a98b908e3b) (w 0xb9c021871d07ea 0xd8c5d887470a1e 0xb6c16f83510752 0x171c29987f11502)) (q (w 0x1ad42a087b10fc6 0x2b1c4fc89231142 0x1d1e46b85230d4a 0x12bc3f88b690a1d) (w 0x248c45083a31522 0x1fd43f48ac713f2 0x13cc4534a8185ce 0x2a041fa4a918126))))) (q (q (q (q (w 0x1a1c36e81971503 0x1f8c3f683f705d2 0x148c49186b50fde 0xa8c58882d09637) (w 0x160c53d85d504f2 0x1fe422d84571636 0x13ac24e81590e8e 0x1f9c225807d0fee)) (q (w 0x241c56389451572 0x1fc2275c52311ae 0xb9c1ad8a910a1e 0x1a1c36e819707ee) (w 0x1fbc3f187ed06fa 0x2e3a3a3c7f50a46 0x2a02548c9231142 0x65c1fb8a910b96))) (q (q (w 0x1a1c0c686ef0dba 0x150422587ed0c36 0x248c35a88b50fde 0x1c745404b1b8fc6) (w 0x116c1ab83a905ce 0x1ad43f7844b1636 0x235c35289231142 0x186c3778a908753)) (q (w 0x116c2c188b51503 0xea42b284290ff2 0x1fdc1ac87e30fda 0x1f9c225807d0926) (w 0x228435a8ab90a82 0x2cb21d4c4eb1246 0xafc15e84d50372 0x17a417384d90aba)))) (q (q (q (w 0x1e5c3fc83f30b6a 0x116422b83d307b2 0x1ad445084eb0752 0x1f9c22587f71246) (w 0x229a1d4cab90fde 0x2cb417284f51766 0x25340f982690b36 0x13ae29985e90bc6)) (q (w 0x2ae608d83490889 0x2c6e17283bf0cf5 0x2d4e2da8b8b0b71 0x1752377c61b0dde) (w 0x63c296854f03d6 0x1b74254856d049e 0x1d142da84e70d0e 0x22844c5858314f6))) (q (q (w 0x25f456389451246 0x172c2da4745927e 0xb9c4534b698a96 0x14243a287f507ee) (w 0x1ad43d887e30fda 0xaba5bfc7ef1246 0x17545a6825503d6 0x762157c58314f6)) (q (w 0xce40f2818f11da 0xabc0cb8adb0a22 0x2dfc3f885250a9e 0x22c43d887e30fda) (w 0x25f4563894513f2 0x136c36e87f3127e 0x18ec34386450cfe 0x2da426c84e909ce)))))) (q (q (q (q (q (w 0x1fb422f845b08ae 0x25f449188a10fc6 0x13a63f9837f127e 0x19162a782111771) (w 0x1e5c46f8b4d86ae 0x1f8c3f6827902be 0x2da63fc815906fe 0x1f8c3f6815f11bd)) (q (w 0x2dfe08c896691bf 0x29e41fa856904e5 0x1ad42f7866d16d2 0x127449f897d1246) (w 0x2e0e1bf88d7120e 0xb9c5a58327099d 0x2e0c3fa83f7095e 0x13a43f989230d6a))) (q (q (w 0x1f43fb87e70752 0x143c2b383f49697 0x29e446f835706a2 0x27e449186b516d2) (w 0x127449f897d158e 0x159e1bf88d7120e 0x118631d86c908c1 0xd5c1a8871d0a1d)) (q (w 0x1f8c3f6815f08c2 0x1b261d1857686af 0x22d41fb82e706ad 0x1fbc5a587f10ace) (w 0x27e449188a10d6a 0x235c483849d158e 0xea427487f306fe 0xd5e03e87f70fce)))) (q (q (q (w 0xd5c1d4c2ed07ed 0x191c49186b50fce 0xd5e3f389230d6a 0x15b42b580b30769) (w 0xf145d7867a8167 0xc1c51984d489d3 0x110c1a4811912ce 0x2eac4ed4567887e)) (q (w 0x265c2b346478a66 0xf1c08d89668acf 0x2a38ec43f088a 0xc1c38e48df8566) (w 0xcb42b384b5099e 0xdf426c831306c2 0x160c54085b5061e 0x22843f187ed0aca))) (q (q (w 0x150446b86a51246 0x37c1fe4307897e 0xf142748a8c8acf 0x1fdc1ac83070fea) (w 0x1f43f483570896 0x117c3cb845708b6 0xddc1c08b2a860f 0xd84022834089d3)) (q (w 0x2cc26084a706ca 0x251c34e86a909d2 0x16d426c84e10c76 0x262c3f187ed0b06) (w 0x235c35289231142 0x1de21a0c45708b6 0x12540a844c1881a 0xb9c2b3877889d3))))) (q (q (q (q (w 0x13a424e836102c6 0x3fc02f811912ce 0xf1421f8443065a 0x13a622f87970896) (w 0xdfc54083410fe5 0x116c3f187ed06fa 0x1fba2b3c58308ae 0xfc43fb83070682)) (q (w 0x1a9448384e90fea 0xd5c2f788cf11ae 0x153a183c07d0fd2 0x18ec292867f055e) (w 0x1fcc45584e70e8a 0x160c2da8567060e 0x116c22b84e90fea 0x1ec43f187ed08be))) (q (q (w 0xfc403e87e90fee 0x17bc46788b106ae 0x2b1c4a289231142 0x25f446b89070d4a) (w 0xd740a942af927e 0x118407f815f093a 0x16141968331088a 0x1fbc253856b0a1e)) (q (w 0xeec172830f170e 0x1fc425a8a8d0746 0x1fb421485230a66 0x124c3fb83590fc6) (w 0x17bc46783570896 0x27e449188a11316 0x1fe446b8907158e 0x159403e87e9055e)))) (q (q (q (w 0x1e5c5a68460860f 0x16d413c84e702be 0x22843f187ed14f2 0x1fe449f897d1246) (w 0x235c483849d02b2 0x179c0af8b748683 0x1fe422583410b02 0x235c483837f093a)) (q (w 0x9e429186448683 0x11644d28b5b0f2e 0x12740ac834107a2 0x159418387f306fe) (w 0x248c450844b0fee 0x24fc4be88d7120e 0xc1e03e82af0ff2 0xd0626c88f51519))) (q (q (w 0x1fb4343872116ee 0x1fe43f4844b0fc6 0xf641a085b486bb 0xdfc1bc87f306ba) (w 0x1fdc1ac837706fa 0x1fd41e287f90896 0x37c56043418fd2 0xb9c1fe835d8f66)) (q (w 0x17c1a0849d06c2 0xf1421f8443065a 0x241c15783070fea 0x248c46b88a10d4a) (w 0x1f43f483570896 0xc1e11682d0855f 0x160c2eb82790546 0xe8c1fa434194f6))))))) (q (q (q (q (q (q (w 0x10a42998357951a 0xe043ab83410ff2 0x25144838159092e 0x235c53e86b51142) (w 0x1fdc1ac8923158e 0x1f9c03e87e90926 0x15941578aef0fe6 0x13a62368abe8853)) (q (w 0xe043ab83410ff2 0x25144838159092e 0x10a456388d714fa 0x1fcc03e87e90fee) (w 0x2c6a1a0c2af15de 0xfda214c8a709e6 0x1fa4214856785ce 0x1fcc3f787f50fce))) (q (q (w 0x14a412a860a8853 0x175c2da81b50de6 0x228453c8a910ba6 0x191656389451246) (w 0x19142c687471725 0x1ec43f684290fe2 0x1fcc3f3807d0fee 0x248c35a834115de)) (q (w 0xdf41bb8ac713f2 0x125c1c0875706f2 0xea415788d7120e 0x10a649186b50fce) (w 0x2284322cbbd0b69 0x148c215467f9246 0xf542f183f305ca 0xf443f8867f0b02)))) (q (q (q (w 0x1fb43f7818d09d6 0x248c35a87f50fc6 0xdf41bb8ac713f2 0x125c1c0875706f2) (w 0x1fcc3fc88d7120e 0x248c35a83a915de 0x29f421487f909d2 0x1fa43fb87e70682)) (q (w 0x130203ec2af00fa 0x46c23e418d82c6 0x63453e43419456 0x1f603e82af0853) (w 0xabe58782e30cf5 0x19ec1a482e30681 0x6e40d34341878a 0x130617f89e08857))) (q (q (w 0x13a62578b471781 0x1342275c25f048d 0x1a2233fc4d7063e 0xb7c5bb474580f2) (w 0x182c38287230a5e 0x16ec0f681b104ae 0x25f445085511156 0x125c1d086d30da2)) (q (w 0xc9c47a46d389b6 0xa0c13947b38646 0x111406383ce9503 0x106455b87789523) (w 0x9044928778956f 0x1fac3f3813b156e 0x9061ac87f700fa 0x1e5c1568acd0bad))))) (q (q (q (q (w 0x1fdc2c1844b08ce 0x1d5a55bc07d0fd6 0x1f9c47d817b16ba 0xf3c063807d0fd6) (w 0x2adc1208ac18746 0x1fac09d82e30b4e 0x9063fc87f500fa 0x2ade03e8b670fd5)) (q (w 0x2ada587ca530945 0x1fa41d6816d14aa 0x1e5c03e87eb0fce 0xeb43fc85831236) (w 0x5b63fb87e70fd2 0xeb42c181131535 0x9040b6844b0fd2 0x1fe43fa87e706b2))) (q (q (w 0xb8c560416d8fee 0x1fac1ac813b151a 0x29545b3413b80fa 0x112c23387d28483) (w 0x160c03e87eb0276 0x2b1c4a287f70fea 0xeb411e856e8277 0x262c09d87e90fa7)) (q (w 0x160c3f3816d1246 0x4ee3fb87f90fea 0x1f820b6c3271545 0x298c3f5413b8276) (w 0x151c2db491b80fa 0x233c48d8a5494c7 0x1f43f5874d0bde 0x2ade193855a9537)))) (q (q (q (w 0x2b1c4a285d90a46 0x1d341718a53055a 0x2a6c23387970896 0x1fe403e87eb0276) (w 0x1e40ed4ac18fc2 0x1e60808157053e 0x76e3f782ed0dcd 0x1634349864900f1)) (q (w 0x17642eb852d0a56 0x2b1c4678613128a 0x1fcc39b85090bde 0x119c3cb82ad1582) (w 0x1f8c3f68a9b0896 0xc3c3f087f90fee 0x1f43f5813b0e9a 0x2a6e18e88a680f3))) (q (q (w 0x1f9c5b9874d09e6 0x2b0609d807d0fd6 0x1d341718a5302d9 0x2b0403e87eb0276) (w 0xabc1968b9e9583 0x6ac3054b2b89d2 0x14fc476854d03c6 0x131c36f834b0a46)) (q (w 0xbb426d84a50956 0x142459587ef03b6 0x1fdc1ac87b10fda 0x15943f087e70ff2) (w 0x28bc03c87e90276 0x2b1c4a289511246 0x2b043f9893f12fa 0x14943ed843483b7)))))) (q (q (q (q (q (w 0x76c3f88737066a 0x1e43f487e10ff2 0x1fcc56389f912a2 0x112c52a40799582) (w 0x17bc467891b00f2 0x1fac3f0813b0e9a 0x2d543ab407980fa 0x76e17683f28277)) (q (w 0x1de21a5c3a307e5 0x1fe420c87db9666 0x2b0631a81969237 0x2c3a295c52b0a95) (w 0x13cc5514b2b87fe 0x110c1d1856e968f 0x2d3614187789697 0x1112204c4090fb5))) (q (q (w 0x102403c47db865a 0x1fd43fb807d0fd6 0x10143a644098ff2 0x1f43f580790812) (w 0x1af420287e680f3 0x11cc23287970fd2 0x1e4120844b124e 0x9063fa807d0fd6)) (q (w 0x24063834d0889 0x4ea204ca8d079e 0x1fac46b863102f6 0x90409dc15900fa) (w 0x1af654f87f08483 0x11cc3cb844b0f66 0x1d3452a84650fd2 0x1e403e87eb0482)))) (q (q (q (w 0x136c14185ba953f 0x9043fb88a70fde 0x1af43f989231142 0x106418e83270ef2) (w 0x1fa423987970896 0x9043a68a5508ca 0x2a7c03c807d0fd6 0x11ac17240798276)) (q (w 0x4ee20582e480fb 0x23d2120c61111ad 0xddc1bf87f309fa 0x1af65a884ec8c23) (w 0x143a54fc9070939 0xb40d34b558b96 0xe8c19689d496b7 0x133a4eac443088a))) (q (q (w 0x1fca5adc4d116b6 0x2cee1bb837f1676 0x29825aec44b14f9 0x13440168967078e) (w 0x23e42ad4b69899e 0x11141a48b690a2e 0xb9247cc4f10886 0x298418e8b698802)) (q (w 0xb626784d1005a 0x145c530c22d0ab9 0xf7c09d83ce96eb 0x1d5c5ba843f018e) (w 0x23e407f802d0d5a 0x1fac03c835909e2 0x107420a82e48277 0x10760b18779079f))))) (q (q (q (q (w 0x1fcc1bf86ad893a 0x241c3f580790276 0xec41fc413b91ae 0x23e627e82e487f3) (w 0xe9c1be83790e89 0xfe41f9836106ce 0x2da21d3c2ed1762 0x2dac1f943f98816)) (q (w 0xfe43f382ed074e 0x1fd43d887e30fda 0x1ad4484813b0fde 0x1fac03c8923127e) (w 0x1740ef413b8fd2 0x1d1627b8abc874f 0x2bca55ec457092d 0x1712579c4cf063a))) (q (q (w 0x2c444bd4b699596 0x241c1f3849905ca 0x1fca5b5c44b11ae 0x112c3f58b6b15de) (w 0x2a4421f413b8276 0x14dc4bf85e89523 0x235c48386ac96d7 0x2e52356c07906fe)) (q (w 0x13c42f4855d0b46 0x14825bac53313b6 0xe9e2228b6b074e 0x11b43cb815f16b9) (w 0x1af60d986bc96bb 0xb25b5c1190885 0x1e41ac802d89e2 0xdfc45d4b83896a)))) (q (q (q (w 0x152c26c8af29717 0x1de420788b10e12 0xdfc03c835902c6 0x1fcc2928b8b171b) (w 0x1fe43f884b51706 0x162c11b856c9707 0x1fb4324860b03b2 0x16242e941d98f62)) (q (w 0x137c0ec869308ae 0x14442a5854f03ca 0x149419c833114ca 0x1fb43f98adb06fe) (w 0x1cd438484a70fc6 0x27e4491898b1162 0x2ca0ecc7f1158e 0x6bc176835b16aa))) (q (q (w 0x1a1c4a386f10d52 0x29f41be837908ae 0x22c436684a7093a 0x27e4491898b145e) (w 0xea43f341af958e 0x6bc0b18779081e 0x235c35c81d90a82 0x1fb43fc8b830fde)) (q (w 0x1fd403c85b10fc6 0x6be09d87f10fd6 0x57c5c68b890f2d 0x2cf20ecc37f093a) (w 0x762198c4d90b7a 0xd6401687f31172 0xbb436b402d80f2 0x16261fc87e683b3)))))))) (q (q (q (q (q (q (q (w 0x6bc01687ef03b2 0x4ec25a87eb00f2 0x1e459d8ae6805b 0x103c3f341af8896) (w 0x29f40b181d90ef2 0x112c03c81af0fde 0x1fa409d802d16ba 0x1bc050402d8fd6)) (q (w 0xb452380788277 0x6be26c84ce805b 0xafc2f4458b8a96 0xb8c5b346498a6e) (w 0x1bc652988f48d53 0x2b9e15e82bf1659 0x1fd403c8b990b11 0x1e5a2c4c02d08a2))) (q (q (w 0x192622584530c92 0x148c3cb8ae70bd5 0x2bbc2a5844b08a6 0x22c43f9870906fe) (w 0x13642de84f109f2 0x1e42c487f9005a 0x23d451b8b749677 0x2cec03c86ad0fe6)) (q (w 0x15822c4c5890ff2 0x224c1b087f306ee 0x13445ad82e70372 0x12d446b86a5099e) (w 0x1fc21b0cb3b0b12 0xb41b083350b12 0x58c24c43618fd6 0x1ab61fc80788b13)))) (q (q (q (w 0x1f9a0edc3ad03b5 0x235c35c81db0d5a 0x1fd401683610fde 0x76c2038a5e83b7) (w 0xb601687f500f2 0xc7457983fb0cf5 0x157a0edc8a7095e 0x126424b8b1106ee)) (q (w 0x13dc0498bc486c3 0x24c4f08afe9127 0x2cee1918b4694bf 0x114c2f38ae70f2d) (w 0x57c54f4b3d8896 0xdfc19887970e22 0x13c427c87f315ce 0x1de40b186ca8663))) (q (q (w 0x103e3f58079081e 0xd9c1be837914fd 0xcd424b8bb1138a 0x1a9435c86c505da) (w 0x235c3f787f10d9a 0xc9c278867b1162 0xb403c87b10fda 0x2e141d18aef0fe6)) (q (w 0x1fac228840f0fce 0xd640ed8b728e23 0x1b745e14a7f805a 0x29cc34380470082) (w 0x2ec44e2837d06f2 0x1ae436289f9092e 0x235c56386cd0d4a 0x29fc3f883351162))))) (q (q (q (q (w 0x1f9c5c283a50e22 0x1f8c3f68451081e 0x1fac01685650f62 0x103e58d87e886fb) (w 0x15da388c37f169d 0x1fbc25882ed0696 0x1ae438887f309e2 0x1fc445888d70e12)) (q (w 0x136419385bd081e 0xb41be87eb00f2 0x1f9a207c6ad0fce 0x2a7e20786ad14fe) (w 0x153c22d88b50d79 0x1c445768aef157a 0x1c24366837f0a4a 0x1af646b86b91162))) (q (q (w 0xd6424b844b06ad 0x2efc3a343578fd2 0xd5c1bb83790ab6 0x1f9c2b287ef1676) (w 0x27e435e87f30752 0x235c56386cd0d72 0x103c54f87f11162 0x1fe41be86ad0fce)) (q (w 0xb42d887e30fda 0x130a1abc7eb00f2 0x15e435b84a5117e 0xf3417680c907e6) (w 0x19ec3f783a307be 0xd6426c83271126 0x109c53f87e70b2a 0x1f9c016807906ae)))) (q (q (q (w 0x14dc565437d8d5a 0xbb4240844b15fe 0x18442e281db0fde 0xdf43f48a5f064e) (w 0x1fac1ac86ad0fce 0xb41ab80790b2a 0xdf620e8a7c83b7 0x103e03c83a98fd6)) (q (w 0x179c0ff833116d1 0x1fac207844b15fe 0x1e401683570b2a 0xbb438385768663) (w 0x1f9c19887ef0962 0xd5c2ca81db07f2 0x2720edc079005a 0x14e42f2433180d2))) (q (q (w 0x103e3ca857686af 0x1d3220ec4af0e89 0x1e40ed802d082e 0x1e61968724805b) (w 0x1bc0edc8e30fc1 0x23141ef8a908c23 0x1af62c085c48d5b 0xe8c22480ff02a5)) (q (w 0x233c358870787e6 0x1bc24c86d90d9a 0x1c9618084ce8e23 0x24023a2c04b1425) (w 0x23123a3c36d063a 0xddc03c479587be 0x1b1424b83f30862 0x22c446b86cd0d72)))))) (q (q (q (q (q (w 0xeb4449c02d0fca 0xb6e16d82f4916b 0xdc4173806f0e0d 0x7dc0ef470786da) (w 0x297e25687e09427 0x29fe041808112cd 0x77a54fc5370bc9 0xf8c4624abd868e)) (q (w 0xf0453f4aed87da 0x2bfe1b88a91087e 0xdc25a7cb6305c9 0x2d9417249b99372) (w 0x3fc59a4b5593c2 0x2d8e03e844496bb 0x1f9a5b2c06f02a9 0x1fd445a8a7d031a))) (q (q (w 0xdc245ac7e90fd6 0x2dce1a3852100b2 0xe8c36684a50c29 0x28dc5ac8497118e) (w 0xc0449083770646 0x160c01687e50daa 0x1f941a187f70fea 0x28a44624615805a)) (q (w 0xe9a514c323146e 0xdb425982f913c2 0x1fe451483431242 0x185601687e50c2a) (w 0x2afa3cac3e70f29 0x5943ab8aff00fa 0xdc417382fb0e22 0x1f9c01687e506da)))) (q (q (q (w 0x1b5455fcae91453 0x236a5acc7f50b06 0x31c4c083f314fe 0x231422282e50746) (w 0x2d925bac34313c2 0xe3c1ba875702ca 0x233c3588b7505f6 0xddc24b86d90d9a)) (q (w 0x2d643fc87e71452 0x1fdc01687e50686 0x1c42514c7eb0752 0xdb41b882e702be) (w 0x11b41d0879706ee 0x136c28d83a70a46 0x1fe451487ef0966 0x1fcc30a87e716b2))) (q (q (w 0xd0c1d487f70fd6 0x185601687e5116a 0x24843ca840d1149 0x1c4601687e50686) (w 0x126a4dcc3431371 0x26e41bb839515a2 0x160c2e9873d120e 0x148c29a85330ff2)) (q (w 0x1c44259851b0a42 0x1fd41d487f70fd6 0xb43f288b50686 0xd0c55f47118c2a) (w 0x1d5a4dcc02d0fca 0x12641bb81650c8a 0x1cec48388a1092e 0x1fe42c185d30e7a))))) (q (q (q (q (w 0x12cc28d85230a66 0xd0c30a87111372 0xea43fb87eb116a 0x185601687e50fea) (w 0x19161a18b5d0889 0x1114388c0c715c9 0x236a39dc343118a 0xe8c07f83f3166a)) (q (w 0x1cf61a188c5088a 0xdcc45ac025034d 0x135c4dcc1bd11b7 0x185425a87250602) (w 0x1fe2514c02d0fca 0x13642da858314ae 0x228401687e50e4a 0x1fdc3f584970da2))) (q (q (w 0xb942a983770fea 0xc941d48301118e 0x185425a87251452 0x236a514c02d0fca) (w 0x133a46dc1bd0602 0x159c4dcc4d71372 0xb43f288d70d72 0xd862918360957f)) (q (w 0x2afe25a8abf0fcd 0x2afa572c5830bad 0x18543f58a2915d2 0xd741d183fc9453) (w 0xdcc196805b0862 0x2c442b0435d86da 0x2ba61ca8ad0957f 0x149c2a681e50a21)))) (q (q (q (w 0x131434381ad031e 0xe142c285870b76 0x1fcc36a84db070e 0x129c3d887e30fda) (w 0x28bc45887270e12 0x1fbc56389f91246 0xcb41b0850e96b3 0x125c1bb87f106da)) (q (w 0x1f9c24b8b590ace 0x129c01687e50852 0x235c35c88b10d9a 0x1fdc3f78ac713f2) (w 0x1a5a1b0c7f50fe2 0x28a41b0461b8c36 0xd861d487eb0c2a 0x13121d4c2b91701))) (q (q (w 0x2dea0cec4e3033a 0x179a30ac79708da 0x24c5d14a298752 0x2dd6196837096b3) (w 0xe8c1e48a8314fe 0x2a0e1ae82f90cf6 0x1faa5c0c18d0931 0xbec33d44298852)) (q (w 0x19ec1e182e49707 0x2e1618282fb12ce 0x10c25c5c2fd12cd 0xb9254aca951632) (w 0x12bc20e8b1985ee 0x2e365b288c8883b 0x185217ac01905e9 0xdf43fb461582be))))))) (q (q (q (q (q (w 0xe8c449437d8fd6 0xdb25c7c7e7055e 0x2e4619685678ace 0x174c1bb8581152a) (w 0x1ae436289f9092e 0x235c56386cd0e6a 0x2e3c3f885251162 0xb43f287f90fe6)) (q (w 0xd0c2744a958fce 0x65c59f8ada89d3 0x16344a386350d36 0x125c2e98385070e) (w 0x2b1c366873513f2 0x13a43f885251162 0x12fc2148a950fd2 0xb43f287e30fda))) (q (q (w 0x1fe42d887f30aca 0x174e3f5836106fa 0x15340f581b10439 0x19743f887370a4a) (w 0xe1c3ab86931506 0x16ec1bb8389070a 0x1c2439386c5092e 0x22c446b858d0d9a)) (q (w 0x1f8c3f686cb0daa 0x1fbc26d802d0fca 0x2dfc23e469b8fe6 0x2b2422482e30682) (w 0xf141a1867b118a 0x15dc2c086d48683 0x1fa41e283410962 0x1fe401687e50d36)))) (q (q (q (w 0x174c3f5836106fa 0x17640f5854c8683 0x1a1c0d68b41031e 0x12941c28387098a) (w 0x28bc2bb84970b76 0x1b3438487270e6a 0xe8c1d285810b1e 0x224c36a88b11246)) (q (w 0x136c3d887e30fda 0x159a34dc7f30fde 0x1b3435c849706ee 0x1fa41a188b111ae) (w 0x182a2b3c02d0fca 0x15342dd81eb0362 0x1c9c1c283870d26 0xe842c7858d0e12))) (q (q (w 0x149436a88b10e6e 0x1f9c34d85670fe2 0x174c3f784db0682 0x1ec43f187ed0ff2) (w 0xdf43f983610fd6 0xe8619388c68683 0x159e18084af114e 0xe8c1718b0d07e5)) (q (w 0x2d622e9c577081e 0x16d426c88a705f6 0x243c45085d30b02 0x1f9436686d10d62) (w 0x109c2d887e7005a 0x2e144dc45d3895e 0x174c24b837716e6 0x174e01687e5095e))))) (q (q (q (w 0x2ddc2a28b910a1d 0xb8431a871f032e 0xddc1c28387128e 0x1c9c35c89f9092e) (w 0x235c56383a50d9a 0x174c3f888931162 0x1fcc2b287e30fda 0xb43f284bf0b8e)) (q (w 0xc941b645d38fce 0xd0c58d82fb114e 0x1b2e26c84d48d37 0x57c3cb846d16d5) (w 0x110a38fca7f0796 0xefc2bd8a83818a 0x278417289670b36 0xdc418282fb068a))) (q (w 0xe243ab871f06e6 0x22e424c849706ee 0x1f9421485d30fd2 0xdf43f987eb005a) (w 0x2e9c3610682 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,15532473782929018912775),(14,515043509127709532471063355532),(22,70375053058094),(29,116559575130249),(38,126033247002113479417102347),(60,114363101438023),(62,121510733349021),(73,1094505017351143470),(74,6107283483),(89,916177787583101432530488442964),(90,15384953880132746117139),(109,121508719665298),(138,1139544311555596466),(143,14631010459),(144,14362984543),(157,7674638247921580048399),(182,1135039612953690313),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,118204009922593),(199,14905419600110310195234),(203,194621209362531),(206,1612355193965133865),(209,10847144907794660253702),(211,11275657350),(215,127008761233513),(230,2170465435547780508135207559380998),(234,13873000952519625441336),(236,70375657103439),(237,10551960998557702684686),(238,10994736881380184383498),(239,11544125578),(240,128654404575370),(288,4722803383716721328160),(289,11289920815357093109778),(291,12081062034),(292,16241819827),(293,16241811602),(307,936862535235272838),(343,76171477315286115515252782),(365,12027736546106740891654),(368,14794739153262386675778),(377,12027664488512367419398),(378,12027736546106405347343),(379,1139544311555875029),(387,1085470876638642321),(400,109412682498185),(408,53199119357155448965939336),(414,12175256455500821782538),(415,262466865186225991416331452422),(416,76171182081753710175420462),(421,1540347077346385990),(427,1139544862318100653),(430,470986523040219317628613504778541159792673),(432,8929233008367007137838),(446,8264717871751189200942),(453,123709286916303),(464,9150666052579115155654),(467,9335110971469044867274),(468,139100905865262),(473,111838699131638170830815282),(474,12470404365078758055954),(475,12470512451469814947858),(476,12470512453668838203410),(487,2039961),(508,2040023),(516,73148646153823890047664334),(518,1761433),(519,9003105606939157643476),(526,9335174031210683621591),(532,8265109689316816945198),(533,11879637126),(560,2515266406971510306941989988876316),(576,4722803382616874156102),(596,194620672491619),(597,194621209395299),(598,414381198463688736),(600,15705358563),(601,16242229475),(602,16242262243),(608,9335092954321689174215),(628,76171292834334579537699023),(629,16443138194),(630,13282196222757367775272),(631,13282196226605859799080),(661,111225898334040836526440525),(663,13429788191944845393964),(664,13429788193594314162220),(691,74962367014719950362960079),(708,12987084341976450695193),(709,911193692718942731579859763280),(712,13724936101522781667380),(713,13724936103172250435636),(719,29058547750),(745,72544072581516495879372846),(759,28992077918),(766,14351864145614343323654),(767,8486466158039661658246),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,3449143),(775,468430990793441318),(776,10552181676591731294240),(777,3547451),(778,9335151500009144696865),(779,14647165183078376472610),(780,14794739135668052885538),(781,12064621030353373036610),(785,3449113),(786,3514649),(787,3547417),(788,3383583),(792,3514655),(793,19261292638),(794,3187043),(795,3187015),(796,3186987),(797,14647165200672710262850),(798,2580791),(801,3318099),(802,708172734980693671265960706080),(803,9335169527061703123164),(804,76473228839516006880337966),(805,3383599),(808,20335034462),(810,3547439),(814,3350833),(815,3186995),(816,11326598117525976858630),(817,10470252679),(819,225206372802052134),(822,3547447),(824,3383611),(825,2580783),(829,1094503916161794094),(831,127008761258150),(834,1035908187906162790),(835,14942313105852063088706),(836,2028448957264014187361744988487686),(837,1089951383434608754),(838,1080944184179867760),(839,702641815480746012),(840,1116972981198831736),(841,15052993570294320398402),(842,1053922586415644778),(845,8966176092743565697070),(847,3023201),(849,4722789871818260496410),(850,3514703),(852,123709353361454),(854,73148683047312037466726602),(856,3383639),(858,3449175),(860,3514711),(862,136904768422005),(863,4722789854223926706202),(866,3514715),(868,134156727894099),(869,127006881923177),(873,11693395909565141625113164878222256919853885161506),(874,72544035255678937418416174),(875,8590647366),(877,133606434996270),(880,16710893614),(882,108207716328559133046915118),(883,594280736814521845436060844078),(887,511805949951482805687534735418538844553282),(888,9335137998015416770772),(890,2973999),(892,2974043),(899,6937292252347705924298992576552992),(901,3088753),(902,24764219486),(903,76473561182725834092019925),(904,8080624278169260875822),(905,14832787656),(906,3039535),(907,3039595),(910,66499000721093870488698926),(911,5132051334779291541120286179311649),(914,1044962122311327951),(916,13909421545661928177696),(917,12013904018),(920,2842959),(921,76171477306278366437572808),(923,594281945740359472264587477038),(924,1099011915446534354),(925,8670960626971994349614),(926,6937292257183851978661222612131872),(928,1139544312227045589),(929,123709354016928),(930,2028463814962558657141726528421931),(931,1035945575999725770),(932,10551960991959693344785),(933,139104597278881),(934,133605763907630),(938,810746350761476242),(955,684627416971264024),(970,129207314849999),(985,139104396075209),(987,80273610948666),(989,927821796849270862),(991,963869287847886934),(993,981864992377716826),(995,1008886590141939807),(997,20106703344301110340738612848971055138),(999,68723570753565),(1001,13651113095329869389883),(1003,38690238422652149052342320),(1005,120960977158219),(1007,1135006073687965820),(1096,1008885488952279089),(1097,316941969976585272188394422318),(1098,1736913),(1099,113813011112078),(1100,1360113478899417105),(1101,3383655),(1102,1400645875545718798),(1103,2941231),(1104,3449209),(1105,123151745507355),(1106,1117015867118985368),(1107,1094503917638443206),(1108,3088671),(1109,1693419988130340967),(1110,126458467762203),(1111,10589007612394208886816),(1112,27717009502),(1113,576527279736684582),(1114,11275657359),(1115,576527279736971289),(1116,23690477662),(1117,576514084926259232),(1118,12416606354),(1119,3481959),(1120,1914086473058533414),(1121,25301090398),(1122,1058466873409683663),(1123,9150666051479267770566),(1124,116562125701262),(1125,1085495067773821104),(1126,116562259992721),(1127,3547423),(1128,1950110317845626894),(1129,1360143715536330794),(1130,1661854653933240334),(1131,28723642462),(1132,2482463),(1133,8597223188074033963175),(1134,12618509808945588789263),(1135,851274898848587915),(1136,932355637073027214),(1137,10551960998558575099918),(1138,15034171487),(1139,11142315338119512449038),(1140,1013423728900579470),(1141,1135043461982617785),(1142,14020088512500382261301),(1143,1364642366287462414),(1144,157236672536590),(1145,1693419988130209817),(1146,1139543212648366288),(1147,9335043381186522202252),(1148,136905372803284),(1149,1013430877135569050),(1150,1139547611231568050),(1151,103914385932346),(1152,8486466158589753508040),(1153,963850593868234838),(1154,3121523),(1155,3514721),(1156,3481935),(1157,2744623),(1158,4722911482203815600222),(1159,3383643),(1160,38689205310399632243949594),(1161,2842939),(1162,3416379),(1163,2580767),(1164,707150362641645626),(1165,623989789293352626351950774318),(1166,1008886590141939808),(1167,2028448957264014187371642338213922),(1168,1040449725382910154),(1169,28186771550),(1170,1843353),(1171,139103322218696),(1172,1139534415481012378),(1173,3481903),(1174,3383607),(1175,25300500518),(1176,1414228693312036890),(1177,23018799154),(1178,19260702758),(1179,2810143),(1180,423386198426517518),(1181,2547999),(1182,117658147283078),(1183,28455207006),(1184,4722789847626051534862),(1185,576514083986341914),(1186,3416445),(1187,14315123807345938333762),(1188,270248416591003674),(1189,1139547611231699122),(1190,1094504467595583658),(1191,1139543211977187537),(1192,3416411),(1193,2842967),(1194,4464337263413011095566),(1195,9298172437973059895374),(1196,2744607),(1197,9187528005075795230806),(1198,136354475286653),(1199,136355549806721),(1200,14631485535),(1201,990912328639307915),(1202,13208413754460270542886),(1203,80273610948654),(1204,15034138719),(1205,126458870415455),(1206,8929278097140443013215),(1207,1117019166458519654),(1208,3468204084480583139342),(1209,132505111175335),(1210,9150670557827942449320),(1211,126454307012635),(1212,70375052673038),(1213,16174882992),(1214,3481969),(1215,129206173802669),(1216,1080987070167130256),(1217,1139547061408858332),(1218,1040445877024571527),(1219,94905289007684416478355482),(1220,136351858401432),(1221,3449203),(1222,3039547),(1223,3383667),(1224,132506721845357),(1225,968388282986643591),(1226,1035947767102824487),(1227,120410953375944),(1228,113812742193233),(1229,1364647315700596783),(1230,2066260542078180442126),(1231,1400645325454360590),(1232,2028404386283890317982686632820742),(1233,2028404384168011861222355525255174),(1234,13872528070710057934904),(1235,3416435),(1236,11142315338119445266446),(1237,1008889887535661113),(1238,1630414672786972770),(1239,2941243),(1240,14020628948305098670140),(1241,13651153631026661179442),(1242,32342381569822541354450958),(1243,136347495784491),(1244,1040455772696862918),(1245,132505379938511),(1246,1414193508872699930),(1247,1360143715469180942),(1248,157236270161952),(1249,1612345298024710191),(1250,12765709902292852490266),(1251,1058466322848465038),(1252,129207784038539),(1253,13872528070709923864632),(1254,1139543212648317098),(1255,1666466560019808306),(1256,15034073183),(1257,129207650312287),(1258,7505387898412236316570225952514146),(1259,139102985822269),(1260,173176839880742),(1261,1139544862318485724),(1262,123155503636504),(1263,1666395090623021115),(1264,139103053766856),(1265,1139531116342493384),(1266,136355885498548),(1267,12507342870528068485154),(1268,15033163822),(1269,128657893703775),(1270,3481963),(1271,2974011),(1272,599230682808067109603810598938),(1273,139104060407989),(1274,1414193508939948058),(1275,13355929156954310008879),(1276,3416427),(1277,2974007),(1278,32644945174212514352021530),(1279,6235720152578331345032),(1280,1067481768574460076),(1281,139102986403949),(1282,1950091627960090666),(1283,1085497268072218825),(1284,1044962122311188519),(1285,132505110683753),(1286,132506722107441),(1287,1139545411738575036),(1288,12507342888122402275394),(1289,15906201738),(1290,9298086821201158496334),(1291,1013431426891784399),(1292,1058466323049865370),(1293,1693481561586868280),(1294,1139547609688088764),(1295,13872496541113814605880),(1296,20805115960),(1297,114852675792884724251983932),(1298,1040445877025054862),(1299,15101255880),(1300,1139544860908650542),(1301,1094495120404332698),(1302,111225898334040836727767088),(1303,3449191),(1304,1040449725315760270),(1305,118211594215559),(1306,1810632),(1307,1810641),(1308,968388282987135177),(1309,9150670557827942711496),(1310,2007240),(1311,1843415),(1312,968389382498336903),(1313,252227970566275110),(1314,1085497267669557424),(1315,2040033),(1316,1736903),(1317,123709890977992),(1318,21139750962),(1319,1085491219147604166),(1320,517946396499066906),(1321,132506252378321),(1322,123709823721632),(1323,16980476117),(1324,120960977641674),(1325,12987016787982039646225),(1326,4722803379867625242656),(1327,414381198463582240),(1328,132506990739601),(1329,930969599633468180381940777009),(1330,111225898279994892151955529),(1331,133605831188693),(1332,1094498968963555482),(1333,1058466322915647686),(1334,1139544861244612796),(1335,118211594494102),(1336,76473561196239931173388491),(1337,2028466291749516060052333485178886),(1338,157236001505306),(1339,2842911),(1340,576527280542302264),(1341,4722929499351238295608),(1342,576514084926357536),(1343,932325396946477102),(1344,170432422887449),(1345,990912328639078547),(1346,127007620407462),(1347,1099011915513651410),(1348,1292566082363932698),(1349,1139544860908822701),(1350,1053963273782313166),(1351,423369154654109710),(1352,8929215044004330766538),(1353,132506990739625),(1355,1121528813870252208),(1356,133605831123122),(1357,1094503917638443209),(1358,34155622747824185818685457),(1359,1139544861915447469),(1360,104576031423286146071388189),(1361,1135039612953886928),(1362,16174973104),(1363,128657491845263),(1364,1288081174434152477),(1365,702645114417455128),(1366,1040449725517127830),(1367,1053962173532463302),(1368,8560329696078256980112),(1369,114363102093451),(1370,19260702770),(1371,132506990543049),(1372,1058466873409249419),(1373,3468379744106631536654),(1374,1058459725510049963),(1375,8892375592997273059361),(1376,213862662848611),(1377,70375053123654),(1378,576512435457318944),(1379,27918336094),(1380,968389382498762887),(1381,136901614207022),(1382,25569525854),(1383,4722929496601989464156),(1384,79171347136545),(1385,2515308503280075497729613917339700),(1386,24361566302),(1387,4722789853673566847002),(1388,13208413754460270772294),(1389,594281945740359474463745065006),(1390,70375052869682),(1391,576527279065546777),(1392,1013398437247467658),(1393,113813011087441),(1394,114852675792889122835365948),(1395,1139514620849135662),(1396,8892272009656087724065),(1397,231453506592850),(1398,1103511116020621519),(1399,4722875442960161013839),(1400,70126220951341723301773511),(1401,1044962122311319758),(1402,936862535235461255),(1403,1040455772696862855),(1404,136897855725614),(1405,9335043381186522202260),(1406,1414180314733232170),(1407,4908887883897574577143220932845614),(1408,129758143275051),(1409,12765570287955624935483),(1410,133604756594787),(1411,9298276039463033012434),(1412,12685041810),(1413,1139544862251368668),(1415,1085491220020101280),(1416,1085464823485284385),(1417,16617114724944771795730637837180223498),(1418,8523328116587884527662),(1419,104576695564620694282690589),(1420,1139544311555875016),(1421,1094503916765773870),(1422,13356465095208189386826),(1423,282281160218219458583758716934),(1424,1013430876397346961),(1425,123709823778973),(1426,13355712599),(1427,117661099884590),(1428,70375052673050),(1429,1085491220020125856),(1430,98967590600750),(1431,134156727500883),(1432,232760233399882601343867944977),(1433,4722929499351238295577),(1434,1288108114817843226),(1435,1288079527045759005),(1436,68008017722880265854574638),(1437,1135039612953878729),(1438,76473560858391335515414574),(1440,20771479616325677961960456857401491490),(1441,69521130771167260804972683),(1442,1139531666299707580),(1443,9298244509318174605513),(1444,9298240006267967594703),(1445,111833755868118619438080050),(1446,83571004350510),(1447,9335174029561348980936),(1448,13318999627365622546498),(1449,931039717589282765553613455432),(1450,1139547610761879752),(1451,1058466873409659034),(1453,127558852821160),(1454,1288114715176452128),(1455,557136794455680773327077883921),(1456,123709823385681),(1457,986399382491603098),(1458,157239760109600),(1459,123708480946222),(1460,1121530463204507694),(1461,990912328638898323),(1462,1139545411738632373),(1463,968389378673074311),(1464,132506990542953),(1465,1058470171206344843),(1466,114363101986891),(1467,931043344366755122988932989012),(1468,139104060407965),(1469,139104597278877),(1470,1139544311153098909),(1471,8080381054647694049326),(1472,106393404802553147407695918),(1473,73450914551750342389325870),(1474,73450914551748692584513582),(1475,1085494518957662409),(1476,139102986149997),(1477,7637857379452061827118),(1478,10552492487095607869472),(1483,12618536779965818167342),(1485,139103053611165),(1486,9335115460766765269025),(1488,12766061181414587195474),(1491,13466573562360965169186),(1494,1540294300788285527),(1498,132506990485680),(1499,11879669898),(1501,132506722107537),(1504,1094504467595583690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c25286c90865 0x1b141ae82e70dce 0x1f8436a88d70b02 0x22e424c849706ee) (w 0x1b4a1aec02d0fca 0x14241a182e715c6 0x15dc25284b10dca 0x226c45088ab0b02)) (q (w 0x1ec43f686cd0da2 0x2e043f787f30aca 0xd743f483c50b8e 0x10d21aec02d0fca) (w 0x1f8408988d70d8a 0xb43f2836d065a 0x1b5458286e68d93 0xb9c44983a30da7))) (q (q (w 0x22e424b83770d92 0xd2a364c35d0fce 0xb9c46b86d30d72 0xe243ab871f06e6) (w 0x22e424c849706ee 0x1f9c3f9802d0fca 0x174c36487e906ba 0xd843f5837d0682)) (q (w 0x259c1a383708683 0x165c2bb434b94fe 0xdcc17e834a86bb 0x174e58d8a7f071e) (w 0x19ea364ca2109a9 0xbec36d46e587be 0xe545dd46db914e 0xe3427e8aa28f63)))) (q (q (q (w 0xe3451c489385ca 0x1ecc52b82e4952b 0x9426b4ae38a66 0x2a9c1b94b0592ce) (w 0x1faa553c3011242 0xc9c20f4b0d94fa 0xabe15786db07be 0xdcc5578a8314fd)) (q (w 0xf7c2bd85770996 0x107a36dc3e907ce 0x5943ab86db1676 0xabe3f582af1546) (w 0x2afa36dc6e5083d 0xf7c39c46e5864e 0x107c36d873987d2 0x1f9458682af0dca))) (q (q (w 0xd041b087eb005a 0xabe214837d0b62 0x1b6e22180ff14e9 0x1f8436d89c10fd1) (w 0x1b641ef88cf02ca 0x28dc24b8757083e 0xabc1bb8395071a 0xd043f584290fce)) (q (w 0xdf42d8802d0fca 0x10a617c8aae855f 0x2e141e18b0506e5 0x19ec2578b7305ca) (w 0x13d454946e59476 0xe8c03e84429507 0xfd407f87e90f2e 0x29d43f089c11552))))) (q (q (q (q (w 0x1b3435886d9119e 0x237646e8154957f 0xd0c0a980950fd1 0x2561b9836d00de) (w 0x44c21a8a7702ad 0x1b644678b64960b 0x1f94586c3730932 0x12c458c4b1b805a)) (q (w 0xc0451d80931633 0x16c401687e51636 0x103454087789477 0xef4336857b0462) (w 0x126c17286d90b36 0x1b9224dca3b06ee 0x11d42f346e58a66 0x1f9c55f84989477))) (q (q (w 0x3741fe449b8936 0x2a061b98a7f0792 0x1b9454083011631 0x1c7c5574a81872a) (w 0x28ea55fc39506e6 0x57c596879704b6 0x156c2b085390456 0x166c2bd85770996)) (q (w 0xdc44a88ba09477 0xfcc53f87e90d66 0xf0e1d183c3077e 0xf0c2bb8a3b0961) (w 0x2afc17382e50b36 0xe543728a810fce 0x58c0b287790eae 0xb43f285b10936)))) (q (q (q (w 0xe3417c8b0c8787 0x126e01687e50786 0x259c2ce82450af5 0x14e44b98025165a) (w 0x1ace279855b09aa 0x1b3446786b111b9 0x126c3f384990db2 0xb43f283c3071a)) (q (w 0x1b962998bb48937 0xdcc38f8aaf045a 0xc7c5dd4a3b871a 0x126c0b287571476) (w 0xdf415783c3071a 0x1fac01687e50682 0x1a7c24e42af86c2 0x136446d83770a96))) (q (q (w 0xd06180872509ae 0x25f42888a650e89 0x2b1c49f8adb13f2 0xb43f187ed094e) (w 0xd863f887f30a4a 0x1ad41fb82f512f1 0xe1c4a386371246 0x1c9217ac45b08ae)) (q (w 0x1364551437d89e2 0xf0e1b982e70986 0x126e2da83770e51 0x18de52e83771545) (w 0x1b641ba88cf0c89 0xddc38e849d0606 0x1e5c225873b0686 0xabc22887e908be)))))) (q (q (q (q (q (w 0x1a7e01687e50fd6 0xd8429283410fdd 0x1f9434f87f1096a 0x114422d8457005a) (w 0x1fcc3fa87eb055e 0xc141ba43418ff2 0x46c4c0896714fe 0x111454884b3018e)) (q (w 0x1cec46283431692 0x1fb417a849c8d3f 0xb43f582af0fc6 0x1a7c1b088b10d9a) (w 0x1f943f983410fce 0x116c22b844b005a 0x117c3cb84510fd2 0x1fe43fa87eb055e))) (q (q (w 0x233c358873c85eb 0x1fac24e86d90d9a 0xabc225873b06ee 0xb921a0c02d0fca) (w 0x112c39d838d0f2a 0x1fac15784510fd2 0x126a34fc02d0fca 0x13643fb88db0b06)) (q (w 0xc04392837d09ae 0x110c1dd889286fb 0xf0c037815301fe 0x2cc18a8a108937) (w 0x126c3fb85830b6a 0x269c517849d06ee 0x248c36687270c62 0x129c45888d7158e)))) (q (q (q (w 0x1f8c3f6837d0fde 0x1fa422d84570896 0x1fe43f582af08a2 0xb43f287e70fe2) (w 0x133c173863686fb 0x1bba24dc4b509e2 0x1c9c24e85b5062a 0x2dfc22146378d9a)) (q (w 0xfd418283a312c6 0x1bbe2da84d9099e 0x259c07f83c10885 0x1bc01282e502a6) (w 0x133c1b984d709e6 0x259c1d18b6a8e3b 0x1c74173830507e6 0x12741bb8707068a))) (q (q (w 0x112c377872d120e 0x11443f4845f0f2e 0x1ac4314802d0fca 0x150425f85830c6e) (w 0x1fac157845708b6 0x126c3fb87ed0fc6 0x1a7c25a837d0fd6 0x126e3fa82f50ff2)) (q (w 0xe8c22180ff1651 0xcb428785cb0ad6 0x269c24e83770e0e 0x1b3431886b913f2) (w 0x129c45888d7158e 0x1fa4225849b0fde 0x1f943f582af08a2 0x12d41be87f1005a))))) (q (q (q (q (w 0x1fd417a87f90d3e 0xdf62788b5a85eb 0x250a0ebc1d70a29 0x290424dc0231332) (w 0x3fc08c89670606 0x112c1e289630886 0xb43f2845f0f2e 0x1fe422887e905ea)) (q (w 0x2daa17ac7eb055e 0x2bd426a46378796 0xb94182838d09e6 0x110c1a283bf12ce) (w 0xe8c36d469f888a 0x235c31886b907ea 0x11443f482f50fce 0xabc22587eb0ff2))) (q (q (w 0x233c4e087e085eb 0xdca358c7e90db2 0x18cc0ed46db8c22 0x12741bb837300de) (w 0x1f943f383010d62 0x76e3f587e9005a 0x1ac606380bf1559 0xd2e1a58a7f1325)) (q (w 0x136c2dd840d1699 0xbe417284010fee 0xb43f2861106e6 0x235c31887270fde) (w 0x22c4366849d06ee 0x1bbe3f387eb0fe6 0x192428d8abd0a39 0x2cd41b846498a66)))) (q (q (q (w 0x148c287832d085a 0xb9c26184d90ab6 0x28bc24e8377155e 0x248c366863113f2) (w 0x129c45888d7158e 0x12cc37786490fe2 0x1fa43fa81db0fde 0x1f9415782f50fd6)) (q (w 0xe8426741db805a 0x10b635c87188743 0xfcc1bb82e70db5 0x1b3431886b9093a) (w 0xb43f288b111ae 0x1fd40ed83ad0fd6 0x14e459641db8fd2 0x2cf417285e90b4a))) (q (q (w 0x112c27a84f315ce 0x191236dc4530f2e 0xd0c1bb8375115e 0xabc22587eb0e76) (w 0x191601687e50602 0x265c377ca33034d 0x135c46d81bd064a 0xc0432284b50e4a)) (q (w 0x191601687e503b6 0x1ae424e837711b9 0x22c446b86cd0c62 0x1f9432287e70fd6) (w 0x156c3f94645805a 0xb9c26184d90a8a 0x143c1bb83730a46 0x27e4517849d16ba))))))) (q (q (q (q (q (q (w 0x2b1c49186cd0c62 0x1fc425388b111ae 0x10fc22188c5065a 0x1f94157844b0fd6) (w 0x19143f781db005a 0xd0c1d345458fea 0x27541bb8710874f 0x1b344fc89a7093a)) (q (w 0x1fc425388b1158e 0xabc22587eb074e 0xb43f281db05ea 0x1fd432287ef0966) (w 0x10742b341db8a8a 0xe8c5c18372874f 0x12741bb83f50c22 0x235c36686310d72))) (q (q (w 0x1f943f581db1162 0x6f4596441d805a 0xbec33f825f099e 0x12bc33d857f0aee) (w 0xe9c20e87e68a8b 0xb43f284af0c92 0x76c3f587e9055e 0xbe45c643a785ea)) (q (w 0x276a20ec67b05c6 0xe243f986490ae6 0x10741e4834b0eae 0x1fda1a5c3770896) (w 0x29c417385950da6 0x1f94308837106e6 0xbd40ed844b005a 0x1fac24e8377055e)))) (q (q (q (w 0x156c2808ae68713 0x19ec1c485330bd2 0x1e5c17a81db0896 0x12741bb82af08a6) (w 0xb9c04a43898fd6 0x1f9c1c483a307e6 0x1ae424e83770696 0x22c446b86cd0c62)) (q (w 0x1fac157802d0fca 0x23d204ac2f503b6 0x2b9c33d8501071a 0x14cc4ed85e90ae6) (w 0x114c3cb844b0c92 0x1fa41d380948697 0xcb45c4850e812b 0x184431a8371032e))) (q (q (w 0x12741bb8387128e 0x2b1c318890713f2 0x1f8c3f687f311ae 0x1594225802d0fca) (w 0x113422782f503b6 0x1fac15784530f2e 0xbec5be43898fe2 0x112c01687e5155e)) (q (w 0x76c04a84530f2e 0x1fac15782f50fd2 0xe9c1c68b7c874f 0xb43f284bf0712) (w 0x1e5c17a81db0896 0x1fac15787e908a6 0xbe41724389812a 0xbdc21482e4874f))))) (q (q (q (q (w 0x2d0c1a7441d8962 0x1f9a214c41d1202 0x12741bb841d11ba 0x235c31886b9120e) (w 0x76c01687e50712 0x25604a87eb05ea 0x16042ca86d50fed 0x1ac424d89668713)) (q (w 0x107607f8301155a 0x16040a888a911e5 0x1de420e84b10aee 0x23143fb80ff081a) (w 0xf141fc89630886 0x76c157844b0fd6 0x107601687e5012a 0x2d7224dc69b1615))) (q (q (w 0x29fc1e584430c66 0xdcc45c8a5b0eae 0x112c3f582e505f6 0x1f9404a81db055e) (w 0xddc45d4567805a 0x1fcc24d859b0ace 0xbd4157844b0fd6 0xb43f2809503b6)) (q (w 0x15ec0628b088937 0xe3438845678886 0xefc1e582e50d3e 0x1aca2b3c5e70ace) (w 0xdcc26783450ae6 0xb9417d84f306da 0x159c2cd89bb0b36 0xbd4157844b0936)))) (q (q (q (w 0x76c01687e5012a 0x15e41e58b088937 0xabc22585e70aee 0xbd40ed83410962) (w 0x126c04a841d0fce 0x25424d8388812b 0x23721a0c2f503b6 0x1f9446b86310d72)) (q (w 0x26ec20e87e7005a 0x1f9404a859b0682 0x2560ed82f5005a 0x133a0edc2fd06e5) (w 0x152c26c818d164e 0x1fcc29288b10e12 0x112c39d87f1092a 0x25415784510fd2))) (q (q (w 0xbd601687e50fd6 0xd0617283c116d5 0x1d5c57f834512ce 0x6344dc8165060a) (w 0xbd45a3873b096a 0x1e5c225873b096a 0x11443f4809508be 0x1f943f582af0ff2)) (q (w 0x1c94593418d805a 0x1c242a584d9099e 0x1fc425a85251162 0x1d5c1c782e50f2a) (w 0x1fa404a849502ca 0x1f943f582af08a2 0x1fcc0c687f9005a 0x143c08c87da85eb)))))) (q (q (q (q (q (w 0x157c1e1852314fe 0x2b1c5888a2f13f2 0x1fbc1b084a71246 0x112c39d818d0fe2) (w 0x1d5c3fa845b08ae 0x1fa422f879702ca 0x25415787f908a2 0x63601687e50fd6)) (q (w 0xb943f7879506c1 0x6341ca838f05ea 0xb43f281650eae 0x1fa422d8457012a) (w 0x1fac15787f908a2 0xd1458a418d8fea 0x162a17ac37106e6 0x22c456d8709094a))) (q (q (w 0xefc21f832d06d2 0x29fc17a838f05ca 0x25424a81650eae 0x112c22f87970c6e) (w 0x1fa427487f10a4a 0x6343f582af08a2 0x1fe43f9802d0fca 0xda653f8ad086c3)) (q (w 0xda417a8ae906c1 0x117c3cb818d0c6e 0x112c3fc84510fd2 0x1f943f58095055e) (w 0x272c3fb4361805a 0x248c20a82791142 0xac17280d501fa 0xd144b382fd0042)))) (q (q (q (w 0x1de40ac837106e6 0x63431b836902c6 0x11443f4845f0f2e 0x254157844b0ff2) (w 0x1fbc01687e50fd6 0x87217ec3610fe6 0x137c34981e50cba 0x152c2a78a650a26)) (q (w 0x22c4563870913f2 0x14941df843f065a 0x174c1c787f105ca 0x12543f187ed0eae) (w 0x18dc04a845b08ae 0x1f9422f8797031a 0x1fe422887e9005a 0xbf4157844b0fd6))) (q (q (w 0x1fac04a81650fe6 0x29210ec3610fde 0x259c01082fd9622 0xe541b88373068a) (w 0x5943ab8159043a 0x112c0c6863706d2 0x117c3cb802d0fca 0xabc3fc84510fd2)) (q (w 0x2b9a010c7eb012a 0x514051809f037e 0xfca0c6cab300ce 0x100c17241bf875a) (w 0xb9c0df87e705f2 0x44c0ab41bf86e6 0x1de43f081bf00de 0x1f943f5809502c6))))) (q (q (q (q (w 0x235c35c8631005a 0x58c2018778837f 0x235c35c8095172e 0x1fac0df838f05ca) (w 0xb43f287e90fea 0x1fac04a8ad1037f 0xdcc1738ac2843b 0x58c3bc840d0fce)) (q (w 0xb43f287eb012a 0x24c15f853a86c3 0xb942cd85e30bce 0x151429d4093871e) (w 0x50c0a480c70402 0x29fc06882bb0bd2 0x5640b1877906c2 0x114c3cb8093012a))) (q (q (w 0xabc22580210fd6 0x2dea1b0c02d0fca 0x1e5c22583610712 0x843f582af08a6) (w 0x1fa404a821d15a2 0x1b6c214421d8fd6 0xd2c5578bbb063e 0x5943ab8395037e)) (q (w 0xb43f287e9043a 0x843f582af012a 0xbec1a082f4837f 0x4645c5421d86e6) (w 0x27e43fb89d5169e 0x248c56386e71316 0xb9c10e87ef094e 0x1cec1b9818d0fe2)))) (q (q (q (w 0x2540ac82af0896 0x840df802d0fca 0x2bb4100853a8683 0xaec5ce86150292) (w 0x1de417280d502b2 0x1f941a0838f02c6 0x112c01081bf005a 0xd063f58095055e)) (q (w 0x29fc08c80d115f5 0xabc22583410697 0x58c3bc802102b2 0x1f943f581bf012a) (w 0xe245854341805a 0x1c7c04982f50ba6 0x1f941a087f50c6e 0x6fc0af8797005a))) (q (q (w 0xabc22580950042 0x282c28740938fd6 0x2b1c51789f90986 0xb9c3f784a71246) (w 0xdc41b9821d065a 0xb43f2873b0fe2 0x1de40ac834a843b 0xbd60af879702c6)) (q (w 0x18dc4b3803505f9 0xbd40c6821d0fea 0x1de40ac8093072a 0x1e5c01687e502c6) (w 0x25401081bf02be 0x2b443f582af0896 0x22da010c0950fd6 0x1fd445387ef09b6)))))))) (q (q (q (q (q (q (q (w 0x2abc5dd87f31666 0xc743fb87790fd2 0x291c4928467064e 0x1aa41c584a316ce) (w 0x5c43fc802d0fca 0xe2c59140938042 0xb43f280210d52 0x5c6159813e812b)) (q (w 0x119c3f4844b14bd 0x2d9c18e836d065a 0x84354838b012a 0x1de40b0802d0fca) (w 0x840498757124a 0x256489829e8127 0x2d9c523891b0fed 0x29ac551418d8042))) (q (q (w 0xe2c5b38327063a 0x1f3c39b41bf8d52 0xdb41968a5e843b 0x1154251831d02b2) (w 0x1aa41c587e908f6 0x1e5c3fc802d0fca 0x6343fa874d0126 0x5640aa42af8042)) (q (w 0x128c225821c85eb 0xd0c2f788cf05ea 0x6fc1b9836d00de 0x1f94354838b063a) (w 0x24c3cb87f9005a 0x840c687f50e9a 0x2ce42514093855e 0x1aa41c584050fce)))) (q (q (q (w 0x63601687e50042 0x112c2188aeb0d81 0xdb41d6832d031a 0xb94202831d0fce) (w 0xb43f286a90716 0x2aba0c6c7f50042 0x6343f441bf863a 0xc743d98aae831b)) (q (w 0x105c14187f6843b 0xabe3a684190ef2 0xabc17ac8c30b75 0x2abc45387ef09b6) (w 0xb43f286a90716 0x1fdc18e83270fe6 0x840c6874d082e 0xe2c0c6874d043a))) (q (q (w 0x24c01687e50d52 0x5644bc418d8042 0x2d9c18e837300de 0x24c0c684650946) (w 0xb43f286a90716 0x16f451440218042 0x168c2f3402d89fe 0x14e41148b2d0752)) (q (w 0x24e016855b0ac2 0xf9c0c6c32705c9 0x176c29c8b68855f 0x1fdc04982af0ab6) (w 0x1fe42fd87f30bf2 0x2a4c1d442fd8bea 0xfa42e243418bd2 0xd2e29c82e51596))))) (q (q (q (q (w 0xd0651b802d0682 0x1fcc2fc87f70646 0xbf42fa87f90bf6 0x17941f682e485fb) (w 0x154c27f802d0752 0x168c2f24361864a 0x2a4c11183a9165a 0xbf43f543698aba)) (q (w 0x2cb42d185c485fb 0xe2611182291596 0xf062f88a470fed 0xf0417e43c38042) (w 0x249a20ec0210ff2 0x10c62518429882e 0x17dc3fb8a4705f9 0x1f9a229c7f30042))) (q (q (w 0x128c23dcb39147e 0xc9c3a689270fea 0x13a62ce85e68937 0x15162518b390fea) (w 0x11cc3cb816714bd 0x1f9c3bc85450896 0x28fc49283a9165a 0x14e41148757066a)) (q (w 0x156c2b08bbb0fe2 0x179224dc49b11ea 0x126c3f445458b3a 0x107401082fd0fca) (w 0x59c598449b88a6 0xaec3f88797066a 0x104c3bc85e715c6 0x11bc1bb87e507d2)))) (q (q (q (w 0x159e1ce875714a6 0x126a2b9c6a50df5 0x1fa420e84530ace 0xa7a17ec02105fa) (w 0x874172441d8c26 0x17e43fb809307ce 0x17ec3f985f50ff2 0x114c1c6834088a7)) (q (w 0x17d43fc85f90fee 0x2b2a1a0c5fb0fe6 0xd0401044538a72 0xf0c3f5434185fa) (w 0x1b821e1c7f90682 0x11ec3fa449b8682 0xe4425187e90e9a 0x1fdc17e85f70fe6))) (q (q (w 0xd043f580210936 0x1fcc1c8821d124e 0x8424d87f70bee 0xf0c1a087eb05fa) (w 0xd061c4897a85fb 0x17d43fc85f90fee 0x278415785fb0fe6 0x1fcc2fc87f70126)) (q (w 0xe262fa87f90bf6 0xf0e17283df1519 0xd841b4847b8a66 0x1fe41c48323146e) (w 0x17ec2fa87f70fe6 0xd8617e80210bf2 0x1fcc3f081011539 0x5ec04987970eae)))))) (q (q (q (q (q (w 0xcb420d877902e6 0x101c208874d1522 0x1fe423284a3082e 0x8417e87e50782) (w 0x260a1b4c3610fd6 0xe26232874d08f6 0x1ecc5468b5f0fcd 0x5ec3ab8389080a)) (q (w 0xda43fb85f70fe6 0xf043fc84650946 0x843f283610fd6 0x17dc3f9436985fa) (w 0xc8c52387f70712 0x1fac1e087f906d2 0xd8617e802106c2 0x24c4f082af0681))) (q (q (w 0x1b843fc85fb0fe6 0x24e17e802115f2 0x1fe4016834b16a9 0x1fac2fd85f50fe6) (w 0x24c1918a37148e 0x99a016c2fd0042 0x158400284f5061a 0x110c1d482cf023a)) (q (w 0xfa41ef8a6d12c6 0x128c0bd817305ca 0x24e2328391147e 0x128c04982cb12f5) (w 0x1fe43f984650722 0x17e42f885f70fd6 0x841b0802d0fee 0x7ec2f2402185fa)))) (q (q (q (w 0x17141f485ac805b 0xb3e25284c48127 0xbf619381c10a0d 0xd062c7858d1681) (w 0x7721a5c1090865 0x14820eec6050c72 0xf7c4644361895e 0xdc21b4ca410606)) (q (w 0x43c3044389872a 0x11c417243a98216 0x11c623a8a1c8783 0x10aa23dc46f0bd1) (w 0xf7c2bb442b804a 0x159e257849b87d2 0x10fa2c5c25b0bcd 0x108a2d6c445018e))) (q (q (w 0xe4c25145d394aa 0x51405c81488c23 0x71c195801c8173 0x7ec2f4401d814e) (w 0x634579461583f2 0x1aa319c4af0ace 0x7f60a0814303fa 0x54a31cc109130d)) (q (w 0xb92322c1030916 0x6844f4464985f6 0x25b44f889e88cbb 0x16b44f5857b065a) (w 0xb941f3879507d2 0x1ac44b580c501fe 0xf1c05f83fd05f2 0x16b64b489d111ca))))) (q (q (q (q (w 0x19ee22080bf0f8d 0x110a34dc9e10885 0x19ea34fc2e507ce 0x23944e889691592) (w 0x28dc02b84408cf7 0x1aa61a2836d06ea 0x15b233dca370cf5 0xe341b646b1847a)) (q (w 0x1b0654a82e48d67 0x1b4e4628a3714d5 0x135c26c81991165 0x1c9c50d46d5899e) (w 0x9cc519892d09aa 0x15ec11880c10312 0x218c14186d5096a 0x100c1f4840113ba))) (q (q (w 0xc0435486d30bda 0x25a455688e5090a 0x66449746d593a2 0x218c26a82830b72) (w 0x160417283f9064e 0x277406085ed0af6 0x232401187c701ba 0x121418086a90daa)) (q (w 0x27444b48aad11ca 0x12d40c684ce8db7 0xc0436986d50db6 0x1b5647289d112d2) (w 0x1aa41fe867b06d9 0x19ee4e888e512d2 0x19b432ec65d04e9 0x17b426c85bb0e5e)))) (q (q (q (w 0x1b6e242886312d6 0xa0c36a865d12d5 0x10344ee83f910c6 0x2192370c969090a) (w 0x16e4291858314ae 0x24b44f687270a1e 0x1b8424285ed0cd2 0x218c141832d13d6)) (q (w 0x19ec20689dd07f2 0x1214369896d10c2 0x25ac4b489d111ca 0x156c42f46e18daa) (w 0x1c9c2878a1f0a46 0x143e334892d13da 0x1b6c37088950cba 0x27ac36a896b12da))) (q (q (w 0x218c141832d0da6 0x19ec20689dd07f2 0x12144b488e513a2 0x30401181888cbb) (w 0x197424d857f1192 0x1b4c1fe84b10d52 0x1b5447289d112d2 0xb943ca88e48313)) (q (w 0x25a44e8818905f2 0xbe436a82e50e72 0x19764b489d10312 0x23941f385ad0885) (w 0x62418187c7090a 0x1e822d6c9d112d2 0x112c23585d7055a 0x110423587a08cf7))))))) (q (q (q (q (q (q (w 0x25a2354c0ff0202 0x138c4f344018802 0x130c05981cf046e 0x226c4c7829f053a) (w 0x1cfc39a82ad0c26 0x17b4235867b0f42 0x21644728427091e 0x160c1e884850f8a)) (q (w 0x1aa4200886312c6 0xd144f188651006 0x23944f5896d0b5a 0xbe417386d512d6) (w 0x21844b489d10312 0x23943ca84850cba 0x62417c82e513a2 0xdb2059c9d112d2))) (q (q (w 0xeec4e8843d112a 0x2cc4b483fb11ca 0x23944e984448313 0xfec1fc83a0846f) (w 0xf462a080b312d2 0x2744200c3450889 0x2252261c18911ca 0x25a447280b30776)) (q (w 0x26d40e9880289c7 0x2744271836d065a 0x25b44f589e907f6 0xf1425a83d112d6) (w 0x8dc4b488e50166 0x20c24288910312 0xf1c4e884c30f8e 0x1bc4b488e50166)))) (q (q (q (w 0x23941dd89d11192 0x626059896907f6 0x684141850f04e9 0xc9c431896b12da) (w 0xb941fc89dd170e 0x22544f584b5081a 0x27a41e2832d13a6 0x23941dd818910be)) (q (w 0x1b040598969090a 0x12144e8818910be 0x23944b480b30776 0x28b40e988d48313) (w 0xeec1d3836c846f 0x2cc0c4843913a2 0x2ce271896911ca 0x62622487130889))) (q (q (w 0xf462bf84eb0aed 0xc2e1fe831d0615 0x15fa1fdc3c50afd 0x130e1e2857704be) (w 0x15fa0f3c1e71345 0x130e1e284c3048e 0x133c26b81bd034d 0x200c0e9885c837b)) (q (w 0x13ae4ec829c89c7 0x82c287c6730535 0x1484509851a8b5b 0x19ce37a85128cbb) (w 0xc9c26a467b8416 0x1a7e537869e8d53 0x1322360c30109ad 0xc6c0c446d385ce))))) (q (q (q (q (w 0x6f20c4c37506e2 0x86c3ac46d58602 0xb4c30d82f28db7 0x1b8632a82088c37) (w 0x268a373c23d04e1 0x1352383c2d9096e 0x27e437147118602 0x143e287820e8dc7)) (q (w 0x9e012802709ad 0x216a389c4d90a99 0xefc34d47198342 0xc7c1b9471d85ca) (w 0x1a6a38fc38d1546 0x1ca61718469168a 0x158239bc4f109a1 0xa6a39cc37709b2))) (q (q (w 0x1aa239dc233054e 0xbec49346a985f6 0x1cfe18e830c8e7b 0x32445e818d0b89) (w 0x16543a2c5790aee 0x126c3a2474d8936 0x1fc038875c8e8b 0x1e5e03f89788eaf)) (q (w 0x1f1e3fe81010f35 0x1f3e40581010f51 0xd8a3f0c5350a39 0x28142f747e586fe) (w 0x2c003868a8fd3 0x2c00387b68fd7 0x2a6447547ed801a 0x14f42ae47ef8af2)))) (q (q (q (w 0xc2633f83088fe3 0x13423fbc4af09ad 0xb9c26b47f9895e 0x16a450785aa9127) (w 0x16ae29a89748b53 0x1582282c3270a09 0x14cc2ae48a994a6 0x22ce36f8196915f)) (q (w 0xf2418548b78c16 0x22e61a684488617 0x1792461ca151061 0xcbc53948d58b2a) (w 0x1604597432f866e 0x236e29d85e4866f 0x11e21ccc39905c9 0xfb45cd892713c2))) (q (q (w 0x99412c857891bb 0x23ae26d854c91cb 0x1344267831b12e5 0x294c5a349138a02) (w 0x6e4168491b85c6 0x2db44ed492f8376 0x23742f449678a66 0x13c42ae48dd8bca)) (q (w 0x25ae111855e92d3 0x15c208ec05f0239 0xddc120496d9316 0x25f629985e492eb) (w 0x15824c0c28d0b89 0xcd421a498f8452 0x265e1cd82e49327 0x2a6a4dac1d30a21)))))) (q (q (q (q (q (w 0x141c5ad49b9864e 0x1840ef49cb8322 0x27460dc8b5a83bf 0x1d324e9c0c9048d) (w 0x13cc17249d5895e 0x277632f860493b3 0x247a4f1c56713b1 0x223a018c0330062)) (q (w 0xce4ae88650bf2 0x230625388c1127d 0x220a192c3250a0d 0x24142ea491f866a) (w 0x9f41198adc920b 0x524028806a92bb 0xe743ab406b8286 0xfa455249e78722))) (q (q (w 0x10b42b849e98b8a 0x1fc2216c3ad175a 0x56c0a849eb89fe 0x112c501854e93e3) (w 0xdfc4588aef0e12 0x282e23388fa940b 0x283e5298399045d 0x28462f385a505c9)) (q (w 0x179a509c1950a7e 0x28561918a37147a 0x2c0a0fdc1fb1401 0x343aa4a018916) (w 0x286e2f88ae48eab 0xfd250ec5f31445 0x121c5d64a23891e 0x28b62448aa09453)))) (q (q (q (w 0x2c5a3a4c4910e91 0x122c4714a338912 0x28ee0ad8b3691c7 0x55210ec3230439) (w 0x60c3834a3d891e 0x16ae0c885aa8e0f 0x24324f5c19113d5 0x17c453d490d8bee)) (q (w 0x296e2fd8aee9483 0xd0252ec48f1575 0x12e43e543418976 0x24e624789388f97) (w 0x392502c4831409 0x2992071c0e3000a 0x120c3f240e58bf6 0x297e2458b048fcb))) (q (q (w 0x8da241c48314b5 0x17ec50242378be6 0x17c21d834e940b 0x21940af87ae94b7) (w 0x2a642d7857894cb 0x29c60118b6e94df 0x2bc253dc44b0885 0x131253fc8a7095e)) (q (w 0xd0c0c44a81894e 0x1840fb81e09537 0xbb426341e18a32 0x2a7636f84aa8a33) (w 0x2a86268867f0a0d 0x223a559ca350945 0x146a55dc87b09b6 0x2eda0efc51d03be))))) (q (q (q (q (w 0x1864a68bc100c2 0x146e3028ac10a21 0x222a55ec2eb14e5 0x1a4255fc87709b6) (w 0x1a46003800b001a 0x17fa184c30909ad 0x20e21a3c003068e 0x2b0643088491452)) (q (w 0x2b0e4218583108d 0xf2565c3350a29 0x1be428a403d8656 0x15ae1d6856a8df3) (w 0x2b4629c85a906ad 0x1c005800d0315 0x616006818495b7 0xff4572c31d1469))) (q (q (w 0x29ee1d18a7a87fb 0x2b362f88acd1435 0xcde21983370bad 0x24022ebc2291489) (w 0x13e40494ae78686 0x8f41394ae9851a 0x2416482856c95d7 0x17144c0828915b5)) (q (w 0x2c00687769303 0x2a2c2f34aed800e 0x2c00386949517 0x1c0c34aef801a) (w 0x1c3dd4af1801a 0x20aa579c00d0016 0x17742ae4af58342 0x28542b04af98b8a)))) (q (q (q (w 0x2bfe11484ff15f7 0x179a581c5a105c9 0x2bec27e8b03146a 0x17942aa85c489fb) (w 0x2c36080879e960b 0x239a588c15311c6 0x13f2339c1d30ce6 0x1c5c2b64b05960a)) (q (w 0x1c5e11e84a7136a 0x1c562b687150411 0xdf434284a70342 0x74c56d8211047a) (w 0x2bbc3db8223165a 0x1c3f58187139a 0x168c56d800d0016 0x2bfc58285810b2a))) (q (q (w 0x1af227ec4fd0446 0x262c262856d09b2 0x19d425381a1117e 0xdf414d86850cee) (w 0x2bbc596823d03a6 0x61c3f682a3139a 0x2b6c3aa894b0fd6 0xae4006800b000e)) (q (w 0x18b20c3c4fd056a 0x4043d346bd9316 0xa6c14e81d315ff 0x2c16588862b122a) (w 0x212258ac5950b89 0x2c3258bc827066a 0x13fc57c4b0d8226 0x61e27e81870452))))))))) (q (q (q (q (q (q (q (q (w 0x61c16685c30ab9 0x13f62df85e4859b 0x13f42dfc2c90ab9 0x9c2166c187059a) (w 0x13f60d089b513f6 0x61a4fdc5c3030d 0x129c27e445388a6 0x1a143f684fd847a)) (q (w 0x1a2c4fd845316b6 0x340038aef1296 0x14e456d800b0eaa 0xa2413c85230a66) (w 0x2d420c3c187051a 0x6cc277835307aa 0x14542b8856d0626 0x13f410484c50992))) (q (q (w 0x22fc49584a703a6 0x19944d3866913da 0x114e0d0823d04e2 0x183a0c3c1870599) (w 0x18f415042cd8342 0x1c48e460f84e6 0x1e624fdc00b001a 0x58c3b14af98206)) (q (w 0x23644714b1982c2 0x2c00748e38416 0x340038684801f 0x343f546858016) (w 0x82c48583628fd7 0x2c6e19685129217 0x1b842f74b278a46 0x2cb61ca85608dc3)))) (q (q (q (w 0x110a597c3c50d3d 0x24fa598c3c5055e 0x10c0f34b338be6 0xb42021c20d0412) (w 0x4044f841e784f2 0x2cde11d8276966b 0x12f40d68257031d 0x2cee03f88269673)) (q (w 0x2b0259ec4770285 0x14944da4b3f8d72 0x2d0e1f484229683 0xbb41b24b4592f6) (w 0x25604a84349693 0x54a368c6230da1 0x293a5a6c11300e2 0x115c3434a4f9492))) (q (q (w 0x16de2e685b696a3 0x1f2a295c3850a55 0x9a453745cd88b6 0x116c22b86928f97) (w 0x116e22d8b5088af 0x1a4e2c1858f116d 0x15341c281e90a5d 0x9f4305452f8aa2)) (q (w 0xd2448148b78502 0x2d4633f82e49207 0x2d5626d81a10989 0x1ac64218ac30d61) (w 0x2dd24c2c0831309 0x27b42884b5980de 0x2041a2837096bb 0x2d9608785fc96bf))))) (q (q (q (q (w 0x2cca5b3c4f10b89 0xdca5b4c52516ba 0x2dae1c885610996 0x17ba5b6c39d0abd) (w 0x44c4e2441d883a 0x27161968343106e 0xe4448082e3149d 0x264626c89909203)) (q (w 0x293e090834312c1 0x20dc4b081130d7d 0x15fc54c83cc96df 0x25144a8833696e7) (w 0x119c0b988fa866f 0x3fc080879d16eb 0xa7c48b815696f7 0x44c5bd883696fb))) (q (q (w 0x7562c081d496f7 0x28b25bfc02b01cd 0x2ed44f04a2d94ee 0x2e0e14a8adc9703) (w 0x3fc0898445106d 0x2e2650a84a2970b 0x2d2a2c9c3d50b25 0x2b1c35f89a701fe)) (q (w 0x11944b04b4b96de 0x10445874b6f8166 0x128c20983988823 0x2e362ca85e69717) (w 0x12625c7c2b90f7d 0x256c4f44b91920e 0x148c4d8495b9082 0x13ba4d8c94d0e8a)))) (q (q (q (w 0x13be26284c90626 0x2e4e2f7866d166d 0x26d25cac4d91659 0x126c3244b978a46) (w 0x26c25ccc4af037a 0x2e4433c49b1895e 0x17d4080845f053e 0x2cc0ac816b0f3a)) (q (w 0x8b45ca4b919072 0x1842aa8b5a972b 0x7b44d14b9d895e 0x83c2ec819f0336) (w 0x1114037844b0416 0x44c08788370312 0x1cec14f823b01fe 0x1ef441d88150536))) (q (q (w 0x13142c685cc9347 0x6842ea85d911da 0x148441e8523094a 0x7240e583610a3e) (w 0x1ef440a89c51346 0x9a416845cd8bea 0x12bc2bc87ef14de 0x8c410881a1107a)) (q (w 0xa6c105820f1722 0xa640ab48ed908e 0x18c40d082771723 0x2e7e2f7866d11ae) (w 0x6f40a980110751 0xc44173849508ae 0x148c1b183670bb2 0x12bc1b0894d065a)))))) (q (q (q (q (q (w 0x23b40e48b9f107a 0x208c03f88f10f02 0x1ef441d88150b9a 0x1a9431888450fce) (w 0x184c32a88d70d8a 0x28bc45887350bde 0x20e42fa80b31246 0x2b644204457908e)) (q (w 0x19741ca82e7094a 0x1d7c1a3837106ea 0x684107806f00e2 0x51a1a3c7e7107a) (w 0x6241e683e514ce 0x272402e805307a2 0x12bc1b0865d0012 0x684149827680a7))) (q (q (w 0x2714029883d068e 0xab43ce82a30fce 0x22f20a3c7ff108e 0x12bc1848a6f000a) (w 0x684168883d050e 0x82c10782110332 0x9c21a3c16b0fce 0x55a2e6c2810336)) (q (w 0x23c43c08347052e 0x1e740a3882300fe 0x1f9c22b82a3055a 0x235c3628631108a) (w 0x28bc2f7866d0caa 0x20e42fa80b31246 0x29ba0a3c7ff108e 0x5bc13c82d10566)))) (q (q (q (w 0x844038875f04ea 0x12c40d08209041e 0x26ec5a34347907a 0x12944208a9905ca) (w 0xcb428985150a4a 0x211c14d82311346 0x26d222bc83f03a6 0x1b7c302819703da)) (q (w 0x67c0cd83a90bfa 0x208c03f88e7041e 0x1e741a384bf08ae 0x42c080810f0462) (w 0x20ec40a829f0536 0x74c39d85650f7a 0x1fba1a3c847107e 0xb4413c82710462))) (q (q (w 0x844038875f02de 0x12c40d08209041e 0x25d42af48ed907a 0x87c29185d102ca) (w 0x65c5a089b51082 0x182c30b86df0cb6 0x239c10782110336 0x27e432a87bd1076)) (q (w 0x184c0e9873b158e 0x174615585f50bde 0x18144da81b30b6d 0x8ec3f785fd094a) (w 0xb4413c82710462 0xa8c0e982090422 0x8ec56b45b78556 0x66c2db465b8216))))) (q (q (q (q (w 0x1d7c302816f0b6f 0x1dc03d80710bfa 0x23b425f865b0ba2 0xa8c15682ab0f3a) (w 0x20fc0e9873b068e 0x20ec40a8565028e 0x195442287e70f7a 0x1c9c2f786130cda)) (q (w 0x2b1c4fc88b10e6a 0x2cc42388390bea 0x66c38341478ffe 0x43c1558277033e) (w 0x1cec32d8ad70536 0xd1e2f786130cda 0x1746566844b1695 0x19b4476c1a104ed))) (q (q (w 0x1b9a4bac23d0bde 0x1b7c45b860b0336 0x174415389750952 0x19b43de883b0a12) (w 0x8f41a381cb0bde 0x17440e9883e8ba3 0x2b0c358823d068e 0x248c4c581471086)) (q (w 0x2cc3ff87e7108a 0x51e42388390bea 0x1fc41189c50311 0x44c41b80ff00de) (w 0x181410a895a868f 0x67c0cd828f0bfa 0x1e0410881a112b7 0xd1c478820b041e)))) (q (q (q (w 0x1ef441d8815021e 0x6cc2624975908e 0x17f436f86050956 0x83c03b807b0c12) (w 0x14a4d1c1a10412 0x55a029c7ff138a 0x14c4118acd80fe 0xaac3ce89a3107a)) (q (w 0x25d414f82a3055a 0x1ef441d88150a12 0x18c432d85650fce 0x28bc32a88d70d8a) (w 0x17bc309873b1246 0x14e3ff88470bea 0x6c42928529043d 0x180413a85d50cb2))) (q (q (w 0x15e403d80710b02 0x6842588209041e 0x256c3c04659897e 0x239c478820f0422) (w 0x20f422b882300fe 0xa6c08782310cb2 0x1ef441d8815053e 0x20fc423873b0bea)) (q (w 0x18140d8827488af 0x83c03b807b0bfa 0x1ef441d88150412 0x43c03b81568363) (w 0x67c0cd86050bfa 0x14c22b82ab0362 0x184c39a89f90e76 0x196c31886550cda))))))) (q (q (q (q (q (q (w 0x235c2f788b1158e 0x1f9c3de883b102a 0x14e42385f50ffe 0x2e420d8c10b16c9) (w 0x235c31882770166 0x2cc0d085ef0cda 0xbca22bc8390bea 0x12ac26284c909ca)) (q (w 0xa7436e86971342 0x1fc1a386070c02 0x6845c9845700f6 0x20ec40a89b1107a) (w 0x7440e485650f7a 0x1b140e9883f0396 0x1cd42f7861311ae 0x2cc4918a2f1162))) (q (q (w 0x9da1a3c8390bea 0x115e1498157040e 0x18c43368347052e 0x211c2fa88d70bde) (w 0x1ffc059883900a6 0x6c430240538fce 0x9dc155819f0336 0x19b456b829b0e76)) (q (w 0x167a1a3c5ef0c26 0x19662f784e5847a 0x181c36f8b390765 0x6840cf8aeb0752) (w 0x19b44fa810b0cb2 0x248c4c585ef0c26 0xd1c0e981cb03a2 0x20ec3de85f5047a)))) (q (q (q (w 0x14fc28f43b3902a 0x9e4168822d0442 0x1d7c37389c502de 0x1fc03882071046) (w 0xab414b879d02ae 0x74c41f83b30546 0x1b1433683470392 0x8f446b85ef0c62)) (q (w 0x17d40a380531086 0x20ec40a80b31072 0x1ffc42387e70f7a 0x12bc57b8b9880a7) (w 0x272c29f41478722 0x12bc0a38bc10cfe 0x26fc107883d0332 0x293c33b892b0fce))) (q (q (w 0x17c448a8ac70242 0x51e0298847108a 0x1c41b883930ebd 0x1f9c527814700de) (w 0x17c448a8ac70242 0x51e0298847108a 0x148c2928a451081 0x1d7c0bd8b0e8767)) (q (w 0x85410983bf1082 0x1604349844b0aee 0x27f42ea85d9094a 0x83c108819b0766) (w 0x1ef441d89bf0416 0x1cd433b892b0be2 0x210232cc29f0ce2 0x112c5258a1d0e3e))))) (q (q (q (q (w 0x1d7c0bd83930946 0x20fc32c806f00e2 0x2b1c0908961028e 0xa7c33889150e6a) (w 0x1ffc0298b7b0fce 0x51e42388450be2 0x6540308b9d0a7d 0x1fbc53782d10326)) (q (w 0x14244d1883d095e 0x1f9c3de883b102a 0xa9c15582a30aca 0x51c156879d02e6) (w 0x28bc2f786550cb6 0x17c456b82311246 0x14c5bd8847108a 0x16dc4d040618ffe))) (q (q (w 0x20fc0ab807700f6 0x19b439389f900c2 0x2b1c56b86310caa 0x205446b85ef1162) (w 0x2dec3f387bd1076 0xa9c15588450be2 0x51c156879d02e6 0x18602987ff108e)) (q (w 0x1c411bc237107d 0x21043af87950436 0xddc1c883930716 0x4844b084670946) (w 0xab43ce817300c2 0x211c3f387ff028e 0x18c40ab406180a6 0x9d20a3c5f111ae)))) (q (q (q (w 0x1ec10389a10502 0x20ec40a86bf028e 0x72c0e88b7b0f7a 0x115c2f885ef0cda) (w 0x235c2f786310cda 0x1d1a0a3c5f116f6 0x226c384854b06ee 0x240442084db098a)) (q (w 0x20f425285230342 0x293c1b085210a3e 0x74c41f81470242 0x21142f880610392) (w 0x1ffc02988470fce 0x51e3a18aa480c3 0x279c3af817b045a 0x12ac27742a780e2))) (q (q (w 0x67c0cd89a08557 0x18222bc1cb03a2 0x20fa030c053148e 0xe8c22588c50766) (w 0x1cd42b78a1b0baa 0x84433a86711316 0x17c411e85ad0536 0x1e5410d82368767)) (q (w 0xe4c1c588410ebe 0x119c25183770722 0xecc156879d02e6 0xa0c4928780846f) (w 0x8dc0a68a510767 0x2b0c1a3812112c2 0x1ef441d88150be2 0x8de421823d108e)))))) (q (q (q (q (q (w 0x8dc277ca471089 0x17444c586b0846f 0x211c2f888431246 0x119c356456f9586) (w 0x129448282ad0f3a 0x293c28f85210a46 0x2b0c2b7812112c2 0x210c11e88470be2)) (q (w 0x16b65bd86be8adf 0x20fc0e4856f09dd 0x1843f3823703a6 0x1fa2029c7ff00a6) (w 0x2a740ce406183a6 0x67611d89a10c12 0x136426284a50e99 0x28bc0d085950b8a))) (q (q (w 0x164c2b842379246 0x1c8c25484ef8ada 0x181430586350adf 0x15e40ea84d08b27) (w 0x11b450141d5895e 0x45c02488370a26 0x16de080879c822f 0x5ac2db45d18576)) (q (w 0x1e042e8865985a2 0x84413a82790506 0x68432dc29f0412 0x83410888ae8d27) (w 0x136426d80191082 0x1b7c25584c50992 0x72c0ce8275116e 0x205441f869303a2)))) (q (q (q (w 0x6760d087bd1076 0x67232dc1d30cb5 0x28bc32d88ed047a 0x248c48a86550cda) (w 0x1a4e0d08ac70bde 0x1962356c2b5171d 0x84413a85d104f2 0x240a2e8c29f0412)) (q (w 0x19fc41b81a50796 0xcb417287bf086e 0xa644a683610a6e 0x23cc3c085d10392) (w 0x15e454c83a30b02 0x1b1411881150afe 0x12bc49188a111ae 0x245432a865b107e))) (q (q (w 0x20f42f7866d158e 0x19b413b85f90d26 0x281a0d2c5f90bde 0x17a44208b9b150a) (w 0x65c4da85230a4e 0x45c30389a10dba 0xa7c41f85b70576 0x8ec137845703aa)) (q (w 0x1ef441d88150462 0x67c0cc883d0aca 0x153442045b78336 0x13444e6852309b2) (w 0x80c2e8c4af129a 0x18414d883f0392 0x20f40d281990b6e 0x2b1c4fc89150d26))))) (q (q (q (q (w 0x22c438489231142 0x8f413b41a58bf2 0x12a42c3856c8cb3 0x181a2c3c6dd031e) (w 0x19640cf85870216 0xa6c2e681d10396 0x210c11e89f500c2 0x24544d3866d034a)) (q (w 0x20543498ac70bde 0x1f9c3ff87bd1076 0x21142fc80b300a6 0x14dc25841a59072) (w 0x1efc11888d51296 0xa2414682710d5a 0x68425f823704f2 0x210a11bc5ef0cda))) (q (q (w 0x17bc33682370cb2 0x61c42085fb0342 0x173627c8980846f 0x235232dc2b90d5a) (w 0x129432d89b50a46 0x299c5a746938b2a 0x27842f346b185c6 0x2c5415a84f70dcf)) (q (w 0x32420788bd048e 0x27b434985770d62 0x61c118829b0cee 0x275441f81d30b2a) (w 0x13de3f387ff00a6 0x13dc4a58ad50d25 0x21042fd89d5107e 0x20e411b883d030e)))) (q (q (q (w 0x1ffc3f380530166 0x167c2f744f7834a 0x8f439dc5fb0d63 0x14bc26c89808fd3) (w 0x181c2f287030a6e 0x15c42c080b10cb6 0x1ef440a84a50ada 0x61c42085fb0b8e)) (q (w 0x148c389452f907e 0x80c297851d09a2 0x7443f48199033e 0x1c2441f829b0392) (w 0x18435f8915134e 0x210c11e8ac71162 0x1ffc11b883d09ee 0x21042fd87e70166))) (q (q (w 0x20e402981a5030e 0x1ec03b8606834b 0x86427bc18f046f 0x7ac0e582088a5f) (w 0x1c0e0d082748cb7 0x20ec40a828109ed 0x83c38184f78f7a 0x2114119823b0526)) (q (w 0x19b413b81a10cb6 0x21142fc85ef0caa 0x1c0e0d088390166 0x2c54144828d0f7d) (w 0x14dc25284c509b2 0x6544e947138e9a 0x1d3629d894b0aee 0x248c51787130962)))))))) (q (q (q (q (q (w 0x165446a88410bf6 0x14c3ff8703030e 0x69415188390166 0x1c0e3f381a1097e) (w 0x8f442285f90d61 0x61c39d88408d63 0x1c0c421823d0d62 0x14c3f387ff0342)) (q (w 0x1b72358c8390166 0x9d2381c197046e 0x8ec149820f09ee 0x195432d866d0466) (w 0x69442285f90bde 0x1ffc3f380b31072 0x17e42f7866d04ee 0x13de0598839108a))) (q (q (w 0x144c4da8045163d 0x1c4e0f581ef11ce 0x14c4473858114c5 0x148c1a980450bca) (w 0x1c140cb89b50a2a 0x2684302860b0c6a 0x9bc0ea883f0e26 0x8c4119823b0526)) (q (w 0x171c3de883b102a 0x67c0cc883d0546 0x179a0eac5650336 0x278417287058b36) (w 0x12bc33f8113106e 0x41c08b879c8fd3 0x20540858712820f 0x41415841178f7a)))) (q (q (q (w 0x18642fe87138d02 0x9f408b88af8c0a 0x1fa441f810704e6 0x1ef441d881515ae) (w 0x27e441e82a30b8e 0x17bc3368655158e 0x174441f41178aca 0x45c0e481d30406)) (q (w 0x2b1c4fc883d03aa 0x248c45085ef0caa 0x67c0cc88b10e12 0x11b45ab41178336) (w 0x44c03f88371046 0x7ac154820b0f3a 0x16141da41d581fe 0x15b42b88109020a))) (q (q (w 0x1b7c34084a90562 0x161c45b86190c86 0x14245c1895d03aa 0x269c2e387bd1076) (w 0x2b5c2f78655158e 0x2baa082c5f9047a 0x7562fc85ef0cda 0xcb433f8b9b1709)) (q (w 0x7bc15485130f3a 0x41c0ea827d115e 0x2b5c082883f096a 0x171c3de883b102a) (w 0x2b1c4fc883d0546 0x416421823d0bf2 0x41414b820702ad 0x6640cf819b022e))))) (q (q (q (q (w 0x17e446b863109ee 0x14c3f387ff108a 0x1ac40d288390166 0x252c349883e820b) (w 0x8c411e884313aa 0x20fc349874c83ab 0x1ffc4ea859511aa 0x61c0d282a30fce)) (q (w 0x1ac441e810500a6 0x13de36f856e876b 0x15be3de88150751 0x153c2a6831509d9) (w 0x1c1a0f7c1eb03de 0x41c0f786190e26 0x1bcc39184f709de 0x2b5c5c182550ade))) (q (q (w 0xa8c2e387bd1076 0x269c0c388410b62 0x27e40ea88b10e12 0x2baa083c83d158e) (w 0x74c0e5859304aa 0x1cec0cf819b020e 0x19b40ea83b51086 0x2b1c2f789f9134e)) (q (w 0x171c3ff87bd1076 0x16c441e81a50166 0x21042fd87e70d62 0x20e40298105030e) (w 0x41e299855e820b 0x6963de8815046d 0x756257859b16a1 0xa7a0f7c39d1641)))) (q (q (q (w 0xed6326891516f6 0x17bc276c66d04e9 0x41c3a08a5289df 0x6940c744f78a66) (w 0x13dc42082150432 0xed410782090422 0x8ec11987bd1076 0xb920d2c23d1086)) (q (w 0x12bc33f856f9532 0x210c0cc81a1107a 0x1efa2c3c4ef0b0b 0x88c11486ad0a8a) (w 0x67227bc53309ee 0x192c49686711136 0x293c1b0419d847a 0x287a2e8c843107a))) (q (q (w 0x21042e8819d0e4e 0x6940e4858709ee 0x210c118883f0b0a 0x18f413a419d847a) (w 0x83c277814d053e 0x16da0a6c1d3076a 0x248c48a89f91142 0x68411e8843158e)) (q (w 0xed60bd8610834b 0x53e0388161029d 0x19e431883b50ebe 0x2dec492829f0f02) (w 0x5340d2812116de 0xa6c19d03a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,54408008319304680359378960),(13,15532473782929018912775),(14,70427603630808318149271692),(16,770094),(19,127008760782983),(22,1139544858761240749),(24,16617053857904990317674203731435069449),(25,138555109933185),(29,116559575130249),(30,1049431082355728518),(33,3367548648892260790728930442054176270729756678),(38,126033247002113479417102347),(41,16913186902),(48,38689574254271261716135983),(53,66497856829283426775498896),(60,114363101438023),(62,121510733349021),(73,9298280542513306992820),(74,232760536037143348928926007322),(89,1835103),(90,15384953880132746117139),(92,8117414157133615882380),(109,121508719665298),(113,14362542231),(114,13577312604388663763017),(130,15034138710),(131,1139543212648169648),(138,1139544311555596466),(139,2821375057634216314878842359436974053828976679),(142,111610900471954),(143,14631010459),(144,14362984543),(157,7674638247921580048399),(163,1085491219214500000),(166,344403144202123780188554203941233337196591),(167,1288055333696249873),(182,1135039612953690313),(184,6678442016945235722380),(194,6641602578041531351174),(195,16980582641),(196,986402131404865678),(197,124804368777350),(198,1908948),(199,14905419600110310195234),(203,194621209362531),(209,10847144907794660253702),(211,11275657350),(215,127008761233513),(216,14351864159359312551942),(222,127008761233542),(223,1053962173532463305),(230,2170465435547780508135207559380998),(234,9335156016812174139558),(235,13355924648406880313355),(236,70375657103439),(237,936862535436583047),(238,2150183023526277184971203076702218),(239,129758144512172),(240,15906463915),(243,103365905481785),(247,1085491220019650705),(253,130307833077937),(254,66496823744058005491155082),(270,1139543211507310793),(283,14942159963120948363279),(288,4722803383716721328160),(289,11289920815357093109778),(291,12081062034),(292,16241819827),(293,16241811602),(307,936862535235272838),(339,8892344071097678159887),(341,59822521789457141373682874577469112358),(343,1908957),(358,468430990793441327),(359,1612413468148555814),(365,12027736546106740891654),(368,14794739153262386675778),(377,12027664488512367419398),(378,576527279736995896),(379,1139544311555875029),(382,136355549880497),(387,1085470876638642321),(388,8523413693231168536710),(389,73450730012249808406995078),(400,109412682498185),(402,1117024664621293736),(407,2028466291749516073564784185065478),(408,53199119357155448965939336),(411,69290938346567771454956415572857290778),(414,12175256455500821782538),(415,262466865186225991416331452422),(416,2535600817311215543840439949131810),(419,21270183481375530474336862734947532834),(421,104575551798932480008347677),(427,1139544862318100653),(430,1121529913046376658),(432,1094503917571096746),(436,968387729405624455),(446,1121528813870399656),(452,1085481323206942862),(453,123709286916303),(460,123709286916241),(464,1117024664487215302),(467,118211728761031),(468,15089733922307694616582),(473,1013427572023410745),(474,123709823770769),(475,12470512451469814947858),(476,12470512453668838203410),(480,123709890822301),(481,1053963273782280392),(487,2039961),(488,133605831098514),(508,2040023),(509,1094498968963571890),(510,121510464995478),(512,990912328437547147),(516,73148646153823890047664334),(518,1761433),(519,9003105606939157643476),(520,1121528813467697312),(526,4722789854223926640666),(532,139104932864221),(533,11879637135),(534,4243192541399833305138),(536,1139547610023592096),(553,19940752691209069401735408180678557743),(555,247607957310045206481339736098),(557,122408351372412926619615298),(560,2515266406971510306941989988876316),(568,1139547609218121885),(573,1139540463198052540),(576,4722803382616874156102),(577,62128917282895),(589,16309305557),(596,194620672491619),(597,194621209395299),(598,414381198463688736),(600,15705358563),(601,16242229475),(602,16242262243),(608,9335092954321689174215),(609,1094498968963571858),(625,1053965464549842987),(626,238051985416230),(628,1139544311153000629),(629,2213875032012842385434),(630,29058596902),(635,76473524293741836056051798),(638,34760602292582298973306927),(642,136355080093864),(647,18136064235225958058344462),(652,13208337187767973437478),(653,492747810991224017340240771176099479879714),(661,111225898334040836526579789),(663,18777373844846104901126468515104178191),(664,13429788193594314162220),(674,1139544312226742453),(691,133606435250389),(693,13651113095330339184727),(695,133605831016626),(697,2974031),(706,71032287910526423308558375),(708,12987084341976450695193),(709,1139544860908757171),(712,13724936101522781667380),(713,4125806661722910743014263376384913609589063714),(719,29058547750),(724,9150688575525389566132),(725,9150670557278186635437),(726,557137699932560374883097731122),(735,132506990739641),(742,9187577554025263235241),(744,71032287874497627363729494),(745,74961702841849758124081304),(747,1085497267669557417),(759,28992077918),(766,14351864145614343323654),(767,8486466158039661658246),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,3449143),(775,265743167696224282),(777,3547451),(778,139102986313901),(779,14647165183078376472610),(780,14794739135668052885538),(781,247614002861602096447494873094),(785,3449113),(786,3514649),(787,3547417),(788,3383583),(792,3514655),(793,1094503917571195086),(794,3187043),(795,1094495670428213395),(796,94905289007702009469853725),(797,14647165200672710262850),(802,1288079523354746894),(803,9335169527061703123164),(804,127007821783239),(808,20335034462),(810,3547439),(812,170432020308006),(813,11142108172536586280998),(814,129207784521866),(815,3186995),(816,11326598117525976858630),(817,10470252679),(819,225206372802052134),(822,3547447),(825,32644945066125572801159182),(829,32644945066119525420056590),(834,1035926881885814886),(835,14942313105852063088706),(836,2028448957264014187361744988487686),(837,1089951383434608754),(838,1080944184179867760),(839,702641815480746012),(840,1116991675178483832),(842,1053922586415644778),(845,1139531116342476954),(847,986406529988247702),(849,4722789871818260496410),(850,3514703),(852,127007486189734),(857,1085481323207401670),(858,3449175),(860,3514711),(862,3039519),(863,4722789854223926706202),(864,1040455773166624934),(866,3514715),(868,1396243443337445432),(869,127006881923177),(872,2892057),(873,1612398074918617126),(874,1040455773166624902),(875,8590647366),(877,648580472641036335),(880,4722789847626051567654),(881,2974055),(882,1139543212648112304),(883,1139544860841803964),(887,118211594223783),(888,9335137998015416770772),(890,2973999),(892,1562807901146923050),(897,282281160218219465731658104847),(898,1139544311153205436),(901,3088753),(902,24764219486),(903,76473561182725834092019925),(904,1044962121573064870),(906,287236849347309189185243791398),(907,35063092006408789804146735),(908,1035951066040360999),(910,1139544311085990042),(911,9298244509316563935374),(914,1044962122311327951),(916,1139531116543705242),(917,12013904018),(920,2842959),(921,76171477306278366437572808),(923,1121528813870399654),(924,132502963167313),(926,9335092956520846581959),(927,126458200121478),(928,1139544312227045589),(929,123709354016928),(930,136905574211810),(931,1035945575999725770),(932,1288072926284955665),(933,139104597278881),(938,98968060395688),(939,113259361722383),(955,684627416971264024),(970,129207314849999),(971,576512434651914272),(984,132506722099345),(985,139104396075209),(987,80273610948666),(989,927821796849270862),(991,963869287847886934),(993,981864992377716826),(995,113260167282715),(997,76171477324297712480788658),(999,131951865233435),(1001,13651113095329869389883),(1003,38690238422652149052342320),(1005,120960977158219),(1007,1135006073687965820),(1008,1085496717980573866),(1010,12322934001327489499150),(1013,1089970077414260850),(1014,98967590600762),(1015,9298276039463032791218),(1016,9298244509318241452204),(1019,1094503917571063974),(1020,1094503917638443174),(1096,1008885488952279089),(1097,127008760971335),(1098,1736913),(1099,113813011112078),(1100,1360113478899417105),(1102,1400645875545718798),(1103,2941231),(1104,3449209),(1105,123151745507355),(1106,1117015867118985368),(1107,1094503917638443206),(1108,1085495068646342832),(1109,1693419988130340967),(1110,126458467762203),(1112,27717009502),(1113,224308023312483),(1114,11275657359),(1116,8634062630277010899082),(1117,576514084926259232),(1118,12416606354),(1119,3481959),(1120,38689869460746878073749542),(1121,9298248997517256466510),(1122,1058466873409683663),(1123,9150666051479267770566),(1124,116562125701262),(1125,1085495067773821104),(1126,116562259992721),(1127,3547423),(1128,1950110317845626894),(1129,1360143715536330794),(1130,1139547611231781052),(1131,28723642462),(1132,2482463),(1133,9335151511563211866284),(1134,139104060244156),(1135,851274898848587915),(1136,932355637073027214),(1137,27505239328232134907527182),(1138,133605830893749),(1139,11142315338119512449038),(1140,1013423728900579470),(1141,111225898316026438285582384),(1143,1364642366287462414),(1144,157236672536590),(1145,1693419988130209817),(1146,1139543212648366288),(1147,9335043381186522202252),(1148,136905372803284),(1149,1013430877135569050),(1150,1139547611231568050),(1151,103914385932346),(1155,3514721),(1156,3481935),(1157,232756908816962640674497576974),(1158,544999334170386526),(1159,3383643),(1160,38689205310399632243949594),(1161,1085494518957547689),(1162,3416379),(1163,2580767),(1164,707150362641645626),(1165,9298244509318174744777),(1166,1008886590141939808),(1167,9298212923638247186507),(1168,1040449725382910154),(1169,28186771550),(1170,1843353),(1171,139103322218696),(1172,1139534415481012378),(1173,3481903),(1174,3383607),(1175,103365435777184),(1176,1414228693312036890),(1177,23018799154),(1178,19260702758),(1179,2810143),(1180,47833453690894),(1181,2547999),(1182,117658147283078),(1183,28455207006),(1184,4722789847626051534862),(1185,576514083986341914),(1186,3416445),(1187,14315123807345938333762),(1188,270248416591003674),(1189,1139547611231699122),(1190,1094504467595583658),(1191,1139543211977187537),(1192,3416411),(1193,2842967),(1194,4464337263413011095566),(1195,9298172437973059895374),(1196,2744607),(1199,136355549806721),(1200,14631485535),(1201,990912328639307915),(1202,13208413754460270542886),(1203,1139543212648267957),(1204,1121528814205984944),(1205,132506990543021),(1206,1896078671618916402),(1207,1117019166458519654),(1208,3468204084480583139342),(1209,132505111175335),(1211,126454307012635),(1212,70375052673038),(1213,16174882992),(1214,1139544862318485692),(1215,129206173802669),(1217,1139547061408858332),(1218,1040445877024596103),(1219,94905289007684416478355482),(1220,136351858401432),(1221,3449203),(1222,3039547),(1223,132506722107561),(1224,132502963200105),(1225,104576031423286146071388186),(1226,1035947767102824487),(1227,132505379938449),(1228,113812742193233),(1229,1364647315700596783),(1230,2066260542078180442126),(1231,1400645325454360590),(1232,2028404386283890317982686632820742),(1234,13872528070710057934904),(1235,3416435),(1236,11142315338119445266446),(1237,1008889887535661113),(1238,1630414672786972770),(1239,2941243),(1241,13651153631026661179442),(1242,13355929156955920621615),(1243,136347495784491),(1244,133606435250377),(1245,132505379938511),(1246,1414193508872699930),(1248,157236270161952),(1249,1612345298024710191),(1251,1058466322848465038),(1252,129207784038539),(1254,1139543212648317098),(1255,1666466560019808306),(1256,1044962122311016615),(1259,139102985822269),(1260,132506789404884),(1261,1139544862318485724),(1262,11326751249810657181730),(1263,1666395090623021115),(1264,139103053766856),(1265,1094507216374669543),(1266,136355885498548),(1267,1085491219280551951),(1268,1121528813937164464),(1269,9298280541963685331113),(1270,3481963),(1271,2974011),(1272,1288081172420837401),(1273,139104060407989),(1274,1414193508939948058),(1275,13355929156954310008879),(1276,3416427),(1277,1008905284121591904),(1279,6235720152578331345032),(1280,1558296054712582203),(1282,9334899240155895947312),(1283,1085497268072218825),(1284,1044962122311188519),(1285,1013430323420307610),(1286,132506722107441),(1287,8301989711201145553064),(1288,1139531665427103925),(1289,8855504629451973951669),(1290,16980254908),(1291,1013431426891784399),(1292,1058466323049865370),(1294,14020088508102268911676),(1296,20805115960),(1297,22951944274),(1298,1040445877025054862),(1299,15101255880),(1300,188024206614615),(1301,1094495120404332698),(1302,10588913034053053702173),(1303,3449191),(1304,1040449725315760270),(1305,12765709907790410670109),(1306,1810632),(1307,1810641),(1308,968388282987135177),(1309,1288079527045734425),(1310,157236001505294),(1311,1843415),(1312,563016481593081912),(1313,252227970566275110),(1315,2040033),(1316,1736903),(1317,123709890977992),(1318,21139750962),(1321,132506252378321),(1322,123709823721632),(1323,16980476117),(1324,120960977641674),(1325,128657693171867),(1326,391858249235832846),(1327,414381198463688718),(1328,132506990739601),(1330,1135030261869674529),(1332,1094498968963555482),(1333,1058466322915647686),(1334,1139544861244612796),(1335,9298276039463032750258),(1336,118211594018951),(1337,2028466291749516060052333485178886),(1338,157236001505306),(1339,2842911),(1340,576527280542302264),(1341,120406858768467),(1342,576514084926357536),(1343,73450914556265487358607560),(1344,13208386729564038815782),(1345,132506990731433),(1346,127007620407462),(1347,1099011915513651410),(1348,1292566082363932698),(1349,139104597278893),(1350,1053963273782313166),(1351,423369154654109710),(1352,8929215044004330766538),(1353,132506990739625),(1354,1085485721589465289),(1355,1121528813870252208),(1356,133605831123122),(1357,1058466322848104590),(1359,1139544861915447469),(1360,9150666051479267508390),(1361,1135039612953886928),(1362,16174973104),(1363,8634116677871190278351),(1364,1288081174434152477),(1365,702645114417455128),(1366,1040449725517127830),(1367,1053962173532463302),(1368,8560329696078256980112),(1369,123709018407072),(1370,19260702770),(1371,132506990543049),(1372,1058466873409249419),(1373,9298276032309361516649),(1374,17115838912022541379696567684838801414),(1375,9150675058121249792105),(1376,12618662940687090761824),(1378,576512435457318944),(1379,27918336094),(1380,968389382498762887),(1381,13355924648408021327914),(1382,1288081175776452634),(1383,4722929496601989464156),(1384,76473708765689468830515373),(1385,2515308503280075497729613917339700),(1387,4722789853673566847002),(1389,124806650757288),(1390,70375052869682),(1391,576527279065546777),(1392,1013398437247467658),(1393,16980517099),(1394,1810631),(1395,71032878391039350506381512),(1396,9298280542513239851177),(1397,170432020308024),(1398,810742502202212376),(1399,1053941280395296874),(1400,810742502403670154),(1401,927840490828922958),(1402,1035941169227751463),(1404,85768014348315),(1405,1139543212446679216),(1406,1414180314733232170),(1407,1053928081825685531),(1408,129758143275051),(1409,139104933028040),(1410,38884340828268089574263395282218909710),(1411,9298276039463033012434),(1412,12685041810),(1413,1139544862251368668),(1414,119857236893723),(1415,1085491220020101280),(1416,86446239585475346231984142),(1417,16617114724944771795730637837180223498),(1419,8265123242997524987979),(1420,123154966257689),(1421,1630414672786972714),(1422,13356465095208189386826),(1424,1013430876397346961),(1425,123709823778973),(1426,13355712599),(1427,1630433370859986986),(1428,70375052673050),(1429,1085491220020125856),(1430,1085495067438088337),(1431,1094495120403939478),(1432,1094502817254269082),(1433,233104854622302),(1434,1288081174434127897),(1435,170428262039571),(1436,14905496164052754554914),(1437,1008919572671488015),(1438,5111721883152100232447106416328852),(1439,15828396409512552743008),(1440,109412398870107956040917039),(1441,1117027412125221016),(1442,9150688574974157258904),(1443,9298244509318174605513),(1444,100949106390486919353589774),(1446,86441664500191848225308689),(1448,127008761348262),(1449,931039717589282765553613455432),(1450,13208413754460270772271),(1452,114363101437967),(1453,127558852821160),(1454,1914089222441812010),(1455,986402681496150155),(1456,123709823385681),(1457,986399382491603098),(1459,1121530463808970936),(1460,4612194984015730294826),(1461,72846304049984285953097870),(1462,1085497267669303441),(1463,139103053725791),(1464,132506990542953),(1465,8966135553199758000274),(1466,123709756252314),(1467,931043344366755122988932989012),(1468,139104060407965),(1469,1013427569674379291),(1470,3468258134273449738254),(1471,117661100073106),(1472,9335137998564434337968),(1475,1085494518957662409),(1476,1139534415548350624),(1477,1013430873176088721),(1478,1139547611231649980),(1482,132505043869801),(1483,13356510121307851415599),(1485,139103053611165),(1491,13466573562360965169186),(1498,132506990485680),(1501,132506722107537),(1504,1094504467595583690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209567 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a920cec17b028d 0xa9c5be41a587ce 0x13dc41f81d316f6 0x5342f685f71082) (w 0x8220a6c23d1086 0x195432d820f0a5e 0xa9e3de883b102a 0x1d7c0908b6f0769)) (q (w 0xa9c2f78a430436 0x13dc42085f70b0a 0x16042dc42a79086 0x17bc277c96114da) (w 0x13b6276872f0a5f 0x1e043af88cf029d 0x13bc49283b50e5e 0x68408b812116de))) (q (q (w 0xa54151884309da 0xac208bc23d029a 0x83c4f882370d06 0x19ac49586310cb6) (w 0x20543c082750cd2 0x53e49285c70f7a 0x56c4d0833b0959 0x11943ce88370552)) (q (w 0x20ec40a844b08e6 0x13cc4c7433b8f7a 0x167452982e50f7e 0x17a42f385390b36) (w 0x67c0cd883d0676 0x24943c0814f0342 0x45c2f685f71082 0xa5414982a7107e)))) (q (q (q (w 0x8c4422814d0546 0x8f4421823b0466 0x14c3f387ff0766 0xa6a08bc845020a) (w 0x684275414d949a 0x15942d68b7b0ba2 0x20fc27b88410bee 0xecc0a681c903a6)) (q (w 0x19b4393852e829b 0x5341518273125a 0x74c5bd860e829b 0x17dc42084f7107e) (w 0x1f9c3ff83b3029a 0x45c422810500a6 0x1c40b08954829b 0x24941da87810ebe))) (q (q (w 0x1342090c12116de 0x29344fa414f896a 0x273a149c84316f6 0x14cc4e685e5094a) (w 0xa840e481d3107e 0x9ca153c915134e 0xa4c15182a70cca 0x48456e85f71082)) (q (w 0x486421884516f6 0x1f9a149c3910ac1 0xecc42241218242 0x1ffc08b814d0242) (w 0x23ea029c10500a6 0x291c082411788e6 0x2364105405380a6 0x11440898336820b))))) (q (q (q (q (w 0x272402e81888243 0x24c4090414d8a42 0x23e42b041218226 0xa6a19bc997054f) (w 0x2e9c298433b83a6 0x12b61a985308767 0xe6e279839b0ac1 0x2c82275c32d06dd)) (q (w 0x140417244ed88ce 0x13de19a89f689df 0x2e2a290cb590a25 0x3d404f417782ee) (w 0x14be330824281eb 0x2cb22c2c2e709a9 0x2364107458789ea 0x2bc29745ad82aa))) (q (q (w 0xbb44e1452f8302 0x7fc0fc89688b6f 0x17b603887508ba3 0x1082307c5f310bd) (w 0x18462e283e7064e 0xe5427f822b0ac1 0x190e03f81548c7b 0x1542325c00b15e1)) (q (w 0x6844a045518e1a 0x221c29988808cb7 0x1ea408188508cc3 0x19fe51686448ce3) (w 0x1a4e25e84b90b69 0x272356c0690289 0x3400746b1806e 0x97c3aa400f800e)))) (q (q (q (w 0x1ab615f86ac8e0f 0x1c3623580d50281 0xaf606982bd0285 0x1c4e08d81190f75) (w 0x161a391c9b71101 0x267c13b422b8456 0x1afe11e86be8b0f 0x3f2397cb1710b9)) (q (w 0x68428c473b806e 0x1c006868e8a33 0x34346468f8016 0x15c2346c00b000e) (w 0x1fc23a6c23d075a 0x17123afc55d03fe 0x2af41fb47818b32 0x263415043f587ea))) (q (q (w 0x74c57e479d8ae2 0x74c37c8a008f77 0x192e0f8864a8df3 0x2a023dec15f0f31) (w 0xae456847bf8342 0x21f40c388808fcf 0x88c56d47e99106 0xae415a8ada8fff)) (q (w 0x57c0b28750902b 0x65415a88da9047 0x20e63aa8b72906f 0x223c3d6863910a9) (w 0x261a31cc80f1102 0x203c44787ad0202 0x21160b28758907b 0x226e2fd85f51111)))))) (q (q (q (q (q (w 0x22be40581d310f9 0x8be0c98195045d 0x143a45bc07f0ff9 0x1b6c405450f83a6) (w 0x23b60af8aa88db7 0x1d42480c15d0f41 0x1f3c10d87590202 0x24160cc84d49207)) (q (w 0x20e60068adb1071 0x3400580070f85 0x58c0af87728f87 0x24c62998a82925b) (w 0x250642a8113101d 0x7de1b081f71781 0x1d3a4adc0710eb1 0xb424aec16502c6))) (q (q (w 0x1faa4b0c16f0442 0xd0c32e49698566 0xadc15987c292eb 0x261e3aa894a9303) (w 0x26363cb87c71651 0x77a3f3c1950fcd 0x102c281498f8a66 0x258615b89608a07)) (q (w 0x267e408811310ad 0x1c43b081130eb1 0x237a4d1c15502a2 0x20f444048df856e) (w 0x13362668560907b 0x26c64448a411109 0x220a4dbc3010741 0x221a4dfc81103a6)))) (q (q (q (w 0x1c0c249b19362 0x44c41241858016 0x5540a8807f116e 0xb601688da9387) (w 0xbd24e2c2b9153d 0xc0446449cb89b6 0x14dc2d489c4939f 0x5bc0a145a98572)) (q (w 0x275627a87f093a7 0xb424fbc1910452 0x200246fc16b11be 0x27f63cc81038206) (w 0x1e7a2a8c4db0aa1 0x82a501caa91382 0x1d441948ef91de 0x71c01e4a1b8ede))) (q (q (w 0x287e100806c807b 0x2d22516c17d1671 0x1214476448d891a 0x1f9e0c387e6890b) (w 0x2ba22d4c1950b51 0x17cc29548ed8326 0x23ae2fb88ea8a57 0x2b42387c46f0e1d)) (q (w 0x60422b4a43832a 0xece25d83b288af 0x1e5a4d0c1811341 0x121c1fa44918922) (w 0x48623f812087eb 0x1c3a23fc4891325 0x122c5a644898b36 0x10b6243842c8917))))) (q (q (q (q (w 0xcda243c5f30fad 0x17d40904225844a 0xcde1c083628243 0x15e21c0c9e11421) (w 0x2794536470f8bba 0x22bc10d87688f2f 0x1d0c21147d783a6 0x284608487ae9327)) (q (w 0x291617a8a411575 0x29363b081610f05 0x19123a8c1610ea1 0x215c3d7807102ba) (w 0x56c3d746458ee2 0x29460ad87a8949f 0x27ea531c8950945 0xacc1684a678566))) (q (q (w 0x2aac0ad8750953b 0x6fe0df89928ea3 0x22aa54fc4650945 0x2afa385c8eb0e16) (w 0x1d8a475c2f5148a 0x26c2411c8231202 0x29443c648eb91d6 0x26c6448885e9203)) (q (w 0xbca522c15b0f41 0xf1421f46998d32 0xab4080829c9557 0x1e3c0ad87aa9577) (w 0x2afe49385e8957b 0xb42561c2310f75 0xdfc2464ad1844e 0x29409a80a095ab)))) (q (q (q (w 0x2b6608d8b62826b 0x2ba63fe8ac51049 0x2bc6068816901f9 0x4fa57bc3bd0af5) (w 0x11b4221416982d2 0x27340f98a4295fb 0xc442634a43931e 0x27340f9898e962b)) (q (w 0x2c7e2f08b8083e7 0x27922c5c25f0b15 0x26ec1b6426b84d6 0x17c02b85fe9643) (w 0x314063857e9673 0x2d261ca8b5e818f 0x271c32e83050965 0x2c8a5a5c0030686))) (q (q (w 0x28fc0594b2388ce 0x2bde2cd8af68167 0x14a5a6c05b06e5 0xe2a059c0b3091e) (w 0x19b4139448f8776 0x12241c54b4f8dfa 0x5ec3ab438b8722 0xc7c16588ca96af)) (q (w 0x2d6601284d49197 0x2a32510c66d1441 0x3340184b5f877e 0x27aa018c0eb01da) (w 0xdf427884d10372 0xdf6141878c819b 0x3625b2ca4b16bd 0x17c444440d9817a))))))) (q (q (q (q (q (q (w 0x11fc42b4b6f8bee 0x215a5b9c883106a 0xa0c3c54a119422 0x17c42f9888696f7) (w 0x25e403987609703 0x2cc57480b3158a 0x2cc089843295d3 0x1f0c0e988e29707)) (q (w 0x238e114821115de 0x25764ae8b190f09 0x2cc08482ad0129 0x29dc23f42ad866a) (w 0x684328820e970b 0x2cc53e46518166 0x209c2c4877e9717 0x245409045898166))) (q (q (w 0x184c56185788243 0x11fc37c86c7094a 0x223a37cc113066a 0xf9c23b4ac396de) (w 0x149427b4477947e 0x120c0b1878c96df 0x22c25c7c0b314fa 0x29f442448b18166)) (q (w 0x2c5c5004b918166 0x24d40a84b1790ba 0x1be44134b938166 0x1fa25ccc85d1092) (w 0x21542fc88330df2 0xa8237ccb990bf2 0x17dc4174b99922e 0x17dc43e4b9d9066)))) (q (q (q (w 0x17dc4284b9f9102 0x17e44194ba190aa 0x17e43484ba3904e 0x8a41118ba593f6) (w 0x1c8c2fc885c974f 0x2ea6059802103a6 0x2eae42a85f91091 0x21d25d6c2230ac5)) (q (w 0x1dba5d7c8790bee 0x2b321c1c5f70706 0xa72566c0b30226 0x10144934bb18226) (w 0x11dc1f384791767 0x2c5c53b8acc976f 0x2c5e0598021104e 0x2c5a5d6c5391759))) (q (q (w 0x11dc5db84730896 0x11e61f38478962f 0x1e1442d82831395 0x2edc5cd840d1372) (w 0x218c571895f10be 0x2cc23b8b171766 0x29f45dd895c962f 0x109419388a50896)) (q (w 0x2ede059849307ce 0x176c2ce88e30ac5 0x1e4437c816300fe 0x2eb45db85f91746) (w 0x112c21288a5064e 0x2c5c24983e70b8e 0x2cc23b80210a82 0x2e3c2c44425881a))))) (q (q (q (q (w 0x124c4af88d7120e 0x103421285898166 0x1622212cb170896 0x2c5c2128ae3081a) (w 0x2e42212c4770896 0x215442485f902c6 0x2ecc225840d0f06 0x12c2212c42508ee)) (q (w 0x101c23c45898b9a 0x10942058b9b084a 0x2e04561442588ee 0x1e6c0ad877e88f3) (w 0x22960d087668df3 0x54a471c19113a9 0x20d24eac0b3170a 0x1972561c8270bea))) (q (q (w 0x68443a4b17894a 0x226c3078864970b 0x226e03987588c1f 0x1dea23bcbb308ed) (w 0x103453e8b8f82c6 0x112c059880f0bf2 0xfe421284771006 0x11de078813e884b)) (q (w 0x24d605989350c85 0x261a351c0b30d45 0x230c419498795b6 0x54605981509187) (w 0xfca0aac0b302a9 0x2cc24e43f38166 0x12660598498893b 0x55a0a9c0b302a5)))) (q (q (q (w 0x2cc21a41578166 0x10ce0598432886b 0xfda24bc0b3092d 0x2cc21b43f78166) (w 0xd8e0598362886f 0xd9a1b2c0b306c9 0x2cc4bc43678166 0x25c6059897092f3)) (q (w 0x2aa2520c0b31481 0x2cc56e4a7d8166 0x2b760598ade9553 0x17ba53cc0b314f1) (w 0x2cc49145ef8166 0x2b1e0598ac69247 0x24fa46bc0b311ad 0x2cc56b493f8166))) (q (q (w 0x2b7e0598b2895af 0x22ea010c0b30041 0x2cc1a548bb8166 0x230605988c08697) (w 0x2432120c0b30481 0x2cc4f8490d8166 0x242e059890a93e3 0x2c42567c0b3159d)) (q (w 0x2cc04a4b118166 0x2ca60598b34812b 0x2c12599c0b31665 0x2cc5b44b058166) (w 0x1860598060966b 0xd1a243c0b3090d 0x2cc5be43478166 0x1b8605986e096d3)))))) (q (q (q (q (q (w 0x107232dc0b30cb5 0x2cc468441d8166 0x2a3e0598a8e91a3 0x23ba35fc0b30d7d) (w 0x2cc47548ef8166 0x272e05989ca91d7 0xcda2d6c0b30b59 0x2cc50143378166)) (q (w 0x268e05989a29407 0x263217ac0b305e9 0x2cc4e1498d8166 0x154605985509387) (w 0x190a562c0b31589 0x61c44640b38166 0x190e2fd85f5110a 0x28ec1968a770869))) (q (q (w 0x19e431887489477 0x13fc14680928e93 0xfda049c1870326 0x288a5bec6e90d72) (w 0x6842c349339266 0xa9e11182a69723 0x1ff4404867f0f31 0x2df42db467f9002)) (q (w 0x270457c4b7d85da 0x1cc0aa4af982a2 0x2ee60388154976f 0x2ef619a81d31215) (w 0xd925dfc08106e5 0x25641b24bc380fe 0x2f1e0808152978b 0x1c4082c10502a9)))) (q (q (q (w 0xf4c05886889793 0xf6c055868887a7 0x125c45886cc8157 0x27fc3f543db8bf2) (w 0x1a2615b82b30262 0x131c14281b30dc1 0xcfc17988ab03a6 0xedc16f82dd07aa)) (q (w 0x433786970d56 0x8ec11982370c02 0x21dc0d0827704ea 0x1fc03d88311462) (w 0x1c9c45f8157086a 0xfc431886c50cda 0x235c2f788b1127e 0x1f5440e893d0d46))) (q (q (w 0x1faa000c5fb01fe 0x34c04e8961044e 0x522077c0ef01e2 0x1fac00082b30896) (w 0x8841168227110a 0x237a000c78f01de 0x404e803701e6 0x17c40688530fea)) (q (w 0xfc03380570236 0x63b6878f0006 0x52202fc2870fd5 0x27e077809f146e) (w 0x148c26a870b10ed 0x16041f485a71306 0x222c17e824b04da 0x22143f58287079e))))) (q (q (q (q (w 0x1a24108822d044e 0x1eac096813300d2 0x17e145805e81e3 0x27c03480f105a2) (w 0xa400f802b0d12 0x2fc000868b0046 0x63d5876d0f1e 0x114015c1e91341)) (q (w 0xa7414f84350bb2 0x184c487894502ae 0x1b6436686cf119e 0x214c0898451092e) (w 0xc8c20f83df0886 0x37c0528377079e 0x20744368011003e 0xaa00fc5f50926))) (q (q (w 0x10d42ec80450032 0x25140ab829d053e 0x1b3c4678613121e 0x125c24086d90d9a) (w 0x210c429811308a2 0x30c06e83770886 0x7c01b868b014a 0x1fac44681a90bea)) (q (w 0xa8c15982bb027a 0x207443682d1101a 0x7e034805f00ce 0x2cf41b98a051061) (w 0x92a015c7ab0926 0x11b42d3826d0182 0xf9c172831d0056 0x34c15983cf13a6)))) (q (q (q (w 0x89c04c88850fd6 0x17c00f8211045a 0x1ac200fc7ab00d2 0xadc15987eb044e) (w 0x1eac00f80ef027e 0xae51b8140803f 0x21fc42989ed16dd 0x20c428f84451666)) (q (w 0x16c442853f0fea 0x1a2c4cb808100b2 0xac05b80d501b6 0x1664468023014e) (w 0x16e0ab863111ad 0x30c22188530226 0x164027813d0d16 0x1fac44680370bea))) (q (q (w 0xb4440682b30576 0x16602f802300de 0x89c3f580d302e1 0x258202cc059011e) (w 0x16403482b708ee 0x1db43d58001003e 0x58c0b2815f0f1e 0xddc1ed400182b2)) (q (w 0x112c07b888b014e 0x25840a2813f051e 0x7e1108069056e 0x89c01b8895014d) (w 0x7c06a80d30fd6 0x4fc01b896880b3 0x7c02f805901fa 0x4dc56887ea80b3)))))))) (q (q (q (q (q (q (q (w 0x1faa04fc05f01a6 0x3f401b8097153a 0x7c02f8059013e 0x5940af876d0f56) (w 0x3f200fc00102b2 0x4c409682d1012e 0x3ec51b80a680b3 0x258407c809f8292)) (q (w 0x2de1108069056e 0xacc097873b0fd5 0xe451a40db80be 0x1fac06980fd0292) (w 0x16406d82d1044e 0x1db43d580b700be 0x40ac816502be 0x58c3c74001803e))) (q (q (w 0x2640a440018002 0x8b41ce8146803f 0x135451085ee80b3 0x2de07f815680bf) (w 0x17e4e5805f10ed 0x19b426c82e70d91 0x23ac2f782f50dae 0x36e44588850bee)) (q (w 0x210c06d82bb1429 0x44308a47147e 0xc74193805e81b7 0x17dc14180db1326) (w 0x291c4458059110a 0x44308159147e 0x115c13a405f8f1e 0x17c0b0876c81b7)))) (q (q (q (w 0x83202fcabd0f1e 0x249443040ef88ae 0x2e22000c05f0002 0x1064493405f88e6) (w 0x3ce0e98ad681e3 0x288c1fb801907a5 0x3e653a810f02aa 0x4b6191831d14d5)) (q (w 0x222a097c21b1131 0xd8a099c5f90c86 0x1b9455f413f8e62 0x13bc37841718a66) (w 0x98613085e683d3 0xb760398bc5176d 0xdc40508055143d 0xbce39e8aae85bf))) (q (q (w 0x1c5217ec9371445 0x102219fc1a1047a 0x8f449943b788ca 0x288c19783628813) (w 0xbbc17486b51212 0x55416e862d0c5e 0x25641b1407380e6 0x1066253833e865f)) (q (w 0xb7220fc2e71411 0x8f4547447785da 0x14fe03881528903 0x32e21c8a5b0195) (w 0x10e65018af91001 0x20d22d3c53311b9 0x1ae41f946438be6 0x5fc0c185148d13))))) (q (q (q (q (w 0x1aae03f81568d17 0x10dc0ab835f07e5 0x1ac61ca855e86bf 0x1582364c4510931) (w 0xa243c046cf89ea 0x1c2e4f6893e8de3 0x1926466864906e5 0x298a0bbc0f102ed)) (q (w 0x1c561da817b16be 0x1cc60ca85a311b5 0x249c23784f31151 0x1e0635288d68e7b) (w 0x10ae269842b06e5 0x24fa269c32d06c5 0x1f5c36d47eb9256 0xdb236dc20d041e))) (q (q (w 0xe5c52547f5946e 0x237e57283729133 0x128a475c07f0fe5 0x20bc487c37315ca) (w 0x1fca475c06f11d6 0x23ac0bd876b00e2 0x291c23c48eb86ee 0x24de25184731267)) (q (w 0x1194525841708f1 0x101c5d9847892b3 0x1e3451d836c92d3 0x11e44938925063a) (w 0x21443388841148e 0x112c4ac89690f52 0x10d24acc4a3126e 0x112c23288510ce2)))) (q (q (q (w 0xd6c31589510946 0x20bc528893902aa 0x11e41bb88eb12b2 0x11e21adc377126e) (w 0xd6c3c684a301e2 0x128a078ca4706ee 0x3c4420435b92d2 0x3c642f837706b6)) (q (w 0x414311808d01d9 0x2e4c53e84570c5a 0x202c3e7828312aa 0x1ea4435881b0fe6) (w 0xd6e1518b68811b 0x47621f811d0885 0x564475808d110d 0x1e340bd876b02e6))) (q (q (w 0x23642f80f102f2 0x1452078c3530765 0x28043cc46718e16 0x44c405470b8f3e) (w 0x178429e47f390a2 0x167c2f745e183fe 0x23ae11e8ad69083 0x1d3e3a782830edd)) (q (w 0x2ca449bc9171575 0x245c0ab4939847a 0x28c0ba803c922f 0x8b4051cb2d0142) (w 0xdcc181837100aa 0x100c01e80a480ab 0x80403682e502de 0x8b42b086b10146)))))) (q (q (q (q (q (w 0x1541b982f90606 0x25941fc888a807b 0x6841738923145e 0x21dc010803d110a) (w 0x218202ac3730602 0x17dc2fd888b080e 0xf601e888500aa 0x84038821b0cb5)) (q (w 0x101c43085fb00ab 0xc0443b803d0eda 0x17dc02a40a386e6 0x1db443b80a31116) (w 0x1561b9803d0602 0x28e4218b2506e5 0x45c5405580aa 0x44c54d88528607))) (q (q (w 0x12cc521440381fe 0x21de0008490880f 0xaec4acc17300bd 0x148c19c851292d3) (w 0x66c0cf85e91342 0xa8410782a30552 0x24544fc892b053e 0x4040a9862b0c5e)) (q (w 0x21b440e89690f56 0x21840e9807f0002 0x260e01088770266 0x17c44ffca471115) (w 0x4044ea88529407 0x260c3d5844b08ca 0x2184501888d12d2 0x1fc00088770266)))) (q (q (q (w 0x1ecc49348778042 0x17dc20b888a9307 0x27564938983110a 0x27fe44285f713fd) (w 0x27544ff81870c8d 0x4040a9863111ae 0x1fc00089690f56 0x191e43b887f0042)) (q (w 0x191c43081330921 0x1242323c0210002 0x223401080010bea 0x280c24848778c8e) (w 0x191c446887710c2 0x214a323c0210002 0x21de07f81131416 0x5424eac9250f1d))) (q (q (w 0x275243bc00110ee 0x17bc467880d1652 0x1eac0b9887693ab 0x20342f788cf13aa) (w 0x157c5cb887e90ef 0x65c477821102e2 0x18144d0863500ee 0x115c14f82a30552)) (q (w 0x8cc0d0819b033e 0x222c141827304ea 0x21b440e81870722 0x40401080010faa) (w 0x183431589f9122a 0x24943c78b290c5a 0x25a43d586471062 0x21dc501888d13fe))))) (q (q (q (q (w 0xe1407c42a9901a 0xfe445d8b8b1086 0x43ea886d103a 0x235c35c85ef119e) (w 0x11c417240f9861e 0x3e424287ab0576 0x3e609985ef119e 0x1212181c44b0605)) (q (w 0x284a187c5ef119e 0x17a402a89e50646 0xc3c3d582bb0bce 0x4cc442830301f2) (w 0x191c41882a910c2 0x156037888d101a 0x54c07f826b0285 0x23cc3c7816b00aa))) (q (q (w 0x1eac15d85e70b02 0xc0c07c888b061e 0x1c9c4068001111a 0x22142f788cf1162) (w 0x15615488610266 0x4cc07cc00112f1 0x74c2928b1a84d7 0x100c429887f0312)) (q (w 0x1bc56f80ff0226 0x2b1c4fc805504d6 0x20c40108001110a 0x2184099880d0c8e) (w 0xf405140018552 0x1bc038876d072a 0x203432388310042 0x415488610266)))) (q (q (q (w 0xf617d86b28003 0x2184099800101f1 0x13c03640018552 0x53202ac0a5014e) (w 0x1fc3f2406d8686 0x41c0e088f48147 0x41e2368b7881f3 0x23ba099c343112d)) (q (w 0xca451a414d80e2 0x26c00f426b81fa 0x17142d08a48803f 0xaa64668a248137) (w 0x25c2181c07f06cd 0x5d4053430f80e2 0x216c0b187888807 0x2e2c53d8a22890b))) (q (q (w 0xd3a323c9230d6a 0x2f243b3434f88ca 0x1db648484d28d67 0x1d8c448895d061d) (w 0x2ea42fc88028f1f 0x61c56147ab8e46 0x294c21047d59746 0x2d9c54b83e912f6)) (q (w 0x20760018b38901b 0x29f2418c5950059 0xe4c5594843926e 0x17dc348485382f6) (w 0x190c41748618d1a 0x1a442f887de8c87 0x1d8c2fc876e8d23 0x536080814c90ef))))))) (q (q (q (q (q (q (w 0x2a7c251821d124d 0x17c4419421d8722 0x13be27788a890ff 0x168617185a10dcd) (w 0x15ea373c3e914c5 0x99a442c59b077e 0xa2c168488b977e 0x16542bb488d844e)) (q (w 0x22360ba888c9123 0x2a32364c5f50d91 0x115415648f592c6 0x11560b08476855b) (w 0x222a154c2e30551 0x17dc2a844778006 0xf4e16b83d28aa3 0x272a018c1670061))) (q (q (w 0xa1c003488b8bee 0x9c4e749378516 0x225c17240278daa 0x144c37a820e912f) (w 0x2361c1808c92c7 0x17dc3d68101101d 0x17dc3b543838f9e 0x2b8c54649cb8ede)) (q (w 0x22024e7cb0f07be 0x223c3d688551466 0x21542f8885693ab 0x1dc42f8876e93ff) (w 0x13a615a84e89407 0x281640785f11021 0x1eb209fc13f0869 0x27fc0848a110be2)))) (q (q (q (w 0x1eb42fb87a89413 0x40e58681029423 0x284e40585f7101d 0x245e08989171761) (w 0x1e12510c425081d 0x1d52512c92d148a 0x29dc0a94a338b16 0x2b7443144338866)) (q (w 0x267c5b94a3b8f0a 0x47c02881489487 0x5ac0a140518246 0xa0c53c411f8546) (w 0x209408987fc948b 0x2c345448b109493 0x2c444fe815294a3 0x48e02b812282a7))) (q (q (w 0x1cba48fc91f10ad 0x183c3ea891f0bea 0x247e127852e8e5f 0x15844cb831b073d) (w 0x16be1f485ae8637 0x1ff22b9c57306c5 0x1f92412c825158a 0x1fc41747818f02)) (q (w 0x146028814294c7 0x131a53bc34515b1 0xe8c5114a7b85ce 0x2ace0d08020953b) (w 0x2a5255dc37f1015 0xbe617c89bb169a 0xfca54ac28705a1 0x2af61d6834b12a6))))) (q (q (q (q (w 0x27f255fc33506c5 0x5743d349fd961a 0xec02a4ad18ed2 0x14e45034055844e) (w 0x2b660e9841c95af 0x1f4a572c2290d9d 0x269c48a89f513ae 0x14cc3a081e88fa7)) (q (w 0x1d0610d888683d3 0xa8421b850d0e99 0x18ac48a8951134e 0x1e7c4fe8439075a) (w 0x10de3cc823d0f4e 0xd2a130c26504c1 0x14361d68a2912a6 0x1dca185c0050615))) (q (q (w 0x6b426247738506 0x12bc06341b5836a 0x11d623a870492a7 0x1bba382caa70849) (w 0x16742f38705078a 0x2b5c26a897315b6 0x2b8c17f84f3170e 0x1ffa17fca1505ca)) (q (w 0x74c46946ef93ee 0x1e5409682e48fff 0x25ce18b80aa825b 0x29c24ebc6a506cd) (w 0x291c3084ad7878a 0xb92571c595079e 0x23124dcc5671372 0xefc3318af980fa)))) (q (q (q (w 0x20ea588c2e31536 0x12dc425886d0ad6 0x1c43b5456b897a 0x235c45d8b3e9077) (w 0x2c6e35c8a2290db 0x1fa62fc85f50fd1 0x2c9626881c51541 0xcae19581c70a0d)) (q (w 0x74c47388d30e05 0x8dc32881968e07 0x864302818f0c6a 0x74c5a08703042a) (w 0x10261d684088e07 0x2d424e7c21d139d 0x27442684b2d8332 0x1354260870493a3))) (q (q (w 0xda2260c55503f6 0x1b0436a88b50052 0xacc15b800c8053 0x1b06141893486d3) (w 0xc601883d701d5 0xf5e4f882831569 0x532382c15d0a7d 0x2f1c317892b01de)) (q (w 0x22d6036897481df 0x14821dcc3d50771 0x148649f897913da 0xdca4bac28304e9) (w 0x1b942d344cd899a 0xd7e1d7835e8b4f 0x1cde1c887371325 0x18ec11c83ab0ae1)))))) (q (q (q (q (q (w 0xecc37f87010bfa 0x7b40d985470a62 0x1b8418980450032 0x17bc32a8a81041e) (w 0x2b1c4d3893f117e 0x116253867106a6 0x6ce1f683e10af5 0x2e0a11cc23d0001)) (q (w 0x148c27b43138896 0x1b0c15189ed0bca 0x74c19a847f012a 0x11342278946812b) (w 0x113c1bc849686a7 0xeae23688f686f3 0xd1a298c1d3068d 0x1e2c1a480630392))) (q (q (w 0x1dd43be87870a62 0x12944b6892280c7 0x14c43c580631392 0x8f41d587930bea) (w 0x2cbc34f80010746 0x24033811b01c2 0x1e1c3be87750006 0x1e42031c77b0ef2)) (q (w 0x29c41d189b307f2 0x21c1e38a1881c3 0x1e42043c0e10eee 0xeec4d982e50816) (w 0x1dec11e87930746 0x1f945dd878c81c3 0x11ac44a83270693 0x1124221832d00fa)))) (q (q (q (w 0x1dfc3bc807f01c2 0x1a9403180871536 0x8f4491898b11ae 0x1e4c2fa877b0002) (w 0x1dfc03f805a810f 0x3863bc8a711696 0xe8c21e8b170ae1 0x3fc08c877701c2)) (q (w 0x8f4491898b010e 0x17d4031877b0002 0xa6432840878f26 0x1dfc03f827700b6) (w 0x68426482e7138e 0x130c25284af0f12 0x19b43bd800515ae 0x38649f88bf0bde))) (q (q (w 0x1dfc191807f0691 0x2cc450c807d065a 0x1ddc08c86371456 0x17d446b86a501c2) (w 0x1de404383c50f26 0x1f4555408780c6 0x12c428a839b065a 0x8f400083fb094a)) (q (w 0x24fc29889ed0462 0x1c0a070c1d3045a 0x27b411e82330476 0x17bc49f85310caa) (w 0x145c5bc80868693 0xf1e31b84c30962 0x1e2c21ec3490f19 0x1e4c0438aa30bea))))) (q (q (q (q (w 0x1f42368323064e 0x1e1c3be8775078e 0x1e2a1e3c77b0ef2 0x1e4c04385f50a62) (w 0x1de43c3877d0eea 0x17ec3c0463b8ef6 0x27343bf878d00fe 0x160438b878b0686)) (q (w 0x17a42f3852303c2 0x8f431d846d0576 0xcb41e380010966 0x7863bc87890ef6) (w 0x1e2c0e984a70f39 0x4259823d0cba 0x111455583a301fe 0x1e243bd8779087e))) (q (q (w 0x1a7e1fd8000878f 0x18ec2588231047a 0x7841e3846d010e 0x10f20f0c0630ef6) (w 0x21c2fa878b01c2 0x1e1c3be87750f26 0x2043c77b0ef2 0x111455580ff11d6)) (q (w 0x24fc4f68513065a 0x1e440c3878c81c3 0x3821e3c5f90bf6 0x28c3bf40e183a6) (w 0x129432e88b5065a 0x248c352898b0ada 0x411e877911ae 0x1e2c299878d1372)))) (q (q (q (w 0x148c2c083c701c2 0x11b415d85e90bce 0x257403181e1010e 0x1e143bc877b144a) (w 0xf1c3c9406382b2 0x95430240878bea 0x38609080008147 0x842fd87190f1d)) (q (w 0x20ec5c285868243 0x1e12090c0210242 0x5944314087810e 0xa2413641e18ede) (w 0x21442fd8848878f 0x18ee5e48762887b 0xbca32ec5f90939 0x4044ad42f388ca))) (q (q (w 0x25e42f68adf12f2 0x22bc2fd84e28bdb 0x138e01087ab030e 0x2c3c16581791689) (w 0x179c5c6859b173e 0xa743e982a30002 0x1b0e48a80530226 0xac40928a9d0239)) (q (w 0x186430386810152 0x1ad42e38255031e 0x2a6434817f0c5a 0x40447d81730f4d) (w 0x213c054829d01fe 0x18ac48a80530d86 0x74c43481cb1342 0x2a6271802103a2))))))))) (q (q (q (q (q (q (q (q (w 0xa0c08ec9250f15 0x1b0c52387228d87 0x55c316860d04ea 0x1ec27181d30532) (w 0x213a361c021033e 0x44c0ac87a7022e 0x55c0aa80ff0202 0x18343618276822f)) (q (w 0x1ec0cf81170c5a 0x1b0e271802103a6 0x138c40c84650151 0xd2a054c02103a6) (w 0xebc05a82b10256 0x63c30c86070d02 0x213c089829d04aa 0x171c4d082730152))) (q (q (w 0x21a40e881cb02fe 0xfc401081d31032 0x18343158951122a 0x9fc08e40a98c5a) (w 0x1834054819b04ea 0x138c01081d30c5a 0x10c410e8b9e8153 0x20b43b4839302f6)) (q (w 0xf5a05ac07f00e2 0x36e080828301b6 0x40298bb31719 0x26fc2c984e30152) (w 0xa8c4d381a10b62 0x55c3158915053a 0x66c30281b1040e 0x115c0cf817f0396)))) (q (q (q (w 0x840e9881910d2 0x1866523885c8697 0x840e9834b0bea 0x1a062fd87e88697) (w 0x44c1eb46198c32 0x1a0442e81730f4e 0x2bac49d81168dff 0x1c0e340885d016a)) (q (w 0x14a3bacbb31655 0x217437f87750812 0x1bfe11e82830d02 0x273a381c2830e05) (w 0x183406d477788ca 0x5cc3d38b290c5a 0x1a0442e881910d2 0x1b0c054815681b7))) (q (q (w 0x1a0442e80b50226 0x1dd43bb884f00a6 0x474340885d01b6 0x186439185f1137e) (w 0x21f4340885d1012 0x36e13d834a8153 0x2d40778971151e 0x1e2c3d387690fae)) (q (w 0x5640bc817302f6 0x220c404881910d2 0x2a42a08b9f0be6 0xe62077c68110ba) (w 0x115c00086db0912 0x202440c8869047a 0x15045cf80ef0862 0x217405485f31106))))) (q (q (q (q (w 0x36c13940ef8d02 0x183449580ef04ee 0x2d408b862d0c5e 0x2e7c2f988831012) (w 0x1a0442e80a90a82 0x15045cf841b0f16 0x2a6340885d0152 0x138c40185f5137d)) (q (w 0x281205ac0a903a6 0x2a40e980b5148e 0x19fc0ad879881b7 0x3be225846508e6) (w 0x1ca08bca470169 0xddc1ce875902c2 0x14c40080ef0946 0x1dd43bb88b70ffa))) (q (q (w 0x36c08b8a13043a 0x201405a89250ef6 0x1ce05481d302fe 0x20d206dc4251655) (w 0x17cc3b540ef90fe 0x8d40e641178ee2 0x9cc0cd819f047e 0x17d43ef411d84ea)) (q (w 0x291c509434b93f6 0x10c605481d3016a 0x14e42cd84ef0fd9 0x1cf427485e90bce) (w 0x440382cb058e 0x183413a811d0342 0x1c414181550c5a 0x1dec3ac8723140a)))) (q (q (q (w 0x2d40bc817b148e 0x2a40e988050ff6 0x1ce218807302b2 0x2a642d85f510f5) (w 0x2d63c985f10f21 0x1d8a08ec03302f2 0x2172218c7710bea 0x227c3df44e38d02)) (q (w 0x13642e245f391a6 0x183413b46198be6 0x2a446981a10c9e 0xd2c144825f16ce) (w 0x8a410882310066 0x7845e446818446 0x7860c380730ede 0x12d4135824516fd))) (q (q (w 0x18ec26884d512ba 0xb2c51985e50aaa 0x66412e825f04b2 0x8c433381a112de) (w 0x61c5d281e10bf2 0x1cc34082290446 0x53a0f0c211045a 0x28cc2f285550982)) (q (w 0x6640d0896f03c2 0x61c5d2825f0cce 0x84411880730d02 0x1aca0a7c2230452) (w 0x249418e875109aa 0x199c0cc81a1124e 0x97c2f2855508e6 0x8c40398a330eaa)))))) (q (q (q (q (q (w 0x88c11682290422 0xdcc3ab41e1829e 0x266c469424580de 0x2b6c34880cd0d0a) (w 0x8c4039827904b2 0x97611182290422 0x5645238bc91405 0x20f43b98a8e8983)) (q (w 0x27fc4928a0b0ea2 0xa8407f81010226 0x1c4105864d122a 0x1cc2608a03140a) (w 0x22943a88bc88c77 0x156425186670782 0x2d9c20d85c5082e 0x78412e84c10c76))) (q (q (w 0x8b4111814f0e0e 0x84411880730452 0x11e4523860e829f 0x272a12ec14f03c3) (w 0x5cc0bd8a11029a 0x5740a6441b82b2 0x272c1138aa0829b 0x234c3828199175e)) (q (w 0x19e449586310412 0x28441c182a10cee 0x15d44af8a1300be 0xb412f82491062) (w 0x8440a7825d0596 0x2eba016c23100e6 0x9c40cc81a1164a 0xe0c15086750c1a)))) (q (q (q (w 0x284c168805f04f2 0x1e344aa8886829f 0xe0c4e5821b00e2 0x5e40b9817b0836) (w 0x53e509814f02b2 0x157c29c84ef0e0d 0x15d42cd814f14a6 0x27bc3dd42098462)) (q (w 0x284c5cf8ba10a22 0x129425885230e7a 0x29b42bb85e50bce 0x92412380c90412) (w 0x826016823100e6 0xc7c2588aaf1441 0x97623789270e7a 0x54e4fe8b9902a5))) (q (q (w 0xc7c59082450cfe 0x92c0048927069e 0x5ec24f856104ba 0x112c237847302b2) (w 0x162c46d82d114da 0x8240ca825904be 0x291c016823100e6 0x9e45a785108413)) (q (w 0xff42bb8ae3094a 0x235406080c90a46 0x9241238595171a 0x138c118895f0e62) (w 0x1a6c5cd843884bb 0x6641688a8502b2 0x19b4139827704f2 0x2b9428886fd119e))))) (q (q (q (q (w 0x148c3aa84a50962 0x17942f383570aee 0x91c06480c50462 0x26ec4cb8756848f) (w 0x14044b785611722 0x2ed429c87071226 0x91c2ba859b05ca 0x61c271802d0462)) (q (w 0x91e104807304ba 0x91c12fc1a50b15 0x824039825d005a 0x91c12f8248848f) (w 0xb4039820904ba 0x280c0388a8e8413 0x291c123c17b02b2 0x144c17384ea84bb))) (q (q (w 0x136429180a9059a 0x1ec435889ed152e 0x2b0c2188669072a 0x1bc03f807104e6) (w 0x97e019860f151e 0x2c6451281a513a5 0x31405d808704be 0x1cc13c88bd051e)) (q (w 0x183c01984e30462 0x12d212fc02d0412 0x9c60668b670aea 0x97c1388b910151) (w 0xcc307823100e6 0x1b8c289425f8412 0xb9c19681a1098e 0xdc429184d90152)))) (q (q (q (w 0x1ac43d88a9706e6 0x1c45618431072a 0xcc12f806f00fe 0xb4039860f09c6) (w 0x1c7c399425f8412 0x279c523807f01de 0xa3c190427180de 0x29416883730386)) (q (w 0x190c08b817b0726 0x1bc23c807f00e2 0x24940148736822f 0x280c5b584cd02f6) (w 0x2a5c03f807101de 0x279c1388b4713ee 0x92208bc06f022e 0x14f417281950936))) (q (q (w 0x14f4002872a84e3 0x9c4265885304ce 0x99e48d85610abe 0xf04492875102a5) (w 0xf0c0a942719496 0x9c4251815902e6 0x2814118891b04ce 0xc9c3994267833a)) (q (w 0x2b42133c56104ce 0x54c586813f066a 0x112c44c83c113fe 0xe741cb8377140a) (w 0x1d4209fc39101de 0xfac00480c503fa 0x56416888bd124a 0x26241f5806a84e3))))))) (q (q (q (q (q (q (w 0xb360b9892505a2 0x2a345af80c90495 0x4fc13882cd02a6 0x99c1c8839d14a6) (w 0x24cc5238231140a 0xb4104825f022e 0xe2c487402d80e6 0x1561cc8054827f)) (q (w 0x54e037813f0eae 0x284c104c15d14a1 0x22e452389cb1422 0x54c02a8085027e) (w 0xaec15c84890eaa 0x2406280c91266 0xb1c5848249000a 0xb412d82a300e6))) (q (q (w 0x4fe3a88154810b 0x2db42af89e7124a 0x281414d86790c62 0x1cc34881ff056e) (w 0xb412d82a30462 0x2c1a125ca47010a 0x12c458480c90936 0x214125802d13ee)) (q (w 0xb412d8249148e 0x8a452386908497 0xb412d824b03f2 0x8a4006424b810a) (w 0x99e232844284bf 0x9c6038815d11dd 0x20043fe8909157d 0x4fc528862f1012)))) (q (q (q (w 0x1cc52984130ea2 0xc861ce839106ee 0x5e418585010845 0x166c25185d70ac6) (w 0x12c42bb85df0bba 0x61c15183210d9e 0x30412f875504ce 0x2c2406482bb018a)) (q (w 0x92c15c80850492 0x2d5a185c02d04b6 0x177c2ee84a30bae 0x1b3c258857713ce) (w 0x97c3aa830b13ce 0xae458482490192 0xb412d80850496 0xbdc39f8244810b))) (q (q (w 0x71c50f82e50142 0x12c42b0855f0a02 0x14004825f0d9e 0x61c5848249174a) (w 0xb412d82bb0572 0xd2a050c06f010a 0x8b431e86b103fe 0x1fc0388ac30862)) (q (w 0xe5443b424b8066 0x28403f80710faa 0xb412d824b030e 0x17e440740a1810a) (w 0x28f4029425f9006 0x19e43188b05165e 0xb415180730536 0xa2c39d430b8462))))) (q (q (q (q (w 0xc2c0ac8a251046 0x30406280bb04be 0x61c5848249174a 0xb412d82bb0572) (w 0x2a205dc0a1010a 0x143c16081a10ba2 0x2042062c0330546 0xd2a160c8030bea)) (q (w 0x68415b80a913ee 0x2ec160850f018a 0x96c15182310142 0x28604284e3005a) (w 0x224425885cd15b5 0x2c2412480c90b2a 0x96c4af860f0572 0xb601680850142))) (q (q (w 0x13c406686f10969 0x28617383f6810b 0x144205dc19909aa 0x1bac37e8a811322) (w 0x129c160823d0b3e 0x68427180730002 0x14c1fd872e818b 0x1c4561848d06c6)) (q (w 0xa9c21883771376 0x27ac2cc834b044a 0xcc01685791532 0x10c2064c4bf0962) (w 0xd2c107822500e2 0x27ac35385990caa 0x1cc06485791532 0x12c40d08033005a)))) (q (q (q (w 0x1e82062c0c5097e 0x25c2124c7af0bea 0x106400042a792ba 0x34c1e385810b32) (w 0xb040a68249054e 0x88c218834b00e2 0x3141088229045a 0x138c01680730342)) (q (w 0x2ec13a40c58066 0x1bdc13c866d0d6a 0x1444029880d0dfa 0x129429183f9079e) (w 0x33404286ef0aba 0x324000408589e2 0x252433b823d1212 0xb041248101053e))) (q (q (w 0xb1415181a10566 0xcc04280a9018a 0x2a0205dc07309c6 0x3243af800109b2) (w 0x1a943278a2f058a 0x2ec125820f0ca6 0x21405481a1018a 0x21603984e30066)) (q (w 0x280c0d080710b59 0x15e205dc159148e 0xa6c11e80010f96 0x1c4107864d122a) (w 0x1cc5018a050342 0x12fc25882a3005a 0x3260d28410818b 0x1cc04280bb018a)))))) (q (q (q (q (q (w 0x21ec2f88878818b 0x92e5238084819b 0x20f4080815d0e91 0x281434882b30f5a) (w 0x27fc23183c2854f 0x157c3d68a53055a 0x3bc15381ff056e 0x27dc5028a0300e6)) (q (w 0x31406680851236 0x7fe12585f11102 0x7fc153c391028d 0x4045b441ff810a) (w 0x1eb4185c071055b 0x1cc2f881ff02e6 0x92c5028a030546 0xc2c3d741ff810a))) (q (q (w 0x28121a7c1730643 0xadc34843218642 0x27dc0ff83210566 0x3141258a03019a) (w 0x2db2062c2a300e6 0xe740bd84a30bc2 0x220a062c085018a 0x8f42f888710a36)) (q (w 0x6040398a05107a 0x7fc078804c83ff 0x268414a825100ca 0x20841a787af04ba) (w 0x20f42f8828310e2 0x67c315891513f2 0x85c2d6815502fa 0x280c05d8a050426)))) (q (q (q (w 0x5ec523811d0982 0x1504039815902e6 0x4760628085022e 0x1c040ff84ad0099) (w 0x268430b89f900ca 0x7ac15282a10c56 0x4040a6815d178e 0x21c441087af0642)) (q (w 0x1504039883d0be2 0x28140628085022e 0x1960cd819f02fa 0x2d9432285f113a9) (w 0x2f0c17384d7096a 0xddc1c88a5301de 0x18c436280851236 0x19433b86791212))) (q (q (w 0x334042811d028e 0xb32032ca030332 0x294c06280650782 0x33448d811d028e) (w 0x183413a4065810a 0x1cc032820f0c9e 0x3141688279022e 0x21408e8147073a)) (q (w 0x26743f7823880cb 0x19425f81a10962 0x45c0168073140a 0x4741688279010a) (w 0x21408e80c9018a 0x3161c8837080cb 0x3265798acb0f85 0x45e44185f11101))))) (q (q (q (q (w 0x4761c885051545 0xbb400080db00a5 0xcd45658367094e 0x123402940db884e) (w 0x5762518b2b06ee 0x2ada0ffc57f0001 0x57444c8a4b0a7a 0x3bc03a80db13fe)) (q (w 0x194c4fc86a5023a 0x8a406688d30c9a 0x1cc04282110982 0x1941168a030446) (w 0x11fa06dc24b022e 0x292c1e089ff1412 0x2d845de411d8896 0x2d9425a8b5a82bb))) (q (q (w 0x27fc2518b0f0ab2 0x19344a8811d02ba 0x8a41ac80750416 0x280c03982110982) (w 0x281408b8065045a 0x21406d891b0496 0x18e42f88644822f 0x193432989150c62)) (q (w 0xf0446f806f0416 0x3bc1c884a31496 0x92c06d891b022e 0x194108822d0982) (w 0x2aba032c073010a 0x11bc232821d1196 0x1d72042c065124e 0x694108822d029a)))) (q (q (q (w 0x1cc042879b0ffa 0x216032894f08e6 0x19410e82cb0525 0x1d5c506810481b7) (w 0x416251815902f6 0x148c28884a509a1 0x66457a855d13f2 0x5542d682110c56)) (q (w 0x179a08bc1591792 0x2d0c52487fd06b6 0x45c3ba8777124a 0x1d741cb81870eae) (w 0x36c4168105073a 0x36e032808500e6 0x29243fe835b0bd5 0x2c3c1f4855313ce))) (q (q (w 0x132082c4a30eee 0xc44d0808b0666 0x29743fe87c701da 0x1ee4414881300a6) (w 0x18ac1418a8f0f36 0xc60aa862d0c46 0xa8c0008af705fd 0xc43fe830b047a)) (q (w 0x84c10b819f15ea 0xa0c5478bc90b5a 0x1dfc3cd875d0eae 0x5640bc817302f6) (w 0x1cc419882d020a 0x1940428187005a 0x2d0c3a5403181b6 0x8744928327147e)))))))) (q (q (q (q (q (q (w 0x61c04280db0062 0x16942f3403180ca 0x14e45d282e5056a 0x7e45d2404d830e) (w 0x61c2f4855f13e6 0x158425a842a810b 0x2e9427982fb09d2 0x2b940428539009a)) (q (w 0x129c000408b830e 0x2e9429184e90a22 0x61c1148223010a 0x131c03c8962810b) (w 0x15842af84d90a46 0x193c4fc8a2f010a 0x25bc0d0820f0c9a 0x61c27180730116))) (q (q (w 0x1e601887d500ca 0x14c15d88231479 0x2162cd82f70bce 0x2a4c06dc9f31749) (w 0x144426c85230fce 0x21400084a70f7e 0x194c4fc8a2f0c62 0x684107864d0c9e)) (q (w 0x138c03984b112de 0x1940c3887700e2 0x2a0c06d40858062 0x35403540db830e) (w 0x564411895d0576 0x161c0cc84d080d7 0x36c2a9825f047a 0x1cc00084b50fce)))) (q (q (q (w 0x1c403c89bb010a 0x1f54032818710ee 0x1ac52840858062 0x179c54582a30576) (w 0x2142cd825f110a 0xb403980791376 0x1940c3887700e2 0x36a035c0310faa)) (q (w 0x22c4b74085809a 0x179c00085810e2e 0x148c1ca84e309d2 0x1f5411686b104be) (w 0x19415a81870062 0x5bc16f408b80d6 0x71c03c806f014a 0xe5429c808b174a))) (q (q (w 0x1ac11687b10d62 0xc43ea8065030e 0x2a044d7829a80d7 0xad45d24079847a) (w 0x2e543df408b8572 0x167c03886eb10ee 0x36e11e81a11722 0x19e41d686c51705)) (q (w 0x10ac2b041058f76 0x27844dd84f305f6 0xa4029411788d2 0x112c08b8bab020a) (w 0x25ba014c187047a 0x1f540c3802901b6 0x1cc2b284b504be 0x1940c3806b09c6))))) (q (q (q (q (w 0x25ac5d240298062 0x4544dd85db01b7 0x4160c38a990af2 0x13cc17d87b11561) (w 0x15ec1f082e51376 0x16744dd80da822b 0x12c408a85db07da 0xb40148001020a)) (q (w 0x1940c380310faa 0x176c08a402980d6 0x176c2af40db9506 0x12c40d985791376) (w 0x97a06dc22901b6 0x23740d082a300f2 0x2a0c5da84d912de 0x1e611481871526))) (q (q (w 0x5645d58abd086d 0xb9c5cd89e104be 0x133c1c68053125e 0x13d4367872509a2) (w 0x416114844b030e 0x13643d8807110ed 0x1954517820f0f7e 0x129c28886fd0dee)) (q (w 0x1784082896f0342 0x40c384e30a46 0x1ac01480db096a 0xb403280310faa) (w 0x36c000807900e6 0x138c3ea806b0052 0x19401680730062 0xc65da88dc8053)))) (q (q (q (w 0x28ac5d5406b8452 0x2afc07f8053065a 0x1a9414f848d06c6 0x83c3268653122a) (w 0xddc4cb887700ea 0x1e40008a990342 0x1ac151825f0abe 0x1cc54184b112de)) (q (w 0xa40328187005a 0x1232035c22909c6 0xfec02985190e72 0xcd451786a51756) (w 0x83c4b1864f0ca6 0xa4016807300fe 0x1ac291822909c6 0x12c403281870342))) (q (q (w 0x15cc2894079897e 0x2eac442889481b7 0x1cc03f80db066a 0x148c2718029005a) (w 0x25bc367837700d6 0x8a4032818700f2 0x143c20f836480f3 0x13d4367837700fe)) (q (w 0x27b428884a712de 0x8f414d86771212 0x8a40c382a304be 0xf8c05b8446820b) (w 0x11a435385e7119e 0xd64173831b06ca 0x1bd428840b78452 0x4560d084a7041e)))))) (q (q (q (q (q (w 0xcb419a80b71755 0x133c1bb818701b6 0x4544b784f50d9e 0x425a810500fe) (w 0x8a4035852300f2 0x61c271802900e6 0x2784026406b80ca 0xc8c0c3808b11ba)) (q (w 0xddc06d83351756 0x61c271802900e6 0xfca03cc06500d6 0x2e942ce857d0746) (w 0xbb428c84d9175a 0x28bc5d583fb00a6 0x432783350d6a 0x68408a820f12c6))) (q (q (w 0xb403984b112de 0x61c03584e30052 0x2d6a05bc07900ca 0x19344fc8511094a) (w 0x13cc2b082110416 0x1e403584e300e6 0x224c1b34105816e 0x258c37d81990d4a)) (q (w 0x21208bc3350a26 0x45c5d589e10fce 0xa40398565096a 0x1ac032818709c6) (w 0xb92042c0b7020a 0x8442af804d0366 0x144437e86550416 0x214000856f094a)))) (q (q (q (w 0xb40398079020a 0x136032806b09c6 0x11fc3d0810904bd 0x2eac2f4844b1736) (w 0xcd419b81870702 0x138c50383811756 0x88c5d2822d10ee 0x17ca03cc1870116)) (q (w 0x138c03c896f16e2 0x194c352864d12a2 0x403982110416 0x148c1118ba50a8a) (w 0x22c014807f009a 0x1e6032818700d6 0x16042b6823d04bd 0xddc485850b0bca))) (q (q (w 0x269c2a2800100f2 0x88c1058ba50c9a 0x148c27180730422 0x1ac045807f009a) (w 0xc403281870052 0x22c03f804d0a46 0xa4032818700d6 0x1a3c0a687ec809b)) (q (w 0x8441168223001e 0x17a42a284730062 0x1ddc570844480d7 0x19cc19a87c308ca) (w 0x3c3f6834d00ea 0xd64577800d0016 0x2f4164826c8017 0x11bc212857b079a))))) (q (q (q (q (w 0x2c2ce84e914da 0x148c0168211045a 0xd64026806b0a72 0x3603280730052) (w 0x2f425888e504d9 0x10942bd83cd0e7a 0x16742748a6d08de 0x1340148359005a)) (q (w 0x634454400f80ca 0x340078adb1532 0xb4039806b0a72 0xc22006c065009a) (w 0x1fc08a8685147e 0x1cc5778007030a 0x4026802906b2 0x14e4291800d096a))) (q (q (w 0x1694552400780ca 0x1e2a007c0650bce 0x44c04a86610dfe 0xa403281870a82) (w 0x1e0c14184fc80d7 0x1ac4278855109a 0x1ae2918065030e 0x202440388b70229)) (q (w 0x176c39e892500d6 0x1cc007844b08ca 0x194291802906b2 0x340008007009a) (w 0x1984381878a800f 0x3e03281870a82 0x3c27b8a4d0165 0x194c4fc8631124a)))) (q (q (q (w 0x1cc3ab820b0c9a 0x4026802906b2 0x8b4108800d0a46 0x16941db400f800e) (w 0x19ea035ca6d147e 0x20043ac833500ea 0x2c035800f1012 0x14e40038211045a)) (q (w 0xd6403280730a46 0x1e006804d0052 0x2372005c22d16d9 0x1340038065072e) (w 0x156c1938926801b 0x134003800d0bd2 0x1fc156400780ca 0xae415a868f0fda))) (q (q (w 0x1cc00382a30576 0x158a003c02900ca 0x17844938a530a02 0x1c114804d08de) (w 0x2b94403400d80ca 0x36c4b183770342 0x202440088b7066a 0x1c014835900e6)) (w 0x1f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(3,1085496164332085295),(5,132506990682257),(6,8892384607349528076335),(7,72846414689863548361195567),(13,15532473782929018912775),(14,70427603630808318149271692),(15,66498631664601462463430801),(16,46),(19,1040455773166665935),(20,1085496161714421807),(21,7711459685072970612876),(22,128654873993263),(24,1139543212715114672),(25,138555109933185),(29,116559575130249),(30,1085494517682487497),(33,3367548648892260790728930442054176270729756678),(34,11693395901397533929811390012770551132068507861026),(38,1085496168090181679),(40,66498963705985443386523794),(41,1753174),(42,68009899547522199306076305),(44,132506251952273),(45,8590147598),(47,1139534413400637597),(48,4722848401019082522671),(49,8265127751547974066200),(50,1135039612953042991),(54,1058470171944542347),(57,128651517878315),(62,121510733349021),(67,123155503915032),(69,9335169517162608263297),(70,74962255901851660701016143),(73,136905439977641),(77,1139547610493280440),(79,3813551096499689358700330731315340),(80,22952861783),(81,117269494126184688160931874),(84,1135033564968001638),(85,16617236399593237087901235419493253126),(89,157235464757280),(90,1135043455740813336),(92,8117414157133615882380),(93,623989787817685162446465392682),(98,1085491219147604110),(99,133605830647955),(100,7342772080645354432000200985559082),(101,579422739617679909790434885779),(102,1135043460975304806),(108,954879131560116373),(109,32644945093158167426449422),(112,126035128894307208792604731),(113,14362542231),(114,13577312604388663763017),(119,1135043459364692046),(120,307042983687451524422865059874),(121,4722848400468722704410),(122,62870046267198069988769932),(124,1139543212648169641),(129,119857236647963),(131,139104060399773),(143,8117274542246364086333),(144,594280740356436344467859324970),(145,119857170497679),(150,15772377295),(151,1360149213027319825),(153,1058466322848489614),(154,62871116281940435107168392),(157,7674638247921580048399),(159,1288115265536655374),(163,1085491219214500000),(167,344406966260196979200167136170474975125546),(168,19193397274),(169,344406135371002676196158736920777622675471),(170,19193397262),(171,19193348110),(180,56825306493165181198278796),(182,1135039612953690313),(184,9335137998014946705584),(187,139103321661585),(195,16980582641),(196,986402131404865678),(197,124804368777350),(199,14905419600110310195234),(203,194621209362531),(206,1085491219214499985),(209,10847144907794660253702),(210,16175046832),(211,11275657350),(215,127008761233513),(216,14351864159359312551942),(218,1612345298024603689),(222,127008761233542),(223,5030617005654120920731282910216344),(230,2170465435547780508135207559380998),(234,9335156016812174139558),(235,13355924648406880313355),(236,70375657103439),(237,936862535436583047),(238,2150183023526277184971203076702218),(239,129758144512172),(240,16913399937),(243,103365905481785),(244,9335147008513407721641),(247,1085491220019650705),(249,1139543212648317117),(251,1094503917571096749),(253,130307833077937),(254,66496823744058005491155082),(255,124258908258418),(260,539789007449265794708683235342),(270,1139543211977072800),(274,1121528812594897041),(277,1085494517682217105),(279,131953543487632),(283,14942159963120948363279),(288,576514084792041504),(289,11289920815357093109778),(290,936857583808274447),(291,623996741502407749189553766447),(292,1135030261869715484),(303,136354475286586),(304,139102986379445),(307,1139534415481421978),(309,8154289630882257092756),(312,1771099123350293921809),(339,1085491219147391136),(340,1040445326866129038),(341,59822521789457141373682874577469112358),(343,1908957),(350,76472675473257231524511897),(352,138553498542138),(359,1612413468148555814),(365,12027736546106740891654),(366,360331405596819473),(368,14794739153262386675778),(377,76473192207307015183794383),(378,70376865202232),(380,8892299034010014261387),(382,19260956754),(385,1504245711217672239),(387,1085470876638642321),(389,2213875027064503115793),(391,216198623187435537),(393,1558366973212639291),(402,1117024664621293736),(405,136355549880457),(407,1292577078822649870),(408,53199119357155448965939336),(413,11585037196439035723823),(414,12175256455500821782538),(415,287236849531992808751834193962),(416,2535600817311215543840439949131810),(419,2596457944502815885657300934148130),(420,2596457948433337617075271555735586),(421,9298167918433735606401),(425,117269494288334069109948482),(430,1121529913046376658),(431,856757880895007686586643202067),(432,1094503917571096746),(433,1504246261309063182),(434,1504246261309030414),(436,103915124400275),(444,12987084341976249262157),(446,1080947481573720121),(449,1117024659453255707),(452,1085481323206942862),(453,9335147004664445804751),(460,123709286916241),(461,1085494517279621265),(464,1117024664487215302),(467,118211728761031),(468,15089733922307694616582),(469,9335038877586894831756),(473,307042983687456028022492430370),(474,123709823770769),(476,12470525977662262501394),(480,123709890822301),(487,2039961),(488,133605831098514),(489,2028471242300489109506482273075206),(491,544963044648894489),(493,66526963794000),(505,188022327492678),(506,6936839130323467262968684970328070),(507,22951944262),(508,2040023),(512,990912328437547147),(513,7674638252319962136712),(515,9335169527061703123174),(516,517963990765625400),(518,1761433),(519,9003105606939157643476),(525,5030631860932489033582286196826154),(526,576493741612023834),(532,139104932864221),(534,517967839324987442),(536,1135030261064409104),(537,3394610782210772647950),(538,1558296054712582170),(540,157244793782304),(542,1080987070502019162),(553,19940752691209069401735408180678557743),(554,3800421136337515782161),(555,30225580726323877744304167),(557,122408351372412926619615298),(560,2515266406971510306941989988876316),(568,1139547609218121885),(570,1139544310683238557),(571,114363102445707),(572,138555110064257),(573,1139540463198052540),(576,517946396498984974),(577,62128917282895),(578,1035951069798907937),(579,563012083009585200),(580,9335147007963584798933),(581,10551947470166701637649),(582,12322888959833724805134),(583,8302021239699354034383),(584,70374046162976),(587,1585337444088905808),(588,1585337444088905760),(589,16309305557),(590,1585337444088807456),(596,194620672491619),(597,194621209395299),(600,15705358563),(601,16242229475),(602,16242262243),(608,623989787817685162442774405162),(609,1094498968963571858),(617,1504313881341321230),(625,128657893892202),(626,238051985416230),(629,936862535235256395),(630,1013430326641533073),(631,1085491219482935465),(641,9187559540726467059880),(646,4243165518152532975645),(652,13208337187767973437487),(656,62871780148527365951406112),(661,13577366650333038387277),(663,282270278373146871828672757766),(664,2596457946619690480110059634679842),(671,1288055334098911249),(674,1139544312226742453),(680,544997684231667760),(691,133606435250389),(693,1666464917665529957),(706,127558852329543),(707,225205822710661134),(708,9187577555674530676905),(712,13724936101522781667380),(713,4125806661722910743014263376384913609589063714),(719,29058547750),(720,1139547609620979900),(723,1139543212648005808),(724,1139547061408850093),(725,9150670557278186635437),(726,211692274780995598),(727,138555110105268),(731,13208332681419566997551),(735,132506990739641),(745,74961702841849758124081304),(747,1085497267669557417),(758,702640715297316896),(759,3539072),(761,34760565385583351933820970),(766,14351864145614343323654),(767,8486466158039661658246),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,3449143),(775,138554573062273),(776,75264635291046463315312792),(777,3547451),(778,139102986313901),(780,5050924161663268136488699775279146),(781,247614002861602096447494873094),(785,3449113),(786,3514649),(787,3547417),(788,3383583),(792,3514655),(793,1094503917571195086),(794,3187043),(795,1094495670428213395),(803,8080367529002653114400),(804,1040448076047851662),(805,98967926169768),(808,576517380306714638),(810,3547439),(812,170432020308006),(813,576517380373864462),(814,1585333595798110240),(815,3186995),(817,10470252679),(822,3547447),(824,576519582752784426),(835,14942313105852063088706),(836,235851083300934),(837,199018785882147),(838,1080962878159519856),(840,9298276004824792498305),(841,206716776947813),(842,1053922586415644778),(844,15052930516600733884422),(847,1017933926738837618),(849,576511335945879578),(850,3514703),(852,127007486189734),(853,157235464757274),(854,76472675437228434505547921),(856,1085497266461343889),(858,3449175),(860,3514711),(862,3039519),(863,576523978249035802),(864,4464467876049347411993),(866,3514715),(868,1585335794821455904),(869,127006881923177),(871,1085494517749383337),(872,2892057),(873,1612398074918617126),(874,1040455773166624902),(875,8590647366),(877,91282754871981364071415822),(880,576487143736950822),(882,1139543212648112304),(883,134705275699360),(888,136905507012789),(892,927827295346475041),(898,1288055333897584657),(901,12766128769493858074652),(902,66196547657538609962229900),(903,9335147006313780191410),(904,1044962121573064870),(905,8080601732130087682126),(906,8966171585845470650513),(908,1035951066040360999),(910,1139544311085990042),(916,1139531116543705242),(920,9335174029561348718773),(924,132502963167313),(927,126458200121478),(928,9150665990444492906513),(929,123709354016928),(930,136905574211810),(931,1035945575999725770),(934,13651108582384393183291),(935,1116976280135737360),(936,85772108693537),(939,113259361722383),(950,1914141447432036366),(955,1139543211977171104),(970,129207314849999),(971,76473708765680674817933492),(984,132506722099345),(985,139104396075209),(987,80273610948666),(989,11585037213481465954351),(990,85768417001505),(991,13208386729564038815791),(993,981883686357368922),(995,113260167282715),(999,131951865233435),(1001,1032518465439183130984138104858),(1002,1085490669324083278),(1005,120960977158219),(1008,1085496717980573866),(1010,12322934001327489499150),(1013,2482304),(1014,98967590600762),(1015,9298276039463032791218),(1016,9298244509318241452204),(1017,131956025983003),(1018,121509928059078),(1019,1094503917571063974),(1020,1094503917638443174),(1023,11142315362309506465839),(1034,139103456174248),(1038,1035945575932190859),(1041,123155772473377),(1042,981897977055002656),(1051,1139544862251368629),(1052,8966099522201434030248),(1053,1080943082922696719),(1054,94909975115782900746747951),(1056,8590344230),(1057,562982392370036765),(1058,79171347234849),(1072,9150666023438097121409),(1078,73148277209932462050377760),(1090,1139544311086096562),(1093,66528037625912),(1094,103365435662481),(1098,1736913),(1099,116562125734030),(1101,79170139275279),(1102,1400645875545718798),(1104,3449209),(1105,123151745507355),(1106,1035907082286850064),(1107,1094503917638443206),(1109,1693419988130340967),(1110,126458467762203),(1112,3383424),(1113,224308023312483),(1114,129207784661199),(1115,113253590360079),(1117,70375254392864),(1118,12416606354),(1119,3481959),(1120,4722884455657577693222),(1121,9298276038911934242894),(1122,1058466873409683663),(1123,9150666051479267770566),(1124,116562125701262),(1126,116562259992721),(1127,3547423),(1128,238046415110158),(1129,1360143715536330794),(1130,1139547611231781052),(1131,3506304),(1132,2482463),(1135,121509995208846),(1136,932355637073027214),(1137,9298244509318174343337),(1139,11142315338119512449038),(1140,1013423728900579470),(1141,576523978181787674),(1142,1135044011537260713),(1144,157236672536590),(1145,1693419988130209817),(1146,1053963273782313099),(1148,136905372803284),(1149,1013430877135569050),(1150,1139547611231568050),(1151,103914385932346),(1152,1080949682677350433),(1153,8855139796090580492315),(1154,127558852591655),(1155,3514721),(1156,3481935),(1158,66528239034471),(1160,38689205310399632243949594),(1162,3416379),(1163,409860555399381006),(1164,707150362641645626),(1165,9298244509318174744777),(1166,1008886590141939808),(1167,282270278373169389826809610246),(1168,1040449725382910154),(1169,3440768),(1170,1843353),(1171,139103322218696),(1172,1139534415481012378),(1173,3481903),(1174,85772108308513),(1175,103365435777184),(1176,1139543212648358057),(1178,355815160042274848),(1179,101716369547399),(1180,563013179299569689),(1181,2547999),(1182,117658147283078),(1183,3473536),(1184,136354072559643),(1185,576514083986341914),(1186,3416445),(1187,14315123807345938333762),(1188,270248416591003674),(1189,1139547611231699122),(1190,1094504467595583658),(1192,3416411),(1193,1094503917570711699),(1194,4464337263413011095566),(1195,9298172437973059895374),(1196,139103321948317),(1198,123155504037921),(1199,136355549806721),(1200,101166680875153),(1202,13208413754460270542886),(1203,1139543212648267957),(1204,16980385949),(1207,1117019166458519654),(1208,216198623187435534),(1209,136128400686889749762659555718424179056646),(1210,170432422789145),(1211,126454307012635),(1212,8590196750),(1213,16174882992),(1214,1139544862318485692),(1215,129206173802669),(1216,981888633891168346),(1217,1139543212648308957),(1218,1040445877024596103),(1219,9335174031206992150696),(1220,136351858401432),(1221,3449203),(1222,927827293735608352),(1223,1139543212648317100),(1225,74961702814824861019668632),(1226,1035947767102824487),(1227,132505379938449),(1228,113812742193233),(1231,138553095847963),(1232,247607957310045204831870730246),(1233,1288149349859450912),(1234,13872528070710057934904),(1235,3416435),(1236,11142315338119445266446),(1237,1008889887535661113),(1238,1630414672786972770),(1240,1080987065535692849),(1242,13355929156955920621615),(1243,9150666051479267893455),(1244,16309379303),(1245,132505379938511),(1246,1414193508872699930),(1248,157236270161952),(1249,1288149354020200480),(1250,139104597401773),(1251,1058466322848465038),(1253,1117024658647949328),(1256,127558852821169),(1257,8117414155484147122321),(1259,1932087675817869326),(1260,132506789404884),(1261,1139544862318485724),(1262,11326751249810657181730),(1263,1666395090623021115),(1265,1094507216374669543),(1266,136355885498548),(1267,1085491219280551951),(1268,1121528813937164464),(1269,9298280541963685331113),(1270,3481963),(1274,1414193508939948058),(1276,3416427),(1277,1008905284121591904),(1278,14631010331),(1279,1135043460169998426),(1280,1558296054712582203),(1281,1135043455203942416),(1282,138555109154874),(1283,1085497268072218825),(1285,1013430323420307610),(1287,8301989711201145553064),(1288,1117024659453255708),(1289,136355549028410),(1290,16980254908),(1291,1013431426891784399),(1292,1058466323049865370),(1293,9150512881256066572303),(1294,14020088508102268911676),(1297,22951944274),(1298,123155772538913),(1299,15101255880),(1300,188024206614615),(1301,1094495120404332698),(1302,1819518574713471015),(1303,3449191),(1304,1040449725315760270),(1306,1810632),(1307,1810641),(1308,968388282987135177),(1309,9150593950447943024690),(1310,157236001505294),(1311,1843415),(1312,68727597850680),(1313,104581381609640746623664220),(1314,70376865300505),(1315,2040033),(1316,119860592492571),(1317,123709890977992),(1318,981868291314892833),(1319,1134992876326101017),(1320,65892212823396703455674382),(1321,132506252378321),(1322,123709823721632),(1323,16980476117),(1324,120960977641674),(1325,128657693171867),(1327,414381198463688718),(1328,132506990739601),(1329,1080977167783157775),(1330,1135030261869674529),(1331,8264992619920727711840),(1332,1094498968963555482),(1333,1058466322915647686),(1334,1139544861244612796),(1335,9298276039463032750258),(1337,2028466291749516060052333485178886),(1338,157236001505306),(1339,986402131270672523),(1340,70376865300536),(1341,1612398074985766950),(1342,157234122457117),(1343,73450914556265487358607560),(1345,132506990731433),(1347,1099011915513651410),(1348,1292566082363932698),(1350,1053963273782313166),(1351,30789681283086),(1352,8929215044004330766538),(1353,132506990739625),(1354,846776247560437913),(1356,133605831123122),(1357,1058466322848104590),(1358,22952960087),(1359,1139534415481405600),(1360,9150666051479267508390),(1363,8634116677871190278351),(1364,8590393394),(1366,1040449725517127830),(1367,1053962173532463302),(1369,843815),(1372,1058466873409249419),(1373,1080917242319331386),(1375,12322906976431257542670),(1376,12618662940687090761824),(1377,1135030265225158734),(1378,70374851567648),(1379,3408000),(1380,968389382498762887),(1382,1288079526509109295),(1383,576529479565672540),(1384,1053928084376207393),(1385,2515308503280075497729613917339700),(1386,100949475365906288218857486),(1388,4722848401019082498074),(1389,124806650757288),(1390,70376864759833),(1391,8590196762),(1395,71032878391039350506381512),(1396,8043708236834030444576),(1397,170432020308024),(1398,810742502202212376),(1399,1053941280395296874),(1400,55616380669045303061651592),(1401,927840490828922958),(1402,1035941169227751463),(1404,8670956118424497488029),(1405,1139543212446679216),(1406,1139531116342124698),(1407,1053928081825685531),(1408,129758143275051),(1409,139104933028040),(1412,12685041810),(1413,1139544862251368668),(1414,119857236893723),(1415,1085491220020101280),(1416,73450914497708796127854727),(1417,16617114724944771795730637837180223498),(1418,13208337187767570735142),(1420,123154966257689),(1421,28790415442),(1422,13356465095208189386826),(1423,9335137990317962666160),(1424,1085484072322023622),(1425,123709756670109),(1426,9150666051479267647654),(1427,1630433370859986986),(1428,157234122432537),(1429,1085491220020125856),(1430,127008761348135),(1431,1094495120403939478),(1432,1094502817254269082),(1434,563012083009732650),(1435,170428262039571),(1437,1008919572671488015),(1440,109412398870107956040917039),(1441,1117027412125221016),(1443,9298244509318174605513),(1444,1085487920612253835),(1445,8929282597998270988423),(1449,931039717589282765553613455432),(1450,13208413754460270772271),(1452,1044962120431689863),(1453,127558852821160),(1454,1914089222441812010),(1455,8966171583096624423118),(1457,986399382491603098),(1458,73450877631245545411035336),(1459,1121530463808970936),(1466,123709756252314),(1467,931043344366755122988932989012),(1469,1053925883809447993),(1470,463924643528040495),(1472,136355549028477),(1473,1558296054712647739),(1474,1080990361922691111),(1477,70375254491168),(1478,1139547611231649980),(1479,83569393745953),(1480,463898252564316174),(1481,30788875976730),(1482,132505043869801),(1484,1292565532004139034),(1485,139103053611165),(1486,1117024662808698958),(1487,1117024664687747178),(1488,1117024663614005338),(1491,9150670551227517247617),(1493,1117015867520983130),(1495,1117024664419311718),(1499,157235464634385),(1500,157233317150737),(1501,132506722107537),(1504,1094504467595583690),(1507,1288061931168702478),(1508,216198623455870993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209567 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae251815914a1 0x1e7a03ccad114a1 0x36c19a87610412 0x1ac1bb839d00f2) (w 0xa4039800f00fe 0x148c15d82a3009a 0x36032800d0bc6 0x17741148a530abd)) (q (w 0x1340328007001a 0x19400685dd14ae 0x341638776801b 0x2bea006c065009a) (w 0x1ae11482d1038a 0x44fe89bd001d 0x179c1f1859b151a 0x18ac291846f122a))) (q (q (w 0xd6409f803109de 0x5ec0b981790452 0x1fc003800d00d6 0x1cc0328029009a) (w 0x365b28000800f 0x26d428a83330765 0x6840cf81970c0e 0x17ec401400f8476)) (q (w 0x17ec3d040299016 0x268414d404d8f52 0x1a342fd89fa80cb 0x229410d8b8480d7) (w 0x1c039820f0416 0x21618589ca80f3 0x1c4af807302f6 0x4244948ba0812b)))) (q (q (q (w 0x1cc205bc95f01fe 0x17ec41d40bd856a 0x1aa06dc0710ec6 0x1862082c221044e) (w 0x114c19f82790b02 0x145428882d50a86 0x17cc32684b913f2 0x4562d888d3094e)) (q (w 0x45e42d85fb10e9 0x47641385fb105d 0x36c0908b2d0b59 0x1c039847102de) (w 0x4045cc413f82b2 0x3a409f804d1652 0x411e84b500e6 0x2f1a074c0070052))) (q (q (w 0x13406d81011732 0x3a4043816b02ea 0x411e807302b2 0x132074c0070052) (w 0x1854080843d08da 0x245403582a10f76 0x82c4e8864d09f2 0x41408a80db022e)) (q (w 0x12d405e80730422 0x1c0148001047a 0xeac10085e881b7 0x13407f843d08da) (w 0x245459482a10f76 0x2bac33586650c62 0xa34147806b010e 0x3a406d82d104f2))))) (q (q (q (q (w 0x2f40398001047a 0x14a05ec0070052 0x1bdc35a840b1446 0xe8c1f082e50a22) (w 0x23f45c684a50a46 0x1cc05e894b11aa 0x2c0a05eca47005a 0x2f427185e7082e)) (q (w 0x2f605e84e30852 0x252c2ca8589130d 0x2ca41e7808681b7 0x8f414d86790c62) (w 0xa402680db0002 0xa8c003802d00e6 0x2f415d82b50572 0x1c144e5402d948e))) (q (q (w 0x1543188a110706 0x234c20d865300be 0x257c509848900e6 0x1c1205ec02d000e) (w 0x272c03cc07911b2 0x17c02a81531422 0xb4003895f0912 0x2844038807881b7)) (q (w 0x36c0bd81731396 0x2f4108814f052a 0x284c03984bf0962 0x1e6016800712be) (w 0x2f628a80f10a21 0x18144fc8635032e 0xa943e8886b0c56 0x240c508821b0e0a)))) (q (q (q (w 0x1cc0bd81731396 0x6a45098b9f0b8e 0x7ac016800712be 0x18ac4fc80bc81b7) (w 0x86c38284a50fa2 0xe0c4e58b25054a 0x24bc02a82d11422 0x8440f580db00be)) (q (w 0x12245cf85c700e6 0x2ebc4af81a91426 0x1c016800100f2 0xe0c13889ca80f3) (w 0x106c02f80551422 0x257c509848900e6 0x284205ec02d000e 0x17c042c055010a))) (q (q (w 0x257c509848900e6 0x284206dc02d000e 0x1e406d8173012a 0x4509895f017a) (w 0x21203cc02d000e 0x1e415182bb058e 0x284c4af848900e6 0x1e601680070002)) (q (w 0xa42042c59d106d 0xae411082d102ee 0xb444928290817b 0xae403982710422) (w 0x21443080bd1396 0xb450980b712be 0x17c50840db800e 0x218415c895f01b6)))))) (q (q (q (q (q (w 0x36e0038085005a 0x2a3c1078635001d 0x24ac0c786050506 0x206c443878d13f2) (w 0x18ac31787d110d6 0x1c1415282170436 0x2541c1807104e2 0x5ec0b989cb1422)) (q (w 0x78c06d815902f2 0x257c2e3807310c2 0x2140168a13173e 0x1e2007c0070002) (w 0xed2007c00f0322 0x2e7403cc39311be 0x272c0ab806f00fe 0xa8433c86310e0a))) (q (q (w 0x8f44af80730706 0xb4508800f1426 0x9941684073800e 0x179c2f489e503f6) (w 0x257c23984a30576 0xae415a8860812b 0x159404a807281b7 0x3e003802d001e)) (q (w 0x257c007817300e5 0x1c0f08007005a 0x66c13f8274800f 0xb615d805e801f) (w 0x1c6a02fc39d1775 0x1c284859311a2 0x25635e8b2880e7 0x8f425e84b70ada)))) (q (q (q (w 0x66c44e800e81d3 0x84439c400f80e6 0x22fc106848d0a32 0x1aec35b86551212) (w 0x58418740738342 0x8441168a0301e3 0xef4029410588f2 0x268400082ef0af6)) (q (w 0x9dc12d8269047a 0x744437860d05a2 0x1b04316827905a6 0x2cc49a82dd0b5a) (w 0x3c40b082170426 0x294c4f380ef1406 0x51c1bb8391073a 0x11e405a8a05020a))) (q (q (w 0xb9c3fb4115948e 0x13140d3801b019a 0x42558011005e 0x28140e8823d1342) (w 0x1b7c250856109b2 0xa0c40f886f0c16 0x1834517827704ea 0x84c2d6862d02fe)) (q (w 0x1c40828155042e 0x5640bd8a0301e2 0x142423c80b5022a 0x461268a47000e) (w 0x2e4c07882830e81 0x5cc2d383831396 0x1c168815902f6 0x28440ad8b928037))))) (q (q (q (q (w 0x179c5d084730226 0x9e4132897d14da 0xbe15a80070036 0x1c01781711425) (w 0x17dc3c6402f856a 0xbc3c88171020b 0xbe15a8a47000e 0x249c2598a53140d)) (q (w 0x14cc4b3854508f6 0x1e442fb878d131e 0xad40038195148e 0x1c4c18966822b) (w 0x2e720a6c011027f 0x129428b874716fa 0x15144dc8baf081e 0x284c28680010b3a))) (q (q (w 0x283c5088a3f00a6 0x119423784731742 0xad400381950896 0x44017814d148e) (w 0x179c51f8b42829f 0xad4523814f14aa 0xbc0a6822f02f6 0x120450240118022)) (q (w 0xa0c0a6c161005f 0x291c0058a03016a 0x128a0a9c001029f 0x81c10289570982) (w 0x77a0aec54100ea 0x3340a98171895e 0x1c0ca8a470342 0x19a43b6843e82a7)))) (q (q (q (w 0x255c2048aeb13fe 0x128c1ef805306ee 0x17c42a08b0f1656 0x255c46f41758506) (w 0x1d40ae817981de 0x2c501815300de 0x54e2f88541148e 0x5e403a80591405)) (q (w 0x5e60378541148e 0x280a0c2c17b0981 0x5e4251839d02ba 0x291c1038205030a) (w 0x40ba8a0482bb 0x20bacb0f0ace 0x5d40ac89b9005e 0x2d414181a1019a))) (q (q (w 0x17c40ae8007148e 0x12bc54c89d882eb 0x8c401780010ff2 0x6640038159048e) (w 0x51a0bcc1a1019a 0x13520c2c5530aaa 0x6ce51a818d863a 0x5740ba8179030a)) (q (w 0x6642f8828302a6 0x440d080cd016a 0x128a0a9c13f148e 0x534501415d8366) (w 0x27fa0a6c15d073a 0x14c1ef842d087e 0x9bc0d98b0f1656 0x2d6c2528517029a))))))) (q (q (q (q (q (q (w 0x68406680b50332 0x1c523813f0022 0x1eb449c8a04829b 0x2d40a6815d82e6) (w 0x291c0a9813f111e 0x31402f8a1a829b 0x5340378b5b0a2e 0x440d080cd000e)) (q (w 0x17e0a9813f148e 0x2d402f815d0309 0x291c09f8153111e 0x44f187f880bf) (w 0x3340cc800700be 0x4fc52380110342 0x5cc42187ac80bf 0x128a0a6c88f02b2))) (q (q (w 0xacc1e082d10ab2 0x24e454787ad04f2 0x8f4523816100e2 0x534523888f016a) (w 0x42798a05047a 0x6540d080cd02e2 0x291c003800b1406 0x181c058829c82bb)) (q (w 0x72c0e885c9031e 0x269c10585710ada 0x1a9c35086550c26 0x2c42c283648163) (w 0x4502823d094a 0x5f40cc824d16b6 0x207c447819f0336 0x684066817110de)))) (q (q (q (w 0xddc2ae8211032a 0x156c1c88a1b01de 0x2c008813f02ba 0x54c523800700be) (w 0x3a41eb859280bf 0x24544d382a10396 0xe0c0ad8a7d0c56 0x411e89591422)) (q (w 0x2ebc5098aa1095e 0x36c08a819b0342 0x5f402f84791702 0x142412680110332) (w 0x83a008c007148e 0x1b1c4958a011602 0x1c424588d10c5e 0x68400389cb0ea2))) (q (q (w 0x5ec05e405f975e 0x284c58689b900be 0x2e84239844b0b52 0x218429b85e908ca) (w 0x291c06d80070022 0x1c56d898e80bf 0x88c15c85a68163 0x44003805f0162)) (q (w 0x8f40a7814c80bf 0xd8c19681f70002 0x564059862f1212 0xa4450285ab05a2) (w 0xe44077807506ee 0x2c50182230abe 0x1c00886910a6a 0x2c6523805f08f2))))) (q (q (q (q (w 0x1d44196832f0165 0x88c2af837712fe 0x1d423c80070a6a 0x3bc05882b71406) (w 0x14d4005855f0722 0x17c23c86910446 0x4652380070022 0x72448484d30a3d)) (q (w 0x5845db85ad0c5e 0x33450183770342 0x2c2af80ef0eae 0x8a400385d71506) (w 0x291c05a801108f2 0x12c11e81dc8017 0x9ec43787d90426 0x1b0407885ad04ee))) (q (q (w 0x18340038509126a 0x672025c1550c5a 0x17c4437405f873a 0x664025407590e2) (w 0xd8c45384d50002 0x115448482e7019a 0x3bc029862f05ba 0xddc1c88b2b02aa)) (q (w 0x6940b08071030a 0x6a4163800b028e 0x8a402f8a03016a 0x291c00384790022) (w 0x33425787ee8017 0x2a3c22a80010462 0xe4413c80ef005e 0x5840a382d106ee)))) (q (q (q (w 0xbe23c805f1406 0x417389050095 0x3bc53f82dd06c6 0x1b3c27a83770722) (w 0x242427782e30352 0x1c40b081550c5e 0x11e4114805f1406 0x1c52380b50022)) (q (w 0x1bcc49c82aa8097 0x223c3d68a050c6a 0x9ec14186050c16 0x3c413a817f0426) (w 0x12c06681a10176 0x1424029802f02e6 0x183403a85410352 0x1c40aa862d145e))) (q (q (w 0x280c05a800b02c2 0x11e4008822900be 0x13bc1ff8a47000e 0x4452384790452) (w 0x135427d8a268017 0x6640dd801a805f 0x6e52380110016 0xc045ce808d05b9)) (q (w 0x124c017808905ce 0x291c008800b1262 0x112c3e9402f800e 0x2e8408983ad0866) (w 0x2a1a025c0010f2e 0xb9c0ea83f30746 0xbc029804b0fee 0x18ac31686b50036)))))) (q (q (q (q (q (w 0x284c0c9816102aa 0x4400580711262 0x1e4200dc007148e 0x28543a1402f820a) (w 0x272c0bd802d00aa 0x24c401781910036 0x291c00380110016 0x72c152800e8037)) (q (w 0x2554074891702fa 0x1d440788bc900e2 0x171c4ac81131422 0x272c108802f097e) (w 0x2e845098001047a 0x6e40e087f90f2e 0x291c00d82270326 0x1c008800b1262))) (q (q (w 0x12bc387894c801f 0x27d414e80010462 0xc2c31581c9122a 0xb1c05b807102aa) (w 0xbc50989cb02ce 0x3c15d8a110546 0x440058931148e 0x18c4594401b800e)) (q (w 0x159c00089f50cf2 0x6c0bd8055016e 0x3c15182bb1422 0x291c4988a13005e) (w 0x2c0088191000e 0x12ac2a484c4801f 0x181403d863512e2 0x14240e881cb1342)))) (q (q (q (w 0x6e11e81a1000e 0x1ec03b82151341 0x1f6400d820f11a6 0x9dc443881f10de) (w 0x28bc495827b0506 0x18b43178b930c1a 0x684594815b0202 0x25a4508401b9426)) (q (w 0x2c00881a90036 0x6e0078a47175e 0xba025c1e9080d 0x2c007804b0036) (w 0x24940038a470022 0xbb403983f68017 0x10c41ca87d4801f 0x46005807100fe))) (q (q (w 0x72445f82cf0fc1 0x1c13b8b910cd2 0x4ec090401b8342 0x192c0fa83291722) (w 0x12cc28e8a350392 0x1c29b85e9097e 0x2c307806b0572 0x11b458c89a2805f)) (q (w 0x233c594804d12c2 0x2d6c252856d0e36 0x411e802f022e 0x17042de85950bd2) (w 0x271429b8a150b02 0x183c003806b0572 0x2c1e780870052 0x171415785e6805f))))) (q (q (q (q (w 0x12e14482b50b46 0x2e6a02ac3f90c21 0x9dc0268199031a 0x1c6c467866d1652) (w 0x8f425284b30ada 0x16542ed800103be 0xa402a85810b7a 0xa340c883cf010e)) (q (w 0x2c307804b005e 0x2540264055800e 0x17a425282bb0ada 0x8f4307800703be) (w 0x10f202fc00b0052 0x129428b842d1522 0x14c000800b000e 0xe8c462811c80d7))) (q (q (w 0xfdc511843d05da 0x9dc33586b91452 0x1ac26781170342 0x17c1fc809b00a6) (w 0x16f42ca8001047a 0x21c014858107d2 0xbc1468191079e 0x1c005860f0096)) (q (w 0x23f4000405f80aa 0xf7c4a48231047a 0x13417281a10202 0x13e415182bb022e) (w 0x17c2e285e7064e 0x12c017828d00aa 0xa6005860f0052 0x2b9c42b85f51581)))) (q (q (q (w 0x1ae428c8a290faa 0x9dc334866b117e 0x136419385530342 0xa245b385c50152) (w 0x4049823d0696 0x14d400581870582 0x1c01483f900a6 0x1714146834a805f)) (q (w 0x1fc007404b8de2 0x12c2a987471586 0x26e43a280a90a2e 0x14d41fc8053005e) (w 0x2c0148187000e 0x564183895c801f 0x270c11686b0805f 0x894533404b9346))) (q (q (w 0x12c4ae8163005e 0x15ec1ef8421078a 0x2ca413b82490462 0x131437588cf0cda) (w 0x13642e1832709fe 0x3c1e780870582 0x12bc05481a1094a 0xa40c380070e8a)) (q (w 0x16fc2e2404b8016 0x6c008855e809b 0x14740ef823d03e2 0x12c05484b30002) (w 0x3c02684d909e2 0xa40c382c1000e 0x22542ad400f8016 0x68426a80a88023)))))))) (q (q (q (q (q (q (q (w 0xbc12289710332 0xb141168557063a 0x444f482e50422 0x3c2e083e90b7a) (w 0x2c1e78029030e 0x17a43d98a34801f 0x257c498808b0a66 0x2c0078033000e)) (q (w 0x169c11181de8023 0x3c019895f0a66 0x1c0f980070016 0x2c007803312be) (w 0x1e842fc87ac8037 0x10d2014c00f0016 0x2eac084829f1602 0xa8c12f844b163e))) (q (q (w 0x1b1437586130452 0x2a4c26c84c50dd2 0x257c0038533102a 0x25bc00d84a50342) (w 0xcc15d80290022 0xe7a014c00b001e 0x276c2cd89971376 0x8a407c86e50052)) (q (w 0x257c0038033102a 0x6c259800b001e 0x15145d340298022 0x6c25980290b4e) (w 0x257c01985330022 0x84003800b001e 0x6040be8586800f 0x4341af400b82fe)))) (q (q (q (w 0x8f41038840801f 0x2008c00711d6 0x15e4000401b878a 0xce2bd80008053) (w 0x12d2025c4af0001 0x1c24e404d8aca 0x17e003849880ab 0x16ea035c0070b71)) (q (w 0x1c2da4073800e 0x21e1df800080eb 0x2044c3cb0001 0x1c2a7408b8792) (w 0x256003854a811b 0x153204dc0070bb1 0x1c2ea40a9800e 0x2d600384968163))) (q (q (w 0x25e205bc5970001 0x28ac00040bb800e 0x3362b284b2817b 0x2e2a06dc0071349) (w 0x29a400040e9800e 0x3c60038aa881df 0x250a07cc00715b9 0x1c4884105800e)) (q (w 0x45600386d68213 0x29e208bc0071161 0x1c5a9411d800e 0x4ee00385ee8243) (w 0x2b1a09fc0071245 0x1c46b414d800e 0x54e003893e829f 0x20aec00716ed))))) (q (q (q (q (w 0x1c56f41679532 0x5d65e0800082e3 0x20bcc5651521 0x18dc00041858936) (w 0x6362618000830f 0x20cac0071175 0x18cc000419d8e3a 0x6ce00388c0834b)) (q (w 0x9020dcca6f0001 0x159447641c1800e 0x7260038ace838f 0x20eac3d10001) (w 0x2cbc00041dd9662 0x186003806083c3 0x20f4c007068d 0x1c37041f186c2))) (q (q (w 0x7d6003869283e7 0x12420fbc0070cb5 0x1c20e41f9800e 0x81600386be83f7) (w 0x2632104c00705e9 0x1c562420d800e 0x84e2b28b4a841f 0x1942063c0c70001)) (q (w 0x2d7c0004217800e 0x8a600386a2844b 0x230a117c00715d1 0x159404942398aca) (w 0x90641c80008127 0x1faa122c7150001 0x1c4754247800e 0x92e3fc80008493)))) (q (q (q (w 0x20ecc00703b1 0x1c33842518de2 0x976003864684b7 0x202dc00700b5) (w 0xd74000425f910a 0x3ce00380f284d3 0x28ea137c0071489 0x1c4124271800e)) (q (w 0xa2623a800084f7 0x2149c00715b1 0x26e4000429f92a6 0xa962b2856a8543) (w 0x2155c38b0001 0x159443642ad9622 0x1c29042af800e 0x1160038044856b))) (q (q (w 0x14c2160c00706f1 0x1c1a442c7800e 0x1e00385ec8597 0x2d72000c0850001) (w 0x201a042c153094e 0x2662166c8090366 0x1efc40342cf80de 0x8f407842dd9012)) (q (w 0xb8e0af87a685bf 0x47217ac23d01e5 0x5e217bc0330b02 0x1ad409f417994b2) (w 0xfbc13542ff9452 0x386070814c860f 0x4ea184c2310065 0x88c018430b919e)))))) (q (q (q (q (q (w 0x2d2018c2b90a72 0x37c48e40b5870a 0x88e49781a681bf 0x82a15cc01100b5) (w 0xa5c12a82b103d6 0x12a4516856c84ab 0xa6c03081cb061f 0x181c36e868304aa)) (q (w 0x52c08581a1033e 0xae40788277021e 0x184c3368655047a 0x95609f898b0276) (w 0x78217ec2fd02a9 0x63434f80c70182 0x6362c08308818f 0x29020f0c3770329))) (q (q (w 0xbfc42b88550506 0xc6e4c5813e8613 0x53a18ec5250109 0x2ee43b443218d12) (w 0xcbe0b287608653 0x1e0a199c06f14bd 0x1c405d433782c6 0xcfe3b3885b02ca)) (q (w 0x1d4c3b482cb0ee1 0xd1e3ac875b0eca 0x200c42f821b0ffd 0x195442e876310b6) (w 0x16a0e0c13b0382 0x2114401421b8226 0x268c0d08277047a 0x18340a78631067e)))) (q (q (q (w 0x1d5c02d433f827e 0x19b409d43498042 0x3b21a7c2750697 0xd5e1aa80eb12e6) (w 0x841adc1d304b5 0xb563fd82d905aa 0x46603e81190285 0xb5e16b82d913bd)) (q (w 0xb5616a82a11031 0xb5a1aec031131d 0xb563fd82d50636 0x132416bc8bf02a5) (w 0xb6416987e30342 0x22d2169c2d5102e 0x61401342d58096 0x28dc49040278096))) (q (q (w 0xc041ff88c885b3 0xd7e02581d48637 0x5421b0c4f309a9 0xf4c51143639512) (w 0x9d4020891e86cf 0x19b453a8a3d04ee 0x2b4a1bcc2d3119e 0xe06169844f089a)) (q (w 0xb9c180811500a5 0x58c51f88648707 0x10d41bb84ea8717 0xe5e26d8072871b) (w 0x2c4a16bc2d70989 0x24ec0a8439f85a6 0x249442f43ad84e6 0xece3d4890102be))))) (q (q (q (q (w 0x82123c24711cd 0xa8c14d43b783f2 0xefe0d08974877b 0xe021e1ca6300b5) (w 0x17c3648253062a 0x2284366806b00e6 0x4141d6862d0c52 0xb4c0e6406b82a2)) (q (w 0xf161698602839b 0x18221e3c2d30c0d 0xb4c23043c985a6 0xb8616982e08797) (w 0x251a1e6c2d30d0d 0xb4c2fe43d185a6 0xf86169860087af 0xea21a0c2d30681))) (q (q (w 0xb4c22d43a985a6 0x10e169804287c7 0x8da0f4c2d303d1 0xb4c4d0423785a6) (w 0x6c616981b087df 0x14ba1fdc2d308ad 0xb4c05543fd85a6 0xb2e16982ca8157)) (q (w 0x192022c2d30089 0xb4c1a9406585a6 0xb1e16982c686a7 0xd5a12ac2d304a9) (w 0x63407842d385a6 0x494081411d823a 0x63614b820a8207 0x121a14bc2fb08ed)))) (q (q (q (w 0x20436d435786ee 0xd140c443ff80de 0xd1e1a3876a880f 0x102639f8a3706dd) (w 0x11da205c0030e7d 0x2044118a770646 0x174a205c40b080e 0x11040a08a4707ca)) (q (w 0x13c1a2892508ce 0x5062058159080e 0x5041f2c9250ea1 0x50620380810816) (w 0x11145258a17052d 0xc8c1b64297868a 0xa5c4118a7705f6 0x101c04083450282))) (q (q (w 0x1b5455c804c8283 0xa5e1a2800305b2 0xd1c1ff81650e31 0x1954222807d05f2) (w 0xa5c06688b50276 0x257441183ab0e1a 0x101c02780810042 0xd140a080bd02b2)) (q (w 0xa5e23383e4809f 0xa5c220848f0945 0xd140ac8141009e 0x14a027c4070102) (w 0x13c03783a305fa 0x28e41a28449080e 0xd142008a4b142e 0xdb41bb81c08283))))))) (q (q (q (q (q (q (w 0x1b41dd80811642 0x111422582d9019a 0x13c0a08345017a 0xeec1d38021080e) (w 0x14a027c3450892 0x13c3fa82e70642 0xd1422484450746 0xd143ca8896809f)) (q (w 0x1d9a036c04f00ae 0x14fc3b488a50366 0xb9c063814f0c62 0xdd406288230bfe) (w 0x3fc1a280031692 0x12c402780570236 0x2072040c02100da 0x13c03684b1018e))) (q (q (w 0x137434c81b2818b 0x1ed416e81a10792 0x50617a880b100e 0x6ce02780ff02e1) (w 0x9da0e0c81d009d 0x1ec0d08141047e 0xae402d88071012 0x4fc517813b0cda)) (q (w 0x20406281c107e2 0x8401f835900da 0x200a01fc04f01fe 0x1e643ac815f0726) (w 0x3fc02d801100e2 0xd14010811b06e2 0xca008c04f00ae 0x23d41f68307117a)))) (q (q (q (w 0x208c5128649010e 0x28c449e811b0012 0x7c40ac800300ae 0xfc027805d068a) (w 0xc1c983e48007 0x13c02b83710236 0xe0d98011068a 0xf42004c01b0885)) (q (w 0x9cc06d823f07ae 0xfe2708b148023 0x1ad451185690065 0x9bc07c813f0462) (w 0x223c42383df07d2 0x694521404f948e 0x21ec0a6830912a2 0x176423883503b2))) (q (q (w 0x21ec0df82ff0541 0x1743d888891116 0x2954276844b10ae 0x13c1728399064e) (w 0x1dc4523888f0506 0xe2c0b08a4f108e 0x13e0ac89250f26 0x3c40a785691635)) (q (w 0xf4a02ec28304de 0x10400c831106aa 0x23c453a805501d2 0x18c408b86cd02c6) (w 0x1b60a786b91446 0xa72040c33903ad 0x2aa023c29b008e 0x15418b8013089e))))) (q (q (q (q (w 0x241c07680eb00be 0xeb4020866b0c4a 0x2ae0b18a8f04e6 0x154009811105a5) (w 0x3b40a888f100be 0x58c3128631120e 0x113c2b481088027 0xf5c17082430222)) (q (w 0x33c30e861f0cbe 0xc6400a80ad07ba 0x94c0b180ed01d6 0xc5400883fc815b) (w 0x1540888017089e 0x1b640a888f100be 0x2b431086270c52 0x23cc039827504a6))) (q (q (w 0x2ac009872d0cd6 0xa0c3bf401182c6 0x2b345c740139066 0x1e0c0a786310042) (w 0x3161d18af8815b 0x36e03482bf0291 0x53a022c0450109 0x37a042c2ed13ae)) (q (w 0x44c15c40dd81ba 0x1dec070879281bf 0x2582070c2a30576 0x38416841099312) (w 0x8a2070c783044e 0x186c0a588ab07aa 0x12541bf83850032 0x154426381f7007e)))) (q (q (q (w 0x45c39381a109b6 0x2a9a01fc13f145e 0x1e2c000879306ae 0x1e2a013c78d004e) (w 0x2afc196852302ea 0x1fc1bf87e5011a 0xfc3c480270efe 0x45c0a787090d4a)) (q (w 0x8443c1878707e2 0xbc3c682d10042 0x1e440708aed0566 0xfe4084815900c6) (w 0x58c249892d12ba 0x1e0c566877e804f 0x16a017c77b0042 0x23340e180a500de))) (q (q (w 0xcc1d18228807f 0x99413082590896 0x18c4017803f0522 0x1dec08982c9029e) (w 0x1e0c0ac82bb0512 0x24b4249895d00c6 0xbe013816307f2 0x23613282590065)) (q (w 0x1e343c484a516a9 0xfc3d88711030a 0x88c0468aed038a 0xb2419683a31592) (w 0x1dec0898a011706 0x9c4ae892d0212 0x1e0c017879308a2 0x1b14010849300c6)))))) (q (q (q (q (q (w 0x56409f8a2f029e 0xbe0b183f90f22 0x18c01780ad0efd 0x9c161849302c6) (w 0x8406f8b8e804f 0x124c0318783004e 0x28fc3c2402782c6 0xf5c25e8604805f)) (q (w 0x8f40e581d10ada 0x101451a403f82fe 0xa0c44540639656 0x72c0e883ee815b) (w 0x4ec309829d03f6 0x38638c827481bf 0x6c424831300a1 0x23436283a30116))) (q (q (w 0x98c40182df029e 0x22e02580e080a3 0x27ec159805105a1 0xbc43181090506) (w 0x146013815907f2 0x82c0f6829500c9 0x2cec28886ab0102 0x134438884a5104e)) (q (w 0x27b413a8719033e 0x18c432a866d0c26 0x9c40a7813b02a6 0x217442c880303a6) (w 0x7140dd828d0042 0x12c2040c1a904f2 0x8c442f81b911c6 0x21643e282710596)))) (q (q (q (w 0x386432885d0326 0x1f144f582cb10bd 0x426432885d10b2 0x424138823d01c1) (w 0x20416888030576 0x144010802702b2 0x19b404581b88103 0x4ec1418231047a)) (q (w 0x63a045c86304e2 0x151c29681f7046e 0x171442f85810162 0x21643e284d913d2) (w 0x1604058410990ca 0xa60ef80290a46 0x216c38c81090989 0x28bc01484a50096))) (q (q (w 0x219408b813f0e6a 0x8c411e823b0466 0x4ea084c1a90322 0xa820a0c7190b3e) (w 0x22c0848141038e 0x64c013802f0042 0x56416882bb0546 0x20402880271006)) (q (w 0x42638c834e8117 0x6ec40182df0496 0x2040458279038a 0x28fc010802700a2) (w 0x206084802080a3 0x4045c2cb10c9 0x1cc4045410990ba 0x217c42c87c510ba))))) (q (q (q (q (w 0x6c40e586048117 0x95411e82b903d2 0x944150850282a7 0x4ec0cf84e482eb) (w 0x218c045817502a6 0x1f14017828304fe 0x200c126802110b2 0x1f14084402f804e)) (q (w 0xa84401885f10b2 0x200c01782df0102 0x88451f89fb0566 0x494028822d044e) (w 0x2892013c021004e 0x2572013c027147e 0x16a013c027147e 0x9a017c2b9116e))) (q (q (w 0x48c1984027881a 0x36c35680b901ee 0xa1c2f487ed0402 0x114440888ff05a2) (w 0x2172028c44b1002 0x57c3d4408185c6 0x5941a3408b90be 0x4261f1818e81b7)) (q (w 0x200a091c1f70041 0x922092c85d048e 0x1bc091417581fe 0x12540f5809a8247) (w 0xf3404a80a9031e 0x6162c6852b0682 0xe1c1ed85cb0129 0xa0413e8075030a)))) (q (q (q (w 0x8244a287090e4e 0xaa03ac14d022e 0xae0688af1017e 0x2252011c02301cd) (w 0xac01180fd01aa 0xdc013809d014e 0xacc577828b044e 0x213a015c159056e)) (q (w 0x256221803305fe 0x4d419182e507be 0x9c0298b090046 0xadc1598aef044e) (w 0x304061809481cf 0x3f41e785af01ce 0xac09e81370262 0xadc577828b006e))) (q (q (w 0x14c0ac82bb0566 0x1aa4416402b804e 0x2434172848310e6 0x274c2c083e90896) (w 0x30405f81a704da 0x3f4116887d000a 0x25c1e7888101a6 0x2bbc0ac828705a2)) (q (w 0x16015888d00d2 0x120c17281db1059 0x20b201bc44b07ce 0x50c07f86ab06e6) (w 0xb9c0028695006e 0x53c31886b907ee 0x8b4047802110fa 0xa1c06982d10132))))))))) (q (q (q (q (q (q (q (q (w 0x564033806915de 0xac446802700a6 0x8e01180f4800b 0x244204838306e5) (w 0x296c01180fd006a 0x8c241882c8047 0x5a40a4844b146e 0x2bbc11680d310fa)) (q (w 0x9c0ac896105a2 0x8e002802b111a 0xde51b80fb0805 0x8840028159013d) (w 0x2234011828715de 0x2d6434a40678056 0x5141b2805705ce 0x53c439844b0d4a))) (q (q (w 0x21f4192888b0906 0xddc4668997105a 0x3dc19880a700de 0x2bbc110806701aa) (w 0x9e414782871102 0xac44681590046 0x88401b4023800a 0x9ac446828715de)) (q (w 0x34405c8169017e 0x56401580050046 0x140b1878a800b 0x8e2c78108800b) (w 0xb8c00281650ed1 0x141078808800b 0x140b8402b909e 0x15e00280e8806f)))) (q (q (q (w 0xdc033c0ff04b9 0x103441f802b000a 0x1f3403681148057 0xfe441f878b10d2) (w 0x8f403540378056 0x1f3400880ab0226 0x2204141800510d2 0x46015878b006e)) (q (w 0xc541aa85cf0795 0x23cc039805f07b2 0x18a41b188a10d9a 0x2e4c0a883fb0c5a) (w 0x1ae1418105075a 0x1e2c01b826f1101 0x45c310406d8056 0x6c430e80cf01d6))) (q (q (w 0x8400287cd00f6 0x1e2c01b88810506 0xb4a047c10b0056 0x9d432e805f002a) (w 0x188c30686cd01da 0x56141862d0c52 0x1b42c7858d011d 0x43c00a81551106)) (q (w 0x2204010801100d6 0x1e2c3e68869006e 0x274a047c0050056 0x2bf4236872901b2) (w 0x54194808f0576 0x1f3403580ff021e 0x2204010800510d2 0x4442787a7006e))))) (q (q (q (q (w 0x46404802b0f16 0x33c07880af03f5 0x8c2e7861f0396 0xf640db83cb05c2) (w 0x23cc039831706aa 0x3ac076865d00be 0xa0c31086cd0e4e 0x21a43e68427022e)) (q (w 0xdc4408021000a 0x44126802b0f16 0x1431489c0802b 0xe02011c015109e) (w 0x23cc039831905be 0x1c9c07686c900be 0x213c01186210d9a 0xa0c0028869002a))) (q (q (w 0xac3c580371102 0x464048011049a 0x1c842c8825301e1 0x1b440764015879a) (w 0x5418a831900aa 0xdc44082830412 0x21a4002802b0f16 0x4422f845d08b2)) (q (w 0x1e2c01b888104de 0x5600280e90056 0x3ac094812b13e9 0x19ac3328625122a) (w 0x5402b880915d6 0xdc44082830022 0x46002802b0f16 0xd9a00ac10d02e1)))) (q (q (q (w 0xc4400c804106aa 0x5c405d80e90d72 0xabc424814f022a 0x8e17f87c11096) (w 0x1902015c03710b9 0x212201bc1a3078e 0x136c03a40559146 0x17e1e486de80af)) (q (w 0x2b34403406b8956 0x7d44374073909a 0x2460888a72811f 0x231a04ac2cb109d) (w 0x16c1c1806f11c2 0x21c14f835e812f 0xdb2025c04b01de 0x1f6a04fc2fb071e))) (q (q (w 0x3fc00440ab88da 0x2607481710896 0x9da033c06702e1 0x19c02940b98532) (w 0x1ddc3738b0a817f 0x46c1a640c188ca 0x30e2338a0b02f2 0x22044438b41111d)) (q (w 0x34e1558a9e819f 0x141c01981930b5d 0xe0c51184d50746 0x8c413a81990d52) (w 0x4fc07886b90c1a 0x14a428840d9829e 0x7b428840e7839e 0x12ec05840eb839e)))))) (q (q (q (q (q (w 0x1bc0ab40ed897a 0xfca077c2e706e6 0x2161768085085e 0x3fc07aca9d0885) (w 0x3de233802700a6 0x1ff207dc38d07b5 0x2cd43ee40fd9576 0x4160bf81830f9a)) (q (w 0x53c31889c30041 0x6b40be80368213 0x249402e877a806f 0x46e07f8b74821b) (w 0x4a60108171041a 0xd4c074412b8212 0x12a40e8805e81d3 0x8e416381e90ada))) (q (q (w 0x8f43dc8829106a 0x2bca02fc13f1316 0xaec236888d057a 0x78c0d1805f0eae) (w 0xf840b586050c7e 0x9f4009801707ae 0x3fc08587c70502 0x5c407882770082)) (q (w 0x8f409f860d0176 0x20cc41487fd0f72 0x17e08484bf076e 0x209c033800900a5) (w 0x424095805f076e 0x42c01b827680bf 0x14a01bc23d15d6 0xfe405f406787f2)))) (q (q (q (w 0x4ac02f83b7104e 0x78402a405f8212 0x4ae180831b06e6 0x6402e80370ef5) (w 0x53c35c892507ee 0x2504020813f0c1a 0xde01180528033 0x268c1fb82e711d1)) (q (w 0x4ac02980370032 0x5c431886b900de 0x17c25f814f0176 0x1341ca89b68033) (w 0x271c18d83730ec6 0x2ec180806f00e2 0x2ec1678194806f 0xc04010803700bb))) (q (q (w 0xe0c02e403780be 0x11ac06a811e80bb 0x192403082710f42 0x1d8c42e823d0202) (w 0x47e07f8a9b1006 0xe8c1c88267068d 0xe0c511837311d2 0x1c407f8a9b023e)) (q (w 0x2ec0b886b900de 0xdc029805f029e 0x17a00cc0210032 0x6600c803780ba) (w 0x4ac0298a470045 0x17c05d817100de 0x168432440238032 0x1843b188650546))))) (q (q (q (q (w 0x8411e8071058e 0xac40187c510b2 0x291c00c406180de 0x47c02e8060823f) (w 0x5c403780ff1536 0x17c00c80230176 0x21740cb835a8033 0xea454d832d0dbe)) (q (w 0x1bc03d80ff0312 0xc2c3e28a3d14ea 0x6402f84bf0042 0xd1a011c0bf00a6) (w 0xdcc47483910556 0x3fc54d80618706 0x28f453a806f00e2 0x64010805300be))) (q (q (w 0x8c401411f8616 0x472011c0bf023e 0x2443180dd1356 0x6c5568a3f0006) (w 0x26011805f0032 0xe0c0cc86cb0411 0x24943c189750506 0xdc424813f0c1a)) (q (w 0x2402f820f10aa 0x94c00b83fc8013 0x1dec07c826f12ea 0x5c43068041124a) (w 0xdc401813f0176 0x2600c8009101e 0x1a2c12d83c91165 0x5e0a689f903a6)))) (q (q (q (w 0x42c00b8a470055 0x1294134401b865a 0x81c324825b010e 0x6c1bc87591012) (w 0x3fc0c48a9b065a 0x1bc020807b00e2 0x12fc05d81710276 0x64004802100be)) (q (w 0x15200cc00900ce 0x17c0b88a4700ba 0x2202004c0190012 0x5cc0df401996f6) (w 0x135a00dc391124a 0x1409240238706 0x664011402b91ce 0x4fc306804d0cb2))) (q (q (w 0xe0c0d780748047 0x203c40588111006 0x2401188050f6a 0x3fc04b4037809a) (w 0x5941d1875915fa 0x8c4018a230f7a 0x53c35c804d006e 0xde004802700a6)) (q (w 0x9bc02ec9250ef5 0x8c40788110b06 0x240ac80370182 0x19640cc84d6806f) (w 0x2002033c04d00bf 0xe0c033809785fe 0x9c029813f0c1a 0x5d201bc0370012))))))) (q (q (q (q (q (q (w 0xec412b8a19007e 0x15b40cf819b0746 0x18344c586590ae2 0x19e11e813f01e2) (w 0xda060c0830425 0x183402f4037825a 0x57c0a9405f827e 0x1d342b6884904ae)) (q (w 0x67c0cd805f094a 0x8f432c8aeb02fa 0x4fc4c582a50c1a 0x376004802700a6) (w 0x3e60a786b90141 0x95c15c810302a5 0x3e402f84a50ada 0x2bac0be819f0336))) (q (q (w 0xa94306823d0cb2 0x9c029813f1316 0x9c02980970012 0xde01080370012) (w 0x8c45a84a500cd 0x84004802700a6 0x9420a88c88047 0x961c184d7037a)) (q (w 0x27c5b180c11231 0x1d64012804d0686 0x200c5c787bd02ca 0xdc21380090046) (w 0x372011c037148e 0x25c01180210706 0x8c004802700a6 0x172011c037148e)))) (q (q (q (w 0xfa012c75902c2 0x262c10588e70952 0xde09d8655027e 0x84410183bd05a1) (w 0x12a412b856c807f 0x1b7c01f88e7006e 0x19640cf819b0752 0x195430982790016)) (q (w 0x52c085860d1316 0xbc09f813b01e2 0x240ac84bf047a 0xd441e940378046) (w 0x120c17482ef1446 0x1240a786b9022a 0x53c35280498fca 0x22dc401802f009b))) (q (q (w 0x20143da87fd1016 0x240138053006e 0x14a011c0210046 0xdc0118027021a) (w 0x291c01b880f0012 0xc3a011c0210046 0xea40e583c70dbe 0xcec023829b0216)) (q (w 0x4fc4c5823d040a 0x67c0be813b0c26 0xae40a5818c805f 0x84017c03f005e) (w 0x195430982790cb2 0x4fc09d80f10c1a 0xcda01bc23d02b2 0x1543e18981152a))))) (q (q (q (q (w 0x2201fc1590226 0x46201bc4bf006e 0x26143db80d106d2 0xe6c00183950456) (w 0x1ae407a4047845a 0x3fc116839b00fa 0x1d6402387fd0d56 0x53c318815902ca)) (q (w 0x2e3c010802700a6 0x8c01b88030f7a 0xdc02980970012 0xba02ec009004e) (w 0x4ec309865502b2 0x196411e80f104f2 0x13b2017c13f0c1a 0x56c3ac8799073a))) (q (q (w 0x17e492877b02c2 0xdc011805d012e 0x8e004802700a6 0x564012822d054d) (w 0x20c0c581bc806f 0x21c190864905ce 0xc0c384430746 0x22341438ada80bb)) (q (w 0x29c09e806905a2 0x4e400e40398072 0x88c11884d50196 0x7613c82c301e2) (w 0xda409e803b014d 0xe4071801d05a2 0x29ac04181bd0316 0xbec154809f071e)))) (q (q (q (w 0x76001807d08d6 0xcc4098893705a1 0xa4201cc035013a 0x2dc00b806d01c2) (w 0xa24019823b0b02 0xb0c04688bd01e2 0x1442e403384f2 0xb4415182930077)) (q (w 0x62c19680390066 0x21c02581d5087e 0x1bc03d80770c92 0x61c02e80ff00b6) (w 0x14c0ac84bf003a 0x840018009004e 0x35c00f401d8046 0x7540c58adb130a))) (q (q (w 0x1924043846b030e 0x884162802b00de 0x7432a8211044e 0x8400180090276) (w 0x9ca00ec02305aa 0xfbc03281b10146 0x1e8c0d58215033e 0x43c005820b1352)) (q (w 0x4fc306814b0202 0x74c09d86130caa 0x12945a08a64803f 0x8c4324816704be) (w 0x7c02d80f300de 0x8400e808b0102 0x8c16a814d13f2 0x2ac00b401d8012)))))) (q (q (q (q (q (w 0x26c40cf800501b6 0x43c085802b0db6 0x195401080ff0296 0x5a002c8230276) (w 0xa2411d8897065a 0x1da41a380f30576 0x1bc03d807700e2 0x74411800500b6)) (q (w 0x2425f802105aa 0x212c04a40058046 0x44c3f9899f0016 0xe0c1ba401d8296) (w 0x3cc11d8017065a 0x1dc03d806f097e 0x9e4139403380b6 0x8540cf82d107de))) (q (q (w 0x212c15d82110432 0x1fcc00e802b1352 0x5640a58113021e 0x4ec32a813f0c1a) (w 0x14019804b8076 0x2401d80230042 0x1944fe803280cb 0x8c01080050076)) (q (w 0xdac0de40058012 0xa8400240658106 0xcbc02a40058046 0x2a7422440678226) (w 0x26a40cf8017065a 0x3fc0a5810f0216 0x19540a786b90076 0x1b601380530276)))) (q (q (q (w 0x41441482cb1069 0x1b4040c3c30d56 0x1b60a786310076 0x1114236801f0115) (w 0x26a40cf8017065a 0x3fc0a5810f0216 0x2bca045c13b0caa 0x19f444682b103c6)) (q (w 0x57c0b183d70efe 0x1ee415182330476 0x3cc59d807b00ee 0xd2402d86ab0526) (w 0x1b42e380010116 0x840028023097e 0x240a786310076 0x18c400e808080db))) (q (q (w 0x12c4fe4081829e 0x65c0f180c88097 0x19f436f888d0562 0x58c1eb83c90efe) (w 0xa8c119823b02be 0x2cec03d80770f72 0x16c355829301e6 0x171c000804b0692)) (q (w 0x18c44fc806d0102 0xec0a7814d03a6 0x140118009097e 0x9c0d2406d8042) (w 0x8c03680050012 0x2d8c043847c800b 0xcb401e8449088a 0x42c4d4819f002e))))) (q (q (q (q (w 0x12fc07f814b021e 0xf609d86550076 0x5c19680a106e9 0x1bc03d80770476) (w 0x53c35c805b01e6 0x674108897a80db 0x3fc0a5803d0056 0x8c01084bf00da)) (q (w 0x4ec32a803b000a 0xf6004802700a6 0x67c01f81e307dd 0x212c11682c70356) (w 0x267c005802b1352 0x44c08789fd00ce 0x4ec32a803b0296 0x8b4115803f0062))) (q (q (w 0xf401989fd00ce 0xec01080050046 0xd8417240318012 0x11241fb808705ce) (w 0x6640cf8017065a 0x52c087810b1352 0x1ae401d84bf01fe 0x14c09d8655029e)) (q (w 0xe43894033804e 0x1e6c3bf832d16c6 0x58c116839b002e 0x1ec03b823b02be) (w 0x1aac0378b3b0eae 0x12fc019805b01e6 0x14011802102b2 0x240a786310076)))) (q (q (q (w 0x65c07540338062 0xea432b86df043e 0x5940d5819f0362 0x154005802b1352) (w 0x4ec32a803b0296 0xbda015c14d13f2 0xa3c4198a230746 0x8b4168877f04f2)) (q (w 0x1d5c151823102c6 0xa4c07986ab1676 0xc4019802b00b6 0xec0a786310d72) (w 0x9c0298159097e 0x142a080230012 0x1601182a10042 0x27c1968b1d00c9))) (q (q (w 0x11b403e86491022 0x53402e89f908d6 0x23fc0a4402b9012 0x26421d80d5090e) (w 0xdd41bb88cd0422 0xc144c280830072 0x109c404802b1232 0x9c02680528057)) (q (w 0x1440187b5100a 0x1ff445b805b0012 0x9c02981590056 0x1d645c787bd0046) (w 0x84002880302ca 0xe8c08e402b8012 0x203c03a8a230b66 0x1ae440187b5100a)))))))) (q (q (q (q (q (w 0xc60138053029e 0xb4426c82110151 0xa8c018828f0b8a 0x11440e4809b0b02) (w 0x2e3c01181590a4a 0x1cd438480051006 0x1352018c009022e 0x29c111832b0706)) (q (w 0xf6c07e88cd130a 0x1a41478051101e 0xa2412089610442 0x204447f8001111a) (w 0x202c01588010062 0x1d64011802702b2 0x200c3de8b8f02ca 0x600480051012))) (q (q (w 0x11c03e822505c9 0x2aba015c22d0736 0x2443554031872a 0x1ff416082e905de) (w 0x1ae41738a230062 0x53c08a86cd0c62 0x40158801022e 0x8c013805302b2)) (q (w 0x2e3c3de87b5100a 0x2440181650eb2 0x8c1508021000a 0x2d041be80ce8003) (w 0xe840278019094a 0xe0c4928a4701b2 0x27e4010815901a6 0x160138053029a)))) (q (q (q (w 0x16c037807100c1 0x128a00cc021003a 0x1400c82ab05e6 0x4011800902b2) (w 0xecc00f8ad0800b 0x5641a480ff1416 0xb2c57f40198042 0x23c02781050d56)) (q (w 0x119423383b30df2 0x641228a47124a 0x45c39380210046 0x24000814f0c62) (w 0x1aac4164019800a 0x53c318801d0102 0x25a44fe8348803b 0x1be200fc00102ee))) (q (q (w 0xb4015c9fd0d56 0x1400c801d003e 0x564010814f0c62 0x8c15080010012) (w 0x1d0c5a382e4800b 0x660ac8391043a 0x1ddc48d800d05c9 0x7e4928000803b)) (q (w 0x7bc4f3821b1499 0x291c01383c11326 0xb448d403182b2 0x7400f802b0062) (w 0x8400c814f0c62 0x14011800902b2 0x1601182a10002 0xdb429284a51359))))) (q (q (q (w 0xbcc1c18811037a 0x941da8393130a 0x5344fc80051012 0x204200cc0010012) (w 0x112c2328127143a 0x56450588fb0f32 0xe94511401d81fe 0x4441bd8303073e)) (q (w 0x20040078abf066a 0x1ff445b86ab003a 0x1ed440280210032 0x45c39a80051012) (w 0x1b1435c86a50c62 0x9c0298001029e 0xa84002880b0012 0x11cc48d400f8046))) (q (w 0xddc251874305ca 0x22dc3558abf13fa 0x8440487fd1002 0xa840a786310d4a) (w 0x14007805f006e 0x240ac80230002 0x16008885c8003 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,14698537099),(2,15705309290),(3,85771571028000),(5,3154403342),(6,70730462468694406227099762),(9,1117005967486730297),(10,6107168787),(11,2312459644815036283742985773989894),(13,614091105900270054031100600477),(16,46),(18,123704722276385),(19,1761313),(20,940905462587521425004127207484),(23,517970036200431649),(27,1085491219146424353),(33,411077715827796721407849408258558233034758),(34,20605366676720917908702815054700265506),(36,6774604612295260968113138724724750),(37,594281949282553149937693237275),(41,1753174),(42,123159932829723),(43,309521583996816497659384971297),(44,132506251952273),(45,213006),(49,132506252402848),(53,34458297014635613919461382),(57,10552573557929771917359),(60,123708950847630),(66,103366958016205378753355790),(68,120410684416114),(69,344405636707665275914637310105654007177243),(73,136905372278899),(75,119854485659706),(86,66528037625881),(88,1711436585663037500),(89,157235464757280),(90,1585329197751697485),(92,1396148322963865627),(93,262158),(94,986406529451376754),(95,120410885333024),(97,579423948543549079409344618611),(98,8670956116774759931987),(99,124259512541298),(102,15436898419),(105,76473192180282117944770674),(111,30225359365392793736527878),(114,13577312604388663763017),(115,13356005718149585920045),(116,14315123814493770547232),(118,208915598712892),(119,1288143856529367066),(121,481917599077490714),(123,12618586376740551270427),(125,7018226289886809605349522243543066),(130,138554169499683),(131,139104060399773),(132,14631419936),(138,712774),(139,413),(141,123709756252187),(144,113652309244507547402813512),(145,9597411376),(148,123709756653600),(150,15772377295),(151,1360149213027319825),(153,1058466322848489614),(157,432),(159,420),(160,1035951066040385583),(163,1085491219214500000),(166,416),(167,428),(174,113652751979878864227467348),(182,1135039612953690313),(184,262170),(197,124804368777350),(199,14905419600110310195234),(203,194621209362531),(216,1751932692922064902),(218,1612345298024603689),(220,9298276030114096889970),(223,5030617005654120920731282910216344),(230,264949393471234821048244518918),(236,6912925775),(238,1049459124130234482),(239,129758144512172),(243,103365905481785),(249,26391433527334),(251,56628070440974),(252,5301985312),(253,32989308600346),(254,66496823744058005491155082),(255,124258908258418),(262,113260167028768),(263,6107389984),(267,56628003291150),(279,981897978128588832),(283,1823983689890152463),(289,11289920815357093109778),(302,986372987299749920),(317,119860592492576),(329,481918149437284378),(339,1085491219147391136),(342,71032472535644278411550834),(346,7674777839166848057376),(355,37782879916581337239511074),(357,37783101309057959738073122),(358,8634112117636982063142),(363,57181517660198),(365,12027736546106740891654),(366,108207494967626950399967279),(378,517972784979501082),(398,4612203994514123972650),(400,5839142982),(409,644065330356371515),(414,12175256455500821782538),(415,8486511200079356780591),(419,9298240005712707444752),(420,13825605658),(421,311),(425,14315123814493904920648),(430,139104396075234),(448,2515308503280075556285756197109812),(452,1085481323206942862),(459,1693419987928932408),(468,1842004685469474822),(474,123709823770769),(476,12470525977662262501394),(479,1396182411850932249),(481,1080977167783157786),(482,1787947744971800582),(487,2039961),(491,1751918947952836614),(496,1769933346462318598),(498,123705528287265),(503,30225322435874200030887942),(506,6936839130323467262968684970328070),(507,22951944262),(510,34456525915544701768908806),(538,1558296054712582170),(540,157244793782304),(578,1035951069798907937),(600,15705358563),(630,1013430326641533073),(731,13208332681419566997551),(767,8486466158039661658246),(774,3449143),(777,3547451),(792,3514655),(810,3547439),(812,170432020308006),(817,10470252679),(822,3547447),(850,3514703),(853,157235464757274),(854,76472675437228434505547921),(856,1085497266461343889),(860,3514711),(866,3514715),(873,1612398074918617126),(901,12766128769493858074652),(908,1035951066040360999),(931,1035945575999725770),(935,1116976280135737360),(936,85772108693537),(939,113259361722383),(955,1139543211977171104),(984,132506722099345),(989,11585037213481465954351),(990,85768417001505),(999,131951865233435),(1014,98967590600762),(1016,9298244509318241452204),(1017,131956025983003),(1023,11142315362309506465839),(1053,1080943082922696719),(1054,94909975115782900746747951),(1101,79170139275279),(1106,1035907082286850064),(1109,1693419988130340967),(1110,126458467762203),(1114,129207784661199),(1115,113253590360079),(1129,1360143715536330794),(1135,121509995208846),(1140,1013423728900579470),(1148,136905372803284),(1151,103914385932346),(1170,1843353),(1184,136354072559643),(1200,101166680875153),(1202,13208413754460270542886),(1210,170432422789145),(1211,126454307012635),(1225,74961702814824861019668632),(1226,1035947767102824487),(1233,1288149349859450912),(1236,11142315338119445266446),(1242,13355929156955920621615),(1251,1058466322848465038),(1262,11326751249810657181730),(1268,1121528813937164464),(1269,9298280541963685331113),(1276,3416427),(1278,14631010331),(1280,1558296054712582203),(1292,1058466323049865370),(1297,22951944274),(1303,3449191),(1310,157236001505294),(1311,1843415),(1315,2040033),(1316,119860592492571),(1318,981868291314892833),(1322,123709823721632),(1328,132506990739601),(1338,157236001505306),(1341,1612398074985766950),(1342,157234122457117),(1357,1058466322848104590),(1358,22952960087),(1359,1139534415481405600),(1367,1053962173532463302),(1369,843815),(1386,100949475365906288218857486),(1402,1035941169227751463),(1415,1085491220020101280),(1425,123709756670109),(1427,1630433370859986986),(1429,1085491220020125856),(1435,170428262039571),(1437,1008919572671488015),(1474,1080990361922691111),(1479,83569393745953),(1482,132505043869801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209567 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x68443382c710f5 0x183411e827702fa 0x1ab429d4009827e 0x4bc23681070ece) (w 0x4045c281a10f4a 0x8f417a827701fe 0x195409f860d03a6 0x2600080090276)) (q (w 0x1e94097816f0ecd 0x9dc0808b850342 0x74c004823d05ea 0x195409f860d000a) (w 0x1962004c0010276 0x9da007c02f0342 0x2411e87bb132a 0x4fc09d860d0c26))) (q (q (w 0x21ea004c0050002 0x21c2008c8670596 0x9dc14a83ef01da 0x1ffc0d08219042a) (w 0x6608781050022 0x1400c825d10bd 0x4fc30681170e6a 0x29d407f813b0caa)) (q (w 0x53c3188a3d00f6 0x2c9c22240198042 0xfba00ec46d020e 0x1f3c00fc219042a) (w 0x1e8c3ff81a104ee 0x1ec00c801d0f4a 0x28f453e80ff021e 0x14c00281d314ea)))) (q (q (q (w 0x18c40108009018e 0x195409f860d029e 0x12c40a689f90276 0x4443a40198002) (w 0x74c10b800b0023 0x8440f382748047 0x44015c7ff0342 0x3cc14981810546)) (q (w 0x4fc30680230296 0x460ac813b0caa 0x74c0a582170115 0xfdc16d833c8047) (w 0xac34e8697002e 0x8ec15183c507c2 0xa4c03d80770302 0x8c355805b01e6))) (q (q (w 0x195400c81590022 0x4ec31886b90c1a 0x31c029814f027e 0x1400084b1084e) (w 0x7a00cc0210012 0x85c425827700f6 0x43c3f987ff0342 0x18340e988ad0226)) (q (w 0x5c409d8655027e 0x6401080050002 0x26d429382b08047 0x216c43a819702be) (w 0x8dc01586dd0d06 0x183432a89f90b8e 0x604119823b0546 0x4ec0a6801100b6))))) (q (q (q (q (w 0x12c0798293027e 0x2400c802302b2 0x2600280010042 0x660378a9b104d) (w 0x8e0fc8af504ed 0xb614c801f11a5 0x8c4158829105e 0x7e4037807b1536)) (q (w 0x183407f810f0176 0xbe09d8655027e 0x1ec016403182e2 0x265442580bb04ee) (w 0x44c08788ad0fe6 0x4ec32a813f0c1a 0x60c035402d8002 0xc401681708067))) (q (q (w 0xc600080210012 0x5c4000802f0059 0x841a5800e805b 0x21d4024882a805f) (w 0xc8201cc8670f92 0x17fc1738663018a 0xd0c54d8133138e 0x68405c82168077)) (q (w 0x1a9401c8052807b 0x52c0008027029e 0x20c044818a8073 0x22d40018a9b1432) (w 0x52c01e87670072 0x24017816501fe 0xc409f860d0042 0x136c14240398002)))) (q (q (q (w 0xcc33784c5036a 0x9d459b8233046e 0x20ac3dc8af504ee 0x4fc517860d0786) (w 0x1ec0a786310d56 0xec01fc05b00ee 0x8401c805b00de 0x242848163005e)) (q (w 0xc401380530002 0xee00780208073 0x271a023c14b0079 0x1dc59d80330da6) (w 0x11c02d806f00f6 0x840a087190476 0x4fc3068a2f005e 0x24284803910b6))) (q (q (w 0xc201cc0310002 0xf40104049805e 0x183401c814b115a 0x12e0008031027e) (w 0x1c841a984e702b9 0x3ec11b83d708a2 0x288c17383af074a 0x21341e78879022a)) (q (w 0x219c3e48875090a 0x1b1435c81170e4e 0x1dc03d806f029e 0x136013805300b6) (w 0xfbc027c1eb0085 0xb5c0da84b901be 0x2cdc0c082330066 0x1340d0827704ea)))))) (q (q (q (q (q (w 0x8401f807b00ee 0x1954024804b00b6 0x4fc09d860d145e 0xe400080090a12) (w 0xfba018c03102c6 0x7cc01981cb036a 0x1dc00f823b04ea 0x840a0871900f6)) (q (w 0x12402d860d145e 0x216c42f8055027e 0x142401c803110b2 0xc32004c0010012) (w 0x4cc4e382e5055a 0xb1c00e887a8063 0x26540d0886712ee 0x3fc089827702fa))) (q (q (w 0x18340e982f5047a 0x40a689f9027e 0xfe06380be8073 0x53c31884b11346) (w 0x12601080390002 0x18c4059803f1491 0xad201cc039029e 0xe41ca86b10a46)) (q (w 0x1240b8822d03a6 0x1401080010962 0x22d44ca40398012 0x1834010802304ee) (w 0x8f40668113027e 0x8e000803902e2 0x77428b8a610ead 0x1bc06380bd1536)))) (q (q (q (w 0x1d845ca84c4807f 0x1264568a49132a 0x1ec0388033007e 0x409f80bb145e) (w 0xfe07f81f90a12 0xcc024825d00a5 0x2ec517807b00e2 0x7e42848001027e)) (q (w 0x43c085803f01fe 0xe401180210226 0x14f2011c1710012 0x9e410886b112c2) (w 0x9d43ff801d0ec6 0x2cec03881d30e32 0x84306865513f2 0x4fc09d814d0176))) (q (q (w 0x442d8009000a 0x3fc02a81010f42 0x6405d40398046 0x15401c802103f2) (w 0x660b8802301fe 0x65c0734023805e 0x21ec32b86df043e 0x67c00e81b10752)) (q (w 0x26a44bb88ad0336 0x52c023800b0416 0x4fc30681d301fe 0x5344fc813b0caa) (w 0xcb41c4401d8002 0xac00b87671056 0xa8c037807b00ee 0xa4c02d86ab0476))))) (q (q (q (q (w 0x183432a801d01e6 0x53c09f813b0c62 0x242a080050042 0x640b2800102b2) (w 0x23e44f440178046 0x76116828f082a 0x1bb435783b90241 0xbbc17481b10752)) (q (w 0x20aa01cc10b0226 0x288c1d180391432 0x1d9c00e8879022a 0x18340238485115a) (w 0x4fc00587270d72 0x14c2a08117029e 0x40108165004e 0x3fc0048023002e))) (q (q (w 0x37a005c0190296 0x9e40da82d10546 0x8b459b82750066 0x1d5c415882915ea) (w 0x7609f8a2f0c1a 0x29418f80350619 0x8b41ca87b106e6 0x9c0ac84850ece)) (q (w 0x63c02780de806b 0x6d416b82370972 0x9d401981810466 0xd40d08b3704ee) (w 0x1fc03d8077003a 0x1834517865500de 0x56409f813b00b6 0x1424010800b003b)))) (q (q (q (w 0x40b28023002e 0x7ea005c0190012 0x74c023802b0546 0x4ec010860d0caa) (w 0x216c0ac8005027e 0x841a58046800b 0x400c800b10b6 0x8f4038801c802f)) (q (w 0x5c010814100b6 0x6400580050a12 0x112002c0090002 0x8d40e64009863a) (w 0x2ec13b807b047e 0x137c004813f0c1a 0x1ed440282dd059a 0x68409f8a2f1012))) (q (q (w 0xff2005c001100e 0x9d403d8077049e 0x5e0b880bb04ee 0x201c01081a10016) (w 0x202c000813f0c1a 0x2a740ff400b800a 0x1ae425882770462 0x409f860d029e)) (q (w 0x2acc005802700a6 0x660028001100e 0x8d400482f10399 0x9dc16684df047e) (w 0x1ed440281a105ba 0x28bc3068809100e 0x14c00c8021027e 0x14405800b004e))))))) (q (q (q (q (q (q (w 0x68400b40098002 0x1409f860d100e 0x1d62005c0210002 0x22dc03884d90f62) (w 0x2ec010800105ba 0x1409f8a2f0016 0xb740dc40178012 0x1fb43f889eb09b2)) (q (w 0x258416882b30576 0x9dc13a823104f2 0x1d64010822d0342 0x5c0ac81650f7a) (w 0x4fc3068a2f0012 0x200c00088070962 0x8644ee4009800a 0x85c0fb824303ca))) (q (q (w 0x2d200bc14b015e 0x22ac1fa82eb0702 0x203c400805712ca 0x1ec45b83cf0062) (w 0x5c02d806f00ee 0x68413b8275049e 0x2440387b5100a 0x2c0138053171e)) (q (w 0x1c9c366880b1006 0x18340a786b9022e 0x4002813f145e 0x2e543fe40178042) (w 0xa425285b7098a 0x258416882a311fe 0x9dc13a823104f2 0x4fc39a860d145e)))) (q (q (q (w 0x8b401081a1022e 0x5943de8759002e 0x2c0ac802700a6 0x144018001100e) (w 0x394074400b8012 0x202c40281df0a46 0x9e44b081170e12 0xcfc03d827507ae)) (q (w 0x10e400a80210342 0x201c3da8a9b1002 0x2c06680091006 0x4fc306814f0c62) (w 0x2ec020806f01fe 0x56000800502e2 0x5400bc8b70041 0x25a00ac0050176))) (q (q (w 0x2c0668009116a 0x5401380530002 0x5c56a4019800a 0x9c02980190ffa) (w 0x202c0a786a5002a 0x144018001100e 0x136453d8372802b 0x1c43ac87b1072a)) (q (w 0x1bc01081a1116e 0x201c09f8a2f0176 0x5e00a80050002 0x1fb42c18093101d) (w 0xa8c15985230162 0x9e44b082d103be 0x4fc39a860d04ea 0x8b40d08811022e))))) (q (q (q (q (w 0x1ef43ac802106ba 0x5400b815902ca 0x201c004800b019a 0x1600288030002) (w 0x2640780ad0ef5 0x201c0028a47124a 0x1e0a005c80b0002 0x1fcc4568941015a)) (q (w 0x2a00ac171041e 0x12005c021005a 0x4c1cb40178252 0x4e417882b1066) (w 0x66002812d0251 0x128c108812311bd 0x22b41c88173028e 0x5c4002800113fa))) (q (q (w 0x422005c00b0032 0x14a005c00b0032 0x2a00cc027012e 0x2c0968019005e) (w 0x201c0ec87fc8033 0xec000802700a6 0x2c00c813b0cda 0x1dec4ba880e8033)) (q (w 0x844928a470342 0x14403813b0cda 0x2494526401d8002 0x3bc023884c8047) (w 0x112c19683f71402 0x14c1c983b50e8e 0x10c06f4029804e 0xcc127801f036a)))) (q (q (q (w 0x229459b827504ee 0x20ec3b387650ea6 0x16c03b807b00e2 0x8401480230226) (w 0x1b1432a866d145e 0x4ec09f86310d72 0x740968509029e 0x4002800b0032)) (q (w 0xcb41998a4c8033 0x2494116844b11be 0xa9c01b84a30e8e 0x409680190722) (w 0x2c0138159000a 0x1aac07b89768033 0x2494523801303b2 0x1ae43188053000a))) (q (q (w 0x9c08b8727029e 0x2c010801d8002 0x46c02d401f8032 0x8402c87570ea2) (w 0x564002801f124a 0x1ca00fc0190016 0x18c4492801303b2 0x291c08b8727029e)) (q (w 0x7c02980050027 0x400580270032 0x11c40040298042 0x19b44568a49010a) (w 0x53c09d805b0d72 0xa402c80210eae 0x5640028019003e 0x2c01380530002)))))) (q (q (q (q (q (w 0x5c407f81fc8017 0x29541da842307d6 0x119c4928a47147e 0xe001800502e6) (w 0x2ec003806f00f1 0xe0108003000a 0x441a381610f15 0x19b4012800f01a6)) (q (w 0x400580050276 0xefc3bd400782b2 0x1bc41e8977007a 0x23a454f84ed01de) (w 0x45417380070726 0x9c0298925148e 0x53c318800302b2 0x1409d86130cda))) (q (q (w 0x1e01080010016 0x84003801d002e 0x1ddc0b68992800f 0xe444928063148e) (w 0x5ec3a88002801f 0x2c1c88b23001e 0xe0028007124a 0x295458780c30019)) (q (w 0x1c0b984671656 0x360058003000a 0x34001820d0041 0x56402c87508007) (w 0x1c492800d0006 0x244054003800a 0xe4c0df4007900e 0x1d3c13a400982e6)))) (q (q (q (w 0x16c0108071114a 0x5400480230226 0x28fc09d866d000e 0xc0028a47124a) (w 0x5c2004c00b0002 0x24001800d93fa 0x24940ad8782801f 0xdbc19684350e16)) (q (w 0xed4225811505ce 0x27f402d806f0726 0x53c36280530006 0x3c1f28005004e) (w 0x1a004c0050012 0xc4928a47002a 0x82003c001000a 0x400480030026))) (q (q (w 0x14003802700a6 0x260b98058800f 0x3e5238a3f0035 0x9ec05d822f1135) (w 0x22b40428a488023 0x4e01380530296 0xd2200ac7570041 0x1ae40088a4d0026)) (q (w 0x2494004800f029e 0xc002800b0002 0xdac3a34009800e 0x18c2518aaf11be) (w 0x24006400f8722 0x16400a400d8006 0x2c000800f00b6 0x244fe8007000a))))) (w 0x56400640018006 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h11 h15 h27 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4055 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),(R u108 Z2252 108),Z3319⟩,⟨⟨Z330,Z4160,Z330,Z330⟩,(R u27 Z1403 27),(R u63 Z2388 63),Z3602⟩,⟨(R u15 Z621 15),Z1789,Z2692,Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,Z2965,Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4101,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1222 96),(R u108 Z2271 108),Z3432⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),(R u108 Z2479 108),Z3682⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3848⟩,⟨(R u27 Z935 27),(R Z2063 u102 102),Z3003,Z3952⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1254,(R Z2324 u111 111),Z3505⟩,⟨(R u65 Z446 65),(R Z1551 u93 93),Z2597,Z3737⟩,⟨Z719,Z1877,Z2859,Z3880⟩,⟨(R u82 Z1009 82),Z2097,(R u108 Z3113 108),Z3997⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1325 82),Z2354,Z3560⟩,⟨(R (R Z559 u79 79) u91 91),(R u34 (R Z1729 u2 2) 34),Z2655,Z3784⟩,⟨(R u15 Z782 15),(R Z1979 u55 55),(R (R Z2910 u119 119) u128 128),Z3908⟩,⟨(R Z1074 u93 93),(R u98 Z2148 98),Z3223,(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4060 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1151 u31 31) u55 55),(R u108 Z2256 108),Z3327⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,(R u96 Z1433 96),(R u63 Z2396 63),Z3632⟩,⟨Z628,(R Z1794 u97 97),Z2700,Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,Z2971,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1226 96),Z2281,Z3460⟩,⟨Z406,Z1508,Z2511,Z3697⟩,⟨Z678,(R u108 (R u98 Z1840 98) 108),Z2762,Z3860⟩,⟨Z970,Z2070,(R Z3013 u114 114),Z3957⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4124,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1283 u91 91) u93 93),(R (R Z2328 u111 111) u125 125),Z3525⟩,⟨(R u65 Z452 65),(R u96 (R u95 Z1637 95) 96),(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨Z723,Z1898,Z2877,Z3884⟩,⟨Z1023,Z2106,Z3190,Z4005⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,(R u82 Z1332 82),Z2361,Z3577⟩,⟨Z565,Z1751,Z2665,Z3791⟩,⟨Z814,Z1985,Z2922,Z3913⟩,⟨(R u18 Z1083 18),(R u108 (R u98 Z2157 98) 108),(R (R Z3227 u125 125) u128 128),(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4064 u93 93),Z88,Z88⟩,Z1182,(R u108 Z2261 108),Z3337⟩,⟨Z385,(R Z1444 u91 91),(R u63 (R u15 Z2402 15) 63),Z3639⟩,⟨(R u15 Z633 15),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨(R u82 Z906 82),Z2045,Z2990,Z3938⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,Z1235,(R Z2297 u61 61),Z3465⟩,⟨(R u1 Z424 1),(R Z1526 u32 32),(R (R Z2537 u97 97) u114 114),Z3716⟩,⟨Z705,Z1855,Z2779,Z3866⟩,⟨(R u18 Z981 18),Z2080,Z3071,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4129,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1293 18),Z2332,Z3540⟩,⟨Z486,(R (R u96 Z1658 96) u128 128),(R (R Z2642 u119 119) u123 123),Z3760⟩,⟨(R (R u15 (R Z747 u11 11) 15) u31 31),(R u34 Z1910 34),(R Z2884 u55 55),Z3896⟩,⟨Z1037,Z2117,Z3197,Z4009⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4151,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2368,Z3589⟩,⟨Z594,Z1766,Z2678,Z3799⟩,⟨Z818,(R (R Z2008 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3917⟩,⟨(R u82 Z1103 82),Z2170,(R u63 Z3265 63),(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1189,(R u108 Z2267 108),Z3363⟩,⟨Z395,Z1464,(R Z2458 u44 44),Z3651⟩,⟨Z651,(R u34 Z1815 34),Z2736,Z3840⟩,⟨Z917,Z2055,Z2995,(R Z3945 u93 93)⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,Z1245,Z2307,Z3493⟩,⟨(R u65 Z437 65),(R u96 Z1541 96),(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨Z715,Z1868,Z2794,Z3875⟩,⟨(R u82 Z997 82),Z2089,(R (R Z3094 u44 44) u59 59),Z3993⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4133,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1316 82),Z2342,Z3546⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1669 1) 34),Z2647,Z3764⟩,⟨Z777,Z1958,Z2904,(R Z3902 u93 93)⟩,⟨Z1044,(R u34 Z2134 34),(R Z3201 u61 61),Z4013⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4156,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1394,(R Z2377 u102 102),Z3595⟩,⟨(R u108 Z607 108),Z1777,Z2682,Z3806⟩,⟨(R u96 Z822 96),Z2013,(R (R Z2960 u123 123) u125 125),(R Z3922 u87 87)⟩,⟨(R u82 Z1113 82),(R (R Z2196 u11 11) u59 59),(R u63 Z3270 63),(R Z4033 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4056 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,(R u108 Z2253 108),Z3321⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,(R u27 Z1404 27),(R u63 Z2390 63),Z3603⟩,⟨(R u15 Z622 15),Z1790,(R Z2696 u114 114),Z3816⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,Z2966,Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1223 96),(R u108 Z2273 108),Z3434⟩,⟨Z403,Z1500,(R (R Z2485 u111 111) u128 128),Z3684⟩,⟨(R (R Z670 u79 79) u93 93),(R u108 (R u98 Z1836 98) 108),Z2753,Z3849⟩,⟨Z940,Z2064,Z3004,Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1260,(R (R Z2325 u111 111) u125 125),Z3517⟩,⟨(R u65 Z447 65),(R u96 (R u95 Z1633 95) 96),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨Z720,Z1892,Z2870,Z3881⟩,⟨(R u82 Z1010 82),Z2100,(R u108 Z3117 108),Z3998⟩⟩,⟨⟨⟨Z244,Z4139,Z244,Z244⟩,(R u82 Z1328 82),Z2356,Z3572⟩,⟨(R (R Z561 u79 79) u91 91),(R u98 Z1736 98),Z2656,Z3786⟩,⟨(R u15 Z784 15),(R Z1982 u55 55),(R Z2911 u128 128),Z3909⟩,⟨Z1076,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128),(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4061 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1153 u31 31) u55 55),(R u108 Z2257 108),Z3328⟩,⟨⟨Z365,Z4165,Z365,Z365⟩,(R u96 Z1437 96),(R u63 (R u15 Z2398 15) 63),Z3633⟩,⟨(R u15 Z630 15),(R Z1795 u97 97),Z2706,Z3828⟩,⟨(R u82 (R u65 Z866 65) 82),Z2042,Z2972,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,Z2283,Z3462⟩,⟨(R u1 Z411 1),Z1509,Z2512,Z3703⟩,⟨Z690,(R u98 Z1841 98),Z2767,Z3861⟩,⟨(R u18 Z971 18),Z2074,(R Z3015 u114 114),Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4125,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1287 u91 91) u93 93),Z2329,Z3536⟩,⟨Z455,(R u96 (R u95 Z1640 95) 96),Z2623,Z3756⟩,⟨(R u15 Z726 15),(R (R Z1900 u97 97) u102 102),(R Z2880 u55 55),Z3885⟩,⟨Z1025,Z2109,Z3194,Z4006⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4145,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,(R u82 Z1334 82),Z2362,Z3578⟩,⟨(R (R Z588 u11 11) u44 44),Z1754,Z2670,Z3792⟩,⟨(R u96 Z815 96),Z1997,(R (R Z2933 u59 59) u61 61),Z3914⟩,⟨(R u18 Z1087 18),(R u108 (R u98 Z2158 98) 108),(R Z3229 u128 128),(R Z4025 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4079,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1185,(R u108 Z2262 108),Z3339⟩,⟨Z386,Z1452,Z2435,Z3641⟩,⟨(R u15 Z634 15),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3833⟩,⟨(R u82 Z907 82),Z2046,Z2991,Z3939⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,(R u27 Z1236 27),(R Z2299 u61 61),Z3467⟩,⟨(R u1 Z426 1),(R u96 Z1538 96),(R (R Z2538 u97 97) u114 114),Z3718⟩,⟨Z706,Z1862,Z2781,Z3868⟩,⟨(R u18 Z983 18),Z2083,Z3086,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1297 18),Z2333,Z3542⟩,⟨Z497,(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),Z3761⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1911 34),Z2897,Z3898⟩,⟨Z1038,(R u34 Z2122 34),(R Z3198 u61 61),Z4010⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4153,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),Z2371,Z3591⟩,⟨Z599,Z1768,Z2679,Z3800⟩,⟨(R u96 Z819 96),(R (R Z2009 u111 111) u119 119),Z2946,Z3918⟩,⟨(R u82 Z1107 82),(R (R Z2191 u44 44) u59 59),(R u63 Z3266 63),(R Z4030 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),Z4095,(R Z113 u11 11),(R Z113 u11 11)⟩,Z1192,(R u108 Z2268 108),Z3403⟩,⟨Z399,(R (R Z1469 u31 31) u61 61),Z2459,Z3661⟩,⟨Z653,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3841⟩,⟨(R u27 Z922 27),Z2056,Z2997,Z3949⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,(R u27 Z1247 27),Z2311,Z3495⟩,⟨(R u65 Z440 65),(R u96 Z1542 96),(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨Z716,Z1872,(R (R Z2802 u102 102) u114 114),Z3876⟩,⟨(R u82 Z998 82),Z2091,(R (R Z3096 u44 44) u59 59),Z3994⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4135,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),Z2343,Z3547⟩,⟨(R Z510 u66 66),(R u34 Z1719 34),Z2652,Z3765⟩,⟨(R u15 Z778 15),Z1959,(R (R Z2906 u119 119) u128 128),Z3904⟩,⟨Z1046,(R u34 Z2135 34),Z3220,Z4014⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4157,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u27 Z1397 27),(R Z2380 u102 102),Z3596⟩,⟨(R u108 Z611 108),Z1778,Z2683,Z3808⟩,⟨(R u96 Z823 96),Z2014,(R (R Z2961 u123 123) u125 125),(R Z3924 u93 93)⟩,⟨(R u82 Z1115 82),(R u108 Z2198 108),(R u63 Z3272 63),(R Z4051 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4057 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,(R u108 Z2254 108),Z3323⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4162,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R Z1420 u32 32),(R u63 (R u15 Z2392 15) 63),Z3613⟩,⟨Z624,Z1791,(R Z2697 u114 114),Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),Z2025,Z2968,Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,(R u108 Z2275 108),Z3437⟩,⟨Z404,Z1506,Z2488,Z3686⟩,⟨Z671,(R u98 Z1837 98),Z2755,Z3854⟩,⟨Z953,Z2065,Z3010,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1271,(R (R Z2326 u111 111) u125 125),Z3521⟩,⟨(R u65 Z449 65),(R u96 (R u95 Z1634 95) 96),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z721,Z1893,Z2871,Z3882⟩,⟨(R u82 Z1011 82),Z2102,(R (R Z3119 u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨Z249,Z4140,Z249,Z249⟩,(R u82 Z1329 82),Z2358,Z3574⟩,⟨(R (R Z563 u79 79) u91 91),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2657,Z3787⟩,⟨(R u15 Z786 15),(R Z1983 u55 55),Z2912,Z3910⟩,⟨(R u18 Z1077 18),(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128),(R Z4022 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4062 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1154 u31 31) u55 55),(R u108 Z2258 108),Z3333⟩,⟨⟨Z372,Z4166,Z372,Z372⟩,(R u96 Z1438 96),(R u63 Z2399 63),Z3635⟩,⟨(R u15 Z631 15),(R Z1796 u97 97),Z2719,Z3829⟩,⟨(R u18 Z891 18),Z2043,Z2977,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1228 96),Z2285,Z3463⟩,⟨(R u1 Z414 1),Z1510,Z2513,Z3704⟩,⟨Z702,Z1852,Z2768,Z3863⟩,⟨(R u18 Z972 18),Z2076,(R Z3016 u114 114),Z3959⟩⟩,⟨⟨⟨Z218,Z4127,Z218,Z218⟩,Z1288,Z2330,Z3538⟩,⟨Z471,(R u96 Z1643 96),Z2630,Z3758⟩,⟨(R u15 Z739 15),(R (R Z1901 u97 97) u102 102),(R Z2881 u55 55),Z3886⟩,⟨Z1027,(R Z2112 u97 97),Z3195,Z4007⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4147,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,Z1337,Z2365,Z3579⟩,⟨(R (R Z590 u11 11) u44 44),Z1763,Z2671,Z3793⟩,⟨Z816,(R (R Z2005 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3915⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),(R u63 Z3235 63),(R Z4026 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4081,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1186,(R u108 Z2265 108),Z3341⟩,⟨Z388,Z1453,Z2450,Z3642⟩,⟨Z637,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨(R u82 Z910 82),Z2047,Z2992,Z3942⟩⟩,⟨⟨⟨Z172,Z4113,Z172,Z172⟩,(R u27 Z1239 27),(R Z2300 u61 61),Z3488⟩,⟨(R Z429 u11 11),(R u96 Z1539 96),(R (R Z2539 u97 97) u114 114),Z3719⟩,⟨Z711,Z1866,Z2783,Z3873⟩,⟨(R u18 Z985 18),Z2086,(R (R Z3092 u44 44) u59 59),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4131,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1299 18),Z2339,Z3543⟩,⟨Z498,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3762⟩,⟨(R (R u15 (R Z749 u11 11) 15) u31 31),(R u34 Z1916 34),Z2898,Z3899⟩,⟨Z1039,(R u34 Z2125 34),(R Z3199 u61 61),Z4011⟩⟩,⟨⟨⟨Z310,Z4154,Z310,Z310⟩,(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),Z2374,Z3593⟩,⟨(R u108 Z600 108),Z1769,Z2680,Z3803⟩,⟨(R u96 Z820 96),(R (R Z2010 u111 111) u119 119),Z2947,Z3920⟩,⟨(R u82 Z1108 82),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u63 Z3267 63),(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4097,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1203 u32 32),(R u108 Z2269 108),Z3412⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),(R Z2460 u44 44),Z3665⟩,⟨(R (R Z665 u79 79) u93 93),(R u108 (R u98 Z1827 98) 108),(R (R Z2748 u119 119) u125 125),Z3842⟩,⟨(R u27 Z926 27),Z2057,Z2998,Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4118,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u27 Z1248 27),Z2320,Z3496⟩,⟨(R u65 Z441 65),Z1545,(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨Z717,Z1874,(R (R Z2804 u102 102) u114 114),Z3878⟩,⟨(R u82 Z1000 82),Z2093,(R u108 Z3111 108),Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4136,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1322 82),Z2344,Z3551⟩,⟨Z542,(R u34 Z1720 34),Z2653,Z3773⟩,⟨(R u15 Z779 15),Z1962,(R (R Z2907 u119 119) u128 128),Z3906⟩,⟨Z1048,(R u34 Z2137 34),Z3221,Z4015⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4158,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u27 Z1398 27),(R Z2381 u102 102),Z3598⟩,⟨Z612,Z1779,Z2690,Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,(R Z2963 u125 125),Z3926⟩,⟨(R u82 Z1119 82),(R (R Z2222 u111 111) u123 123),Z3317,(R Z4053 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4059 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1141,(R u108 Z2255 108),Z3325⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4163,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u96 Z1432 96),(R u63 Z2394 63),Z3620⟩,⟨Z626,Z1792,(R Z2699 u114 114),Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,Z2969,Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1225 96),Z2276,Z3439⟩,⟨Z405,Z1507,Z2499,Z3688⟩,⟨Z674,(R u108 (R u98 Z1839 98) 108),Z2757,Z3858⟩,⟨(R (R Z964 u87 87) u91 91),Z2067,(R Z3012 u114 114),Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1282 u91 91) u93 93),(R Z2327 u125 125),Z3524⟩,⟨(R u65 Z450 65),(R u96 (R u95 Z1635 95) 96),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨Z722,Z1894,Z2872,Z3883⟩,⟨(R u82 Z1012 82),Z2103,Z3177,Z4000⟩⟩,⟨⟨⟨Z275,Z4141,Z275,Z275⟩,(R u82 Z1331 82),Z2359,Z3575⟩,⟨(R (R Z564 u79 79) u91 91),Z1746,Z2664,Z3789⟩,⟨Z788,(R Z1984 u55 55),Z2920,Z3912⟩,⟨(R u18 Z1081 18),(R u108 (R u98 Z2154 98) 108),(R (R Z3226 u125 125) u128 128),(R Z4023 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4063 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1155 u31 31) u55 55),(R u108 Z2259 108),Z3335⟩,⟨⟨Z382,Z4167,Z382,Z382⟩,(R u96 Z1439 96),(R u63 (R u15 Z2401 15) 63),Z3637⟩,⟨(R u15 Z632 15),Z1799,(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),Z2044,Z2978,Z3937⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,(R Z1231 u87 87),Z2294,Z3464⟩,⟨(R u1 Z423 1),(R Z1521 u32 32),Z2525,Z3706⟩,⟨Z703,Z1854,Z2778,Z3864⟩,⟨(R u18 Z974 18),Z2077,(R Z3017 u114 114),Z3960⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1290 18),Z2331,Z3539⟩,⟨(R Z484 u2 2),(R u96 Z1646 96),(R (R Z2641 u119 119) u123 123),Z3759⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),(R (R Z1903 u97 97) u102 102),(R Z2883 u55 55),Z3895⟩,⟨Z1032,(R Z2114 u97 97),Z3196,Z4008⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,(R u27 Z1343 27),Z2367,Z3586⟩,⟨Z593,Z1764,Z2673,Z3794⟩,⟨(R u96 Z817 96),(R Z2006 u111 111),(R (R Z2935 u59 59) u61 61),Z3916⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4028 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1188,(R u108 Z2266 108),Z3343⟩,⟨Z391,Z1455,(R Z2456 u44 44),Z3644⟩,⟨Z638,(R u34 Z1812 34),Z2732,Z3837⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2054,Z2994,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,Z1242,(R Z2302 u61 61),Z3491⟩,⟨(R u65 Z434 65),(R u96 Z1540 96),(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨Z714,Z1867,Z2788,Z3874⟩,⟨(R u18 Z986 18),Z2088,(R Z3093 u59 59),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4132,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1303 18),Z2341,Z3545⟩,⟨Z504,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨(R (R u15 (R Z750 u11 11) 15) u31 31),(R u34 Z1922 34),Z2901,(R Z3900 u87 87)⟩,⟨Z1043,(R u34 Z2126 34),(R Z3200 u61 61),Z4012⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4155,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R Z2376 u102 102),Z3594⟩,⟨Z605,Z1770,Z2681,Z3805⟩,⟨Z821,Z2011,(R (R Z2959 u123 123) u125 125),Z3921⟩,⟨(R u82 Z1109 82),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u63 Z3269 63),(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1208 u32 32),(R u108 Z2270 108),Z3417⟩,⟨Z401,(R (R Z1471 u31 31) u61 61),Z2476,Z3670⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3847⟩,⟨(R u27 Z934 27),(R Z2059 u102 102),Z3001,Z3951⟩⟩,⟨⟨⟨Z194,Z4119,Z194,Z194⟩,(R u27 Z1251 27),(R (R Z2323 u111 111) u125 125),Z3500⟩,⟨(R u65 Z443 65),Z1546,Z2594,Z3735⟩,⟨Z718,Z1875,(R (R Z2805 u102 102) u114 114),Z3879⟩,⟨(R u82 Z1008 82),Z2096,Z3112,Z3996⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4137,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1323 82),Z2345,Z3553⟩,⟨Z547,(R u34 Z1723 34),Z2654,Z3774⟩,⟨(R u15 Z781 15),Z1971,(R (R Z2909 u119 119) u128 128),Z3907⟩,⟨(R (R Z1070 u87 87) u93 93),(R u108 (R u98 Z2145 98) 108),Z3222,Z4016⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4159,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u27 Z1402 27),(R u63 Z2385 63),Z3601⟩,⟨Z618,Z1780,Z2691,Z3810⟩,⟨(R u18 (R u1 Z836 1) 18),Z2019,(R (R Z2964 u123 123) u125 125),Z3928⟩,⟨(R u82 Z1120 82),(R u108 Z2250 108),Z3318,(R Z4054 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
