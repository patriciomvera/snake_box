import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s421561 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 134706416484532) (lf 141838208024582) (lf 141838208024582)) (node (lf 15503532199) (lf 3408249) (lf 15503532199) (lf 15503532199)) (lf 12685041835) (lf 119311441764505)) (node (node (lf 13624270987) (lf 3195139) (lf 13624270987) (lf 13624270987)) (node (lf 4094042157) (lf 136349643374616) (lf 4094042157) (lf 4094042157)) (lf 401441) (lf 53332287299617)) (node (node (lf 10268893331) (lf 3342661) (lf 10268893331) (lf 10268893331)) (lf 11879653521) (lf 6241755211) (lf 127558852591782)) (node (node (lf 2214830105) (lf 3457383) (lf 2214830105) (lf 2214830105)) (lf 12416508055) (lf 5973385299) (lf 1974385))) (node (node (node (lf 4765048839) (lf 1693419988130136120) (lf 4765048839) (lf 4765048839)) (node (lf 12416524455) (lf 3219847) (lf 12416524455) (lf 12416524455)) (lf 103366039781530) (lf 1558296054712647754)) (node (node (lf 9731956875) (lf 3547567) (lf 9731956875) (lf 9731956875)) (node (lf 15906250925) (lf 1753174) (lf 15906250925) (lf 15906250925)) (lf 1745101) (lf 12986944727638820388896)) (node (node (lf 14429642887) (lf 3359063) (lf 14429642887) (lf 14429642887)) (lf 168228769128466) (lf 15906611405) (lf 62129454243913)) (node (node (lf 2214797329) (lf 3457387) (lf 2214797329) (lf 2214797329)) (lf 12349390998) (lf 1540279456911474710) (lf 1657386792259289136))) (node (node (node (lf 11208417415) (lf 208914994790492) (lf 11208417415) (lf 11208417415)) (node (lf 15637881001) (lf 3441021) (lf 15637881001) (lf 15637881001)) (lf 11946770586) (lf 120960977617050)) (node (node (lf 10403111059) (lf 3326245) (lf 10403111059) (lf 10403111059)) (node (lf 11812552870) (lf 1917034) (lf 11812552870) (lf 11812552870)) (lf 5973352521) (lf 16242229475)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 7583965201) (lf 1630361895557480490)) (node (node (lf 1417385) (lf 3482023) (lf 1417385) (lf 1417385)) (lf 8120639529) (lf 118761685827734) (lf 1666395641519685682))) (node (node (node (lf 1138699) (lf 2040049) (lf 1138699) (lf 1138699)) (node (lf 1400971) (lf 1179664) (lf 1400971) (lf 1400971)) (lf 12684992669) (lf 6510321755)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 7181393995) (lf 1612345848116297766)) (node (node (lf 14698111123) (lf 3490145) (lf 14698111123) (lf 14698111123)) (lf 12685090997) (lf 63228026216531) (lf 1941613)) (node (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (lf 12416524441) (lf 53332287348761) (lf 133605831098546)))) (node (node (node (node (lf 1204363) (lf 136355885252788) (lf 1204363) (lf 1204363)) (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (lf 12685041819) (lf 123709622509721)) (node (node (lf 11476885643) (lf 3350935) (lf 11476885643) (lf 11476885643)) (node (lf 11879686315) (lf 1277980) (lf 11879686315) (lf 11879686315)) (lf 1441184869865881632) (lf 1585320401323098144)) (node (node (lf 10268893319) (lf 3359055) (lf 10268893319) (lf 10268893319)) (lf 16174686377) (lf 6241787981) (lf 127008761233574)) (node (node (lf 53328528777241) (lf 3359083) (lf 53328528777241) (lf 53328528777241)) (lf 12013854871) (lf 14564368595) (lf 1657386792527921232))) (node (node (node (lf 10134610055) (lf 1693419987324829752) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 3375485) (lf 15637749927) (lf 15637749927)) (lf 12617924778) (lf 1558296054712647706)) (node (node (lf 9731956871) (lf 3383707) (lf 9731956871) (lf 9731956871)) (node (lf 15906349229) (lf 1785946) (lf 15906349229) (lf 15906349229)) (lf 14228750536) (lf 1859683)) (node (node (lf 963853893275631750) (lf 3424599) (lf 963853893275631750) (lf 963853893275631750)) (lf 1482931) (lf 183623811153934) (lf 1080992019110232232)) (node (node (lf 6509830161) (lf 3375473) (lf 6509830161) (lf 6509830161)) (lf 11946737814) (lf 1540279456911376406) (lf 1990771))) (node (node (node (lf 13355901063) (lf 208914994790460) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 3506557) (lf 1400875) (lf 1400875)) (lf 1548349) (lf 120960977551514)) (node (node (lf 12013723795) (lf 3211559) (lf 12013723795) (lf 12013723795)) (node (lf 11812552846) (lf 1966192) (lf 11812552846) (lf 11812552846)) (lf 13490512009) (lf 16242262243)) (node (node (lf 50029725442067) (lf 3408225) (lf 50029725442067) (lf 50029725442067)) (lf 4094107701) (lf 62128917192777) (lf 129758144512170)) (node (node (lf 1482921) (lf 3506545) (lf 1482921) (lf 1482921)) (lf 8120639513) (lf 118211594469526) (lf 1666395090623021106))) (node (node (node (lf 5033385995) (lf 2040033) (lf 5033385995) (lf 5033385995)) (node (lf 1925291) (lf 1245208) (lf 1925291) (lf 1925291)) (lf 103915929829532) (lf 53332555816989)) (node (node (lf 14161436819) (lf 3375425) (lf 14161436819) (lf 14161436819)) (node (lf 7583703057) (lf 136353804124246) (lf 7583703057) (lf 7583703057)) (lf 129207314768011) (lf 1612345298024710182)) (node (node (lf 14698111115) (lf 3514795) (lf 14698111115) (lf 14698111115)) (lf 16443187381) (lf 120410953375891) (lf 7584194667)) (node (node (lf 161630893957126) (lf 3424627) (lf 161630893957126) (lf 161630893957126)) (lf 16711622825) (lf 66526426882073) (lf 2007157)))) (node (node (node (node (lf 9799024774) (lf 1693419988130267224) (lf 9799024774) (lf 9799024774)) (node (lf 1892519) (lf 3449251) (lf 1892519) (lf 1892519)) (lf 12684976283) (lf 119311441666201)) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 12684992683) (lf 119857237147676) (lf 12684992683) (lf 12684992683)) (lf 178126521466952) (lf 1585320401323032608)) (node (node (lf 14429659287) (lf 3440975) (lf 14429659287) (lf 14429659287)) (lf 16174686353) (lf 14832738507) (lf 1908841)) (node (node (lf 2214830097) (lf 3391851) (lf 2214830097) (lf 2214830097)) (lf 12349489318) (lf 16443416787) (lf 1657386792527921200))) (node (node (node (lf 11208351879) (lf 16712114409) (lf 11208351879) (lf 11208351879)) (node (lf 12416589993) (lf 3391869) (lf 12416589993) (lf 12416589993)) (lf 12617924762) (lf 1558296054712582170)) (node (node (lf 79174434898054) (lf 3211543) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879669927) (lf 1835104) (lf 11879669927) (lf 11879669927)) (lf 1630279) (lf 63229100089443)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 1466515) (lf 183623811121166) (lf 1630362445917470794)) (node (node (lf 123156108116112) (lf 3408241) (lf 123156108116112) (lf 123156108116112)) (lf 1515577) (lf 119311441748119) (lf 1666395641519816786))) (node (node (node (lf 13356032135) (lf 208914994659388) (lf 13356032135) (lf 13356032135)) (node (lf 163830185680906) (lf 3539325) (lf 163830185680906) (lf 163830185680906)) (lf 499741) (lf 120410617757850)) (node (node (lf 14161207443) (lf 3309867) (lf 14161207443) (lf 14161207443)) (node (lf 11812520078) (lf 1982578) (lf 11812520078) (lf 11812520078)) (lf 1663051) (lf 1892455)) (node (node (lf 10537361547) (lf 3440993) (lf 10537361547) (lf 10537361547)) (lf 12416622771) (lf 62128917192721) (lf 129758144315562)) (node (node (lf 1482925) (lf 3539313) (lf 1482925) (lf 1482925)) (lf 12416622745) (lf 1777753) (lf 134156727894194))) (node (node (node (lf 10403045515) (lf 1974497) (lf 10403045515) (lf 10403045515)) (node (lf 15771984011) (lf 117657945423896) (lf 15771984011) (lf 15771984011)) (lf 499745) (lf 6241869853)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 123159932829786) (lf 11879686289) (lf 11879686289)) (lf 119860459298954) (lf 127008828350631)) (node (node (lf 981870491076804746) (lf 3359079) (lf 981870491076804746) (lf 981870491076804746)) (lf 16443220149) (lf 1089990970819895442) (lf 62129722712109)) (node (node (lf 1384615) (lf 3473779) (lf 1384615) (lf 1384615)) (lf 16711622809) (lf 66526963769369) (lf 8121131123)))) (node (node (node (node (lf 4764917767) (lf 1693419988130267192) (lf 4764917767) (lf 4764917767)) (node (lf 3825606697) (lf 3539321) (lf 3825606697) (lf 3825606697)) (lf 12013887643) (lf 1794139)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 12685025453) (lf 123155772080156) (lf 12685025453) (lf 12685025453)) (lf 1679561) (lf 1585320401054597152)) (node (node (lf 14429642899) (lf 3457359) (lf 14429642899) (lf 14429642899)) (lf 1466419) (lf 15906480331) (lf 66528037642343)) (node (node (lf 6509830173) (lf 3441003) (lf 6509830173) (lf 6509830173)) (lf 12349489302) (lf 1540279456911474758) (lf 1657386792527724592))) (node (node (node (lf 13355835527) (lf 1121530463204868280) (lf 13355835527) (lf 13355835527)) (node (lf 15637815465) (lf 3416479) (lf 15637815465) (lf 15637815465)) (lf 12617859226) (lf 120410684874907)) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 96768433111182) (lf 1884262) (lf 96768433111182) (lf 96768433111182)) (lf 6912925767) (lf 15705358563)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1990835) (lf 7584096337) (lf 1630362445917470762)) (node (node (lf 160532187676712) (lf 3457393) (lf 160532187676712) (lf 160532187676712)) (lf 8120639541) (lf 118761685926038) (lf 1666395641519816754))) (node (node (node (lf 900812294115631238) (lf 208914457788476) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1417387) (lf 3383707) (lf 1417387) (lf 1417387)) (lf 12685058205) (lf 1810525)) (node (node (lf 12013756563) (lf 3326259) (lf 12013756563) (lf 12013756563)) (node (lf 11409866894) (lf 2031736) (lf 11409866894) (lf 11409866894)) (lf 58829979623499) (lf 1612345848116297798)) (node (node (lf 14698127515) (lf 3473761) (lf 14698127515) (lf 14698127515)) (lf 16443154611) (lf 1728595) (lf 129207784521898)) (node (node (lf 12081004712) (lf 3359091) (lf 12081004712) (lf 12081004712)) (lf 16711622837) (lf 66526963769431) (lf 134156727763122))) (node (node (node (lf 11476787339) (lf 16644964576) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (lf 466993) (lf 6510321693)) (node (node (lf 1252013892092182534) (lf 3293509) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (lf 128656552321162) (lf 127558852821158)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (lf 12416606375) (lf 1744981) (lf 131957301805228)) (node (node (lf 11342766215) (lf 3375481) (lf 11342766215) (lf 11342766215)) (lf 1116994424494424216) (lf 66526426767385) (lf 66528306159701)))))
set_option maxRecDepth 65536 in
private def p421561 : Prog := (q (q (q (q (q (q (q (q (w 0x8f212ec29704b9 0xa1414142298452 0x4ae0c2812a847b 0x9aa0c2c22704c1) (w 0x26c05b4261852e 0x10c04180e88583 0xb16067810a8587 0x6fa101c0db0405)) (q (w 0xa3c12942c7810a 0x96c12c42c9851a 0x91e13882468597 0x944166c2970499) (w 0xb46166828a859f 0x8c409282230481 0x4ae0c0812a8447 0x9220c0c2850495))) (q (q (w 0x5ac13f8231852e 0xa3c14642498412 0x1400e80b68497 0x43c085803701be) (w 0x8c085428d812e 0x26c0ea42d3821a 0xb5e13f820885ab 0x94416cc2970485)) (q (w 0x70216ec14d05b7 0x21405b42df810a 0xad40d682b085c3 0xb96065810a85c7) (w 0x10602080cd01cd 0xaf2113c22704dd 0x752137c2a7033a 0x98a153c0a50156)))) (q (q (q (w 0xa1413d42bd852e 0x9de14b827684f7 0x9fc105428584d6 0x8541128290852f) (w 0x36408642258506 0x92c140428381aa 0xa460fe82b68503 0x9fa173c28f04f1)) (q (w 0x97a174c1ef04ee 0x73a13cc279051e 0x9b2131c22b04c6 0x984121426d8496) (w 0x9860aa81e88487 0x2ca134c27104d1 0x992138c0a5014e 0x76c10b4265851e))) (q (q (w 0xbae0ed81e6851f 0xb5a0a2c1450321 0xa2c10b42d783fa 0x33c075422b8456) (w 0xbbe067811085db 0x69a111c22300dd 0x96c13942f182aa 0x5160a2819485e7)) (q (w 0x6c217ac0cf03f1 0x8ac12641bd837a 0x7360ed81cc8457 0x35e06b80dd0215) (w 0x3760c582cf0345 0x78a126c2f304b1 0x6920a9c1c902a6 0x27417741c9829e))))) (q (q (q (q (w 0x9061208124859f 0x96412d8293042d 0x4bc0b342178346 0x6de0e381b684b3) (w 0x60612a818102d1 0x652092c23f0249 0x9409e423f80b6 0x9560ea8111027b)) (q (w 0x1ba000c2210001 0xa24000406f845e 0x1be144806e8003 0x8da092c24f0249) (w 0x4c411142218472 0x7d40b281f88263 0x636168818c82cb 0x88e0f3826d0425))) (q (q (w 0x7bc0a5827b0489 0x8de168818a845f 0x1211cc2290245 0x8941044245801a) (w 0x7f40ce8115044b 0x96e0ed8210849f 0x68a0c9c13b0325 0x96a144c2150592)) (q (w 0x16c0c9425b83fa 0xa4e11881688327 0x8520c0c1810345 0x33c07242d18226) (w 0xbce06680ea85df 0x69a12cc15904b1 0x9340f341a78596 0xbde0fe82148597)))) (q (q (q (w 0xb4217cc15702e5 0x7ec0fb42d183f6 0x7dc10180e685f7 0xb440fb42fd819e) (w 0x5640b442d1821a 0x886110824082d3 0xbc210bc19f042d 0xa22120c1550596)) (q (w 0xd40024289833e 0x60c0b842cb8022 0xbc604d81108307 0x2d206ec19b01b9) (w 0x314059419b8056 0xa5e118829685ff 0x52a180c13505a9 0xdc08542db85b6))) (q (q (w 0x9e40f74037821e 0xc0e04280e884f3 0x6a20a4c14903bd 0x97a0d4c2eb049a) (w 0x9960dd81d104ca 0xa0617b8281040d 0x77a182c1cb041d 0x3c0e143078156)) (q (w 0x5d40b84309801a 0x74c0a381d68617 0x7a60a881e8828f 0x51c0eb818f0279) (w 0xc1c087413d820e 0x4f40c7c14703a6 0x2c400e8244827b 0x43c01b82458166)))))) (q (q (q (q (q (w 0x1dc183c097006f 0x6bc0948254861b 0xa0212ac2f505fa 0x71c12a82b50522) (w 0x95615782b70566 0x5d40bb816f0551 0x89417d82b48503 0x952112c19d049e)) (q (w 0x89414082ad043a 0x16401c82ab033a 0x38406f8111048a 0x2ac15180b1010a) (w 0x1dc0898119014a 0x3e407a80ed061a 0x52a052c0fd056e 0xb64112c2b10602))) (q (q (w 0x48c111823b03b6 0x1960a8811500ca 0x89c12382eb0449 0xaac0ac81f104fa) (w 0x7f403282a300ae 0x60c154406582a2 0x9c007821f00ca 0x31c06780b7056a)) (q (w 0x20c02182990566 0xa3405e80bf0216 0xadc07680a30152 0x43c05280b901fa) (w 0x29403b80a3014e 0x52a032c0f901ea 0x54409c82eb0486 0x4e40c6828e8147)))) (q (q (q (w 0x3d61748206814b 0x3e60fa81650405 0x6740fd818d0429 0x6ac09a822e81fb) (w 0x42a0b2c1d303aa 0x224058418381b2 0x51409f418d811a 0x3540c1413f832a)) (q (w 0x51604180b681ab 0xa920c1c08301d5 0x9020ccc199033e 0xb8c13141f183b6) (w 0x76c14781f90516 0xbc404982b1035e 0xc401a80330222 0x76416a4033855e))) (q (q (w 0x6660cc826e83fb 0x1640ca803b0219 0xee09a81390556 0xac209cc1fd0561) (w 0x1fc0cd41fd83b6 0x25c04c800500ee 0xac014800480ff 0x1cc015c07f0166)) (q (w 0x4e40f3407f8182 0x4405a40b385d6 0x2fc03b41398016 0x2a418340bf8186) (w 0x3f415540c38156 0xe4151805903ee 0x29c08c8051048a 0x33c08581110226))))) (q (q (q (q (w 0x34c0a181308073 0x8440f180a1010e 0xaba043c1e50426 0x44c14740a18372) (w 0x45402b82a281a7 0xacc10e82ac80af 0x5dc0bd829e81fb 0xa840bc82be8263)) (q (w 0x5f414e41318262 0x67405241438572 0x4c40a182ba82f3 0x50e0d781f88263) (w 0xac200fc01f0161 0x7c05a40a5814a 0x23c04580b4803f 0x65c0c881988117))) (q (q (w 0x65e17782b48323 0x13c00a8133002d 0x1ac156401582e2 0x26c06b40178532) (w 0x1ae0248182809f 0x1ea099c29702d5 0xb7c157407b8466 0x77a097c12d025e)) (q (w 0x74a0c1c1d3028e 0x114073419b8362 0x3e606780f883c7 0x7920f3c0cb00ed) (w 0x6b40e381ef050a 0xad40a8816483cb 0xb240e441658532 0x92c08a828e8407)))) (q (q (q (w 0x19c0d2421584a6 0xac05e8076843b 0x39c07480cb00fa 0x8540a7821c8057) (w 0x30c042819a842b 0x60c04081b08337 0x2740cd80cf03ce 0x1940208083000a)) (q (w 0xa6c15881e1019e 0x95c11380b28103 0x2dc0d280b90042 0x1404e80670162) (w 0x10404080e90086 0x854158814f00ca 0xc12040c2ad0536 0x1f40428127009e))) (q (q (w 0x75415381df0236 0x42c0888025009f 0x140bb809d056e 0x3940f180430552) (w 0x5d4020808101ce 0xac40f0805f00ca 0x206156829b042a 0x55c0ac81f70569)) (q (w 0x4116803e8237 0x62400d8053000e 0x8c406e818102ce 0x60d18251059a) (w 0x44c02e809d0215 0x7ec144804105a2 0x55c0ac811b056a 0xaa402f81870002))))))) (q (q (q (q (q (q (w 0x92c14d806503c6 0xaac03381a304a6 0x1404e811100b6 0x19402080e70086) (w 0x1e14d82150562 0x4aa00dc13b047d 0x3a40b781bd028e 0xaa401fc04502e6)) (q (w 0x55c00d82ab02b2 0x200dc09d056a 0x6f409e400180ce 0x3a40ae816302e2) (w 0x41548045007e 0x6c04e80cd030e 0xac400380cf03c2 0x614d8065042a))) (q (q (w 0x43c153814903a9 0xaac02d813b0326 0xac40f0809d0002 0xb0c0024001842a) (w 0xa6c03280010037 0xab40408007019a 0x1e020801a8003 0x4440d7802505a9)) (q (w 0x65c06781f5010a 0x7640fd8291056a 0x1c04c82170512 0x5200dc29b00ca) (w 0x3a4015807d00da 0x5d40bb82a9008a 0x10410c82b70036 0x41598067022a)))) (q (q (q (w 0xa6c03282ad00be 0x5616e81c88003 0xaa4159812f029e 0x11405f808f004e) (w 0x1f407480b1016e 0x43c065811903ce 0x26402a80650222 0xa3c13682ea8037)) (q (w 0xb3c0d8818e807f 0xbfc159803f0562 0x48408e802905c2 0x26400d81a1002e) (w 0xa8c02a829b055a 0xb840d8401b8002 0xb54167818f0042 0x9040d481d90562))) (q (q (w 0xa6400b81550176 0xfe1598099055a 0x444087811903cd 0x154001807f0083) (w 0x32c08440038132 0x1f40204043822e 0x10c01f80bf0162 0x6c00180550132)) (q (w 0x1a001c0010546 0xe001829b00ca 0x6e07380310221 0x96c0d580f90569) (w 0x94c15e824b039e 0x68c0ed82b704a2 0x3dc0358131007f 0x134156807703ce))))) (q (q (q (q (w 0x5f401f40458006 0x1402280fb056e 0xab404980970132 0x354186403f8006) (w 0x69412682ea808b 0x2e405e829902aa 0x11410180d280a7 0x11606a807700a6)) (q (w 0x112029c0830009 0xab4158803f031a 0x53c16d81c8807f 0xe40d882e1004e) (w 0x30c16a81d3026a 0x26c06a818d00ee 0x1201fc2ad007e 0xc0c170800b0042))) (q (q (w 0x74c09a80390362 0x11604d80c305aa 0x7dc0b6804f043d 0x45c00281b1004a) (w 0x44404180850096 0x35c07280e70216 0xc026807703ce 0xe04d80450306)) (q (w 0xa6409681550029 0x23c06080270382 0xbbc05880b70362 0x1140c1800300fa) (w 0xfc0f082ad0136 0x79c07b80e48007 0xb540d9401580ee 0x52c09681350386)))) (q (q (q (w 0x2dc0548027029a 0xab201fc0970162 0xaca025c14f0436 0x12e025804d8432) (w 0xb840e0800f0519 0xfa027c085012e 0x2e402581e90486 0x29c16280bd0532)) (q (w 0xfe04b80850162 0x29c159804f038a 0x25c04280b1017e 0x12e07d80f700ee) (w 0xaac13a80570471 0x1a40a880a305d6 0x3a407680650536 0x74c01682b10016))) (q (q (w 0x43c0138299003a 0x6c4016c097016e 0x29c05480bd058a 0xfe01f80970172) (w 0x2c2027c01d0009 0xacc0e28097007e 0x7b40b08086807f 0x9ac1458205040e)) (q (w 0x99c15e823d04f6 0x76c17181c7039e 0x39202ec2b50562 0xc240488005019a) (w 0x4b4124405f837e 0x24415b82df02f6 0x7ec0d7807701f6 0xaa40fb81f90506)))))) (q (q (q (q (q (w 0x1402380350062 0x33c176803d0272 0x3b404c80970136 0x4ca01ac0650536) (w 0xadc01e82a902f6 0x4b400a82f3008e 0x70c02f81c5000a 0xa6c07681bf0612)) (q (w 0xc4141405f80ca 0x79c0758139000a 0x19e04b809900ee 0x9fc036c2910411) (w 0x20615b823100ff 0x5ec040812f02d5 0xbcc023803d0552 0xad4032829b01da))) (q (q (w 0x19c04882b7006a 0xaac0ab813e810f 0x26c097825902ce 0x9dc03f409d8132) (w 0x31c00782f903e6 0x4e4041806b016a 0xadc0768099000a 0xadc076806c80ff)) (q (w 0x3240ff822080db 0x742051c1f303da 0x1b413f82bd0076 0x21c03e807701b2) (w 0xac404b809300fe 0x974050403b8136 0x19c13f8079010a 0x3b40e280910416)))) (q (q (q (w 0x36c0fa40a1856e 0x1f40428077035e 0x25c04d80cf006a 0x1dc07b803a806b) (w 0xabc171809700fa 0xee0f5809b010a 0x97c09b82e70145 0x56c0dd82650556)) (q (w 0x5c40b7812d02ae 0xadc01d817502fe 0xbc06880f705c6 0x3840028077055e) (w 0x1e4041807d010a 0xac404c80970126 0x7ac032829b0136 0x4e4007830a805f))) (q (q (w 0xb8c043800500fe 0x6cc05a805f055e 0x26c04b8099005e 0x3ec00a400f83d6) (w 0x25c017800f0077 0x3ac083809c801f 0x24400280810272 0xadc033808702f6)) (q (w 0x2d402f82af0076 0xa6c0768099012e 0x26c0f581b300ca 0x6ea017c00f0552) (w 0x1b413f825d025e 0xb8c15b817b0142 0x21403b82af01ee 0x25c017807900fa))))) (q (q (q (q (w 0x7ac032829b0136 0x42a007c00f0552 0x7bc10980c70226 0x99c15e827b0516) (w 0xaaa017c1ad039e 0x740bc800500b2 0xa8c089811100a2 0x6c201dc0970232)) (q (w 0xa9c0e981350072 0x29c05880850156 0xec0264039812e 0x3406f80390562) (w 0x25c05382710162 0x19406c807701fe 0x37c01682b28073 0x2e405f80a9017a))) (q (q (w 0x12c0d8830d0216 0x1d404b80ff058a 0xaaa016c03900ca 0x8c4091816900ae) (w 0x824143827f0452 0x1ac03482a902f6 0xc406280050532 0x17407582b3007a)) (q (w 0x3c14880b9015a 0xabc0d780f9056a 0xadc032829b01da 0xee04d80990126) (w 0x7dc13f81570525 0x5ec0e281b30416 0x4c15482df0386 0xf4018800500d6)))) (q (q (q (w 0x26c01d808501d6 0x3b4085810d0132 0x4e15b80650536 0x4a01dc17b02d1) (w 0x79c03b80f701b6 0xad2009c039005a 0x2240588035001e 0x3a2007c013011a)) (q (w 0x69a006c00d0016 0x2cc0148273002e 0x2dc05c8021029e 0xacc1568005003e) (w 0x4e0ba82190436 0x7e06780cb0401 0xb6088801d04e1 0x18c00181fd042d))) (q (q (w 0x15415181990002 0xb4c088811300b6 0x610c82b3055a 0x5c15880bb03e1) (w 0x79c01580450532 0x864159800101c6 0x4c03e821b055a 0x60ba800f000a)) (q (w 0x4001c00d0289 0x2fc0584001801e 0x5e02a80428027 0xad417182790371) (w 0xa01ac0c7019e 0xb40854003801e 0x8440a08124805b 0x9a41458153039a)))))))) (q (q (q (q (q (q (w 0x9f413b8235044e 0xb8c01781ef012a 0x6cc0af82c7055e 0x31c067801f056a) (w 0x83410d802d055a 0x27c00180050032 0x3c02282b103b6 0xaba00cc2190566)) (q (w 0x1e4042802d006a 0x64107803f038a 0x410c8003000a 0x98200cc00f008a) (w 0x97414c826b0176 0x38c17181b90056 0xb415682af019e 0x86c0e28079010a))) (q (q (w 0x640fd820f007e 0x14159800f008a 0x6600082190006 0x77c15581d50149) (w 0x14402d8025033e 0x4441568113024e 0x83c10d82d30396 0xa8c0f382b3001e)) (q (w 0x21406b8077002e 0x1400c8077002a 0xe00082190006 0x77c111816503f9) (w 0x54408781290226 0xa6400e81fb0402 0x23c0608005041e 0x2c4013800b0172)))) (q (q (q (w 0xbbc0388001016e 0x3c07280c701d2 0x1cc03e80130566 0x33400d40018006) (w 0xbda000c00f0002 0x6a001c19d046e 0xa00ac0cd001e 0x154029400382b2)) (q (w 0x2e005804e802f 0xb540c581d90455 0x7d40fb81af02ae 0x3cc03081228033) (w 0xa540f182290536 0xad400182f70552 0x1dc05c80d70032 0xadc0ce802d048a))) (q (q (w 0xa8c02881130002 0x16c1558025002e 0x540738011000a 0x394042807d0222) (w 0xa414c4003801e 0x5e05c80bb015e 0x7640ed81d50561 0xa414c81510446)) (q (w 0x1200bc0170042 0x44c0078017001a 0x406782b50522 0xc06580130566) (w 0x76c0f24017802a 0xb0415780b90562 0xacc00b82e1015e 0x32c06382b70026))))) (q (q (q (q (w 0xc06782b50522 0x67c07e40138002 0xa2c0dc82f7038e 0x7bc13e8277030a) (w 0xabc02282a305c6 0x1f404281e70082 0x3c148801300f2 0x44c00a8001056e)) (q (w 0x33c15a8103018e 0x2fc01b40038006 0xc17240138006 0x71c15980138026) (w 0x42a00bc001056e 0x3405b40198006 0x79c012807d000a 0x54007804503ae))) (q (q (w 0x1ea00dc003021e 0x6dc0ee800900de 0x3c40c281e50372 0x3d413e811f01de) (w 0x6c15882e303de 0x4c1598019018e 0xadc0da81b1002e 0xc16282b50002)) (q (w 0xb8400583028013 0xabc0878015001e 0xad414880030012 0x60018001058a) (w 0x39c00880310009 0x3c011810701ca 0x65415540038002 0x22c0f34009826a)))) (q (q (q (w 0x2e041800d01ca 0x14008c0cd0219 0x26404b800f0016 0x42005c0030002) (w 0x76c0e740118006 0x4049827d04d2 0x56409f82aa8027 0x26400981f302ae)) (q (w 0xc000809b0562 0x12405f82a90566 0x3a405a80c70196 0x14041800d01ca) (w 0xb1c15782e30022 0xad404c800f0016 0xe000809b0366 0x404007808301c9))) (q (q (w 0x742005c0010006 0x8c415e803b0012 0x5ec16b80010126 0xad404d82b101e6) (w 0x260008003020a 0x86c15981910065 0x44c00482b70432 0x6d40058005020a)) (q (w 0x1c14d809b05c6 0x39c01e80990596 0x39403e8077022e 0x404b800f0202) (w 0x11c07340078006 0xabc04280e48013 0x1400482a9000e 0x3c00181010016)))))) (w 0x50a001c0010132 0xbbc07380850596 0x26404d8003019e 0x1001e)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok421561 : (runProg 5 (evenMask 217) (s421561,get4 s421561 0) p421561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h62 h79 h95 h96 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u93 := (R (R (R Z3965 u15 15) u29 29) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s421561 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3016 u114 114) u126 126),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u91 Z952 91),Z3859,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u93 Z1478 93),Z2253⟩,⟨⟨(R u65 Z233 65),Z3319,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1087 18),Z3938,(R u18 Z1087 18),(R u18 Z1087 18)⟩,(R u32 (R u31 Z1614 31) 32),Z2453⟩,⟨⟨(R u91 Z541 91),Z3641,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u87 Z1214 87),(R u34 Z1910 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u32 Z789 32),Z3789,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u91 Z1375 91),(R u34 Z2119 34),Z2859⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3094 u59 59) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z998 82),Z3868,(R u82 Z998 82),(R u82 Z998 82)⟩,(R (R u93 Z1494 93) u95 95),(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u87 Z329 87),Z3339,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u82 Z1115 82),(R (R Z3970 u15 15) u79 79),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u98 Z1739 98),(R Z2461 u64 64)⟩,⟨⟨(R u91 Z558 91),Z3716,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R (R Z1256 u17 17) u27 27) u29 29),(R u98 Z1948 98),Z2653⟩,⟨⟨(R u32 Z794 32),Z3806,(R u32 Z794 32),(R u32 Z794 32)⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2193 u47 47) u59 59),(R (R Z2884 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1011 82),Z3876,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u65 Z443 65),Z3496,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z3976 u15 15) u79 79),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,(R u34 Z1810 34),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,Z1288,(R u39 Z2021 39),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u82 Z906 82),Z3830,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u32 Z1412 32),(R (R Z2221 u111 111) u123 123),(R (R Z2935 u59 59) u61 61)⟩⟩,⟨⟨⟨Z194,(R u128 (R u127 Z3295 127) 128),Z194,Z194⟩,⟨(R u93 (R u87 Z1063 87) 93),(R (R Z3897 u15 15) u79 79),(R u93 (R u87 Z1063 87) 93),(R u93 (R u87 Z1063 87) 93)⟩,(R u93 Z1534 93),(R u62 Z2332 62)⟩,⟨⟨(R u65 Z450 65),Z3613,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,Z4115,Z1182,Z1182⟩,(R u39 Z1866 39),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u93 Z663 93),Z3762,(R u93 Z663 93),(R u93 Z663 93)⟩,(R u82 Z1325 82),Z2076,Z2753⟩,⟨⟨Z917,Z3835,Z917,Z917⟩,(R u91 Z1428 91),Z2230,(R (R Z2964 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3017 u114 114) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u87 Z960 87) 91),Z3860,(R u91 (R u87 Z960 87) 91),(R u91 (R u87 Z960 87) 91)⟩,(R u93 Z1479 93),Z2256⟩,⟨⟨(R u65 Z237 65),Z3328,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1103 82),(R (R Z3940 u15 15) u79 79),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R u32 Z1632 32) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R u91 Z546 91),Z3680,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u87 Z1215 87),(R u34 Z1916 34),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z790,Z3801,Z790,Z790⟩,(R u91 Z1381 91),(R u98 Z2145 98),(R (R Z2880 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3096 u59 59) u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1000 82),Z3873,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u87 Z332 87),Z3341,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u82 Z1120 82),(R (R Z3971 u15 15) u79 79),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488⟩,⟨⟨(R Z560 u79 79),Z3719,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u93 (R u91 Z1262 91) 93),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2696 u114 114)⟩,⟨⟨(R u32 Z797 32),Z3826,(R u32 Z797 32),(R u32 Z797 32)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2195 u47 47) u59 59),Z2912⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z3878,Z1023,Z1023⟩,Z1500,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u65 Z446 65),Z3500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z3977 u15 15) u79 79),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,(R u98 Z1829 98),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z625,Z3759,Z625,Z625⟩,(R u18 Z1299 18),Z2028,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u82 Z907 82),Z3831,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u32 Z1413 32),(R (R Z2222 u111 111) u123 123),(R (R Z2938 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u128 (R u127 Z3296 127) 128),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u93 (R u87 Z1064 87) 93),(R (R Z3919 u15 15) u79 79),(R u93 (R u87 Z1064 87) 93),(R u93 (R u87 Z1064 87) 93)⟩,(R (R Z1552 u96 96) u126 126),Z2333⟩,⟨⟨(R u65 Z452 65),Z3614,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1202 32),Z4122,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z1898,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u93 Z664 93),Z3763,(R u93 Z664 93),(R u93 Z664 93)⟩,(R u82 Z1329 82),Z2103,(R u62 Z2755 62)⟩,⟨⟨(R (R (R Z938 u17 17) u23 23) u27 27),Z3837,(R (R (R Z938 u17 17) u23 23) u27 27),(R (R (R Z938 u17 17) u23 23) u27 27)⟩,(R u91 Z1429 91),Z2233,Z2965⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3092 u59 59) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u91 (R u87 Z961 87) 91),Z3861,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,(R u93 Z1481 93),Z2258⟩,⟨⟨(R u65 Z238 65),Z3333,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1107 82),Z3951,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R u91 Z548 91),Z3683,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u87 Z1218 87),(R u98 Z1936 98),Z2647⟩,⟨⟨(R u32 Z791 32),Z3803,(R u32 Z791 32),(R u32 Z791 32)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u98 Z2151 98),(R (R Z2881 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3108 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1007 82),Z3874,(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3424,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u87 Z1156 87),(R (R Z3972 u15 15) u79 79),(R u87 Z1156 87),(R u87 Z1156 87)⟩,Z1746,Z2499⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,(R u93 (R u91 Z1273 91) 93),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R (R Z827 u79 79) u96 96),Z3827,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,Z1394,Z2200,(R (R Z2933 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1044 u17 17) u23 23) u29 29),Z3879,(R (R (R Z1044 u17 17) u23 23) u29 29),(R (R (R Z1044 u17 17) u23 23) u29 29)⟩,(R u62 (R u32 Z1516 32) 62),(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u65 Z447 65),Z3524,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z3978 u15 15) u79 79),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,Z1852,Z2594⟩,⟨⟨(R u93 Z652 93),Z3760,(R u93 Z652 93),(R u93 Z652 93)⟩,(R u82 Z1316 82),Z2031,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u82 Z910 82),Z3832,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u91 Z1423 91),Z2223,(R (R Z2960 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u128 (R u127 Z3298 127) 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1069 93),Z3929,(R u93 Z1069 93),(R u93 Z1069 93)⟩,(R u32 (R u31 Z1609 31) 32),(R u62 Z2339 62)⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R u87 Z1211 87),Z4124,(R u87 Z1211 87),(R u87 Z1211 87)⟩,(R (R Z1900 u97 97) u103 103),Z2636⟩,⟨⟨(R Z666 u79 79),Z3784,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u82 Z1332 82),(R Z2115 u97 97),Z2757⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z3839,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,(R u91 Z1430 91),Z2242,(R u62 Z2966 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3093 u59 59) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z981 18),Z3864,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u93 Z1490 93),Z2276⟩,⟨⟨Z300,Z3335,Z300,Z300⟩,⟨(R u82 Z1113 82),Z3952,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u98 Z1735 98),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R u91 Z554 91),Z3684,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1235,(R u98 Z1937 98),Z2652⟩,⟨⟨(R u32 Z793 32),Z3805,(R u32 Z793 32),(R u32 Z793 32)⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2191 u47 47) u59 59),(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3121 u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1009 82),Z3875,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2320⟩,⟨⟨Z406,Z3489,Z406,Z406⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z3975 u15 15) u79 79),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,(R u39 Z1763 39),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,(R u93 (R u91 Z1274 91) 93),(R u39 Z2019 39),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3829,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R u32 Z1407 32),(R (R Z2219 u111 111) u123 123),(R (R Z2934 u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u93 (R u87 Z1051 87) 93),Z3881,(R u93 (R u87 Z1051 87) 93),(R u93 (R u87 Z1051 87) 93)⟩,(R u93 Z1532 93),Z2329⟩,⟨⟨(R u65 Z449 65),Z3561,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z3979 u15 15) u79 79),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,Z1860,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u93 Z654 93),Z3761,(R u93 Z654 93),(R u93 Z654 93)⟩,(R u82 Z1323 82),Z2064,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3833,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R u91 Z1424 91),Z2229,(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1076,Z3931,Z1076,Z1076⟩,(R u32 (R u31 Z1611 31) 32),(R u62 Z2345 62)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z3639,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,⟨(R u87 Z1212 87),Z4139,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R (R Z1901 u97 97) u103 103),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z671,Z3786,Z671,Z671⟩,(R u91 Z1369 91),Z2117,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u87 Z949 87),Z3858,(R u87 Z949 87),(R u87 Z949 87)⟩,(R Z1446 u96 96),Z2243,Z2968⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p421561 ok421561)
