import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436914790) (lf 155655) (lf 155655)) (lf 7315234859) (lf 981902380739747986) (lf 3162419)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 6510338135) (lf 3260777)) (node (lf 32437673631771) (lf 851282596235411612) (lf 8855486620552901755048) (lf 10201374744)) (node (lf 88521357598865) (lf 119860459298954) (lf 136905641320629) (lf 14631157850))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 12617996333166656897046) (lf 3506497)) (node (lf 14161207443) (lf 101717107957911) (lf 15101198496) (lf 3391859)) (node (lf 120407060603027) (lf 1441222253261226016) (lf 62129722712109) (lf 123155772080156)) (node (lf 1859747) (lf 5436432399) (lf 16712106168) (lf 126456051843126))) (node (node (lf 2885804043) (lf 132503030849681) (lf 66526963769417) (lf 3162451)) (node (lf 30238650327059) (lf 136901614297257) (lf 1941733) (lf 3441023)) (node (lf 10537312397) (lf 5839052807) (lf 62129454063665) (lf 123155906297886)) (node (lf 127005338443943) (lf 53331750395921) (lf 3195139) (lf 14362001475))) (node (node (lf 1171471) (lf 102816485367955) (lf 1843419) (lf 3539291)) (node (lf 118208171532423) (lf 846779546229620890) (lf 66528037642343) (lf 15369109520)) (node (lf 2214846493) (lf 15638012103) (lf 1666395641519816786) (lf 14630469667)) (node (lf 15637881001) (lf 63228026200147) (lf 3473695) (lf 123159932829786)))) (node (node (node (node (lf 1335431) (lf 16241279077) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 7852433491) (lf 3424567)) (node (lf 7674638256168252850312) (lf 16443154581) (lf 778331) (lf 3441003)) (node (lf 32437539397643) (lf 1499311) (lf 1630362445917470794) (lf 131951596797976)) (node (lf 123705863938201) (lf 7315497035) (lf 16712114357) (lf 15436464230))) (node (node (lf 11208417415) (lf 792729753094504590) (lf 118211594469526) (lf 3195205)) (node (lf 46731190542357) (lf 3825655861) (lf 106994141352965631956762658) (lf 3309941)) (node (lf 120407194820755) (lf 811075) (lf 16175177963) (lf 128653330300956)) (node (lf 1417385) (lf 1504253957957566478) (lf 2007229) (lf 136351656640566))) (node (node (lf 5033517067) (lf 1080961229026328744) (lf 103972048106303450790821912) (lf 3408215)) (node (lf 47830836371463) (lf 833265998702641304) (lf 57731273252903) (lf 83572547584016)) (node (lf 1302559) (lf 118210990497927) (lf 13577380161131920359472) (lf 128653464518686)) (node (lf 3288670247) (lf 101553901350691461164236816) (lf 3350935) (lf 15704342595))) (node (node (lf 2080497675) (lf 133603213598867) (lf 1794253) (lf 3490145)) (node (lf 7896026205551422750854) (lf 4094124061) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 53328528793625) (lf 15638012041) (lf 134706483716307) (lf 15435874339)) (node (lf 58827831861259) (lf 63228026183699) (lf 3195173) (lf 128657491050586)))) (node (node (node (node (lf 89070240874630) (lf 128658296356966) (lf 89070240874630) (lf 89070240874630)) (lf 12685025453) (lf 16443416787) (lf 3391803)) (node (lf 5570224147) (lf 31339772796951) (lf 778271) (lf 3244397)) (node (lf 32437673615371) (lf 4094107697) (lf 130307900137643) (lf 10469269532)) (node (lf 1008894837821505688) (lf 1679563) (lf 66527500640313) (lf 16644423800))) (node (node (lf 110511187370119) (lf 3288670225) (lf 66526426882133) (lf 3342661)) (node (lf 117108525703317) (lf 66524279136297) (lf 1089997568963535010) (lf 3424633)) (node (lf 8043618172539944263826) (lf 1876169) (lf 15906726061) (lf 10603487262)) (node (lf 1876141) (lf 6510223437) (lf 8658034801) (lf 123157785346106))) (node (node (lf 13624270987) (lf 63225878454323) (lf 1558297154224275530) (lf 3539287)) (node (lf 118207768879251) (lf 33539064487963) (lf 1612345298024710182) (lf 11678122000)) (node (lf 10551960966121102983182) (lf 126457260597382) (lf 132506990739664) (lf 1425443)) (node (lf 7046832169) (lf 132506252353737) (lf 3547567) (lf 119861129461846))) (node (node (lf 87420906365063) (lf 1482805) (lf 15101239453) (lf 3260771)) (node (lf 101715094462601) (lf 11658617006051033448476) (lf 132506789404873) (lf 10200834072)) (node (lf 18143888220177) (lf 7181279307) (lf 133605831098546) (lf 16107462768)) (node (lf 102815948431499) (lf 120410953392339) (lf 3326245) (lf 15033213024)))) (node (node (node (node (lf 2617434119) (lf 131957099724906) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 1761367) (lf 3350935)) (node (lf 12013707411) (lf 1396146674501730326) (lf 12987084341976450662432) (lf 3457393)) (node (lf 87421711769747) (lf 1441184869865881632) (lf 129758144315562) (lf 102265050841116)) (node (lf 811043) (lf 1941709) (lf 13872528070709319761976) (lf 119858981978166))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 66526426882121) (lf 3440975)) (node (lf 17044108140551) (lf 8120639529) (lf 893029) (lf 3416479)) (node (lf 10478020867438799962132) (lf 125358554317000) (lf 8855504637150434525356) (lf 102265185058846)) (node (lf 56628540153895) (lf 7584096337) (lf 1056881) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 63225878437907) (lf 14698569931) (lf 3359067)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 127558852821158) (lf 117657408552976)) (node (lf 720663361889681550) (lf 5973352521) (lf 1085497268139327664) (lf 12482723875)) (node (lf 15637749927) (lf 1008921229187940496) (lf 3490077) (lf 128657222615126))) (node (node (lf 783713206245908614) (lf 7852204085) (lf 1745053) (lf 3457383)) (node (lf 828750302635278472) (lf 12685107373) (lf 136905372803273) (lf 10201096216)) (node (lf 2214797329) (lf 129207314784459) (lf 13724904574675183108148) (lf 12215238710)) (node (lf 6862972516324592599178) (lf 133605361377491) (lf 3162411) (lf 131956428636256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705350250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 1089990970819895442) (lf 3277107)) (node (lf 7674566190327676371080) (lf 12685090997) (lf 794719) (lf 3309929)) (node (lf 50029859676187) (lf 1532087) (lf 9150634525732254580904) (lf 15369175064)) (node (lf 123705863954585) (lf 128656552321162) (lf 16443662549) (lf 15033811040))) (node (node (node (lf 13355786375) (lf 136355683172466) (lf 13355786375) (lf 13355786375)) (lf 11745452199) (lf 12617996333166656798742) (lf 3522881)) (node (lf 14161436819) (lf 12416639143) (lf 1859683) (lf 3424627)) (node (lf 102814874558603) (lf 581699) (lf 59930564993069) (lf 10469810204)) (node (lf 368681) (lf 5436399631) (lf 16712007864) (lf 128655075131446))) (node (node (lf 5033287691) (lf 132503030833297) (lf 53332287234073) (lf 3277139)) (node (lf 47830836371475) (lf 136901614297241) (lf 2007269) (lf 3473791)) (node (lf 12684861589) (lf 6912794631) (lf 13577380161132188991568) (lf 10604027934)) (node (lf 127005875314855) (lf 62128917192777) (lf 3285391) (lf 14630469699))) (node (node (lf 17043571204107) (lf 133603213615283) (lf 15101288605) (lf 3318163)) (node (lf 118209782210711) (lf 1548349) (lf 66527500755017) (lf 126453501706256)) (node (lf 53328528793629) (lf 13490512009) (lf 1666395641519816754) (lf 14631067738)) (node (lf 15637749897) (lf 63228026216531) (lf 3490079) (lf 14630559834)))) (node (node (node (node (lf 1204363) (lf 16242221170) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 7852466261) (lf 3506487)) (node (lf 7674638256168252833928) (lf 9002857885867424759956) (lf 6376087583) (lf 3457387)) (node (lf 50031738724379) (lf 1499295) (lf 1630362445917470762) (lf 133051108442136)) (node (lf 123705863938193) (lf 7315529805) (lf 9150688575524852891828) (lf 15704899690))) (node (node (lf 13355901063) (lf 1450033) (lf 14430126230) (lf 3227973)) (node (lf 86321931657363) (lf 3825655849) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 132507057873101) (lf 131951865233436)) (node (lf 1482921) (lf 1504253957957533710) (lf 1941693) (lf 12482797626))) (node (node (lf 13624254603) (lf 1466419) (lf 103972048137830297449857048) (lf 3424599)) (node (lf 47832447049751) (lf 1116994424628740264) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 18144022454287) (lf 127007083520135) (lf 132507057856721) (lf 131951999451166)) (node (lf 3825541159) (lf 132506252353741) (lf 3449251) (lf 16107044931))) (node (node (lf 2080497671) (lf 6863008549520194945170) (lf 14698520733) (lf 3514795)) (node (lf 1253401) (lf 33539064504349) (lf 108807751456828358694338600) (lf 136349106503696)) (node (lf 2214846481) (lf 1044949476249747592) (lf 134156727894226) (lf 15436374118)) (node (lf 10994520700901422022666) (lf 102157552558725185994768402) (lf 3227941) (lf 131956025983066)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 14295916693) (lf 3506491)) (node (lf 3422773267) (lf 11437233557518980268054) (lf 1843297) (lf 3342701)) (node (lf 50029859659787) (lf 4094107681) (lf 129207851638955) (lf 10940022812)) (node (lf 319523) (lf 15906480331) (lf 13872528070710125199448) (lf 102266795671606))) (node (node (lf 92919001391241) (lf 7583703081) (lf 53332287348809) (lf 3342663)) (node (lf 954862087519248530) (lf 66524279136281) (lf 1089999767986790562) (lf 3449251)) (node (lf 8043618172539944263818) (lf 1745101) (lf 16175177933) (lf 10940039198)) (node (lf 1876149) (lf 7583965261) (lf 8658034785) (lf 12483076154))) (node (node (lf 13624500363) (lf 32439284424723) (lf 1558297154224275482) (lf 3178841)) (node (lf 87421443301511) (lf 32439015923739) (lf 128108608643271) (lf 100065222246416)) (node (lf 10551960966121102950414) (lf 1646665) (lf 132506990739632) (lf 1425571)) (node (lf 7046897705) (lf 123709085524113) (lf 3383707) (lf 123159664394326))) (node (node (lf 96216999387271) (lf 3825639475) (lf 1843405) (lf 3309923)) (node (lf 720660063086346376) (lf 103916399665309) (lf 132506789404841) (lf 11678187544)) (node (lf 2214830105) (lf 7181393995) (lf 2007157) (lf 16241279011)) (node (lf 129204227498123) (lf 133605092925651) (lf 3162407) (lf 15369764960)))) (node (node (node (node (lf 4764917767) (lf 133056611369066) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 48934106587159) (lf 3375425)) (node (lf 14161191059) (lf 1396146124410372118) (lf 12987084341976450596896) (lf 3482023)) (node (lf 87421711769739) (lf 1441222253529727024) (lf 129207784521898) (lf 10469531676)) (node (lf 1368227) (lf 1679501) (lf 136905641238713) (lf 123157516910646))) (node (node (lf 1138699) (lf 132503030849709) (lf 66526426882073) (lf 3457359)) (node (lf 30238650343447) (lf 8120639513) (lf 958565) (lf 3359103)) (node (lf 10478020867438799962124) (lf 1630279) (lf 1974385) (lf 10603749406)) (node (lf 56628540137479) (lf 6510223377) (lf 1056865) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 92487031301390908245950482) (lf 120410617757850) (lf 3391835)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 127558852591782) (lf 119856431841296)) (node (lf 1318945) (lf 7047094345) (lf 1990771) (lf 12483584058)) (node (lf 12416589993) (lf 1728595) (lf 3359007) (lf 131955757547606))) (node (node (lf 783713206178758790) (lf 7852236853) (lf 1679517) (lf 3506535)) (node (lf 828750302635262088) (lf 12685107357) (lf 136905372803241) (lf 117657945423896)) (node (lf 6509830169) (lf 129206375243915) (lf 13724918087123332661300) (lf 12483674170)) (node (lf 1417261) (lf 120410953375891) (lf 3244331) (lf 133055940280416))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 1744981) (lf 3359031)) (node (lf 7674638247921714299016) (lf 12416622741) (lf 6510338079) (lf 3342697)) (node (lf 32437539397651) (lf 1532079) (lf 9150666052578913616040) (lf 126454038577176)) (node (lf 123705863954577) (lf 1679437) (lf 16443662517) (lf 1425509))) (node (node (lf 10134610055) (lf 11745452175) (lf 12617996332616565440534) (lf 3547567)) (node (lf 7748434236364146507923) (lf 12282290327) (lf 63229100089443) (lf 3506547)) (node (lf 120407060603019) (lf 614467) (lf 13429720636300764741676) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 5033746447) (lf 136905574121656) (lf 131953610063926))) (node (node (lf 2885902347) (lf 132503030800529) (lf 66526963769369) (lf 3342675)) (node (lf 47832446984211) (lf 136901614280857) (lf 1892455) (lf 3506559)) (node (lf 12684861581) (lf 98531217821732469624815622) (lf 13577380161132188991536) (lf 15369224222)) (node (lf 127005338427527) (lf 53331750363153) (lf 3293443) (lf 15033172035))) (node (node (lf 17043571204103) (lf 133602810945683) (lf 1794261) (lf 3375457)) (node (lf 118209782145159) (lf 4094124085) (lf 66527500754985) (lf 128652524994576)) (node (lf 18144022437905) (lf 15638077641) (lf 1666395641519685682) (lf 15033172003)) (node (lf 1400875) (lf 50033618214931) (lf 3522847) (lf 15369715802)))) (node (node (node (node (lf 1335435) (lf 16643981413) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 5973385237) (lf 3522871)) (node (lf 1204243) (lf 1499191) (lf 778327) (lf 3506539)) (node (lf 32437673615379) (lf 1433759) (lf 1630362445917274154) (lf 136349643374616)) (node (lf 123705863905425) (lf 5436448781) (lf 2039929) (lf 16107552880))) (node (node (lf 13356032135) (lf 3288702993) (lf 14430027926) (lf 3260741)) (node (lf 117108257235091) (lf 3825655833) (lf 133606435250403) (lf 3252619)) (node (lf 120409073868947) (lf 1679561) (lf 132507057873069) (lf 133051376877596)) (node (lf 1876137) (lf 1504253957554880526) (lf 16376496316) (lf 117660227125306))) (node (node (lf 10403045515) (lf 32439284441139) (lf 1794139) (lf 3473751)) (node (lf 47832446984199) (lf 1531963) (lf 1612345848116297766) (lf 86871082516496)) (node (lf 17044242358287) (lf 127008023044231) (lf 132507057856689) (lf 133051511095326)) (node (lf 7046766631) (lf 123709085556881) (lf 3482023) (lf 16241279043))) (node (node (lf 87420906365067) (lf 8929061901273753084066) (lf 1794205) (lf 3539297)) (node (lf 101715094462613) (lf 4094074909) (lf 108807751488355205353373736) (lf 85772107743256)) (node (lf 53328528793617) (lf 1663051) (lf 134156727894194) (lf 15704342563)) (node (lf 10994736873683535806474) (lf 102158438002440724053245970) (lf 3260709) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 133056342933606) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 2007253) (lf 3522875)) (node (lf 5570256915) (lf 1396146674501828646) (lf 53332287299617) (lf 3285391)) (node (lf 50031738740763) (lf 4094042145) (lf 129758144512202) (lf 11678220316)) (node (lf 352291) (lf 1712333) (lf 13872528070710125199416) (lf 12214362166))) (node (node (lf 110511187435657) (lf 7583703057) (lf 66526963769431) (lf 3359055)) (node (lf 1237015) (lf 3825639449) (lf 827491) (lf 3187075)) (node (lf 8043618172539877081226) (lf 1876173) (lf 16175177901) (lf 11678236702)) (node (lf 1026919682631073954) (lf 6510223433) (lf 1056889) (lf 15369453626))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 1558297154224209946) (lf 3211609)) (node (lf 100615985504407) (lf 1414163272303001642) (lf 128108608643239) (lf 102264245534736)) (node (lf 10551960965571011592206) (lf 5973286983) (lf 132506990543024) (lf 12214255651)) (node (lf 11879653543) (lf 132505178546321) (lf 3293467) (lf 14362124374))) (node (node (lf 783705509597364358) (lf 4094074931) (lf 15101173917) (lf 3359079)) (node (lf 828750302635278484) (lf 12685107381) (lf 136904835915977) (lf 100065759117336)) (node (lf 2214830097) (lf 6107521035) (lf 66528306159701) (lf 16643981347)) (node (lf 102816082649227) (lf 118211795902611) (lf 3211559) (lf 126458870415456)))) (node (node (node (node (lf 4765048839) (lf 136355146301546) (lf 4765048839) (lf 4765048839)) (lf 11879702699) (lf 48934106488855) (lf 3408193)) (node (lf 10403111059) (lf 12416639155) (lf 106390194929471083827036192) (lf 3506545)) (node (lf 120407194837147) (lf 1441222253529727008) (lf 1941613) (lf 117658213859356)) (node (lf 1400995) (lf 15906480269) (lf 16712106216) (lf 12214640694))) (node (node (lf 1006739467) (lf 97318524493969) (lf 66526963769429) (lf 3490127)) (node (lf 47830836387863) (lf 101717107974297) (lf 1876195) (lf 3383707)) (node (lf 10537361557) (lf 6912811079) (lf 62129722695761) (lf 117658348077086)) (node (lf 10846928731713944436742) (lf 7583965201) (lf 3162371) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 92487031319405306755432466) (lf 15101288661) (lf 3440987)) (node (lf 118208171532435) (lf 12685107379) (lf 127008761233574) (lf 123154966773776)) (node (lf 18144022470681) (lf 7047159881) (lf 64329148555347) (lf 14362001443)) (node (lf 11879653513) (lf 50033618231379) (lf 3408159) (lf 133055269191766))) (node (node (lf 1187857) (lf 12416622771) (lf 1008926177527169180) (lf 3211625)) (node (lf 1269787) (lf 12685058205) (lf 132506789159081) (lf 119856968712216)) (node (lf 6509830161) (lf 129207314768011) (lf 16712114419) (lf 1425475)) (node (lf 3288703019) (lf 133605092909203) (lf 3309867) (lf 136354475212896))))) (node (node (node (node (node (lf 1204359) (lf 16108003440) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 5973385299) (lf 3408183)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 6376087639) (lf 3391851)) (node (lf 50029725442067) (lf 1532063) (lf 1925227) (lf 128653061865496)) (node (lf 88521223381137) (lf 5436448843) (lf 16712114389) (lf 1876142))) (node (node (lf 13355835527) (lf 11745419407) (lf 14430126278) (lf 3178821)) (node (lf 15944596496403) (lf 1515577) (lf 106993846205060452603936802) (lf 3277173)) (node (lf 120409073885339) (lf 680003) (lf 13429734148748914294828) (lf 126454307012636)) (node (lf 1417379) (lf 1504253957957566534) (lf 2007277) (lf 133053121708086))) (node (node (lf 5033385995) (lf 797232803100295312) (lf 103971162662587912732344344) (lf 3359063)) (node (lf 30238650327047) (lf 136901614182553) (lf 57731273482311) (lf 3539327)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 13577380161132188794928) (lf 126454441230366)) (node (lf 6715398561535624495238) (lf 62128917192721) (lf 3326211) (lf 15435874371))) (node (node (lf 2080514063) (lf 133602945163411) (lf 14698586269) (lf 3440993)) (node (lf 6715326495144419672198) (lf 4094124077) (lf 66528037642281) (lf 131951059927056)) (node (lf 2214846489) (lf 14027399305) (lf 1666395090623021106) (lf 15033720928)) (node (lf 58827831877675) (lf 63227757748243) (lf 3178789) (lf 126458467762266)))) (node (node (node (node (lf 1335443) (lf 16644874360) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 1745107) (lf 3359035)) (node (lf 3422740499) (lf 31339772796967) (lf 6376054815) (lf 3178861)) (node (lf 50029859659795) (lf 102266796621982) (lf 1630361895557480490) (lf 86871887822876)) (node (lf 725166411895472272) (lf 14027432139) (lf 66528306077785) (lf 16241770610))) (node (node (lf 84122371432583) (lf 7583703085) (lf 53332287348821) (lf 3293509)) (node (lf 99516339658901) (lf 8120639543) (lf 1053968771944571042) (lf 3375481)) (node (lf 120409073868939) (lf 1745097) (lf 15906726093) (lf 136349911810076)) (node (lf 1482925) (lf 1712209) (lf 25636634718) (lf 119859250413626))) (node (node (lf 11476787339) (lf 63225610018867) (lf 50033349713947) (lf 3490135)) (node (lf 87421443301523) (lf 33539064487979) (lf 1612345848116068390) (lf 9663963152)) (node (lf 10551960966121102983190) (lf 117661167575174) (lf 132507057660081) (lf 136350046027806)) (node (lf 3825606697) (lf 132505178579089) (lf 3514795) (lf 16643981379))) (node (node (lf 96216999387275) (lf 8929043885775664726162) (lf 1843413) (lf 3162467)) (node (lf 101715631349911) (lf 4094009373) (lf 136905372803303) (lf 86871619387416)) (node (lf 6509830175) (lf 6107537483) (lf 134156727763122) (lf 16107044899)) (node (lf 129204361732267) (lf 102158438020455122562727954) (lf 3309861) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 1745045) (lf 3277117)) (node (lf 5570453523) (lf 1396146674501828630) (lf 12987084341976450662480) (lf 3375473)) (node (lf 85231410240267290920763402) (lf 3825606689) (lf 129758144512170) (lf 100066027552796)) (node (lf 417827) (lf 15906513101) (lf 13872528070710125068344) (lf 117659958689846))) (node (node (lf 110512261243017) (lf 11216124826914660876304) (lf 53332287348761) (lf 3408207)) (node (lf 17044108140563) (lf 8120639541) (lf 860261) (lf 3219847)) (node (lf 1286173) (lf 1876181) (lf 132507057627309) (lf 100066161770526)) (node (lf 1368103) (lf 7583965257) (lf 8657969249) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 12765570287405265141786) (lf 3293529)) (node (lf 118208171548823) (lf 1414163272303001626) (lf 127558852821190) (lf 9664225296)) (node (lf 10805829783) (lf 7047028807) (lf 132506722107568) (lf 12215148598)) (node (lf 12416524455) (lf 132506252353681) (lf 3391773) (lf 15369683030))) (node (node (lf 783713206245908618) (lf 3825639445) (lf 1843357) (lf 3424615)) (node (lf 828746454143238280) (lf 103916399599773) (lf 136904835915945) (lf 102264782405656)) (node (lf 6509830173) (lf 7181262859) (lf 66528306159669) (lf 16644333688)) (node (lf 129204361715851) (lf 133605361361107) (lf 3309863) (lf 128657893703776)))) (node (node (node (node (lf 9597689991) (lf 133057014022256) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 12617996333166656897094) (lf 3440961)) (node (lf 12013723795) (lf 101717107957927) (lf 15101206689) (lf 3359091)) (node (lf 102814874558611) (lf 1441222253529661472) (lf 62129722712141) (lf 119857237147676)) (node (lf 1466531) (lf 5436432455) (lf 136905574121656) (lf 15369420854))) (node (node (lf 1812062219) (lf 132503030849705) (lf 53332287332377) (lf 3244369)) (node (lf 47832447000599) (lf 136901614297269) (lf 1908965) (lf 3408255)) (node (lf 12684894365) (lf 6912925767) (lf 62129722499121) (lf 119857371365406)) (node (lf 10847144904496058220550) (lf 62128917192781) (lf 3187075) (lf 136351925076026))) (node (node (lf 918828892453732493) (lf 133602945179827) (lf 15101288653) (lf 3490139)) (node (lf 118209782145171) (lf 12550824107) (lf 1908841) (lf 9664503824)) (node (lf 18144022470673) (lf 14027399367) (lf 64329148424243) (lf 14362632278)) (node (lf 15637815465) (lf 63227757764691) (lf 3440927) (lf 136353804124246))) (node (node (lf 97317584773257) (lf 12685058227) (lf 6510338139) (lf 3228009)) (node (lf 17044376608787) (lf 12684992669) (lf 136904835670185) (lf 123155503644696)) (node (lf 88521357631641) (lf 128657491853515) (lf 136905641320661) (lf 14362722390)) (node (lf 4094009387) (lf 133605361344659) (lf 3211569) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1492412c3f9084d 0x8d436848278972 0xee424183a69053 0x64c0cc84cc9057) (w 0x20be4148548905b 0x186c418c6bd0bb5 0x1ff241ac14f1067 0x186a41bc7f509c2)) (q (w 0x111438448398d7a 0x53a41dc8210ff2 0x11fc0b7883d822a 0x20fe3f7874f0f7e) (w 0x1ac2311c5d10c45 0x210e30f88418d66 0x135a422c1150f61 0x1acc3334847895a))) (q (q (w 0x13842c946b18d62 0x212e41886649093 0x174e2e986bb0b5d 0x1994426c6bd0d75) (w 0x214624e884f8b5e 0x19e2307c6bd0c1d 0x215626888538b9a 0x16bc426c84d0d5d)) (q (w 0x216635e869690af 0x1a4242dc5d10bc9 0x14942f5885d8d5a 0x149442e862a90bf) (w 0x1b142d745258656 0x16bc2e886c690bb 0xba439545e58bca 0xc74174871e90c3)))) (q (q (q (w 0x219606c842c90c7 0x20ba433c11502a1 0x5ac36e482f89c2 0x10d4428486982de) (w 0x21ae3d687b10f7e 0x21b60cf82690021 0x96c2f386b50c01 0xabc14a425b834a)) (q (w 0x21be1af842c8c03 0xd4233ac8590ce9 0x9f4135487186be 0x83410785ac90e7) (w 0x21de307861a90eb 0x15ba43cc5290aa1 0x14a428a487b8afa 0xc7c419815290fb))) (q (q (w 0x220627c859c90ff 0x19a2441c0d701e5 0x221e31088858cd6 0x1a6c31d48898936) (w 0x222e1e884a08c77 0x1bfa446c5bb0e81 0x19ac31e488f8b76 0x172e2e586088c7b)) (q (w 0x1cfa304c84b0935 0x1af432c484b890e 0x184a448c6650cb3 0x1ae430848938b9e) (w 0x224e449865e8c23 0x1f8244ac5bb0f61 0x1d8c00848978b76 0x1d9e3b380108ec7))))) (q (q (q (q (w 0x18c23adc75b0021 0x22662f8832b0b92 0xce244dc6c10b5d 0x227e239889d88de) (w 0x16b2450c887063d 0x6cc26084c30602 0x2c09848a38362 0x123439e41318266)) (q (w 0x1af430241338922 0x229642185968c0b 0x178c14c85cf0c15 0x192e359864a8c17) (w 0x1abc453c6bd0c8d 0x176e42c85da9153 0x4242cc5cb0bbd 0xabc3ef47578eae))) (q (q (w 0x11a419c48ab8f2e 0x1e5c21a87a8915b 0x229c33248af8f36 0x178e2e785e29163) (w 0x22ce3cd82af0ff9 0x173e2e786690935 0x17b412e85c30c05 0x1f5c3af81b484bb)) (q (w 0x180e313832a8b87 0x1d7e26084c30b59 0x17260d285c90be1 0x15b22f8c57d0b41) (w 0x1eb245ac4bd0986 0x10aa45bc7b10902 0x217c0d248b987f6 0x22ee2be856c90bf)))) (q (q (q (w 0x18d245ec4ad0a2d 0xf4444f48bf8d7a 0x230e35c865a9183 0x23043a546498c92) (w 0x16d43a748c58e8a 0x232627c889e918f 0x16d43ef48cb8b46 0x233e2be859c919b)) (q (w 0x1ff2468c63b0bc1 0x1552469c5b10b6e 0x16d43fe48d58a66 0x1acc31c48d78b76) (w 0x236e248873491b3 0x1f42425c84b0e79 0x212e425848f0916 0x205446ec3e30fcd))) (q (q (w 0xc7c41c86ba902b 0xba439348398b5e 0xba43de48df8f6e 0x1d4c00848e18e5a) (w 0x1d34252874891c7 0x239e25287f691cb 0x23a639081030fc1 0x23ae25e84c30ad5)) (q (w 0x155a438c8710aad 0x140a476c1d503b2 0x23be2aa855306ca 0x54a362c66b0d89) (w 0x16cc41048f18bca 0x167a469c8d30ff2 0x1a62479c4bf0986 0x10d43c845cd8b9a)))))) (q (q (q (q (q (w 0x86428c46998efe 0x12443a048f5841a 0x23e635986a291ef 0xb2a34fc6bd0d3d) (w 0x91a47dc1a9035e 0x1ae430348fd83b6 0x7841b546078d42 0x38406e801091ff)) (q (w 0x240e43b82d69203 0x179c482c6b50b79 0x1a82483c1a50006 0x120c47b46a18d72) (w 0x2426157881c91ef 0x16f62df85bd0005 0x1c322dfc1290ecd 0x1de2485c2ad055e))) (q (q (w 0x174430a490d855e 0x68425e84b08ba3 0x15541b283d88963 0x14428d46158aa6) (w 0xabc190404f809e 0x24462948516921f 0x22b2489c2550acd 0x34421448ad88ca)) (q (w 0x1a2e34d868a922b 0x1a1a48bc25505ad 0x1acc34446878d72 0x1a262b085090d46) (w 0x1902351c4f10aa1 0x1e32320c6270d6a 0x137c2ce49199052 0x24761fc845a9237)))) (q (q (q (w 0xce248fc6b30ced 0x77c281445f88be 0xce2281c5510aaa 0x117422f4921881e) (w 0x117e0ed82c888bb 0x168a491c5730b39 0xb22492c2a709be 0x784280492784fa)) (q (w 0x189a280c59d0b42 0x189e1958003120a 0x24161268253120d 0x692494c3d10671) (w 0x12343bf48999132 0x1dfc24387809257 0x1de415686f2925b 0x12be25e84ae925f))) (q (q (w 0x1a72450c8a10931 0xfe4215469d8cd6 0x24ce20a856a9263 0x13fc2ce43f787ee) (w 0x16740f085a089ff 0x97612e81a4926b 0x53a49bc39108b5 0x177249cc48f017a)) (q (w 0x21342cb493b8d72 0x213c24c484d8b5e 0x24fe46186be927b 0x189a4a0c5af08a2) (w 0x136a4a1c36f06ea 0x15aa4a2c36506be 0x229418e4947895a 0x13bc2ab48a58b6a))))) (q (q (q (q (w 0x196e49d865a9293 0x24ee08a8455107a 0x252e1f283dd0c4d 0x1a6c361c6c30b5d) (w 0x137c2ab46798cf2 0xf2e1e589288d37 0x24a61b9810308a9 0x1bb24a6c101029d)) (q (w 0xe24a7c6c902be 0x7e0458087003e 0x197c2b0866b0d49 0x21e41483208073) (w 0x19a24a8c52f0a29 0xee424d469d8d3a 0x9f429681b492a7 0x25562d089350a02))) (q (q (w 0x16c44abc5290f19 0x256e1dc854292b3 0x1bca4aec3b50939 0x1b14327495f82d2) (w 0x179441e46c58b5e 0x1afe35f85ae92c3 0xcaa4b1c2fb0e29 0x3d437946318c62)) (q (w 0x259e256893292cb 0x1e3427086790995 0x25a606d86f28cf3 0x132a2a5c54b0b39) (w 0x1e1c280491b9236 0x15fc4aa856e92d7 0x132a4b6c7870ea6 0x13841dc85430cea)))) (q (q (q (w 0x193e335864e8ceb 0x147419f867512ad 0x19e633c87888ceb 0x160c2b584a30a52) (w 0x25b43c8833f0912 0x1e041a884270efe 0x634250496d8f12 0x25c62e886c692df)) (q (w 0x109a4b9c5af05b6 0x11944b6497586a2 0x25de183873492db 0x1b1c306c6250c19) (w 0xacc312c5af052e 0xac2154979817e 0x14a44b5497b884e 0x1e0c3c486750f22))) (q (q (w 0x15ac251897b0efe 0x227a33ac96d0b06 0x19d633a896b8f0e 0x1cd24b6c1830de5) (w 0x259c33a497d81ae 0x15bc25689548ceb 0x25643c8857f0ad6 0x19d63c387530cea)) (q (w 0x168a4aac97b12e9 0x14bc19c49598582 0x19d63c3867512cf 0x53a4bac33f083d) (w 0x1e1c490497f8196 0x132a33ac6750732 0x75c2d1498189c2 0x15b24c1c4f709b2))))))) (q (q (q (q (q (q (w 0x70c26c429d853a 0x18ac195498589ee 0xee442784968c57 0x1364016834e930f) (w 0x13bc2ce498989ae 0x257e4af87349317 0x1d4c008890101a2 0x263644f87829203)) (q (w 0x20a4c7c17d0da1 0xc1c3bd4991805e 0x1e1c2be85009327 0x265e25184ca932b) (w 0x125a4ccc11508a9 0xcaa458c4231162 0x128c2b5462f8c5e 0x19dc42484cb0ae6))) (q (q (w 0x1b0435e86b30d5e 0x16bc27085b10d76 0x215c2cc46b38b62 0x11fc35987888d77) (w 0x1e2434c833f0f1a 0x22b43bf87810f22 0x1e1c4aa898d0f0e 0x81c292447f932a)) (q (w 0x13440e684ec8a4b 0x34437941cd8996 0x6d2359c4450856 0x9fc47a855109f6) (w 0x15bc2d68391072a 0xe5428146c18afa 0x19d43a986c11093 0x11fe23f87870672)))) (q (q (q (w 0x45408189630ef5 0xf941ee89428d83 0xe9c20f84e30032 0x18d432384cb09a2) (w 0x199433586bd0cf6 0x16cc24b88b10cd2 0x19041954635867e 0x191e335865e8c83)) (q (w 0xdb416b889308a9 0x6d43bd88f50216 0x9fc16e89350e2a 0x1d4c2d6847905c6) (w 0x24b4125857f0f0e 0x15bc33a844d12aa 0x116a32fc47f0afe 0x25dc3bd4669825e))) (q (q (w 0x1d4e4b885ae8d7b 0x197c42bc4650f01 0x32c14b465f88fe 0x24b62c1847e9163) (w 0x1af2495c9551255 0xb5a35ec1030216 0x1dec35e87538ea6 0x11e417182dd0e2a)) (q (w 0x92c23f86750b5a 0x11fc42b892d0ade 0x14c1c042dd9256 0x25a242bc5170a2a) (w 0x19da495c90d0576 0x11bc3c1467791b2 0x1df431a48d98b66 0xb7231ac7850ea2))))) (q (q (q (q (w 0x11fc32f879111b2 0x16bc49f845285bb 0x197e26f855288ff 0x20aa46cc33f074d) (w 0xe4419c492d867e 0x258e2778550927f 0x14543c38933127d 0xb7633a82dd095a)) (q (w 0x54249fc06711e1 0x1af438a496980ce 0x684257497188a6 0x71e0cd81c6895f) (w 0x12ca2c5c4c30b15 0x67c13744b38342 0x7e60ce81f884df 0x9aa136c19f04d9))) (q (q (w 0x130429c426b833e 0x141625f85048a73 0x7b2439c19f10e5 0x12dc27441ed832a) (w 0x15e625d857889d3 0x13aa1a2c3230689 0x12dc27644eb896e 0x15ee25d857a89db)) (q (w 0x149a0dec1930379 0xc9c1f745278972 0xfae19383ea87df 0x7aa1f6c32707d9) (w 0x64c0df41eb832a 0x12a60cc84a8837f 0x12aa253c199094d 0x122c41e44ab8332)))) (q (q (q (w 0x96e0cb825a907b 0x22824a1c3251285 0xc9c4a548a18b76 0x232e47988ca9297) (w 0xa2e2c5c50005 0x170400145c78b8e 0x17062f381a48007 0x6922f3c5e90349)) (q (w 0x17b40d245e98bd6 0x6962f781a48bd7 0xcaa2f6c6290655 0x1b1c2d7432b8c5a) (w 0x175e35c85d68b5f 0x19ba2ecc66b0bb1 0x1ad42f945ef8d6a 0x17e635a85f88be7))) (q (q (w 0x179a001c6b70005 0x1adc2f645e78d6e 0x18a6356867e8bdb 0x18aa2f4c6ad0bd1) (w 0x1a54338462b8d5a 0x19ae34a86808c5b 0xcaa2f5c6950bd5 0x198c2ea432b8d2a)) (q (w 0x195e33186568bab 0x18ba2e2c6630b89 0x18642e3462f8cc6 0x66e0cd80108b8f) (w 0x420d0c1a10021 0x67c008419d833a 0x69e0d38010833f 0x4230cc7330021)))))) (q (q (q (q (q (w 0x1dc400846638ed6 0x19c638980108cdf 0x6d2008c7770021 0x340da40098012) (w 0x3e00781b4801b 0x129a0dac3290951 0xca425544a78652 0x6d625a81b48953)) (q (w 0x12a2253c4b5094d 0x12f425944a9896a 0x12ce247897e8957 0x20ba33fc48b1275) (w 0x22dc43546818b62 0x1ab61c885148d2b 0x1ad621c84310c5d 0x11fa35bc8c30d7d))) (q (q (w 0x16d43c846b98d7a 0x1c4e1b988d88d8f 0xb5a399c8c30c6d 0xa84439476b8c22) (w 0x34004819e8ee3 0x20be24487808eef 0xc72435c37308ad 0x236615d88b785d2)) (q (w 0x15b249dc3731281 0x19fa4a0c4010146 0x139444c497786e6 0x174c30d44e389c6) (w 0x165c454842092ff 0xba408082d69153 0x1dae3b585dc931b 0x140a4cac1030965)))) (q (q (q (w 0x103c499499b8a66 0x15b42088570933b 0xeb446881508823 0x191c35e845491a3) (w 0xc824cfc37310ba 0x17940a749a192fe 0xc8442185989347 0x15542a8822b09be)) (q (w 0x269e2e38644934b 0x34007800911c5 0x92c1ed856e9353 0x96e15c825a9357) (w 0x227249cc1031271 0x14cc2a8489d8f0e 0xf8c35c49ad89de 0x26c61f48942935f))) (q (q (w 0x26ce244845308aa 0xc724dac33b074d 0x192421049b78c46 0xf8c21d80bd08a6) (w 0x22a605f88a88c93 0x132c22886470cf5 0xc7233dc373067e 0x20cc18e497f92fe)) (q (w 0x1bcc08186489373 0x19260c2818d0e6a 0xa9c49582bb12c9 0x26ee05a842c92cb) (w 0x22a2210c0bf0841 0x15cc2b048a98566 0x26fe3178682937b 0x27062f3867d09d1))))) (q (q (q (q (w 0x238a2f2c5e512d1 0x10aa48ac91501b2 0xcfc26549c387b6 0x271e081847e938b) (w 0x154201cc03908a1 0x21044e4c59309be 0x1e324e5c4510cba 0xf6c21349cd930e)) (q (w 0x11444e8c33b139f 0x15424eac82b13a7 0x22142998497075e 0x131427449d790ba) (w 0x17b42b5867d095e 0x11441ad83b107b6 0xce42028583092e 0x164c26f81d313ae))) (q (q (w 0x213442088c3110a 0xdcc44d86bf10ba 0x1df43c287870f16 0x275e29d878f0f02) (w 0x272e1b6838f1395 0x1e2428183af0c69 0x1e443c384a3095a 0x272c28a46358cea)) (q (w 0xf6c31a88571397 0x1e444eb867505ba 0x275e3bf878f0f02 0x276628482010a4d) (w 0x128c34889db8a1e 0xed41d8856b0c56 0x114424b83db07ba 0x21744618687110a)))) (q (q (q (w 0x1df43c283730d7e 0x215a4eec5730a76 0x19d431a86ad8d5a 0x1dfc4eb89dd0f16) (w 0x24ca31ac78f0f02 0x14cc28483390946 0xf6c1d785510a3a 0x164c26f8451092e)) (q (w 0x21044618687110a 0x1e1c44d86bf10ba 0x1e1c4d4493386e6 0x8ac0bb88a09353) (w 0x11ec17185550e2a 0x228629985ad072a 0x22fc32c89d3074d 0x26a24e9c4970cca))) (q (q (w 0x15442aa84f30422 0x274e2d689d3075e 0xec4320c64107d9 0x115424b8095076a) (w 0x1a34323888508a2 0x1e3a346c51d0a12 0x12b442449339266 0xf6c1f983391396)) (q (w 0x24cc3c5867505ba 0x21263c787910f0e 0x1a342d6827f13a5 0x1e2c25184af06e6) (w 0xfcc16e856b0ade 0x15cc4508339080a 0x273431a84191092 0x1e043be87850f0e)))))))) (q (q (q (q (q (q (q (w 0xe7c24b46358f1e 0x230c442841f08a2 0x226c35f885d0c96 0x1dfc346c3e3073f) (w 0x5c1a248498f06 0xd161dc83a91056 0x180426f81b709b1 0x24343bd82550b32)) (q (w 0x1cd418583070ef2 0x164c0e984e89143 0x2104252855d109a 0x19f434889db1136) (w 0x24ec1f085ed0c56 0x13a635f868706e6 0x1664269892b0859 0x140c0b784df1142))) (q (q (w 0x13a43c585290aa2 0x125c1d783b50762 0x24f43068841110a 0x1e1c2d7889b10ba) (w 0x261c3c6877d0f0a 0x9543bc455d8f22 0x212233ec30b0ef6 0x1e0c31a87830aba)) (q (w 0x171c319455d8f02 0xfa40228017802e 0x115441583a9068a 0x230c1b9893b0a1a) (w 0x217431e86bf0d0e 0xfc00b46338772 0x20ac1d4834507d2 0x5e1dc845108aa)))) (q (q (q (w 0x5521a2c0d70855 0x1cd403583ab0036 0xfa42278943068a 0x19cc253856107b6) (w 0x18cc00b836f0c5e 0x1e142a1858f09c2 0x10d422087510efa 0x216c22286f3087a)) (q (w 0x230c44d88f90b5e 0x1a5c42e863d0d7e 0xce200dc3b90ba6 0x562227c47908f6) (w 0x114c1d580fd00c2 0xd1421683db0676 0x18ce0b7873501ae 0x111437983b90936))) (q (q (w 0x221431e86bf1186 0x11e438a463590ba 0xf6c1a287351252 0x14a419c878b1276) (w 0x16b2424c7870a66 0xc8417189650512 0x91412189a9063e 0xeec2aa86d10456)) (q (w 0x18ca144c49b075e 0x21241448495892a 0x111437986350f1a 0x1afc46185af0c46) (w 0x18ce42e88850c7a 0x1e0231ac47b10ad 0x18ce3c886990c66 0x52e1a2814b0e69))))) (q (q (q (q (w 0xf6c22a83a90936 0x24ec461863d110a 0x21261b986bf10ba 0x111437986750f16) (w 0x125424d46758772 0x2174461863d110a 0xdb422844958d7e 0xb7425683db0a2a)) (q (w 0x1e0c319855c9143 0x1c5417e85ac8abb 0x26a42c981770ae6 0x1544122824309be) (w 0xebc1dd86d10aaa 0x24f44428841092e 0x140a319c85d1136 0x26a2281c7871142))) (q (q (w 0x5ec37948a18486 0xed41d884e8921b 0x124c2ae44e9892e 0x56c24d492b889a) (w 0xd1c4e785609267 0x13842c78789094e 0x19cc41382070a92 0x1e14315862f0d22)) (q (w 0x2752413c3530efa 0x10f41dc882706de 0x18f442487910d32 0x24ac44d88f90c8e) (w 0xee442e88851266 0x1a6400d84450de6 0x1e4436185cd130e 0x109c05084028037)))) (q (q (q (w 0x24ae1a38827885a 0xcb419788570962 0x1a64249855d0a52 0x25963c5878d0ab6) (w 0x268c0a880131365 0x60438a87350206 0x126c1dd86d1030e 0x6063a8878502b6)) (q (w 0xd1c4d9c4f109ad 0xeb403585c69397 0x109c39a833b0226 0x18f43a8877d068a) (w 0x2174323837308aa 0x18c449d83e907b6 0x6044b288490762 0x110421e84450de6))) (q (q (w 0x11343be87850d32 0x221432385e30036 0x18ca0c0c79110ba 0x13a43c546338a52) (w 0x217444281810c66 0x1e343c8877d0f0a 0xcbc495401b8036 0x13a625185628303)) (q (w 0x71a319c3db08a5 0xd1c26b492b81b6 0x13843c484ad12cb 0x17343c5854309be) (w 0x27361dc86c31092 0x19d24e9c0db0859 0x1114379851d139a 0x16b436087348ceb)))))) (q (q (q (q (q (w 0xf6c2b480d708a6 0xcec4e6c427085a 0x230c25184ad0cf2 0xee4424878b0d7e) (w 0x157419688570f1a 0x212444289330f16 0x1bcc226849310ba 0x1e3433a83b9088a)) (q (w 0x1e4400d878f0d32 0x19e61a3842c8ceb 0x1cd4087864307d9 0xec41a284550656) (w 0x1afc42483db1186 0x1df43c283731276 0xfb625689ca8657 0x1bcc19585290f15))) (q (q (w 0x110421a843d088a 0xd841af85508c87 0xcb442b89cd1093 0x1134249815b0aba) (w 0xcbc0c3847c8abb 0xeec28186d1065a 0x157424d8289075e 0x217431188c3110a)) (q (w 0x113424985af0d7e 0x1bcc195878b0f1e 0x110421a843d088a 0x6c34c86750c86) (w 0xf3c4c742898f22 0xb7428183f30672 0xd942a9432b8f0e 0x35c21645038aaa)))) (q (q (q (w 0x21240b787350abb 0x8ac190432b8656 0x19d614489868c87 0x1e1c20285330671) (w 0x1bcc0a583ac9267 0x272c3c4817b098e 0x190420489330b26 0x25425183b50762)) (q (w 0x221422a8509092e 0x210446186870c7a 0x1afc42e893d07b6 0x1e2c1b9893b1136) (w 0x1df43c2851d0a52 0xc2c497414b8832 0x137c39a85990656 0xebc3c8855102de))) (q (q (w 0x21044618885092e 0x226c35f885d127a 0x19d43c6814b0f1e 0xcae3c8801b0512) (w 0xec432084091391 0x125c04a83af076a 0x2104461888508aa 0x24ec44d86bf10ba)) (q (w 0x52c195878b06e6 0x1e443be87850832 0x19d43c682890036 0x115401f83ac8297) (w 0x134400c89430b7a 0x180c33984a90846 0x221424b83b10c5e 0x192c48f88c30c7a))))) (q (q (q (q (w 0xf9444d86bf10ba 0xcae19f839f07ba 0xeb2263c67512ad 0x19d61a084230026) (w 0x1141da83b11296 0x221422a850d092e 0x192c46186870c7a 0xdcc44d86bf10ba)) (q (w 0x1e1428e84c70f16 0x52c3bf839f0ea2 0x12b43c444c78512 0xcb41a988570656) (w 0x1df43c2850705ba 0xf6c3c7844d0ea2 0xcfc0da432b873e 0xfc02283ad0a1e))) (q (q (w 0x180c33986750b7a 0x125c1da83b10c5e 0x1a1c31e888508aa 0x1afc42e864b1186) (w 0xcac3c583731136 0xe7c1f283dd098e 0x1df43c2814b0efe 0x6e144801b0ea2)) (q (w 0x20e20a5c4ad0a29 0x9e42bc41b58456 0xfcc2b542898b32 0xa242c9432b8b06) (w 0xe7e1a384da8513 0x131e12f85850ad9 0xe9c02180130b8d 0xae40d245938756)))) (q (q (q (w 0xc7c190827105de 0x1e1411582451352 0x19d636882430ea2 0xfaa497c3db0ad5) (w 0xfae2b18561012e 0x24ce29583790a29 0x240407080d912bd 0x255e19d842c9203)) (q (w 0x1c52314c6290d21 0x24f4236869182ee 0x22b24afc01b0f02 0x58c4be498f9396) (w 0x27261a3842692fb 0x273618e88870931 0x10b426d81d51255 0xd1c278850310ca))) (q (q (w 0x7562948787115a 0x22b442489150851 0x14541be84590f0e 0x75629481d50962) (w 0x269a22cc787131d 0x15842b183eb012e 0x134401d858f0376 0xcec47187790996)) (q (w 0x10ac213897b01b6 0x10d43a8877d0d66 0x25e22286f3087a 0x17041b885230a11) (w 0xec2e385bd0c62 0x1de447182570372 0xd0c21680db01b2 0x15dc26584cd0676))))))) (q (q (q (q (q (q (w 0xfec2b085670b1e 0x1df43c2809707b6 0x1e0421e84410ea2 0x1e2425284450de6) (w 0x23e43438459012f 0x12ac44d86bf123e 0x1a643c781d50f16 0x1e444af84450de6)) (q (w 0x19d20eac01b0f02 0x1ac31185590b8a 0x16bc2d380ff00ce 0x58c2b589a311e2) (w 0x1c5443c803b095e 0xd844718735068e 0x22b423680b506be 0x10ac213897b068a))) (q (q (w 0x1e1c0ea83f90d66 0x1e0434c87510efa 0x257c22286f30036 0xd1c456403b8f22) (w 0x1c544be842c81ff 0x1e1c456846d068e 0x1e4422286f303ab 0x24044ab43718d32)) (q (w 0x14541b6837d1056 0x12c427085430a3a 0x1e0434c83710f12 0x18f43c8895f0036) (w 0x221424d86c30b9a 0xec3c683b910ba 0x1e040ea869886e3 0x257c22286f30036)))) (q (q (q (w 0xee442e88850936 0x25c3c8803b0f1a 0x1a643c783710f16 0x247c3c8895f0036) (w 0x1afc343889b11f2 0x496092891c812f 0x20ac0b1836d0e2a 0xd14480833b0e6a)) (q (w 0x25c1fc842b084e 0x217431e88850936 0x1a6401d878d0772 0x1114379801b0f02) (w 0x136200dc79112be 0x215a01dc4dd06c2 0x25e256814b0722 0x109a0eac34d0859))) (q (q (w 0x18240a743719092 0xdc6294837087d7 0xc8222cc5690b59 0x116442b45238c36) (w 0xe04005840088b3 0x182606489428b1f 0x209a33ac88b12d5 0x270a34cc32f06be)) (q (w 0xf6c2b246b3816a 0x1dfc34c84a091c7 0x118438a8781135e 0x1e0c3c3889f08ee) (w 0x12c2480c78f0036 0x14a443c885709e2 0x11dc4cf8714922b 0x6c3c184610f02))))) (q (q (q (q (w 0x1cd415d896c9257 0xf8c41489c70642 0x56c00d87830c92 0x19263c885af0c46) (w 0xf841f480b91285 0x40c2298455029e 0x6140c687350de6 0x20a60ad87510f0a)) (q (w 0x255e1de82350a91 0x1e2427088290da2 0x1734324877f0302 0x217436185e30c8e) (w 0x24ac3c589150f1a 0x127c1a987150f02 0x227c239847708c2 0x6c3c187871202))) (q (q (w 0x1e0a324c7910f1e 0x1e2233ac01b0cea 0x267c3c588470d02 0xebc1b283d306be) (w 0x11dc38a87910942 0x19244b584610f02 0x1b0c2e6801b0f06 0x15e233ac6750f1a)) (q (w 0x1e2c353893b07ba 0x8b413d88790bd6 0xc7426f81d11232 0xaec42685990642) (w 0x61437986d10876 0x156c3a887850306 0x188c44d884102b6 0x192424f87910b5e)))) (q (q (q (w 0x1e0c33a84610f02 0x182422a46498036 0x40c1ee83e51346 0x230c3248735138e) (w 0xd4c3a887850d7e 0x1e0423b871502b6 0x1e0c4b5867508c2 0xba44c946098036)) (q (w 0x60c37982bb063a 0x11dc38a815b0f22 0x1e0c33a85af0c46 0x1acc22946498036) (w 0x192439a81031346 0x1c540ad86bf1186 0x19d4230878108ee 0x18243bf801b0f06))) (q (q (w 0x11ac23383388037 0x17a42fd81ec8c13 0x38607081d48bd3 0xee4324c84f0935) (w 0x1a060ed85a28ceb 0xee43c684f910f1 0x5dc24d4901875e 0x217444289011233)) (q (w 0x1e1c456846d0e2a 0x24063c087830036 0x71a275c9bf09d5 0xc1c33e402d805a) (w 0x136401684d68cfb 0x13d41858983005b 0x217444289189257 0x24ac00d49198772)))))) (q (q (q (q (q (w 0xc7415385a09257 0x158c17481770ae6 0x23e4183867d0ef6 0x19f62d786231136) (w 0x169c15386430ab1 0x1e3427c859d0b46 0x6c24d83af0772 0x16bc311885d110a)) (q (w 0x1e24252867c92bf 0x22b423687151256 0x1e1c480878b0956 0x1cd43c1878f0036) (w 0xa8c016467d8f02 0xa8e26c89830b46 0x15440ed88a107b1 0xf3c2a848a18aa6))) (q (q (w 0x30c21249018a56 0x13e419c492b87ce 0x259627a896492db 0x26a24bec0e503a9) (w 0x26f42ce498f8506 0xa9c32185029327 0x1c540b1895e933f 0x13aa4afc8ad08da)) (q (w 0x13bc15144eb83a2 0x162415f859e935f 0x1e043c3895e937b 0x254233ec67d0f06) (w 0x17e40f5495186f2 0x15824afc5c10bf3 0x19f24dfc89b11f2 0x109233ec78108c2)))) (q (q (q (w 0x1e341a083b90b26 0x15cc049898b1286 0x131425385610ace 0x19cc31883e30ea2) (w 0x1df43c2836f0c5e 0x164e4c189a88127 0x1144219842f0125 0x191c47c868d08a6)) (q (w 0x217444d863d0c9e 0x1e3c33e801b07c6 0x267a049c7830a0e 0x1b440be849b110e) (w 0xebc1ca88a107aa 0x262c2a885a30b12 0x6c3c1852909de 0x5ec24a86f28d1b))) (q (q (w 0x199424d815b130e 0x19f4049877f0ba6 0x1e0c346878d0772 0x13ec34085528127) (w 0x14a435644958a52 0x26a4163890c8d03 0x137c2ce85a30b12 0x1a3628e85310a86)) (q (w 0x1a3448c86350e29 0x1e341dc86650936 0x1a5c22684b10d02 0x1e0c049867d0ba6) (w 0xccc44e40938036 0x11dc4b84635865e 0x19f442e864707c6 0x227a346c0930f1e))))) (q (q (q (q (w 0x1134413878706c2 0x1dfc04986350cfa 0xf2c43c46ad8d1a 0x1c544148086913b) (w 0x1a64250847702b6 0x178c323896b06a6 0x11342e9885d0c36 0x168c153878f0cfa)) (q (w 0x1e3400d868d0efe 0x24c31a86ad113a 0xebc2e740878f0e 0xbf417f89a88127) (w 0xf8c1aa80168b9f 0x1e34415893b130e 0x1d443be84c509de 0x18f43c183730036))) (q (q (w 0x21c3c5885d0c8e 0x24ea00bc78f0cfa 0xcec19f877f139e 0x5c3c484a50996) (w 0x1e2c3c7889b123e 0x5e26f867d010e 0x13aa1aac5350b25 0x20ac2a3854306ae)) (q (w 0x14741aa878d0772 0x13142c6877d0f0a 0x135c1d789b486ab 0xd544ea878d0aa2) (w 0x1dfc0c08339070a 0x18f432383e307c2 0x174c42e893b0d2e 0x12ac3c7844d0f0e)))) (q (q (q (w 0x19f4043878b06e6 0x16742c485870f06 0x45a1aac01b002e 0xb842ea86c10d7a) (w 0xb4c3bd81eb0bfa 0x16742b985630496 0x3f40f28201008a 0xfa422a85090a1e)) (q (w 0x24ec32388f90d0e 0x129442e889b0d7e 0x6c00b83550f12 0x21c3c583730f1e) (w 0x209c3bf40178cfa 0x5a08bc33b067e 0xa8c00d84f512d6 0xa8e00d80870956))) (q (q (w 0x8040e686290a4d 0x143c1ad838b0a7a 0x1a1c1d384cb0a12 0x226c35f863d123e) (w 0x1e24252811710ba 0xdcc00b86350546 0x16343c280870f16 0x1e3c33e844d0036)) (q (w 0x21e1f089b0802f 0x25d208bc6a10d7d 0x1552151c6c507c6 0xd8421342d3875e) (w 0x90c36842dd85ba 0xd561d783bb0aaa 0x1562275c3ff0ae1 0x14742d6453d8486))))))))) (q (q (q (q (q (q (q (q (w 0x173e2e786908b27 0xce22eac0bb029d 0x24bc49d4629872a 0x243231ac78b095e) (w 0x164a33ec9a9058a 0x1a5c24d85430b9e 0x1e0c1dc85d30cca 0x15f42ce84df126a)) (q (w 0x16b22c9c01b002e 0x19f42e7868d8a6a 0x1e3427786348b9f 0x5c2be859d0b26) (w 0xd544c7467d8036 0x1e021aac5290b5a 0x126c1aa88ad0cfa 0x1e3427c85cf109e))) (q (q (w 0x24d43c187870b26 0x5c2be85a10b3a 0x25042b543558036 0x173e25689648b27) (w 0x1c5416e83db0d71 0x1674230878108ee 0xd5400d80170afa 0x12a42f785c085bb)) (q (w 0x132c17782ed0392 0x247c18e8321099e 0xcfc2e9889b0c36 0x1d443c282dd0efe) (w 0x168415384df0ab6 0x12840ad84f50f12 0x16741b284770e2a 0x6c00b896b0afa)))) (q (q (q (w 0x1e0431a850706aa 0x15f42ce84f508c2 0x6c00b835512d6 0x6e10781f8802f) (w 0x17fa16ec1c91131 0x108211bc2370bce 0x2b40524355886e 0x10863588498815b)) (q (w 0x1722267c32f08f9 0x13322ffc22f0466 0x54a31ac4e50372 0xff4215467d8196) (w 0x1ab60ed85568d23 0x9aa358c0cb1079 0xe4449046b984fe 0x1b0627a859c8d7b))) (q (q (w 0x132a362c62f0d51 0xb1c2d1435b86b6 0x150419046d189ee 0x210430d849d0b32) (w 0x217444d85d3110a 0x1c5634e85488a83 0x16923a8c5890b41 0x16ec3c1477b8b12)) (q (w 0x5c2dc878c8f03 0x1e262d3859c8f0b 0x227c3c5c4f90aa2 0x5c36387810f0e) (w 0x1e1c460478d8f0a 0x5c3c087850f1a 0x1e062e882d8802f 0x16523c2c10b08a5))))) (q (q (q (q (w 0x2840cd47879166 0x4643ab40298052 0x1e3615d87a88233 0x462414c37308a9) (w 0xaec4e641198236 0x4442e3482b888a 0x11c419c484f821a 0xad418e447588ea)) (q (w 0xf3c46a42b585ca 0x3c00687569133 0x136a450c0090f3e 0x9041ec490d843e) (w 0x25060e084d89233 0x143a169c51d05a5 0x1b14144496b86e6 0x22863cf88a08d8b))) (q (q (w 0x22c0f18369003d 0x1d5c43684ea803f 0x98c2c0856c83c7 0x25c6108855489d7) (w 0x25d6081848b02a1 0xa9c2b086070531 0x181e2ce85a30ae6 0x263e0d4823b11dd)) (q (w 0x9aa4cfc09f033d 0x26a62b8856b0502 0x15c24d8c3f90ae1 0x26d61fc856b0502) (w 0xfe44da826b0ae1 0x23de18688f69387 0x135c26e81d9038d 0xba40ba831e938f)))) (q (q (q (w 0x16fe09585be939b 0x271a4e7c46d0e41 0x23dc3c149d5868e 0x146c00d85148f07) (w 0x1e0e24187828037 0x11f247bc3470671 0x15924ebc5ad0732 0x1a842b249db84aa)) (q (w 0x277e12a829493bb 0xb224f0c3610859 0x278e2d089350506 0x1a6a4f2c4ef09b1) (w 0x12943f4469b875e 0x41c053813893cf 0x41e2528562814f 0x16b24f4c4f90aa1))) (q (q (w 0x12fc3bb853105f2 0x24d42ce887304fa 0x15b42b580a30b42 0xe4c28d49eb8afa) (w 0x236c00b43938a2e 0x1d2c080872a91b7 0x14b428b49ed8f76 0x56c045886893df)) (q (w 0x256e2db895a93e3 0x27ce0f585c50bf9 0x1ed400680090eb5 0x27d639983a88eb7) (w 0x18623adc00f0eb5 0x3c3a28009001a 0x10542c549f78e8a 0x165a4fcc5ad0b17)))))) (q (q (q (q (q (w 0xa7c16545978842 0x100214fc1d704fa 0x24dc1c149fb881e 0xc4079438388b6) (w 0x263e29a898e8063 0x27f60f785310a2d 0x27fe3f784450df9 0x154a500c3cb0aad)) (q (w 0xdcc1d34a038a52 0x281e2be85ac940b 0x252a504c4a50f41 0x14e21bac37506de) (w 0x186229cc5ad0732 0xce2039c07300de 0x18a21e6c3cd07a6 0x14b428c4629882a))) (q (q (w 0x27be0f789ee9417 0x1512506c2ff0b59 0xd40794a0f89c2 0x18a631485ac9423) (w 0x25c2509c4ef0aa5 0xbd42d64a158a6a 0xe1c16e42f58b12 0x126c26685090406)) (q (w 0x214c3458321063a 0x1b0c22186230cca 0x16ec49e85af0ba6 0xa9c16286ef02ee) (w 0x1cc427585a111ca 0x1e0c13887430e76 0x167426f87490926 0x10144c58747095e)))) (q (q (q (w 0x4dc249844d08fa 0x9c444f874084e3 0x22b4227873f0e1e 0x16243a2855709f2) (w 0xbd4294851d0732 0x13ae2c4859c84e3 0x152c138854d0b39 0x1692138c58905ea)) (q (w 0x15442ab85a703b6 0x152e29d88c509f6 0x168c2d381db0aa5 0x158a50bc4fb126a) (w 0x285c4fb4117822e 0x239408b427184e2 0x136439b874704aa 0x168c25581d70582))) (q (q (w 0x1d342b984fb092a 0x16ec13887390afa 0x45e49a84930f06 0x45e08b854b0e81) (w 0x2a41ac84370c81 0x126c24c8255071a 0x1e14053813b0272 0x19642eb888505ae)) (q (w 0x186c30e86210c1e 0x1c3c174810b063a 0x5ec456844f0e7e 0x227c3c187410b76) (w 0xb1415f86ef0e6e 0x1d0c39d8745054e 0x14a42d640a789f2 0x13ac05385a08153))))) (q (q (q (q (w 0x1ce408b89f70b12 0x230c41440a784e2 0xdcc39f41178d7e 0xb061ea833884e3) (w 0xd422a5c6770995 0x19de2018827000e 0xa76256829d13d5 0xec472c42b069d)) (q (w 0x12b44fb81f90382 0xd844724a1780a6 0x285c0d481ef005a 0x28c1328267013e) (w 0x25a472c4ad000e 0xfdc19c4a178a22 0xd2c50b83791433 0x12b43a288e50c32))) (q (q (w 0x100216fc2df00a6 0x1862472c34f000e 0x23921a6c34d07fa 0x1862472c33906f2) (w 0xcb41a5885707fe 0x15c4208834d11ca 0x1d14288805305be 0xdf430c42df895a)) (q (w 0x10462c7834d87fe 0x1044288c5a70ad5 0x145c19783470696 0x104625682df0726) (w 0x1d1416f83931432 0xcac1a7458f895a 0xce42c78381000a 0x1d1416f83930822)))) (q (q (q (w 0x12b419542df895a 0xb7c0a5874512ce 0xedc1d986c48823 0x229c2e686af0a86) (w 0x1bbc21d841f0c9a 0x7841ed841301ee 0x1d2c282856b0b62 0x259c20285290b06)) (q (w 0xd3c26f80230056 0x1224208873d1312 0x1d0c39d87450e7e 0x1d3c19d84ad0ab6) (w 0x8e16f814b0a3a 0x52c3a283f712cd 0x8e01184ad05be 0xb7c28d81f70e69))) (q (q (w 0xffc288434f895a 0x1bbc21d88a8880b 0xf6c014809b01ee 0x1cdc00d82690ae2) (w 0x16c40eb81c30382 0x14a42c2874b13ee 0x12b428d814b041e 0x186420285930ae6)) (q (w 0xec39e8133069e 0xcbc1a3834b06c6 0x1d3c16f814b0046 0x97c4f5401b895a) (w 0x21d445e40238ada 0x97c4c289f70a62 0x12b42be89eb0ada 0x27da00dc01b0137))))))) (q (q (q (q (q (q (w 0x7dc0f989c7098e 0x12b426e81d9000a 0x7e20e0c01b108e 0x28c1318619038a) (w 0x6bc2c2856b0ada 0x70400d84ad09ba 0x27dc0f787348383 0x12b426e81d90382)) (q (w 0x1b320e0c01b108e 0x150c11583bd010a 0x12242e986970a8a 0xd34027804b0e7e) (w 0x15ac39a81c50c32 0x16c41b283690b0a 0x1d3c3a5850513ee 0x137c04d85290a62))) (q (q (w 0x6c42384dd03b2 0x70428b851d0a36 0x14c44fb404f895a 0x13740ec82650137) (w 0x70428b801b108e 0x26a027c04f095a 0x145c027856d0b0a 0x211c26e81d90382)) (q (w 0x10b200dc4ad0036 0xab44d0404f854a 0x1b0a04dc17b0b76 0x1bfa0e0c4a510aa) (w 0x1ff20e1c4350876 0x70e0e1870d086e 0x1f7c3e984450df5 0xd844aa41c38386)))) (q (q (q (w 0xd4421641c5884e 0x7ce06d873c83af 0x175200dc01b0e99 0xd842d1425f82ba) (w 0x5f43a04263884e 0x1e92152c8690d9a 0x2bc07d42df8772 0x1d5a1a6c2c50697)) (q (w 0x33e06a80cf01a6 0x1dda06ac48b1331 0x6c44c7434f801e 0x10460f78a0a880b) (w 0x1c4a263c4891251 0x12444b445058912 0x122e24588668a23 0x24e22a2c48f1255))) (q (q (w 0x123c33e458f82ba 0x17362db8952891f 0xa8a2eac3270c81 0x6544f942a38912) (w 0x19360d8844e8c83 0x20aa33ec5b7130d 0x12dc27146c58b66 0x1a56469869489c7)) (q (w 0x269233dc48d0cf5 0x1403c47138b6a 0x12041aa407780ee 0xd5624185cc80f3) (w 0x24ea240c4830cf9 0xcb448a45cd8912 0x1b160bd86c48cfb 0x1d6a39ac2e91071))))) (q (q (q (q (w 0x904500475b8f6a 0x20ae25284cc8eef 0xe0242ac3bb0d95 0x130442b4867871e) (w 0x12fc260855290d3 0x22a61b98748914f 0x145c28a805303f1 0x7e62fa81bc80a7)) (q (w 0x24006800f0021 0x10842cc4011901e 0x1761ce805c8843 0x15820f9c1f30ddd) (w 0x162c346439d87c6 0x3400781a08a2f 0x66a472c4bd0012 0x17ac30b419b801e))) (q (q (w 0x245627085948c2f 0x19a2494c3f912f5 0x17fc318466986fa 0x24e61b285a29257) (w 0x19ea49dc5e703f1 0xcfc268467b87c6 0x259e12a829692a7 0x25a600780090339)) (q (w 0x122c4c2c1010e3d 0x129433d498782a2 0xb6277802c8cf7 0x1f824c7c57d0b3d) (w 0x4544c2499986e6 0x32c05d86fa930b 0x271e2d98648934b 0x1bdc2d984451279)))) (q (q (q (w 0x1d9a4f9c7830f62 0x282e006800f0012 0x285e08581150e1d 0x21aa502c4891409) (w 0x40c38c486b8912 0x1ce405e87ac9433 0x2f43cb4a1b8dee 0x282a50ec9a50dea)) (q (w 0x243314a0b8fe6 0x198e400800d001e 0x2342400c35f1049 0x32c14c48d18922) (w 0x2886080825e943f 0x288e15681670639 0xb5416b804503d9 0x72c13c81a4944b))) (q (q (w 0xafc0734a278976 0xafe0058005058a 0x276a514c58911ad 0x12fc2ce49db87c6) (w 0xdcc4084a2b8986 0x28b61d583a9067e 0x2082124c1db0491 0x1d1a517c5b90b6a)) (q (w 0x2682518c70502ce 0xcfc1d549a1855e 0x60e0c184a09467 0x146a51ac5ff0d55) (w 0x11044ae4a3786fa 0x135c1af898892bb 0x28e600c81be9313 0x167a51dc1110b79)))))) (q (q (q (q (q (w 0x22ac4bf4a3d89de 0x214251fc16f090a 0x16844554a418772 0xf5c2aa4a43854e) (w 0x1e063c085ae948b 0x291e242816f12fd 0xde629583790a31 0x292625084710799)) (q (w 0x5843e986d90e3a 0x1f5c0ad816f02d6 0x293606385bc9497 0x170a527c1e50451) (w 0x280a528c2fd05fe 0x26843ef4a5389e6 0x77c0ed898f14ab 0x77e11585bb14a2))) (q (q (w 0x2bc14582c514a9 0x8ec11f85c30b0a 0x17c4455428b8456 0xf1c4448321054e) (w 0x8ac0ef828b0fb6 0x1f4c0efc5bb0f2e 0x1b6423684771096 0xd342e1428b8482)) (q (w 0x1f7c11c823d006a 0x1f4c0ef89a10db2 0x11b422784771096 0x8ac14587db0b72) (w 0x24aa11cc7970fae 0x10f4172823d877e 0x21344d08a47138e 0x16b43ef88ab0ae6)))) (q (q (q (w 0x1d743ea87c1140e 0x28fa145c5b90f2e 0x140c45643bf8afa 0x16161688624878f) (w 0x1e0c3e981df0db1 0x77e11c8189030e 0x22211cc061149d 0x2840794889806a)) (q (w 0x50c01b856f0802 0x11e422785a9027e 0xde3eb8a5108da 0x114c1ed83bf0add) (w 0x1f4408a884b0d6e 0x11fa050c5bb0e7a 0x1f6a09fc56f07b6 0x4fc2d385030516))) (q (q (w 0xd4c3e981150b76 0x113c23b87d11096 0x1f5c0ef803708da 0x24d201bc73d0f5a) (w 0x21ec0e1413f8afa 0x1994229849907b6 0x16ec2ee88311186 0x212c3e98115107a)) (q (w 0x287423684770fa2 0xde39e87ad006e 0xf4206838d0c4d 0x126c24c80c1018e) (w 0x25340a8813b0272 0x188441885d7110a 0x70e080861b0c3a 0xd4c0e18a430639))))) (q (q (q (q (w 0x1f4c2dd80a1115a 0x1f5c3ea87c10f06 0xba439e87970eba 0x1f7c44087da8143) (w 0x1e1435b85b50b72 0x227c23087d11096 0x1f5c2b783db0142 0x1e0c0e187d28143)) (q (w 0x70e3ae87d50f82 0x70c230884b0ba5 0x187c420859506ba 0x16d4452831d0c36) (w 0x15cc2be87df1156 0xba439e87970142 0xde3d680370e3a 0x1702050c4090af5))) (q (q (w 0x13ec2d141c38be6 0x1f72145c2c703bf 0x1eb41258255006e 0x1dac51040378f2e) (w 0x15cc471435d8202 0x101c1c38626871b 0x3040638043077f 0x35422984990936)) (q (w 0x191c442883d0916 0x16ec16b86130bc6 0x1f441a987d3022a 0x4cc236844f08ee) (w 0x1d743eb87d50f82 0x40448144018e7a 0x13e43bd85c2881b 0x1f6c44f823b047e)))) (q (q (q (w 0x16e415388ab0fa6 0x8ac18f83190b76 0xf42de43198fae 0x25340a880c1018e) (w 0x4ec10285c10202 0xb5c30985d90bc6 0xc7c18e82ab0552 0x1e5c3ae87d50f82)) (q (w 0x13e4500403d8202 0x81644f813b88de 0x16e43e987df0fb6 0xc6401e85bb0b6a) (w 0x1f5c200871d081a 0xf6099873d0f2e 0x3040638041077d 0x35422984990936))) (q (q (w 0x22140a7815105b6 0x1884418860f0cb2 0x35218cc1150c36 0x10402182db1126) (w 0x54406080c70b7a 0x11221dfc115029e 0x1994229849907c2 0xefc2ee88311186)) (q (w 0x69432b85f10fba 0x22ac15782ab0b82 0x1d743ea87c1054e 0x4541a980eb0f2e) (w 0xf5444444018b76 0x8cc36c87db030e 0xefc03085c10462 0x1d743ea87c102a2)))))))) (q (q (q (q (q (q (q (w 0x7b21dfc22b022a 0xe1c31785fd06e6 0x126424d8049080e 0x199416d80d508a6) (w 0x177441886111186 0xc642008321077e 0xd4c3e981150b76 0x11b422784770fa2)) (q (w 0xb9c17482e50e3a 0x1f5c3ea87c1007a 0x4cc39e87970eba 0xb9c20382dc807b) (w 0xe1c22982930932 0x199451182b50642 0xc641f588c30b96 0x16ec2ee85df1062))) (q (q (w 0x1f4c08a883d0cfe 0x113c23b87d106a6 0x1f5c3ea87c108da 0xd72024c2ad0eba) (w 0x2874024871d05d2 0xdc099803d0df6 0x292c39e87970f5a 0x245a01bc30d0e7a)) (q (w 0x140a01ec61b0c1e 0x1442024c4f90f12 0x4ce24d866d10b6 0x1334268835709d9) (w 0xb6e1eb84a08527 0x170416ec10d1475 0xd5e0608a4c8633 0x159a1aec441092d)))) (q (q (q (w 0x129c050c5630142 0x17042e485ef0d56 0x100625689ea877f 0x1dfa206c6c1089d) (w 0x25143514037806e 0x129e135856c8893 0x1552268c0a304d5 0x61425044ed8a52)) (q (w 0x15ee0ad84a0830b 0x16722e1ca1d0e79 0x222c44f45d99192 0x184e2dd8a468bdf) (w 0x187610582150a31 0x15542ab853712d9 0xb061e782c08a6f 0xc243bf45378a6e))) (q (q (w 0xa0c2d6461f806e 0x12942b34657850e 0x3de01a80f68cff 0x15e2360c3d50d45) (w 0x15e62ca85990816 0x155a1c4c3890a4d 0x168a293c4f107aa 0x1b042274599854e)) (q (w 0x1bee0c584a08db3 0x11c623883cb0941 0x1c5a15ec2bd0695 0x19c247471d855e) (w 0xc8c19384248ebb 0x1dee11883208ed7 0x185c17847978556 0x170230bc27505e3))))) (q (q (q (q (w 0x84450947df8552 0xee437342198432 0x1e3437a484b8776 0x2fc377478d9216) (w 0x25a2444c419143a 0xb142d04893801a 0x106c22948a58b12 0x9141a7441b8c8e)) (q (w 0x106c4d148ab8486 0x202a20dc93d10ba 0xabc36948e391d6 0x13f42ab49038dd6) (w 0xd5434e895a89fb 0xee438a83548d3b 0x1cac08187ea8e2b 0x24ae17685c89217))) (q (q (w 0x1f4a4b4c31d0c62 0x45420d47d38b76 0x25b612587528837 0x1d3c39b82af12fd) (w 0x28ee27785a2931f 0x1f463e880cb0f31 0x239251fc5e312e9 0xe1c22a4a43858a)) (q (w 0xe1e35f86491186 0x1e4a0dac2e30369 0xbfc5034a47822a 0x2bc07a4a4d8a62) (w 0xc8c19288d094a3 0x190e30d864294ab 0x295e091811f0ecd 0xf2252cc0570105)))) (q (q (q (w 0x9543a943c98c7e 0x296e1aa87a48c7f 0x29760bb817d0d95 0x114a1aec3b506b9) (w 0x1682043c455010e 0x171252fc2c50b02 0x1c743974a618082 0x228415780108e3b)) (q (w 0x2400786709143 0x13dc2cf4a63801a 0xbf43ad4a65858e 0x3c3374a6785fe) (w 0x159a534c00d0012 0x1cd2535c25507c6 0x21ca39ac5bb02ee 0x29b62b5856d0146))) (q (q (w 0x224a1efc3df0c4d 0x131c38c420b8416 0x24543df4a6f8f72 0x253248ac7b70f76) (w 0x5ec3844a7182c6 0x5bc0bd86ee94e7 0x34004876294eb 0x201c5344763801e)) (q (w 0x1d8e3f2876294d3 0x29de37b84450f7d 0x126424d83b91075 0xd3c45d4a798926) (w 0x29f6294805294f7 0x66e00680090335 0x1d2a53fc4e10d75 0x40c3d74a818772)))))) (q (q (q (q (q (w 0x20f438f4a838e32 0x1c945314a85929a 0x1c2421b87da94c7 0x17610d805c886f) (w 0x2222513c193144d 0xbec5334889851a 0x12362468a3294cf 0x29c24abc5b912ad)) (q (w 0x120c4ae4a33890a 0x283e2d88a0e92bb 0x23ba1aec5b306b9 0x6bc28b48ef914e) (w 0x257e0ca895e8a2f 0xfaa538c1871491 0x121c51643eb890a 0x121e0cb8904890b))) (q (q (w 0x179229bc1b10a6d 0x16cc4ae45e58922 0xd76241835c920b 0x1c52241c4891051) (w 0x16d44d047158b6e 0x14de12185369053 0x1232043c489010d 0x83c449495d8776)) (q (w 0x123631d848c841f 0x1bba4d0c1650d95 0x574395494f929e 0x5744d04a2d8e96) (w 0x1dac3e0415d929e 0x1c9c08587e69343 0x1eb421a87b0950f 0x1efc21087b08f5b)))) (q (q (q (w 0x28b651687088843 0x1e12544c33b1375 0x183c32c82d71356 0x27264e483389357) (w 0x1b322edc5db0a21 0x5744a7870f02e2 0x1f6c21a87f882bb 0x1eb43df41719042)) (q (w 0xd5444884828f5b 0x261439f48918216 0x5ec37b494f942e 0x2a3620a856e9517) (w 0x187a547c035089d 0x27fa548c4350856 0x36c3778a77107a 0x28d42bc4a77816a))) (q (q (w 0x28de0fb8a36946b 0x7ce05a89a303e5 0x1c3a549c3f30add 0x1d1a54ac17702de) (w 0x5bc30c4a9782de 0x2a6601a80828c33 0x29860d2801314c1 0xadc15c81fd02a2)) (q (w 0x1cd430987810bc6 0x2a6e174885d1346 0x10aa54ec309002d 0x11b439746338c66) (w 0x21743238632953f 0x75a319c9a3016a 0x159a0ebc403065e 0x10aa0cbc1970332))))) (q (q (q (q (w 0xf8c33f41d783ae 0x29de0718a768cff 0xce23bdc2b90ef5 0x83428b4aa19336) (w 0xe0253eca7d1222 0x16ac1e34aa38722 0x2a4453b861e878f 0x5a222c435088a)) (q (w 0x5ec36445ab861a 0x278443c4a7782fa 0x5dc3384a919542 0x2a960b787448ce3) (w 0x24c21efc3e707bd 0x137c4ab4aa781be 0x1224248873e9553 0x124623087828913))) (q (q (w 0x13844ab44898912 0x2a4e2c18a928f07 0x1542209c41301e5 0xd42555c4bf0982) (w 0x22242e1435186c2 0x87c01081c68b87 0x155c26d836b11da 0x3bc2f8402189e2)) (q (w 0x2ab60ba86c891db 0x2abe36581790dd9 0x2ac60b981790d95 0x1bb2348c0dd0d21) (w 0xc344174aad955a 0x10a2244c4910912 0x23dc41244298692 0x24d4493856c8923)))) (q (q (q (w 0x255c3dd482f8b42 0xfcc4aa48f78daa 0x255e1af8426924f 0x3cc07c82850165) (w 0x2ace29488568167 0xdfa556cab11559 0x12244c7437f8722 0x9c012842c9563)) (q (w 0x5ac0b086ca804f 0x1cfc2e68748956b 0x122408a8452956f 0x2aee41e865b1573) (w 0xdcc03389f50905 0x1d1440186e1022a 0xebc1e583d70fca 0xf6c55d49f58912))) (q (q (w 0x4543194abd816a 0x2afe0b787f68c67 0x1cfa560c17d0db5 0x2afc3a44ac382de) (w 0x1cfc0b0871e958b 0x2b260b386ec958f 0x20d2565c4891279 0x20d62448a230176)) (q (w 0x1b72434c4bd10d1 0x288e53b86ff02f2 0xf6c53bc6b71571 0x2b3e32d8482959b) (w 0x1f8246dc24111b5 0x103c4aa4ad19586 0x12241dd813295a7 0x23561ca88d48267))))))) (q (q (q (q (q (q (w 0x45e24481170fed 0x23524cdc3951335 0x256256ac3910c3a 0x8d4372495989f6) (w 0x23ae47589c895af 0x12824e4cab9156d 0x27c3b84ad987a6 0x1de03b805495b7)) (q (w 0x7a280ca2b0a01 0x15aa00fc3950736 0x114256ec59d09a6 0x2b7421348a99152) (w 0x2646013899095bb 0x2b2256fc6b70f09 0x24bc2e64ac982c2 0x2b861dc87ea925f))) (q (q (w 0x12242e687850e51 0x2b8e24486bf1186 0x1b6a2d5c4890b55 0x1fbc3f387eb0f06) (w 0x12242e98ae30d2e 0x1c7c4e686da8f07 0x12242d78ae30c46 0x60c1af855c95cb)) (q (w 0xd1c03f836a8307 0x2ada03fc52709e2 0x71405a83db150a 0x5a2aec48913c2) (w 0x21742f1855d0eee 0x1fc244888b02b6 0x1fe44589f5031e 0xd1c26d804f0041)))) (q (q (q (w 0xf6c572402189e2 0x28042d3822b0ad6 0x11dc451846f0aa2 0x21742f1855d059a) (w 0x1fc0c68021095e 0x11bc4fa888b02b6 0xb3423b88a3113e 0x2a12027c4890b56)) (q (w 0xf6c3a4842b016a 0x230c50b8ae30906 0x122442e85e30d7e 0x1bf446c871e80ff) (w 0x16bc311807f0fde 0x2b640ae455d8912 0x14420aec55d02b6 0x178c39f86db130a))) (q (q (w 0x1576244885d00fe 0x16b246cc3d312dd 0x15402f821b042e 0xa411182270ad2) (w 0xd7c1b2894509ae 0xf6c00b878310de 0x56c250835f084e 0x13c0ae88d90aba)) (q (w 0x11cc1bf85ab0262 0xb3423b88a3113e 0x16d43f740298912 0x57618686c6809f) (w 0x85e4f08abd0389 0x67c10dc34910c9 0x15ac2b6805507fa 0x63c2d3821d0442))))) (q (q (q (q (w 0x1ddc2a88a0100be 0x12bc10b86c7080a 0x840ad8131118e 0x28bc1e5888b02ba) (w 0x228c44f8029009e 0xb34239846f08ee 0x12242e9402986fe 0x1c84263874080ab)) (q (w 0x1afc54a88c30fee 0x17e46b848900fe 0x226423e896d1525 0x261409986db11b6) (w 0x1f8439f817705d2 0x122446b805f0e3e 0x1d0203fc5ab0052 0x57654a872102c2))) (q (q (w 0x17c3f086750fd5 0xa446b807f02ba 0x1d0202fc4890b56 0x1fe3fb899901aa) (w 0x860108aab089d 0x10ac4d4809f0ae1 0x2d4222883e833f 0x27241ed842b033e)) (q (w 0x24f41d78021095e 0x230c2f1807f0c92 0x235c16686bf10ba 0x122402f85ab0052) (w 0x10ac06d819e8447 0x12bc4e4822787b6 0x2a9422783d50042 0x235c166807f14ea)))) (q (q (q (w 0x16ac01482a500be 0xa446b82230d6e 0x138c2bc42238912 0x111618e82e705ca) (w 0xabc07c80db0f31 0x61c01a8445054e 0x8436d86a90fce 0xebc1d883bb0c5e)) (q (w 0x188c35789ff087a 0x16bc2e9893d0c92 0x1d843f187c30ab6 0x1f9422783530fde) (w 0x1f8456180218912 0x16ac01488d70446 0x12bc0cf422380be 0xf6c21588eb01b6))) (q (q (w 0x221403f8a791392 0xb3435f885d1186 0x2ae445444458912 0x11ec22244d78912) (w 0x1adc26b444588f2 0x11ec46b88eb07b6 0x29d226bc48908f2 0x230c03f89c9044e)) (q (w 0x12bc24482cd0d7e 0xa446b844509ae 0x17e111805f0b56 0x1fac56183b9138d) (w 0x88c02f87ef0fc2 0xa624480290b56 0x17e244860b029d 0x3ca03fc2410a4d)))))) (q (q (q (q (w 0x1d4a111c0ab01a2 0xba454d89a3011e 0xc2c4ea42278912 0xe64195830d0672) (w 0x25c25680e10982 0x96e157825a81c3 0x263c18e82bb03e5 0x2584387874f05d2)) (q (w 0x114c1ed842b016a 0x1afc2d788c30c46 0x7ce2448a170832 0x13c410b44458b56) (w 0x228c237889d113e 0x111446b8a2f118e 0x85e01482cd0b56 0x15e2222c5290a05))) (q (q (w 0x20dc51a44d78d56 0xb9411584450ff2 0x1d943f8831d0642 0xc2c45944e38ffa) (w 0x174c31186af09c6 0xa42ad80e10b5e 0x1fcc23c833911ae 0x138e244847b08ee)) (q (w 0x235c27186330e81 0x85e244821708ee 0x12b41cc832b08f9 0x9dc12d4399812e) (w 0x23c0fe8139063a 0x1e0441c85d70c46 0x1afc2d789a30ea6 0x251a09cc48905d2)))) (q (q (q (w 0x122404b85a7159a 0x1cfc4c2813884b7 0x13c23b871f0b56 0x85c3f187ef0fc2) (w 0x2a8439541398ab6 0x230c442878506aa 0xcd41ca86bf10ba 0x25541ed840f08fa)) (q (w 0x85e244849311ae 0x1faa13bc32d099d 0x35c4428a9106aa 0x1b1418e86fd0c42) (w 0x1c7c3cc82e9055e 0x235c18582170fde 0x103c23e8395066a 0xa41cc827712aa))) (q (q (w 0x85e24481390926 0x1c7c39f8985044d 0x1f0c3f187610fde 0x124c46b821703e6) (w 0x130c25341f38272 0xc2c22781b3097a 0x11140da8458842f 0x6d6244852906e2)) (q (w 0x50447d82490115 0xc2c441830d01f2 0x212c0bf80d7006a 0xebc44281b514f2) (w 0x124c46b864910ba 0x1a4410b848908f6 0x7cc09c8029059a 0x2ff)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1116991675178483832),(11,1425502),(13,1058472916629209118),(15,8597106073040023912593),(16,337600488174543443898043720122461256638496),(17,9187577560622870315189),(19,14429577351),(20,9150679563926880575547),(22,75264524642109965081100456),(24,7416311777694326096007),(27,117660227911766),(28,35063091961365645899743306),(29,127008761258150),(30,11843327642267988451354),(36,136905372541104),(39,136354072633434),(41,8707921672960638042284),(42,3383424),(46,130302598029450),(47,16926990787607296603275286),(57,6457072074813548388382),(59,500180370417051505902778155147),(60,12618009843415447429145),(63,1085494517279613073),(67,856689267492555752711668318214),(73,15828247737940170227744),(75,1094504467595583706),(77,436900844592824345),(80,112443752355270242096021554),(83,1121528809910419486),(84,134156593750204),(86,64383048328715367900954771),(89,64078972100324597892792456),(103,716156463526002742),(106,1558295503815794719),(112,8966176092743498653855),(123,7416419864085382987921),(127,1040456872946753735),(131,13651113095330943262770),(139,8634085103187788521498),(140,6715331001493094449206),(146,8966104026352293486731),(152,981886983952629915),(153,4722803349627766784017),(156,74962366915629754383556640),(157,9187564041576979701936),(159,16712097961),(165,1094504467595583690),(174,123155906789409),(184,9150666047630171045977),(191,74962366915629758611415072),(192,1089998118048161993),(193,1013428127148531865),(194,123709018071185),(203,203417369329699),(205,1026919682631073959),(206,94018043199622),(207,8966135551550222188726),(208,124804368777350),(210,14905419600110310195234),(211,95117554827398),(218,4929222291818727117473368379490336),(222,1324087979945549830),(223,1324114368224616454),(224,38689869460746878073749542),(225,10884029392041627942946),(226,128108541436114),(227,819750800968704134),(230,7302553858654636807934968194465862),(234,127008022642823),(235,73148498570861897797746822),(239,136905372401833),(241,601707171482019217629267410998),(245,1342104577746755594),(246,1342130966025822218),(249,74962366915629758410088480),(252,1765440743427858438),(258,1121528813669064880),(261,1026919682966642856),(263,1067478468093370536),(267,8966018442013569163410),(268,1121528813870096557),(269,118210990121095),(273,7932820613957418115208),(283,277328793864097631546246447120),(284,792729752825061391),(286,18777373921608059924081185396179214370),(301,601709892007974790212419543071),(302,2312442300355490579888528234397714),(303,86441664338046867269173273),(305,1121514518809747640),(309,837769598330101906),(310,1089973376620331187),(311,1089971177462849682),(312,981871587366625310),(315,123159933690012),(324,931043344366741608341088960596),(325,136905372278937),(329,891425031574052344718489354278),(334,9187577560622870356153),(335,136351858450599),(337,4722884453457749278807),(338,123155906691105),(346,11806492700365566509081),(350,6752323570481717518472),(351,9187311814154826997899),(352,1085492868750647441),(361,132502963200081),(365,132506251952273),(366,117570471193471488694116358),(367,1080963972637270070),(376,247606446115881701997610811420),(378,136905036882101),(396,16616688732437931716369072554770653190),(405,133605831139541),(418,118211594150041),(421,6789217058629136621704),(422,9187293788211378331784),(423,1026919683100868776),(424,128108541304966),(426,193521630584864),(427,117570471175457090184601610),(429,13208332681419164295238),(430,193522167455817),(440,1085496717242679497),(442,247615514129579596624601300998),(444,1085496717511073962),(447,15705260235),(449,1053962723422060682),(451,38689205319406831163146266),(452,1639371844329496620),(454,1666466566462398514),(457,129207784546474),(460,73450914551758039709048988),(462,13651113095330339184727),(463,1044962121573015718),(479,503637843795665278203456558679590902759458),(483,1085492869220245680),(484,119687788644910898784829456),(485,1085492869623087313),(486,1026944424327389329),(495,19109680895795185690677187267669344262),(501,38689205256323997699883030),(502,8966203116541158547657),(503,12470512453668838203410),(507,133605831172309),(512,1121529913650503862),(514,1117025214175502509),(518,1121530463137857693),(520,1085496716369977517),(521,7859263322892843270280),(525,316941969976580766387864338463),(528,41210611589635994111928267528007516192),(532,968389382095683719),(539,8855401009271242760281),(546,132506923376816),(548,1085497268072161446),(551,15302459549),(556,73450951463257286632898748),(558,125359426855112),(559,833265998702715032),(568,1085492869622661277),(570,125359426699421),(575,576512435457507354),(576,7584096344),(577,190222692999194),(578,100953940049925980071526414),(579,2028404386284037923462673126735878),(580,95),(581,10551947470165694996494),(582,1914086472320417806),(583,10551929453568162258958),(584,73450766964291902170104012),(586,136905372819625),(596,194621209395299),(597,16242262243),(599,15705358563),(600,16242229475),(601,10551929453568162258970),(611,1558304301049438237),(616,950361788171845811),(619,1010272715806825560563807354932),(628,1666456664482406450),(629,16712007861),(630,132506923434160),(638,1085481872895901865),(639,136905573867689),(640,1121530463741853896),(641,132506990485680),(642,12322906983029065572432),(648,1288047087694594065),(651,1117025764669620397),(657,1855553418979311648),(658,269902968788159846498022473777),(659,1085494517279621265),(667,1121528812594897041),(668,1099010266178748588),(670,8892393620597372199057),(672,316949224232501754411876810784),(674,12618090908207934595091),(677,1508763056686776390),(700,931043344366741608341088698420),(701,15101198369),(706,316941062064586814320378339350),(709,136355885498548),(711,10551947485558790660121),(713,9003105606939157643476),(715,316949224343182218854134120480),(716,16712007737),(725,159),(727,28992077918),(734,14351864145614343323654),(735,8265127720761850642528),(736,14315123789751604543522),(737,7896026205551489114135),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,3449143),(742,70375925571666),(743,9187573052624927908041),(744,3547451),(745,27717009502),(746,282280555275775397087943393298),(748,1121530463808946401),(749,1661845856766345233),(753,3514655),(754,576478346570055697),(755,14499591230488700059682),(756,262473513392650549699564290058),(757,14794739135668052885538),(758,14499591248083033849922),(759,132506453811360),(760,16712097976),(761,3186983),(764,1751932143837470730),(767,15089945614031377539106),(768,1396182408629731366),(769,14315123807345938333762),(770,3383607),(771,616564261504849560192244039702),(772,125359024046237),(774,3547447),(775,3383611),(776,3416379),(777,53330340937759),(778,8892393616199057277072),(779,247606446115877198397983440924),(780,5829828728713110102049),(782,129206173704365),(783,14362820694),(785,3547457),(786,4722789852024635015190),(787,2028448957264014187361744988487686),(788,1062974870412394684),(789,14647165200672710262850),(790,3285347),(791,14942313105852063088706),(792,15052993570294320398402),(793,64984485594157584497246239),(794,13208413748962376736809),(797,3481935),(798,3514703),(799,38689869402176441069002778),(800,19949416044135956002979846),(801,1855580361846095904),(803,3514715),(804,576514084926259232),(805,3449175),(806,13423190173),(807,3514711),(811,15839207605),(812,3383643),(813,2842911),(815,132506990280809),(817,1035926881885814886),(820,1058466323049701515),(821,3285353),(823,1080944184179867760),(824,5756041752418271895585),(827,73148498570861901959028936),(828,127008023060630),(829,4243233079294843117655),(830,8929309628392866971849),(831,111829881547431942942285874),(832,132506923581658),(835,3416427),(836,35063092006408789468790858),(837,3481963),(838,134156593365165),(840,133605092483219),(842,614090803299830711702534963232),(844,1089990971021205705),(845,132502963167313),(846,508966138500882464),(847,3383667),(848,3416435),(849,1085497268072218825),(854,1085495067505270953),(856,86441553801713007995387935),(857,14429085719),(858,122408203798455938494070850),(860,851282596369686674),(861,4722911475605470642232),(862,125358487199944),(863,27918336094),(864,1085497268072161425),(865,28455207006),(872,136904701190297),(876,8892393620048958431377),(893,123709018054801),(905,72846488431799447536992288),(906,508963939007463456),(910,1116992773615460380),(921,2842959),(922,436900844861259805),(936,16711614645),(937,4722789854223926706202),(939,819735405792378934),(941,837768498281513018),(942,10551929453568162258961),(943,1876156),(945,981883686357368922),(947,1008886590141939808),(949,1540282755446235158),(952,837771247530205330),(955,72846340947976033335107729),(957,11806492734449621663761),(960,4722789854223926640666),(962,12765570287405265018909),(963,7626800096939074717809861051875424),(964,16712048872),(965,136905372598473),(966,136351656902713),(971,11806492698165737947153),(982,9150593984536695742522),(1000,8043744286519219970071),(1001,123159664664662),(1007,117269494108169190139822114),(1024,1094495120404390089),(1034,8929260079443331440723),(1042,133605361377478),(1043,1089990971021230278),(1044,544987235649716256),(1045,13208386729564038815782),(1046,196819561537571),(1047,9187577560622265974936),(1048,3383583),(1049,2629919),(1050,38687840084672552508801049),(1051,9150621011627119288416),(1052,576512433376854048),(1053,9150666047626010296409),(1054,10551947470165694996502),(1056,3449209),(1057,3088705),(1058,8264979067335235330075),(1059,1094503917638443206),(1060,132506990485703),(1061,131951059804241),(1062,4722911482202540408888),(1063,123615100291544634567647238),(1064,4722803383716452892704),(1065,3481959),(1066,702640713217220636),(1067,1062978719844090060),(1068,2547999),(1069,3547423),(1070,28723642462),(1071,269902968788123804504984715298),(1072,1080949679992578107),(1073,792347517355773034457127649312),(1075,119860794843274),(1076,129207985979596),(1077,1558304301049856026),(1078,1094477525801844870),(1080,8892375605098747134086),(1081,837771247731761298),(1082,16375980203),(1083,2629947),(1084,132506923630800),(1085,136905506832562),(1086,132506923581642),(1087,316941062027643773381307973646),(1088,136905574195401),(1090,3514721),(1091,2892097),(1092,711652309847171095),(1093,132506252288160),(1094,123155906568222),(1095,123155503915032),(1096,34156102444244243623182365),(1097,1026919682631098536),(1098,123157785616442),(1099,123159933100122),(1100,132504909906065),(1101,28186771550),(1102,8892389116999087431892),(1103,15302664392),(1104,9150404814659709632569),(1105,15369453724),(1106,16711590041),(1107,16175112368),(1109,8892357563211104788625),(1110,15302615240),(1111,9150593984536427307062),(1112,11437373169657520209951),(1113,1117015865104793657),(1114,16309330098),(1115,11806492700365767835677),(1116,120410952876179),(1117,136905506963634),(1118,1094504467595583658),(1119,3383631),(1120,132506453811409),(1121,3416411),(1122,1013424825727582238),(1123,136350046101534),(1124,1121528814004633825),(1125,136905372737720),(1126,136353804197974),(1127,16712098024),(1128,2730433392477196206094),(1129,136355549806721),(1130,16174915760),(1131,16644833409),(1132,123708548259985),(1134,8486484121853924925523),(1135,1035930179346415677),(1136,1089973374874959933),(1137,15369650290),(1138,124806650757288),(1139,8634085096041432768608),(1140,8265123215508995563547),(1141,8966158069548493455564),(1142,1121529908683808919),(1143,9150670557827942449320),(1144,4722789838828884639758),(1145,16711983288),(1146,129206173802669),(1147,13577884604425044820026),(1148,3449203),(1150,833263249520951440),(1151,7674750867052342616200),(1152,1085496718383489169),(1153,1116992772810154000),(1154,1585333595798052896),(1155,2028404384168011861222355525255174),(1156,1117021357562339383),(1157,8855419025868774957083),(1158,1044962120431968431),(1159,11806492734450561318944),(1160,132506923581610),(1161,13651108582383788974135),(1162,7626800101776549144912080545464376),(1163,11585073225236054728730),(1164,72846045714490915384860847),(1165,13208990287230585815110),(1166,1094495120404332698),(1167,3449191),(1168,125358487208136),(1169,16712007797),(1170,16710967353),(1171,1094501167718375624),(1172,133605361377415),(1173,123616354679154344234074141),(1174,12322934004627232448586),(1175,9003105606933116969051),(1176,133605361377430),(1177,1085496717980950733),(1178,16712106153),(1179,120410617782426),(1180,136903225057464),(1181,247604330274300416515931127814),(1183,4722789838828884639761),(1184,1044962122311000233),(1185,247615514018863101733507317766),(1187,1099011915513651410),(1188,1121528813870252208),(1189,2028466291749516060052333485178886),(1190,86441664356061815668711446),(1191,981871590654828571),(1192,129207784661197),(1193,1612345298024849446),(1194,126458267320520),(1195,118211594559689),(1196,136905372393641),(1197,1657386792527921249),(1198,12322888965331752198158),(1199,30225285546889652440727562),(1200,38689094625413994817773590),(1201,1121528814205984976),(1202,1121523315976626377),(1203,11437499272096421175318),(1204,29231460130437669527927295134836746972684804685853),(1205,1630361895557619754),(1208,1085497266528559277),(1209,4722789853673566847002),(1210,10551947455322220896270),(1211,3948013091777675517974),(1212,38690090763120168722120729),(1213,14430126215),(1214,127008022913159),(1215,576512433376919584),(1216,13208413754460270772294),(1217,136904701657257),(1218,981870484633411611),(1219,708167594684214036332414230542),(1220,1044962122311319761),(1221,136905574195431),(1222,1414162721943052317),(1224,64987437370481044064665735),(1225,13651712138403350593618),(1226,86441553801710807428620317),(1227,1612413468148555846),(1229,9150670554529273585864),(1230,16309305557),(1231,98416425255046),(1232,1540348726613663766),(1233,4722789838828884672534),(1234,963853886832238615),(1235,12507189738243388162054),(1237,8377239354493023089999500712058906),(1238,1121528813870252237),(1239,1121528813870399662),(1240,1094498968963571890),(1241,1085494518957547718),(1242,1094498968963571893),(1243,1950129011422593056),(1244,1292603465826500640),(1245,14430027799),(1246,136904768413877),(1247,4722888963654916227154),(1248,2271889873848535090615370251567138),(1249,73450582456316567458594962),(1250,1612345848116297815),(1251,544988887534665760),(1253,1085494518957662409),(1254,11806492700365230940177),(1255,123159999938588),(1256,14429085767),(1257,118210789040281),(1259,9003020034147788226716),(1260,901329760518984575619112189995),(1261,111829918476942290041921591),(1262,1878064824006098994),(1263,11437499272096421175334),(1264,128107534688406),(1265,1121530460318908568),(1266,1121528813870399654),(1267,8634058074443668545626),(1268,1121528814205796553),(1269,1121529913650462902),(1270,8855274911783164182555),(1271,1085496717980590253),(1272,67707520536664406315245599),(1273,8264979098123574394912),(1275,810742502202261534),(1276,1117025764334076084),(1277,119861130453138),(1278,129207784300717),(1280,8892375604000980631728),(1281,132506923630768),(1282,1504261105521393734),(1283,136905507045564),(1284,8486321992267675230262),(1285,1008905284121591904),(1286,134156257697949),(1287,13577348635934797389872),(1288,7416311777694326096017),(1289,1121528814205984944),(1290,132505111339181),(1291,711654509138894875),(1292,6862891406993494630427),(1293,7896044219949998620695),(1294,963870386016215063),(1295,11437373169657520111647),(1296,86441664356074460052430873),(1297,123155504037921),(1298,94911671576630870917136428),(1299,1819518574713471015),(1300,134705208270977),(1301,2040037),(1302,8855148809893817745441),(1303,16644964481),(1304,1035914785915191329),(1305,10551974491763392094230),(1307,1058470171944280203),(1308,1324114368224616471),(1309,136905372786872),(1310,1121530463808970936),(1311,15827716260403152658446),(1312,4722875442960160981024),(1313,9187500967539139477657),(1314,1085497267669303441),(1315,6863008500583537827867),(1316,1026944420837302417),(1317,117653515804703),(1318,1121529913650028701),(1319,792729752825872427),(1320,6789217058629136621718),(1321,1085496718316142761),(1322,301758769300455438),(1323,8264983604474263158880),(1324,62870046285209169762017416),(1325,12987588791864161386528),(1326,85771571437601),(1327,136905506594969),(1328,16616688715104353277841031299877453839),(1329,810742502202245148),(1330,1121530463137374361),(1331,103915124400186),(1332,1080962878159519856),(1333,111829881506892948957519927),(1334,9003105606937009922230),(1335,104580717310647218387501087),(1336,1026944420635943057),(1337,1080947480969617441),(1338,86871619936289),(1339,4722789871267900514335),(1341,75264598415575460902961320),(1342,74962330125735402235445422),(1343,38690090848697360352739384),(1344,1080950778497736734),(1345,8043618171433854951451),(1346,708167594684214036332414230550),(1347,8486484144393913065499),(1348,14428987415),(1349,837753100084658209),(1350,133604958683314),(1351,1026907036972097673),(1352,5030634339837428250003716873781398),(1353,133605092925618),(1354,86871888371745),(1355,1035914782559707169),(1356,62871558931738411075223692),(1358,1499230),(1359,136354139668508),(1361,14631395466),(1362,125904685375521),(1363,1094495120404177043),(1364,202325776801809),(1365,16175112400),(1366,85772108693537),(1367,702645114417455132),(1368,74960116142588953004081182),(1369,1085496717980942540),(1370,85771570913311),(1371,8634058098084846125086),(1372,1558295504352665631),(1373,3357676749022323531798),(1375,1053965465220816927),(1376,981863890114265121),(1377,981871586695659553),(1378,1053965468711075873),(1379,981871590655082529),(1380,85772107784223),(1381,70375254458400),(1383,157787099979802),(1384,1008926173902356513),(1385,126458267345096),(1386,132506923409581),(1387,1053921485226065969),(1389,102266997989527),(1390,9187577560622601789650),(1391,4722789871267900514333),(1392,1080983763846643793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12243f286330e89 0x9262448632844f 0x122432481b51502 0x19240108ae0836b) (w 0xadc2e040218912 0x113c0da8020894f 0x11ec24988d7044e 0xa409c81f302fe)) (q (w 0x266c207847c8043 0x9da09cc89f12aa 0x228c04b81391116 0xd7c42341398a52) (w 0x1304250889f06ca 0x1c820bfc0970732 0x227a0f9c48915be 0x25541ed81f31146))) (q (q (w 0x1e1455741f3859a 0xf340c1885d0c8e 0x109c1ed8331065e 0x12240ad84a106be) (w 0x60c50b847e8307 0x12841af842707b6 0xa40bf81f304ee 0x60e244802102b6)) (q (w 0x7ce070825b0e81 0xc6c3a080e31165 0x8ac21682e31572 0x1114424845907b6) (w 0x67a071c52906e2 0x109c06d833b132e 0x59c1ed86ff0856 0x20dc2d587411572)))) (q (q (q (w 0x191c48f80e30ff2 0x174c42e889b0c36 0x1fcc22781f30fea 0xb340c1847708f6) (w 0x38e24480210052 0x235c51784770271 0xf340ba86da8307 0x11bc23b84a10e3e)) (q (w 0x60c07187e50fc2 0xb34014802102b6 0x256c292854881c7 0xee424084e1087a) (w 0x1c6c395872706ba 0x191c3c2872f0e46 0x174c42e86650d2e 0x5dc38f41f38912))) (q (q (w 0x11f41c281f3044f 0x9dc4aa83db081e 0x60c283813902fe 0xb34014802102b6) (w 0x288a09cc0e30926 0x76c0ee824501f6 0xbf40a182ff11ca 0xce41b8844508b2)) (q (w 0x56c294885710d2 0x50e23c847b0926 0x113c5528691042d 0xd3c01a834a82ff) (w 0x29d442381d9053e 0x14c42d3856d054a 0x12b4070834709ba 0xcc4249815b012e))))) (q (q (q (q (w 0x9c037861881c3 0x15cc2d681450102 0x8ac18b8595002e 0x1abc4ad85490a3a) (w 0x2a042e984e10d2e 0xa940b7874f0e96 0x29d41118a970926 0x29d401a848902b6)) (q (w 0x56c0c185ab054a 0xb340bf80e10926 0x8407181390286 0x16e418e40218052) (w 0x13bc18687f902ba 0xb5c12588bb095e 0x26ac330861b0ba2 0x42c17480170906))) (q (q (w 0x15f43fb87e10e42 0xa8441740298912 0x12bc25088ed0ada 0x227c27a836513c2) (w 0x15f42ce8a2b0be2 0xa0c06b82c880df 0x2a4c26989d7085a 0x17c418588731176)) (q (w 0x1a442be89350b3a 0xc2c439856c8103 0x15f43488081095e 0x1dc0d340818be2) (w 0xb244be8309003e 0x1d2a00fc39b0322 0x2aec38787491122 0x225c4c283ea80ef)))) (q (q (q (w 0x22c42580770e7e 0x10b405a80f101de 0xb0c43988bb09a6 0xc041088875003e) (w 0x275c1ca839b0506 0xf6c1fe840f08fa 0xdfc49a84ef15ba 0x16742f882a70052)) (q (w 0x1bc04081310afa 0x21ca00fc2cd0042 0x25542b683fd153a 0x15f42f8801f095e) (w 0xb34010806f04ee 0xb34040815d0912 0x1dc200fc02100de 0x12bc0e2856d07fa))) (q (q (w 0x7c22784f513c2 0x167451585f1059a 0xa7200fc0210afa 0x16e44db40298afa) (w 0x1c3c3a5866105d2 0x122450b8abb08a6 0x16e44dc894c80ef 0x1c7c3f5873f05d2)) (q (w 0x2d40ad815700ee 0x13e41b289e10942 0x15f42ce8a2b113e 0x1de24485f1054e) (w 0x1af414188f50601 0xb3403b827713ae 0xf6c2f88a2b0afa 0x2aec3a04077881e)))))) (q (q (q (q (q (w 0x16ec0da40818fc2 0xc742c2879881c7 0xfac33686230612 0x1cfc1dc8355002e) (w 0x2042dd80e30fd6 0x20624480b5054e 0x1fe43a085b914ed 0x2392071c4890fc2)) (q (w 0xb1416189eb149a 0x16ac04080e314ea 0x11ec22784f913c2 0x7141ed807708ee) (w 0x28ac2f8801f0052 0x842be859d126a 0x67c47584ae803f 0x11641b883388043))) (q (q (w 0x266a014c52910d2 0x26aa03bc2770732 0x20e2040c4890216 0x12244bf40e38912) (w 0x1bbc0b9870e81e3 0x103c54641319592 0x122456781508273 0x51621e85d48287)) (q (w 0x5fe3d88a8b13e5 0x1bc3df85b50b99 0x841ed87b90f5e 0x17a010c47308de) (w 0xec21681b7016a 0x1b5201dc4ad068e 0x90405a887f00ce 0x111454882e30456)))) (q (q (q (w 0x16d43da83cb0052 0x122418687390f7e 0x6e42e484d680df 0x17c17782ed1082) (w 0x97c05d88350bbe 0x12240b082af0b6a 0x1b542ed88f680bf 0x138402f86f711b2)) (q (w 0xec3db806f0f76 0xc3439c810302c2 0x1ecc3d787590ab6 0x1e4c00b87bf055e) (w 0x190a01dc4890e32 0x97c02e80851062 0x281c15f80270206 0xb24073818f0e72))) (q (q (w 0x23b437b815713c6 0x12841fe85b902b6 0xda41b281c50f76 0x167415384f913c2) (w 0x15f42e785f109fe 0x11cc3c987af0076 0x1c643da889f08de 0x122400f802108ee)) (q (w 0x12641d881448043 0xd1439c816f0936 0x191c1ae8483012a 0x21740bf83db0cca) (w 0x10643df85cd0ba6 0x22543dc87b10f66 0x262c3dd40278912 0x131c32c866506aa))))) (q (q (q (q (w 0x24ba01dc30d0e72 0x5a02ec7b9095e 0x1ebc38c81770076 0x1034244857d0f62) (w 0x2254013857d00ba 0x843d787b50ab6 0x25a2013c01f0f72 0x8cc21e84410c46)) (q (w 0x1c54210866d045e 0x1dc3dd84e106aa 0x1ecc3ac87b5070a 0x5dc3df85b30f56) (w 0xe643db87b10e32 0x11f201dc489003e 0x9dc1cc803b15a6 0x1e4c15780270042))) (q (q (w 0x1a7201dc01f0f7e 0x38442387bb09be 0x25c1a383ed0a3a 0x17600f87b5089e) (w 0x1114187823f14cd 0x9ec17840298052 0x188c420831d122a 0x19b4333822f0466)) (q (w 0x1eec27083550e2a 0x1d6439c816f0052 0x1e4c15785b30f66 0x16ac3db81370f7e) (w 0x11ec3da844f08f2 0x1ec4013803b00ba 0x51a014c01f0042 0x24c276403b81da)))) (q (q (q (w 0xc0418e82110c42 0x14a4503865705c6 0x5dc2f88501054e 0x15f43d882770e32) (w 0x1eea02ec489112a 0x13e428e8a8b0d3a 0x167432b82c509be 0x293427f88e50be2)) (q (w 0x1ec43da805d089e 0xa420089eb0afa 0x7e00f8021004e 0x5a010c4891135) (w 0x122400f8027860a 0xa61e98184803f 0x1b3202ec4891051 0x1fe202fc70f02ea))) (q (q (w 0x1d3a037c72b02ee 0x1cda03bc7fd02de 0x11fa049c79b02de 0x9c43a440e18912) (w 0x3b64728a7a81cf 0x2a72013c489004d 0x7e00f81458912 0xf5c02fcab500bd)) (q (w 0x19da0abc15b0942 0x5fe00f895515a6 0x53a0c1c4890b2d 0x12240a9414f8912) (w 0x616244841e82a7 0x12620c8c4890939 0x12240a8419f8912 0x556244815482a3))))))) (q (q (q (q (q (q (w 0x114a0d3c48908a9 0x122422841b58912 0x776244849a83b3 0x108a0f9c489092d) (w 0x122421242178912 0x9c6244845684b7 0xeaa14ec4890751 0x12241d3429f8912)) (q (w 0xafe24483ac8543 0x25321a7c48911e1 0x1224312435d8912 0xdc6244897886d3) (w 0x16ba1bfc4891099 0x122435f43998912 0xe9e244885c8737 0xe21d4c4890d85))) (q (q (w 0x12244b940398912 0xeb624489a28757 0x214200bc489002d 0x12243c243d38912) (w 0x70624481c087db 0x26a206c489137d 0x1224324409b8912 0x97e244825e883f)) (q (w 0x1d4a210c489130d 0x122451044238912 0x114624489c6884b 0xe1a20dc4890835) (w 0x12243c043878912 0x1156244876a88a7 0x1cd222bc489127d 0x122431f44598912)))) (q (q (q (w 0x125e2448a7e88ff 0x1aea24cc4891509 0x12244d0449b8912 0x133e2448a40893b) (w 0x258226bc4890a81 0x28fc1d344898912 0x1e2c405889e89bb 0x138c40588c089c7)) (q (w 0x13fe327821689c7 0x149650e85c30e6d 0xafa2a0ca2b0795 0x15622a5c33f0a96) (w 0x247c4cb445f88be 0xdb41508639133a 0x15f451585d88abb 0x12143ec44e389c6))) (q (q (w 0x20f450c448586e6 0xdb40ec4569829e 0x161603381528adb 0x9c22cbca89053d) (w 0x110c31845af8d66 0xa1c164443f887e 0x273441981508593 0xec40ee44438202)) (q (w 0x173e08081508b87 0x262a2e9c4f90aad 0x8544a445d58b0e 0x154332421592c6) (w 0xb0454c41f383e6 0x1e3a2ebc479089e 0x176e0b7874d061a 0x7ce2d9843503e5))))) (q (q (q (q (w 0x554305c5e3074d 0x5d446c86e88c4b 0x202c23b889f0e5a 0x2922319c5db0ff6) (w 0x176c3fd815b1016 0x5cc39681790dd2 0x3820bcc6330e16 0x157425845db87c6)) (q (w 0x18ce1ea88ac8abb 0x9c231cc0a70e9d 0xb0c07c463f8cb6 0x1e94373818d006a) (w 0x265428880b50e12 0x201c44f814f0b1e 0x163e2dd8a0a8587 0x190e2dd85b90ff1))) (q (q (w 0x6cc0d681b10b1d 0x196e2da87be8c93 0x207a333c5bb0fe9 0xf8c3f5466d8b72) (w 0x224a33ac5b90fb6 0xa0e49a85a10506 0x1eea33bc5bb0fed 0xb142d2469184aa)) (q (w 0x16ec3fd469d9452 0x1ace2da881c8d53 0x167a008c5b50021 0x1c322cfc30911fa) (w 0x16d439746b78b6a 0x1af62dc872a8d77 0x1d2a35fc5b90fd5 0x16e43ed46c38b72)))) (q (q (q (w 0x1b1e2dd86dc8d8b 0x42374c2430b1d 0x460d981ad0362 0x204a385c5b5102d) (w 0x95414d470d8b72 0xa6014889e8e2b 0xf8c150873303b1 0x128c0e64733867e)) (q (w 0x251c2b586830e1a 0x19b431783410afa 0x19d41ee837506de 0x6d40d3881907b6) (w 0x177c461891f098e 0x242c0b082c30bba 0x163436285ab0d86 0x20143e5876f145e))) (q (q (w 0x16e4403889f06a6 0x11dc35e84610d7e 0xf2414f41cd8c86 0x21c1b7806b0c56) (w 0x1f4461863b034e 0x53c0c785dd0bc2 0xf8421580b501de 0x1f2c3b785bb07b6)) (q (w 0x19b435f8353100a 0x209c1b085a30676 0x1a64250815b08de 0x201c0e6889f003e) (w 0x1184361890b145e 0x1f632184770b72 0x158425288571031 0x1f40da865d11f2)))))) (q (q (q (q (q (w 0x1afc23986c31216 0x12c4386866d08ee 0x16742d385730302 0x118400f882706c2) (w 0x201c321889f08de 0x16ac51781cd0b72 0x3be2d3845e80fb 0x262c0dac1c50b39)) (q (w 0xf2c2cd80ee839b 0x161c2c48a2b1196 0xb0e005838081df 0xdd651486570b49) (w 0x140c1e4c23b002d 0x1544424862887c3 0x1f427c892088bf 0x1a222b0c8d70c92))) (q (q (w 0x166e1b984a51246 0x16e628a83911565 0x16f2321c4c11191 0x190c3c4465d807e) (w 0x19b61e585508c87 0x130e4b184c30795 0x118444f849f0cf9 0x1a0e230801e8ceb)) (q (w 0x19f408181430d65 0x227c24f804f003e 0x1bac397806708c2 0x231c0c4818d0b6a) (w 0x442f7815b0b56 0x5a33ec07d11ae 0x63c41383610eee 0x11bc23b889f003e)))) (q (q (q (w 0x442f785ab08c2 0x63e33e807d11ae 0x1aea1b0c5b50dd5 0x25d405e86b70312) (w 0x19f60ad88d702a6 0x137c25189c50e15 0x19d444e8ab3012e 0x247c239846f0a52)) (q (w 0x1184027867d0bbe 0x442f7818f119a 0x16ac463807d11ae 0x1acc26386ba8bbf) (w 0x19f42ee88c30bbe 0x231c2308477009e 0x235c00885ef0b56 0x177e0c788cd00fa))) (q (q (w 0x13c4bb83050cb5 0x13b423080bd0d66 0xf5c0c682410d6e 0x177c033801706c2) (w 0x17bc0ad818f119a 0x1f446b8011118e 0x26543d040118b56 0x167c365859b1316)) (q (w 0x1ddc28e85350b4e 0x227c27c89e90276 0x216c555847708de 0x138c1f181d90cc2) (w 0x56c1b9807d0022 0x13e43bb404f893e 0x2aac02786db113e 0x4403e8067002e))))) (q (q (q (q (w 0x27a2027c49f08de 0x18e444f80bd8a6a 0x1f424f804f0e8a 0x13e008858d0b56) (w 0x8120c6c6750dc9 0x5c555818d0482 0x1d220c6c49f00ce 0x13c0c687450cea)) (q (w 0x44271855b0b56 0x1b842f7404f80fa 0x12841eb88c500ce 0x16ac03e853b009e) (w 0x104414185ac809f 0x15720c6c5290a32 0x280c0c68ab309be 0x1aa20c6c5d50b0e))) (q (q (w 0x12bc1b9856b0e66 0x199c19f818d0cee 0xb042c385d5081e 0x192400883af072a) (w 0x63603e8241112e 0x103c2b5867b0d51 0x169c33b84af0672 0x13b433384df09f2)) (q (w 0x25242ab88d50aaa 0x225c3248011031a 0x5c363807d0482 0x16ac027888d00ce) (w 0x7142998560809f 0x1f44a485570aaa 0x1754569418d8022 0x9040c683d50582)))) (q (q (q (w 0x1f4c03380170d8e 0x16ac03e8649111a 0x19b2027c04f0022 0x227c27c859d0b4e) (w 0x1f4027846f1456 0xb042e9404f8022 0x1b1c1208465115a 0x19244468067002e)) (q (w 0x16ac03e804f08c2 0x1e2c19c404f8022 0x1f4324846908ca 0x163a0c6c4610022) (w 0x153c11f823b06ea 0x154a0c7c01100fa 0x816008807d09f2 0x169c102818f002d))) (q (q (w 0xce427c818d0b3a 0x118423484650c92 0x223a0c6c01100fa 0x12aa0c7c88d02ce) (w 0x13ec4678983092a 0x168c34c86ac840b 0x81427d88cf02fe 0x1214077889686c3)) (q (w 0x54c2f0863b053a 0xb1c2ac8525075e 0x24d42d185a703b6 0x256427d804f092a) (w 0x8142d581a9014e 0x1f4008818d06c2 0x1f4145818e81df 0x17bc07780110b56)))))))) (q (q (q (q (q (q (q (w 0x1f40d680ef02b6 0x1f423b815681df 0x1ba42ab41578b56 0x113c27c83d50d3a) (w 0x1924077801100fa 0x55c0c7815d054a 0x16ec47441578b56 0xf8c41387d2831f)) (q (w 0xb1e2ce8010853b 0xdb428c88f50505 0x230c29481a70b5a 0x5440a185dd0cee) (w 0xb1c27c844f031e 0x55c027801100fa 0x225c2d5888d0c92 0x50c33b4283831a))) (q (q (w 0x113c19c818f15aa 0x19240ab804f00fa 0x63444b85ab111a 0xa0c2c4858f0b0e) (w 0xe20c7c0ef0022 0x1874251836d053a 0x225c50185b91092 0x169c2c38573031a)) (q (w 0x1aa407785890b1e 0x63c27c82830afa 0x209a14ec07d0022 0xe41f187d308be) (w 0xc144d78667094a 0x169c2c385730c92 0x63c27c86a90b52 0xa0c2be84ab00fa)))) (q (q (q (w 0x45444a83730022 0x55c14e86770286 0x225c2d5888d009e 0xf2c4f44039831a) (w 0x14d4008846f113e 0x63e03e80390362 0xa0e25f88791005 0x150414189e90671)) (q (w 0xce2141c47308de 0xa0c26085a71102 0xe2141c46f08e6 0xa7603e80110c86) (w 0x137c31b86a11325 0x129419f854b057e 0x122a163c3e306e6 0x1eda1b0c1150c7e))) (q (q (w 0x130a1bac66305ea 0x50a208c98b0baa 0xa0c2088375022a 0x55c0c785ab014e) (w 0xe414e804f01de 0x23421bac07d0022 0x4541b0861f13a2 0xdd41638373059a)) (q (w 0x63c2d580a70506 0x1f401c84e302ae 0x1c62163c011009e 0x40c23b8a6305ea) (w 0xa0c14e82c70286 0x13c2d5818f014e 0x4401c815701de 0x16242ec404f80fa))))) (q (q (q (q (w 0x63402787e50022 0x1d8a008c07d0072 0x3bc0278011031e 0x1542914011831a) (w 0x13e1f1825a8073 0x443d888b70e41 0x12642b487ae80fb 0x50e294862881df)) (q (w 0x55e28a838f10ad 0x96a0c6c1671069 0x27741cd418f8c9e 0x5541d2825a8507) (w 0x40c12f429d84e2 0x187c183873c84bf 0x441d342c79496 0xdd60a785e305eb))) (q (q (w 0x155a208c02501e5 0xf3c045445f89e6 0xac1b543cf80b6 0xdae0088aca8057) (w 0x168a242c4d30b39 0xea2164c59d0592 0x236444f44958d16 0x97613a825c8933)) (q (w 0x127e0d785890a71 0xde01b83050efd 0x227c23784f11401 0x134e0e889c08987) (w 0xa4a0c4c18908e1 0x18f41d3428f851e 0x13ee115805c89e7 0x13bc2d182871315)))) (q (q (q (w 0x1e8c1f1886a8a47 0x4443145398f32 0x101c02186268a83 0xe1c1f680d50122) (w 0x178c0a880130c8e 0xd6408083ad074e 0x241a06ac41f1596 0xb64020801303ce)) (q (w 0xe9c2f183ad02a2 0x18c21acc39b0c22 0x18c21f6c42f0866 0x38a2a5c3b70766) (w 0x1576174854f8022 0xcfc27fc4ff074d 0x8b411884a68ac3 0x612118c31f063a))) (q (q (w 0xf1430141859296 0x58445b43c18782 0x37c072866e878b 0x396008839a81bf) (w 0x1efa24ac4950a1d 0x4401c44a7855e 0x1ebc56385408b1f 0x1fac08a87ba8a83)) (q (w 0x6a429a88ee8b37 0x16e612a83aa8b3f 0xc9419485090f91 0x20f408a85ae8bb3) (w 0x96c20383ee8b5f 0xd543fd425b842e 0x92420d87dc8bbb 0x1fb42d5874d02f2)))))) (q (q (q (q (q (w 0x238423b846d0ff6 0x5e407180110f7a 0xb940d242498022 0x121c2e282d70bbf) (w 0x54406080c700d2 0xe642e8885b075a 0x118c2ee46278022 0x45408087ed0e5a)) (q (w 0x1f3402a86650c4e 0x1d340bc87731012 0xc243d380110b56 0x924119822f0f1e) (w 0xc640a842498f7a 0x31c15482ab05ce 0xd3c01c80e310b6 0x208a2eec0110732))) (q (q (w 0x189e15382af1476 0xd5c16b82e50b81 0xb743ef4637829a 0x121c31b83ad06d2) (w 0x18de00883990ba2 0x14419c84650701 0x11142768519071e 0x202c11082250a52)) (q (w 0x89640588ac8443 0xe3e35885af0fb9 0x1d340bc82250fda 0xdb418487a70b56) (w 0x196441885290a32 0x13c448642258c36 0x13c62948849088a 0x280c11586270641)))) (q (q (q (w 0x243a2d7c01102f2 0x13bc11488230456 0x13c411285af09aa 0x440bc89110962) (w 0x55a112c3090f4e 0x202c50984b1115a 0x55e27684450a52 0xb6408a88ad0fd9)) (q (w 0xabc18e861b0c1e 0x50c17181571046 0x79410e844509da 0x1d340bc880b044a) (w 0xc243d380110b56 0x55e00b881f0442 0xaac034806b0c6d 0xc7c19085dd05ce))) (q (q (w 0x88600880550c36 0x4043f684670e59 0x10ac3ee4225822a 0x8940a784b3016a) (w 0x441cc885b081e 0x5e42d5874d0f4e 0x88411588d4844b 0x1dcc0bc85ab0e9a)) (q (w 0xe3a16cc7cd1012 0x16ac3a6817906e6 0xa54167831c871f 0x119e00881c9039e) (w 0x208c39682af0789 0xe3c3f6804908da 0x8ac16c82250672 0x1e3c18487a70442))))) (q (q (q (q (w 0xe9c30d885b0c8e 0x55c40d80550732 0x1f340088249103e 0x5e440587731012) (w 0x1263de85ab0e9a 0x28420abc0bb0911 0x47c0a34179830e 0x2b0c23b87e0844b)) (q (w 0x59c3a04249958e 0x1fd216cca750dfe 0xcfc027438f91ce 0x135608387e8809f) (w 0x41c39444f18fda 0x15941f184f0820f 0x159655287f289e3 0x1b4a245c60b0915))) (q (q (w 0x2fc10b45af80ce 0x182e32580208bbb 0x67a313c32f1159 0x9042ab463f886a) (w 0x83e260820e8c87 0x572324c0670dd5 0x15f42b5464b88da 0x4ee198813a8ad7)) (q (w 0x1dea313c3370c4d 0x1d7c31445b58b6a 0x4ce0b681328c53 0x2b4a0c1c5b30305) (w 0x6542f44659865e 0x110e0b084428bd3 0xf7a269c4b709a5 0x16ec26b43df864e)))) (q (q (q (w 0x16ee0c385d689af 0x125a18fc011063d 0x16dc26744978b62 0x16c61578736899f) (w 0x20522dbc10b0e41 0x13c614186a109e2 0x1e622ebcadb0add 0x1efa32dc6fd0176)) (q (w 0x21aa330c6f70576 0x55c3d84663822a 0x1d043f0879b0dfe 0x1084541815082af) (w 0x13602681348843 0x4d60b683bb083d 0x1fe43fe88370f0d 0x16c43a7416d91a6))) (q (q (w 0x129e25387928ccf 0x19b63d282af1041 0x14cc160835f07b1 0x1b321ecc5530aae) (w 0x88a33ac74b046a 0x3440524677830e 0xffc134856e814b 0x1454107851a8cf7)) (q (w 0x1e840658746841f 0x199445f82a08cfb 0x1c840ba86dc8d13 0xdf4092469d94ba) (w 0x14c447a8a06824b 0x1ab61dc87ba8d53 0xd72011c5810045 0x7f42f445818196))))))) (q (q (q (q (q (q (w 0x1ace16b82d5008a 0x227a112c0ab0449 0xa1407946b78e8a 0x285c38c428581f2) (w 0x1ed444f46bb8206 0x261435d87ae8d7b 0x1afe27a889e8d77 0x32c2f185110da5)) (q (w 0x1b6a361c3ad074e 0x291c3cc46c582d6 0x3b609f80ec8d8f 0x96a374c23f14a5) (w 0x584395425b8682 0x10ec37743418e96 0xaec376470b8e9e 0x74c0e584cc8e1b))) (q (q (w 0x284c1cb894883a7 0x1d0422187b0872f 0xfcc215472d8e42 0x1cd653685a08e67) (w 0x1d3637681770dfd 0x1d340bd81730e41 0x1ee425287b68e9b 0x1d8e50487a28ea7)) (q (w 0x17823b5c43507a5 0x16141dd8067091a 0x1dc631e82be891b 0x1172305c0110c15) (w 0x5ac3a5445d91b2 0x1b840c447738dce 0x1b260b3816b0d92 0x562370c14310f1)))) (q (q (q (w 0x9c2038c07101a6 0x8ac01c4777822a 0x20241ce87d48073 0xe7625d84b50fc6) (w 0xe6a362c6c50e7d 0x19fc3a4439b89e2 0x1fe2278c7470e7e 0x1dee3a5867f82de)) (q (w 0x12643a281610e49 0x57402f81310eff 0x1ae42d4856e8f03 0x46c03681588d73) (w 0x1e0e27788ce8237 0x66e0cd88e513c9 0x15fc21585d70b41 0xcbc49343f387e6))) (q (q (w 0x175e4ab8954865f 0x1db2242c485084d 0x1e160ca819912d6 0x1e1e3c8830d0e9d) (w 0x54c0a7806505b9 0xad615a831880cb 0x9c2024c3050091 0x191c08783ad0122)) (q (w 0x1243c74319874e 0xe2e1c5885e8093 0x177214cc2b30531 0x11140a1443b8876) (w 0xf94061829c8287 0xee420e829e853b 0x13bc4c4429f899e 0x50c27643e5842a))))) (q (q (q (q (w 0x3c416883688287 0x281220ec011075a 0xc3437944f389e6 0x1afe35f88ce8bbb) (w 0x152379c4770261 0x191c04340558022 0x13741d383ad0026 0x4438086f10092)) (q (w 0x1c0c44f83530de6 0x1bbc23086fd0206 0x7c23b86ed0bba 0x165c2c2410388c2) (w 0x177453a43a780ce 0xfcc19c43ad8dfe 0x13764f5804887e7 0x6422cbc9b10091))) (q (q (w 0x2ec08141918b66 0x14cc31485548b67 0x15c4024432d865a 0x155428186288a67) (w 0x17761e585548ae3 0xbae175825105ad 0xda04bc0970091 0x21ec02446298196)) (q (w 0x16ce2d989a48dff 0x1e263c381010e5d 0xdde0f483770a1d 0x13ca2b0c0110ac1) (w 0x17ec1a1862b06b6 0xdcc24a81eb0c82 0x7ae0088021123e 0xd0e40781890b65)))) (q (q (q (w 0x199c1adc6750b1d 0x21841a080e28bf7 0x3ea071c0110f76 0x1dfc02f41e183c2) (w 0x56c44586b68c57 0x6000825a8c83 0xa7212dc16b0dc5 0x26043db429d821e)) (q (w 0xaa435946758f76 0x122359c1cf04aa 0xfe402446b7917a 0x996132804887f3) (w 0x1222b7c56f0091 0x21b402444ad895a 0x12ae2ad84aa8eff 0xc6a190c0110641))) (q (q (w 0x156c137431b8022 0x100e2ad840284df 0x1220cfc011033d 0x160c024457d8afa) (w 0x165600885948b07 0x1221ffc3ff0091 0x442a343fd87fa 0x150e00885428a8f)) (q (w 0x9b20eec01103b9 0x15fc024426d8ab6 0x9a613480488aff 0xc72133c2670091) (w 0x442a4431d8022 0xd3e008834e8a93 0x12c23c5c91d0091 0xfdc02444b18ab6)))))) (q (q (q (q (q (w 0xda6008836887ef 0x209a1b8c01106e1 0xcac024478f8ab6 0xdfe008837e8657) (w 0x821ccc0110731 0x441d440218022 0x173600885cc8753 0xeaa144c0110511)) (q (w 0x267402443ab8022 0x52e0a580488f23 0x1220c0c55b0301 0x156c34c47a7904a) (w 0x164e2c980488d33 0x122151c0110545 0x26d402447b59386 0xf4e00883d28f7b))) (q (q (w 0x162a0f1c1e30091 0x440e0458b8ab6 0x1036008840c8383 0x1223e6c8bb0091) (w 0x4420f47d39252 0xfae00883ea883f 0x12228bc55b0a2d 0x156c4fc47d5940e)) (q (w 0x108e00884228fb3 0x1223eec8010091 0x17c402447df9262 0x100620080488be3) (w 0x17922bcc0110af1 0x4455845e58022 0x106e008841a8fdb 0x114a1c3c011070d)))) (q (q (q (w 0x443cb44538022 0x115e00884568f2f 0x11fa3fdc0111229 0x4424d447f8022) (w 0x20062ad8a7c8937 0x75a244c0110911 0x2a9c02441d78ab6 0x636008818c9013)) (q (w 0x122099c0110265 0x204024401f803e 0x202e52680488103 0x382248c4910091) (w 0x4455b40e18022 0x170e00885c2902b 0x1222edc0110bb5 0x233c024456b8ad6))) (q (q (w 0xf1600883c49037 0x16e2221c0110885 0x441ac45b98022 0x207e00888b686b3) (w 0x1252118c0110461 0x4406a44958022 0x18fe008863e81ab 0x13fa312c0110c49)) (q (w 0x4414144ff8022 0x208e45a80488507 0x122361c0110d85 0x3b402446a98d52) (w 0x8e011804881db 0x122a078c01101e1 0x4fc024448b8022 0x1cb6008872c827f))))) (q (q (q (q (w 0x55a092c1250091 0x19ec02441578022 0xe600880388cf7 0x45a35cc6b90091) (w 0x4409a41178022 0x156c008839a826b 0xe762ad839c8737 0xad22adc7330091)) (q (w 0x1e0c02442b58022 0x1cd639a80488e67 0xc62197c32f0091 0x443b543198022) (w 0x4e609c80488ed7 0x122008c01109e5 0x1afc02444f38d06 0xfce1f980488d07))) (q (q (w 0x1eea024ca5f0091 0x12944b546bf90c2 0x186c30289668f07 0x198e1ed8662904b) (w 0x8f2413c4e11055 0x133c3cd423d8786 0x133c3d843c38f4a 0x9541b448298f76)) (q (w 0x5560358154905f 0x1c5a419c4990da5 0x5ec3cd847702e6 0x20cc3cd48358dea) (w 0x20d43cf817702ea 0x11dc0be879a82eb 0x1d5a419c1750e2e 0x35c33b811b0436)))) (q (q (q (w 0x2ac3ab4677806a 0xea08dc11b02f2 0x1ea42ce89390b52 0x20c1d7836503e6) (w 0x46c067806d00ae 0xd423b879b0232 0x1e7c2278677006e 0x34c09e81788077)) (q (w 0x1e7c227803b00e2 0x11dc41986d30126 0x56c41a81750e2e 0xc6c02a861a8077) (w 0x24e20b80f480e3 0x1e3a067c2410ba5 0x7a069c0370676 0x1e5c49540f588c6))) (q (q (w 0x1cbc37583ed063e 0x10d43e7880d0eea 0x1a7402a836b0c36 0x107c3fe41198926) (w 0x22b429a83e08237 0xebc0f9413d8362 0x7ce1ea853c82eb 0xc6e28b82ff04ed)) (q (w 0x19341b2c5ab02b9 0xc6c0ad81b10bde 0x56c09e81b10bde 0x6bc17c87d88637) (w 0xf8629a857087ab 0x11bc2ee44178792 0x1d3229ec5350362 0x1ae42b7809f0126))))))))) (q (q (q (q (q (q (q (q (w 0x25c41608583081e 0x844165853d0d3a 0xc6c20b82f905fe 0x6c40d481af051a) (w 0x1ec2049c15b0a6a 0x17ba0bbc71902ee 0xbfc1b282cb82b6 0x13e40f9431b8362)) (q (w 0x7ce29a81b1089e 0x15641cd8699006d 0x13e43ea8a130286 0xd1401b439b8ae6) (w 0xa0c1ed83e3068b 0x1b5412a85ad0ae6 0xa340be817b075a 0xa9418385350faa))) (q (q (w 0xd9418d81f31582 0xe6a0bec093027a 0x95422785ad0792 0xa94183817d0f62) (w 0x6c4146836503e6 0x24c29a831b0faa 0x24e0d882cb027a 0x6a4509823b0059)) (q (w 0x6c405e844e82fb 0x4428280d2817b 0x18ec3f087f70fea 0x12c434083a9083e) (w 0x11e417f85350faa 0x71c002886681a7 0x8ec25584490c3a 0x34c509817d089e)))) (q (q (q (w 0x6a414680bd075e 0x1f54049813d0362 0x1623b82ff0a6a 0xf8205ec8491365) (w 0x101400b40d38072 0x46a0e3c0050353 0x6c422786a3075e 0x140a08dc53508ee)) (q (w 0x71c08d844f09f6 0x14d400280930362 0x287c4ef8738800b 0x207c174803c8237) (w 0x1fa439487b90216 0x1a1414780a0807b 0xaac2f585c90d4e 0xb8c2b841c78552))) (q (q (w 0x1d640e3803901e2 0x14d40fd853b0f66 0x8447c891f0126 0x2b5455941f3804e) (w 0x1d4c17c8416851f 0x12c4147858d03e6 0xb8c07841f3827a 0x14d428b83d5094e)) (q (w 0x34e17c80d28597 0xf6c46e83450e8d 0x1c143f385cd098e 0x204439380d3055a) (w 0xb2c14781f30f6e 0x24c14680e51186 0x34e258813d000a 0x2a1c39382e908fd))))) (q (q (q (q (w 0x24444f381c683e7 0x42c0ca81e50fc6 0x207c48b82d5055e 0x24c0fd853b05d2) (w 0x174431182550962 0x8447c891f0732 0x4f400280d303e6 0xb2e25287288217)) (q (w 0x16b42b9828f020d 0xb2c0e341078a6a 0x8340788911055e 0x1c44391810705c6) (w 0x247c47c81f30216 0x12c406982550042 0x1404981fb0a76 0x13a40be40d3827a))) (q (q (w 0x14d42d685170ae6 0x42e459807c820f 0x245c3c482af01e1 0x95408382e30432) (w 0x34c0028093051a 0x8447c83990ba2 0x1b841e88276820f 0x13bc4b182190956)) (q (w 0x5f629a81b102fa 0x221426181dd0f61 0x7ce253831d0c42 0x7ca106c5b70fc1) (w 0x84450a83af020e 0x5f41ea851705c6 0x24c069813d000a 0x34e14681b10a6a)))) (q (q (q (w 0xabc2ca88430639 0x15541d7841e820f 0x24c20f417d8a6a 0x14d40f9c555075e) (w 0x86408387fc8433 0x24c29a855309be 0x14d450a87d48433 0x1aa4161826a84ef)) (q (w 0x1cd423e84af0272 0x284c2be8277072a 0x14d40d7828d0432 0xb340698005027a) (w 0xe432f41398792 0xa343df84a7020e 0x2354115854e8073 0xbe42d6841508fa))) (q (q (w 0x24c09e85350072 0xda01cc139000a 0x1ec2083c01f0232 0x46617c821102fa) (w 0x14d409c80390faa 0x77201cc0d30126 0x7ca09cc621110a 0x15cc29a868d0422)) (q (w 0x83408b41f38072 0x167c35b81f30fc2 0x4f408c821110ea 0x15cc3468535000a) (w 0x7ce04980d30072 0x186c03e82a70be1 0x4643f087210102 0x7cc0be868d05f2)))))) (q (q (q (q (q (w 0xe42b9868d0422 0x34c0028093027a 0x6c4261859e8073 0xe6069803909c6) (w 0xe411580930a9d 0xf2c35181a88073 0x34c3ea81b1113e 0xe417185ad082a)) (q (w 0x41c459407d8a6a 0x8ac1c281fb051a 0x11f41ca85550486 0x4f403e85ad082a) (w 0xe417187d5000a 0x8ac2c780d30a6a 0x1f423e83950aaa 0xe417185ad082a))) (q (q (w 0x14d409e8093000a 0xa5c51c8294800b 0x56c32b834a8073 0x173455f407d806a) (w 0x9942b74081902a 0x169c04083db07c6 0x11b4124807d0a52 0x113c01a8223058e)) (q (w 0xb640ad82a50aca 0x90c02c808a80fb 0x3c12284fc8103 0xb0401a807d0102) (w 0xa942b282d9089e 0x1f60ae847902b6 0x15c07980d90ecd 0x295c02640938282)))) (q (q (q (w 0x2bc142814701b2 0x16ec1228a0b05fa 0x204236809313e2 0x5bc0ad82d9006a) (w 0x1f419c82a50582 0x1360ae847908f6 0x195c074854d0055 0x282c15e82850696)) (q (w 0xd4040807d048a 0x1d9a015c15b02ba 0x50402b80f3004a 0x13401589f10112) (w 0x5bc16c803502b6 0x1f419c82a50582 0x960ae847908f6 0x15c039841100f5))) (q (q (w 0xae04580890282 0xac026c241002d 0xa9416c82c1006a 0x9419c807d02b6) (w 0x15940ae847908f6 0xae21a8496804b 0x1ce23b85ab05b1 0xa438181730e49)) (q (w 0x1cc098874d155a 0x1ce230864a8053 0x1ed42cb809f0fbd 0x1b4c455808480f7) (w 0x1e7c1dc83bb0f4a 0x1f434481dc80fb 0x11843cd407d8076 0x144025807d0103))))) (q (q (q (q (w 0x1e9c3ab833b06c6 0xce41b687dd0fa6 0xfe41fb878b126e 0x1ec2cb82690f7a) (w 0x1d5c334879f095e 0xfe449b87d30922 0x1e7c03d859704d2 0x4bc3e981e28097)) (q (w 0x1e44025407d80f6 0x296c3cd404b80fa 0x20c4332846110f2 0x1e4c39b871706ba) (w 0x1d5c334812b024a 0x2d43e9803b013a 0x12b42eb81c50fbe 0x10fa03ec3f90096))) (q (q (w 0xec403580690b8e 0x199415082bf033e 0x2162f088310c76 0x1e4c1ae846d0e2d) (w 0x1e740428779060a 0xcec01d87950eaa 0x2341b687a7016a 0x37439b80d10dea)) (q (w 0x1e2c1be804b0342 0x2043e987df00fa 0x12c07f84ae80fb 0x12e03e879f0f4e) (w 0x1f61dc803b083d 0x14a423280bd0671 0x246a042c4ad1266 0x18fc3d4408b8946)))) (q (q (q (w 0x221402580370076 0x15f4440409385ea 0x1e94049809d915a 0x1f6040879f00fa) (w 0x82040c03b0785 0xa1c0cd409391f2 0x8fc11d8a3b1316 0x34e10282c8817b)) (q (w 0x18fa074c2af0639 0x228207fc0e9110e 0x6b40d982a711e6 0x1e0407841078362) (w 0x41c3af847705c6 0x1d12083c1450292 0xc02083c1070b56 0xc1c2b2411988da))) (q (q (w 0x208c26888e2824b 0x2464453412f8366 0xcd419880170aa2 0x5ce08384c1097e) (w 0x4be00b8309025d 0x5f6157843509ad 0x6c40d981190ebd 0x67e18685648233)) (q (w 0x215c1dc80111005 0x1fcc2608335097a 0x1f940b98807020e 0x68611e841e8023) (w 0xcdc3c7833b0021 0x4608c812f0fae 0x1fcc0be8a2b101d 0x67c0b98807020e))))))) (q (q (q (q (q (q (w 0x4408383090f3e 0x41c0924011802e 0xd543f940118022 0x1543328011020e) (w 0x1264008c173100e 0x46630c8766820f 0x7a092c18f05e9 0xccc235812f8806)) (q (w 0x5f6008833882e7 0x22b20c7c011113d 0x44007419f8022 0x36008800c801f) (w 0x1822004c0110011 0x4422741a98022 0x6c600883cc835b 0x29c20d9c0110db1))) (q (q (w 0x4423a41e38022 0x7ee008863283e7 0x17ba102c0110581 0x440c4420d8022) (w 0x84600884c28313 0x3b2105c0110415 0x441ec40ed8022 0x8ee0088a488433)) (q (w 0x66a11ec0110dc1 0x441e3419b8022 0x92600886828487 0xfca132c01108b9) (w 0x4423842698022 0x50e008814284d7 0x21213bc011151d 0x4404e40858022)))) (q (q (q (w 0x4600880bc813b 0xfba05ec0bf0531 0x4942038095134e 0xfc035833f0ac2) (w 0x1d1a04ac34f06ea 0xcec26484df09b6 0x2f421d849b036e 0xe6430686ef0566)) (q (w 0x1cf438582f50c9e 0x32c24e40bd8b1a 0xb4c2ec428f8f82 0x39431e86870542) (w 0x141c192832305ea 0xbd40338770852b 0xc94191830d0e76 0xa5614a82410dae))) (q (q (w 0x5a14cc3070e75 0xc143d54295852a 0x194442d835d057b 0x1bea160c0cb08aa) (w 0x118c3e142c387ae 0x59418287ab06c2 0x1be416186d700ce 0x59619383250312)) (q (w 0xc143d5810114a9 0x13b2161c06702be 0xb0c36b83d70482 0xa543e481650e36) (w 0xa5427687c882cb 0x10ac05a83ea8593 0xb241d7820507e2 0x1eac080824102c6))))) (q (q (q (q (w 0x1f0a164c71b060a 0x1eac08082c901c2 0x5943e28327060a 0x1f0438d82c30dae) (w 0x1f1438d81630582 0x4450942c182ca 0xb8c0a142c38a52 0xabc19080e90456)) (q (w 0xb2e22281ac8593 0xb2c10e89130d6d 0x1f3c164861b0d3e 0xc143d585290586) (w 0xa543e483270652 0xca4489421d8582 0x5bc10e42c1864e 0x5963be81650f8a))) (q (q (w 0x87619383250eed 0x14a14cc1650531 0xc3414c84ad000a 0x59439d82950f92) (w 0x14e14a87c90a52 0x14c14ac0930581 0x14c18387aa80a7 0x1b5a029c1650e76)) (q (w 0xc3439d41658c86 0x19c1d781648533 0xea431d82bf0542 0xc3439d83250646) (w 0x214c1d4416589be 0xc8c0b284cb0543 0x1df402987c70652 0x1b5c11d87c480a7)))) (q (q (q (w 0x1cec3c0816b02de 0x191c10e416582b6 0xa3e14782988583 0x132c3e784df1035) (w 0xc8c010891f1302 0x1f2c3e382950652 0x1df418287ab00a6 0xb36182877c8587)) (q (w 0x1cec1e2846d0e35 0xb4e3be82af061a 0x153c3e2853f083d 0xc34171846102ca) (w 0x147416987cf0faa 0xea4311868b0bb2 0x1df416687ab0732 0x1cea029c0530f96))) (q (q (w 0xc3417a87ab0582 0xa5415e4165860a 0x87414c42958efa 0x1f0c03d828e843b) (w 0xbd4323864f043a 0xa5418287ab095a 0x876146877d0586 0x87402981650f85)) (q (w 0x1ea029c77d052a 0x1df20b2c4ad060a 0x14e02987950612 0x1e442d3801f0b25) (w 0x54204bc097095a 0x163a089c0690226 0x5f210ec23502d6 0xff40ce428f87e2)))))) (q (q (q (q (q (w 0xa5637982d8833b 0x10aa056c3f50159 0xc540d0428f851e 0x19e40be41a180a6) (w 0x10ac0ea819c8533 0xe4c297814b06f6 0x52e256832b0532 0x10e4218894303b1)) (q (w 0x1974329419d87c6 0x250c22582bf04e2 0x254c3b441d580a6 0x6420ecc1930332) (w 0x21640a74191886a 0x27841cf414f852e 0xa6635f80f084e3 0x173a0c6c6bf0319))) (q (q (w 0x9440fe81cf14c2 0x114c14c80e30bc6 0x1dbc17a83750846 0x1cac3dd874b100a) (w 0x38e02983410d7e 0x57c3fc82650dcd 0x1cac3a58a2d02c6 0xa64148842282bf)) (q (w 0xaf635f87bb06ea 0x3f400b83090f4a 0x4840af874b025a 0x37c21540fd8252) (w 0x1fe441d818281bf 0x27b40c641219042 0xacc3a5812108c6 0x1fe2090c7091042)))) (q (q (q (w 0x1d2c0af816908c6 0x4a437f81208253 0x27c384856f0ae6 0xffc3ef80dd01a2) (w 0x27c21b836a813f 0x1941e041218f4a 0x84c534412980a6 0x20c1a680fb03b6)) (q (w 0x1b9c0c380350112 0x27b40d480ab0252 0x178c1d7842f00c2 0x107c1b5834f06ea) (w 0x1eec402876f05ea 0x1fe43a580cb0e96 0x4842d5809f0fb6 0x20e23087a50ff2))) (q (q (w 0x1bc0d4817900e9 0x267c0ac830d14e6 0x1c2be856f0132 0x56c07e83ff0016) (w 0x1d604184610ff2 0x1d2c0af84630cfd 0x1d604180750113 0x1e9407f846d0d7d)) (q (w 0x27c3fc87db1042 0x118403780750f4a 0x5c41b5406f88da 0x202437f84610ff2) (w 0x1d61ff806f04ce 0x1bc03a830b0111 0x144c2d482e080df 0x1c3bf85330cf6))))) (q (q (q (q (w 0x3f41ff845b00de 0x3f400583830016 0xe8c1e9406f87fe 0x11b4395407589fe) (w 0x1d2c0728611131a 0x20e18587bb0496 0x27b423081330ff1 0x11b4373830d0e96)) (q (w 0x22407b819e8113 0x1c005899f0132 0x5c037826d04fa 0x168441040838106) (w 0x1e94384824b06e2 0x9b413e87db0106 0x10ac00b830900de 0x28c003800b133e))) (q (q (w 0x289c0dd85c48107 0x14c06588b10536 0x2664f680e28113 0x1bc041828104d9) (w 0x27e068842a8107 0x20e01381450105 0x262051c4a51031 0x1bc013808d08c6)) (q (w 0x3de1d8841e81c7 0x1ac03a85c707da 0x14c1ba834f0222 0x1dbc046816f01f7) (w 0x1eec07187f9100a 0x1d2c3ed80cb004e 0x38c0a287a481c7 0xfec00580de81c7)))) (q (q (q (w 0x98c0d440df81c6 0x1cac15382b31042 0x1c2405d842506d2 0x95417a85e30e96) (w 0x2ac04c40ff8f4a 0x23406f80ff014a 0x1bc01387bb01fa 0x16ac07183fb0106)) (q (w 0x20e412881e80df 0x25aa046c0cb06e9 0x1f6a052c37313b2 0x14c35a40df811a) (w 0x3f602985c481c7 0x18ba07fc0530b8d 0x14c301412180a6 0x4b602986308253))) (q (q (w 0x16f2099c0530bd9 0x14c001415f80a6 0x5a6029884e8007 0x121a0b8c05306ad) (w 0x14c16e418380a6 0x76e0298358831b 0x882109c0530c6d 0x14c1f6422180a6)) (q (w 0x98e029854a8497 0xad206ac05301a9 0x14c032426780a6 0x7ae02981ea80cb) (w 0x1aea029c0530129 0x4bc4fd40958292 0x3560b180d4825f 0x58e15286c900bd)))))))) (q (q (q (q (q (q (q (w 0x240a136c10108a5 0x188c2a7831d046a 0x80c26942818732 0x184c2c783b504f6) (w 0x5bc3b5837f0936 0xace0af812884f7 0xd3a150c2a11055 0xc343a5407580ea)) (q (w 0x1eec17285c102e2 0xb5a15ac76f100a 0x1c2215fc2d5008a 0x5bc0b387f903c6) (w 0xb063a583410ee6 0xa46211829106e9 0xb9c42988f9038d 0xea4010858f094a))) (q (q (w 0x201440c805d0a9e 0x119c10942c38ede 0x122c30d860d03d2 0xb0c02a83990b72) (w 0x20643b788051026 0xb360af85c083d3 0x83a169c16f0e71 0x78450142d791ca)) (q (w 0xa940198a950162 0x8fc0ad8a750926 0x81427e817c83c3 0x2a5401983cf03c2) (w 0x56c11f82a514ea 0x1a443d241e18926 0x245c43b80e885bb 0x916122845e85f3)))) (q (q (q (w 0x21e0a8806b010d 0x5c41b5843d0251 0x4a617a85e30226 0x191c2f183b5010d) (w 0x72411b408785ea 0x17430082e505ce 0xbc14242ff81d2 0x9f42b7428581b2)) (q (w 0x1a6407a4287850e 0x104c21540f583e6 0xd1c0cf40b38166 0xc2182c7a70603) (w 0x15434b403181b2 0x241a488fe8617 0x2602d805902fa 0xa92186c15b1321))) (q (q (w 0x16ac0ad830d0942 0xc6e25082d8861b 0xc362d5815b061a 0xc6e2d5815b0635) (w 0xc60f981410061 0x3e407980b10011 0xc4152802f050a 0x56c186831b01b2)) (q (w 0x12840ae40098b56 0x262d5815b0012 0x1ec2018ca970fe9 0x7cc02f40f985a6) (w 0x241b385ab054a 0x2401782948013 0x16ac37940098b56 0x7cc0978428805f))))) (q (q (q (q (w 0x3cc00380b108c6 0x240ad802f01b2 0x56c01780d90166 0x5f2017c009000e) (w 0x1c10d897b02e6 0x56c06c80f30162 0xbc0ae82d90012 0x118c32540078b56)) (q (w 0x4c4132805e8013 0x37445c40098012 0x2c60d884a0805f 0x56403686710ecd) (w 0x11b43a6869d01ae 0x11840ad802f000e 0x19c42df406d80e6 0x1184036812b023a))) (q (q (w 0xbe0038073005e 0x1b621683470359 0x2ce38c81610e71 0x8ea06bc5ab0f01) (w 0x20ba06bc0d702b6 0x3d206cc47f0626 0x16ac06b805f005e 0x35e13b822280bf)) (q (w 0x17c1af81ad02b9 0x103c21340dd8b56 0x374097842681eb 0x8cc2e0411d805e) (w 0x37407a811c8257 0x3d4068842c81eb 0x16ac02f82d901ba 0xea06ec57b00bf)))) (q (q (q (w 0x4b207ac0170612 0x158c2bb85750b92 0x274c01d82550c6a 0x14844c0833b067a) (w 0x138441684a50a3e 0x47625c8021123e 0x215c1bd80d70231 0x574003815b0a2a)) (q (w 0x47428440d7854a 0x195208ec4a506e6 0x165420584470266 0xc5c1d983b7092e) (w 0x256c50785430fe2 0x47456280d70a3a 0x12c4075841909c2 0x1abc34b807715a2))) (q (q (w 0x394350868700aa 0xa406e80f90062 0x16ac3bd802f0b56 0x16ac06e802501ba) (w 0xea06bc02f003e 0x2d406d82a7105e 0x88c1a881d70b46 0x5fc32c80350f1e)) (q (w 0xa940ae8007003e 0xbc0ad84a105b2 0x56c02f84a101f2 0x6b202fc0d70b56) (w 0x17c017801f0302 0xbe2d580dd02ba 0xd43ee805114b1 0x1e2c04f81a90232)))))) (q (q (q (q (q (w 0x1c0ad812707f2 0xbc152815d05b2 0xbcc0a34035803e 0x9bc1704051815e) (w 0x48c0f8805f8606 0x16417b82250232 0xbc003815b035e 0xd4152815d05b2)) (q (w 0xbc028805e80b3 0x2c01a82fb02b6 0xbc16c815d0246 0x2c0fa80168017) (w 0xcc079400b805e 0x3440558051001e 0x56c0058119023e 0x57416c802f000e))) (q (q (w 0x2b2005c059054a 0xcc0be800f04c2 0x47c06880ab02f2 0x15c02d81190446) (w 0x57415280590016 0xbc003815b05b2 0xa5423b862a800f 0xbc18380070017)) (q (w 0x3e2d58ac4800f 0x199424485c30251 0x3fc125402f80aa 0xd603581688067) (w 0x126a028c0b50fbd 0x125202bc3d30d36 0x1ec2022c045008e 0x11e3a0879b083a)))) (q (q (q (w 0x206c02cc4f5033d 0x1d8402987e680b7 0x17e1d7871280a7 0x27e2b080750fe9) (w 0x6fc055c0fd0bed 0x9541f187ae815b 0x34642287e0815f 0x259c06bc3110d65)) (q (w 0x252412086cc81b7 0x3761d78a810776 0xc03481110c49 0xa6c15881bf0bea) (w 0xe64306825512ce 0x3ce1628a5081d7 0x1b8a08cc0cb0e29 0x257208ec7a10eba))) (q (q (w 0x3ea08fc6d30b5e 0x47c065848d0dbe 0x18f448f81d9023a 0xbd4010810d0bc6) (w 0x36c110411d8d86 0x1fc43d8879b0196 0x183407286110eca 0x135c3a5411f8732)) (q (w 0xb52091c74f0cce 0x202093c255062a 0x12cc29c4081915e 0x4be21a836a825b) (w 0x1f203ac43500e9 0x70c01c407d8196 0x1c5c06a87988263 0x3563ce87550f26))))) (q (q (q (q (w 0x4ce20f83a1034d 0x42a06ac0d50f35 0x178c31181510266 0x39417a83991186) (w 0x50604a814902ba 0x1c7c31182e901d1 0x5041cc87af0fde 0x5140a4815d01aa)) (q (w 0x162c0d5824681ab 0x145c0a180a90366 0x1ac15941418a52 0x4a402b834f087a) (w 0x1efc2c789050456 0x170c3d98759094e 0x34408a810f0d8e 0xbd42f18113110a))) (q (q (w 0x1e4c482812880af 0x22142e187b30f7e 0x198c215410f85ea 0x4cc0a841298f46) (w 0x1ec2099c2f50bc6 0x1fc0d6410f821e 0x15c28881330dba 0x178c46180d50612)) (q (w 0x1fe00b80e505ea 0x1fc0a3c1490049 0x2d403687d080ff 0x5143cc82af083a) (w 0x52456887ef0f5e 0x842036c0d500fe 0xc243c9805d0456 0x1fe03680170f7e)))) (q (q (q (w 0x192406ac1070b65 0x90452241598f52 0x5ce16485290b5e 0x263417f81890e45) (w 0x187c09482550b66 0x14ec0b98785025a 0x2d41848067022a 0x5c1848159002e)) (q (w 0x230c34385e30c1a 0xbd41cc861b0c22 0x154244848b01ca 0x58a0b9c07f00da) (w 0x5cc0b1c15b05b6 0xf120b9c06d0292 0x16bc38b81070f1a 0x1ac4279861e82f3))) (q (q (w 0x5e623b817882ff 0x122c00b830902fe 0xe642f1862300fe 0x58c036817305ea) (w 0x196a03fc06d0292 0x1bf20b1c5410312 0x52456381670312 0xabc0b1841c82e7)) (q (w 0x188c00b83090f32 0x1ebc3f781730732 0x1b60a4806d00fe 0x2d4065814b0c3d) (w 0x52e08386d480ff 0x50410f84490359 0x177a0a0c5290596 0x3f411885b505ce))))))) (q (q (q (q (q (w 0x93c0d0415f82be 0x17408780f106d2 0x129c3d887bb087a 0x1d6441487bf0f26) (w 0x5c42e041638f66 0xb9c17280410466 0xeac110848b0912 0x1ea441082550846)) (q (w 0x5ce08a880d0eea 0xbe017844106d5 0x5cc3d2876f100a 0xee420f417f80da) (w 0x5140b1817f0353 0x8cc109417f80da 0x122c02e80690357 0xbe40a782e7018e))) (q (q (w 0x1fc43fe87f904aa 0x5fc3cd88b30eca 0x5140368163022a 0x1fac0d487e0829f) (w 0x53e036814f02c7 0x41c2d984770ad1 0x8742f186d502ff 0x1e4c25387bb05ea)) (q (w 0xbe423b8860835f 0x5140d781150f4a 0x6aa0d8c06d029e 0x1b3c36f805d05ce) (w 0x5e20d5c5af0502 0x1ac0d581070b66 0x122c244862300d2 0x5cc0d885e50732)))) (q (q (q (w 0x53c0a281af022a 0x11dc04a417980da 0x196c08386da835f 0x1e641578967043a) (w 0x1fac1cc860d028a 0x53c0bc87af0fde 0x32c06c414f80da 0x3e406881450076)) (q (w 0x1c0b782c70292 0x41c37b4179829e 0x176c16341b18daa 0x5e40d88115000e) (w 0x6ce0a7816b02ce 0x70e36281e30df9 0x5240d981d7958e 0x53e0bc814f02ce))) (q (q (w 0x1fe40a2802f0f49 0x1fac402876f0f76 0x1b9a0bcc06d1042 0x19c2d982bd03c6) (w 0x51424584890f4a 0x1eec2cd87eb02f2 0x9d40d0417980da 0x1740788369087a)) (q (w 0x1d643d984cf021e 0x129c3d887930f7e 0xb9c172812a8367 0x1e6c078858f02e2) (w 0x6a43b287f11166 0x6cc245848900d2 0x107a095c179028a 0x4ac0b141b395c2))))) (q (w 0x31c055406d80da 0xc6412e83690072 0x3a41b9822f0466 0x1e4c25387b900ba) (w 0x183431187b30f7e 0x1e141cc885b0226 0x55c0e50d0e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,103375628089504463476408327),(1,1769933346462318598),(2,16174653495),(3,1761313),(4,123709756260385),(5,15100788769),(6,98967590600843),(7,128657893703713),(8,1121528813869998255),(11,174),(13,1058472916629209118),(15,14631493746),(16,420),(17,1121525514999603314),(18,132506184826913),(19,187),(20,1245217),(21,4464621029226963460152),(22,75264524642109965081100456),(23,2454419179369517896171386722058271),(24,1035951070201561121),(25,2028481147634597968354644743766022),(26,15089702383366206349327),(27,14362787926),(28,93702598165047054264844328),(29,12214255649),(30,4746623645332425819207001845456928),(34,58830448975883),(35,554653359365788907763149307926),(36,136901345615986),(37,986406528108871734),(38,16174686353),(39,12618090917005437362198),(40,120410952581143),(41,569518308734706944346763288598),(42,413),(43,41210956484709903032618051183141183515),(44,136904835915995),(45,136904701599858),(46,66524144861216),(47,72846488039968137544138784),(50,963203790936997240536834424849),(54,74961924220795238425559071),(55,131956093378672),(56,4026990640),(57,14698135585),(58,4464548962832469975062),(59,1117015863494377505),(60,12618009843415447429145),(61,8338914727845095194738),(62,8080493622094966546455),(63,71032915135853724371771415),(64,9150666047630171619382),(65,34758794281953104350126102),(66,1085496718316494962),(67,2332724721747607972695350010175514),(68,421969577030705656456758333513648002187274),(69,13208990287238907355206),(70,391843406298734618),(73,371),(74,981886983817388059),(75,129208120197234),(76,72542412077327681185513490),(77,53330005327897),(78,136905372688498),(79,69521499165550797536878614),(80,112443752355270242096021554),(81,8855491060922825105507),(82,110025605532102609328627788),(83,1121528809910419486),(84,134156593750204),(85,337598991677426495457015906797862787481631),(86,30829084315358019092299782),(87,65893319875754501448589363),(88,123709286514833),(89,837756402578964513),(94,7895918115859816964126),(103,9187564030580252598417),(104,8265123232001669980187),(105,9187564043776405455000),(106,1013389634442616855),(107,777461105199692869254003482673),(108,4243016879569996300310),(109,6369444173131509922946491580030998),(110,75264155454989522656960542),(111,72543444887774695153459226),(112,6107578394),(113,14942407690241203429452),(114,416),(115,1053962170175938590),(116,1441218405239021600),(117,20106906165908874219120715119674408966),(118,136901278662770),(119,86446239720617418101612566),(120,4026990624),(121,9187293788211378331798),(122,442401),(123,6510190624),(124,1008908581716049953),(125,2028481147029101851726919432847378),(126,1823976541990764550),(127,1841990940500246534),(129,123709487775768),(131,15100747921),(133,792356586808438597562869219360),(135,41210611589652314130715559830273384471),(137,1288079523354763275),(139,1053965464550203418),(140,93695994163116321102151711),(141,767579045237236939775961128998),(142,569507429509166582305967570975),(143,4543720319922956357463370306420767),(144,1824012830304206920),(145,614090801750051959004069101598),(146,47834259308566),(147,94904919856627961284608033),(148,7018293143788341619373525996847135),(150,57494912166266087438690674832132268058),(151,66526963752992),(152,51509653890049997393332488773183012898),(153,12765583798200791457818),(154,6509813777),(156,176478126473248),(157,1121528813467541680),(158,16175030445),(159,16711491698),(160,74962293205223455478489203),(161,132506923270320),(162,183),(163,132506183802911),(165,1013412181007876112),(167,9150625511933110804511),(168,1288047087694594062),(169,1288047087694561294),(170,1288046537603203079),(171,554663030920027897868583698464),(172,74961702670661283089670159),(174,123155906789409),(175,53171574250564517535711672885842100230),(178,71032915284528045936205938),(180,15089702383366206349318),(182,931005871798895180185370263648),(184,14351814606019314769930),(185,5030631847935023776678176526434335),(186,114907086069847),(187,1008908581581832225),(188,74961924193756043509235743),(190,14228750536),(191,708169711411432707530768515103),(192,1040451375120064627),(193,247605841542286926641138581510),(194,465522895143708307142464802077541291606022),(196,132506251927705),(198,14351832620417824284678),(199,1843400),(200,12987052816778589241376),(203,203417369329699),(205,9187564043223227007144),(206,57491565274016088894047071543708762118),(207,1794248),(208,279804675603032994063516573730),(210,14905419600110310195234),(211,190221619118106),(212,7584096288),(213,2765540154109474088234639681978930866939838470),(214,1638557),(215,1013429775408291867),(216,1013412174632255504),(217,1080983763846643744),(218,1121530463070642386),(222,1324087979945549830),(223,1324114368224616454),(224,517972787932479526),(225,68010120845394087269113880),(226,128108541436114),(227,4126125166018348756271647798104106132606124066),(230,1121530463808839890),(233,1612345298024603689),(234,2121223767992764310939437550431490912765405526086788464646),(235,8302016704755523657752),(236,196828017123363),(237,145657469609199642671983077534381105168402),(238,193520556703776),(239,136905372401833),(240,72846451389718905391685665),(241,123705595469969),(244,21925134060230659347520825251581982248843505516550),(245,145657968881091017273216736967960660426762),(246,1342130966025822218),(252,1765440743427858438),(253,132505849700497),(258,132505379938449),(261,98967926169768),(262,16175079584),(263,1058470170803470504),(265,136122750940485778154724214206602305159174),(266,1121528813870252205),(267,1540279456911376406),(268,8892375601801084854448),(269,118210990121095),(270,62126165319697),(272,30225322453890797161152543),(275,981870487184031777),(283,277328793864097631546246447120),(284,792729752825061391),(285,123705796829329),(286,1085496718383448252),(289,132505849536688),(290,1085494517749325969),(292,136904701649010),(293,15052993577442018517068),(301,1035907085977788447),(303,10551947467966604615705),(305,1837530777085706321),(307,435578046205519662110949182453532078579718),(308,9187446934790850691186),(309,132506251952285),(310,270248416054075421),(312,1040449724912812182),(317,2454448891441839511367138140241951),(321,63779392602162),(323,115461137539186),(324,113652751966364216383438932),(325,136905372278937),(327,986406529585971350),(328,18136064266755552825303066),(329,891425031574052344718489354278),(332,8855274910680699306016),(334,104584702257691367991140371),(335,100949475338879189205049358),(336,517972787999858726),(337,517970588104065111),(338,123155906691105),(346,39880612835046621321395870992745816074),(351,1414163272303001611),(352,131951999451169),(353,4868357695575536308212293714706464),(355,14362001441),(356,11807001703885046210592),(358,247603725516224686323537100806),(363,1058456975187476648),(364,123155906756641),(366,8855274924974552252467),(367,1080963972637270070),(373,11585073224685896048666),(376,247606446115881701997610811420),(378,428),(380,36574249064727902658232346),(383,435612939698086789559169020407340656230416),(384,127008291610823),(386,127008291610738),(389,369),(396,409868250168680467),(399,175925887369248),(400,175925618933792),(406,132504910004400),(407,126458267345010),(417,614091105567922362042925965335),(423,17594266599438),(426,193521630584864),(429,8855148803290304872478),(430,10551803340134145040406),(436,30790016974870),(437,6510280736),(442,17594266632214),(443,1630361895557357579),(444,1085496717511073962),(447,66528238829624),(451,436899196801646618),(452,1639371844329496620),(453,269902968788146322503121567778),(454,1666466566462398514),(455,8634112177563386011744),(459,1121528813870227632),(460,432),(462,1666451723256750181),(467,100955858443749600448995345),(470,123155503128600),(479,503637843795665278203456558679590902759458),(482,1441184320109928477),(489,53332220182560),(495,2332724718724998253256490438705158),(498,9187564043226314358957),(508,120410953375858),(512,1121525515335155826),(518,63779392733266),(525,3579078225698459222047),(526,2176968032515577339926),(527,6510215200),(528,86446239720617418101612558),(529,32989308665882),(545,2176931990524217401358),(546,132506923376816),(552,66526963695648),(555,17594266599441),(556,53330273763357),(563,792375319070627035314632597536),(575,517946946456313882),(576,7584096344),(577,190222692999194),(578,9187577554025263587538),(580,409860003831472150),(581,409860003831472142),(583,10551929453568162258958),(586,58830449360938),(589,66527433523256),(591,1121528264315601077),(595,1116994974383554617),(596,194621209395299),(597,15705333875),(598,129208120270962),(599,15705358563),(600,15436898419),(601,10551929453568162258970),(616,950361788171845811),(618,916146359274931756155043266610),(622,1121525514999611506),(625,136905372737650),(629,16712007861),(630,132506923434160),(632,7505070978810781734718419558088734),(640,1121530463741853896),(648,1288047087694594065),(657,136905372786869),(658,963870386419859479),(659,1085494517279621265),(667,1121528812594897041),(672,96722109187342873920225336),(673,1657386792527921232),(674,12618090908207934595091),(675,1657386792527724592),(676,1657386792259289136),(679,4026925088),(685,118211795402866),(686,32438814507037),(688,56630755123222),(693,136904365981810),(694,190229135450194),(696,132506990379184),(700,113652751966364216383176756),(702,16712114290),(703,136905641074802),(704,86441406101657428185833501),(706,1288047087694561297),(711,3758489632),(716,16712007737),(717,8855419042361449373723),(725,159),(727,819734300642762767),(728,819742001720664094),(729,1013393482733314071),(732,517946396431958042),(736,14315123789751604543522),(737,193520556679200),(740,15089887040847405711394),(741,3449143),(742,7181394002),(743,10551803340134145040398),(744,3547451),(745,1121528812326690992),(746,136905372786901),(749,63228026216474),(753,3514655),(754,17594266632209),(755,14499591230488700059682),(756,32040223802813787805122570),(757,14794739135668052885538),(760,16711614578),(761,3186983),(764,1751932143837470730),(765,74962256073004392680521758),(767,15089945614031377539106),(768,1396182408629731366),(770,3383607),(771,616564261504849560192244039702),(773,343),(774,3547447),(775,3383611),(776,3416379),(777,53330340937759),(778,8892393616199057277072),(779,247606446115877198397983440924),(783,14362820694),(785,3547457),(786,17044175241230),(787,1794261),(788,963870379506655255),(790,3285347),(794,13208413748962376736809),(796,1085462078800461854),(798,3514703),(799,1585333595798167584),(800,1085491215857885214),(803,3514715),(804,1116971880478400527),(805,123160000446497),(807,3514711),(812,15436800213),(816,1116994972370288697),(819,1116992773749678110),(821,3285353),(822,1117024661197946937),(823,1080944184179867760),(826,886437612163849164542370693178),(828,127008023060630),(830,8486322015906839584791),(832,132506923581658),(835,3416427),(842,614090803299830711702534963232),(848,3416435),(849,1085497268072218825),(852,1121525513388925042),(854,1080966171660525626),(862,123708481421370),(863,1080966175620202557),(864,1085497268072161425),(865,6715263409007521685530),(867,8043618185727237677083),(872,136904701190297),(884,1085496718316134569),(902,702645112874147868),(910,1116992773615460380),(918,554653358480336185025299095566),(921,136905372786802),(936,16711614645),(937,8634112156672665083962),(941,837768498281513018),(945,8634112154473641828406),(960,10604478497),(961,13355960682153648021546),(962,199027308847139),(963,16643981342),(966,136351656902713),(982,9150593984536695742522),(998,136904365719666),(1000,8043744286519219970071),(1007,120410952876146),(1014,9150404802557564420126),(1021,931005871798895159290219675704),(1024,74962293205220706565341299),(1029,1121525511442636914),(1037,16712007794),(1039,1441184320109936669),(1043,108203325485551235583762470),(1048,3383583),(1051,9150621011627119288416),(1066,702640713217220636),(1069,3547423),(1072,1080949679992578107),(1080,8892375605098747134086),(1084,132506923630800),(1086,132506923581642),(1090,3514721),(1091,2892097),(1092,711652309847171095),(1100,132504909906065),(1106,16711590041),(1111,9150593984536427307062),(1112,11437373169657520209951),(1113,1117015865104793657),(1125,136905372737720),(1134,8486484121853924925523),(1135,1035930179346415677),(1138,124806650757288),(1148,3449203),(1150,833263249520951440),(1152,1085496718383489169),(1153,1116992772810154000),(1154,1585333595798052896),(1156,1117021357562339383),(1160,132506923581610),(1163,11585073225236054728730),(1167,3449191),(1170,16710967353),(1174,12322934004627232448586),(1180,136903225057464),(1181,247604330274300416515931127814),(1184,1044962122311000233),(1188,1121528813870252208),(1191,981871590654828571),(1192,129207784661197),(1197,1657386792527921249),(1199,30225285546889652440727562),(1202,1121523315976626377),(1203,11437499272096421175318),(1216,13208413754460270772294),(1217,136904701657257),(1220,1044962122311319761),(1222,1414162721943052317),(1238,1121528813870252237),(1245,14430027799),(1246,136904768413877),(1253,1085494518957662409),(1255,123159999938588),(1261,111829918476942290041921591),(1263,11437499272096421175334),(1264,128107534688406),(1266,1121528813870399654),(1270,8855274911783164182555),(1271,1085496717980590253),(1275,810742502202261534),(1278,129207784300717),(1281,132506923630768),(1285,1008905284121591904),(1286,134156257697949),(1287,13577348635934797389872),(1293,7896044219949998620695),(1295,11437373169657520111647),(1298,94911671576630870917136428),(1304,1035914785915191329),(1305,10551974491763392094230),(1307,1058470171944280203),(1309,136905372786872),(1310,1121530463808970936),(1313,9187500967539139477657),(1319,792729752825872427),(1325,12987588791864161386528),(1330,1121530463137374361),(1333,111829881506892948957519927),(1335,104580717310647218387501087),(1344,1080950778497736734),(1359,136354139668508),(1361,14631395466),(1364,202325776801809),(1372,1558295504352665631),(1378,1053965468711075873),(1384,1008926173902356513),(1387,1053921485226065969),(1392,1080983763846643793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac24180d50f45 0x12242f2806b02b2 0x44c05581150916 0xbd4323839910b6) (w 0xabc23b85408157 0x188c0a487ef0f32 0x2ac03681450732 0x5e40368097028a)) (q (w 0x2b42036c14f098a 0x53c04b40ab8386 0x3560688116812f 0x354095c1490015) (w 0x8ac52740d582de 0x1b404b80d4829f 0x59c0a487810156 0x90c0a1406d80da))) (q (q (w 0x14a4360819e812f 0x35609c82c88157 0x1e4c3d886d50776 0x240a09cc1450f7e) (w 0x50e2c788b3026a 0x1bac3248443153d 0x1c5c42a80d482b3 0x6b206ac2e908da)) (q (w 0x7741d788550d46 0x53414b41638b9e 0x16bc12a82af05f2 0x20c4302888502c6) (w 0x35418f861b0c42 0x1cb206ac1590a52 0x35436e806708da 0x8ac09c81450292)))) (q (q (q (w 0x1b423485290c2a 0x7b407e85fc81ab 0x216c31e83a68273 0x1b20a6c39905ea) (w 0x1efa055c0d50156 0x1eec3d883b908a2 0x27b20acc0ab01ab 0x3c20b1c14908da)) (q (w 0x1a8406b83bf05ca 0x39411782330ba2 0x208412a82210732 0x5e640687750f52) (w 0x58c17c846d10c1 0x141c0bc806d0f4a 0x2ac0a281a9098a 0x8cc098416382b2))) (q (q (w 0x8840bcc2e705ca 0x1e6c459825501d2 0xe6430d860d028a 0x1d943f887fd00aa) (w 0x2ac0ac81630ff2 0x21403640ab898a 0x1eb41e940858156 0xee400b830902ca)) (q (w 0x1b43d880850f76 0x1ac10941598156 0xd3c117823300d2 0x1ea441081638442) (w 0x1f403a880d0eea 0x2140a2807b0c3e 0x56405584ad00da 0x1e6c03f816280eb))))) (q (q (q (q (w 0x1fc404287f9028a 0x2ac0ac80750eca 0x1f6230806c80eb 0x41c365407580ea) (w 0x17a403485ce80ff 0x32c157841c810b 0x43403580ea8157 0x524325806c81d7)) (q (w 0x524004415980ea 0x26036807502b2 0xdac0cf89cb0f59 0x1cba03ac4ab0f62) (w 0xdac31f88af0b02 0x186c33285e30216 0x56630f805505ea 0x1d40ac89cb033d))) (q (q (w 0x51403680090956 0x1cbc075871680eb 0x28cc1ba834f032e 0x10b421380b507b6) (w 0x8447c82f50bc6 0x56430d810b0602 0x51403a80d500aa 0x1b4236806d098a)) (q (w 0x1d603681490c96 0x1ea439782551319 0xeec0a640eb8f7e 0x56615c8236829b) (w 0x59625b84b912b5 0xb520bcc17901d1 0x40454f419783ce 0xba414883c48357)))) (q (q (q (w 0x70e02a861b0202 0x52403b806d153e 0x7760a287a90f7e 0x7b606587df0c3d) (w 0x67a0f8c101139d 0x53411586d50a4e 0x9ea0f9c79300ba 0x129c0f9861f0f5a)) (q (w 0x5140ee84c50eb2 0x10720f9c53b00da 0x14602582af00a2 0x187a0a9c0c702a5) (w 0x5140f98051025e 0x7ce036807503ba 0x1ec43cd81c3139d 0x7ce0a2806d03e6))) (q (q (w 0x1eec1dc83050d29 0x7d60f9807500da 0x14430f80ab0101 0x77403a806d03ea) (w 0xdda028c1f3028a 0x69403d80fd0946 0x30430f868705ca 0x3c41178233018e)) (q (w 0x8840b180ab01ca 0x1fc43cd88b30ff2 0x1443fb87b10eca 0x1d4004806d03e6) (w 0x15e2028c14503ba 0x3fc0c186ab09ce 0xb44312815500d2 0x178c02a86af05ce)))))) (q (q (q (q (q (w 0xda4126825305ea 0x17cc00081be8103 0x8cc2ff85c10c8a 0xbd43278071045e) (w 0x287c0a387f90102 0x841b485cb049a 0x32c3b287f11166 0xb1c07c816f0076)) (q (w 0x5240a28051000e 0x1d4036844d098a 0xd41ba400183ba 0x1f40004035869e) (w 0x9cc04781da8003 0x14653787ae8077 0x1e4a036c1170fc1 0x1b1c0994071828a))) (q (q (w 0x191c0a287990f36 0xba4136407585ea 0x7f4288815880fb 0x4041e282eb00fa) (w 0x15430d871708b2 0xe642e882f50bc6 0x1d543d4879d0f36 0x1d4038814508da)) (q (w 0x9040a140718a76 0x1c414680970456 0x425886811002 0x1c7c391802e80eb) (w 0x3ac2dc81c3032a 0xa3404a80510216 0xbd432380550c36 0x185a017c3990ba2)))) (q (q (q (w 0x1e0c31a836903fa 0x1d4c087805d01d2 0x1efc3dc84a70f6e 0xa343d787b30eb2) (w 0x8448f80550c36 0x4dc00080e50d0e 0x454099402f805e 0xbfa028c2f50c8e)) (q (w 0x1d843f187ef026a 0x172c02a861b00a2 0xbfa040c2550042 0x1d943f887fd0a22) (w 0xbc12a808101a2 0xbd42f180550c36 0x482017c0210b96 0x20617681a50b86))) (q (q (w 0xbc42bb82750ac5 0x18d4101843d0102 0x174074890506d6 0x1efc3d887b70ea6) (w 0x199430d87b30eb2 0x8447c891f00aa 0xddc06082cc8103 0xb9417381b90376)) (q (w 0x3a430084a5083a 0x1ca438887230e3a 0x186c14680eb0e4e 0x174401085cb00aa) (w 0x11b40e182550732 0x394343802f0102 0x14ec000807100ea 0x1ea203ac0d500e3))))) (q (q (q (q (w 0xc2452d4081828a 0x1543328071002e 0x2ae0b987ee811f 0x166c0c681650b81) (w 0x54411c85b8821f 0x64c00c81c9021e 0x107417282e7036e 0xabc07486010456)) (q (w 0x95400b80ab00ba 0x186c038808f051a 0xbd42f180550d2e 0x17a2047c0210b96) (w 0x1742bb81fd08ce 0xc243cd816d0b72 0x1fc43fe8113002e 0x1c404787e101a2))) (q (q (w 0x178c02a86af0c36 0x401085cb05ea 0x6343f185c0811f 0x141c04740ab822a) (w 0x1a40a8408f80ea 0xb942e08171031a 0x8bc11980c701e2 0x1ea4110816301ae)) (q (w 0x1dd440680170612 0xbd42f188210f7e 0x43e28383990ba2 0x6e428881110569) (w 0x10744ef82ff05ce 0x19b416e801701d2 0x201440981450f4a 0x178c02a861b0ede)))) (q (q (q (w 0x401085cb05ea 0x1994038810f06aa 0x150a03ac07500aa 0x42a087c51d04c6) (w 0x23c00b830908da 0x1d603a80550c36 0x1d4038802f0f49 0x154332814506aa)) (q (w 0xbc068806c805f 0xd54410402f80ea 0xad2036c0550cca 0x3c431a837705ce) (w 0x19b43d284a5083a 0x8448f88131032 0x400b80e50d0e 0x51406a806d0352))) (q (q (w 0x5e2036c07100ea 0x1e8412a805d055e 0x186c40987ff0ed2 0x23e01085cb00aa) (w 0x5c2a4814f0a1d 0x15434b83a3074a 0x20dc0a881b700c2 0x1fe40f88981104e)) (q (w 0x1fdc3d887fd0fea 0x1a1c017806d071e 0x8407285e3123e 0x4038807505ea) (w 0x1b60c685c0805f 0x1f4038c4770e5d 0x1d6258891103ca 0xb3c28583890929))))))) (q (q (q (q (q (q (w 0x172434986ab0142 0x8447c82e505ce 0x45423087ee81ab 0x158c12c825103b6) (w 0x8447c8775101a 0x79c103850a8217 0x4860e482a0822f 0x3c42c780d503a2)) (q (w 0x6243c64135894a 0x1a1c09a814501d6 0x20741cc80e50ba2 0x2034017853b00ea) (w 0x1efc00088170eea 0x1efc174807080eb 0x153c06b808081d7 0x17443df880d01d6))) (q (q (w 0x1c2040c5070732 0x186c3df8081103e 0x10c07e407180aa 0xdd40a884950026) (w 0x28412c82d1059e 0xb9c2e481a50d56 0x23e417a85e305ca 0x6ac3f740438042)) (q (w 0x9642af81db1572 0x9e42ff86ab0142 0x74c021854f0216 0xbd43238775101a) (w 0x129401088f9123e 0x163c11980428103 0x2074252808101e2 0x1efc03a882100e2)))) (q (q (q (w 0x44068775102e 0x6243824071805e 0x118455140758e4e 0x2004488887d03ee) (w 0x20601780010962 0x99c07e806302a1 0x8dc03280b9016e 0x259a032c1a50b82)) (q (w 0x118421040b78b66 0x1b5405cc18900ce 0x3ae17a85e3020e 0x18d42d98457046d) (w 0x1c6417683090f26 0x1ecc010891f0a76 0x19842c782030eb2 0xbc413a83688217))) (q (q (w 0xc243c986350b66 0x8448f810b026e 0x1d4c3db87590f66 0x3ac330858f0406) (w 0x51425340eb802e 0xbc03880eb01e2 0x1582075c0010102 0x132c0de85910032)) (q (w 0x17d4252833f0382 0x1bc408185e70c3e 0x8448f87070e02 0x2e4365407580ea) (w 0x1d405cc189020e 0xae400082f50bc6 0xba401782af0576 0x48203ac2e705ca))))) (q (q (q (q (w 0x1c8c376806509ca 0x11dc39487270e22 0x178c02a861b0a76 0x178c05c858f05ea) (w 0xb94173807505ea 0x204038802f05d2 0x1c72032c0eb0002 0x1e740d240758612)) (q (w 0x4c12c80fd0612 0x26340ca81fd0082 0x1d403e835d0b9e 0xe642e882f50bc6) (w 0x186c074854f002e 0x3c415c82b700aa 0xbc075806508ee 0x8241c5406580e2))) (q (q (w 0xae41888a0f0a92 0x16b203ac4e1056e 0x15dc2ba85c9021e 0x1fec11782330ae6) (w 0x1a5c17180750b1e 0x1d643d980550d5e 0x1c403287bb09c2 0x20628380010f6e)) (q (w 0x153c33082350295 0x148449d40b981e2 0xadc15c8311141e 0x1ecc02a8697055e) (w 0x6f2075c0b90eb2 0x11842fa87af02fe 0x8cc2bb86d50bce 0x163c3fd821d045e)))) (q (q (q (w 0x209c33a801d01d6 0x2e404087b90ea6 0x1ecc3ac87b70f76 0x1abc0328071005e) (w 0x247c17a85e300aa 0x1c9a040c0010042 0x1c8c03a40b988ee 0x2e423b86bf0e22)) (q (w 0x51438b40758a0e 0x842e580b708ee 0x87403f40b985d2 0x2e4075c4770d7e) (w 0x15434b82e900ea 0x178c042807c80eb 0x11dc386408585ea 0x1c24380822f010a))) (q (q (w 0x2e615c82bb056e 0x1fe395823500fd 0x10400982590271 0x173c4c6819503fa) (w 0xbd42f1807d06ba 0x1fa081c3990ba2 0x153c05c810308ee 0x1c4283807501e2)) (q (w 0x204017800100ca 0x7600e81f880eb 0x209c05cc5e71302 0x1ca43888723094a) (w 0x8448f86bf11be 0xba423b82b9055e 0x132a085c2e705ca 0x209c25285e7003a)))))) (q (q (q (q (q (w 0x1c4439184e10466 0x11dc35f88df0e52 0x8448f85cb016e 0x163c17382e505d2) (w 0xba408580eb0216 0x209c08b80b8803b 0x1c043788705094a 0x1ffa05bc7070e12)) (q (w 0x2640ed81b7104e 0x18412c80170452 0x2634081819503ca 0x1fc080807d0b9e) (w 0x247c17a85e30292 0xadc1cc85d10042 0x153c11580f10572 0xaec15c80b708ee))) (q (q (w 0x3c42a780e9056e 0xbc0408075003a 0x15430d806500e2 0x3943438021123e) (w 0xd542cd401d8002 0x18623b87b0805f 0x124c3d7814500ad 0x18402a8665005e)) (q (w 0x6e4300402f812a 0xb9416880c70156 0xabc074841d0406 0x186c08a876100ba) (w 0x15e01085cb00aa 0x1f9c02b81450d8d 0x2c202bc1150fde 0x15c01740618316)))) (q (q (q (w 0x1ec3d6402f8002 0x1e4c164836b095e 0x1efc00e8493028a 0x15e00080550c36) (w 0x15c032c4610f61 0x1eec1aa806480af 0x15e02a866500ae 0x12c03d82c9095d)) (q (w 0x12c31f861e8097 0x154332861b028a 0x19623089ce8097 0x192038c0cb0839) (w 0x40400e80010096 0x12e01780570356 0x199423683550e55 0xbc02b810100aa))) (q (q (w 0x404032404b8096 0xbe01780570096 0x86c4f088710859 0x1bdc2ad832d02fa) (w 0x2ec115861f05c6 0x1e4c02e84b301d2 0x15430d80170612 0xdd405a82f50bc6)) (q (w 0xd5408387b08097 0x286c3dd85110daa 0x1543328149003e 0x12c1ba82f50bc6) (w 0x4017801d0f7e 0xbd432381328097 0x1cbc1a187fd0fde 0x5141ba87a90386))))) (q (q (q (q (w 0x8cc117821280af 0x208403ac22100d2 0xdd424580c700ae 0x1dd43f781450f52) (w 0x12e025802f101a 0x10b40be89e10431 0x3a411582e3065a 0x124c02a861b00ba)) (q (w 0xe1c482818480af 0xcfc034879b115e 0x19f43ce8755020e 0x1f4429284b30d86) (w 0x19940a4801f0c3e 0x544009864f00aa 0x5141ba82f50bc6 0x57a02ec001003a))) (q (q (w 0x174025406380c6 0x7b43c9404b805e 0x1ea202ec0b5003a 0x1b4a03dc0b503da) (w 0x4bc031879b020e 0x12cc061879d0eaa 0x1ec3ef861f0a4a 0x74025814900ba)) (q (w 0x4c05a80550c36 0xdd417a85e302a2 0x187a00ec02f028a 0x3240ce402f811a) (w 0x178c151829d009e 0x12e17a86470c9e 0x52403b80010062 0xb1c0b787f10eca)))) (q (q (q (w 0x524568801d000e 0x176c3f7405d803a 0x28c2031c007058e 0x58412d872703c6) (w 0x400e814900ba 0x1ec02581d680f7 0x247c0b382c703b2 0x1c01088f9073a)) (q (w 0x52402e81af00c6 0xa22025c001003a 0x69c1ee836f01c6 0x191c02a86af01c2) (w 0x18b4353867305ea 0x120c2548007058e 0x51c3fc84e11302 0x2b4400382c7067e))) (q (q (w 0x191c0b787f10292 0x12c010891f05ea 0x52403b80010062 0x4ac00e816f01a2) (w 0x584032404b803a 0x76025801d02de 0xa9c17189390479 0x280c115858f0a9e)) (q (w 0x74277804b90f2 0x18e2ea817c80bb 0x259403183951359 0x4447e407b803a) (w 0x26241f289491476 0x12ac03d801189de 0xb203dc01d00ba 0x9140cd8241137a)))))))) (q (q (q (q (q (q (q (w 0xb627782151292 0xb601685d50409 0x7402e84ab00f6 0x21a02ec01d0e66) (w 0x2b842cd876f100a 0x1d203dc05d0772 0x1e6c0b1848b0026 0x1f843fc814500ff)) (q (w 0x1ec3d887650fe2 0x1fc3fc407b80ba 0x1ec43b287f10fc2 0x206185816480ff) (w 0x1fa043c3550f75 0x17403d8145083e 0x1fe119832080f7 0x23600f841b0c3d))) (q (q (w 0x4541dc801f01bd 0x25616f8ae10d5a 0x3443cd801f005d 0x25604a841e805f) (w 0x1fa017c145005e 0x1ac0a9407f8556 0x2ae06581628133 0xbe02e807b005d)) (q (w 0x29410085f90d1d 0x1a1c2e181130a12 0x39433285e3092a 0x1ee402a82f506e6) (w 0x13e4134405d8ea6 0x8142aa85570a56 0x2c62588680814b 0x21e02a8665010d)))) (q (q (q (w 0x2c404380510365 0x90405240b1805e 0x296197814d0daa 0x32c14e8033013d) (w 0x44c04c80a50c3e 0x178c32786470b86 0x1e4c02a82f50cca 0xce3d987590f5e)) (q (w 0x106c029c7d100a5 0xc3c019801f0c3e 0x740a2802f0292 0x51405880950162) (w 0x14ec02e87ae8067 0x732028c05100bb 0xf9c044409587b6 0x159c2b980950c3e))) (q (q (w 0x12941bb811709aa 0x1e643f4822104aa 0x1443f387610fc6 0x8447c85cb00ba) (w 0x14600e80e50d0e 0xb9c0f4808100e9 0x191c0948785122e 0x4541cc85d105ea)) (q (w 0x122c2448013016a 0x178c08a812d0c3e 0x21c0d982f50c8e 0xbc072868700a2) (w 0x85a028c033028a 0x187c19f80cb0496 0x44c04c80ff003e 0x178c32783190b86))))) (q (q (q (q (w 0x15417a83730cca 0x1d643db87930f72 0x187a02ec08d0f66 0x14402e801f00a6) (w 0xbe0a2802f0066 0xa2c07980051415 0x1d436e87f9030e 0x2d406380670e42)) (q (w 0x55c244848b0386 0x1d943f887e10f36 0x5240a2802f0f62 0xb4008402f803a) (w 0x46277804b0956 0x196410285d3033d 0xce125836a805b 0xbd431e829f069d))) (q (q (w 0x5a4402803280a3 0xd3c0a880510192 0x14617a85e301ee 0x6a440280f70065) (w 0x144035806901fe 0xbd4327833f0a8a 0xfe42be81b48067 0x87c1cb806280a3)) (q (w 0x12c25589e51396 0x740a484ef061e 0x13b2008c01d0022 0x77c3ad404b83f6) (w 0x163c37b82a7114a 0x33c0be40538136 0x90444c8627040a 0x14c115802c80bb)))) (q (q (q (w 0x1e4c0a6813d0daa 0x14a44a88614805b 0x4d408b81c680a7 0x14c3728063894a) (w 0x1b7c36782210456 0x14ec0a686d30dc6 0x8447c891f0962 0xb400b858d00ba)) (q (w 0x1a42e183de805b 0x123c04c8433024a 0x1e4c1b5833f0196 0x19943d987590f6e) (w 0x14e17a85e300aa 0xcfc09a89250995 0x1e843ce87a30ec6 0x8448f81d90b1a))) (q (q (w 0x3ec25a80a080bb 0xd408682a90d56 0x95406584b31162 0x23e42e582f50bc6) (w 0x12c02e80358042 0x16340ec811d0482 0x5c010891f0a76 0x1a1c016861f00a6)) (q (w 0xbc0a2801101ca 0xf6c3034011803a 0x136c21380b5036e 0xb627a83470cf2) (w 0x67a025c011010d 0x199452d405d92ca 0xf6c242406780aa 0x128c2b185670ae6)))))) (q (q (q (q (q (w 0x8447c825500ba 0x440a2804b00ce 0xd2034c01d005e 0x21c01ac1190326) (w 0x187c01085cb00ce 0x51400e858d00d2 0xd244dd40698022 0x1bc110866f01b6)) (q (w 0x174401085cb100a 0x15433283550732 0x277c49284cc80d7 0x172c0c981990ed2) (w 0x67a037c021123e 0x1ae2838a3700d6 0x2064031c0630585 0x1ac0d48813100a))) (q (q (w 0x23e448f858d002e 0x12c407286870042 0x19c025806f003a 0x1a40a2802f0022) (w 0x1d54019404b803a 0x187c02980350f42 0x1a401085cb0096 0x440a2801d0b1a)) (q (w 0xd602d802e8067 0xf12025c01d0066 0x11b42f88717054e 0x14e02a861b0f26) (w 0xa6c0e581930159 0x16e12a8967021a 0x4e2033c57f0b41 0x3040ca804103fe)))) (q (q (q (w 0x4e009847f0b72 0x182c3db804f0f5d 0x1a61aa874a8083 0x15aa035c2f5110a) (w 0x5a037c7cd09a2 0x8fc00b407583de 0x21e4f780168103 0x5a044c9fd002d)) (q (w 0x37400b408d9282 0x26e15a8016812b 0x5a04fc1e1002d 0x1c16340178dd2) (w 0x2b627c817c814b 0x2c62518a6b0959 0x2a0401580a508a1 0x1d1c3a787410e96))) (q (q (w 0xae146801d0cce 0x25e04b804d0549 0x15430d80250591 0x16ac00e874f0056) (w 0x2de21a84808057 0x17e21a805f0321 0x126c26f817510f1 0x11dc38740b9886a)) (q (w 0x199c07882e90183 0x1ce4015828d0187 0x16ac015800b003a 0x4e00981508057) (w 0x168c2d0838d0389 0x202c02480ec8193 0x1ce401987b0819f 0x70c019806481b7))))) (q (q (q (q (w 0x1a43a04065805e 0x36c02a866500ca 0x1a6019811e80cb 0xa6200fc051003d) (w 0x11b4023841f0772 0xbc06585f1054e 0x1ac3a04047851a 0x19400f8037008e)) (q (w 0x34200fc02b051a 0x5bc06580d903e2 0x49c2a34047814a 0x146c28a81e50a3a) (w 0x1d04540892d06da 0x3e405284b1008e 0x15434b80e50c22 0xc416082f50c7a))) (q (q (w 0xb640ae80cf003e 0x7e2d5802b003e 0x11e25d84b50ac5 0x2ec23b846101dd) (w 0xef41d340518362 0x1463dd873900a2 0x15cc28089e10b39 0x2d421583db0506)) (q (w 0x95406482a712ce 0x216c00f85ab00a2 0xbd431e83990c1a 0x146015802111f2) (w 0x10606584610081 0x104035c5ab0e71 0xa340288037003e 0xd6c08388888083)))) (q (q (q (w 0xe64306807112ce 0x540c9806c80e3 0x30424781190966 0x35c2a782e705d2) (w 0x183442d80710552 0x95402383990ba2 0x1c4155802111f2 0x14401b80410b56)) (q (w 0x10600f8507051a 0x104028c5ab0015 0x97c0d84041803e 0x216c39c8719043a) (w 0x1aa416b406d8732 0x69c1ed836d050e 0x1504036894f01c2 0x15417a861b0c8e))) (q (q (w 0xa9c23b84610532 0x16ac00585f1027e 0x7e00f802b0082 0x4a020c5ab01b5) (w 0xb9406385c1031a 0x184c2c7841d0406 0x23e4023839910b6 0x1b52009c2550042)) (q (w 0x1ce4059816b0476 0x22c26e406d82b6 0x19c05685a280e3 0x1ec4008873880cf) (w 0xb8c2c480a88023 0x111416a80810416 0x1744488819f03ca 0x4412a84b10732))))))) (q (q (q (q (q (q (w 0x7c04b801f0056 0x16ac258801f0d02 0xac00f809d0023 0x1401780a68103) (w 0xac00f85ab0102 0x8c04389f68103 0x14b452140238b56 0x137c480855300ce)) (q (w 0x27c01184a30996 0x8e02685ab02de 0xa2c2bf85371415 0x247c14680710092) (w 0x8448f80230042 0xc415282d9067e 0x442d58081014a 0x1a02008c02b003e))) (q (q (w 0x4400f84b108c2 0x4400f802b09c6 0x7e09187408023 0x1d3c3a08a8108a1) (w 0x8e2d580110012 0xa34015c0c30e71 0x8c2d580110012 0x7240c981308047)) (q (w 0x163c4ef82e705ca 0x11c1cc860d01e2 0x12612a802111f2 0xc2f382e7057d) (w 0x15dc08d81bf0bea 0x183406680c509ce 0xda424d837f0c22 0x10d412a80e50732)))) (q (q (q (w 0x8c05284c50e82 0x1d2c146874f0b62 0x243a187310e72 0x16ac011800b0022) (w 0x8e443805e8007 0x5c0a082fd13ed 0x8c164404d800a 0xde414740238a52)) (q (w 0xb540db81e504e2 0x253c302860f0c02 0x20c17c861b016a 0x13438782e9103e) (w 0x1d3c2d88023006e 0x8e3a08255051a 0x1d0401180b90149 0x8e146874f0b62))) (q (q (w 0x17f401c81a31449 0x180400c80fd0bee 0x42408286050c1e 0x207c04182f90c36) (w 0x141c23b870f05d2 0x954398874f098a 0x16c439c80230c82 0x44004828d0e9e)) (q (w 0x6a001c5ab0006 0xc00880090b56 0x141c14680688007 0xcc02487388013) (w 0x1bba00cc011098a 0xdc00489f7114a 0x44044898300ba 0x4200dc28d0006))))) (q (q (q (q (w 0x1d444fb402380f6 0xa9c156801b0046 0x444c180890032 0xb40cf40198006) (w 0x6e25180110006 0x6c1468009006d 0x131402440098032 0xa9c02c85a2805b)) (q (w 0x440048739005a 0x103c24240098006 0xb60c0817d0b0e 0x12201cc0090045) (w 0x131445286ef055a 0x13dc2cc8048809b 0xe4428c4059898a 0x23942988075005a))) (q (q (w 0x1462026c04d00b2 0x239429880750ada 0x1e437788a50da2 0xf8c352864f0c8e) (w 0x1cfc02680370162 0x6400480390e72 0x2614680030022 0x17400cc0ab006d)) (q (w 0x1ec40088003051a 0x6201cc7f10eca 0x1ec414680390036 0x1fe43a087f10eca) (w 0x243a080230012 0x5c275819a8013 0xc00484ef000a 0x1ca004c5ab0022)))) (q (q (q (w 0x5bc4fb40178b56 0x260c04482d9114a 0x2400880030b56 0x6e45280288033) (w 0x158c12a846d02ed 0x67c27a859d0ae6 0x6401088f90946 0x8e00180110012)) (q (w 0x440bb80b1044d 0x2bc2064029814a 0xe601088f90ac6 0x299447285311419) (w 0x5ec1d680390ae6 0x23e401180290036 0xc00c84a30042 0x6600480a50022))) (q (q (w 0x6c4c180891415 0x6400480110006 0x5e00b80088037 0x5c3f080930161) (w 0x4400c87b10036 0x83a004c009014a 0x63a006c00d0702 0x342c4859d09ea)) (q (w 0x22423084731306 0x5e2308008801b 0x13d42ce85730071 0x128c0168037031e) (w 0x440018009001a 0x242398017051a 0x362d580f88013 0x28ec36882c50335)))))) (q (q (q (q (q (w 0x6602587b0802f 0xa3400884010005 0x1cc56840038012 0x342528a6b0013) (w 0x1940528ac50062 0x46001802111f2 0xb3200dc08f102d 0x6ec048822f05ca)) (q (w 0x259c2c780f10326 0x11c1cc860d13be 0x1fc01088f904aa 0xddc011c0550c36) (w 0x1dbc03188128053 0x11c0728687123e 0xb601088f904aa 0x1184008c5ab0021))) (q (q (w 0x2b5c0f185b28073 0x70c11081630e52 0x28c409404d8e92 0x58c064862880b3) (w 0x1243a3801b054e 0xa340cc8059094a 0x8447c8255008e 0x116022848280bb)) (q (w 0x158c20483e903d6 0x23e417a86470ace 0x142428f85210042 0x17e072868706e6) (w 0x17c127804512bd 0x1e0c1b985090a42 0x39434382f50c8e 0x1ee43a987b70f66)))) (q (q (q (w 0x1eec03f80390f5e 0x11600180550c36 0x1363b6804d1031 0x17e146801d0185) (w 0x13c406581d902c5 0x11c48f828d006e 0xb401088f904aa 0x15cc02f858d036a)) (q (w 0x1742b3856307b6 0x23e412a8047009a 0x4401c80450042 0x11dc01e404d8006) (w 0xf202ec0031212 0xc0648477054e 0x7541a9818e807b 0x2fc06280cd0816))) (q (q (w 0x13c1f189db0546 0x163401e8037067e 0x1db440887e900ba 0x191c327863d051a) (w 0x954023849305ea 0xf6001802111f2 0x1a9c05082af0051 0x11c07286870bd6)) (q (w 0x159c02a861b00fe 0x95401088f9094a 0x1d82014c2e705ca 0x1e1a027c1950f06) (w 0xa402a861b01d2 0x1a1c146801b009e 0x137c2d2401b81ca 0xcfc01184cb054e))))) (q (q (q (q (w 0x15cc0da803706ee 0x12942b3856307b6 0x8447c891f051a 0x8e12a80e50d0e) (w 0x32401b88dd0b99 0x8c02487e7054e 0x23e4146803d0036 0xe402282550042)) (q (w 0x6e02681490022 0x3a41bb809b12cd 0x16408b8635055e 0x204c40c82c3005a) (w 0x183402a861b0036 0x1a1c010891f0732 0x6e022800301ca 0x4600d80510021))) (q (q (w 0x12cc088801500b5 0x5608c80cb091e 0x6e008800100d5 0xc25589650d79) (w 0x6e020801b0022 0x95c127822f0599 0x6c415688b10b1e 0x12cc01f80990b0a)) (q (w 0x183442d80cb091e 0x1fc3d987590732 0xdc02a861b0f76 0x10400d806b051a) (w 0x42d586668037 0x62628049051a 0x63a011c5ab00c9 0x1b32014c4ab12ca)))) (q (q (q (w 0x1bbc08385a31552 0xa401b80150e96 0x216c02a8697051a 0xab400183990c1a) (w 0x12415380010046 0x16ac00884c50036 0x241f185cc8003 0xc00080a5001e)) (q (w 0x62d580010016 0x1aa004c06d0019 0x9fc24f400b803a 0xc14687cd00de) (w 0x6425740118002 0x1ac001800b0022 0x4412484ae802b 0xc000800b0033))) (q (q (w 0x16ac004400b802a 0x13d440d40098016 0x16ac3a5400b835a 0x163a00dc01d002b) (w 0x1d0c21e82e50342 0x1fb4333874f0e62 0x740048741003e 0x6e00d85ab051a)) (q (w 0x2943a080b700ed 0x5400e801b0b56 0xd42574015803a 0x5400080030022) (w 0x16ac04a841e8037 0x12bc2d5801b0e82 0x6e00a80030022 0x16ac00d800b02b9))))))))) (q (q (q (q (q (w 0x5400884af0002 0xba4387400b8006 0x16ac2fd87ed00c2 0x24005846f003a) (w 0x40018019051a 0x600580510016 0x2d428682cf06d1 0x11e4236805701ce)) (q (w 0x15c438780370a3a 0xb8c17484350456 0x1fb41b5858f0d0e 0x1d243a7828d01ca) (w 0xa3439c87410cce 0x16ac000801d0006 0x242d580248013 0x7401540098002))) (q (q (w 0x2e2d5828d0012 0x1d3c3c081890179 0x400e85ab000e 0x1ce2003c0090016) (w 0x262d587b10096 0x1f34037827d0be1 0xa3425780410017 0x2600480070006)) (q (w 0x6e409a80130fed 0x18344ef80490326 0x11c07286870732 0x4601088f904aa) (w 0x1431c80330fed 0xc00080070b1a 0x560cb81c68027 0xe642e884a50086)))) (q (q (q (w 0x23e412a8047123e 0x1fd200cc2ab0042 0x163400286390066 0xa4a00dc001000e) (w 0x2840c986a70cd6 0x4c00d84a50032 0x18e400882a90556 0x1634002853b0006)) (q (w 0x401088f9123e 0x460048255000e 0x174425280d50029 0x394343891f0732) (w 0x8447c8255008e 0x16ac00840138556 0xc14684af0016 0xa9c51e4011800e))) (q (q (w 0x66c0db858913be 0x14255898309b2 0xc008873309de 0x400483990c1a) (w 0x148c0cd4009800e 0x1400184ab011a 0x46000800709de 0x163c115813b031d)) (q (w 0x5600080070012 0x6242a782ef0e31 0x71c0d886f7045a 0x1d4c3db8015055a) (w 0x14ec00187590f66 0x247c004858d0002 0x56003802111f2 0x8ac394813b0359))))) (q (q (q (q (w 0x1242c7881f026a 0x1634000853b0006 0x1a1c02a861b0012 0x23e412a804701ca) (w 0x18344ef81930042 0x5600a80070732 0xa9c00488cb0001 0x42718007002a)) (q (w 0x34a004c009000e 0xa3400484ef002e 0x260038001000a 0x16ac053400d801a) (w 0x183400080051162 0x2405280070732 0xc2002c00d04aa 0xb542d581950026))) (q (q (w 0x3412a80050626 0x429d83990ba2 0xc00780070b1a 0x56c000820d0012) (w 0xa34257800b0012 0x44001c0070006 0x1c00184ef1036 0x9cc04240018002)) (q (w 0x108c07881fd0466 0x404174807d0a9e 0x160a287368007 0x1e6a003c001003a) (w 0x51400087370066 0x74029802e8013 0x240a280010e6e 0x400240098b56)))) (q (q (q (w 0x3c4119803a800b 0xba42ae83750846 0x1cdc38b80030202 0x1d543ce87a508ee) (w 0x51400480010f26 0x407a40038b56 0xcc02940038006 0x40a2802f0f36)) (q (w 0x9cc28882368013 0x108c42d81fd039e 0xe6403e80f10a9e 0x1e7438b810105d2) (w 0x14ec00087930eaa 0x2400340018006 0x1c23b8000800f 0x92000c005028a))) (w 0x40ad878104d6 0x1385ab0006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h23 h32 h39 h55 h59 h61 h95 h96 h97 h108 h110 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1083 18),(R Z2112 u97 97),Z3553⟩,⟨Z400,(R u82 Z1323 82),(R u63 Z2388 63),Z3797⟩,⟨Z621,(R Z1547 u96 96),Z2696,Z3932⟩,⟨Z808,(R (R Z1900 u97 97) u103 103),Z2995,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 Z1163 95),(R Z2193 u59 59),Z3618⟩,⟨(R u65 Z447 65),Z1370,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3835⟩,⟨Z651,(R u32 (R Z1631 u31 31) 32),Z2757,Z3952⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1962 39),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u1 Z206 1),Z1218,Z2240,Z3697⟩,⟨Z524,Z1429,(R u98 (R u82 Z2586 82) 98),Z3883⟩,⟨(R u110 Z715 110),(R u39 Z1764 39),Z2878,Z3972⟩,⟨Z950,Z2026,Z3319,Z4081⟩⟩,⟨⟨Z300,Z1267,(R u126 (R u110 Z2358 110) 126),Z3741⟩,⟨Z556,(R Z1498 u125 125),Z2652,Z3911⟩,⟨(R u32 Z780 32),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1011 82),Z2070,Z3464,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3575⟩,⟨Z404,(R u82 Z1334 82),(R u63 (R u39 Z2396 39) 63),Z3805⟩,⟨Z626,(R u127 (R u95 Z1597 95) 127),(R (R Z2721 u55 55) u61 61),Z3936⟩,⟨Z816,(R u34 Z1911 34),(R u126 Z3004 126),(R Z4028 u23 23)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1178 u119 119),(R (R Z2218 u108 108) u111 111),Z3633⟩,⟨Z472,(R u32 Z1395 32),Z2512,Z3848⟩,⟨Z657,(R u34 (R u1 Z1669 1) 34),(R u126 Z2781 126),Z3956⟩,⟨(R u82 Z906 82),(R (R u39 Z1982 39) u55 55),(R u126 (R u110 Z3222 110) 126),Z4048⟩⟩,⟨⟨(R u1 Z213 1),(R Z1230 u96 96),Z2247,Z3718⟩,⟨Z530,(R Z1441 u96 96),Z2604,Z3895⟩,⟨Z724,Z1781,(R Z2884 u55 55),Z3976⟩,⟨(R u18 Z971 18),Z2037,Z3328,Z4093⟩⟩,⟨⟨(R u39 Z315 39),Z1280,(R u126 (R u110 Z2363 110) 126),Z3762⟩,⟨Z564,(R u32 Z1503 32),Z2670,Z3915⟩,⟨Z784,(R u98 Z1841 98),Z2946,Z4005⟩,⟨Z1043,Z2083,Z3489,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4153,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1113 82),(R u98 Z2151 98),Z3591⟩,⟨(R u1 Z421 1),Z1344,(R u63 (R u39 Z2402 39) 63),Z3813⟩,⟨Z632,(R u32 Z1617 32),Z2736,Z3941⟩,⟨(R Z826 u96 96),(R u110 (R u98 Z1936 98) 110),Z3091,(R Z4032 u23 23)⟩⟩,⟨⟨Z176,(R u32 Z1199 32),Z2226,Z3641⟩,⟨Z498,Z1403,(R Z2538 u97 97),Z3860⟩,⟨Z667,(R u98 Z1737 98),(R u126 Z2788 126),Z3961⟩,⟨(R u82 Z912 82),(R u39 Z2013 39),(R u63 Z3269 63),Z4056⟩⟩,⟨⟨(R u65 Z233 65),Z1242,(R (R Z2297 u46 46) u61 61),Z3724⟩,⟨Z542,Z1453,(R (R Z2620 u55 55) u59 59),(R Z3900 u23 23)⟩,⟨(R Z748 u31 31),(R (R Z1795 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),(R Z3981 u23 23)⟩,⟨(R u18 Z983 18),Z2054,Z3339,Z4114⟩⟩,⟨⟨Z331,Z1288,(R u110 Z2368 110),Z3771⟩,⟨Z599,(R Z1525 u62 62),Z2679,Z3920⟩,⟨Z788,(R u39 Z1855 39),(R (R Z2964 u123 123) u125 125),Z4010⟩,⟨Z1057,Z2091,Z3496,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2170,Z3613⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),(R Z2458 u46 46),Z3829⟩,⟨Z645,(R u32 (R Z1627 u31 31) 32),(R (R Z2750 u119 119) u125 125),Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u110 (R u98 Z1948 98) 110),(R Z3096 u59 59),Z4040⟩⟩,⟨⟨(R Z191 u66 66),Z1211,Z2231,Z3683⟩,⟨Z517,(R u32 Z1412 32),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R Z694 u46 46),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,Z3965⟩,⟨Z926,(R u39 Z2019 39),(R u63 (R u32 Z3273 32) 63),Z4060⟩⟩,⟨⟨Z287,Z1254,(R u110 Z2307 110),Z3733⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨(R Z772 u111 111),(R u34 Z1810 34),(R Z2911 u128 128),Z3985⟩,⟨(R u82 Z1000 82),(R Z2059 u103 103),Z3456,Z4119⟩⟩,⟨⟨(R Z351 u103 103),(R u18 Z1303 18),(R u126 (R u110 Z2374 110) 126),Z3789⟩,⟨(R Z616 u108 108),(R u126 Z1535 126),Z2690,Z3926⟩,⟨(R u32 Z794 32),Z1886,(R Z2990 u62 62),(R Z4017 u23 23)⟩,⟨Z1070,Z2102,Z3517,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4144,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),(R Z2115 u97 97),Z3559⟩,⟨Z401,(R u82 Z1325 82),(R u63 (R u39 Z2390 39) 63),Z3799⟩,⟨Z622,(R u127 (R u95 Z1592 95) 127),Z2697,Z3933⟩,⟨Z810,(R (R Z1901 u97 97) u103 103),(R u126 Z2997 126),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u95 Z1166 95),(R Z2195 u59 59),Z3619⟩,⟨(R u65 Z452 65),(R u95 Z1372 95),Z2488,Z3837⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),Z2763,Z3953⟩,⟨(R u18 Z890 18),(R u39 Z1965 39),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4045⟩⟩,⟨⟨(R u1 Z207 1),Z1224,Z2241,Z3703⟩,⟨Z525,Z1430,(R u98 (R u82 Z2587 82) 98),Z3884⟩,⟨(R u110 Z716 110),(R u39 Z1765 39),(R Z2880 u55 55),Z3973⟩,⟨Z952,Z2028,Z3324,Z4083⟩⟩,⟨⟨Z302,Z1268,(R u110 Z2359 110),Z3756⟩,⟨Z557,Z1500,Z2655,Z3912⟩,⟨Z781,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨(R u82 Z1012 82),Z2076,Z3465,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),(R u34 Z2131 34),Z3578⟩,⟨Z405,Z1337,(R u63 Z2398 63),Z3806⟩,⟨Z628,(R u127 (R u95 Z1598 95) 127),(R (R Z2722 u55 55) u61 61),Z3937⟩,⟨Z818,(R u34 Z1917 34),Z3015,(R Z4029 u23 23)⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3635⟩,⟨Z486,(R u32 Z1399 32),Z2513,Z3849⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),Z2782,Z3957⟩,⟨(R u82 Z907 82),(R (R u39 Z1983 39) u55 55),(R u126 (R u110 Z3223 110) 126),Z4051⟩⟩,⟨⟨(R u65 Z227 65),Z1235,Z2249,Z3719⟩,⟨Z531,(R Z1442 u96 96),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨Z726,Z1782,Z2897,Z3977⟩,⟨(R u18 Z972 18),Z2051,Z3333,Z4095⟩⟩,⟨⟨(R u39 Z318 39),Z1282,(R u110 Z2364 110),Z3763⟩,⟨Z565,Z1506,Z2671,Z3916⟩,⟨(R u32 Z785 32),(R Z1850 u108 108),(R (R Z2959 u123 123) u125 125),Z4006⟩,⟨(R Z1044 u23 23),Z2086,Z3491,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),(R u98 Z2152 98),Z3595⟩,⟨(R u1 Z423 1),(R Z1362 u31 31),Z2435,Z3817⟩,⟨Z633,(R u32 Z1618 32),Z2745,Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R Z3092 u59 59),Z4034⟩⟩,⟨⟨Z184,(R u32 Z1200 32),Z2228,Z3651⟩,⟨(R Z510 u66 66),Z1404,(R Z2539 u97 97),Z3861⟩,⟨Z668,(R u98 Z1739 98),(R u126 Z2793 126),Z3962⟩,⟨(R u82 Z914 82),(R u39 Z2014 39),(R u63 Z3270 63),Z4057⟩⟩,⟨⟨(R u65 Z239 65),Z1247,(R (R Z2299 u46 46) u61 61),Z3725⟩,⟨Z543,Z1464,Z2623,Z3901⟩,⟨(R Z749 u31 31),Z1799,(R (R Z2907 u119 119) u128 128),(R Z3982 u23 23)⟩,⟨(R u18 Z985 18),Z2055,Z3341,Z4115⟩⟩,⟨⟨Z332,(R u18 Z1290 18),(R u126 (R u110 Z2369 110) 126),Z3773⟩,⟨(R Z613 u108 108),Z1532,Z2680,(R Z3922 u23 23)⟩,⟨(R u32 Z789 32),(R u39 Z1866 39),Z2965,Z4011⟩,⟨Z1059,Z2093,Z3498,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2174,Z3614⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),(R Z2459 u46 46),Z3830⟩,⟨Z646,(R u32 (R Z1628 u31 31) 32),(R (R Z2752 u119 119) u125 125),Z3947⟩,⟨(R u82 (R u65 Z859 65) 82),(R u110 (R u98 Z1949 98) 110),Z3112,Z4041⟩⟩,⟨⟨Z194,Z1212,Z2233,Z3684⟩,⟨Z518,(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),Z3880⟩,⟨(R Z695 u46 46),Z1746,Z2859,Z3967⟩,⟨Z937,(R u39 Z2020 39),(R u63 (R u32 Z3274 32) 63),Z4061⟩⟩,⟨⟨Z288,Z1259,(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨Z777,(R u34 Z1811 34),Z2912,Z3986⟩,⟨(R u82 Z1007 82),Z2064,Z3460,Z4120⟩⟩,⟨⟨(R Z352 u103 103),(R u18 Z1306 18),(R u126 (R u110 Z2375 110) 126),Z3791⟩,⟨(R Z617 u108 108),(R u126 Z1536 126),Z2691,Z3929⟩,⟨(R u32 Z796 32),Z1888,(R Z2991 u62 62),(R Z4018 u23 23)⟩,⟨Z1076,Z2103,Z3521,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),Z2117,Z3572⟩,⟨Z402,(R u82 Z1328 82),(R u63 Z2392 63),Z3800⟩,⟨Z624,(R u127 (R u95 Z1594 95) 127),Z2699,Z3934⟩,⟨Z812,Z1905,(R u126 Z2998 126),(R Z4026 u23 23)⟩⟩,⟨⟨(R u65 Z125 65),(R u95 Z1169 95),(R Z2196 u59 59),Z3620⟩,⟨Z455,(R u95 Z1384 95),Z2499,Z3840⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),(R Z2778 u62 62),Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1971 39),(R (R Z3123 u108 108) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z211 1),Z1227,Z2242,Z3706⟩,⟨Z528,Z1436,Z2594,Z3885⟩,⟨(R u110 Z717 110),Z1770,(R Z2881 u55 55),Z3974⟩,⟨Z962,Z2029,Z3325,Z4085⟩⟩,⟨⟨Z305,Z1271,(R u126 (R u110 Z2361 110) 126),Z3758⟩,⟨Z558,(R u32 Z1501 32),Z2656,Z3913⟩,⟨Z782,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z3999⟩,⟨Z1023,Z2077,Z3467,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4149,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),(R u34 Z2132 34),Z3579⟩,⟨Z406,Z1341,(R u63 (R u39 Z2399 39) 63),Z3808⟩,⟨Z630,(R u127 (R u95 Z1599 95) 127),(R (R Z2724 u55 55) u61 61),Z3938⟩,⟨Z821,(R u34 Z1918 34),Z3071,(R Z4030 u23 23)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1196 32),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3637⟩,⟨Z489,(R u32 Z1400 32),Z2525,Z3854⟩,⟨Z663,(R u98 Z1735 98),Z2783,Z3958⟩,⟨(R u82 Z909 82),(R (R u39 Z1984 39) u55 55),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4054⟩⟩,⟨⟨(R u65 Z231 65),Z1236,Z2276,Z3721⟩,⟨Z532,Z1447,(R (R Z2616 u55 55) u59 59),Z3897⟩,⟨Z735,Z1792,Z2898,Z3978⟩,⟨(R u18 Z974 18),Z2052,Z3335,Z4097⟩⟩,⟨⟨Z328,Z1283,(R u126 (R u110 Z2365 110) 126),Z3764⟩,⟨Z594,(R u32 Z1512 32),Z2673,Z3918⟩,⟨Z786,Z1852,(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨(R Z1046 u23 23),Z2088,Z3493,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4155,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R u110 (R u98 Z2160 98) 110),Z3596⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),Z2453,Z3823⟩,⟨Z634,(R u32 Z1620 32),(R (R Z2747 u119 119) u125 125),(R Z3943 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u110 (R u98 Z1942 98) 110),(R Z3093 u59 59),Z4036⟩⟩,⟨⟨Z185,(R u32 Z1202 32),Z2229,Z3680⟩,⟨Z512,(R u32 Z1406 32),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z670,(R u98 Z1740 98),(R u126 Z2794 126),(R Z3963 u23 23)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2016 39),(R u63 (R u32 Z3271 32) 63),Z4058⟩⟩,⟨⟨Z244,Z1248,(R (R Z2300 u46 46) u61 61),Z3726⟩,⟨Z544,(R (R Z1469 u31 31) u61 61),Z2624,Z3902⟩,⟨(R Z750 u31 31),(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),Z3983⟩,⟨(R u82 Z997 82),Z2056,Z3447,Z4116⟩⟩,⟨⟨(R Z349 u103 103),(R u18 Z1293 18),(R u110 Z2370 110),Z3784⟩,⟨(R Z614 u108 108),(R u126 Z1533 126),Z2681,Z3923⟩,⟨(R u32 Z791 32),(R u39 Z1867 39),Z2968,Z4013⟩,⟨Z1063,Z2094,Z3500,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1157 95),Z2179,Z3615⟩,⟨(R u65 Z443 65),(R u95 Z1368 95),Z2460,Z3831⟩,⟨Z648,(R u32 (R Z1629 u31 31) 32),Z2753,Z3950⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4042⟩⟩,⟨⟨(R u1 Z195 1),Z1214,Z2235,Z3686⟩,⟨Z519,Z1423,(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨(R u110 Z704 110),(R u39 Z1752 39),Z2871,Z3970⟩,⟨(R Z938 u23 23),(R u39 Z2021 39),Z3317,Z4062⟩⟩,⟨⟨(R Z298 u66 66),Z1260,(R u110 Z2356 110),Z3737⟩,⟨Z551,(R u95 Z1474 95),(R (R Z2646 u119 119) u123 123),Z3909⟩,⟨Z778,(R u34 Z1813 34),Z2920,Z3995⟩,⟨(R u82 Z1008 82),Z2065,Z3462,Z4121⟩⟩,⟨⟨Z353,(R u82 Z1316 82),(R u110 Z2377 110),Z3794⟩,⟨Z618,(R u126 Z1545 126),Z2692,Z3930⟩,⟨(R u32 Z797 32),Z1898,(R u126 Z2992 126),(R Z4020 u23 23)⟩,⟨(R u18 Z1077 18),Z2106,Z3524,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u34 Z2119 34),Z3574⟩,⟨Z403,(R u82 Z1329 82),(R u63 Z2394 63),Z3803⟩,⟨Z625,(R u127 (R u95 Z1595 95) 127),Z2700,Z3935⟩,⟨Z814,(R u34 Z1906 34),(R u126 Z3003 126),(R Z4027 u23 23)⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1172 95),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3632⟩,⟨Z460,Z1394,Z2511,Z3847⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),(R Z2779 u62 62),Z3955⟩,⟨(R u82 Z902 82),(R (R u39 Z1979 39) u55 55),(R u126 (R u110 Z3220 110) 126),Z4047⟩⟩,⟨⟨(R u1 Z212 1),(R Z1229 u96 96),Z2245,Z3716⟩,⟨Z529,Z1440,Z2597,Z3886⟩,⟨Z718,Z1780,(R Z2883 u55 55),Z3975⟩,⟨Z964,Z2031,Z3327,Z4091⟩⟩,⟨⟨(R u39 Z309 39),Z1277,(R u110 Z2362 110),Z3760⟩,⟨Z559,(R u32 Z1502 32),Z2665,Z3914⟩,⟨(R u32 Z783 32),(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z4000⟩,⟨Z1032,Z2080,Z3488,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4150,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),(R u110 (R u98 Z2148 98) 110),Z3589⟩,⟨(R u1 Z420 1),Z1343,(R u63 Z2401 63),Z3810⟩,⟨Z631,(R (R u95 Z1600 95) u96 96),(R (R Z2726 u55 55) u61 61),Z3940⟩,⟨(R Z824 u96 96),(R u98 Z1932 98),Z3085,(R Z4031 u23 23)⟩⟩,⟨⟨Z172,(R u32 Z1197 32),Z2224,Z3639⟩,⟨Z497,(R u32 Z1401 32),(R Z2537 u97 97),Z3858⟩,⟨Z664,(R u98 Z1736 98),(R u126 Z2787 126),Z3959⟩,⟨(R u82 Z910 82),Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4055⟩⟩,⟨⟨(R u65 Z232 65),Z1239,Z2294,Z3722⟩,⟨Z539,Z1452,(R (R Z2619 u55 55) u59 59),Z3898⟩,⟨(R Z747 u31 31),(R (R Z1794 u97 97) u103 103),Z2901,Z3979⟩,⟨(R u18 Z981 18),Z2053,Z3337,Z4099⟩⟩,⟨⟨Z329,Z1285,(R u126 (R u110 Z2367 110) 126),Z3765⟩,⟨Z597,(R u32 Z1514 32),Z2678,Z3919⟩,⟨(R u32 Z787 32),(R u39 Z1854 39),(R (R Z2961 u123 123) u125 125),Z4009⟩,⟨Z1053,Z2089,Z3495,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),(R u110 (R u98 Z2161 98) 110),Z3602⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u59 59),(R Z2456 u46 46),Z3826⟩,⟨Z639,(R u32 Z1623 32),(R (R Z2748 u119 119) u125 125),Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R Z3094 u59 59),Z4039⟩⟩,⟨⟨Z187,(R Z1205 u23 23),Z2230,Z3682⟩,⟨Z513,(R u32 Z1407 32),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z671,(R u98 Z1742 98),Z2795,Z3964⟩,⟨Z917,(R u39 Z2017 39),(R u63 Z3272 63),Z4059⟩⟩,⟨⟨Z275,Z1251,(R Z2302 u61 61),Z3730⟩,⟨Z545,(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3904⟩,⟨(R u95 Z756 95),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),Z3984⟩,⟨(R u82 Z998 82),Z2057,Z3452,Z4117⟩⟩,⟨⟨(R Z350 u103 103),(R u18 Z1302 18),(R u126 (R u110 Z2371 110) 126),Z3787⟩,⟨(R Z615 u108 108),Z1534,Z2682,Z3924⟩,⟨(R u32 Z793 32),(R u39 Z1868 39),Z2969,Z4014⟩,⟨Z1065,Z2096,Z3505,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u95 Z1160 95),(R Z2191 u59 59),Z3616⟩,⟨(R u65 Z446 65),Z1369,(R u110 Z2476 110),Z3833⟩,⟨Z650,(R u32 (R Z1630 u31 31) 32),Z2756,Z3951⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1959 39),(R (R Z3119 u123 123) u128 128),Z4043⟩⟩,⟨⟨(R u1 Z205 1),Z1215,Z2236,Z3691⟩,⟨Z522,Z1424,(R u98 (R u82 Z2583 82) 98),Z3882⟩,⟨(R u110 Z713 110),(R u39 Z1763 39),Z2875,Z3971⟩,⟨(R Z940 u23 23),Z2025,Z3318,Z4063⟩⟩,⟨⟨(R Z299 u66 66),Z1265,(R u110 Z2357 110),Z3739⟩,⟨Z554,(R u95 Z1484 95),Z2647,Z3910⟩,⟨Z779,(R u98 Z1826 98),Z2922,Z3996⟩,⟨(R u82 Z1009 82),Z2067,Z3463,Z4122⟩⟩,⟨⟨Z396,(R u82 Z1319 82),(R u63 Z2385 63),Z3795⟩,⟨Z619,(R u126 Z1546 126),Z2693,Z3931⟩,⟨Z804,(R (R Z1899 u97 97) u103 103),Z2994,(R Z4023 u23 23)⟩,⟨(R u18 Z1081 18),Z2109,Z3546,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
