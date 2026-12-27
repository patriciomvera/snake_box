import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2249531 : Store4 := (node (node (node (node (node (lf 90119) (lf 170428060811286) (lf 127558852591782) (lf 1917034)) (node (lf 113259362508938) (lf 1035941177416278150) (lf 1666395641519816754) (lf 113259362508938)) (node (lf 7969822190145161560200) (lf 50033618214931) (lf 8658034801) (lf 7969822190145161560200)) (node (lf 1400875) (lf 1117012018962530504) (lf 3318163) (lf 1400875))) (node (node (lf 13355901063) (lf 3422904347) (lf 1117024664621465800) (lf 131957099724906)) (node (lf 1204243) (lf 12175328513094859710474) (lf 136905641320629) (lf 1204243)) (node (lf 33537319477269) (lf 1089990970819895442) (lf 3244303) (lf 33537319477269)) (node (lf 15906349229) (lf 120960977617050) (lf 3178861) (lf 15906349229))) (node (node (lf 5033517067) (lf 16980091037) (lf 62129722712141) (lf 5033517067)) (node (lf 117108257235091) (lf 761933) (lf 13872528070710125199448) (lf 117108257235091)) (node (lf 88521223381137) (lf 12617996333166656897046) (lf 3522863) (lf 88521223381137)) (node (lf 132503030800529) (lf 139103053766861) (lf 3187075) (lf 132503030800529))) (node (node (lf 95118293082253) (lf 14228750536) (lf 1135037413930401964) (lf 95118293082253)) (node (lf 31338296188951) (lf 647245) (lf 14020102025498824900700) (lf 31338296188951)) (node (lf 15436406918) (lf 8120901719) (lf 3227973) (lf 15436406918)) (node (lf 7852204085) (lf 729121) (lf 138548129792016) (lf 7852204085)))) (node (node (node (lf 1204359) (lf 8120639541) (lf 66527500755017) (lf 2064508)) (node (lf 26940249612303) (lf 729161) (lf 16376553650) (lf 26940249612303)) (node (lf 6107144219) (lf 12470512453668838203410) (lf 3187075) (lf 6107144219)) (node (lf 876587) (lf 51133398278171) (lf 3539297) (lf 876587))) (node (node (lf 110511187370119) (lf 172626681348122) (lf 1925227) (lf 110511187370119)) (node (lf 5570256915) (lf 129207314784459) (lf 139104933028053) (lf 5570256915)) (node (lf 121508719730837) (lf 14564368595) (lf 3293467) (lf 121508719730837)) (node (lf 166029477363726) (lf 6241869909) (lf 3375473) (lf 166029477363726))) (node (node (lf 13624254603) (lf 1548449) (lf 13429734148749316948012) (lf 13624254603)) (node (lf 954862087250813074) (lf 13758980237) (lf 136905641238745) (lf 954862087250813074)) (node (lf 160532187676712) (lf 119311441748119) (lf 3424567) (lf 160532187676712)) (node (lf 434227) (lf 139103053652125) (lf 3416479) (lf 434227))) (node (node (lf 918828891648401546) (lf 47834057990151) (lf 7584194609) (lf 918828891648401546)) (node (lf 119307280507029) (lf 7583948817) (lf 139104664527069) (lf 119307280507029)) (node (lf 7046832169) (lf 8120901717) (lf 3244363) (lf 7046832169)) (node (lf 12148170901) (lf 194621209362531) (lf 131951596797976) (lf 12148170901)))) (node (node (node (lf 4764852231) (lf 12416622745) (lf 132506789404873) (lf 133054732320846)) (node (lf 97316511015049) (lf 15638143177) (lf 68727597867123) (lf 97316511015049)) (node (lf 120407060603027) (lf 133605361361107) (lf 3326211) (lf 120407060603027)) (node (lf 7315267629) (lf 12765570287955624935450) (lf 3359079) (lf 7315267629))) (node (node (lf 110512261243017) (lf 4094009373) (lf 1630361895557480490) (lf 110512261243017)) (node (lf 14161191059) (lf 129206509461643) (lf 1135043461982863572) (lf 14161191059)) (node (lf 8117414157133615939724) (lf 14832836821) (lf 3178789) (lf 8117414157133615939724)) (node (lf 7583703085) (lf 68725718605853) (lf 3424627) (lf 7583703085))) (node (node (lf 11476885643) (lf 12416589985) (lf 132507057873069) (lf 11476885643)) (node (lf 5838659603) (lf 1695823) (lf 136905574121656) (lf 5838659603)) (node (lf 12081004712) (lf 972895731106496662) (lf 3391803) (lf 12081004712)) (node (lf 942131) (lf 778327) (lf 3441023) (lf 942131))) (node (node (lf 1140973575) (lf 127008023060679) (lf 132506990739632) (lf 1140973575)) (node (lf 119307280490633) (lf 598033) (lf 139104597278908) (lf 119307280490633)) (node (lf 11342766217) (lf 8120901657) (lf 3359063) (lf 11342766217)) (node (lf 16443187381) (lf 1612345848116297798) (lf 119857237147676) (lf 16443187381)))) (node (node (node (lf 10134610055) (lf 16711622825) (lf 136905372803273) (lf 131956025983066)) (node (lf 792713258540826760) (lf 1663051) (lf 13724936101522781667380) (lf 792713258540826760)) (node (lf 119857237680266) (lf 133605092909203) (lf 3514795) (lf 119857237680266)) (node (lf 11611234445) (lf 121510733373595) (lf 3359083) (lf 11611234445))) (node (node (lf 1812062219) (lf 12685058205) (lf 129758144315562) (lf 1812062219)) (node (lf 12013756563) (lf 1053962173263995018) (lf 1135043461982617780) (lf 12013756563)) (node (lf 2214830105) (lf 16443416725) (lf 3326245) (lf 2214830105)) (node (lf 11879686289) (lf 6241755165) (lf 3375481) (lf 11879686289))) (node (node (lf 86321394720907) (lf 178126521466952) (lf 139104396091597) (lf 86321394720907)) (node (lf 118207768879239) (lf 13893189830) (lf 68727329366109) (lf 118207768879239)) (node (lf 843815) (lf 1777753) (lf 3244349) (lf 843815)) (node (lf 1482805) (lf 6376054863) (lf 1179664) (lf 1482805))) (node (node (lf 9961593089371192508422) (lf 118211393151111) (lf 1990771) (lf 9961593089371192508422)) (node (lf 7969714099905612644488) (lf 63227757764691) (lf 25636634718) (lf 7969714099905612644488)) (node (lf 15637815465) (lf 119311441666201) (lf 3539287) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 128108608413863) (lf 1687630) (lf 9002857885867424759956))))) (node (node (node (node (lf 155659) (lf 170428060712982) (lf 15503769766) (lf 1966192)) (node (lf 113259362508934) (lf 1035945575462789254) (lf 1666395641519685682) (lf 113259362508934)) (node (lf 1269787) (lf 63227757748243) (lf 1056889) (lf 1269787)) (node (lf 368683) (lf 1117012018828214424) (lf 3375457) (lf 368683))) (node (node (lf 13356032135) (lf 172627352502314) (lf 1080992019110232232) (lf 133057014022256)) (node (lf 1812127763) (lf 120410416455883) (lf 139104664576213) (lf 1812127763)) (node (lf 103914386186389) (lf 5973385299) (lf 3490067) (lf 103914386186389)) (node (lf 15906218125) (lf 120960977551514) (lf 3244397) (lf 15906218125))) (node (node (lf 9597722763) (lf 139100905906333) (lf 68726792478765) (lf 9597722763)) (node (lf 99516339626131) (lf 893005) (lf 13872528070710125199416) (lf 99516339626131)) (node (lf 10805813401) (lf 12617996333166656798742) (lf 3211569) (lf 10805813401)) (node (lf 16174686353) (lf 121510733389981) (lf 3219847) (lf 16174686353))) (node (node (lf 112710479126669) (lf 1630279) (lf 1135039063399170220) (lf 112710479126669)) (node (lf 48932092846103) (lf 647241) (lf 14020102025498824900668) (lf 48932092846103)) (node (lf 3288670247) (lf 5973401625) (lf 3293509) (lf 3288670247)) (node (lf 7852236853) (lf 12987084340327049003040) (lf 1245208) (lf 7852236853)))) (node (node (node (lf 1204363) (lf 3825541145) (lf 66527500754985) (lf 119860592590926)) (node (lf 2214731791) (lf 14564270279) (lf 134156727763122) (lf 2214731791)) (node (lf 6107127827) (lf 120410953392339) (lf 3195139) (lf 6107127827)) (node (lf 129204227498123) (lf 51133398212635) (lf 3162467) (lf 129204227498123))) (node (node (lf 92919001391241) (lf 1548349) (lf 1630362445917470794) (lf 92919001391241)) (node (lf 82814444134824463330082835) (lf 129206375243915) (lf 139104933028021) (lf 82814444134824463330082835)) (node (lf 6936696433977169445004) (lf 14832804051) (lf 3178785) (lf 6936696433977169445004)) (node (lf 166029477330958) (lf 6241869901) (lf 3457393) (lf 166029477330958))) (node (node (lf 10403045515) (lf 1515697) (lf 13429788193594314162220) (lf 10403045515)) (node (lf 954862087519248530) (lf 15906611405) (lf 136905641238713) (lf 954862087519248530)) (node (lf 1417385) (lf 119311441649815) (lf 3473719) (lf 1417385)) (node (lf 7717953587) (lf 1135028616763703500) (lf 3359103) (lf 7717953587))) (node (node (lf 918828892453707914) (lf 118211393167559) (lf 13577380161132188991536) (lf 918828892453707914)) (node (lf 101715094462601) (lf 925773) (lf 139104664527037) (lf 101715094462601)) (node (lf 7046897705) (lf 5973385241) (lf 3293515) (lf 7046897705)) (node (lf 16443154611) (lf 194621209395299) (lf 136349643374616) (lf 16443154611)))) (node (node (node (lf 9597689991) (lf 16711622837) (lf 132506789404841) (lf 136353267253326)) (node (lf 97316510998665) (lf 14564270217) (lf 68727597867093) (lf 97316510998665)) (node (lf 120407060603019) (lf 133604958691475) (lf 3350935) (lf 120407060603019)) (node (lf 7315365933) (lf 12765570287405265141786) (lf 3424615) (lf 7315365933))) (node (node (lf 900812294115631238) (lf 8389107757) (lf 130307900137643) (lf 900812294115631238)) (node (lf 10403111059) (lf 129207314768011) (lf 1135043461982863540) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 16443449557) (lf 3195173) (lf 8117414155484147122316)) (node (lf 7583703081) (lf 8389369941) (lf 3309941) (lf 7583703081))) (node (node (lf 13624369291) (lf 103366442483872) (lf 139104127639757) (lf 13624369291)) (node (lf 5838659591) (lf 5302214727) (lf 136905573990584) (lf 5838659591)) (node (lf 1368103) (lf 118761685926038) (lf 3473723) (lf 1368103)) (node (lf 133602810945683) (lf 778319) (lf 3473791) (lf 133602810945683))) (node (node (lf 5301739535) (lf 118210990497927) (lf 16175169712) (lf 5301739535)) (node (lf 119309428007061) (lf 925713) (lf 139104060407996) (lf 119309428007061)) (node (lf 15637749927) (lf 136903762043093) (lf 3408215) (lf 15637749927)) (node (lf 12685058197) (lf 1612345848116297766) (lf 128653330300956) (lf 12685058197)))) (node (node (node (lf 11208351879) (lf 16711622809) (lf 136905372803241) (lf 138553095848026)) (node (lf 792721505079378060) (lf 58829979639883) (lf 13724936103172250435636) (lf 792721505079378060)) (node (lf 119857170497674) (lf 133605361344659) (lf 3547567) (lf 119857170497674)) (node (lf 15906218155) (lf 120410684874907) (lf 3391851) (lf 15906218155))) (node (node (lf 5033287691) (lf 16980091061) (lf 15772237994) (lf 5033287691)) (node (lf 14161240211) (lf 1679437) (lf 2039929) (lf 14161240211)) (node (lf 2214830097) (lf 48934106587159) (lf 3408175) (lf 2214830097)) (node (lf 16174686381) (lf 8389369885) (lf 3408249) (lf 16174686381))) (node (node (lf 112709673787531) (lf 1679561) (lf 139104396091565) (lf 112709673787531)) (node (lf 83573018345606) (lf 113813011087502) (lf 68727329366077) (lf 83573018345606)) (node (lf 127004935774343) (lf 5973401685) (lf 3350935) (lf 127004935774343)) (node (lf 3825639475) (lf 778329) (lf 113259361976336) (lf 3825639475))) (node (node (lf 113809185431691) (lf 127007486173319) (lf 64329148424243) (lf 113809185431691)) (node (lf 7969822190145161576596) (lf 63228026200147) (lf 8658067577) (lf 7969822190145161576596)) (node (lf 15637881001) (lf 136903762043033) (lf 3359067) (lf 15637881001)) (node (lf 3825623063) (lf 15571148998) (lf 1753174) (lf 3825623063))))) (node (node (node (node (lf 141838208024582) (lf 170427658059798) (lf 1908841) (lf 1982578)) (node (lf 113259295359110) (lf 1646665) (lf 1666395090623021106) (lf 113259295359110)) (node (lf 1946378259) (lf 63228026183699) (lf 1056881) (lf 1946378259)) (node (lf 7181017131) (lf 1794139) (lf 3490145) (lf 7181017131))) (node (node (lf 84122371432583) (lf 172627352502298) (lf 1117020816129196200) (lf 136355548954736)) (node (lf 5570224147) (lf 129206509478091) (lf 139104664576181) (lf 5570224147)) (node (lf 103914386137229) (lf 7852433491) (lf 3293463) (lf 103914386137229)) (node (lf 3288686631) (lf 120410617757850) (lf 3309933) (lf 3288686631))) (node (node (lf 10403029131) (lf 1135011022027194524) (lf 68727060930637) (lf 10403029131)) (node (lf 99516339658901) (lf 14832738507) (lf 13872528070710125068344) (lf 99516339658901)) (node (lf 10805813393) (lf 12617996332616565440534) (lf 3309873) (lf 10805813393)) (node (lf 1080961228892078224) (lf 139103053766813) (lf 3375485) (lf 1080961228892078224))) (node (node (lf 112711552868493) (lf 56630687899719) (lf 1974385) (lf 112711552868493)) (node (lf 84122774184073) (lf 925775) (lf 14020102025498824769596) (lf 84122774184073)) (node (lf 3825541159) (lf 66526426882121) (lf 3342661) (lf 3825541159)) (node (lf 12416622771) (lf 63229100089443) (lf 113259898847256) (lf 12416622771)))) (node (node (node (lf 9799024774) (lf 8120639529) (lf 66528037642281) (lf 128656685744206)) (node (lf 3288473615) (lf 15638012103) (lf 16309174450) (lf 3288473615)) (node (lf 6107127819) (lf 133605092925651) (lf 3227907) (lf 6107127819)) (node (lf 11544125578) (lf 12765570287955625001034) (lf 3309923) (lf 11544125578))) (node (node (lf 110511187435657) (lf 4094074909) (lf 1630362445917470762) (lf 110511187435657)) (node (lf 10134659219) (lf 129207314800843) (lf 136905641074869) (lf 10134659219)) (node (lf 8117288054694580748428) (lf 16443416787) (lf 3244321) (lf 8117288054694580748428)) (node (lf 166029074677774) (lf 8389369947) (lf 3482023) (lf 166029074677774))) (node (node (lf 11476787339) (lf 1515681) (lf 139104396091627) (lf 11476787339)) (node (lf 1237015) (lf 14832738445) (lf 136904835801273) (lf 1237015)) (node (lf 1482921) (lf 118211661586583) (lf 3522871) (lf 1482921)) (node (lf 63225475784723) (lf 995415378645057692) (lf 3383707) (lf 63225475784723))) (node (node (lf 1171471) (lf 127007486189767) (lf 132507057856689) (lf 1171471)) (node (lf 119307280507017) (lf 630801) (lf 139104597410012) (lf 119307280507017)) (node (lf 11879653543) (lf 66526426865689) (lf 3490127) (lf 11879653543)) (node (lf 12685090997) (lf 1892455) (lf 1277980) (lf 12685090997)))) (node (node (node (lf 11208302727) (lf 136901614280857) (lf 136904835915977) (lf 138552290541646)) (node (lf 6493974569610265067656) (lf 15638012041) (lf 68727597867061) (lf 6493974569610265067656)) (node (lf 85772310036618) (lf 133605361377491) (lf 3449251) (lf 85772310036618)) (node (lf 11879686315) (lf 121510733439179) (lf 3457383) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 8389107741) (lf 15839617226) (lf 900812294652502150)) (node (lf 12013723795) (lf 981897982156300426) (lf 1117027414004367540) (lf 12013723795)) (node (lf 8117414157133615890572) (lf 16443482325) (lf 3227941) (lf 8117414157133615890572)) (node (lf 7583703057) (lf 6241820701) (lf 3342709) (lf 7583703057))) (node (node (lf 13624500363) (lf 630857) (lf 139104127639725) (lf 13624500363)) (node (lf 10256777027746147745798) (lf 12322848423038629232654) (lf 136904768684216) (lf 10256777027746147745798)) (node (lf 335911) (lf 118761685827734) (lf 3506491) (lf 335911)) (node (lf 12081062034) (lf 6376087639) (lf 3506559) (lf 12081062034))) (node (node (lf 5301723147) (lf 127007083520135) (lf 16175136944) (lf 5301723147)) (node (lf 119309428007049) (lf 1728595) (lf 1139544861982818492) (lf 119309428007049)) (node (lf 12416589993) (lf 119311441764505) (lf 3424599) (lf 12416589993)) (node (lf 16443220149) (lf 1612345848116068390) (lf 131951865233436) (lf 16443220149)))) (node (node (node (lf 13355835527) (lf 4094058523) (lf 132506789159081) (lf 128658296356966)) (node (lf 792721505079378056) (lf 58829979607051) (lf 139104933028083) (lf 792721505079378056)) (node (lf 1286173) (lf 981902380739747986) (lf 3383707) (lf 1286173)) (node (lf 11879686285) (lf 120960977617098) (lf 3441003) (lf 11879686285))) (node (node (lf 2885902347) (lf 12684992669) (lf 1941613) (lf 2885902347)) (node (lf 14161436819) (lf 630859) (lf 66528306077785) (lf 14161436819)) (node (lf 2214797329) (lf 48934106488855) (lf 3440943) (lf 2214797329)) (node (lf 11879653521) (lf 139103053766869) (lf 3449251) (lf 11879653521))) (node (node (lf 95118293049483) (lf 1745097) (lf 132507057627309) (lf 95118293049483)) (node (lf 117657878806662) (lf 13893189774) (lf 68727329235005) (lf 117657878806662)) (node (lf 11275657350) (lf 66526426882133) (lf 3547567) (lf 11275657350)) (node (lf 4094074931) (lf 6241853473) (lf 128652524994576) (lf 4094074931))) (node (node (lf 113809185431687) (lf 127008023044231) (lf 63228563054643) (lf 113809185431687)) (node (lf 7969822186296669536392) (lf 63227623530515) (lf 8658067569) (lf 7969822186296669536392)) (node (lf 15637749897) (lf 136903762026649) (lf 3391835) (lf 15637749897)) (node (lf 3422871575) (lf 15571148966) (lf 1785946) (lf 3422871575))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 66528037642343) (lf 2031736)) (node (lf 1187857) (lf 7047028807) (lf 16376553682) (lf 1187857)) (node (lf 1946378251) (lf 12470512451469814947858) (lf 3162371) (lf 1946378251)) (node (lf 352267) (lf 51133398278219) (lf 3514795) (lf 352267))) (node (node (lf 92919001325703) (lf 172627352436762) (lf 1117024664621220008) (lf 138554572243056)) (node (lf 3422773267) (lf 113813212455051) (lf 134706483601589) (lf 3422773267)) (node (lf 121506572181645) (lf 7852466261) (lf 3244315) (lf 121506572181645)) (node (lf 166029477363750) (lf 1810525) (lf 3342701) (lf 166029477363750))) (node (node (lf 11476770955) (lf 1548473) (lf 68727060930605) (lf 11476770955)) (node (lf 117108525703317) (lf 15906480331) (lf 13872528070709319761976) (lf 117108525703317)) (node (lf 10805780625) (lf 119311441748167) (lf 3359031) (lf 10805780625)) (node (lf 1466419) (lf 139103053717661) (lf 3391869) (lf 1466419))) (node (node (lf 112711552966797) (lf 56630687948871) (lf 62129722695729) (lf 112711552966797)) (node (lf 101715094462613) (lf 647185) (lf 14020102025498287898684) (lf 101715094462613)) (node (lf 3825606697) (lf 66526426882073) (lf 3162443) (lf 3825606697)) (node (lf 12685058227) (lf 194620672491619) (lf 117657945423896) (lf 12685058227)))) (node (node (node (lf 1543626759) (lf 8120639513) (lf 136905372803303) (lf 131955220676686)) (node (lf 3288604689) (lf 13490512009) (lf 2007157) (lf 3288604689)) (node (lf 10404368996933625331722) (lf 118211795902611) (lf 3293443) (lf 10404368996933625331722)) (node (lf 4094042157) (lf 12765570287955625000986) (lf 3342691) (lf 4094042157))) (node (node (lf 110512261177481) (lf 8389107765) (lf 1630362445917274154) (lf 110512261177481)) (node (lf 10403094675) (lf 120410416439435) (lf 139104664330421) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 14295916693) (lf 3293473) (lf 8117414157133615939732)) (node (lf 1450033) (lf 6241869853) (lf 3391859) (lf 1450033))) (node (node (lf 13624270987) (lf 1450145) (lf 132507057873101) (lf 13624270987)) (node (lf 5838675991) (lf 15906480269) (lf 136905574121688) (lf 5838675991)) (node (lf 1482925) (lf 118761685926086) (lf 3359035) (lf 1482925)) (node (lf 417811) (lf 778331) (lf 3408255) (lf 417811))) (node (node (lf 1140973579) (lf 113812943986823) (lf 16175169768) (lf 1140973579)) (node (lf 101715094446217) (lf 925769) (lf 139104597409980) (lf 101715094446217)) (node (lf 12416524455) (lf 8120901705) (lf 3162451) (lf 12416524455)) (node (lf 12416622741) (lf 57731273252903) (lf 113260167282716) (lf 12416622741)))) (node (node (node (lf 13355786375) (lf 12416524441) (lf 136904835915945) (lf 136353804124246)) (node (lf 720655664502898824) (lf 1044953874296258696) (lf 13724918087124272185396) (lf 720655664502898824)) (node (lf 119857237680274) (lf 120410953375891) (lf 3482023) (lf 119857237680274)) (node (lf 12684992683) (lf 121510733439131) (lf 3539303) (lf 12684992683))) (node (node (lf 1138699) (lf 11658900734476825231388) (lf 15839617194) (lf 1138699)) (node (lf 14161207443) (lf 1053955576194228362) (lf 1135041812513849524) (lf 14161207443)) (node (lf 1318945) (lf 14832803989) (lf 3309861) (lf 1318945)) (node (lf 11216124826914660876304) (lf 8389369933) (lf 3252619) (lf 11216124826914660876304))) (node (node (lf 7453250302387237781643) (lf 696397) (lf 130307900154029) (lf 7453250302387237781643)) (node (lf 118207768879251) (lf 113813078204559) (lf 2072701) (lf 118207768879251)) (node (lf 319495) (lf 118211594469526) (lf 3522875) (lf 319495)) (node (lf 16241811602) (lf 6376087631) (lf 3539327) (lf 16241811602))) (node (node (lf 5301723143) (lf 127008023109831) (lf 132506990739632) (lf 5301723143)) (node (lf 6789122479188201341064) (lf 50033618231379) (lf 1056863) (lf 6789122479188201341064)) (node (lf 11879653513) (lf 136903762043081) (lf 3490135) (lf 11879653513)) (node (lf 16443154581) (lf 1612345298024710182) (lf 138548935098396) (lf 16443154581)))) (node (node (node (lf 11208417415) (lf 4093992987) (lf 136904835670185) (lf 131956831289446)) (node (lf 792721505079361672) (lf 12175256455500821782538) (lf 136905641320661) (lf 792721505079361672)) (node (lf 33537319477275) (lf 1089988771796639890) (lf 3211535) (lf 33537319477275)) (node (lf 15906250925) (lf 990912328639266970) (lf 3457387) (lf 15906250925))) (node (node (lf 5033385995) (lf 16980091053) (lf 68727060930667) (lf 5033385995)) (node (lf 86321931657363) (lf 7315497035) (lf 66528305946681) (lf 86321931657363)) (node (lf 1297054836503805968) (lf 12617996333166656897094) (lf 3457327) (lf 1297054836503805968)) (node (lf 16174686377) (lf 121510733455517) (lf 3539321) (lf 16174686377))) (node (node (lf 112710479093899) (lf 1745101) (lf 1080994218401956012) (lf 112710479093899)) (node (lf 1253401) (lf 13893157006) (lf 68726792364093) (lf 1253401)) (node (lf 126455112851590) (lf 5973401673) (lf 3178821) (lf 126455112851590)) (node (lf 4094107701) (lf 761889) (lf 131951059927056) (lf 4094107701))) (node (node (lf 79174434898054) (lf 963883583378350214) (lf 1666395641519816786) (lf 79174434898054)) (node (lf 7969822190145161576584) (lf 63228026216531) (lf 1056893) (lf 7969822190145161576584)) (node (lf 8560118009301034123400) (lf 136903761928345) (lf 3490139) (lf 8560118009301034123400)) (node (lf 170428060811302) (lf 127558852591782) (lf 1884262) (lf 170428060811302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1642314c315069d 0x16f429e45918b9a 0x18ae02682dc8a7b 0xb7a316c04d00fd) (w 0xde4130462f8032 0x18ce20384c08c63 0x147628e85cb09f1 0x172a31ac5cd0b71)) (q (w 0x13e42c185cb8b9a 0xfc42c885b88c6f 0x153a2c8c4070c66 0xbcc2ec454f8b9a) (w 0x14da31dc6030c73 0x9640a485630b02 0x18fe28b85948c7b 0x13e42e5c5cb0b71))) (q (q (w 0x151a321c6330c83 0xab41ce46358c6a 0x191e13b82d88c8b 0xb7a324c173084d) (w 0xa9c130464b809e 0x193e02582dc8c9b 0xa9416e46518746 0x195603e82de8ca7)) (q (w 0x13e232bc159034d 0x98c16f46598baa 0x3641aa465b80da 0x197e1e785fc8cbb) (w 0x138a330c1890351 0x198e27d8495045e 0x10360d9840d08d5 0x11ba332c1e503a9)))) (q (q (q (w 0xdec26a4667889a 0x19ae24e848a8cd3 0x1612336c2410c11 0x161c2b645858b0e) (w 0x145628a85488adb 0x15ea337c3d50bf9 0x19c62c1857b8b9a 0x154228cc5190aa9)) (q (w 0x14642bf45518b92 0x15562bd85c48a33 0xe8a2e8c5d109f1 0x18c2339c3c10546) (w 0x145c29f463186ea 0x46400581168ceb 0x4662e68546822f 0x15c22a3c5bd0ae9))) (q (q (w 0x16b42e945718b9a 0x6ac29fc4f90a7e 0x150628d85408aeb 0xf0413046778356) (w 0x19ee2e485c68cf3 0x96233ec37b09a5 0x144c29c467f8abe 0x127426945138292)) (q (w 0x1a0624e84888a73 0x15cc2bec5c90af9 0x1a0e13b82de8ae7 0x181a342c26b05bd) (w 0x116423946878a06 0x14f629e85488d13 0x7cc19b81290195 0xb64027807e8253))))) (q (q (q (q (w 0x19bc2fd41f385be 0x19be157839c8a93 0x17ea345c40707e9 0xf94300468d87a2) (w 0xd4a348c6050d1f 0x11d2187c375061e 0x1752349c16d02e6 0xa4423a45d58b0e)) (q (w 0x16ae28b85aa8d2b 0x16662dc85cd0b31 0x11d22e6c27b05bd 0x6241134697880a) (w 0x16f42d84699846a 0x1a6e21e84728b63 0xd4234ec27905bd 0x16e4263469f8616))) (q (q (w 0x1a8e2a785b88d43 0x16ea352c02105bd 0x16ee26184e10cf6 0x6240d6853d03fd) (w 0x1704283453d83a2 0x52400285310d4f 0x1aae1b884c48d53 0x16ba356c4910c0d)) (q (w 0x6240d645af8b92 0x1ac614980328d5f 0x12356c6ad0c11 0xb72283c5090a0e) (w 0x12442414509855e 0x80c31a84c68d67 0x146e28d85568c6b 0xfda2abc20f0d55)))) (q (q (q (w 0x153c2e246ab82b2 0x145e28b854a8d6b 0x10ea35bc2ad05b9 0x183a35cc04d009e) (w 0x101c35046bb85e6 0x1af622684368d43 0xab41e9c3d30bf1 0x123c27646bf8cbe)) (q (w 0x123c11584f08d83 0x1b1622684ec8d87 0x19e2363c2f30c05 0x1b261ce8679877a) (w 0x12d2365c26b05b1 0x35c1a846cd8666 0x56429e43518c62 0x11fc21e86c08a7b))) (q (q (w 0xe9c24784f088ff 0x167e2d6859e8d83 0x16b627981f509d9 0x7fc28bc5170b29) (w 0x744112459587ee 0x1b460c4842e8d9f 0x88a2cdc5c90b35 0x104423746d38a36)) (q (w 0x1b5e19a84f28dab 0x15be2af85c10add 0x18522b3c5c10acd 0xab41d246d98922) (w 0x1b7621f84e68db7 0x9822c9c5bd0b25 0xa2c1a945bd8662 0x1092370c2810dbf)))))) (q (q (q (q (q (w 0x1b8e237847302f2 0xe82372c27906ad 0xe82373c2610662 0x7c425b46e9858a) (w 0x10aa0f8c4cf09aa 0x145c101447f88fe 0x1bae20284d48a2f 0x133c269817b0845)) (q (w 0x1bbe2cf842e8ddb 0x157a378c01905b5 0x1a9e12c80050d4e 0x1bce0e481cf0d51) (w 0x1bd602e823d0255 0x98237bc33309d9 0xa2c13f402f805e 0x1bee18a83528df3))) (q (q (w 0x121a32ec6310cb9 0xc441d086fd866a 0x1c0615682d88dff 0x1c0e267817b09a5) (w 0xe9236fc6df06ad 0x172c26246e98dd2 0x172e24884c589f2 0x173a31bc63707c5)) (q (w 0x13e41c687058afa 0xf3c27f83ad0e0f 0xe7402982b68e13 0xb2c23042b78742) (w 0x10ae21f842a8e17 0x1c3600b828f0069 0x1a9a387c40f08e9 0x1a5a180c30105ee)))) (q (q (q (w 0x67c38546a7835e 0xd2385c47508de 0x4e04f809b0026 0xe42388c27706ad) (w 0x14c3274713875a 0xe3c33883e28c9f 0x1c5620983fc8ce3 0x1c5e2b282e304b1)) (q (w 0x175627c85d50aed 0x18da38cc5cf09f1 0xeb431b471b8776 0x171c2e485ce8e3b) (w 0x172627085c789f2 0x3da2b2c56504b1 0x171427145cf804a 0x118c0ad87148e3f))) (q (q (w 0x1ec16e415b82a2 0x15de2c385768e2b 0x175a2e9c5d309f1 0x13e411487218a36) (w 0x15362ae854c8453 0x157627c82010bae 0xd4a391c0cf041e 0xb62392c34f0042)) (q (w 0x1bc2393c2dd003a 0x892378c6e504f2 0xa041a74729846a 0x1c9c14142818e4a) (w 0x175419f472585b2 0x162c2e0855e8bab 0x5bc26a455f84b2 0x962395c41707fa))))) (q (q (q (q (w 0x8c13f45618ac2 0x100a396c3fb07fa 0x133a324c3fb0c92 0xa9439244cf881e) (w 0x158e2b182588e5f 0x121c24681eb0971 0x190632084c68e63 0x134a12cc56f04b1)) (q (w 0x161c2bf456f86fa 0x89439084f88aff 0x10d402a82b48e43 0xab43924733886e) (w 0x13e4382838e8e6b 0x11c620284708e0b 0x65c0c64737835e 0x1cee13b834e8e73))) (q (q (w 0x18ca39ec40f08dd 0x35c18746338a02 0x140e2818556861f 0x10322abc3cf0e25) (w 0x14042c8440d8a02 0x1c4e1e7871c8b23 0x12338c3cf0ce1 0x1444002450f8a1e)) (q (w 0x142e28580048a23 0x2aa002c50d0009 0x14c40a440ab8a46 0x148e29981488a1b) (w 0x522298c5350291 0x175c27c41498a6e 0x2ae2c380aa89f3 0x142a299c5c10b15)))) (q (q (q (w 0x170c291450b8b86 0x162db80048a47 0x1582298c5b70a61 0x160429245358b6e) (w 0x14a62c085288a4b 0x15aa297c5810a5d 0x160428745378b02 0x15862c085628a1f)) (q (w 0x1c4a288c55b0a21 0x9f418e455b89fe 0x11d22b1c0bd001a 0x11840cf814b084a) (w 0x1ca22c0c6e30ad7 0x2f424445878212 0xb2c239458b863a 0x170615187248b6f))) (q (q (w 0x1bf22e1c54d0401 0xcb424645d78656 0x13c15c46fd8912 0x1c7616f82d90e27) (w 0x11bc23a819f08c1 0x1ca614c82dc88c3 0x42427385550721 0x163a2aac2350762)) (q (w 0x1d061f4873f8a22 0x71c3a1c2f50915 0x71c17a848c8e8b 0x40c17a83a08e8f) (w 0x1d2e2e384e48e93 0x13c003828305bd 0x161c23d838e8e9b 0xcb4278447b89ca))))))) (q (q (q (q (q (q (w 0x1d460cd84628e9f 0xd023a9c4350876 0x15842d24755819e 0x16960c984498892) (w 0x10aa3abc73f07cd 0x12441f286330b32 0x111c222863c8b33 0x111e1568752888b)) (q (w 0x11ea319c2f506a5 0x13ca23dc3b10212 0x7d425a463d83ea 0x4c405780c88ea7) (w 0x1d4c27940c9826a 0xb1421a44ed89da 0x121a3acc7330ea7 0x11ba3adc4a3061a))) (q (q (w 0x964183475d8826 0x1c1e14d8706860f 0x9823afc24109e5 0x13cc3b0c3c70792) (w 0x169e28985a68ec7 0x1bda3b2c1c308e5 0xca424346f78662 0xd3c05b83208ecf)) (q (w 0x1dae138876986aa 0x1db6138841107f5 0x10143b7c1c308e9 0xd0c00782d48ee3) (w 0x8ec278426984d2 0xd0c05283088ee7 0xaa421a4309867e 0x8e40a84775889e)))) (q (q (q (w 0x1de613183548eef 0x1d923bdc1c304a5 0x13a4237477d889a 0x1e06138834e8eff) (w 0x1e0e201828d07f9 0xc7a3c2c2910ccd 0x11823c3c3a30176 0x2c18e47898522)) (q (w 0x9743b5478b856a 0x96c20884608ed7 0x13b622c84ec8f1b 0x3fc08080ad0195) (w 0xf0c1df8260815b 0x10ec16587508197 0x8c0ae4751886a 0xbd414c847e8f1f))) (q (q (w 0xfea23fc3a10746 0xd523c7c3fd0f1e 0x134a3c8c27106ee 0x1e56103879386b2) (w 0x9823cbc44f0869 0x7c60f887998832 0x1e6e1bb837304c1 0x10ec22b80510319)) (q (w 0xdf41304457886a 0x1e1c1ce437d86fe 0x1e7610d84d48f0f 0x13ca0bac17508e9) (w 0xe723cfc4550486 0xfa23d0c2cb058e 0x18404a47a38abe 0x162e2c584868f4b))))) (q (q (q (q (w 0x1e1a23dc23508f5 0x111e223875104be 0x19123d3c27707f5 0x66c0c647a98652) (w 0x10ec21a804d0f57 0x12b4269404d85ba 0x9e43178354895b 0x1ebe19682608f5b)) (q (w 0x159e33f85670541 0xb623d8c45509dd 0xd8c3aa47b3855e 0x1ed6156804c8eab) (w 0x111a3dbc03f0acd 0x32c1d14447855a 0xac4315843a8f73 0x1ea619887a88f77))) (q (q (w 0x1e5a3dec26d05b1 0x6c0ae4797854a 0x1f0624884e48f7f 0x125a3e1c31304c1) (w 0xb7a24bc5610b66 0xb142de45b380da 0x1f1e05c83a08f8b 0x11ba3e4c2b105b9)) (q (w 0x106423047cb858e 0x96c39747cd84c2 0x1e1437b82608e5f 0x1c4c16f46f7889a) (w 0xe02389c2770c8e 0x1d9a1c0c25b04be 0xb1c2b547678666 0x30e061812a8ad7)))) (q (q (q (w 0x11823e7c1e703a9 0x15ac37147cb8f96 0x1f4622684728ad7 0xa8c1f8840508c1) (w 0x1f4e16f82dd04c6 0x1f5613c862f0dc9 0x1cea3ebc3290641 0x1f6613b8355016e)) (q (w 0x1f6e05d80b30e21 0x19261fd82910c91 0x13b23eec16d02b9 0x1a4c1fe44ed84be) (w 0xbfc1a047df8826 0x9ac18c834e8fc3 0x1a8628e86a08fc7 0x80a28cc519044d))) (q (q (w 0x1e1438e47e5819e 0x13523c2c25b0516 0x129427847e7849a 0x1fae25284ee8fd3) (w 0x80a3f6c51b044d 0xb2c23747ef8a9a 0x86426a47f184c2 0x12de19984b68fe7)) (q (w 0x124c22247f589a2 0xb240344495892a 0x1fe6084838e8fef 0x1fee00f80b70019) (w 0x139a3fec3710ab5 0x6c3ee47ff846a 0x19c61d786708fbb 0x20061d180bb0739)))))) (q (q (q (q (q (w 0x1c32401c7dd07f9 0x201604b809b02ee 0x2be09880af0269 0x27c0be82950025) (w 0x57e0b9815e900f 0x982404c29104c1 0x5642ca480b84da 0x454059835704c6)) (q (w 0xf4c157868d023a 0x18041f2865f0736 0x322cac1d10d7e 0x16542f681110faa) (w 0x181c107839b055e 0xa8c31885e30f36 0x1656346865f07a6 0x1b942df80cd0b85))) (q (q (w 0x2e4247800d0a06 0x18142468487038e 0x83c1cd82af0b2a 0x18c42f1879b0c0e) (w 0x1a3432f83d30546 0x9dc317800c8b2b 0x16542ff87110fb6 0xf4c34682af0736)) (q (w 0x191c34645958cbe 0x4ec2f645c387a6 0x1f5603f82dc8c5f 0xf6c2c847db8c9e) (w 0xf6e30383e50d5a 0x1b722c8c39d0cbd 0x13dc11a86990d6a 0x1d4430046b58206)))) (q (q (q (w 0x32c2f683a50d6a 0x1b243048591074e 0x1a3436586030cbe 0x1c541e9459187a6) (w 0x9e403e82da8d6b 0x1b2e1d2865e85b7 0x1a440d4873707e1 0x154c24686750c7e)) (q (w 0x17fc21481890d32 0x154c22b86008aa7 0xe7419882610596 0x2e408883530bda) (w 0x182436581030166 0x98c135806d0d92 0xc5c2c882d905ba 0x1a341e986470cbe))) (q (q (w 0x115c35a800c88af 0xb6e1e9868d05b6 0xd4a22bc2790ca9 0xc5c2a9c0b30b2a) (w 0xabc3468457001a 0x16461e9865f05b6 0x80a32ac6790741 0x165c103854d02b2)) (q (w 0x19d62b587d309a6 0xcc419a8353019a 0x98437f86910742 0x9dc2ff86bf0546) (w 0xb7c13585910caa 0xabc22b800d062e 0x197c34683d305b6 0x1ad615186e68b23))))) (q (q (q (q (w 0x1ad238ac5b90a05 0xd3c05986bf0f12 0x164416b83570546 0x1a3422b800d062e) (w 0xf4c32f82db055e 0x19540e186948d6b 0xd3c1ab80b30d6a 0x3418b859105ae)) (q (w 0xb6c157868d08ae 0x18122c8c3d30cbe 0x17fc29e86b5891a 0x180416f806d0c92) (w 0xd3c3cd85910d7e 0xf4c16d82a30d1a 0x2d4006453d8cbe 0x83c22b853d0e6f))) (q (q (w 0x1e6c3038357055e 0xb6c151868d069e 0xde42f1865f07a6 0x1a341e9826b069e) (w 0x166c2d7847e8a7b 0x1d4622b800c88ff 0xabc346853d062e 0x14f616d83d30cbe)) (q (w 0x16563468595069d 0x165413c85530019 0x19e418585538742 0xa8c346853d04c2) (w 0xf4c32f82db055e 0x1e6c1ed86048a7b 0x2cc05c8353091a 0x164c35543db862e)))) (q (q (q (w 0x1bfc348842b0b3a 0x17fc006826107b6 0x98c13b827904d6 0xabc15182990d1a) (w 0x14f430483d30cbe 0x1afc30085910c06 0x166435a442b85b6 0xd643cd80b50c0e)) (q (w 0x167618b834f06ae 0x181418a86ff0e61 0x182430383710b32 0x1a342ce87508b33) (w 0x197c15782a30532 0xb6c35f860107a6 0x14f430485910c06 0x1e6c324453d8856))) (q (q (w 0x1a3422b800d0fb2 0x14f42ff459d87a6 0xabc2c8842b0b3a 0x197c1e982db0546) (w 0x10ae3c4856a85b7 0xb64346834f0f36 0x1764179860307a6 0xb6229ec3ed05b6)) (q (w 0x197c1e9853d0546 0x9e416d87d48a7b 0x16461e9868d0a7a 0x16441e9864f0d95) (w 0x180c37685988b23 0x1a44066867507da 0xcc42eb833506a6 0xa641f686010732)))))))) (q (q (q (q (q (q (q (w 0x98418785e305ae 0xabc006826b0546 0x14f413c865f0b22 0x15aa16bc3d30d1a) (w 0xf6c1a986030f36 0x180416b83a10166 0x9ac151826307da 0x197c2c882af001a)) (q (w 0xf4c346853d04f2 0x165c2a0866085af 0x11cc20281af07e2 0xe8c03682cb0e16) (w 0x984153864f05ba 0x98c13c826b001a 0x1a4418583170c02 0x1a3432f82d7062a))) (q (q (w 0x10ac3d6430f87a6 0xa8c15787cd001a 0xf4c32f868d05b2 0xc2c18b83ed061e) (w 0x1b1c346865f05ae 0x3216bc2db0bb2 0x1a3413c830f8f76 0xe6618b870107a6)) (q (w 0xf6e32f83d30d1a 0xcc413087a10869 0x193c00680b306a6 0x1bc41d2870104d6) (w 0xb5c35f83db0c8a 0xb5e32f83d30d1a 0xe64380826b0d91 0x197c1e9868d0d7e)))) (q (q (q (w 0xf6e16c83d28733 0x19421f8c5310ad1 0x9e4135800d0cf2 0xc5c16b83d307b6) (w 0x19821edc65f0d1a 0x1eb40368695035e 0x14ec179860305be 0x984006826b08fe)) (q (w 0xa8c157839b072a 0xc2c302869107b6 0xf4c3468317062a 0x180432f82db0bb2) (w 0xe721cac2d70732 0xf4c346866f0aa6 0x640f943998cbe 0xe6e13586df05be))) (q (q (w 0x1a341cd86790731 0xb6e32f82db07a6 0x192216bc39505ae 0xa8c3cd82610eda) (w 0xf4c16b85ff04ee 0xe5632f868d0616 0x17fc1e9868d0c8e 0x17fa1ccc2db05ae)) (q (w 0x1a341e982d70c8e 0x9843fd87828737 0xd541cd82a3055e 0x197c16d830b0732) (w 0xf4c16b85ff04ee 0x1fec1aa42db8d1a 0x83c3f74399869e 0x178c06684c10b7e))))) (q (q (q (q (w 0x18c438886070d5a 0xe641ac83950f36 0xfec201840502a6 0x17fc13b84f70c0a) (w 0xa8c16d868d05ae 0xb6e1e9865f055e 0x122c08c848f0e29 0x340a980b50406)) (q (w 0x83c14880190802 0x178c198826105be 0x18c41d080cd0c0e 0x18a438885950f36) (w 0xa8c15782db062a 0xb5c2ff82770cbe 0x17fc2e1868d07a6 0x54c31a42d785ae))) (q (q (w 0xb6e1fd8403080a 0x123424381eb03a9 0xe6e22184e2872b 0x12321e9c6e106ad) (w 0x7ac24643db862a 0x1232215c315090e 0x10ae18a842b03aa 0x572221c6e90dcd)) (q (w 0x11fe1fd840302e6 0xd5227bc1570d51 0xca613c86e50652 0x14ee1a986df0885) (w 0x14f621d87ab0869 0x9822a9c2770805 0x9dc23f456984e2 0x13bc16583cc8ad7)))) (q (q (q (w 0x744241459189e2 0x165e1a582de8b2b 0x69a241c5af0905 0x7440ff45998a82) (w 0x16fe13b84008b3b 0x170e148828d06a9 0x100a31ac3590ef1 0x110a00dc01b003a)) (q (w 0x110e1ab835304e2 0x1952210c5c30841 0xb7a2e1c2610622 0x1952230c461051a) (w 0x194612e83bd0e9e 0x19560e4822f0445 0x11ba141c28d0505 0x1994269465f8832))) (q (q (w 0x199440484d08cdf 0x121c05e866f0ceb 0x13ba346c49d0912 0x1a32348c4530f9e) (w 0x2f4348866f0ece 0x1a3624e8489090e 0x122424380bd0ce9 0xb1c21d46758ece)) (q (w 0xd1c13f4691886e 0xd1e00387bb08fe 0x96c2278423031a 0x1a440ea814f029a) (w 0xaac0c64423817a 0x53c2688423086a 0x19d434881d50cca 0xaae2448487017a)))))) (q (q (q (q (q (w 0x1ce2fc80730bb1 0x17e2211c063013d 0x114421b467585ca 0x1afe33a86028d2b) (w 0x121c05e82ab0cdd 0x1b4c27c42ab8912 0x1b1e17286028cdf 0x9fa364c53307d5)) (q (w 0xcac18e46cb8f06 0x1b5e36b84b48da7 0x12ca370c02901f1 0xb9c35d44b38dae) (w 0xeb41d785f68d77 0x196032809e8bef 0xfa230cc2e50c31 0xf4a36bc5130b1e))) (q (q (w 0xb942ef43d38632 0x84c10c81508bbf 0x132e26584768dcf 0x17dc2f883bb0c35) (w 0x17de36c86108be3 0x117a308c49d09dd 0x123c3a1445f8596 0x1aec2ef85da8c37)) (q (w 0x177e21f86008bb7 0x117e277845f09e1 0x3235dc19b02a1 0x11aa36cc07b00fa) (w 0xb407c46e9880e 0x94a378c1470ddb 0x1b120b7c16f02da 0x45231ec44d0c7a)))) (q (q (q (w 0x84c269411580a6 0x12ac10984d08d8b 0x5d620d81748dff 0x1342385c2e70bb1) (w 0x5d620d81750efe 0x1fca33bc0730ced 0x12ac36247158836 0x1dca3a1c71502a2)) (q (w 0x8ec277474f8992 0x1d3c198826108b2 0x106c20c84c902a2 0x5d40a847438e86) (w 0x11d20bac7430dfe 0x1d0c0a886ff837e 0x13c40f684d08e9f 0x1d0c0ba874f0956))) (q (q (w 0x7b6136871c82eb 0xe423a1c29b0bf9 0xa44213474f8536 0x1db60c4842c8ea3) (w 0xfea3b9c3ad0bf9 0x14f23bcc2910516 0x12843bfc1d50016 0x323c4c487091a)) (q (w 0x15242ea4347868e 0x1e2417a83470636 0x182427e85fb06b2 0x984152843508a6) (w 0x9843cb86030ece 0x9ec13b82630ece 0x1cac0a8434784da 0xc3a395c4a10bab))))) (q (q (q (q (w 0xd1c3958489017a 0xa943e1434784f6 0x66c0c58435001a 0xd1e136827b068e) (w 0xac413083130019 0x9ec1a3843b0d22 0xa943c4434784da 0xd1c243849f04c2)) (q (w 0xd943db434784da 0xcfc1c6838f06ba 0x13842e285710af6 0x152409985ed0762) (w 0x17ec18d80bb0bfa 0x123c25c81f505ea 0xc3c18d80b10b16 0xb3c22986090e62))) (q (q (w 0x10d4280843d0596 0xaec3cb82a50c06 0x181c168842904be 0x17b409b812c8577) (w 0x146c2c1858707c6 0xd8419f85790ae2 0xc3e30484fb075a 0xd762f6822b0265)) (q (w 0x8a42a881090446 0x113430185010e32 0x6040288047061e 0x3415884350876) (w 0xcbc18985fd0a92 0x175c2fd82f50622 0x1302187c6fd038e 0x17b420285870d46)))) (q (q (q (w 0x52c0cc81330f1e 0x13ec0e3818d0e72 0xcbe3ef81508627 0xac41b083130d2a) (w 0x68409985ec8627 0x10f423185550346 0x109c3c741338c12 0x4cc21b818d0296)) (q (w 0xac400680b90626 0x182427d877f0532 0xce425185fd0a92 0x121c322848f094e) (w 0x9842eb86fd061e 0x17ec1a386070576 0x98c13b827b04da 0x68e02a818c8267))) (q (q (w 0xad4279825f0e61 0xa3413f84430eb2 0x68c0a581970f1e 0x2405e80b9016a) (w 0xac602a84330266 0x1cc42c584a503a9 0x9f415a825f0ac6 0x4cc02a82b1001a)) (q (w 0x121c25381d48577 0xaec15482610622 0x154158800d04ea 0x9fc004831c8563) (w 0x9f418c800c8577 0x98415482ba861f 0x1ccc18d800c8577 0xc3c15d825b04ea))))))) (q (q (q (q (q (q (w 0x154158848d0dfa 0x32158c1330866 0xc4e3c5831b0566 0x321a3c00b03a9) (w 0x13a41a382b50f8e 0x121c246873103d6 0x97413882750626 0xac434884370266)) (q (w 0x2d4221827e83d7 0x109a1a3c0090172 0x56c396814b0d2a 0x128c1a3800d04fa) (w 0xacc1888487094e 0x98437e84370266 0x56e158869103d6 0x138427183b106b9))) (q (q (w 0xce427d851d0b8a 0x1d6c2438609091e 0x124029827f061a 0x17f415a83d7000e) (w 0x7ac13085d702b6 0xac421b8691087a 0x56e30381330bf2 0xc3424384a70efd)) (q (w 0x113c36341eb8dfa 0x1c13f81eb04c2 0x56c21a81330bf2 0x180a0f5c15b0a7a) (w 0x2642ec82e908ea 0x9fc0b6878e84ff 0x10ec2fc86b9008e 0x4cc147828d02b6)))) (q (q (q (w 0x56c29e81eb0f06 0x10ec0cd85d482b7 0xa2c13a8313086a 0x128424f813304b6) (w 0x105c35d41eb82b6 0xaec3968691086a 0x4cc18781eb04c2 0x7ae0ad84a1093e)) (q (w 0x1afa13ac78902b5 0x98413a82c70e7a 0x9d60ad849f0266 0x10542ea814b0f1d) (w 0x12840f582750516 0x2f40ea41eb82b6 0x56c0f582aa817b 0x2c25081d483d7))) (q (q (w 0x56c155815b03d6 0x5b40b8827e84eb 0x17e40cd804702a2 0x9841388312808f) (w 0x1c099843b0d22 0x9d437e848d03d6 0x1ae409980468337 0x105c1fe8055086a)) (q (w 0x7ac0cd818b02a2 0x56c13a84890942 0x113c2088260808f 0x11c003847e8267) (w 0x6320c5c7ab02b7 0x11fa0cdc15b029e 0xcb418e81eb8012 0x9841548399008e))))) (q (q (q (q (w 0x1bf425c84150992 0x10d40ad80bd0912 0x100c0cd84d70316 0x75213ac04707f6) (w 0xe9c27941eb83d6 0x140432c857f071a 0x62c21a82990c06 0x152430382f5032e)) (q (w 0x9d4304849d0632 0x123418d85fd0912 0x5cc0cd815103d6 0x9fe02383fb0806) (w 0x3400d80990c71 0x180c213827f052a 0x9d4304849d08e6 0x6640f58489091a))) (q (q (w 0x62c0cd8151032a 0xfec201817302b6 0x16d424c415b808e 0x130c0d8851306da) (w 0x16e4235840d098e 0x7fc2a581190b56 0x7c07e85e3041e 0x1404201815308fe)) (q (w 0x12240e381e503d2 0x54414a81d9094a 0x181c30184270c92 0x135c346844d08aa) (w 0x100c0b9840508f2 0x10dc21e804707f6 0x11c0f5411982b6 0x109c12e84b90912)))) (q (q (q (w 0x11c1fd840302e6 0x4643488463029e 0xaaa0c5c15b086e 0xfec20a8261093e) (w 0x62c0ad8691008e 0x83c06782da8317 0x5407e85e306c2 0x17ec201847f003e)) (q (w 0x7940f48487061a 0x1d9c37e84a709f6 0x1a54099860702a2 0x464304818b081e) (w 0x11c1fd840302e6 0x181a00fc15b086e 0x11e1ac836109aa 0x3f61b083630bd5))) (q (q (w 0x178a08cc3710bcd 0x46430b413386e2 0xa34140411981fa 0xb9c2fc415b869e) (w 0x62e11e877682e7 0x6660df81bb02a1 0x11820cdc01f0c09 0xae416e41e584b6)) (q (w 0x106c23a41eb84b6 0x9fe147803284eb 0x402140c04900d5 0x123c0fc42ab818a) (w 0xad625782608563 0x1f02024c0490fed 0x13f436e42bb89f6 0xba61ea87e085b7)))))) (q (q (q (q (q (w 0x172a187c5010c85 0xf64134431389f6 0xce612d85c084d3 0x20604080070105) (w 0x1c1a041c3d10ea9 0x12e4244434787ae 0xe9c1d0435d8dfa 0xdb61f283f286cb)) (q (w 0x8e01183f902bd 0x57e30a82e70bc1 0x109a1e8c26707e9 0x18e21eac3fd0f06) (w 0x68c21a43d9828a 0x1b2c20141a3886e 0xfe6156872687eb 0x16f2196c32d06a5))) (q (q (w 0xfee1a983570516 0x109e254833109a5 0x1762219c45d08e5 0xbd41b24435836a) (w 0x13ec2e382ba86cb 0xe3c30d84e48577 0x196428e857f0b8a 0x110e0df8472871f)) (q (w 0x180222ec2670bf1 0x135200fc605003e 0x86420b84d1096e 0x8060e8820088c3) (w 0x98224cc1bf04e9 0x982253c4a90d12 0x13bc2788459084e 0x109e23a8419094e)))) (q (q (q (w 0x109c277846d09a1 0x12be207878e894f 0x129c25bc4ab02a1 0x109e21381bb0932) (w 0x109c11d823f02a1 0x134427584768933 0x12640df84270836 0x126624e84d0884f)) (q (w 0x84c10c845b02a1 0x6ec23944a7884e 0x109c26584ee898f 0x129c0ba823f0376) (w 0x4bc0228068884f 0x4242f644a7826a 0x10f414c842e8993 0x13ae2cc84f88997))) (q (q (w 0x94a277c3150a75 0x73c102453b840e 0x152e19984b08a93 0x4bc09580630795) (w 0x158e17f85948aab 0x18722b8c48f0f25 0x15e60d5866102b2 0xe422c3c43f0ed9)) (q (w 0xecc2b045198a32 0xedc1d985648b17 0x162e1db858a8b2b 0x166610682090a25) (w 0x1ca203ec07d0b99 0xab440045ab80da 0x171e3f684f88b83 0x1cf22e5c2a50871))))) (q (q (q (q (w 0x128436245d5887a 0x179e20884748bc3 0x11d22f5c1110db5 0xebc3fc4615852a) (w 0xc96192849a8c2f 0x13c224dc41908e9 0x8c4286461b893a 0x18e60c0843a8c3b)) (q (w 0x190e106815503fd 0x1bca322c3eb07e5 0x60c0c3815702aa 0x19be0c4866e8c93) (w 0x163c00883eb07ed 0x143429983e687ef 0x120419284848d2b 0x144c29985b507ce))) (q (q (w 0x128c27843258a1a 0x1a8e0c482228b6b 0x126430d82910ec1 0x5e433344998a72) (w 0x169e2d3844a8a73 0x1b42333c6d50ec5 0x16ac21746b98536 0x1aee13386aa8b57)) (q (w 0xca0e0c1c104e9 0xeb43a546c5852a 0x1b4606785e28d97 0x12ae255821509a5) (w 0x15d2229c4530b95 0x1dcc304457582b2 0xee41da85648b97 0xee60e38720876b)))) (q (q (q (w 0x1b5630581090bdd 0x138427282c30b49 0x15f415e83908b4b 0x27a15ec3ab0e32) (w 0x2408d43ab81de 0x14cc32246db800e 0x1b7606280fa8c8b 0x1c82383c2e30b29)) (q (w 0x1284269472983a2 0xf460ac83d08e57 0x12120b0c16102fd 0x143a0bfc1d105fe) (w 0x542396c10b021a 0x117a0bcc179032a 0x180a22fc14f0476 0x6243104435886a))) (q (q (w 0x18be31785d88e73 0x17b21ecc3d90c05 0x5423a5c5e30272 0x4f42f147558372) (w 0x4e42f7413d8bb2 0x4e42fa45e58bca 0x94a09cc2e50bd2 0x68a2f4c1450372)) (q (w 0xb1402b45ef889a 0x17a611e85e88ec7 0x1c4c32382c708e5 0x1ec16f47138386) (w 0xe7e089839e8ecf 0x189431383130c45 0x189611f87b08c47 0x115611f84550966))))))))) (q (q (q (q (q (q (q (q (w 0xcb6366832d0969 0x12ce23982c70e39 0x12d6010834b0df1 0x50c313c18b04a5) (w 0x1be60d782528d9b 0x185a3aac1bd0ea9 0x53c22a4617879e 0x11860a6846088ab)) (q (w 0x1b2a374c5010dd1 0xf5c3a746cb89fe 0xf3e1e786ca87af 0xad2338c1090ce1) (w 0xad633c84f109da 0x177222ec45d0bfd 0x13b60c48739036a 0x161c20686630dad))) (q (q (w 0xb742ed440d887e 0x8943a287f88b0f 0x1cc22eec54f0af6 0x198430046638bae) (w 0x1b5e26485fc8d97 0x1f2237cc2070df1 0x44c3dc474580f6 0x13d621e84f48e9f)) (q (w 0x1dce05f814101ed 0x122a3bbc02b02a1 0x504095477f861a 0x3ec35880f68f13) (w 0x15602a862a8d63 0xb6412d82c70dc5 0x2ec246462b8e3a 0xf5c2fc471d8172)))) (q (q (q (w 0x175c1e5478b8c02 0xca419086e48f27 0x128c3bf43298012 0x9ac32582d88dcb) (w 0x9dc1cc85528c97 0x1dfe36885fa8733 0xa5c349801502b9 0x36a00ac4110802)) (q (w 0xc4415b42978f5a 0x1b5411342b784be 0x1b5621f842e8d27 0x103c1fe816d04e9) (w 0x1134399416d895e 0x7400c835484eb 0x17e41a38600803b 0xb5c31b43478bfa))) (q (q (w 0xb5c1dc838e8e67 0x1d1c1c643b98212 0x15ec2a7829b0d46 0x1284267454f85ae) (w 0x146614d8518899f 0xb5c0ac853f0359 0x1d6416587928af7 0x106c22881508e8f)) (q (w 0x198a228c47508e6 0x198e1d3834705ea 0x6ec0cc86e70e55 0x198c2eb83cb0b6e) (w 0x1142331c74709fe 0x70c2db472b8426 0x1e4e21e87648e8f 0x175c1e5874702bd))))) (q (q (q (q (w 0x8d41dc415f8cc6 0x175e18c81d48773 0xb5c31087390a31 0x188605a86648a33) (w 0x175a2efc5df0c05 0x134c24384890426 0x57e0af86be8baf 0x17e436387470e15)) (q (w 0x57e0af83310796 0x1472139c2730cb9 0x2d424643cb85ae 0x1e2a246c353072a) (w 0xb5c26487190afa 0x2fc06b80f88a3b 0xb2c3ad83cc8cbb 0x14742fe46638eb2))) (q (q (w 0xd1a28ec3a70d0e 0xe9c24682f50d0e 0x1b1e12787d0868f 0xd1a39cc44d0eb1) (w 0x1afa3a3c15f0cc6 0xd1c3a383c904ea 0x1324112434782be 0xd1c24e85d6844b)) (q (w 0x13243c5434782be 0x18dc3b7813c8baf 0xe0c1488359074e 0xd1c34382d70662) (w 0x14740af83c90c62 0x57a1c1c6bf068e 0x1afa28ec3830cc6 0xe0c28e83c90dee)))) (q (q (q (w 0x1a4a1c1c34702be 0x16242c1851b0a9e 0x17941f1851d8312 0x17722a7c2d70c1a) (w 0x160c28e85f30212 0x4e41f1451d85ae 0x146209cc2d70a9e 0x141430785f50212)) (q (w 0xe9c213851d0272 0x1644115837b06b2 0xe0c0af849d0662 0x109c30c4139868e) (w 0x57c1c181390c16 0xe0c1bb815f0ec2 0xb2c3a94139868e 0xd1c09c8331079a))) (q (q (w 0xd1c1c183770ec2 0xb5c29f413982be 0xd1e0ac861e82bf 0x1c121bbc2d70ba1) (w 0x1d0c300438385ae 0x14762fb86128a33 0xf8a19fc2d7067d 0xb5c1c843e385ae)) (q (w 0xe3616b838c8723 0xd121a1c2d70685 0xb5c1a0434585ae 0xe4e16b83928683) (w 0xc4a16ac2d705a9 0xb5c2ae431385ae 0x153e16b87228a7f 0x13e2262c2d70989)))))) (q (q (q (q (q (w 0xb5c38c44f985ae 0x160e16b86588abb 0x8a22c4c2d70ba5 0xb5c184422985ae) (w 0x11ee16b847a8613 0xc3a2c8c2d70ff1 0xb5c2e4430f85ae 0xaee16b82ba8b93)) (q (w 0xe3a2e8c2d70e41 0xb5c337438f85ae 0x13ae16b84ea8ba7 0xaf22bac2d70ae9) (w 0xb5c2e342bd85ae 0x177616b87288b8f 0x188a2f2c2d70d41 0xb5c32045f385ae))) (q (q (w 0xb5e16b871a8beb 0x1c52109c2130959 0x53420d82190fea 0x15dc1a144ad884e) (w 0x182e14c838c8bef 0x135426984190f5d 0x18360b281a68833 0x67e39e819f0e1d)) (q (w 0xd0a1d5c3ab0255 0x27a307c2d904c6 0xd2078c12d01e2 0x62411440358526) (w 0x18661b883e28c27 0xe0a30fc28b0e01 0x5d4303462385fe 0x18de0e8820482eb)))) (q (q (q (w 0x1c9a243c49d090d 0xec41dc4641858a 0xd162bb83448763 0x16221dcc4830ab9) (w 0xeb41f144838dde 0x49e093809e8cb3 0x1c7a331c59f0b11 0x13f621f84fd0796)) (q (w 0x6001800101a9 0xb7416f82a31015 0x3561d783908007 0xffe1ff87dd05bd) (w 0xc72241c29b0905 0xc7619583970176 0xe5e0d584ed0359 0xd7e1ad835f0ac9))) (q (q (w 0x160a06ac10901a9 0x17de13384ed8bee 0xcfa2e4c4910b91 0xbc433f43018602) (w 0xa2c3e2466f85da 0xe8233fc2dd05be 0x10c208ac39d022a 0x744114439d8cc6)) (q (w 0xe4e17a83928453 0x1af42f781950fa1 0x10e021806a8cc7 0x1bb2349c09d013e) (w 0x14e43e846a18282 0x9ce12d82728a73 0x3dc07d82930b79 0x16f60a3809e8527))))) (q (q (q (q (w 0xd02282c5050c05 0xddc2a3873306ca 0x18242ef846a86cb 0xb2414046bd8c06) (w 0x1bb627f86088503 0xd8c377c0cf0685 0x6e00d807e8def 0x122a380c36107c5)) (q (w 0x94a251c4a30622 0x1c160a381bd042e 0x1c9232cc4ff0cb1 0x13fc16b47198e9a) (w 0x116622c84f285af 0x172227fc5010bc9 0x8440a844fb89f6 0xb1c15c4501842e))) (q (q (w 0xb1e119839a8573 0x1a2a1cdc23b0fd1 0x181c30185ff08ba 0x188424545c98bf6) (w 0x1a1c30c86068bcb 0x11cc0bc846e8c33 0x181a0bcc691089e 0x178c2fe86090ffa)) (q (w 0x45c022813488df 0x83c26241178236 0x46e025811a8c43 0x9d238dc4c90b8d) (w 0xccc25c417982f2 0xcce06b877284eb 0x4ba25cc6310cb9 0x99c19f4117822e)))) (q (q (q (w 0x1c7e157874e8cbb 0x26c04c81410e19 0x1c361be879c8133 0xcfa390c3310fe1) (w 0x1c1c1f1433f88ba 0x1d8422c82608e0f 0x101421e85ba8e47 0x3e22ddc47508e6)) (q (w 0x2720f7c0ff03de 0xbc34940438086 0x1274381402f837a 0x171e0c485c6893b) (w 0x154436786c30ac5 0x13c1cc45518b5e 0x1642027c64705be 0xe6617f82e90ae6))) (q (q (w 0x15ea1e9c00907a5 0x15222b9c18700ea 0x5941f9454981a2 0x126c130416b82d6) (w 0x16461e385b48937 0x9822dac1890cad 0xb5230fc7a90c3e 0xf8432e42d58ada)) (q (w 0x17d419e82028cbb 0xfcc1f5858f0b32 0x13e42a685890c7e 0x5f60be86c4867b) (w 0xafc0c983f1053d 0x6600c86a48327 0x15a14fc2cb08ed 0x193c153805b00aa))))))) (q (q (q (q (q (q (w 0x5ec1ea405580f6 0x1de43e2405b87fa 0x4e413b82d9009e 0xd4c2f284d282f7) (w 0x542153c30d093e 0x1c40d6430d847a 0x504078407182ae 0x99c1b0834281e3)) (q (w 0xd0e10782028283 0x12021b3c3670ddd 0xbf424243f189b6 0x168c2838535039a) (w 0x119c22585a70b42 0xec008819102d2 0xdb40d684eb050e 0x162431f84f90a82))) (q (q (w 0xe7415f855d0b5e 0x8d415d401187ca 0x13e13b804e82d3 0x20120d6c5150401) (w 0x18120e6c2df00c6 0xf6c30242878d1a 0x8a43a483b88577 0xf8418942bf83a2)) (q (w 0x1bb4213868685fb 0x9b41ff847486db 0xa3431543db8822 0x175c2fe428d884a) (w 0xbd423e86b487c3 0xdb61b6850487fb 0x117a1ffc6810c09 0x1a9c1e84411894a)))) (q (q (q (w 0x117e1d385508897 0x68a233c44f0ea5 0x84c0f8447d829e 0x18120f8c4270bc2) (w 0x1dec09e42138cd6 0xf4c3024485826e 0x67c267815087a7 0xdb40d68376833f)) (q (w 0xabc065839e835b 0xbdc22087a2873f 0xe741c6842f05fe 0x16242cf85830afe) (w 0x1b04399444186da 0xdc61b683710c42 0x1812099c1330c0d 0x74c3024315862a))) (q (q (w 0x1286250860483a7 0x1812244c4890c09 0x11e4258448b8916 0xc8623c8320894b) (w 0x13021f1c36d07c5 0xdb426144b186da 0xc4618886048983 0x181218fc479063d)) (q (w 0xc64302431b8636 0x130e1b684e08633 0x11aa267c36d09cd 0xdb4271446b86da) (w 0x13861b684e489b7 0x18120ebc47903ad 0xdb4399449f893e 0x1396398860489c7))))) (q (q (q (q (w 0x153a273c36d0a7d 0x11e43b4450586da 0xf2e1b683ca8a7f 0x13e2262c36d0989) (w 0xdb41bb44f986da 0x153e1b6855c86ef 0x16222a8c36d0b05 0x1bf4302455d86da)) (q (w 0x11ee1b6847a8b07 0x18122c4c4790ed5 0x11e43c345998c52 0x16863f186048b3f) (w 0x1812223c479088d 0x170c302442b8856 0xd761ae86048b47 0x11822d3c6110c09))) (q (q (w 0xe54302446188f2 0x170e1b685d0872b 0xe3e1b6838f0c09 0x174a277c4ef0c09) (w 0x186c30245d186da 0x126624c86048ba7 0x15d2275c36d09d5 0xdb42d2457586da)) (q (w 0xaf61b682bc8b4b 0x17ca2ebc36d0bb9 0x11e419645dd88f2 0x115623c8454865b) (w 0x19c215ac4790569 0xdb42fa45e586da 0x17d61b687fe8be7 0xca2308c6e50c09)))) (q (q (q (w 0x1c74302432988f2 0x4e609c86048c37 0x18122bdc36d0af5 0xadc302448d891a) (w 0xe0e1b68382856f 0xec6302836d0761 0x12b228ec4790a39 0xdb431144ad88f2)) (q (w 0x121e24386048c47 0x57a2f0c5e10c09 0xdb4114415f86da 0x17de1b685f68453) (w 0x120a1cec36d0739 0xdb4380448386da 0xd961b683648c53 0x152a276c36d09d9))) (q (q (w 0xdb435e454b88f2 0x11e623c87d68c57 0x18121dcc36d0771 0xdb416344a38946) (w 0xe6e1cd8604858f 0x184a2ddc36d0b75 0xdb4310461386da 0x127624e86048c43)) (q (w 0x1c6a335c36d0e0d 0xdb42b9467186da 0x5ee0bd86048ae7 0x171a2c8c5910c09) (w 0xa9c30245c786da 0x1a0637d8604854f 0x4219ec36d0679 0xdb415f401186da)))))) (q (q (q (q (q (w 0xdb63f58604857f 0x1812208c4110c09 0x10f4267419f833e 0x130634b84c08c0b) (w 0x17fc300868f0ed9 0x1a360e886128d0f 0x5a2084c1090c45 0xf042cf41698776)) (q (w 0xdda347c25f0552 0xba617486938a8e 0xe7222dc45b098d 0x18fc2ae44c787d2) (w 0x21404e455d87e6 0x1dbc20e8295051a 0x70c3e887230bce 0x904213800b0012))) (q (q (w 0xa5610b8150851b 0x2cc31fc5010525 0x4f403480bf0256 0xf24120845b051a) (w 0x2c09b83c7078a 0x98401685bc80d3 0x70c34440b38386 0xd841cc848a851b)) (q (w 0x33439b80d70bf6 0xcd41de863f0bfa 0x1d2c05980c10656 0xa3403581750bda) (w 0x2c034862f08b6 0x261d381370012 0x94c080823b0eed 0x1a619883370a02)))) (q (q (q (w 0x984059802d0085 0xa340e1874b00d2 0x10e22d81370c5e 0x13e40ac854d0b39) (w 0x179c27485ff0912 0xf241e3826108e6 0x12140048665040e 0x10c120813d0386)) (q (w 0x7cc29f813880d3 0xa4c014828f01ba 0x66406282110556 0x94a035c2610386) (w 0x1e140b940b38a02 0x2cc0e1806b0bb2 0x984120806908b6 0xf141e38009026e))) (q (q (w 0x17fa004c0430792 0x10e0a981590f06 0x10c0ff86f909d5 0x74427c854d0312) (w 0xf241308241026e 0x17e2021c601078e 0x17ec220851903da 0xe9c0ac85ff02f6)) (q (w 0x1a630082850bfa 0xdc08681eb0f15 0x80c036800f0de6 0x6cc0d886af03fe) (w 0x13ac2a0854d0afe 0x6242fe84f90aa2 0x6bc12982070c02 0x1a4300818909d6))))) (q (q (q (q (w 0x18040c483a7026e 0x98430182410086 0x241e283c70792 0x10e1b084fe806f) (w 0x10c3bf821b0c0d 0xcf2034c2070406 0x13ac203868b0306 0x94c24c81af0c0e)) (q (w 0x90409b85fb00d2 0x164c27c854d02b2 0x16cc2ba406986ee 0x1ae1208253035e) (w 0xfec16c82f50c15 0x1ac1038203019a 0x15fc034813904d6 0x56427c85510a9a))) (q (q (w 0xe9c09b819b0bfe 0x98430183c50bfa 0x1a621483c70792 0x178c19080b10525) (w 0x81c06680e10dbe 0x15340ac859d040a 0x744130813709f2 0x1f40b7815c80d7)) (q (w 0xb9409e84010bf2 0x4dc29f83790522 0x98403585ff04e2 0x1c409f406b8c06) (w 0x10ec297872d0302 0x1c621483e70b1a 0x1c432e804d0bf1 0x5fc041838d0532)))) (q (q (q (w 0x1ac2fd862305fe 0x15042fe811d074e 0x15442bf857709f2 0xdc03483770b62) (w 0xf241e283c70012 0x15a423f40378482 0x22c330404d800e 0x1ae2a684f880d3)) (q (w 0xba038c0370e95 0x5442fe83bd0782 0x8ac11f823b044a 0x81410684f6805f) (w 0x12ac066860709ce 0x76427c854d01fe 0x1f430f867480fb 0x180433c83c1005a))) (q (q (w 0x17f408381050306 0x8942e182230ba2 0x2c627c851b0bda 0x17e4229861f0799) (w 0x812059c33105ca 0xd4c28780cd02ae 0x42417a83050bf6 0x13e42a681d10706)) (q (w 0x17ea084c229030e 0xbd418185ff0f02 0x33410280ab02b2 0x19e4016807d01fe) (w 0x190c0a481090bfa 0x61c05984ab0c0e 0x184c11486010302 0x2c4118811f0242)))))))) (q (q (q (q (q (q (q (w 0x17b41d381d90422 0x180c27c854d0aa2 0x1c4317800903a2 0x16c2ff407d826e) (w 0x86c2ce815302b2 0x5440dc8253040e 0x146c017870500fa 0x240e884f90a9a)) (q (w 0xbe3178071026e 0xaec30d80b509dd 0x83c189405b8856 0x9e01380f680e3) (w 0xee203ec2ff0771 0xbfc2eb862309ba 0x19ec2a740ab83a2 0xd02059c2db0163))) (q (q (w 0x17ec30383610d26 0x192c32682d8816b 0x4861a285508213 0x6605b801901b9) (w 0x2dc22b87670019 0x3640f98019069a 0x2dc14b8019069a 0x4b200cc0190692)) (q (w 0xbcc1a340b78286 0x17fc0ac863682df 0x3340b9c3770a2a 0x1c06e80190e76) (w 0x1c06e8019091a 0xd2c1ba81088033 0x1c06d80dd0032 0x12c02f80968033)))) (q (q (q (w 0x42631881430bb6 0x176c0f5c1bd0b79 0x4ac11c823d02a2 0x3b4318805f0212) (w 0x36c0a180dd01d2 0x176a074c019000e 0x36c00c80ed8056 0x12940fc4109800e)) (q (w 0x7b62cc81d7078a 0x7120f9c3210271 0x62c095805d00b2 0x50c07581090d9a) (w 0x1402084c00701b6 0x50c08481010dea 0x426074800701b6 0x71609c858902e5))) (q (q (w 0xacc026815f0af1 0x15c1628261038a 0x17a4040813100e6 0x94c0d7805d032a) (w 0x1d8c098404d8286 0x1c142ed405780be 0x3340268151032b 0x39c074801901ba)) (q (w 0x36c08480c7018a 0x642ed404d800e 0x62c09281eb038b 0x36c08480e5009a) (w 0x10d4365404d800e 0x1404076810081cb 0x50c11e818b0246 0x45c0d6813881db))))) (q (q (q (q (w 0x426066820701ce 0x256075824b0129 0x6bc1e585a90c55 0xb2c3ce8439080a) (w 0x7e419a8261094a 0x45c3b0813903ae 0x54404b80c5005a 0x71404a82530bd2)) (q (w 0x654022804b0286 0x14c089805101da 0x36c00c80e9009a 0x19a2026c00701ba) (w 0x5cc1ae40518836 0x90402886ff0826 0x85c0df81d504a6 0x1092029c143029a))) (q (q (w 0x12d41bd837908fe 0x256003817d0556 0x18c4390805f0269 0x31400380330556) (w 0xd3c0f681f2812f 0xde42538101051e 0x19a404b825b04ba 0x6ec0a880c5012a)) (q (w 0x62c0a186cd0386 0x4ac0898108812b 0x254073850100ba 0x6402680530316) (w 0x1c06e80db0286 0x6ec2194019819a 0x97c154859e809b 0x17609e846e80a7)))) (q (q (q (w 0x19c129821b0191 0x11f40cc8151047a 0x119c38a844f04be 0x256227825b0dc6) (w 0x134227875d02a1 0x136227847d012a 0x1cc27c85410d95 0x2ba04bc56b012b)) (q (w 0xfd416e82c9058a 0x8e4006801b012e 0x4643bf84ec812f 0x9f401085fb03de) (w 0x172010c263002e 0x193c1cf812b018a 0x97c12d83f5063e 0x17602f800b0472))) (q (q (w 0x604190811300ad 0x1cc00c81a906a6 0x1504005825f0102 0x25c02e856b09f2) (w 0x54411c80230042 0xb7c33b84f88043 0x8420181530f7e 0x9041e484f28043)) (q (w 0x1e3c0b6846d0042 0x70c0df81af009a 0xf2422c40218376 0x173404a40238482) (w 0x11430d801b001a 0x122202bc135025e 0x6bc02b81f703d2 0x70c0df804d02a2)))))) (q (q (q (q (q (w 0xb72010c0210376 0x15e403680730f96 0x15e3c784f90a82 0x5ec369831d0185) (w 0x109401083c3059a 0x97c12d84e500ae 0x1340e181bf035e 0x8601182390bc2)) (q (w 0x1744283822d0c39 0x1a340e88107020a 0xd0a011c15502ae 0x10042ff4057819e) (w 0x54c13183ef080a 0x83c02b83670be6 0x15dc27c854d0bc6 0x18bc31440578aa2))) (q (q (w 0x17ec07e805680bb 0x51c31d40578976 0x32c088812e8103 0xba42478794812b) (w 0xf4a04bc3b909ce 0x30e18c835704d6 0x141a067c6190bc5 0x1f206dc07700ea)) (q (w 0x18f203ec1dd03c6 0x123c24440dd8e72 0x37606e817881d3 0x3ae24780b109c1) (w 0xe0a076c22b0445 0x2c00c40fd874e 0x13c23c87108033 0x12e02585088213)))) (q (q (q (w 0x466036807b072d 0x1ec08c816f0bb1 0x1eec27c85410a12 0x15e40d785b68233) (w 0x98408c84f90a82 0x191c3dd87b304d6 0xabc284806d0746 0x1ec21a41198616)) (q (w 0xabc08c83a482df 0x161402e86068233 0x39202ec5fb0aa2 0xb2c02e873d02be) (w 0xb64136871f04c2 0x464284807b00da 0xe941d1832b074e 0xa0c23a405d855e))) (q (q (w 0x15e40d7816f05b2 0x1b400384f90a82 0x17415781190a12 0x32003c04b0f76) (w 0xe82025c0070b82 0x19fc09c405d862a 0x13fc31a868a80f7 0x33428b868a81cb)) (q (w 0x4662cc868104c6 0x12a0afc3930d69 0x9b400a404b87f2 0x1841218134802b) (w 0x99c16a855082f3 0xe9c27985ca82f7 0x6ee1b885e2832b 0x17cc202876f0d7d))))) (q (q (q (q (w 0x181c099820f027a 0x71618b85ea837f 0x13fc202876f0c05 0x1e9c2ff41dd8be6) (w 0x4f42f981dd080a 0x6fc3038133041e 0xd42d086d8837f 0x115c04f809b0026)) (q (w 0x78e1b982a6806b 0x17fc02784cd0b7d 0x16720f4c15302b2 0x6e401a81e900d6) (w 0x81c10c86e700c2 0x17fa01ac137027a 0x1ae0a981590aa6 0x7442ce80e10409))) (q (q (w 0x1ac27c854d01c3 0x19b42e5860480d7 0xa9422984390456 0x6bc3008253038a) (w 0x1b640c685750d5e 0x17a40e6805500da 0x15041e585c50bfe 0x107c130405589f2)) (q (w 0x134c26a8151093e 0x122a0e2c79b0bc2 0x1520e9c1d30942 0x5c42df85ff02b2) (w 0x5440de809f100e 0x73436c831903a6 0x17a403581c500c6 0x4dc09e874b006a)))) (q (q (q (w 0x121435f4035837e 0x1b9c3a580350316 0x5640704055837e 0x118427c85ff0a9a) (w 0x604348860080d7 0x13e42a0857b0d5e 0x123c27e417182b2 0x105c00f860309a2)) (q (w 0x1b40b885ff0e1e 0x4f403181370136 0x19b403581c50e96 0x6f4129822b0482) (w 0x4f43a586e700aa 0x4e202ac137037e 0x1ae0f180c900b6 0x5642ff87910025))) (q (q (w 0x13e4066854d01c2 0x17a4103806b035a 0x52c11e80610372 0x4f43a58055029e) (w 0x4e09b81bf006a 0xd60de821904a5 0x1aa2009c0130bc5 0x3202ac183030e)) (q (w 0x26e06c806b8032 0x3fc094812501e1 0xccc04d80f70246 0x6f4382802b042e) (w 0x272064c1370026 0x3c6129811701de 0x48e05f817902a1 0x164130826b0109))))))) (q (q (q (q (q (q (w 0x46c1aa813100c6 0x31c07980e7003a 0x844091811701e2 0x72042c24104a6) (w 0x184006813501e6 0x39e064818a803b 0x94c10880c902a1 0x3c6009813701ce)) (q (w 0x9cc3d280cb0039 0xeaa00ec00d004a 0x3c4030801d0226 0x4dc07382530026) (w 0x2541bc86f0803b 0x39c00e80d7017e 0xd4a00ec1370026 0x1e2404f80bb01ea))) (q (q (w 0x35c05f815100c2 0x155408d8098804b 0xcac130876100c6 0x45c1a983550d42) (w 0x18c407a842280c3 0x2141ae406180c2 0x3bc1a98321024e 0x86c03080c701e6)) (q (w 0x94c10880250cca 0x94c10880250136 0x7406481370026 0x173a00ec0c90316) (w 0x152c03d402581b2 0x4ac1e480b903f2 0xdec3188095015e 0x3ec01680910126)))) (q (q (q (w 0x18606280d70666 0x7e2031c64f0271 0x1d8403181d70a96 0x4d41bd83790226) (w 0x6402c80fb0256 0x3140128061001a 0x4dc00987550422 0x66064818b003a)) (q (w 0x7631880f500c9 0x13fc2fe83590231 0x7c2ff81590762 0xeec17e82350166) (w 0x394066820280b3 0x19e408a406182b2 0x1664340827101ae 0x3542fe4063862a))) (q (q (w 0x13c2fc80630a32 0x164c03085ff0336 0x13e41bb857f0a9a 0xcb2030c5ed0aa2) (w 0xbc27384f1019a 0x182400e806103a2 0x181c2f6820700b2 0x4dc0dc82530436)) (q (w 0x64009870502a2 0xec402d85fc803b 0x180c22d860902d2 0x86c2f68607003a) (w 0x1c140a881b904a6 0x7600c8013026e 0x10dc3004061848e 0x13ba031c1d10ba2))))) (q (q (q (q (w 0x122c3e780b901ae 0x17f42708315091e 0x8ac1e583b10b8a 0x18241dd806300cb) (w 0x4c11f81970342 0x642f6801d0456 0x1ee1bd849c80c7 0x40430880c10f9d)) (q (w 0x10840b04085815a 0xa0436c864701ae 0x1afc2de8457013a 0x1a24048c02b037a) (w 0xac03d80850c62 0x4dc0a881bd048a 0x184031801d0032 0x2440a8407b8026))) (q (q (w 0x1840318019026e 0x12a405640858026 0x17bc042837b0e06 0x1ec0e885d10c02) (w 0x18c0a8802b048a 0x64009813700c2 0x133a00ec01d0456 0x17c4239843d0162)) (q (w 0x13ea015c48b062a 0x10f42f686070776 0x182433e802b08e6 0x6411581f503ce) (w 0x8440e182530476 0xae00e81370026 0x181c1dd816900c9 0x19f430480130bda)))) (q (q (q (w 0x4dc129823b03ea 0x4c00e82110032 0x834177844480c3 0x133c270849300b2) (w 0x8d430383cb0b8a 0x3ac33e40598776 0x76411a83bb00b2 0x12aa02cc0130422)) (q (w 0xf542ff406386f6 0xbc279843d0dd2 0x1ba42ff40658c0e 0xdb4208843d0336) (w 0x7dc012407b8476 0xbc03284f102ba 0x181c1e585a900f6 0x164304823b00c6))) (q (q (w 0x4dc03081af0bda 0x4c00e8211029a 0x6600c802b0c06 0x7632186950901) (w 0x28424081d70561 0x14342c7850707ce 0x5540ab86490a26 0x6ac0c38183003e)) (q (w 0x15042d881a90cc2 0x15d42ff84f906ee 0x35c035402583b2 0x84407d87ad0057) (w 0x1a743584059818a 0x1b403980590b2e 0x94108814d018a 0x8e412981af018a)))))) (q (q (q (q (q (w 0x4c10880190c5e 0x9c0a84025826e 0x4a013c0d90a02 0xae00c862f0056) (w 0x85c07b817704a5 0x12e413f835080b3 0x2ec02c815100ce 0x11436d802b001a)) (q (w 0x4c09b812f026a 0x11601280190c5e 0x12416784770b0d 0x2e42eb848a80b3) (w 0x16409681030176 0x3ec1bd863104ea 0x62c03f821702ee 0xac120822b0016))) (q (q (w 0x11411e802702fa 0x4c01280190c5e 0x175c1c7400b826e 0x8ac33685fd0b96) (w 0x4b4081862f0482 0x140407d863100be 0xac005800d0f9e 0x18bc022823d004e)) (q (w 0x4dc00980250032 0x2c12380f68017 0x11411e80270056 0x643178013026e) (w 0x444006400b804a 0x1ee2022c62f0226 0xc402280b70092 0xac12386b101ee)))) (q (q (q (w 0x4c09b823d004e 0x2c01280190c5e 0x5c34f82608063 0x19c31880f90052) (w 0x4d402280d9004e 0x4dc0058031025e 0x9400c862f0026 0xde406c86e08017)) (q (w 0xc614783548053 0xde4014802b01f2 0x18bc00981370196 0xc2022c00b0032) (w 0x5bc2bc403186f2 0x1b4316807f0872 0x15042ed82dd0c8e 0x1f14165829f09f2))) (q (q (w 0x85c0bb80fb0526 0x4dc0be80310066 0xac00580190026 0xde43e287da8063) (w 0x3e431882cd0256 0x3dc123862f0016 0x4c00c802b0062 0xb9428e4033826e)) (q (w 0xcc09c84c50bba 0xd64103804508ee 0x181c16583790ec2 0x2c07c86310436) (w 0xac01880f70c5e 0xce0098019026e 0x85c01984730ea1 0x18c416580f70436))))) (q (q (q (q (w 0xac09b803101f2 0x3dc125800b0026 0x4c09b802b0062 0x67436d812a8057) (w 0x94013823d008a 0xac00c862f026e 0x18c41aa40318026 0xce06c82790c82)) (q (w 0x4c015800b0bb6 0x4e424885bb0032 0x81c10d86070066 0x1d84304803104a6) (w 0xac0138029047a 0x4dc00583a7008a 0x9400c862f0026 0xf2c2dc84c08017))) (q (q (w 0xd72013c0250332 0x4c00580bf03aa 0x12ec01280190c5e 0x9c005c49109ae) (w 0x10f423884b0804f 0x2c27084db07ba 0x8ac1e585b90b8a 0x664013820704a6)) (q (w 0x94a005c137004a 0x4dc120845b052a 0x94a013c1990c5e 0x181c10d8051061a) (w 0x66401386090016 0x18bc0098025026e 0x2e00c863b0032 0x13a009c6970be5)))) (q (q (w 0x71c2e8401986b2 0x9e36b85d6804b 0x1802014c0db0a19 0x63c267402b8d1a) (w 0x1584235814907be 0xbbc24982eb092a 0x16e410682090962 0xf2c2f9867b0b52)) (q (w 0xd7a018c3610a9e 0x83c00940338a22 0xf401f839c8027 0x1160b3860c807b) (w 0x814024c1c707f9 0x28c1590d76 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1252047977019793419),(1,1040451924674601102),(2,218254266155014),(3,14698537099),(4,139104395960353),(5,1761313),(8,307043890381960378622180409382),(9,1085464275340427289),(10,1085494518286508233),(12,127008023109721),(13,127003257856138),(14,61483082651646043738691925549800374316),(15,15503081578),(16,596752388493792801547799994482),(17,63229099565085),(18,12013363260),(19,119857237352508),(20,2914819775018672734223),(21,15704416282),(23,1139532212229529633),(24,4612231016111686737953),(25,3283912300070531317766),(26,1121499672650973329),(27,139103053258785),(30,58830448975883),(33,544997684231725112),(34,166030081343529),(35,127555697582167),(36,6644457523),(37,129207382008015),(38,8892389108201450373277),(39,127008090284239),(40,108210298300753607003856918),(41,8670960626972396986483),(42,234210822807764998),(43,14362542201),(45,14698602610),(46,990912328974418034),(52,1360145914559471633),(56,563016481593032729),(61,911200342327382881062299246640),(62,517963990765641781),(64,16107446425),(65,188022327492633),(75,75259875432023019672190998),(85,563013181447528474),(90,136353803812886),(94,14161445043),(97,8486470658337264525426),(101,121510733349021),(103,1585403418477559840),(106,190221619118109),(110,1139543212648251598),(112,1396179108953858073),(116,11946336370),(118,172636009545770),(126,121502142447642),(132,69823509831548701609443443),(144,47834259308566),(153,16644243545),(158,10201727009),(160,12618117938602933084182),(164,222104838832168),(173,8597218685024632193230),(175,12765948602418951962650),(180,68727597850653),(181,1612345298024603689),(182,16712081639),(185,15435980822),(186,139104395559032),(189,463918595677175822),(191,1666395090623094871),(197,12684951709),(201,269898132273184108093777444874),(202,129757003350109),(204,16174710961),(205,15772475506),(207,9187564043225642893426),(209,15839617196),(214,7717978134),(221,1139514070019285024),(224,136905372278929),(238,653088473335136312),(241,136903627808882),(242,9298244509316563935374),(248,1121528812863586485),(256,170432020283414),(265,1139547609016713330),(276,7717863450),(300,186372858675272),(308,103375480398456633684475911),(321,1049465171377447046),(323,139104932946034),(346,626472622171535567917967384691),(347,8634067138824910782578),(348,1067481769178652810),(349,120410953105522),(350,6107537434),(351,990912322330320938),(355,1711436585663029293),(363,68725382578205),(365,14020088508102268911676),(384,6936809416135599331503817682403334),(387,34457559077345613054541842),(388,846853145309220565352855535686),(391,544999334170386520),(392,120410819158130),(393,563016481593032760),(397,120410684416114),(402,61479310120983581885907971940762877992),(404,8043748803866770071667),(407,132506654769324),(412,1035948325181448397),(415,12618608887587232473170),(430,1135043457620263026),(434,8080367507011749019670),(440,1139514067938181145),(443,420),(446,136903761952921),(448,136354006221005),(449,50583642456090),(456,1558296054712582170),(458,14094057586),(461,139102986346610),(462,58830449360938),(472,68727127891997),(474,224306613780509),(476,63779392602162),(485,413),(487,68727262109756),(488,1612345848116207695),(491,12765628834750780792858),(492,16107446429),(493,132506654990537),(496,12766200861180407545948),(497,193520221224992),(504,111830250518345513156714546),(507,1010267275124060900622499700743),(508,129207314800775),(511,139104932479090),(518,63145794622824019616750662465285308460),(520,1139542662825025650),(524,9187564034978970435768),(531,16980582641),(538,16107307057),(545,16175169705),(546,37783101318056363772248104),(547,76171182131343341909565555),(548,33853944816845430664527916),(549,13208954180916923195441),(552,1121528814138458288),(553,1139539912234213546),(554,1139547060938580083),(557,16980517037),(558,126457662332999),(559,126039851265291479042154522),(560,1135044010798555251),(565,1657386792527921200),(567,1135043460170186784),(573,114860719424487788796141597),(577,486447589735653418),(578,1085470876638576673),(579,139104932741234),(581,134154512908402),(587,36272091640008665385730100),(588,9335174000970690699378),(589,1121528812595151024),(591,136905641074802),(593,1139531116543623282),(595,544755279439118145865691332752),(598,136905372278899),(599,136905372786856),(600,1693419988130267224),(601,72846414689906435691167920),(603,1139547611365474472),(609,1711436585663037532),(610,66528238829624),(611,13060808273374600577066),(612,10469728283),(613,1630433370859986986),(615,1711436585126035516),(624,1711436585662906428),(625,6174736416),(627,3758506006),(634,1139544860908814445),(636,432),(641,206716307144729),(642,66526292361241),(643,213856219643910),(645,216055242899462),(646,213308745809960),(647,222652312666118),(648,224851335921670),(649,224853617901608),(653,3547451),(657,216057524879400),(658,3318039),(660,3318043),(663,3318049),(664,218256548134952),(665,3187043),(666,218258695880776),(667,3318091),(668,139104396075177),(669,103365905481785),(670,15772237962),(672,3547439),(675,3449175),(676,170430141087763),(678,3547447),(679,416),(680,428),(681,127008023109798),(683,1558314196654440474),(685,68725584363552),(686,57181517660198),(687,195168951697480),(688,222656742391880),(689,1666395641519759447),(690,224306009833544),(691,32039633624114613744893962),(693,127008023109766),(694,3514703),(695,1121530461929537689),(696,136901546647641),(697,6912860171),(698,6912606222),(699,3514711),(701,6912557070),(702,3416411),(703,3514715),(704,76171477306278366437540040),(705,14295646322),(706,3514721),(709,222659493994568),(712,1139527816330846322),(713,3449191),(714,224308761436232),(717,3416427),(718,170432020283430),(721,9335038901779036323954),(722,940872213068901052624216424520),(723,1139547610761625714),(725,13356375013869389955087),(726,139104060407989),(727,3416435),(728,3449203),(730,166033437286448),(735,1044962121573064870),(739,7181139994),(740,108208011521560239842902054),(741,16913219677),(744,7181140018),(745,1139547609687883890),(746,136905372786797),(747,7718010906),(751,131957099831405),(754,409875950105526301),(756,101166680875153),(759,139104396075180),(761,66527433523256),(762,1711436585126035485),(763,463919145969901590),(775,12618505302596779696150),(777,7181058074),(778,132504641470601),(779,190221619183645),(783,1058466323519627468),(784,66528238829593),(785,517964540790104090),(786,139104597401773),(787,828759099735015581),(788,1585333595462623264),(789,13577938677313427013680),(791,10470162465),(792,119311441690777),(793,118761685434451),(796,15772237867),(797,1966224),(801,170432422887465),(802,117581244339748101895807014),(808,1139531116543705242),(809,129206509478030),(810,172631714603050),(811,166033168400426),(812,1585335794418778144),(813,13892116495),(815,136905372827849),(816,166033436835854),(817,16980517099),(819,9335137998565105172637),(821,15054128499941211496480),(822,12684861564),(823,26038927377),(824,85768014364714),(825,1139531116141191322),(826,1687665),(833,127008023109774),(834,118211393167502),(835,1630431723404550252),(836,139104395829424),(837,13208413754460270542886),(838,7718395930),(839,9335110967620351402099),(844,1414199009651957786),(845,16174678125),(849,172630506700850),(852,1918659564040838266886),(853,196819494387782),(854,138555109056627),(855,166033436753934),(857,13651153631026661179442),(858,14094319730),(859,129207314800782),(860,1630362445917413455),(861,1612345298024849487),(863,1966286),(865,139102985822269),(867,139104396075169),(868,213862662881379),(872,10201260055),(874,13356005721448724906026),(875,14631010331),(876,113809252556943),(878,65288783476248604570755222),(885,136903694680169),(888,7969898747490334834833),(889,229707772936142854),(891,188022327394329),(898,103365435662481),(900,68725584314442),(901,1179727),(902,136904768585881),(905,72846414748459278966317201),(906,136905372663977),(907,224306009858124),(908,1035945575932559499),(912,1085495068377948360),(917,1121528814138499248),(918,222657211752454),(919,1058472370632253645),(922,8671005662968670707912),(927,195164521971718),(928,4206317070394803175430),(930,129206508986507),(933,10470228001),(936,1117024664621359272),(939,3911169165215450349574),(943,139104060407965),(946,16175169681),(950,199018853261410),(951,16175136913),(952,16174424169),(954,132506923524301),(958,139104396075153),(959,14362542103),(966,1135039612953878729),(967,15571148968),(969,16174424173),(971,132506923425997),(972,1121528814004502732),(973,136903762043084),(974,136904768684185),(975,1139539913106366621),(986,15772377295),(990,127007486197961),(991,11275657359),(1007,16175128745),(1010,1396163716999069721),(1011,136904768684193),(1025,127558852419727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2249531,get4 s2249531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2249531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16635c843d0ccd 0xecc17182590611 0xddc27185470582 0x1862ad860880bf) (w 0x16342b0872d0579 0x153c2d7817f07ce 0x19610a86dc80c7 0x32a018c4070061)) (q (w 0x1cfc1f540678f1a 0x6600c85fa80d7 0xd641b0804f0bf5 0xf2c2e285a480e7) (w 0x95412b83b70922 0x15941b4866a810b 0xb1a048c2e105c6 0x884102409381d2))) (q (q (w 0x2661a985fa812b 0x169204dc6310c65 0xeb42ad836906de 0x10b204fc3cb0b8a) (w 0x14d2056c1850322 0xa242d240af8752 0x1a1413040b187c6 0x2de38a819e8167)) (q (w 0x56a05dc4a904c1 0x15ba060c4d50832 0x1d041ce40c9893e 0x12cc16c40cb8312) (w 0xdfc390805281af 0xba029c79d06fa 0x1540d4402f878a 0x94a02ac4f90a82)))) (q (q (q (w 0x3660d781a501da 0x2b2065c2990195 0xf143af40ad87d2 0x36c26583a281b7) (w 0x6c437940db878a 0x14ec10140e58366 0x39e2da8159035e 0x2560ac80950af5)) (q (w 0xc600580310bf5 0x3ae0e5822f0ba1 0x133a076c5110e2d 0x90433685cb08d2) (w 0x87c0ff820704a6 0x15d42bd81af0442 0xf2c2e284f90a9a 0x3be2ff81590dae))) (q (q (w 0x3c603c850b0a3d 0x172c267400f801e 0x11cc3be843d0c12 0x3bc0d7821f0c06) (w 0x43400785750af6 0xb4405185ff0bfa 0x3be04383cb0b8a 0x6c4072851307ed)) (q (w 0x7441108657008a 0x564101820503b6 0x17f4301810d012a 0x13e42a685410bfe) (w 0x812022c3770b26 0x172c0ac84cf043a 0x11cc3be843d0c12 0x153402285ff0386))))) (q (q (q (q (w 0x10a41e585c509f2 0x5fa022c7b501de 0x15aa04ac0d30eae 0x33404a85fb0652) (w 0x78402a40ef87da 0x14841f380790902 0x36428880050b1e 0x814103816502ae)) (q (w 0x42c08680ef0402 0x7c0e887b50bfa 0x1534214804507da 0xddc2d884f90a36) (w 0x3a022c2d1010e 0x178a02ac0390146 0x20c04e8261005a 0xb742fd82f50546))) (q (q (w 0x74415d85830d6a 0x1b402a8205038e 0x5642da857b035e 0x180416880870312) (w 0x3a41e7402d8bfe 0x71c10e81d10cda 0x15ec02a820501ce 0x17f436b818902b2)) (q (w 0x15442bb85ff005a 0x21c27c854d0a82 0x3a6022860105a2 0x143c0db803f0da9) (w 0x195429181490a86 0x41c01180ca81e7 0x194413085ed0f7a 0x3cc304867301b6)))) (q (q (q (w 0x7f4351822b031e 0x1984357816302ae 0x150416880a300aa 0x153c2cd84f90a36) (w 0x6241f68103010e 0x139c10380d88147 0x3ca065c4f90a36 0x71c05381d10126)) (q (w 0x1abc0b181570196 0x13e428d85410cc2 0x153c2cd83cb0b8a 0x147c03c40a78312) (w 0x8cc0aa81570a46 0x19542a686a3040a 0xe8203cc51b0312 0xefc03c81d10622))) (q (q (w 0x29c03680390006 0x166c27c80db0c12 0x21c08181890a9e 0x163c05640a785a2) (w 0x32c01185110de6 0x1984357816302ae 0x153c2cd84f90a82 0x8ac328860881b3)) (q (w 0x1e628d86a300f2 0xc441d083350915 0xc03c81c703a2 0x41c08280d900da) (w 0x13e405180a70bda 0x40c30082d1010e 0x154c2fd407987da 0x11a43b6407d80fa)))))) (q (q (q (q (q (w 0x6dc0a4807d07d2 0x1a8c2c68545031e 0x54c0ab81fd0e5a 0x15433086af02c6) (w 0x13e428d854105a2 0xfb4300854f0b36 0x7442c680ac80ab 0x55c065872d0de6)) (q (w 0x150433086af02c6 0x4342a7859b09f2 0xb0c144849680fb 0xf3c26784bf064e) (w 0x90433685cb0cb2 0x7440e4820704a6 0x81410181af043a 0x1f40788157034e))) (q (q (w 0x42c086818900aa 0xfb403c85fd0dae 0x1614022860101d2 0x13e42a685410aa2) (w 0xb4404383cb0b8a 0xe4417780ae808b 0x10ec11b82990ab2 0x6040c181df0c06)) (q (w 0x175c114859d0cc6 0x15626b85ff02b2 0x9bc37880bf0019 0xb7c130877f0516) (w 0x1d1406686530166 0x39406985fa80fb 0x81c13081ff0186 0x6040c3825308a6)))) (q (q (q (w 0x1b642ba857b035e 0x1df4301807d00da 0x47412080550b22 0x13e42a685510afe) (w 0x15606685ff02b2 0x138c1ac833b0131 0x17b430b83af05ea 0xaf42a8857f00aa)) (q (w 0x61c1144055819a 0xc8c0528567060e 0x19641c182890676 0x15430485cb0aae) (w 0x15442c2857f05a2 0x1ed42fe82bd0852 0x1ec0a84055808a 0x70c0de86070c06))) (q (q (w 0x17a41298499035e 0x1a2c301407b8482 0x84c3be82630c0e 0x185c14c82f505b2) (w 0x15fc03d85ed01aa 0x164c1e585a90aa2 0x61c2bd407b86ee 0xc8c16e856700da)) (q (w 0x19641c182890532 0x1ec30485cb0aae 0x80c0e381d1040e 0x17fc0ac8055040a) (w 0x15442c2857f05a2 0xaf421484f90a9a 0x15602287b50bfa 0x28406881090bf5))))) (q (q (q (q (w 0x8da03dc0cd01de 0xc9400e84bf0bca 0x77c298855903a2 0x143c15083050e12) (w 0x5940ef81490a6e 0x1ec102820102ae 0x7441148183030e 0x1541f6801f0bae)) (q (w 0x16c427c854d05a2 0x17f415e842906ee 0x77200fc0450f6a 0x94c10d860706c2) (w 0x6bc0fd85fb0efe 0x17fc2da80e700b6 0x15627c854d0a82 0xc36c831b0d69))) (q (q (w 0x177a03dc1c70946 0xa03ec60902da 0x1ad42c1831b0db2 0x171c0e3822b00aa) (w 0x1804022868d0c26 0xa740af4003803e 0x17fc073857b001e 0x73c0e381890d1a)) (q (w 0x10f40ca40998c26 0xa741c880a1885e 0x17f40fe86af001e 0x282053c1cf0312) (w 0x17ec05a8629070e 0x16fa050c6070bfa 0x1c4c34187510f7e 0x178c38280a1009e)))) (q (q (q (w 0x286300860706e2 0x84c2e982f501f9 0x166c2a885850142 0x1aba050c5fd0a9e) (w 0x1594036851302aa 0xa64144832305ba 0x155c32c82330706 0x29c05086090b96)) (q (w 0x71c0e4822b0132 0x1a340c486130b8e 0x15fc16885fd057a 0x15342a085510b0a) (w 0x21c2a7859b09f2 0x7c02280030c02 0x1adc1fc807e8007 0x18e4114401f800e))) (q (q (w 0x2340d34045855a 0x36c2f680230d5e 0x166c27c85410312 0x1fe08185d90a9e) (w 0x17fc34383e507e1 0x137c31480008133 0x1984357842f0196 0x14a4087806f007e)) (q (w 0x140c0a480a90a4a 0x181c35686430d66 0x15342a085510b0a 0xddc2d883cb0b72) (w 0x3ac0c4854f0b36 0x7443518233046a 0x630484f90a36 0x401fc16d0c75))))))) (q (q (q (q (q (q (w 0x1fc30486a30132 0x16c427c851b03a2 0xe142a7859b06ee 0x15ea000c6010bb2) (w 0x17fc037c5b5011a 0x2360c485d900ff 0x138c31d83590029 0x34c1ff80b4802b)) (q (w 0xbd418d85fb03aa 0xe8402e839b0a22 0x23400a83a7076a 0x36c2f68107020a) (w 0x19cc2d182850312 0x153c2cd84f90a82 0x150403f40158206 0x6202ec4f90312))) (q (q (w 0x15442c284e30c52 0x9843c6863a8033 0xe841d183110546 0xb72050c019074e) (w 0x2a621782990036 0x174050860700fa 0x40c00080150312 0x1764003854f0b36)) (q (w 0x6001801f0c02 0x560c4843d0151 0x13cc30383a70031 0x23411580150b4e) (w 0x166c27c85410b8e 0xb6200ac0070a9e 0x10bc006829904f6 0x6405084df0222)))) (q (q (q (w 0x624003854f0b36 0xfc303400d8c12 0x1a6402e85ed001a 0x1a3400a86090b8e) (w 0x176400f86010002 0x600184f90a36 0x1852006c6630c75 0x31c06282610332)) (q (w 0x38c2f180ff01f6 0x564066859d040e 0x561ac85ff02e6 0x25c1ad80d300c5) (w 0x13c30385fb05fe 0x13400a83ed0032 0x180c1ac82f10bda 0x172c179865908f6))) (q (q (w 0x15fc0e8800d0c12 0x146c2a685510b0a 0x17f41e585c509f2 0x10a400185d90002) (w 0x12f4322866e802b 0xddc2c9809f06d2 0x15442c2865905e6 0x7c40cc8450803f)) (q (w 0x1e5c00f8607007f 0x182432c863b06b2 0x66c2ff8159001a 0x15442c28429002a) (w 0xc2ec80010bfa 0x56400886aa801b 0x164c2ff868707ca 0x6242a7859b06ee))))) (q (q (q (q (w 0x10bc24784f48023 0xe9c1c4838b0772 0x181a00ac54f0b36 0x5400c863b084e) (w 0x8ac0c484d70022 0x13e428d81d10d46 0x180c0b68606802b 0x172c17980990032)) (q (w 0x1a3435180150c12 0x16c427c851b03a2 0x17f42a7859b06ee 0x1fa00ac6010bb2) (w 0xe6c197401f8312 0x181c00f8019074e 0x150431d842708b6 0x1ba00fc5d909f2))) (q (q (w 0x2dc303404d8312 0xd6402685ff0032 0x18242e586590c76 0x343008015003e) (w 0x15442c285fd0bb2 0x400184f90a82 0xe248809e8003 0x83c359809b0bc5)) (q (w 0x181c3cd80c0801b 0x19aa006c207001a 0x34c2028511008e 0x342fd854907a2) (w 0x180c3ba86630c12 0x16142fc85730cea 0xddc2d885930aa2 0x81c0e88205019a)))) (q (q (q (w 0x56427c854d0b3a 0x17a40a8400d8bfe 0x17642f184ad00ca 0xd6407186070bda) (w 0x156c001847b05ce 0x1afc23280dd0c12 0x334103800d0bfa 0x146c2e282050b3a)) (q (w 0xf2c0e8857f0a9a 0x17fc0ac855109f2 0xe21480010bf2 0x138a006c0010d7d) (w 0x16342c585610646 0x1ab4359848107ce 0xddc2d8860705c6 0x12ba00ac60905c2))) (q (q (w 0x34331801508c2 0xc1f685f903a2 0x42001c0010852 0x16c40e885d10132) (w 0x562a7859b06ee 0x8c408280290d5d 0x17443468023045a 0xa627c854103a2)) (q (w 0x62406d80590bf9 0x8ac2a7859b0206 0x144c04840478ba2 0x11c30480eb0466) (w 0x1a3432180290bda 0x15442c281d10ba2 0xa600a84f90a9a 0xa430384ad095d)))))) (q (q (q (q (q (w 0x180400685f9002a 0x482001c0010006 0x152403580d300a2 0x56413386bb0ae6) (w 0x164c27c854d0852 0x16c2fd400d86ee 0x17fc2fc800d0053 0xc9c2af40478336)) (q (w 0x10f41f984c307d6 0x70c3b78473080a 0x196414482e70bb2 0xb8433186090b96) (w 0xddc2c285c50b26 0x11c2fe85510796 0x66c2ff81590d7e 0x982023c5f90852))) (q (q (w 0x1a243b78151083a 0x176415b839b0386 0x17ec31482e7074e 0x109c22d860700b6) (w 0x13e2a885850bf2 0xb4c133858d098d 0xd84314805f0b16 0x1462a8858505c6)) (q (w 0x17c2a480770065 0x11740ac85730af6 0xb8427c854d0bfe 0x144303816d0bf2) (w 0x13c304805b0bf6 0xce0c485f9070a 0x10f417387650bb1 0x1afc01985fd0906)))) (q (q (q (w 0x17e402386010312 0x112000c0010006 0xe15683a30206 0xbbc02082fb0acd) (w 0x35430b8229057a 0x15442bf85ed0992 0x10a4168800107b2 0x17b2019c5fd0c06)) (q (w 0x1ed4019404187b2 0x8c05182048067 0x15340e881450bda 0xb7a011c68d09f2) (w 0x4413b80230036 0x1e00384d70c02 0xd8c1b281030055 0x178c00385fb0efe))) (q (q (w 0x1e00080330102 0x18ec0a286d70055 0x1e0008033000e 0x10400dc3bb0be9) (w 0x1c011c6090bbe 0xcc00083cb0b8a 0xae21f801a800f 0xafa003c0070d7d)) (q (w 0x7440c485d10d86 0x11610781dc8067 0x4cc2f185ff0c76 0x4040819b0c0e) (w 0x1c143804f800e 0xb5c2b884e080a3 0xf2c2e283bb046a 0x4304824d0082))))) (q (q (q (q (w 0x178a027c04f00a2 0x181c12483710102 0xac02040518002 0x8a015c6030c12) (w 0x402883cb0b8a 0x2f42434023809e 0x13c020c41107fe 0xaa003c0070046)) (q (w 0x1c00083cb0b8a 0x2003c04f0c02 0x6a011c0070d8e 0x70c0a285ed0d36) (w 0xf2c2e286090057 0x181c0998070809f 0x93406040518bc6 0x1caa02cc7750f6a))) (q (q (w 0x2c424784d304a2 0xd641b580590b96 0x1614304842908ca 0x16e1e585c50aa2) (w 0x17f41d380030bf1 0xe2ad84e305ce 0xc1b1805b0bf5 0x176430485e300a2)) (q (w 0x40038023009e 0x197c02c873480b7 0x10f401383590bf2 0x8d416b82e70c0e) (w 0x50c2f681690036 0xf2c2e2860900b6 0x1c011804f0bb2 0x12c2fc40598002)))) (q (q (q (w 0x11bc06782e7074e 0x17f2025c5510b0a 0x134c1b180610c3e 0x126c0f1849f0bf6) (w 0x93c12680470f2e 0x13c2ec85e30096 0x16400080070046 0x11240c18656808f)) (q (w 0x13842398327035e 0xb5c14482ed087a 0x17b400d83bb046a 0x11942ff80470286) (w 0x13e42a086090852 0x13c2ec83cb0b8a 0x11e00080070046 0xc20783590fcd))) (q (q (w 0x13c2ec860900a2 0x66c00080070046 0x17543034003808e 0x50c2f681690036) (w 0x1714023819b0006 0x401186090796 0x135c0084003800e 0x50c12081ba8023)) (q (w 0x1804008801e8047 0x4cc02240118006 0x5d400881470bc6 0x1c000845b084e) (w 0x1342ec40118bfe 0x17fc30084f90a82 0x44304802b0006 0x1c00083cb0b8a)))))))) (q (q (q (q (q (q (q (w 0x7e0a3870a8023 0xae00885f90002 0xb9c2f987710bb1 0xac2f18133041e) (w 0x1c22d842702ea 0xf82015c0110bf2 0xb5c1dd83630052 0xb9c2ec81450bda)) (q (w 0x182400f85e3002a 0x17e42a8857f0056 0xc00886010002 0x116c01181748023) (w 0xad200fc0070002 0x54411d839b07b6 0xe9c1d785fd0fbe 0x8e0ba84270032))) (q (q (w 0x51c2f181330025 0xa638580138386 0x4400080230bf2 0x1c22d8175084e) (w 0x1db200fc01f0bda 0x1441f4862109b2 0x19bc0a185330bc6 0x17641dd83b30bda)) (q (w 0x181c009801900e6 0x18241f686010002 0x442a7859b003e 0x440b680070006) (w 0xa43034003800e 0x400185f902da 0x188a000c0070022 0x9c1d8400388be)))) (q (q (q (w 0x1e2f682350bfa 0x17ea008c0150c01 0x1ed435f40138016 0x7e01886088033) (w 0x6bc2f6866d04a5 0x10f414c846b01aa 0x1d140c684370a7a 0x18940ac863b0b92)) (q (w 0x164c2be8207091e 0x153c021830f0b52 0x642fe83cb06ee 0x180c203801f09ae) (w 0xd842ff800b026e 0x7e00080130c0e 0x242d6853902a1 0x3b2011c45b089a))) (q (q (w 0x15cc05282f901a6 0x17e404283b90bee 0x17fc0e886ad0f6a 0x119430383610852) (w 0x15cc03540278c12 0x17dc05280d30d76 0x164c3da85f9067e 0x10a42ff83770a8e)) (q (w 0x198c013860706c2 0x9e0008013003e 0x8e0008023003d 0x1572014c6ad0ac5) (w 0x4fc202852b0d92 0x6aa015c0870ede 0x1762018c08f0116 0xec40ac80310056))))) (q (q (q (q (w 0x16c401186090052 0x13e41bb80df0a82 0x7c01385fd00ae 0x4009800b0c0e) (w 0x1baa00fc4290bfe 0x81c2f183d106fa 0x167407080238bf2 0x4c005868f0f6a)) (q (w 0x153414385ff02b2 0x41bb859309f2 0x111c35f4027803e 0x1ed42fc402b8016) (w 0x17fc013802b001a 0x13c2013c0010026 0x123c36b866d006e 0x17f400985630006))) (q (q (w 0x153c143800389ae 0x4fa015c3770b62 0x34c002852d05e6 0x4340858159040a) (w 0x74417f80ab0106 0x68a002c11d0026 0x2c2f4872f08c6 0x130a021c63b0436)) (q (w 0x7240b58497088a 0xbac13282f70092 0x1bdc04182050406 0x17e402185e30da2) (w 0x1c0028159001a 0x17f401586090b96 0x12ec2ff8603004e 0x13e42a683cb0b8a)))) (q (q (q (w 0x4c1bb85930a8e 0x8a002c01f0002 0x167407087750f6a 0xddc2c984f90a9a) (w 0x7c00281590026 0xfa011c5ff0002 0x342fc87970c3e 0x142ff80130046)) (q (w 0x4fa011c001003e 0x34c283852b0062 0x2ac0708205021a 0x5642a4854103a2) (w 0x17f427c854d0bfe 0x18240118007023a 0x4c00f8005084e 0x1e6438640278002))) (q (q (w 0x189a015c21b0192 0x80c0e181c1040e 0x1e5c01586d1027a 0x1c013800d0bf2) (w 0x109c30481590046 0x7c27c854d000a 0x17fc0008013026e 0x172432d868a800b)) (q (w 0x2c30181590d5e 0x13e42a086010bfe 0x1400083770b26 0x16ac35740078c0e) (w 0x110c21e81590312 0x13e42a086010bfe 0xe6c0a8854f0b36 0x2e435a400d88b6)))))) (q (q (q (q (q (w 0xcfc17a83950742 0xddc2a38009001a 0x1c008860706c2 0x360008013000a) (w 0x1b40f283390b01 0x17fc00581590d5e 0x1427c85410c02 0x4600680070002)) (q (w 0x6441198595099d 0x102420586a90a22 0x16d41e885730caa 0x50405280d30312) (w 0x182400885f9067e 0x171430085ff001a 0x13e428d85410796 0x141bb85930a8e))) (q (q (w 0x4009860706c2 0x27400b8282801b 0x2242ec80d70ede 0x16d435781af00da) (w 0x17fc005813702b2 0x1427c85410c02 0x1e00680070002 0x9a417180750601)) (q (w 0x117414d82e102f6 0x342fe80070bf2 0x18042ff860706c2 0x15442b683770a8e) (w 0x1e00280010026 0x184c113822b00a9 0x146c2a68541005a 0x6241bb854709f2)))) (q (q (q (w 0x39a006c601002a 0x10bc115803b001e 0x18242e5843f05b6 0x10d40da800d0082) (w 0x16d400a86af0a92 0x4dc16881590312 0xf2c2e286010bfe 0x166c27c854d0a82)) (q (w 0x400980050a9e 0x180c33a8603000e 0x1c6415c82dc801f 0x17640f28473001a) (w 0x1abc0d7808900da 0x2c09b81590b6a 0x13e42a086010bfe 0x3c2138001000a))) (q (q (w 0x112c2da4007800e 0x164c00780070bf2 0x180427c83770a82 0x400985ff000a) (w 0x81c3b885f2800b 0x3617f8096800f 0x16c400187b50ce9 0x140cd83770a9e)) (q (w 0x17bc301400f8002 0x140cd8455001e 0x60c1198222801f 0x146c2d88209003a) (w 0x13e41bb83130a9a 0x3c30486ad03a2 0x4009860706c2 0x140cd842907da))))) (q (q (q (q (w 0xd425b84f0801f 0x4626b866d0f3e 0xdf420a80bb09a5 0x1d2a00ac21b0e1a) (w 0xbc00a813d0022 0x153c2d880030d1e 0x66c005813706ee 0x134c154837c8023)) (q (w 0x13840c0848f0872 0x8d410d843d0446 0x17b43a583bb0bea 0x121410381ac802b) (w 0x6420780530da2 0x74400580150316 0x3c00884610c12 0x13e428d83cb0b8a))) (q (q (w 0x400980050336 0x3440868094802b 0x542fe800d0156 0xfb400983770b62) (w 0x4430481d10852 0x4002819b001e 0x6bc01c8660801b 0x81c2938253021e)) (q (w 0x1acc18985310606 0x182435680eb058e 0x17140c4838501b6 0x16c427c85410796) (w 0x181c2a7859b06ee 0x17b42e8822b0206 0x17f40018028801f 0x1744321811f001e)))) (q (q (q (w 0x180409b81d10d1a 0x16c427c854d0a9e 0x4c303836106ee 0xe5417a80b4801f) (w 0x184c24784c503f6 0xdc081811109e2 0x624005866d01b6 0xd842a7859b0c02)) (q (w 0x3400780130c0e 0x1742008c4d70002 0x54200ac613023e 0x1f7c22d80090736) (w 0x18bc00a807b0d7e 0x180400280110bda 0x26000800d001e 0x4611980250125))) (q (q (w 0x10c401e82e70325 0x14cc09f83e90eda 0x190c298850d0a5a 0x153430985d10a0a) (w 0x146c32a854f0b36 0x5e0c4801309f2 0x1e0e1800704a5 0x94c25383810041)) (q (w 0xd740a78211018a 0x71c003813d00ce 0x4dc08e818b002e 0x1f7c1c283610016) (w 0x1824008840d0c06 0x181c1f6800f0b8a 0x166c1e585a90c02 0x17d2005c0130a9e))))))) (q (q (q (q (w 0x17b431783bb0f26 0x4420686030016 0x18041f680090c12 0x166c1e585c50b52) (w 0x3400786070a9e 0x94a004c0050002 0x81c20282dd1006 0x131425885f90532)) (q (w 0x10f42478483085e 0x19b401b84f309e2 0xf2c2dc8189026e 0x4c1b0854f0b36) (w 0x183c1f0400b89ae 0xf5c11580a70532 0x4ec06a83af002a 0x6242f686d70ce2))) (q (q (w 0x151c27c85410c02 0x153c2cd857d06ee 0x562fe801306c2 0x5e206823305b5) (w 0x1c2ec808f00d1 0x5c30187df0316 0x5400586090b96 0xd8400780090bfa)) (q (w 0x141f681370c0e 0xf2c2e285a90c02 0x153c2cd84f90a82 0x1e0008013001a) (w 0x109c020802f0065 0x1afa004c0010c02 0x2e0b6868d00f2 0x4fc0aa820b0fc9)))) (q (q (q (w 0x16342c7852f0a26 0x21c00583e90022 0x1db400d816d0c76 0x24304807d0caa) (w 0x18040c483ed026e 0x146c2a683cb0b8a 0x342a7859b09f2 0x1400380010026)) (q (w 0x16c4001854e8013 0x34213804106ee 0xe00480070002 0x98c10d86f70bc5) (w 0x18ac0d782d904a6 0x18ec01a878f080a 0x8ac2fc829902da 0x1f42678483085e))) (q (w 0x17f400186090b96 0x151c2cd80070012 0xddc2a785a90b8a 0x3430081890796) (w 0x140008013026e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h32 h40 h48 h55 h59 h61 h95 h96 h97 h112 h113
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2249531 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2645 u119 119) u123 123),(R (R Z3976 u15 15) u79 79)⟩,⟨(R (R Z350 u79 79) u87 87),(R Z1795 u97 97),(R (R Z2934 u59 59) u61 61),(R (R Z350 u79 79) u87 87)⟩,⟨Z617,Z2077,(R u63 Z3269 63),Z617⟩,⟨Z1023,(R Z2270 u112 112),Z3756,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1464 29),(R Z2694 u114 114),Z4158⟩,⟨Z406,(R Z1875 u33 33),Z2995,Z406⟩,⟨Z683,(R Z2115 u97 97),Z3385,Z683⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3810,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1542 96),Z2756,(R u1 Z213 1)⟩,⟨Z489,(R u40 (R u34 Z1916 34) 40),(R Z3092 u59 59),Z489⟩,⟨Z814,(R Z2193 u59 59),Z3543,Z814⟩,⟨Z1227,Z2363,Z3866,Z1227⟩⟩,⟨⟨Z287,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2804 u114 114),Z287⟩,⟨Z571,(R u48 (R u40 Z2013 40) 48),(R Z3198 u61 61),Z571⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R u48 Z2229 48),Z3635,(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1303 18),(R u48 (R u40 Z2453 40) 48),Z3917,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1398 27),Z2655,(R (R Z3980 u15 15) u79 79)⟩,⟨Z361,(R u40 (R u34 Z1810 34) 40),(R (R (R Z2960 u113 113) u123 123) u125 125),Z361⟩,⟨(R u29 Z628 29),(R Z2089 u33 33),Z3318,(R u29 Z628 29)⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2283,Z3764,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨Z176,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2700,Z176⟩,⟨(R u1 Z424 1),Z1886,Z3003,(R u1 Z424 1)⟩,⟨Z716,(R u98 Z2145 98),Z3447,Z716⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u48 Z2330 48),Z3826,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 (R u95 Z1635 95) 96),(R Z2776 u50 50),(R u65 Z227 65)⟩,⟨(R Z509 u66 66),(R u98 Z1938 98),Z3111,(R Z509 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2200,Z3575,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2375,Z3875,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R Z296 u66 66),Z1764,(R u40 Z2875 40),(R Z296 u66 66)⟩,⟨Z595,(R u40 Z2021 40),Z3220,Z595⟩,⟨(R u18 Z983 18),(R u48 Z2235 48),Z3665,(R u18 Z983 18)⟩,⟨(R u82 Z1322 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3936,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1432 96),Z2679,Z4111⟩,⟨Z385,(R u98 Z1839 98),Z2966,Z385⟩,⟨Z651,Z2096,Z3327,Z651⟩,⟨(R u18 Z1089 18),(R Z2300 u61 61),Z3784,(R u18 Z1089 18)⟩⟩,⟨⟨Z187,(R u29 Z1508 29),(R (R Z2726 u55 55) u61 61),Z187⟩,⟨(R u65 Z441 65),Z1894,(R Z3012 u114 114),(R u65 Z441 65)⟩,⟨Z721,(R u98 Z2154 98),Z3488,Z721⟩,⟨(R u23 Z1186 23),Z2339,Z3837,(R u23 Z1186 23)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1649 96),Z2783,(R u65 Z237 65)⟩,⟨(R u27 Z528 27),Z1958,(R (R Z3119 u123 123) u128 128),(R u27 Z528 27)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2218 u111 111),Z3591,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R u63 (R u48 Z2388 48) 63),Z3883,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u23 Z306 23),Z1780,(R (R Z2907 u119 119) u128 128),(R u23 Z306 23)⟩,⟨Z606,(R u48 (R u40 Z2029 40) 48),(R (R Z3226 u125 125) u128 128),Z606⟩,⟨(R u82 Z999 82),(R u48 Z2242 48),Z3716,(R u82 Z999 82)⟩,⟨(R u82 Z1329 82),(R (R Z2615 u55 55) u59 59),Z3951,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1438 96),Z2690,Z4129⟩,⟨(R Z402 u104 104),Z1852,(R Z2990 u50 50),(R Z402 u104 104)⟩,⟨(R (R Z668 u79 79) u93 93),Z2106,Z3337,(R (R Z668 u79 79) u93 93)⟩,⟨(R u82 Z1108 82),Z2311,Z3801,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1538 96),(R (R Z2750 u119 119) u125 125),(R u1 Z205 1)⟩,⟨(R u65 Z449 65),(R Z1903 u97 97),(R Z3017 u114 114),(R u65 Z449 65)⟩,⟨(R u48 Z790 48),(R u98 Z2163 98),Z3496,(R u48 Z790 48)⟩,⟨(R u96 Z1222 96),(R u48 Z2344 48),Z3858,(R u96 Z1222 96)⟩⟩,⟨⟨Z275,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2793,Z275⟩,⟨Z547,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3194,Z547⟩,⟨(R u27 (R u23 Z935 23) 27),Z2223,Z3601,(R u27 (R u23 Z935 23) 27)⟩,⟨Z1288,(R u63 Z2399 63),(R (R Z3897 u15 15) u79 79),Z1288⟩⟩,⟨⟨(R Z322 u15 15),Z1790,Z2912,(R Z322 u15 15)⟩,⟨Z613,Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z613⟩,⟨(R u82 Z1009 82),Z2258,Z3724,(R u82 Z1009 82)⟩,⟨Z1337,Z2630,(R (R Z3969 u15 15) u79 79),Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z3977 u15 15) u79 79)⟩,⟨(R (R Z351 u79 79) u87 87),(R Z1796 u97 97),(R (R Z2935 u59 59) u61 61),(R (R Z351 u79 79) u87 87)⟩,⟨Z618,Z2080,(R u63 (R u48 Z3270 48) 63),Z618⟩,⟨(R u29 (R u23 Z1025 23) 29),(R Z2275 u112 112),Z3758,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2696 u114 114),Z4162⟩,⟨(R u1 Z417 1),Z1880,Z2997,(R u1 Z417 1)⟩,⟨Z703,(R u34 Z2119 34),Z3408,Z703⟩,⟨(R u82 Z1121 82),(R (R Z2326 u111 111) u125 125),Z3813,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1546,Z2762,(R u65 Z221 65)⟩,⟨Z491,(R u40 (R u34 Z1917 34) 40),(R Z3093 u59 59),Z491⟩,⟨(R u96 Z815 96),(R Z2195 u59 59),Z3546,(R u96 Z815 96)⟩,⟨(R u96 Z1228 96),Z2364,Z3868,(R u96 Z1228 96)⟩⟩,⟨⟨Z288,Z1746,(R Z2805 u114 114),Z288⟩,⟨Z575,(R u48 (R u40 Z2016 40) 48),(R Z3199 u61 61),Z575⟩,⟨(R u18 Z971 18),(R u48 Z2230 48),Z3639,(R u18 Z971 18)⟩,⟨(R u18 Z1306 18),(R u48 Z2458 48),(R (R Z3919 u15 15) u79 79),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u27 Z1402 27),Z2656,Z4104⟩,⟨(R u40 Z362 40),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),(R u40 Z362 40)⟩,⟨(R u29 Z637 29),Z2091,Z3319,(R u29 Z637 29)⟩,⟨Z1059,Z2285,Z3765,Z1059⟩⟩,⟨⟨Z184,Z1500,(R (R Z2721 u55 55) u61 61),Z184⟩,⟨Z429,Z1888,Z3004,Z429⟩,⟨Z718,(R u98 Z2148 98),Z3469,Z718⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u48 Z2331 48),Z3829,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u95 Z1637 95) 96),(R Z2779 u50 50),(R u65 Z231 65)⟩,⟨(R Z510 u66 66),(R u98 Z1948 98),Z3112,(R Z510 u66 66)⟩,⟨(R u82 Z906 82),Z2205,Z3577,(R u82 Z906 82)⟩,⟨(R u29 Z1242 29),(R Z2376 u112 112),Z3880,(R u29 Z1242 29)⟩⟩,⟨⟨(R Z298 u66 66),Z1777,(R Z2881 u55 55),(R Z298 u66 66)⟩,⟨Z599,(R u48 (R u40 Z2025 40) 48),Z3221,Z599⟩,⟨(R u18 Z985 18),(R u48 Z2236 48),Z3668,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3938,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1433 96),Z2680,Z4112⟩,⟨Z391,(R u98 Z1840 98),Z2977,Z391⟩,⟨Z653,Z2100,Z3328,Z653⟩,⟨(R u18 Z1094 18),(R Z2302 u61 61),Z3787,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1509 29),Z2736,(R Z190 u66 66)⟩,⟨(R u65 Z443 65),Z1898,(R Z3013 u114 114),(R u65 Z443 65)⟩,⟨Z722,(R u98 Z2157 98),Z3489,Z722⟩,⟨(R u23 Z1189 23),(R u48 Z2341 48),Z3848,(R u23 Z1189 23)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u96 Z1658 96) u128 128),Z2787,(R u65 Z238 65)⟩,⟨(R u27 Z532 27),(R u40 Z1959 40),(R (R Z3120 u123 123) u128 128),(R u27 Z532 27)⟩,⟨Z917,(R (R Z2219 u111 111) u123 123),Z3594,Z917⟩,⟨Z1271,(R u63 (R u48 Z2390 48) 63),Z3884,Z1271⟩⟩,⟨⟨(R u23 Z310 23),Z1781,(R (R (R Z2909 u104 104) u119 119) u128 128),(R u23 Z310 23)⟩,⟨Z607,(R u48 (R u40 Z2031 40) 48),(R (R Z3227 u125 125) u128 128),Z607⟩,⟨(R u82 Z1000 82),Z2252,Z3718,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R (R Z2616 u55 55) u59 59),Z3956,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1439 96),Z2691,Z4132⟩,⟨(R Z403 u104 104),Z1866,(R Z2991 u50 50),(R Z403 u104 104)⟩,⟨(R (R Z670 u79 79) u93 93),Z2109,Z3339,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1109 82),Z2320,Z3803,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1539 96),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u1 Z207 1)⟩,⟨(R u65 Z450 65),Z1905,Z3071,(R u65 Z450 65)⟩,⟨(R u48 Z792 48),Z2174,Z3538,(R u48 Z792 48)⟩,⟨(R u96 Z1223 96),(R u48 Z2345 48),Z3859,(R u96 Z1223 96)⟩⟩,⟨⟨Z277,(R u98 Z1735 98),Z2794,Z277⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z2006 u104 104) u111 111),Z3195,(R (R Z559 u79 79) u91 91)⟩,⟨Z953,(R u48 Z2224 48),Z3613,Z953⟩,⟨(R u18 Z1290 18),(R u48 (R u40 Z2440 40) 48),Z3906,(R u18 Z1290 18)⟩⟩,⟨⟨Z330,Z1791,Z2922,Z330⟩,⟨Z614,Z2070,(R u63 Z3265 63),Z614⟩,⟨(R u82 Z1011 82),Z2259,Z3733,(R u82 Z1011 82)⟩,⟨(R u27 Z1344 27),(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R Z3970 u15 15) u79 79),(R u27 Z1344 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2647,(R (R Z3978 u15 15) u79 79)⟩,⟨(R (R Z352 u79 79) u87 87),Z1799,(R (R Z2938 u59 59) u61 61),(R (R Z352 u79 79) u87 87)⟩,⟨(R u29 Z624 29),Z2083,(R u63 (R u48 Z3272 48) 63),(R u29 Z624 29)⟩,⟨(R u29 Z1032 29),Z2276,Z3762,(R u29 Z1032 29)⟩⟩,⟨⟨Z172,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2697 u114 114),Z4163⟩,⟨(R u1 Z421 1),Z1881,Z2998,(R u1 Z421 1)⟩,⟨Z714,(R u34 Z2125 34),Z3428,Z714⟩,⟨(R u23 Z1130 23),(R (R Z2328 u111 111) u125 125),Z3816,(R u23 Z1130 23)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1551 u93 93),Z2767,(R u65 Z225 65)⟩,⟨Z497,(R u98 Z1936 98),(R Z3094 u59 59),Z497⟩,⟨(R u96 Z817 96),(R Z2196 u59 59),Z3550,(R u96 Z817 96)⟩,⟨(R Z1231 u87 87),Z2365,Z3873,(R Z1231 u87 87)⟩⟩,⟨⟨Z289,Z1754,Z2859,Z289⟩,⟨Z593,(R u48 (R u40 Z2019 40) 48),(R Z3200 u61 61),Z593⟩,⟨(R u18 Z972 18),Z2231,Z3641,(R u18 Z972 18)⟩,⟨(R u82 Z1316 82),Z2499,Z3928,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u27 Z1403 27),Z2665,Z4109⟩,⟨(R u40 Z363 40),(R u98 Z1828 98),(R (R (R Z2964 u113 113) u123 123) u125 125),(R u40 Z363 40)⟩,⟨(R u29 Z638 29),Z2093,Z3321,(R u29 Z638 29)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R Z2297 u61 61),Z3773,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z185,(R u29 Z1506 29),(R (R Z2722 u55 55) u61 61),Z185⟩,⟨(R u65 Z434 65),Z1892,Z3007,(R u65 Z434 65)⟩,⟨Z719,(R u98 Z2151 98),Z3471,Z719⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u48 Z2332 48),Z3830,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u95 Z1638 95) 96),Z2781,(R u65 Z232 65)⟩,⟨Z512,(R u98 Z1949 98),Z3117,Z512⟩,⟨(R u82 Z907 82),Z2211,Z3579,(R u82 Z907 82)⟩,⟨Z1245,(R Z2377 u112 112),Z3881,Z1245⟩⟩,⟨⟨Z300,Z1778,Z2898,Z300⟩,⟨Z600,(R u48 (R u40 Z2026 40) 48),(R (R Z3224 u125 125) u128 128),Z600⟩,⟨(R u82 Z997 82),Z2239,Z3686,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z2594,(R (R Z3940 u15 15) u79 79),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1436,Z2681,Z4113⟩,⟨Z400,(R u98 Z1841 98),Z2978,Z400⟩,⟨(R (R Z665 u79 79) u93 93),Z2102,Z3333,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1103 82),Z2307,Z3789,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u29 Z1510 29),(R (R (R Z2747 u113 113) u119 119) u125 125),(R Z191 u66 66)⟩,⟨(R u65 Z446 65),(R Z1900 u97 97),(R Z3015 u114 114),(R u65 Z446 65)⟩,⟨Z723,(R u98 Z2160 98),Z3491,Z723⟩,⟨(R u23 Z1192 23),(R u48 Z2342 48),Z3849,(R u23 Z1192 23)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1719 34),Z2788,(R u65 Z239 65)⟩,⟨(R Z534 u15 15),(R Z1984 u55 55),(R (R Z3122 u123 123) u128 128),(R Z534 u15 15)⟩,⟨(R u27 (R u23 Z922 23) 27),(R (R Z2221 u111 111) u123 123),Z3595,(R u27 (R u23 Z922 23) 27)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R u63 Z2394 63),Z3885,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u23 Z316 23),Z1782,(R (R (R Z2910 u104 104) u119 119) u128 128),(R u23 Z316 23)⟩,⟨Z611,Z2064,(R Z3228 u125 125),Z611⟩,⟨(R u82 Z1007 82),Z2253,Z3719,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R (R Z2619 u55 55) u59 59),Z3957,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u29 Z1453 29),Z2692,Z4153⟩,⟨(R Z404 u104 104),Z1872,Z2992,(R Z404 u104 104)⟩,⟨Z671,(R Z2112 u97 97),Z3341,Z671⟩,⟨(R u82 Z1114 82),(R (R Z2323 u111 111) u125 125),Z3805,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1540 96),Z2753,(R u1 Z211 1)⟩,⟨(R u65 Z452 65),(R u40 (R u34 Z1906 34) 40),Z3085,(R u65 Z452 65)⟩,⟨(R u48 Z795 48),Z2179,Z3539,(R u48 Z795 48)⟩,⟨(R u96 Z1225 96),Z2361,Z3861,(R u96 Z1225 96)⟩⟩,⟨⟨Z281,(R u98 Z1736 98),Z2795,Z281⟩,⟨(R (R Z564 u79 79) u91 91),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3196,(R (R Z564 u79 79) u91 91)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2226,Z3620,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1293 18),(R u48 Z2448 48),Z3913,(R u18 Z1293 18)⟩⟩,⟨⟨Z333,Z1792,Z2932,Z333⟩,⟨Z615,Z2074,(R u63 Z3266 63),Z615⟩,⟨(R u82 Z1012 82),Z2265,Z3735,(R u82 Z1012 82)⟩,⟨(R u27 Z1355 27),(R (R (R Z2642 u113 113) u119 119) u123 123),(R (R Z3971 u15 15) u79 79),(R u27 Z1355 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,Z2652,(R (R Z3979 u15 15) u79 79)⟩,⟨Z353,(R u34 Z1802 34),(R (R (R Z2959 u113 113) u123 123) u125 125),Z353⟩,⟨(R u29 Z626 29),(R Z2088 u33 33),Z3317,(R u29 Z626 29)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2281,Z3763,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨Z175,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2699 u114 114),Z4164⟩,⟨(R u1 Z423 1),Z1882,Z3001,(R u1 Z423 1)⟩,⟨Z715,(R u34 Z2131 34),Z3445,Z715⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2329,Z3817,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u95 Z1633 95) 96),Z2768,(R u65 Z226 65)⟩,⟨Z498,(R u98 Z1937 98),(R Z3096 u59 59),Z498⟩,⟨(R u96 Z820 96),Z2198,Z3572,(R u96 Z820 96)⟩,⟨Z1235,Z2374,Z3874,Z1235⟩⟩,⟨⟨Z293,Z1763,Z2872,Z293⟩,⟨Z594,(R u48 (R u40 Z2020 40) 48),(R Z3201 u61 61),Z594⟩,⟨(R u18 Z981 18),Z2233,Z3661,(R u18 Z981 18)⟩,⟨(R u82 Z1319 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3929,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u27 Z1404 27),Z2678,Z4110⟩,⟨(R u40 Z373 40),(R u98 Z1829 98),Z2965,(R u40 Z373 40)⟩,⟨(R Z640 u15 15),Z2094,Z3325,(R Z640 u15 15)⟩,⟨(R u18 Z1087 18),(R Z2299 u61 61),Z3774,(R u18 Z1087 18)⟩⟩,⟨⟨Z186,(R u29 Z1507 29),(R (R Z2724 u55 55) u61 61),Z186⟩,⟨(R u65 Z437 65),Z1893,Z3010,(R u65 Z437 65)⟩,⟨Z720,(R u98 Z2152 98),Z3473,Z720⟩,⟨Z1182,(R u48 Z2333 48),Z3835,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u95 Z1640 95) 96),Z2782,(R u65 Z233 65)⟩,⟨(R u27 Z522 27),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),(R u27 Z522 27)⟩,⟨(R u82 Z910 82),(R (R Z2217 u111 111) u123 123),Z3589,(R u82 Z910 82)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R u63 (R u48 Z2385 48) 63),Z3882,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u23 Z303 23),Z1779,(R (R (R Z2906 u104 104) u119 119) u128 128),(R u23 Z303 23)⟩,⟨Z605,(R u48 (R u40 Z2028 40) 48),(R (R Z3225 u125 125) u128 128),Z605⟩,⟨(R u82 Z998 82),(R u48 Z2240 48),Z3697,(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),Z2604,Z3949,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1437 96),Z2682,Z4122⟩,⟨(R Z401 u104 104),(R Z1850 u104 104),(R Z2989 u50 50),(R Z401 u104 104)⟩,⟨(R (R Z667 u79 79) u93 93),Z2103,Z3335,(R (R Z667 u79 79) u93 93)⟩,⟨(R u82 Z1107 82),Z2309,Z3792,(R u82 Z1107 82)⟩⟩,⟨⟨Z194,(R Z1526 u32 32),(R (R (R Z2748 u113 113) u119 119) u125 125),Z194⟩,⟨(R u65 Z447 65),(R Z1901 u97 97),(R Z3016 u114 114),(R u65 Z447 65)⟩,⟨Z777,(R u98 Z2161 98),Z3495,Z777⟩,⟨(R Z1208 u32 32),(R u48 Z2343 48),Z3854,(R Z1208 u32 32)⟩⟩,⟨⟨Z244,(R u34 Z1723 34),Z2789,Z244⟩,⟨Z542,Z1997,Z3177,Z542⟩,⟨(R u27 (R u23 Z934 23) 27),(R (R Z2222 u111 111) u123 123),Z3596,(R u27 (R u23 Z934 23) 27)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),(R u63 Z2396 63),Z3886,(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u23 Z319 23),Z1789,(R (R Z2911 u104 104) u128 128),(R u23 Z319 23)⟩,⟨Z612,Z2065,(R u63 Z3235 63),Z612⟩,⟨(R u82 Z1008 82),Z2257,Z3722,(R u82 Z1008 82)⟩,⟨(R u82 Z1334 82),(R (R Z2620 u55 55) u59 59),Z3960,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u29 Z1455 29),Z2693,Z4154⟩,⟨(R Z405 u104 104),(R Z1874 u33 33),Z2994,(R Z405 u104 104)⟩,⟨Z674,(R Z2114 u97 97),Z3384,Z674⟩,⟨(R u82 Z1115 82),(R Z2324 u111 111),Z3806,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1541 96),Z2755,(R u1 Z212 1)⟩,⟨Z486,(R u34 Z1911 34),Z3087,Z486⟩,⟨(R (R Z798 u15 15) u32 32),(R Z2191 u59 59),Z3540,(R (R Z798 u15 15) u32 32)⟩,⟨(R u96 Z1226 96),Z2362,Z3864,(R u96 Z1226 96)⟩⟩,⟨⟨Z282,(R u98 Z1739 98),(R Z2802 u114 114),Z282⟩,⟨Z565,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3197,Z565⟩,⟨(R (R Z967 u81 81) u91 91),(R u48 Z2228 48),Z3632,(R (R Z967 u81 81) u91 91)⟩,⟨(R u18 Z1299 18),(R u48 (R u40 Z2450 40) 48),Z3914,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z1794 u97 97),(R (R Z2933 u59 59) u61 61),(R (R Z347 u79 79) u87 87)⟩,⟨Z616,Z2076,(R u63 (R u48 Z3267 48) 63),Z616⟩,⟨Z1021,Z2269,Z3739,Z1021⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2643 u113 113) u119 119),(R (R Z3975 u15 15) u79 79),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
