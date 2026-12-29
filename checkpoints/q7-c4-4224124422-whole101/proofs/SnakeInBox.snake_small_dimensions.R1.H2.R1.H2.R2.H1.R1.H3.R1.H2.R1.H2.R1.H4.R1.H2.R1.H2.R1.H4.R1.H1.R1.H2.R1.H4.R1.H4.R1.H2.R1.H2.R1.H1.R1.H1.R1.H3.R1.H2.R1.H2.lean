import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155659) (lf 133603213631667) (lf 133056612294818) (lf 3342701)) (node (lf 954862087519248530) (lf 68723570860085) (lf 132507057873101) (lf 128653061865496)) (node (lf 1302685) (lf 50033081278475) (lf 8121032793) (lf 126455514972206)) (node (lf 129204361715851) (lf 1089990970819895442) (lf 3162419) (lf 16107044965))) (node (node (lf 13355786375) (lf 16443154611) (lf 127558852821158) (lf 3252619)) (node (lf 100615582834823) (lf 1532063) (lf 1657386792527921200) (lf 131951865233436)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 16980541628) (lf 136351656640566)) (node (lf 15906250925) (lf 52232641470535) (lf 3408193) (lf 138554706460786))) (node (node (lf 11476885643) (lf 450585) (lf 136904835915945) (lf 3539327)) (node (lf 17044376608787) (lf 14228750536) (lf 134706483716307) (lf 131951999451166)) (node (lf 88859811120682653817520134) (lf 1974479) (lf 3260675) (lf 15435874371)) (node (lf 3288719401) (lf 51133398278219) (lf 3162451) (lf 3288719401))) (node (node (lf 5301985311) (lf 1414162721943142426) (lf 129207851638955) (lf 133050571571216)) (node (lf 120407194820747) (lf 118211393151111) (lf 136905641320629) (lf 15435874339)) (node (lf 11879653543) (lf 63227757748243) (lf 3522847) (lf 14362124374)) (node (lf 1080961228892078224) (lf 68725718491165) (lf 3162467) (lf 1080961228892078224)))) (node (node (node (lf 1335431) (lf 8929061901273753084066) (lf 958565) (lf 3441009)) (node (lf 30238650343447) (lf 4094009373) (lf 130307900154029) (lf 138548666662936)) (node (lf 1286297) (lf 129206509478091) (lf 2040052) (lf 136351119769646)) (node (lf 3288703019) (lf 6241820755) (lf 3424567) (lf 128658296356966))) (node (node (lf 92919001325703) (lf 3691405351) (lf 1908841) (lf 3187075)) (node (lf 118208171532423) (lf 102266796621982) (lf 16175177961) (lf 10603487262)) (node (lf 1482921) (lf 15906480331) (lf 1056863) (lf 117660227125306)) (node (lf 1433647) (lf 12617996332616565440534) (lf 3178821) (lf 1433647))) (node (node (lf 918820095555379338) (lf 335897) (lf 1117024664621465800) (lf 9663963152)) (node (lf 50031738724379) (lf 56630687948871) (lf 134156727894226) (lf 11677319203)) (node (lf 127005875364007) (lf 1679505) (lf 3449251) (lf 16643981379)) (node (lf 62125695688721) (lf 12765570287955624935450) (lf 3408215) (lf 62125695688721))) (node (node (lf 5570224147) (lf 103916399583387) (lf 129207784521898) (lf 86871619387416)) (node (lf 6862900449933387776138) (lf 1035941177416278150) (lf 139104933028053) (lf 16241279011)) (node (lf 58827026571307) (lf 120410953392339) (lf 3260709) (lf 133055269191766)) (node (lf 63225878454323) (lf 6376087583) (lf 3408231) (lf 63225878454323)))) (node (node (node (lf 89070240874630) (lf 1482805) (lf 1612345848116297798) (lf 3359091)) (node (lf 47830836371475) (lf 139100906021037) (lf 1135039063399416012) (lf 100066027552796)) (node (lf 319523) (lf 120410416439435) (lf 68727329366109) (lf 113261912113206)) (node (lf 7315267629) (lf 7852433429) (lf 3359035) (lf 131957099724906))) (node (node (lf 352267) (lf 1396146124410372118) (lf 66527500755017) (lf 3416479)) (node (lf 7895918115861830975622) (lf 614467) (lf 64329148555347) (lf 102265185058846)) (node (lf 30239724216359) (lf 13893198023) (lf 1056893) (lf 128655343566906)) (node (lf 3154468903) (lf 14430126230) (lf 3342661) (lf 3154468903))) (node (node (lf 5301854225) (lf 1531963) (lf 1925227) (lf 102264245534736)) (node (lf 50029859659787) (lf 98530627489893313900199942) (lf 2007157) (lf 12482723875)) (node (lf 8486322021408760414342) (lf 16174882961) (lf 3383707) (lf 13825253454)) (node (lf 7583703081) (lf 14698561690) (lf 3211609) (lf 7583703081))) (node (node (lf 10403094675) (lf 102816351084699) (lf 62129722712109) (lf 100065759117336)) (node (lf 12684861595) (lf 7047159881) (lf 1135043461982863540) (lf 16912769148)) (node (lf 58827026554891) (lf 120410819158163) (lf 3211559) (lf 126458467762266)) (node (lf 63225610002451) (lf 1859683) (lf 3178857) (lf 63225610002451)))) (node (node (node (lf 581639) (lf 499765) (lf 128108608643271) (lf 3178869)) (node (lf 47832447049751) (lf 1135011022429913244) (lf 1974385) (lf 119857237147676)) (node (lf 1368227) (lf 1053955576194228362) (lf 14020102025498824769596) (lf 126456051843126)) (node (lf 12684992683) (lf 134154714497172) (lf 3506491) (lf 133057014022256))) (node (node (lf 5033517067) (lf 12282290327) (lf 136905372803303) (lf 3408255)) (node (lf 1253401) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 119857371365406)) (node (lf 56628003266567) (lf 13893214353) (lf 3162371) (lf 138550948364346)) (node (lf 11745452199) (lf 66526426882121) (lf 3244363) (lf 11745452199))) (node (node (lf 5301985291) (lf 11584825526706189451290) (lf 1630362445917274154) (lf 9664503824)) (node (lf 120407060603027) (lf 127008023060679) (lf 112434528969722038816768052) (lf 14362001443)) (node (lf 7046766631) (lf 50033618231379) (lf 3359007) (lf 133054732320846)) (node (lf 132503030849705) (lf 51133398294557) (lf 3539291) (lf 132503030849705))) (node (node (lf 14161207443) (lf 4094124077) (lf 68727060930605) (lf 117657945423896)) (node (lf 1288081172555055126) (lf 15638012041) (lf 2039929) (lf 113261375242286)) (node (lf 90068884532266470469812234) (lf 133605092909203) (lf 3309867) (lf 136354072559706)) (node (lf 92487031319405306755432466) (lf 106994141370980030466244642) (lf 3391851) (lf 92487031319405306755432466))))) (node (node (node (node (lf 9518817198302440800262) (lf 133602945163411) (lf 827491) (lf 3285391)) (node (lf 1237015) (lf 68723570860061) (lf 132507057873069) (lf 131951596797976)) (node (lf 1302681) (lf 99739700883462732043010058) (lf 13872528070710125199448) (lf 128654538260526)) (node (lf 129205167022219) (lf 1089990970954113170) (lf 3277107) (lf 16241279077))) (node (node (lf 11208417415) (lf 16443220149) (lf 1044962122311188646) (lf 3375481)) (node (lf 118207768879239) (lf 1499311) (lf 1657395039200706608) (lf 133051376877596)) (node (lf 1417379) (lf 7315628109) (lf 16980476092) (lf 138550679928886)) (node (lf 15906349229) (lf 12617996333166656897094) (lf 3473729) (lf 138555109113976))) (node (node (lf 13624369291) (lf 991287) (lf 136905372803273) (lf 83572547584016)) (node (lf 32437673631771) (lf 1630279) (lf 134706483716275) (lf 133051511095326)) (node (lf 127005338443943) (lf 1695889) (lf 3293443) (lf 15704342595)) (node (lf 62125695688745) (lf 50033349713947) (lf 3277139) (lf 62125695688745))) (node (node (lf 9961593105863934033926) (lf 12685107379) (lf 129758144512202) (lf 136349106503696)) (node (lf 120409073901723) (lf 127007486173319) (lf 139104664576213) (lf 15704342563)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3178789) (lf 126458199326806)) (node (lf 1466419) (lf 12839352759550854397980) (lf 3309923) (lf 1466419)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 1892455) (lf 3457393)) (node (lf 47830836387863) (lf 8389107757) (lf 139104396091597) (lf 86871887822876)) (node (lf 1286289) (lf 129207314784459) (lf 2040040) (lf 138550143057966)) (node (lf 4094009387) (lf 7852433491) (lf 3522871) (lf 131956831289446))) (node (node (lf 900812294115631238) (lf 3691405335) (lf 66528037642343) (lf 3219847)) (node (lf 118209782210711) (lf 499761) (lf 16175177905) (lf 10940039198)) (node (lf 1482925) (lf 1941709) (lf 25636634718) (lf 119859250413626)) (node (lf 26941189349415) (lf 118211661586583) (lf 3195205) (lf 26941189349415))) (node (node (lf 2080514059) (lf 991273) (lf 1080992019110232232) (lf 10939924496)) (node (lf 32437673615379) (lf 47834057990151) (lf 134156727894194) (lf 11678277678)) (node (lf 127005338427527) (lf 16174915729) (lf 3482023) (lf 16912449603)) (node (lf 3288702993) (lf 12765570287405265141786) (lf 3424599) (lf 3288702993))) (node (node (lf 3422773267) (lf 12550824107) (lf 1941613) (lf 10200834072)) (node (lf 8043618172539877081226) (lf 1035945575462789254) (lf 139104933028021) (lf 16643981347)) (node (lf 58827831877675) (lf 133605092925651) (lf 3309861) (lf 136353804124246)) (node (lf 63225475784723) (lf 6376054863) (lf 3424615) (lf 63225475784723)))) (node (node (node (lf 1105927) (lf 434227) (lf 1612345848116297766) (lf 3391859)) (node (lf 47832446984211) (lf 139100906021021) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 352291) (lf 129206509461643) (lf 68727329366077) (lf 117659958689846)) (node (lf 7315365933) (lf 16443416787) (lf 3391803) (lf 133056611369066))) (node (node (lf 614411) (lf 12282388647) (lf 66528037642281) (lf 3473789)) (node (lf 7896026205551489900690) (lf 680003) (lf 64329148555315) (lf 10603749406)) (node (lf 56628003282983) (lf 13893189830) (lf 8658034801) (lf 131953878499386)) (node (lf 1360113478899417126) (lf 14430027926) (lf 3211591) (lf 1360113478899417126))) (node (node (lf 5301985297) (lf 33539064487979) (lf 58830516477995) (lf 113259361976336)) (node (lf 50031738740763) (lf 98531217785703672605851654) (lf 68727597867123) (lf 1335363)) (node (lf 1384489) (lf 1974417) (lf 3244303) (lf 126457662455886)) (node (lf 7583703057) (lf 14698496154) (lf 3359067) (lf 7583703057))) (node (node (lf 12013707411) (lf 846779546229620890) (lf 68726792478797) (lf 102264782405656)) (node (lf 846763051944411276) (lf 1646791) (lf 1117027414004367540) (lf 100067235512366)) (node (lf 58827831861259) (lf 133604958691475) (lf 3309863) (lf 128657491050586)) (node (lf 63225878437907) (lf 63229100089443) (lf 3309929) (lf 63225878437907)))) (node (node (node (lf 2617434119) (lf 958517) (lf 128108608643239) (lf 3277173)) (node (lf 47832446984199) (lf 1135011022429847708) (lf 62129722695729) (lf 10469810204)) (node (lf 1400995) (lf 1053962173263995018) (lf 14020102025498287898684) (lf 128655075131446)) (node (lf 11611234445) (lf 1761367) (lf 3522875) (lf 136355548954736))) (node (node (lf 10403029131) (lf 100617260679318) (lf 132506789404873) (lf 3441023)) (node (lf 10268893333) (lf 1679561) (lf 1666395641519816754) (lf 10604027934)) (node (lf 56628540137479) (lf 1695945) (lf 3187075) (lf 13825065027)) (node (lf 96768768688294) (lf 66526426882073) (lf 3342667) (lf 96768768688294))) (node (node (lf 3154370567) (lf 1414163272303001642) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 120407060603019) (lf 118210990497927) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 401449) (lf 63227623530515) (lf 3408159) (lf 136353267253326)) (node (lf 132503030800529) (lf 68725718605901) (lf 3244381) (lf 132503030800529))) (node (node (lf 12013756563) (lf 4094124061) (lf 110016382146554406048989228) (lf 119856968712216)) (node (lf 10671579287) (lf 1663051) (lf 66528306077785) (lf 117659421818926)) (node (lf 129204361732267) (lf 133605361344659) (lf 3457327) (lf 138553095848026)) (node (lf 133602945179827) (lf 133606435250403) (lf 3457387) (lf 133602945179827))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 860261) (lf 3375473)) (node (lf 17044108140563) (lf 4094074909) (lf 139104127639757) (lf 133051108442136)) (node (lf 1302673) (lf 99740291179273090748661770) (lf 16712106216) (lf 131953073193006)) (node (lf 6862972516324592599178) (lf 1744981) (lf 3309875) (lf 16643981413))) (node (node (lf 13355901063) (lf 16443154581) (lf 127558852591782) (lf 3424633)) (node (lf 118209782161559) (lf 1499295) (lf 1657395039200673840) (lf 136349911810076)) (node (lf 1482915) (lf 7315496973) (lf 139104597409980) (lf 12482797626)) (node (lf 15906218125) (lf 12617996333166656897046) (lf 3522881) (lf 15906218125))) (node (node (lf 13624500363) (lf 434201) (lf 136905372803241) (lf 85771570872336)) (node (lf 50029859676187) (lf 47834058006599) (lf 134706483585203) (lf 136350046027806)) (node (lf 127005875314855) (lf 16174932113) (lf 3326211) (lf 16107044931)) (node (lf 3288719377) (lf 12765570287955625001034) (lf 3342675) (lf 3288719377))) (node (node (lf 1204243) (lf 12685107355) (lf 129758144512170) (lf 138548129792016)) (node (lf 120409073868947) (lf 127008023044231) (lf 139104664576181) (lf 16107044899)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 3195173) (lf 128657222615126)) (node (lf 32439284441139) (lf 6376087639) (lf 3342691) (lf 32439284441139)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 57731273482279) (lf 3482023)) (node (lf 47832447000599) (lf 8389107741) (lf 139104396091565) (lf 10469269532)) (node (lf 1253521) (lf 120410282221707) (lf 16712106216) (lf 102266795671606)) (node (lf 7315234859) (lf 7852466261) (lf 3211577) (lf 136354877866086))) (node (node (lf 1138699) (lf 3691307031) (lf 62129454243913) (lf 3375485)) (node (lf 118209782145159) (lf 175930450870320) (lf 132506990739632) (lf 95668115193886)) (node (lf 98967590600866) (lf 1695823) (lf 8658067577) (lf 12483076154)) (node (lf 3288719403) (lf 14430126278) (lf 3227973) (lf 3288719403))) (node (node (lf 2080514055) (lf 991257) (lf 1117020816129196200) (lf 95667175669776)) (node (lf 50029859659795) (lf 56630151012359) (lf 134156727763122) (lf 12214255651)) (node (lf 127005875298439) (lf 1974473) (lf 3514795) (lf 117661569302606)) (node (lf 7583703085) (lf 14698561738) (lf 3473751) (lf 7583703085))) (node (node (lf 5570256915) (lf 12550824091) (lf 68727060930667) (lf 10939990040)) (node (lf 10478164998020038606868) (lf 5973286983) (lf 136905641074869) (lf 16644333688)) (node (lf 32438747488267) (lf 118211795902611) (lf 3326245) (lf 138552827412566)) (node (lf 32439284424723) (lf 6376054815) (lf 3457383) (lf 32439284424723)))) (node (node (node (lf 188423) (lf 4094074931) (lf 1612345848116068390) (lf 3424627)) (node (lf 30238650327047) (lf 139100905906333) (lf 1135037413930401964) (lf 113260167282716)) (node (lf 417827) (lf 129207314768011) (lf 14020102025498824900700) (lf 119858981978166)) (node (lf 7315234829) (lf 14295916693) (lf 3440955) (lf 136355146301546))) (node (node (lf 2885902347) (lf 12282388631) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 7896026205551489900678) (lf 811075) (lf 64329148424243) (lf 113260301500446)) (node (lf 30239724199943) (lf 1695949) (lf 1056889) (lf 133053390143546)) (node (lf 97318524510375) (lf 118211594469526) (lf 3293511) (lf 97318524510375))) (node (node (lf 3154370571) (lf 33539064487963) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 50031738707987) (lf 118211393167559) (lf 68727329415253) (lf 13825064995)) (node (lf 3288670247) (lf 1080977173958426768) (lf 3211543) (lf 128656685744206)) (node (lf 91882494582086001678942224) (lf 120410617757850) (lf 3391835) (lf 91882494582086001678942224))) (node (node (lf 10403111059) (lf 1548349) (lf 68726792478765) (lf 10201096216)) (node (lf 1302559) (lf 15638012103) (lf 1135041812513849524) (lf 102266258800686)) (node (lf 90067113590792198824411146) (lf 133605361377491) (lf 3162411) (lf 131956025983066)) (node (lf 92484965266054652776169490) (lf 106993846205060452603936802) (lf 3342697) (lf 92484965266054652776169490)))) (node (node (node (lf 4765048839) (lf 12685058227) (lf 127008828350631) (lf 3309941)) (node (lf 84023517546404981246148614) (lf 1532087) (lf 1657395039200706664) (lf 126454307012636)) (node (lf 1466531) (lf 1679437) (lf 16980541676) (lf 131953610063926)) (node (lf 15906218155) (lf 52232775721043) (lf 3350935) (lf 138554572243056))) (node (node (lf 11476770955) (lf 450613) (lf 132506789404841) (lf 3473791)) (node (lf 84122707067016) (lf 1745097) (lf 1666395641519685682) (lf 126454441230366)) (node (lf 88858040197222780681601030) (lf 16174932169) (lf 3195139) (lf 14362001475)) (node (lf 1450033) (lf 12691900403601361141784) (lf 3457359) (lf 1450033))) (node (node (lf 5301854215) (lf 1414163272303001626) (lf 130307900334283) (lf 128652524994576)) (node (lf 120409073885339) (lf 127007083520135) (lf 139104933028083) (lf 14630469667)) (node (lf 7046832169) (lf 63228026216531) (lf 3440927) (lf 138552290541646)) (node (lf 1080961229026328720) (lf 51133398229021) (lf 3318163) (lf 1080961229026328720))) (node (node (lf 14161240211) (lf 8389107771) (lf 110016824881924623227781164) (lf 10201374744)) (node (lf 1302683) (lf 50033081294923) (lf 8121131113) (lf 119858445107246)) (node (lf 129205167038635) (lf 981902380739747986) (lf 3522863) (lf 15435874405)) (node (lf 133603213615283) (lf 128658297348258) (lf 3178861) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 6863008549520194945170) (lf 893029) (lf 3408241)) (node (lf 17044108140551) (lf 8389107765) (lf 139104127639725) (lf 136349643374616)) (node (lf 10537345169) (lf 120410416455883) (lf 16712106216) (lf 133052584837166)) (node (lf 1417261) (lf 5973385299) (lf 3408183) (lf 16912449637))) (node (node (lf 13356032135) (lf 1499191) (lf 127008761233574) (lf 3449251)) (node (lf 118209782145171) (lf 1433759) (lf 13577380161132188991536) (lf 138548935098396)) (node (lf 1417385) (lf 1679563) (lf 139104597409980) (lf 113262180548666)) (node (lf 8707709976289488486540) (lf 12617996333166656798742) (lf 3547567) (lf 8707709976289488486540))) (node (node (lf 909820593553113227) (lf 991285) (lf 136904835670185) (lf 86871082516496)) (node (lf 50029725442067) (lf 56630151028807) (lf 133605898215603) (lf 138549069316126)) (node (lf 127004935774343) (lf 1974477) (lf 3350935) (lf 16241279043)) (node (lf 7583703087) (lf 12765570287955625000986) (lf 3359063) (lf 7583703087))) (node (node (lf 3422740499) (lf 103916399648939) (lf 129758144315562) (lf 85772107743256)) (node (lf 120409073868939) (lf 963883583378350214) (lf 134706483601589) (lf 16107462768)) (node (lf 32438747504683) (lf 102158438020455122562727954) (lf 3227941) (lf 131955757547606)) (node (lf 63225610018867) (lf 6376087631) (lf 3359079) (lf 63225610018867)))) (node (node (node (lf 1335443) (lf 8929061901273685835922) (lf 57731273252903) (lf 3539313)) (node (lf 30238650327059) (lf 139100906021045) (lf 139104127393965) (lf 95667980976156)) (node (lf 86871888822416) (lf 129207314800843) (lf 2072701) (lf 12214362166)) (node (lf 4094042157) (lf 7852499029) (lf 3309881) (lf 138553901154406))) (node (node (lf 221195) (lf 30239992635415) (lf 62129454243881) (lf 3391869)) (node (lf 6715326495144419672198) (lf 581699) (lf 1990771) (lf 100066161770526)) (node (lf 1368103) (lf 1504253957890457670) (lf 8658067569) (lf 126456320278586)) (node (lf 3288719399) (lf 118211594469526) (lf 3293509) (lf 3288719399))) (node (node (lf 3154370577) (lf 11511308763640348606488) (lf 1117024664621220008) (lf 100065222246416)) (node (lf 32437673615371) (lf 56630687883271) (lf 133605831098546) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 1646737) (lf 3547567) (lf 119860592590926)) (node (lf 3288670225) (lf 120410617757850) (lf 3490135) (lf 3288670225))) (node (node (lf 5570453523) (lf 12550758555) (lf 62129722712141) (lf 95667712540696)) (node (lf 10478164998020038606860) (lf 7047028807) (lf 139104664330421) (lf 16912449571)) (node (lf 58827831894059) (lf 133605361361107) (lf 3162407) (lf 14630559834)) (node (lf 63225878470707) (lf 6375989279) (lf 3506535) (lf 63225878470707)))) (node (node (node (lf 319495) (lf 7852171315) (lf 1612345298024710182) (lf 3539315)) (node (lf 47830836371463) (lf 851282596235411612) (lf 1135039063399170220) (lf 117658213859356)) (node (lf 811043) (lf 981897982156300426) (lf 14020102025498824900668) (lf 12214640694)) (node (lf 11879686315) (lf 16443416725) (lf 3473723) (lf 138554169589866))) (node (node (lf 5033385995) (lf 100617327796375) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 7896026205551422750854) (lf 630857) (lf 63228563054643) (lf 117658348077086)) (node (lf 56628540203047) (lf 16174932173) (lf 1056881) (lf 136351925076026)) (node (lf 11879702699) (lf 66526426882133) (lf 3342663) (lf 11879702699))) (node (node (lf 5301854219) (lf 32439015923739) (lf 1630362445917470762) (lf 119856431841296)) (node (lf 120407194837147) (lf 127007486189767) (lf 68727329415221) (lf 13825761358)) (node (lf 335911) (lf 1728595) (lf 3375389) (lf 131955220676686)) (node (lf 132503030849709) (lf 68725718605909) (lf 3490139) (lf 132503030849709))) (node (node (lf 12013723795) (lf 4094124085) (lf 68727060930637) (lf 113259898847256)) (node (lf 2080595991) (lf 1908937) (lf 1135043461982617780) (lf 11677491246)) (node (lf 90068884478223274941366282) (lf 120410953375891) (lf 3244331) (lf 133055537627226)) (node (lf 92487031301390908245950482) (lf 106994141352965631956762658) (lf 3359083) (lf 92487031301390908245950482)))) (node (node (node (lf 11208302727) (lf 12148170901) (lf 127558852821190) (lf 3342709)) (node (lf 118207768879251) (lf 1532079) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 1859747) (lf 6241755211) (lf 139104597409980) (lf 133053121708086)) (node (lf 12685025453) (lf 52232775721031) (lf 3375425) (lf 136355683172466))) (node (node (lf 13624254603) (lf 450601) (lf 136904835915977) (lf 3506559)) (node (lf 1269787) (lf 1745101) (lf 1666395090623021106) (lf 128653464518686)) (node (lf 88859811084653856798556166) (lf 13893181585) (lf 3227907) (lf 14630469699)) (node (lf 3288719405) (lf 1794139) (lf 3490127) (lf 3288719405))) (node (node (lf 5301985287) (lf 1414163272302936090) (lf 130307900137643) (lf 131951059927056)) (node (lf 120407194820755) (lf 127008023109831) (lf 136905641320661) (lf 14631067738)) (node (lf 860201) (lf 50033618214931) (lf 3490079) (lf 119861129461846)) (node (lf 1080961229026295952) (lf 68725718605853) (lf 3514795) (lf 1080961229026295952))) (node (node (lf 14161436819) (lf 33539064504349) (lf 139104396091627) (lf 126454038577176)) (node (lf 1302679) (lf 58829979639883) (lf 8121131097) (lf 11677769774)) (node (lf 129204227498123) (lf 1089988771796639890) (lf 3211569) (lf 15704342629)) (node (lf 133602810945683) (lf 133056343859362) (lf 3244397) (lf 133602810945683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19323d2c3750759 0x10423d3c1d3038e 0x104a3d4c2af056a 0xcca3d5c111022e) (w 0x1e9c25247ad85e6 0x1ec631b85e68f5f 0x167c2acc6370ab1 0x1ed631b859e8f67)) (q (w 0x16923dbc0d301f1 0x189c30445a58a9e 0xfec20f46098c4a 0x1ee621585028c4b) (w 0x1eee2a886350a55 0x188a3dec6370c69 0x10ac3dc84110f62 0x164631b85908f7f))) (q (q (w 0x4842d785dd0ad5 0x152c2f647c18572 0x188a3e2c4170f87 0x1ef63dc852b0f7a) (w 0xcca3e3c30f0799 0x58c22747c98586 0x1f3617083328f97 0xb023e7c6370c09)) (q (w 0x158219fc339067e 0x4dc0d947d18a9e 0x1f5631f852a8fa7 0x1584295854f0c81) (w 0x1f5e13d86a08ac3 0x1eba3ecc3110665 0x140425247af8856 0x47410280108fb7)))) (q (q (q (w 0x158c3148580840b 0xeca2c0c12103ee 0x1f3c2f347dd85e6 0x167a3efc49d0bcf) (w 0x18842d647e18b22 0xf8e1f182b90bb6 0x16f22edc6db0021 0x1f9631e87e38c1a)) (q (w 0x16222dfc5df0b7d 0x18c42d045498a92 0x1ae22c4c2ad0c5e 0x18dc2e947e787ca) (w 0x16662a685988ba7 0x156c2c9c6310b25 0x16662cc85d68fd3 0x18b236fc6df0021))) (q (q (w 0xf943b647eb8ba6 0x1bc400847ed8ef6 0x1fbe31d852a8de3 0x15ea3f8c30707a5) (w 0xcd4160457b8a96 0x1b1c1f6876c8fe7 0x1ad41f6874c8feb 0xfbc1f586b68fef)) (q (w 0x18ac2d547f78fee 0x172a2d5c2b90ba2 0x15762ae85d18c4e 0x422e3c6370b8d) (w 0x153c2be46cf8d9e 0x1fe6121876a8afb 0x18c431747fb8e26 0x15362a6855e8ffb))))) (q (q (q (q (w 0x4842c6862b0ac9 0x163636d812c8abf 0x15b236dc5a90571 0xf4a2a3c1210a8e) (w 0x1e41e8456d8622 0x200626e85088fff 0x42401c3770761 0xfec232480580f6)) (q (w 0x202631885d4900f 0x14d436245c98b92 0x20361a382c09017 0x142c407c4e90886) (w 0x1d8a409c5091023 0x1bea40ac7670872 0x1ab240bc6ad07da 0x1ada40cc6f907de))) (q (q (w 0xfa43af47e78fce 0xf323f3c7e707da 0x524212481b8622 0x9f413d86a6903b) (w 0xab43da8634903f 0x208614687b58a56 0x208e397827b0d39 0x2096347828d0e15)) (q (w 0x209e36283e90ef1 0x1d6a414c42b0829 0x1daa415c6c507de 0x93a3b5c6c507da) (w 0x422afc7850abe 0x1b5c008482d8d96 0x20be1f986be8daf 0xdb41d848318d86)))) (q (q (q (w 0x12b417b844c9067 0x1af4061869c889b 0x177c31f48358e5e 0x20de2a5860a8c7f) (w 0x20e602184670801 0x20ee0cc81a308cd 0x17da41ec32b092d 0x5bc12f483f8c6e)) (q (w 0x189c30a48418506 0x17da421c5950c2b 0x1f3e24f85f78f9e 0x1814308c6370c21) (w 0x211e3148538908b 0x212609080030ac6 0x1b12425c16902e2 0x18c4309484d89a6))) (q (q (w 0x184c31885e8909f 0x184e12187948bd3 0xa426c84d0d8d 0xbaa29cc53b0a72) (w 0x1ff4303453b85e6 0x214626984bc8c0f 0xc4429dc53b0665 0x904121868690a7)) (q (w 0x1f863f0825e90ab 0x215e39b816f0e11 0xb0242cc2430de5 0x153c2cd433d867a) (w 0x216e18787cc8a9f 0xffa42ec137082d 0x10c23443ff823e 0xc3c199485f8082)))))) (q (q (q (q (q (w 0x218e23f846490c3 0x14722a5c54b0b45 0x152c305486589a2 0x219e13a85208a97) (w 0x12fa434c47f0a39 0x27c1d7486b83de 0x12e4235886490db 0x21c607283d090df)) (q (w 0x14722fdc60d0bf5 0x972439c5230446 0x18c42fc487583de 0x21de1c9837e8bf3) (w 0x21e613a846b0a45 0x115243dc54f04b5 0x18a42e0487d88d6 0x1fb406f86f08b83))) (q (q (w 0x21fe18783d48fdb 0x197a440c4e90a41 0x71c441c705038a 0x1e9c44148858352) (w 0x221e236851a9107 0xf52444c2d50765 0x11b4251488b86ea 0x223e31385ea911b)) (q (w 0xec2448c2df0665 0x4ac0f04893814e 0x225617083b483c3 0x77244bc2f30581) (w 0xeb20eec1df024e 0x21bc22a41df8662 0x10a4268850490df 0x226e214850a9133)))) (q (q (q (w 0x14a425285e70829 0x22762fd84588bcf 0x1fca44fc14f0841 0x67441e47f38676) (w 0x42450c46308d2 0x18b428d466d8cda 0x181425148a38aa2 0x211c2d445518aa2)) (q (w 0x21222d4c2b90006 0xb02423c1e503da 0xf9c38848a5869a 0xf9c33d48a78e2a) (w 0x10a428348a98cee 0x22ae13a85228a0f 0x22b637c83eb0df5 0x1bf2457c54f04b9))) (q (q (w 0x19ea458c6fb07ca 0x19ba459c67907ca 0xec245ac6f30482 0xc2c1e948b786ea) (w 0x22ee1b783d09173 0x1bcc45ec04f0c9d 0xc940ca87c0917f 0x146c123824b0722)) (q (w 0x18b407680ef0a32 0x117424940ed8aae 0x147426483290346 0x22c07c40ef8a42) (w 0x804267419587da 0xe4620e83fe864b 0x18e22abc6310ab5 0x14ac1e288c19012))))) (q (q (q (q (w 0xbf418085a89187 0xa3406280ec918b 0xbcc21240ed8a6a 0xfec26448c785ee) (w 0x232e3f4825e9193 0x233629081a30a39 0xf441e680430631 0xaf40858354919f)) (q (w 0x95c25f48d1857e 0x11b422a425788b6 0x155e2ab85d491a7 0xd661af83590b51) (w 0x105c208842f0279 0x16a631e852a86bf 0x17b62f688d58c1a 0x150c2ee857306be))) (q (q (w 0xb241f780970006 0xd641d480910602 0x105c2088017085a 0x18ec31385cb0bd6) (w 0xbf418082c907de 0xd7e1a388a485fb 0x16ea452c0c301f1 0xc18285450b3a)) (q (w 0x235e2428462860b 0x120c22748d98612 0x236e27384df025a 0x14b4382847f0e15) (w 0x10f421048dd8a66 0x1a3a470c14511bf 0x145c1ef827501e6 0x18fc2e748e38a2a)))) (q (q (q (w 0x1eda31fc3a70a56 0x18e429548e58ac2 0x18bc318863891cf 0x16c415c48e98a56) (w 0x23ae31685168b63 0x51c46f48ed8c6e 0x10820a3c12d092e 0x236c20f88df804e)) (q (w 0x139c2718147024e 0x23be15f83fb0992 0x1042478c56101f1 0x1c1421585ed8bda) (w 0x23d626f850891e7 0xfc43efc7df0821 0x125c215819d08d2 0xeb416183410e0a))) (q (q (w 0x1c0415f846b09c6 0x1c1421587de91ef 0xfc41d682c30682 0x23d438488f70992) (w 0x141247bc70108d6 0x9f437a48f98952 0x23dc175833291f7 0x173e2ef85ce85d7)) (q (w 0x228a31fc0990c7d 0x14ac37a863504fa 0x812451c6ad0542 0xf7c34748f78306) (w 0x1ab4451810111fb 0x11ac271870b0c7e 0x18fe37c82c907ce 0x14ac31a827d11d9))))))) (q (q (q (q (q (q (w 0x1c2c14e88a38dea 0xf9c23584d109c6 0x1c02476c6fd0df2 0x9f445748f391e6) (w 0x14ac356864101a6 0x11fc38588ff854a 0x78c10086f511e6 0x23b426484cd07e2)) (q (w 0x1c2416483e710b2 0xba41d686fb11ea 0x1c0437e82eb0df2 0x11a41f885ec85d7) (w 0x1c1424b842b033a 0x3b22f6c4e3057e 0x1a3c31a83df0c6e 0x40c084852b0d5a))) (q (q (w 0x1b2437b84e30e16 0x3b637c83e70dfe 0x1934476c0510d59 0x1be4086810311e7) (w 0x240e2a786409203 0xbaa482c52b04c2 0xc4c00842eb879a 0xeb41d882e900ee)) (q (w 0x242615086ac920f 0xf7c31b862d0a29 0x3cc295868f0c6a 0x125c03d81a3034a) (w 0x1b2c18983410022 0x238a31bc70b08d6 0xc5c01f804311d2 0x11ac37e88b10c6e)))) (q (q (q (w 0xe5c26884cf057e 0x117426484e30e16 0xc5440283d08c6f 0x1b2c26789070c6e) (w 0x1272175c2eb08ba 0x1c1421587b90c12 0x169c2c546378e02 0xeb401283b08b17)) (q (w 0x11ac1a08636920f 0x18de26f870909a2 0xa94485c35311e5 0x18dc37c82c90bda) (w 0x243638084df0e12 0x80610088ff0de9 0x22c448684cd03c6 0xbac37e89070df6))) (q (q (w 0x1c0431b863e921b 0x220c2a886348c6f 0xd041a187050a56 0x1424384455188d6) (w 0x2434379863710b2 0xbac37e89070df6 0xd043e485ec8c6b 0x19bc07684df0e12)) (q (w 0x137c38483bb0772 0xeec480866e81db 0x3b42a885090e12 0x1c0417589070df6) (w 0xbac48388b10c6a 0xa8447d40ed8dfa 0x34c45745518d5a 0xa9429586ad0c82))))) (q (q (q (q (w 0x98c10e86f5040e 0x78c365852104ea 0x138c26680070bdb 0x1c2c48388b105d6) (w 0x3b637e82eb01da 0x1c2c458820110b1 0x138c0f189070e12 0x117426484cf09be)) (q (w 0x3b617586fd01da 0x3b2100c28304b9 0x9b44514635879a 0x138c483870b115a) (w 0x132426788bb09a2 0x3b431a845d061e 0x612076c2eb08d6 0x2384103426d84e2))) (q (q (w 0x67447b8497025a 0x8c437942eb87f6 0x108411b814e88bb 0x117231ac3fb11b6) (w 0x10f42108235025e 0x161c31a8127092e 0x10c471862f0c62 0x441758469007e)) (q (w 0x11ac1d8808300ee 0x134436588ef057e 0x133c0f1839709ce 0xfec26484e30e16) (w 0x80c00842eb81da 0x1084173814f0626 0x67446d8469083e 0xb9a22ec3fb024e)))) (q (q (q (w 0x4b421e841f0682 0x1bf4175845d092e 0x139c36588ef057e 0xfec26484e3099e) (w 0x10c40242eb81da 0x133c17588bb079a 0x1b2c07683fb11de 0x237447a870881db)) (q (w 0xba41d640ed81da 0x40435642eb920e 0xcac160445d8d1e 0x9b2076c0ed0b0f) (w 0x40c356426d8082 0x18d61c985088c5f 0x1274305c8d50c15 0x18fe04c80f88c6f))) (q (q (w 0xb02402c36b0b0d 0x3b419588a38c6a 0x1c142158636915f 0xdbc1b588b108d6) (w 0x2374076832b0582 0x235638088af0e12 0xeec028862f0cdd 0x18ec31385cb0746)) (q (w 0xd4c164864d0a56 0x22c437d83410df2 0x1204160836f06d6 0x22bc38488dd11aa) (w 0x18be38080ed06ae 0xf2a46ac42b0821 0x25c04888c501ee 0x189c2ea85cb0752)))))) (q (q (q (q (q (w 0x175631c863b0c62 0x11a2318c4410a15 0x5142104639830a 0x9b41e948c58882) (w 0xb04194848908d2 0xae2136c3fb06de 0xc4c17345ad8b5a 0x107c21080270022)) (q (w 0x49c0ce844f08d2 0x108401382e691b7 0x109a477c41f11c7 0x1f2c21348fb85c6) (w 0x201407647cb883e 0x132c2f684969203 0xafc1b9839311b6 0x22c407686cb0b0e))) (q (q (w 0x18bc1fd8901077e 0x113c46f48db915e 0x13dc02081290022 0x1214265846907a6) (w 0xdec160826d0652 0x1f2c46d86fd06de 0xfec07686cb115e 0x10e4282426d8c5e)) (q (w 0x18e618b8638915f 0x14173814f084d 0x4b40fd81fd0c72 0xd041fd88ef087a) (w 0xdbc1b583930996 0x9b424184810582 0x18bc1fd80ed0d96 0xb041c9850484db)))) (q (q (q (w 0x14bc38284810872 0x237438488010e16 0x3b6076862f04da 0x96c13080d30aa1) (w 0x9b626e851c84c3 0x1c2a2a8c7f305d5 0x18e6297862f84da 0x142246dc1011049)) (q (w 0xa8437a48dd89a2 0x26411786ad04c2 0x10b409d83590752 0xfc40b28411082e) (w 0xbec180846308ce 0x172c2f585bd065e 0x169c313860d0b36 0x14ac320863b0c7a))) (q (q (w 0xc7437f86c90dee 0xb2445686f30582 0x154437d87f30df2 0x1c0407687050c72) (w 0xc7618583cc8277 0xb0409d88df8dfa 0xbf209dc0ed0c5e 0x16f4267832f07e2)) (q (w 0x18f447f860d03c6 0xa7429586ad0dea 0x1bfc36486f7054a 0xb24456813b044e) (w 0x154437d87f30df2 0x1c0407687050c72 0x3b431782c111be 0xae62d782b88277))))) (q (q (q (q (w 0x1324267822109ed 0x16be30587ae85fb 0x1c2429985bd8692 0x18be2a582ac8c1b) (w 0xc742a888b10c19 0x1c1409d82c10e02 0x105c0ac84368277 0x203409d41598822)) (q (w 0x9ac13086f48277 0x175a130c1e302ca 0x23d409d45518bbe 0x177e48486f48baf) (w 0x1c02306c9030a55 0xd0c2d7c7050b5e 0x19ba406c3410c7b 0x23fe08688df849a))) (q (q (w 0x240e15f890186aa 0x1ab4484c2a510b1 0x1934487c051121b 0x1be4488c90306a6) (w 0x175c384880d1227 0xfa437e49158276 0x3fc19886ad079a 0x245e1d883ad05d6)) (q (w 0x245c45887c71159 0x3242ef4915922a 0x183412e45df818a 0x245e28e870a8c1b) (w 0x11942318045062d 0x246e271851c9233 0x1c2448a852d0e16 0x4ee076813b0bae)))) (q (q (q (w 0x175e29588c1078d 0x23ba460c2c9065d 0x6144838127089e 0xf4403d82710022) (w 0x227a138c045062e 0x6141018127089e 0x9c417182050022 0x132415f84df0f96)) (q (w 0x612138c045099e 0x23ca133c2670332 0xc5c1e8835301fa 0x9c41a080450df2) (w 0xb02138c6cb057e 0x118c138889f864e 0x3b409d880707f6 0x9c616f83ac8277))) (q (q (w 0x16f23f2c7e50a55 0x38c47645bd87ce 0x18e4299870881c7 0x169c2cd82608c73) (w 0x1494385852b0c82 0x1194231804504ce 0x1bf407686cb098e 0x98609d82c10726)) (q (w 0x141415288590e11 0xbc42ea82678d5a 0x17ac1d184110852 0x14ac31d86270b96) (w 0x1bfc36486f70592 0x203438444c78e02 0xd5c26386f91146 0xe4c1c288b10df6)))))))) (q (q (q (q (q (q (q (w 0x132c37e83f10582 0x4ec160839304c2 0x47c1fe42619162 0x83608e820c87fb) (w 0x10020a7c119029d 0x4741054401823e 0x61608d81848417 0x83a0a8c11902a1)) (q (w 0x474104420f823a 0x81e08e82068413 0x1ee20bbc11302ed 0xac418144c78a66) (w 0x5e608981788607 0x10da21ac4050869 0x102426d4437880a 0x136620484d889b7))) (q (q (w 0x7da0fcc11503f1 0x4540fa41f7822a 0x4f6088813c83eb 0x11ea23ec40708f9) (w 0xacc1b3447b880e 0xd8e159836286cf 0x5d21b2c2b306c9 0x4440a041758226)) (q (w 0x4fe088813e8283 0xb42169c2af05a5 0x45c1fb42d1855e 0xfd608b83f487ef) (w 0x20ca1fcc11707f1 0xfa43db4525813e 0x169e29987be8b37 0x16022e5c7ed0fe9)))) (q (q (q (w 0x1bac2af4581822a 0xc1615883048abf 0x212a2eac11f1071 0xacc1ac45eb8226) (w 0x189e298882086b3 0xa0a3c009028d 0x151400145438a86 0x14f629e80028a8b)) (q (w 0xa29fc53f0005 0x158c09040038a82 0x158e2b281208a83 0x4822b2c5670241) (w 0x15ac09045678ad2 0x14ae320852a8243 0x15ba2b4c6290bc1 0x18a42ba456b8c52))) (q (q (w 0x14f6315853c8adf 0x14fa2b1c62b0ac5 0x18842b2453f8c42 0x15d631085ac8acb) (w 0x159a001c6030005 0x17742da45678c06 0x150e2ee85428b5b 0x151215cc5dd0571)) (q (w 0x46400845458b3a 0x49609280108233 0x4208fc11f0021 0x474008411b8236) (w 0x48e0918010823b 0x422cec6d30021 0x1b9c00845b58d56 0x178637680108bbb))))) (q (q (q (q (w 0x4b2008c64b0021 0x3409640098012 0x3e007812c801b 0xfd2096c2b507ed) (w 0xad41fc43f5856a 0x4b6201812c87ef 0xfda1fac40307e9 0xfb431f43f78806)) (q (w 0x180e29987ae87f3 0x9822eac0410ba9 0x1c2c1b5836f0a62 0x4ec16083930a3a) (w 0xc9c231426181da 0xedc15c44c18982 0x14413343b98772 0xd1c32685090892))) (q (q (w 0x8ec37942678692 0x188619a86f88893 0x1302133c26104ce 0x99c09d826101da) (w 0x99e1f3862084c3 0x1c12260c5310e15 0x18ae31c8629868e 0xd0417185090f95)) (q (w 0xdcc1c983170236 0x18ee02282c106de 0x18ea31fc14d040d 0x118c09d8807064e) (w 0x3b613080ed07f6 0x245a130c2ff1181 0x10ac24e846b08da 0x1c2431dc0ed0e06)))) (q (q (q (w 0x1be2320c7051146 0x802325c34104c2 0xff426442018192 0x18f448146ab81da) (w 0x22c42d487e30c96 0x14b438086fd0df6 0x2ac42c463d8e16 0x18143dd83e90d5a)) (q (w 0x1c14215846d093a 0x18f41d882eb0682 0x137c38587090a5a 0xb0438086ab09c6) (w 0x18f607687030dfa 0x1ff424f82ab0a2d 0x1aae2d488e7106e 0x1f8c41b864b0c81))) (q (q (w 0xe4c07687030b52 0x1c04160836b0df6 0x192e28e84c08c83 0x190429a88a30e11) (w 0x18f41b588b10dfa 0x3f440b463d8582 0x241c1a083430b5e 0x1c2c384811d0a5a)) (q (w 0x233c27184df0622 0x133c264807b079a 0xb0431e836f1176 0x4722d7c0ed07fa) (w 0x1c1231ec00d0012 0x16a441b83470c76 0x1c0437e85af04ce 0x1be231dc5090e12)))))) (q (q (q (q (q (w 0x1906356864d00a2 0x1fc1be88050c95 0xff426484cb057e 0x18ee2d7863b01da) (w 0xcd438285bd0df1 0x1bf43808709068e 0x182c25145bd8b5e 0x128a365c7a70c97)) (q (w 0x1b2a369c2ad0a96 0x1c1437c846d07ce 0x1c2c1a48347066a 0x1bf42d785bd09ba) (w 0x16f631d80ed0e06 0x1b9e35682a50de5 0x16bc38485330c51 0x18a426e84c08c53))) (q (q (w 0x18a62a185848983 0x130631d84c10b79 0x9722dec27d04b9 0x1bb613d863b8186) (w 0x1be43d7c0fd11d9 0xc9c19a864d07a6 0x13062d784c10692 0x133a2d7c32b0c55)) (q (w 0x1c22315c4cb0726 0x138c26f870b0a5a 0x1ee60e984a28f6f 0x193423687bb0c0a) (w 0x5d23dfc3430e0a 0x14e41e580d581aa 0xae436d83590af2 0xb1423a84730062)))) (q (q (q (w 0xcbc22a845b0596 0x1f543f185fb0aa2 0x1b2437b86ff0b52 0x2ba1acc2ff07e2) (w 0x241c05d823501fe 0x147205dc0730762 0x16a438585fb10fa 0xe6405d86fb06b2)) (q (w 0x133417f83f1070a 0x1c2419689108177 0x233c37e80bb09be 0x3b41608703065a) (w 0xd6623687b88177 0x1eec2f686050e16 0xd0c03987050c9a 0x1c0c26683990682))) (q (q (w 0x2ec37c82c101da 0x234c2fd85a88733 0x11ce1a087030e0a 0x11cc385834101dd) (w 0xe6437e83cd05f6 0x2ec37c83f101da 0xd043df870a81df 0x2ec37c80ef09c6)) (q (w 0x2ee07682c10e06 0x1c22077c7e5065d 0x2ec26484df1226 0xd043df43998582) (w 0x1324271870b0732 0x3b416087030176 0x15e406a85388177 0x63419182b90db6))))) (q (q (q (q (w 0xf2c01882cb058a 0xcbc22a845b078a 0x1f543f185fb0aa2 0x1b2437b86ff0b52) (w 0xd6438240d585fe 0xd6638187bb0c0a 0x147429081a30925 0x31c066845c8733)) (q (w 0x178c165802f0a86 0x1544096832f0796 0x16a43ea80d50fc6 0x1be417f86c90dee) (w 0xe142058703095e 0xd6438540c78df6 0xd041a183990c9a 0xdac1c986fd018e))) (q (q (w 0xb0405d835706de 0x1bf205dc0ed0982 0x22b41f3836b119e 0x3f41e840c78df2) (w 0x9c4458881701ab 0xdbc1b588b0825b 0x3b405d80c7025a 0x128a05dc2c10982)) (q (w 0x151a063c3430f4e 0x2094156412d8516 0xf221acc7a70597 0xf7c064851b0fd6) (w 0x137c457445d8506 0x17b613e862e88e7 0x128a317c36b04e1 0x146c3d38633106e)))) (q (q (q (w 0x23f428788db020a 0x1c1423688ed0202 0x2ec1a483470c9a 0x2ec31080ed0e06) (w 0x18ce2a285e48c43 0x1712303c6070a2d 0x2441646db8a8a 0x13323dcc00d001e)) (q (w 0x92c42447bf86ae 0x12c04882850512 0x167c07c82ad002a 0x220c3ea87bb0a9a) (w 0xa26195826c850b 0x1c1413a87a70f69 0xd2419583470a46 0x188605d86210e16))) (q (q (w 0x19c10984330b01 0x188c1d285030456 0x14043ea85cf0f76 0x148c268827504ba) (w 0x11b4238870b0a3a 0x164c30284a3094a 0x38c37a88e70f76 0x1c0c25786ff0f4e)) (q (w 0x193431086fd01da 0x11b432540e3817e 0xdd407186fa8867 0xf4c38286f906ae) (w 0xcac1a38335079a 0x188437e8349064e 0x1ed2071c7090176 0x35c35645019106))))))) (q (q (q (q (q (q (w 0x2fc1568195104a 0x19bc08482ca81af 0x183c2d287d101ae 0x1c14441846d0946) (w 0xd24193834707a6 0x140206bc70b0e06 0xb2e0828101104a 0x192e05f835707a1)) (q (w 0x1ab40458195074a 0x1f542a685cf0596 0x1f9614e86f48597 0xdd43f6c3270799) (w 0x15862b08194900b 0x201437d828901ad 0x3b431086fd01c6 0x99c37e40d78176))) (q (q (w 0xf341ba88ac81c7 0x35c0718327066a 0x124431c40bb8176 0x1edc07687050732) (w 0x1c2206bc0bb0582 0x35c23980e38a6a 0x16bc26080bb0582 0x20c47840bb8176)) (q (w 0x17241d240d78762 0xd741dd808b078e 0x80425a83c681db 0x18b42c988090a32) (w 0x32414187bb11ce 0xa2608488de84cf 0x1ab433780c501d9 0x2162076c105021a)))) (q (q (q (w 0x1694156827b0fca 0x177c1e387a70bb2 0xd74144868f01da 0x3b605d87070e0a) (w 0x1ab433780c50ac1 0x11ce1aa8105021a 0xc12260c29d10b1 0x229404880970096)) (q (w 0x16bc0f786e68b5f 0x16442e9825d0796 0x9ec156859f0ab2 0x177c26086f50f4e) (w 0x11cc19683430c9a 0xa2434780ed07ba 0xd7422887050d92 0x3b638480bb0e0e))) (q (q (w 0x1482260c46b08c5 0x162428c45af8726 0x162626983df051a 0xec406b80ff0d59) (w 0x148413a87b481af 0x162438580d70726 0xd0c38285df0f4e 0x35c144868e81af)) (q (w 0x1c1c38482c11202 0x35e07686fb0176 0x3b6234819d092d 0xb7c3e545c988c6) (w 0x162447f87a68ba7 0x11ac455870a8b13 0xd0c06385890a02 0x1c14144868f08e6))))) (q (q (q (q (w 0x2ec38387bb0c0a 0x180c2e9870088e7 0x11cc37d89010686 0x1eec30284010e0a) (w 0x35e05d80d70e12 0x18141568879018d 0xd0c3d387bb0b3e 0x162623f891888e7)) (q (w 0xd0437c810311d9 0xfd22e9c3530c9a 0x174c46f45d98c66 0xa7404486f28ba7) (w 0x1c242e980d68bbf 0x188618783d281af 0x1bfc1e880bf0509 0x18ce32686c90dee))) (q (q (w 0x176231cc28d0a01 0x12e404b80910096 0x129c05f84fb01f2 0x184441b83d30c06) (w 0x168c228830f0ab2 0x11ac15684930b3e 0x148428e82750346 0xd5c1c986390e16)) (q (w 0xd54356868f0c66 0x40c08487a70c9a 0x1bdc1dd866f021a 0x2ec38382c10d92) (w 0x1d441640978e0a 0xf4402183b1120e 0xb04253c369079a 0x1ab4142868e89f7)))) (q (q (q (w 0x1bdc37f81030212 0xb2a142c64d0d92 0x2fc142866f08e6 0xa161a1870507a2) (w 0xc3c2e387c90745 0x68c15684930b3e 0x1c2c290851d04ea 0x1a3c1a187a70c72)) (q (w 0x1c1414283570512 0x25c48082850726 0x1c2416084fb0df6 0x1c242e980d70dfa) (w 0x35e1f4890c812f 0x1bf2142c0ff0765 0x129c45640d781ae 0x21b4051882c8597))) (q (q (w 0x237c0818817075e 0xf4402182cb0662 0x205a165c0d7079a 0x35c16583691212) (w 0x25e38482c1012e 0x35e23c84770f81 0x99c47885df0de9 0x1ab433780c507be)) (q (w 0x2344082810d0d1e 0xb0405d870706aa 0x99c1a9864084cf 0xa9445a42678dfa) (w 0x99e13382cb8206 0x1c2a1d7c4e90a11 0xb0404b83af04ce 0x11ce165890a84cf)))))) (q (q (q (q (q (w 0x18143d3889b0949 0xd041a187050f76 0xe62133c09704ce 0x1f9445a44fb89d2) (w 0x1ab433785610186 0x2344082810d0d1e 0xf4a2b0c2c106aa 0x174e17d85c7817e)) (q (w 0x15822ecc2cb0d59 0x99c25386fb08e6 0x1f1a239c6f90582 0x13a428e45618c6a) (w 0x11ac236870b0bbf 0x1c0c3dd8605018e 0x11cc1a087050ac2 0x25e04b82c104ce))) (q (q (w 0x31e1ab82fb0799 0x1762133c30f0b91 0x205a239c6fd07d2 0x11cc16084a70596) (w 0xf7c1e34097812e 0x88c29142cb818a 0x148c11184f288e7 0xbfc46142238a3a)) (q (w 0x17662a38600894f 0xecc1d680790701 0x11ea31cc2d90c67 0xaf431c447b8bfe) (w 0x19061f884ba8c73 0xeca347c2d9083d 0xbdc25646e7814a 0x1bd61b583b08de7)))) (q (q (q (w 0x118a3dbc3fb05f9 0xdac26447c987f6 0x542a247e589c6 0x482406c32f0066) (w 0xca418c48218496 0x209611581f48633 0x20b6240830b08c5 0x115241cc2c30765)) (q (w 0x17d2425c323063e 0xaf409d48598a8e 0x36c445413b8f6e 0xf4c02084688f6f) (w 0x108243ec31510db 0x148a451c42705ea 0xb941d948ab84ca 0x22c616d82c0915b))) (q (q (w 0xdfa45ac2f30759 0xc741bfc3d300fa 0xd7a460c2bf0616 0x1ed2461c0bb057a) (w 0x2c1be48db84fa 0xd1c04b48df862e 0x23fc1ac48ed869a 0x11dc24e42898512)) (q (w 0x23b4144870486b3 0xa26384852b0b4a 0xf4a479c3570979 0xafc11148fd85f6) (w 0xcac11148ff8656 0x240e15f82891203 0x25a245c48b0445 0x243c38449039206))))) (q (q (q (q (w 0x240e481834f0c9a 0x240a484c1d30949 0x9d428048c39186 0xd3c365846b0a46) (w 0x1c1448180bb0512 0x10fc28542899186 0x15942bb81768a03 0x230e013814e8d97)) (q (w 0xf4c1ab82fb10dd 0x230c20f486f87a2 0x2441d448c38842 0x1204231490386c2) (w 0x243621f841e9217 0x22b2347c43f0d1d 0x110c285490f815a 0xdfe1bf83cc9223))) (q (q (w 0x20ee243883b0a45 0xab2489c4850581 0xe4c467491584fa 0x24760f1823a922f) (w 0x247e09e85430ae5 0x148a46bc30b11ad 0xa3c29049218522 0x1214455492389d6)) (q (w 0xbdc28549259172 0x15042b78174924f 0x24a6493809682eb 0xc9c32687af07a5) (w 0x12e237ec6fd0692 0x24a23d7c7ef0c2a 0x105237ec2890dfa 0x1ee2494c5050852)))) (q (q (q (w 0x1412495c4eb0c62 0x1114285492d89d2 0xaf415f8096925f 0xea4033880c9263) (w 0x178c2f282b9058a 0x8bc180891e8bc7 0xcbc03381550036 0xfd416483a9082a)) (q (w 0x144425c84bd0bc6 0x1bfc1eb84a5093a 0xd641ae86c90dee 0xb1400a83a88037) (w 0x7342a080d70a72 0x1ac252849d03a2 0x12e425f84d509ae 0x1bdc37f846307e2))) (q (q (w 0xbec1e380370d92 0x25c195835d078a 0x185400d85510a02 0x16fc2e787ef111e) (w 0x10a43dd86050faa 0x1c2c47687050a16 0x1c1c37e84510512 0xffc260849c806f)) (q (w 0x6c1e282fb006e 0x173c2a8888f0c2a 0x1f543f786050b7e 0x142c38284290f76) (w 0x1c2c144845111da 0x6e37e870706ba 0x118a01bc5ed0949 0x25c19583270832))))))))) (q (q (q (q (q (q (q (q (w 0x1bf41df863305ea 0x6c37d89310a16 0x4a427a40d78512 0x35c0aac5090896) (w 0x142c31982f511da 0x1bf41df801b0df6 0x119200dc9310512 0x24ac25c819907e2)) (q (w 0x1214291851d09a2 0xfc448c40d7812e 0x134449584b9090e 0x35c15d843f0a0a) (w 0xefc19687ef0c2a 0x1c1c1ae801b0512 0x13ac28440d78dfa 0x25c22387b8858b))) (q (q (w 0x1122180c485090e 0x134425e81e3045e 0xc0428e812f0106 0x10a420a835d058a) (w 0x223c30a83a90a16 0xb243ea87ef0b9e 0x1bf41ae80d70e02 0x6e00d82890e0e)) (q (w 0x19343dd86051211 0x25e04b87050692 0x18cc21482f511da 0x1bec49886fd077e) (w 0x142c144401b8036 0x11b431b401b8036 0xb2431986fa81af 0x10fc04b43018586)))) (q (q (q (w 0x142c14484290872 0xc0407740978512 0xbfc49880970e02 0x1bf41df801b0e06) (w 0x25e31888c28037 0xf32077c37b099d 0x123428f43018652 0x6c17b80ba86b3)) (q (w 0xdfa00dc2890a16 0x107a05dc267057e 0xc1c1bf428985be 0x11260ce8184888f) (w 0x15fa225c4ed0a11 0x136a260c1d50ac6 0x85e25c84bf042e 0xb02288c3930f8d))) (q (q (w 0xafc22344fb89f6 0x177e2ef82c0888f 0x18ca05dc30f0175 0x242a2f1c2bd05aa) (w 0x134c28c45ed8612 0x7340e885468c6f 0x1b2610985808c9b 0x224a37ec3730581)) (q (w 0x137c26446ff86f2 0xdec07283d48e03 0xcf619b833c8e07 0x81a3dcc0990b35) (w 0x160c0fa480d843a 0x23b617183329127 0x109247dc14d11f5 0x122a485c14d05c6))))) (q (q (q (q (w 0xb5c486448b857e 0x247e13d825e921b 0xe92495c2bf0925 0x24c43f9493386ba) (w 0x14c400dc01b0df2 0x14dc38246f98e16 0x204c07147058036 0x6e00d86f90e0a)) (q (w 0xf1a071c54f04bd 0xfec3e546f98192 0x8c03c81188e0b 0x24d618788ec8e17) (w 0x5e249bc2e10765 0x1c8249cc5410ade 0xfec234493b849a 0x152e2a5888c927b))) (q (q (w 0x75249fc0610e21 0x7562b1857f00a2 0x15fe06580cf0a89 0x25060df81c10a81) (w 0x1f8613e87e11229 0x34606680d10a85 0x250e0df81c10241 0x1b3a4a2c0510c9d)) (q (w 0x251e004800f001a 0xc124a4c0510e21 0x12bc1c8494b8066 0xf4c03e83cc8723) (w 0x253e0a18420929b 0x3b63e483fb01d9 0x25460fe84e10995 0x21ba4a9c2830d15)))) (q (q (q (w 0x12ea437c5f9109e 0x554285495583de 0x2116422849c82ab 0x6ea2f4c5e90971) (w 0xa5c093819f02a2 0xeb438583b292af 0x104c0d584568e17 0x20dc3e185fb093e)) (q (w 0x1dc08e49598a52 0x2576110820692b7 0x133a4afc4cf0992 0x884267496186ea) (w 0x21224b1c3750992 0x81c26749658316 0x24524b1c37512c6 0x53a2a5c1d30a96))) (q (q (w 0x53e20f842702c6 0x1126234844908c5 0xb024b3c2df084d 0xb7c0a7496985b2) (w 0x25b6187846892d7 0x4ce09c81331091 0x127a09cc3f30971 0x142421484d10c0e)) (q (w 0x15bc2a046078a16 0x25c642784bc92df 0xeca4b9c57d0365 0x100c424497585be) (w 0x6940234977856a 0x71448a4047833a 0x25ee45d82c092f3 0x7960f2828104b5)))))) (q (q (q (q (q (w 0x1f9c08182411165 0xa0415287148503 0x14ea140c3e50fce 0x1dca459c0050626) (w 0xfcc25d497d87e6 0x1194194846892ff 0x14c03086468653 0x1ad402786529303)) (q (w 0x206400d49839302 0x261e04c83a4930b 0x1c9c35a80c30d29 0x1b0406186a09313) (w 0x120c232498b8e66 0x14173814e931b 0x71c250498f862e 0x264629b879c8943))) (q (q (w 0x14aa4c2c9831309 0x264e13e887b90f6 0x3c004800d0b69 0x12b41958494932b) (w 0x265e45182e6892b 0x13c24ccc3fb084d 0x11fc25644f18a46 0x267617f832e9337)) (q (w 0x147a1b6c36d0581 0xfcc38c499f89ba 0x1efe26887be9343 0x2ba4d1c46d0d7d) (w 0xb024d2c3b1120e 0x26521a4c349069e 0x5ec4c6434f833a 0x26a6215849e934f)))) (q (q (q (w 0xbcc20f49ab838e 0x130e26183fe935b 0x209610980671049 0x11ce23f847310d1) (w 0x6ea4d7c4390959 0x12b40cc898d0836 0x26c602180e88837 0x14724d9c47f0a3d)) (q (w 0xbfc1e449b589d6 0x26de1a882c08793 0x35a2f4c5e90821 0x5bc22b40d78a5e) (w 0xa7401b86b09373 0x14dc15186ad038e 0x137436384290d82 0x2c22446ad8a12))) (q (q (w 0x26ee0a28143040e 0x133c27088f7132a 0x26524dec3fb0992 0x270627089bf8c62) (w 0xc4c4e1c32b0f91 0x271440080ec938b 0x22bc03f85b50626 0xb8c1fd89c10996)) (q (w 0x16d418486fc9383 0x27040ce817f0f92 0x16d237ec2d705c6 0xca418982c106e6) (w 0xb8c1fd86fd08d2 0x110421046fd85ae 0x12244de89951383 0xb0419483090f92))))) (q (q (q (q (w 0x1bf426484df09c2 0x122616b82e307f6 0x3b237ec3091385 0x9d407949c38682) (w 0x32412d89c58d16 0x14cc47389050b26 0x1ac44e1847f0d82 0x59447b8041007a)) (q (w 0x16d418987c908d2 0xe541b986b90fce 0xfec31581e306de 0x10f44dd8420807b) (w 0x3b40ce88f7132a 0x26ee1fd87c908d2 0x132427384e30662 0x1bf4160862b007a))) (q (q (w 0xb8c16b84890d8a 0xb9a01ec3fb05be 0x50c45184898762 0xf41fd8995030a) (w 0xbd424446fd808a 0x1bf4093817b1186 0x1fc0ff820300ee 0x1bf601e83fb000e)) (q (w 0x270e09382a30309 0xf40228327062d 0x254e0798952938f 0x24142c980bf04b6) (w 0x26540cd819911ce 0x81c363852d1386 0x1324273839709c6 0x271c18582c106de)))) (q (q (q (w 0x16d417282dd0fee 0xf41fd86b10dfa 0x78c02281650d8a 0x1c1be419b84d6) (w 0xde42da46fd85ce 0xc2c37e437985ca 0xdec2da49c38582 0x270c15d82dd1232)) (q (w 0x66c267862b06f2 0xf41fd845f008a 0xdec18a85b48337 0x1dc24448df91be) (w 0x26342274489800e 0xb940a388ef024e 0x139c27184890b6a 0xf418a836f0992))) (q (q (w 0xbcc160862b08ca 0x12261fd819b0652 0x145428b83df1389 0xe5c29687bb0c5a) (w 0x1f9426486c709a2 0xfc02182e706d6 0x1ae418b83e7000a 0x11ac17982c10912)) (q (w 0xfec0cd84650652 0x66e362803d0d6a 0x1f9426484e71375 0xfec15f862b06d6) (w 0x1417385870913 0x14560cd87c9007a 0xde4244891305f9 0x66c3e483fb05ca))))))) (q (q (q (q (q (q (w 0x1bf424282fc8913 0x3b237ec3fb0582 0x244e15f87c90952 0xe8c2e688370939) (w 0xe5405e86690776 0x1b04264853306ae 0x1bf4489847f09c6 0xb9c2148021004a)) (q (w 0x145424486b711de 0xb0c1fd86b907ce 0x11ac362803d0d6a 0x51a010c19b0f92) (w 0xdbc26484e709c6 0xf41738587057e 0x66c23487c9033a 0x12220a3c02107f6))) (q (q (w 0x840a3888b0082 0xbcc1fd819b08d2 0x11a40ce89be8043 0xaec16e88df0f92) (w 0x138426f803d07f6 0x11041a741478042 0x270c47783290f92 0xfec1bc81470582)) (q (w 0x8427084df007a 0x108401389bc828f 0x1f240ce89950882 0x16d20cdc02107f6) (w 0x108446180270406 0xca4193819a869f 0x8427084df0582 0x254c28b419b87f6)))) (q (q (q (w 0x11ac0d281a30c5a 0x1b04232852f0f76 0x49c1a789a702f6 0x1cc35889bf07f6) (w 0x1fdc2da820500f6 0x66c21f82d905ba 0x13442708147099e 0x1b1c010803d07f6)) (q (w 0x820a3c0210a12 0x1404160419b8a12 0xca40cd84df034b 0x7ec462899502fe) (w 0xfec0108801028e 0x10fc14f80968337 0x81c47b83290582 0x141fd84df09c2))) (q (q (w 0x8440081470016 0x25e01085090336 0xca416082d911bd 0x51c002803d08d2) (w 0x18ac26780211002 0x26fa01ec3fb012e 0x132c270803d02fe 0x844008147012e)) (q (w 0x10ec160402187f6 0xaec076403d8902 0x25e272803d089e 0x7ec265862b09c2) (w 0x5fc3e4814f132a 0x58c00280450302 0x8431283fb084e 0x1fc0a585b4828f))))) (q (q (q (q (w 0x254426484cb030a 0x52c0c2419b89c2 0x132c03f81fd0b6a 0x139c04b42058992) (w 0x117c4ca819b040a 0xfec2138163033a 0x25e0a380210c4a 0x8160a4829d0309)) (q (w 0xb7635782430d89 0x51c095819b040a 0x66e1fd8021084e 0x53a102c1090d15) (w 0x13dc00384390d5a 0x26540bd839306fa 0x109c31281630336 0x16d21a7c3fb0042))) (q (q (w 0xe5603f83798c7e 0xb04185870b069d 0x132c31584f7087e 0x25c3e48147072a) (w 0x66c4ca850f02fa 0x18941fd842702c6 0x80c0a7434f8042 0xde62138379000e)) (q (w 0x1b1c0cc80970a45 0x5ec1bc84cf069e 0x66c4ca817d028e 0x18941fd842702c6) (w 0xbdc22740978042 0x58c400847f028f 0x11940108625084e 0x51a0bdc3fb012e)))) (q (q (q (w 0x84312842702c6 0x23d4160419b87f6 0xca40108625087e 0x66e0cd83fb012e) (w 0x3ca1a7c341131d 0x52c2da803f0086 0x1f9c22e868b069e 0x1ac41b5836f0d72)) (q (w 0x7f410e821f0992 0x18ac273852d03f6 0x263401e86c5132a 0x1b1c0cd84390876) (w 0x1894213816302f6 0x11a417d83290042 0xfec04b846508d6 0x26540ff862a807f))) (q (q (w 0x109c0b1898d007a 0x25c23280210c4a 0x1c1201ec03f07f6 0xb02079c2bd09be) (w 0x121c07982fd087e 0x1fc0ff84c9132a 0x84312842702c6 0xfec04b832908ca)) (q (w 0x13da01fc03d007e 0x125a079c995090e 0x10fc079812b09ca 0xfc265862b0582) (w 0x25c2328329007a 0x84312842702c6 0x8e41d9402187f6 0xa64095829a807b)))))) (q (q (q (q (q (w 0xfcc3e285a8807f 0x131403f820c812f 0xbd4175407f8442 0xd4c4c140f3875a) (w 0x8d44ae414b8682 0xdac1d884c900ee 0x111424a417b8c56 0xa7415286b08337)) (q (w 0x7f64a4864e83f7 0xcac29084ef0581 0x22fa0ffc12b107a 0xe6c140421f8686) (w 0xa6629889148503 0x18f214dc52f1119 0x14b431b42f5801e 0xde62978886869f))) (q (q (w 0x24ca1cac3ed130d 0xf9c13043e587ca 0xb2e1f482ca84c3 0x25da21dc3ed1205) (w 0x14cc4d54441822e 0x122629b854a88bb 0x1ef20cdc1270335 0x14bc01b44e58a66)) (q (w 0x4ce0888132806f 0x181a273c52d0d55 0x1c05a44ef8a5e 0x14c43f040b38166) (w 0x13de2988978816b 0x236a253c3e7094d 0x14c44c945158a62 0x14fc2a980628a97)))) (q (q (q (w 0x1400380e880c7 0x18941fd88e28aa7 0x181e1f984128b9b 0x18de21088a3089d) (w 0x18f63c7842b0f45 0x119423180450309 0x18fe2b8813c830b 0x1eb221ac8590869)) (q (w 0xca424b46ab861e 0xa5c29046ad88ca 0x3400785e08dfb 0x265c21347bd8012) (w 0x1da4269876c8f8b 0x216617f845a8fc3 0x2ba443c3930761 0x1fac28c40af80ea))) (q (q (w 0xd7425c42cb8596 0x123427883588973 0x34007811e86b3 0x3c08c47eb8012) (w 0x13d61c984f49117 0x241a446c18b02e9 0x3741e948c586ea 0x13c6278851e91b7)) (q (w 0x1484278892b09e5 0x238e42784ba91bf 0xf5247bc1c90c8d 0x5143e243d585f6) (w 0x14b4474834e828b 0xf1c3df8518869f 0x1f543dd85510c5a 0x23a616486b48f7f))))) (q (q (q (q (w 0x240e36180210d7d 0x244e00780090235 0x3c00680090dad 0x1d4c09b8710922b) (w 0x24ce1d782c09257 0x230a4a4c0c30d31 0x34c4a449518872 0x26404486789293)) (q (w 0x1c340b7871a92a7 0x324069868a92bb 0xf9c1f486b492ef 0x261e062869292f3) (w 0x19cc358808b0e51 0x19c40458712931f 0x22433f499392a6 0x25cc2954995826e))) (q (q (w 0x1c8409b878c92e7 0x269e1ba83d0932f 0x25924d5c52f0b51 0xab24b2c1b30062) (w 0x7b411849bb838e 0x97401a8176937b 0x86c09049bf84b6 0x18324e1c40902ae)) (q (w 0x271635b87f70186 0x271e29b85350f35 0xb2a4e4c46d1371 0xb2e14683df0a62) (w 0x1ada4e5c0770761 0x1bec4e6c655009e 0x4b6143812c939f 0x27463f380bb0fed)))) (q (q (q (w 0x187a4e9c03102f1 0x274c0d949d58c9a 0x86c4ea84d893a7 0x6cc00b814093ab) (w 0x275e06e86208283 0x5062a0856b0281 0x25322b5c5fb08ad 0x174c22d49d9861e)) (q (w 0x174e2c8883f04be 0x1fca4edc0cf0a71 0x1fdc3f389dd86de 0x50e0a189c093bf) (w 0x1d3223dc56508f5 0x1d7a4e0c65500a2 0x97c05f80d307a6 0x11844ef852b0a9e))) (q (q (w 0x9f429884cb099a 0x11863b281650d6e 0x19e406181090d2d 0x14ac2a7824104be) (w 0x59413e85310e26 0x1f9c28887f28ebf 0x11843af89e18fee 0x1fea230c7650d6e)) (q (w 0x27842a5475f8a12 0x11843b481ef0ebe 0x11863b281650e26 0x20544d7819d0929) (w 0x26aa24ac40b0ece 0x14aa4f0c46d0ad6 0x22bc3fd40e381c6 0x5944ef89e10ece)))))))) (q (q (q (q (q (q (q (w 0x133422883fd07e2 0x277e39484610996 0x1eec4f1c7f30fed 0x1d9c23685170c5a) (w 0x9f429889e586be 0x1ca423087fb09be 0x1f9a4efc9df09a2 0x152c22d84bf018e)) (q (w 0x18542cb85fb07e6 0x59413e825b0b2a 0x12540da84208b2b 0x3a20dac763102a) (w 0xf4c4a681090082 0x152c22c87e705f6 0x96c2cb85fb08da 0x1256394816504fa))) (q (q (w 0x114428785950369 0x90433c87fb092a 0x277c3b4840103de 0x1ca4389846108a2) (w 0xc261848466836b 0xb04241832708cd 0x137c22284430b1a 0x110e284850b09c2)) (q (w 0x15dc2098229137d 0x11e4232856507e2 0x153c3e1851708d6 0x1eec29585a90c5a) (w 0x8f411f827d0a62 0x134426f842913c6 0x110c3b385090a16 0x6a436c87610ec6)))) (q (q (q (w 0x1fdc3dd44438eca 0xb0428b890d0c5a 0x1424194862b09a2 0x110c40383fb08d6) (w 0x9f429887130ff6 0xc3c3f344438eca 0x18b43dd84458fee 0x1fec28484d10a2e)) (q (w 0xffc232846908d6 0x2742230c27d0a62 0x18443dd84bb07e2 0x12ec42189be892b) (w 0x11942b283f10aee 0x18b428b846b08f2 0x10e440a84d1092a 0x8fc11e850b0a12))) (q (q (w 0x1d84230840b0ff6 0x9f4298850f0db2 0x1c4c3b481ef0eca 0x1952221c1a90886) (w 0xd7c3b3446183a6 0x18ac26889e4892b 0x9f429883fd0996 0x122432a44cb88a2)) (q (w 0xd2432a45658686 0x205423684ef03a6 0x1fec284850b09be 0x110c13e84cb0816) (w 0x13542e183628997 0x34c25d84bf0ace 0x1834427816b0196 0x9f429888e70a96))))) (q (q (q (q (w 0xd042b287668b1b 0x8fc11e858d0fee 0x1b643b0876307e6 0x1c4c3b481ef0d6e) (w 0x163608686548acb 0x205423684ef03a6 0x1fec12086790a16 0x110c26585650816)) (q (w 0x1ca413e8713036a 0x90433c41b5854e 0x21fa265c7130887 0x25429c44ef81b2) (w 0x74c26f84948acb 0x1fec08686550a12 0x9742c8859f055a 0x132c08486970186))) (q (q (w 0x9f429881b503c6 0xaa24ac7290d6e 0x2f428682f9021a 0x1dc03981290442) (w 0x82426587fb000e 0xa9c0da8495041e 0x1ce21e899a8057 0xf420dac48d0a45)) (q (w 0x1fcc4e0420993ba 0x1db43af84e3021a 0x1c4c22186b70056 0x83e1c584da8057) (w 0xd0408684610ecd 0x16442cf89c5055a 0x7bc35b80c304ba 0xbe613d87130ed2)))) (q (q (q (w 0xd043a680510b19 0x1a5c17c85370ece 0x1ca401586b70212 0x87411085208057) (w 0xe2e26888f285f3 0xae389802b0885 0xaa221c4dd0a41 0x164443a402b854e)) (q (w 0xac15444618b3e 0x105c17784368057 0x40c33c44378826 0x132e38984958482) (w 0xae38984950055 0x159224ac0cb13b5 0x5bc43d44dd811e 0x12ec10784be8acb))) (q (q (w 0x15a430f83f5041f 0x150a2b4c5410a8e 0x6ca2c6c05b00aa 0x64c251416782ce) (w 0x264c35b4595831e 0x170e02986548b2f 0x1b66187886d0891 0x6860cb81a108cd)) (q (w 0x26da3afc1c70a29 0x1ac364434b8696 0x12fa3fdc25f04b6 0x20b42ef481587e6) (w 0x17662ec847c90f7 0x1ed243fc32108f9 0x180423e48f3838e 0x26e422d85470642)))))) (q (q (q (q (q (w 0x26de27585209337 0x151c4dfc5f5086d 0x271615287e69383 0x1d324e8c3310f95) (w 0x13c03086550686 0x277e44c851693b7 0x250a4f1c3530ecd 0x80c07749e58b1a)) (q (w 0xa8c4ed86fa81df 0xac4edc2a50d6e 0x27a607a814a93cf 0x26a24f5c8110a39) (w 0x1fda4f6c5350556 0x13a43f949ef854a 0x27ce1d787f293e3 0x7e24fac2430d21))) (q (q (w 0x13c36341f98c52 0xabc15983a88c53 0x45403581f893ef 0x27e6164885c83f3) (w 0x14224fdc23d0a81 0x67c4d744c5898a 0x13c32f49fd8346 0x2806027866493ff)) (q (w 0xef2501c04f0c89 0x16c06843bd8b56 0x2816030875a8b57 0x19c249fc93f0d5d) (w 0x19a249dc8551276 0x281e1cd8993011a 0x1b0a0bec17d1319 0x344894a0980c2)))) (q (q (q (w 0xc2624283089227 0xc12305c60b0949 0x16cc1694305863e 0x198c121864e9417) (w 0x283e03086c0941b 0x116022845f0631 0x2020edc1db00e5 0x1dd2038c071072e)) (q (w 0x1ac2040c6a1018a 0x1c9a18cc72700c2 0x78c3064a1180c2 0x14540d680e29427) (w 0x1aba50ac0d304fa 0x10e42854a178486 0xb4e17682d29433 0x3aa50dc22105e9))) (q (q (w 0x1c32075c005000e 0x215c3ca4a1d81a6 0x2762aa809c90af 0x23ca2aac5311429) (w 0x7bc30648f38a6e 0x287e1f88416942b 0x105a270c4e10a11 0xc42a14a218592)) (q (w 0x1d5423687569447 0x1d740298664944b 0x27d64fa86a4944f 0x28a638882430eb5) (w 0x34004800f0bb9 0x1e043a287c0801f 0x65c48947c18dca 0x28ae09b8606832f))))) (q (q (q (q (w 0x1d5a516c0610d79 0x23dc3604a0f941e 0x1ccc0b7879091ef 0x19440618644945f) (w 0x18a631486649463 0x6524ffc9ff0d81 0x1d72519c6771312 0xc3c2244a25944a)) (q (w 0x28de0308752946b 0x1dea51cc47f0309 0x194251dc73901a6 0x3e4027865701a6) (w 0x1ce40b78796947b 0x29060a38288947f 0xb7c13883930c65 0x290e0c184688c67))) (q (q (w 0x222e00680091115 0x148c279848f122d 0x884106448f8a42 0x13ce44384f2841b) (w 0x19a2305c42b0c15 0x1443314887809e 0x1a62522c75b122f 0x11a2523c8a50b36)) (q (w 0x10c29d4a498236 0x1c611280709497 0x281a112c1111385 0xf9c4ce49c3844e) (w 0x242629b8908933b 0x10d24d4c5331351 0x4ac1ac4435880a 0x5d6089817486b3)))) (q (q (q (w 0x11ea446c1131119 0x101c2ec447b880e 0x211e08a88468bb3 0xe621e4c3e70791) (w 0x14bc21943e789c6 0x281e14a81b48867 0x1af2526c19d1225 0xeec32148e991d2)) (q (w 0x14433b4a4f8cc6 0x27dc39e4a518c86 0x1a74064877093ef 0x26a430484c694a7) (w 0xe00188928c13 0x1d5a449c2a30035 0x16dc1684a5580a2 0x295e028865e8b6f))) (q (q (w 0x290252cc37505d5 0xa26144896702c6 0x18ea520c3750799 0x1f741aa463b8506) (w 0x28ce51986b494b7 0x1942304c46b0c11 0x1443214a5d80a2 0x25dc4a486b894bf)) (q (w 0x298e08d86ac94c3 0x6ca401c0a71005 0xa943604a65838e 0x29a6187853a94cf) (w 0x1332535c0db07a5 0x1f741744a6d86d6 0x48400a8a2285d3 0x1c2615187088fbb))))))) (q (q (q (q (q (q (w 0x1c22511c27703ed 0x29be3ad870980c2 0x29c608a8117097d 0xd6240ac35d1029) (w 0x29ce51c88630332 0x28e643181991471 0x133a53ac1890b01 0x271203dc07b00fa)) (q (w 0xfb44ed4a77921e 0xdc3fa4a79921e 0x2304160888114f7 0x5bc05a4a7d8802) (w 0x8422186bf0fea 0x154c07881c714fa 0x2fc40b86c10d62 0x10a421f8439054a))) (q (q (w 0x5341718425084e 0x29dc14e8a790546 0x8648789ef121e 0x14443fa84890d7d) (w 0x1fcc36085091102 0x3c408586470682 0x1bf205ac6b10aa6 0xfb44f346fd919a)) (q (w 0x2d64f782a5016a 0x168c3fe89df12b1 0xa3423682ad0b42 0x1fda440c1c70a52) (w 0x20c4440490f93e6 0x1af434586bf0d82 0x1da41f9888092b3 0x1d8c34b87670eca)))) (q (q (q (w 0x2d2440c95907da 0xcac29140b5853a 0x25661af82c102aa 0x3c414e82a50aa5) (w 0xecc1b482db12b2 0x2d405683b1118a 0xa9407540218042 0x1d92010c021053a)) (q (w 0x1fda05ac6bf07da 0x20c44e440eb8412 0xa642cf883f01d6 0x243c36087f5038e) (w 0x11141a080b50d7a 0x279c1f681fb07a6 0x1fdc15188170042 0x11b43e740eb854a))) (q (q (w 0x13ea104c5291392 0x2d410486c70fe2 0x1b040fd81c70c42 0x10fc21c83f107da) (w 0x109421389e70852 0x84075814d05c6 0xa943fb82a3102e 0xc9c1e940eb853a)) (q (w 0xecc1b482db0582 0x8407580ad0762 0x1d3a075c9c50043 0x1d964bc86b907de) (w 0xecc17087cf854a 0x8601080eb015a 0x19a2075c5d30b3d 0xb861f68109049a))))) (q (q (q (q (w 0x148429184d10c11 0x9ec2d082ac8ba7 0x14a42a9868b10de 0x182607885208b43) (w 0x21be45d82e10aa5 0x82436382e10b41 0x1fcc43786c31062 0x1dac3fb86bd0856)) (q (w 0xfb436081c7016a 0x8241f386c685c3 0x100421483350fe6 0xb8c213842507e2) (w 0x1b040e382e1029a 0xa8c40b87f70042 0x2d44f383ed03f6 0xa943fb8341054a))) (q (q (w 0x14842148a7a8043 0x3c40a682e3084a 0x14442a9836f07fe 0x1fcc1e981c70f8e) (w 0xc3c51a83410d82 0x205c1f681fb0042 0x1fdc00282a313ce 0xe7c2f44021854a)) (q (w 0xe7c2e942e1873a 0x1ec415688d504ea 0x180c30786050b4a 0x14a41268669021a) (w 0xa74010439d87da 0xe7e05689368043 0xda445845a18042 0x1d4a2e9c9070766)))) (q (q (q (w 0x260a2f4c6bd07de 0x206415f87b18692 0x2b42d085d30546 0xfbc3ab40218042) (w 0xa9401045a18d82 0x19a41f786768043 0x21be01089c48ba7 0x22c63b883e90d79)) (q (w 0x25e63bd83e90d8d 0x2b401089370ec9 0x16d2010c2a510de 0xa744f383ed10a6) (w 0xa941fe80ef0042 0x8453440ad93de 0x133a056c9ef015a 0xdd41d88375046a))) (q (q (w 0x16d41f786d690df 0x1b1c1f7875c8daf 0x277e18a83cc9393 0x21bc1fe86ff023e) (w 0x2b601080ad06ea 0x1b7e2da83e90dbd 0x1bfe3ba83e90d81 0x1fca437c4e314d9)) (q (w 0xfa43344a3586d6 0x9344134a698cf6 0x8d426687f309be 0x2945348765146a) (w 0x28d605689c50156 0x1fca536c3e90e55 0x271451a8a778dea 0x2b605687cf015a)))))) (q (q (q (q (q (w 0x16d62ed83ed0b69 0x176e3b183ed0d79 0x1d8e3b383ed0d81 0x188c1d086110271) (w 0x213417084c70b4e 0xfb421586c31062 0xe743fa42e18ed6 0x71c3b5842b0412)) (q (w 0x3ac14c4209902e 0x82448787f504fa 0xfb40fd883102de 0xa8c4f38817038e) (w 0x176c3f380ad053a 0x16d44ec80b50ec6 0x3ae3fb87e70042 0x111c40d88770731))) (q (q (w 0x82600587e70fee 0x2d21cec0e707a5 0x214c3f342e185c2 0x3ae3fb802101d6) (w 0xcd4444836d0761 0x1b7c0758765014e 0x77e0ef83cc86db 0x1b5c1d0c7f306d2)) (q (w 0x3ac40180eb0042 0x1dcc1f486be898f 0x131c010836c8b4f 0x131e1b487f286db) (w 0x68c24746df9036 0xda411184930256 0x88e47f81a3919e 0xc341e980db021d)))) (q (q (q (w 0xd2428582f709f6 0x1b7c0528223075e 0x88e05680eb06da 0xeca0d1c9010345) (w 0x8436f822305d2 0x3aa111c36d01d6 0xf32174c36d0dbe 0xfbc3ac448f861a)) (q (w 0x234c41883f30927 0x11b424e8605107e 0xfbc3aa46df8a52 0x124c36147cf8d7e) (w 0x18441ab81388927 0x127417d8605079a 0x14a421584d30dbe 0x184624987cf08da))) (q (q (w 0x55436fc36905d5 0x17a4308882b124e 0x3ac308c9c90b42 0x88e17480ad0446) (w 0xc5405683ff10d9 0x16ba111c36d0446 0x29415683b104ea 0x9343078a690b4a)) (q (w 0xd0c3f987a70c06 0xa8c37f88b10a52 0x88c41380eb0eca 0x1a641f4868a85d3) (w 0xab4534828d0212 0x183c2d287a7049a 0x14a41518343093a 0x209c236842b0eca))))) (q (q (q (w 0x1bfc17489791162 0x1b0a174c2230b4e 0x1f7a2d7c77707d2 0xe4c1d682c31136) (w 0x25e40aa846d0fbf 0xfcc174850913e6 0x1bfc45885290b4e 0x16bc07587650bc6)) (q (w 0x1482174c0ad0446 0x8ec13a83b100fe 0x29a409782ad014a 0x183c12685e70b4a) (w 0x209c30187a70856 0x60c1618497075e 0xcd43f980470302 0x118c23483330686))) (w 0x1bfc174831310be 0xdb411188b10eca 0x2b41ff852901d6 0x8f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,98967590600839),(6,98967590600843),(7,1080962878159519856),(8,657604719695413264),(13,11677712430),(16,12282028127),(21,117660227911766),(27,563012082808086576),(30,118210789040295),(31,138551150198940),(34,130305953980587),(35,1080990366688329823),(49,193138595101796551330933850118),(56,134700644655253),(57,9335137998015349260457),(61,133605830647955),(63,134704335896755),(64,8855419025868774957083),(75,38689869460746878073749542),(78,118477903405421912725274630),(87,6715326496793754263686),(89,963870386419859607),(90,1053959971152937055),(93,623994928667413969166757707983),(99,14697521227),(104,122407096840658888262115334),(106,14698561695),(107,563012083009781854),(113,4722789854223926640666),(118,76171292834334579537576138),(119,1094498968963309715),(121,1049465171444646094),(140,91819019944070),(141,94018043199622),(142,98416089710726),(143,124804368777350),(144,14905419600110310195234),(145,95117554827398),(146,99515601338502),(150,15089999657227509891106),(153,2089335797133173826439968242941962),(156,13651113095330943262802),(157,623996742166823858300951838766),(158,10846928735012546469894),(159,10847144907794660253702),(160,411078048925814595148352666896638757109794),(161,1121523315976298665),(162,69823804974949733793865862),(163,136355549880488),(165,16174530607),(167,8523413684433464967302),(168,1035927981128999046),(170,76171514204273412018962632),(172,7302553858654636807934968194465862),(179,11142099159290017587238),(186,247605539200129040543652315146),(187,10994736874783114616842),(188,10994736881380184383498),(189,1094498968695120058),(190,1085496717980688557),(194,8707921672960638042284),(202,1288077324264357913),(203,98967926169768),(205,9298280541963685331113),(208,129206173704365),(209,5132063721132225743678173953556686),(210,136904701542604),(218,139104395690157),(234,18611220377559431438428876180721778719),(237,9335137998015349203089),(238,131953275027600),(239,120410953367759),(240,1080963428250878096),(242,11585118260682304167978),(250,11289668611578937106450),(251,11289920813158069854226),(252,282270278373146871828672757766),(253,12281397278),(254,927841588460568607),(255,1080994216120123573),(256,11585118278274758623261),(258,86871686496284),(259,837769598330101906),(260,626470808745980219515764564063),(261,1089971177462849682),(262,1103514962096447634),(263,921139219441970303187357696050),(267,921139219441970303187357958226),(271,932345190101205023),(274,222109200908327),(299,7505387856700126030729720984199195),(304,12322906983029065572431),(307,76171182131347190535807180),(310,139104933011692),(312,127008023134415),(320,14630510679),(322,14430027935),(324,9150666051479267893455),(332,175930249535536),(333,1657393389933256752),(348,14942313105852063088706),(354,16980582581),(357,4612208486017445126173),(360,12027664488512367419398),(361,12027736552154121953286),(366,136351656951838),(368,41875712504040264681224664593178812503),(373,1035946125889749192),(378,98968060395688),(380,16980025523),(382,9298276039463033012434),(384,130306826453197),(385,12175256455500821782538),(386,262471398731836522570574807046),(388,1139539912234213546),(396,927843788423381039),(398,129207314825421),(402,1094498968359362743),(404,129207784546474),(414,16174973135),(415,14228775057),(420,1736849),(421,16174973073),(423,4612231017210527318076),(428,9335169527061702738093),(431,1974484),(433,12470404365078758055954),(434,12470512451469814947858),(435,12470512453668838203410),(444,14020088508102268911676),(447,1089991520709935306),(453,1666466566462398514),(456,124807925784691),(458,12617969311018801094687),(460,1139544862251368652),(462,120410080764043),(463,118211393020039),(464,14698602703),(471,16980582613),(476,122408203798455938494070850),(478,297135835857880420980431011864),(484,12765628834750780792858),(490,120410617364555),(497,247616118703174372530829410332),(498,12618090910408166268950),(499,9335147007963584700620),(506,194620672491619),(507,194621209395299),(508,1288077325875011610),(510,15705358563),(511,16242229475),(512,16242262243),(525,596758434229920705695758803117),(537,563012083009699888),(538,297137347494716228791800496162),(539,891425031574052344718489354278),(541,12618090908207934595091),(544,29922832695026112912244742),(545,139104933011644),(546,1058463573800632415),(547,1089991520709894349),(548,8670987639222433071242),(549,16711852213),(550,9150670557827942449320),(558,13577348635934797389871),(560,11843327642267988451354),(569,139104396075189),(573,277331515939561726010775109666),(574,13429788193594314162220),(580,563012083009413137),(581,1139547061408899277),(583,120410617782411),(585,1089984370125455455),(586,117570471193471488694116358),(592,1657386792527921199),(595,4722848418613416312911),(604,13651113095330339184727),(608,2271877479334687806636249575604240),(609,134705611301043),(610,136905506840755),(611,120410953375951),(613,117659959287894),(620,13724918087124272185396),(621,13724936103172250435636),(622,117570471175457090184601610),(624,16712097973),(626,4464634545523806421080),(627,37783396497502685851615326),(631,8670956118424497135763),(632,9335169527061367193780),(633,9150688575523980214422),(634,1135041812513841332),(635,1441220604195102737),(637,9335174029561348849864),(640,16711999689),(643,16712106089),(648,1103511116020621519),(650,68725785452592),(658,118211795427475),(661,28992077918),(668,14351864145614343323654),(669,1035945575932575878),(670,14499438098204019736582),(671,14647012050793696149510),(672,14315123789751604543522),(673,14942159955973048975366),(674,15089733908562725388294),(675,15089887040847405711394),(676,3449143),(677,563001634427650090),(678,3514655),(679,3547451),(680,3514715),(681,837756402579759239),(682,4612109406824099602463),(683,2842911),(684,3383583),(686,2810143),(687,74957828277907669257617432),(688,1121525514530103503),(689,14499591230488700059682),(690,38689574254271261716135983),(691,14794739135668052885538),(692,4125806661722910743014263376384913609589063714),(693,1914089222441812010),(694,120410416038027),(695,3186987),(698,14647165200672710262850),(701,3481903),(702,3547439),(703,123615100291544634567647238),(704,282280554095039643588122443794),(707,15906537672),(708,76473450479738995181469900),(709,3547447),(710,14942159963120948469778),(712,3383611),(713,3416379),(714,1657395039200321581),(715,7896026205551489368087),(716,2842939),(717,1288079525166702614),(718,80273610948675),(720,1080977170870698079),(722,3547457),(723,1053962170176192607),(724,28455207006),(725,122407096840666035289055259),(726,3318087),(727,1089990967195222111),(728,15052993570294320398402),(730,7895918112562423578719),(731,15052930516600733884422),(734,1414199006430904346),(735,3514703),(736,3187027),(737,963849490866495535),(739,14698496027),(740,9298240006267967471818),(741,76170222540319003232927839),(742,73450914556265487358607560),(743,3514711),(744,3449175),(745,927828394858242072),(746,1090000867430719627),(747,4722789871818260496410),(748,307042983687456028022492430370),(749,1035945572643422303),(750,1080944184179867760),(751,1139547610761756872),(752,1116972981198831736),(753,1089990971021189321),(756,1035941174596911199),(757,2170465435547780508135207559380998),(758,1085496717980852429),(763,3023211),(764,3416427),(765,3481963),(771,13208386729564038815782),(772,139104596762779),(773,4722911480553876996144),(774,4722789854223926706202),(776,41875590804630883204631185828055597151),(777,136355146186807),(778,3449203),(784,129207314800794),(786,1094503917638443206),(787,68725785362461),(788,1134993977180651567),(789,133605831123122),(791,1094501717474189519),(792,16711999657),(793,9039994594235728453839),(794,16711852243),(795,9150666051479267508390),(796,1089998118048161993),(797,11585118260681968443421),(798,9298276032309361516649),(799,14462490573459618586630),(800,1666456664482406450),(805,14697521179),(806,15089945614031377539106),(822,684627416971264024),(839,1121523315976626377),(853,129207314800841),(854,9298240006267967209642),(868,34458075451054093767082002),(869,2150183021712667094620374800023562),(871,819735405792378934),(873,576522881958641712),(875,7600770207383070752863),(876,8670987648569691291822),(877,12507189738243388162054),(879,8486488680436583743688),(883,118210789040281),(886,1414162721943052317),(888,1134987379708313724),(889,132506990485680),(890,133605092925590),(892,104575551798932480008347677),(894,1139544858627047580),(895,1080983767940464735),(896,1121529913046376658),(897,1094495119531794579),(898,74962367014719950362837190),(900,1116993320955535391),(901,118210788909194),(943,563012082136997935),(945,1080981568917209183),(946,119860593147999),(949,1117010365936238687),(978,133605361377478),(979,95667176218673),(980,196819561537603),(981,196819561537571),(982,13893189833),(983,4722888963654916227154),(984,116562058264623),(985,2629919),(986,70375052902448),(987,8966104026352293486731),(988,10551947485560669921311),(989,27717009502),(990,1116991675178483832),(991,4929066279031579845472555744329754),(992,594245071879327059109264850984),(993,3481959),(994,8523413693231168536710),(995,129207314825423),(996,1094504467595583690),(997,9150666051479267770566),(998,118211393175687),(999,1053955573106425951),(1000,3547423),(1001,11142297321521979711530),(1002,28723642462),(1003,1080949679992578107),(1004,120410416398475),(1005,13577380165530570924080),(1006,2028404384168011874736454016098322),(1007,5050926646916137465682166509527138),(1008,9298249001915302977622),(1009,3481935),(1010,1139544311555875029),(1011,119861130018911),(1012,2580767),(1013,124806650757288),(1014,14698561741),(1015,28186771550),(1016,120410416455834),(1017,1736911),(1018,1135024764445753439),(1019,117661569892447),(1020,136353803845687),(1021,6368958896100940945218756199923752),(1022,3416445),(1023,120406859243667),(1024,16980582643),(1025,120410953146515),(1026,133605361377485),(1027,1094504467595583658),(1028,3416411),(1029,136350046101534),(1030,851282596369686674),(1031,1139547611366039785),(1032,139104933028081),(1033,16980582641),(1034,111829881547431942942285874),(1035,963865988372881454),(1036,927837191353917486),(1037,120410617798795),(1038,1044962120432017583),(1039,138548934582331),(1040,14905514202091300945954),(1041,1035930179346415677),(1042,168229171781655),(1043,1117012564959494239),(1044,13208413754460270542886),(1045,1117005967889727583),(1046,1085496717980950733),(1047,8633787858466026315806),(1048,8929278060856559296542),(1049,118211795402899),(1050,8486340030308973068315),(1051,3481969),(1052,14429634631),(1053,139103993151661),(1054,138554573168812),(1055,3383659),(1056,94905289007684416478355482),(1057,3039547),(1058,1670905838082818152),(1059,2028404386284037923462673126735878),(1060,2028404384168011861222355525255174),(1061,1630361895557636173),(1062,9298275992726473170974),(1063,3416435),(1064,13651153631026661179442),(1066,16644243511),(1067,9150639005139001606187),(1068,13355924648408021327914),(1069,1058466323385409671),(1070,13208332681418425950255),(1071,129207784136843),(1072,129207314800838),(1073,1139543212648317098),(1074,16980476021),(1075,16980541501),(1076,139104597450987),(1077,13651108582383788974135),(1078,1058470171944501387),(1079,1139544310817661106),(1080,120410617634963),(1081,16980476085),(1082,11585073225236054728730),(1083,1103514963975757970),(1084,16979435581),(1085,626472924403067052012930293960),(1086,129207784661131),(1087,13429788193594314154028),(1088,338961451468484933650593454840844372402223),(1089,131953073455153),(1090,131951059410991),(1091,711652307162562577),(1093,98967590600871),(1094,247606446115881703097323814922),(1095,3449191),(1096,127008023109834),(1097,12281692206),(1098,968389382498336903),(1099,14228750535),(1100,16711065705),(1101,2039913),(1102,1914089222441615402),(1103,14228742344),(1104,1135039063265132746),(1105,127008761258150),(1106,10551960980964509982742),(1107,981897980679020598),(1108,981897978665754648),(1109,139104060137627),(1110,127008022642823),(1111,136905574195431),(1112,1035947771666677855),(1113,1058472370632253579),(1114,14430126281),(1115,133605361377430),(1116,129207314784410),(1117,133605361361050),(1118,819734300642893855),(1119,819750799357165599),(1120,1090000317138518221),(1121,8560329705972183711912),(1122,133605361377415),(1123,15503794342),(1124,1099011915513651410),(1125,1292566082363932698),(1126,16980541613),(1127,1053962723422486732),(1128,131955691208861),(1129,13356005721448725102666),(1130,13208413754460270772294),(1131,1139539913509396685),(1132,1139539913509298381),(1133,120410080764061),(1134,2039925),(1135,626472622208523650349258932396),(1136,1085494518957400233),(1137,1878064824006230066),(1138,4722789871266356781078),(1139,27918336094),(1140,8486430102296889712670),(1141,15200693646216236204092),(1142,127007486197895),(1143,8560329705974331457736),(1144,576512431430516758),(1145,62128715694127),(1146,16712098005),(1147,8855148803289835233310),(1148,136905574195437),(1149,1040455772629557383),(1150,14698102859),(1153,1040418382992457758),(1154,4722789853673566847002),(1155,14430126215),(1156,202317723664401),(1157,1044962121035997319),(1158,1121523315976560841),(1160,16712081609),(1161,98967590625448),(1162,927840490828922958),(1163,1116971880478793759),(1164,8707921672962785788108),(1165,139104530301141),(1166,100616455241779),(1167,1414162721406165018),(1168,139104060137645),(1169,139104932552885),(1170,1139539913039519931),(1171,2040009),(1172,13208990287230585585702),(1173,8486430115490425069607),(1174,139104932921557),(1175,16712081577),(1176,117109666349102),(1177,139104932692168),(1178,1058472920723611783),(1179,118211392749703),(1180,2150183023526277184971203076702218),(1181,16644489368),(1182,1094503917571096746),(1183,927841589400092719),(1184,14315123789751940145186),(1185,14905419600110645796898),(1186,819734302320672799),(1187,819754099772031030),(1188,981870484633411611),(1189,32039412254177977467813894),(1190,14698496147),(1191,1044962122311000233),(1192,75264524642109965081100456),(1193,963853886832238615),(1194,13651113095330338922551),(1195,4665422206396500108919018169270406),(1196,9187568546275246276796),(1197,98416425255046),(1198,8633913996085943459883),(1199,8966135548799832473746),(1200,1094498968963571890),(1201,73450582456316567458594962),(1202,3367548648892260790728930442054176270729756678),(1203,1040455773166624934),(1204,1040449725651321031),(1205,69823804979453883109982342),(1206,1058470171944542378),(1207,11031603344631304355874),(1208,1878064824006098994),(1209,4722789847626051567654),(1210,127008023109782),(1211,711654509138894875),(1212,1135026963469008991),(1213,1094495119666118810),(1214,8634058074443668545626),(1215,13651113095330943262770),(1216,86871082917935),(1217,113260302041135),(1218,113261375897744),(1219,6862891406993494630427),(1220,7600896314770914394139),(1221,8855274911783164182555),(1222,1085496717980573866),(1223,7896044219949998620695),(1224,138554572284028),(1225,963870386016215063),(1226,69518842685763405895426071),(1227,9150620988537844391975),(1228,1094503917571063974),(1229,33067857343278268256500813882572209388418291269666),(1230,1504261105521385542),(1231,1139547611231781052),(1232,8486321992267675230262),(1233,8633787863964255625246),(1234,7933045807683017572498),(1235,133605361377434),(1236,13577348635934797389872),(1237,233104854622302),(1238,127558852821193),(1239,1121528814205984944),(1240,7490215850328657715346),(1241,1139544862318485692),(1242,139104932954293),(1243,139104932561077),(1244,13355929156955920621615),(1245,1441222257086529583),(1246,11437247068317056942099),(1247,1010267275345448851108805279782),(1248,487304290122605574901487157182466651111458),(1249,711652309847171095),(1251,16644964481),(1252,1135020366399242335),(1253,118211594313875),(1254,963857191340261423),(1255,963865988373282902),(1256,74962256293718162046279880),(1257,747805852612901954708832616486),(1258,297140974715081604424039538722),(1259,1058466322848374941),(1260,129207314800787),(1261,14362796118),(1262,133605361344719),(1263,129207314825355),(1264,4612194984015730294826),(1265,117657475874902),(1266,247607957051781782249547227154),(1267,14362820694),(1268,16173621279),(1269,139104932995308),(1270,13577348635934797389885),(1271,117661570097247),(1272,139104933028047),(1273,16980582607),(1274,136351656935452),(1275,1540348726613663766),(1276,108202661326189092844003375),(1277,14315123791400871985186),(1278,1121528813870096557),(1279,1080950781652107311),(1280,1134986279256449055),(1281,702640709861367836),(1282,1117005965338992671),(1283,139104395567261),(1284,1089957978893312047),(1285,14462706763836066160646),(1286,136351656837136),(1287,1080977170870698031),(1288,927843781712404511),(1289,6604510890821396422682),(1290,38689869402176441069002778),(1291,100066162319390),(1292,16712081639),(1293,134702188298408),(1294,6863008500583537827867),(1295,1612413468081176614),(1296,13208332681419566997542),(1297,92487031332919954129707026),(1298,9298240005716868702286),(1299,1135020365459718191),(1300,136353267761230),(1301,108203104088588605979025455),(1302,1035914782559559727),(1303,8855491099955487432747),(1304,6862891436128740794384),(1305,708163969013848120577982390350),(1307,1035941170838364191),(1308,76473450479738993235148974),(1309,9298140900131283918875),(1310,708167595791243879978815971350),(1311,9298212957725321977899),(1312,133605361377482),(1313,1058470170803527819),(1314,1117005966950203423),(1315,86446239585475346231975958),(1316,8670987639219748421766),(1317,8486466158036507517062),(1318,130304208887976),(1319,9150269686874108518416),(1320,927825095785963544),(1321,8486484144393913065499),(1322,1080977167783026705),(1323,1080943082922958879),(1324,8966153568148090634440),(1325,8855405542563858530448),(1326,837748700830187551),(1327,684626313499369496),(1328,981871590654828571),(1329,623994324019996159026714984582),(1330,1360149213027319846),(1331,131953677172766),(1333,120410080518283),(1334,981886979723968543),(1335,1117005969567449119),(1336,203417369329699),(1337,626472622208528154501192302766),(1338,2312442299146564760276648040136722),(1339,133605092876438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a422a85f70939 0x11b44228138815b 0x3842b640eb8a52 0x11e15280468273) (w 0x11a0c1c92706a9 0x29b40fd42238682 0x88c4f741fb853a 0xc36186839c85d3)) (q (w 0x88c3b286df06bd 0xa94023834d05d2 0x1b5c1bb8870808f 0xfbc3584223861a) (w 0x123c46742e98e4e 0x194c1f78646861b 0x123e4ef88ce86db 0xb041b488030dae))) (q (q (w 0xd341a387f70eca 0x1ec22f3c0210682 0x1d943fb830d06d2 0xcac0528a5a8bef) (w 0x36c1a48467021e 0xf341e983690082 0x200c36b85f7062a 0x179c01087650fee)) (q (w 0x19522fbc2a31032 0x1d8c0e488f707da 0x180e1f686b08393 0x1ca23d8c9e70532) (w 0xda413846038c06 0xda394c0470fe6 0x8e43d384250852 0x25e41d982a303f6)))) (q (q (q (w 0x179c16f87290dfe 0x7ee2fb8343008e 0xf4c08f846b0ba9 0x111413384a3129a) (w 0x12242d180b5106e 0x279c1f686470f62 0xa8c14e87a70c06 0x7ec3f387630fea)) (q (w 0xd0c2f380210a52 0x17da0fdc5f7066a 0x9d436942398e52 0x14843d3842588d6) (w 0x1bfc31982a30a3a 0x179c02385290472 0x8e60fd85f70686 0x1f2c2da83311299))) (q (q (w 0x8420084fb0412 0xcd419d80470bce 0x7ec11c87e70bee 0x1484212851c8413) (w 0xa8c3d382090a22 0x8e43f387630fe6 0xd0c2f3852903f6 0x18bc3f941fb8bee)) (q (w 0x8260fd85f7008e 0x181440b81c90535 0x1154214883f103a 0x11b407783f1015a) (w 0x16d42e582fb0662 0xf441e680b507ce 0x1fcc1b787c71036 0x7ec10487e70ec6))))) (q (q (q (q (w 0x179c2fb8343066a 0x8615280470042 0x8435783ef0e21 0x88c17287ca808f) (w 0x233a0e4c7f70576 0x12243e741fb8fda 0xd241b6835f0b42 0x8263fb81fb06d2)) (q (w 0x9d425e884310e9 0x147429180bf09a2 0xb04193832b07a6 0x21d211cc1ef0d1e) (w 0x25641e98275017e 0xb021b6c2bb064e 0x153c1b683ef924e 0x17a41f984bf0c2e))) (q (q (w 0x8244e481a30472 0x1f3c023849303de 0xda41af83570802 0x107a104c7f703f6) (w 0x72416082d905ee 0x109a0e4c35f0fee 0x88c45682e50046 0x143c30881c90306)) (q (w 0xda41a4835f0802 0x82417487f703f6 0xcac45583d28393 0x1fdc34782c1064e) (w 0x28c01480bc8473 0xa44038810f0012 0x256428483d30526 0xd2415d83270446)))) (q (q (q (w 0x8e41f789230fee 0xba40e489c90346 0xda41af84010412 0x1b5a014c7f703f6) (w 0x1c61e8848f00ea 0xd7c1b489070762 0x1c20d1c7f7068e 0x1fdc48383b1063a)) (q (w 0x20ac121804680e3 0x42412085d28393 0x119c020826f01d2 0x60c193832b1172) (w 0xddc1b483490392 0x11c3fb81a300e2 0xfb450b40298052 0xfb438940478042))) (q (q (w 0x1b0a0d1c0210d5e 0x11c01541c987da 0xfcc05640478042 0x77c01440ad88da) (w 0x722104c029098e 0x7263fa87e109a6 0x100419d89d10799 0x16d2111c0290682)) (q (w 0x8e61718331073a 0xcec11183710f96 0x8241a084010fe6 0x31c07542238052) (w 0xb842158769015a 0x1fd401483410ec6 0x82405a876b0392 0x176c1118046815b)))))) (q (q (q (q (q (w 0x2b6104876b015a 0x2534023823910c1 0xffc0148209088a 0xd043b580ad0176) (w 0x191a023c2090052 0xac30183ed0912 0x112c00440ad8042 0x1240a781dd034e)) (q (w 0x2b406e829f04ca 0x181441f845902ca 0xcc420f8429093a 0x206c1e883cd05f6) (w 0xcd41a180210a52 0xd043b1846d0fe6 0xfb432340498c62 0x21dc28440ad8caa))) (q (q (w 0x1fcc02480bb86e2 0x2d420080470fea 0xd0419a84910412 0x122430140498052) (w 0x220440b40b5816a 0xf4405a80dd053e 0xd0c05683410ec6 0x12402380290fea)) (q (w 0xa43f980bb0412 0x11c2b080470412 0x19a2023c0290fe6 0x90c0d140498482) (w 0x2d610480ad8ed6 0x7bc43a8843097d 0xfb442f86c307e2 0x84015860301d2)))) (q (q (q (w 0x3c413280bf0346 0xf4c1ab852104ea 0x13a422287c7129a 0x1fcc02380b509f6) (w 0xd0419d83350412 0xfa438a40298052 0x209c12180210d5e 0x142205ac029008f)) (q (w 0x2ee3f387650c66 0x22c428483f30fbd 0x14a42d3846d0176 0x1fcc37f89790b5e) (w 0x2282063c7650fce 0x14241c983ad0662 0x1fcc06380bb07fe 0x1d943f380b50682))) (q (q (w 0x27cc05a40bb8052 0xa601480bb0eca 0x2d61ba81df03f5 0x165a056c0ad0052) (w 0xf9c3f940bb9386 0x1fca063c341066a 0x2d43fb80dd91ea 0x1c2056c029015a)) (q (w 0x2b401483750f8e 0x2d64ee87c680e3 0xa405680710fee 0x1fcc47a804680e3) (w 0xa603880290eca 0x1c61e9804781fa 0x1c6c32784890e19 0xec407d83d0815b))))) (q (q (q (q (w 0xa9c01440eb8052 0x3f60918a6281e3 0xa0401480210995 0xa416c82848247) (w 0x3f608f80fc8347 0x1e920e4c2a10051 0xfac38841dd92d2 0x19e20efc0210e26)) (q (w 0x1c320fdc67707d6 0x82638d86911082 0x66a0efc24103bd 0x254421c842102c2) (w 0x66e07f83b082c3 0xbaa111c1030051 0x904454423986d6 0x99601088a70446))) (q (q (w 0xa1601480ff14ed 0xb8601080b91275 0x8408188550ce1 0x199a170c2e10052) (w 0x16941568241051a 0x74c294829b0c1e 0xe4c0cd802885d3 0x99417087f30a12)) (q (w 0x40c49d41238246 0x996010893a8337 0xd521b6c2430e45 0x3ec1e783271432) (w 0x4141d082eb0762 0xc9c03840fb8052 0x249c07d83690582 0x7ea038c2e10246)))) (q (q (q (w 0xa408180fb83be 0x40c42a412380e2 0xba61748642873b 0x1c741d0c2410d05) (w 0x1a021f4c021079f 0xa4080824105d2 0x1a22056c021015a 0x2b439182e98482)) (q (w 0x3ea056c02107d2 0xd04056407180e2 0xa415080710686 0xd0419d84fa815b) (w 0x2b403882e1066a 0x229a038c0290206 0x2b601088a90482 0x68c02388b90581))) (q (q (w 0x3aa023c36900e2 0x7ec0ef80fb86ea 0x256207dc0ad01f6 0x3ac023803f06d2) (w 0x11e01489270202 0x3ec02381fb03be 0xa415080ad04ca 0x1f1a056c285008f)) (q (w 0x2d414040eb86de 0x1c401080ad0056 0x5fc41e40ad808e 0xffc224846908c6) (w 0x3fc1d982df0662 0xd04038802901e2 0xa0401580ad008e 0x24d407e40b58042))))))) (q (q (q (q (q (q (w 0x99c1ff8139129a 0xa405680b5061e 0x11c1a0833500e2 0xa601481030392) (w 0xd7a023c32b08c5 0x24ea038c86909c6 0x8411187f3075e 0x1e6a010c1230052)) (q (w 0xf1a014c52d0a5e 0x2972056c02101a6 0x284c3df40b58216 0x1452078c0c90042) (w 0x74c32e40fb8042 0x8403088928247 0x3c614180f08273 0x5fe28284190991))) (q (q (w 0x6a0d1c9a30d81 0x14d43ad41c980c2 0x72601081c883bf 0x1bca0fdc0210f75) (w 0x91c2a0422388fe 0xa0601087b484cb 0x2692142c531144d 0x14c44c842e19396)) (q (w 0x1e2c09b871c878f 0xfae01085d687d3 0x3e21f6c47f0a45 0x841d140f98042) (w 0xf1601083c48747 0xea21d3c021074d 0x841d243a98042 0xf2e01083ca874b)))) (q (q (q (w 0x189a197c021065d 0x8445243ef8042 0x107e01084e68833 0x1fba212c0210a55) (w 0x8447344458042 0x124e01087d48913 0x241225ec0210b51 0x8447844e78042)) (q (w 0x6e010801a8a2b 0x1be2294c0210a95 0x8406b452b8042 0x25e010809681af) (w 0x13922a5c0210f5d 0x841a744e58042 0x1586010860c869f 0x27822cbc0211355))) (q (q (w 0x842b245a18042 0x10ce01084328acb 0x25ca2d1c0210ebd 0x8407145a78042) (w 0x1556010855481c7 0x28522d4c02111e5 0x8452345af8042 0x172e0108a3c8b6b)) (q (w 0x182a2e9c02113ed 0x8447245d58042 0x175e151801a8043 0x1aba2edc5cf074d) (w 0x1d7205dc9930176 0x14c436345e78a62 0x17de153801a8bd3 0x19922aec55d0751))))) (q (q (q (q (w 0x12a448c46038a62 0x1664295460b868e 0x3e42cd89868a57 0x1836027801a8b33) (w 0x17da307c29f0035 0x26ec2eb461180a6 0x18be02785d68c4f 0x2c2053c0a71065)) (q (w 0x6ca319c0050016 0x13a445741b382ae 0x1b5e0d981408cab 0x139a37cc7fd0911) (w 0xa344dd46ff82de 0xfae1ae83ea8e53 0x1b123afc35d0795 0xfcc3ca47639026))) (q (q (w 0x155e2ab83ca8ecb 0x6a3b5c341078d 0x1442f34285850a 0xf1c1a986030ed6) (w 0x17a415382848bcf 0xf1c1a9876b0bce 0xf1e14f860c850b 0xa141d78341138d)) (q (w 0x179e19d83350582 0x1d5a2f4c5370d81 0x8c2301c5e70a6e 0x295c2f4476b83de) (w 0x184432f45e98a6e 0xd222f4c5e90a6e 0x17a44e38285075e 0x184607985048bd3)))) (q (q (q (w 0x1e96496835f0bd1 0x1e9e14285e90952 0x14723d2c7a50509 0x17a43d387a5101e) (w 0xa9449d47a5850a 0xfb23d3c7a50206 0x14d448b47af9472 0x17a43d3880b06a6)) (q (w 0x11fc43d45358f4a 0x77c4f582848bd3 0x23e429a86030bce 0x179c0ef835f09d2) (w 0x77e14285350c06 0x1caa142c35d0751 0x246229ac5b50b32 0x14722dac463064e))) (q (q (w 0x24bc1628915091a 0x218c0cc85228bcf 0x237425d4603891a 0x20441a085e68f4b) (w 0x1e9e4d688ee8bcf 0xe923d8c8370979 0x1f6a1ddc3bb0116 0x3c23dac4bd106e)) (q (w 0x173c1d440f187be 0x1efe4b884888f77 0x124a3e5c89d0979 0x1ecc07c47cf83be) (w 0x1f56030860e8f67 0x4923edc29f0055 0x41c33c412580fa 0x1f7e2fd84bc8cf3)))))) (q (q (q (q (q (w 0x11b429781fb11d5 0x1a5c12086788fc3 0x1bec0e3871307de 0xcfc1d787f887df) (w 0x1bec38980610e9a 0xfbc3b684cb0d6e 0xfbe37d84cb139a 0x132e01582a1139d)) (q (w 0x148233cc4291211 0xa7c1f7469793e2 0x13444bf402b8056 0x1c4e23589ec87df) (w 0x124a3b6c229086d 0x1f6c26547e78b7e 0x170c01589e28997 0x170e3ed86fb0e9a))) (q (q (w 0x1d9c2e183450995 0xbfc3e5402b8056 0x170e17f83ca8997 0x212228dc6f90a35) (w 0x97c018801502d6 0x1be624485930a2a 0xa02130c7e704c1 0x1f2e13d86fb83be)) (q (w 0x176e16485db0925 0x99228dc27d0a35 0x99615681cb039e 0x1f6e1e689b107a1) (w 0x116a3f6c1df0911 0x90c39b445b8fbe 0x1dd406987328fbf 0x1fd6191847a8fdf)))) (q (q (q (w 0x11323fbc27d0fc1 0x139a226c127091a 0x1fa431d47f983de 0x14be29784928c77) (w 0xac415a84550e85 0x202e1a287989007 0xd9a407c1df0b4d 0x205e1d383a9070e)) (q (w 0x4040e287cb0d45 0xa9c00d81050cc2 0x136240cc2a10e6a 0x9f428d8517071e) (w 0x119226cc1fb0c5a 0x128a40ec5230332 0x181413a852308d6 0x3ec0fd82810f42))) (q (q (w 0x27ea413c1df0e6a 0xfe402e882b892a 0x1b0c37487830e8e 0x1a12419c71f1032) (w 0x30c3518241020e 0x482342c8190d86 0x150c12e86a384ee 0x23c04a8057108e)) (q (w 0x77c212854f0a2a 0xd0c3ac8685107b 0x1b0c37487830e8e 0x1984151871f1032) (w 0x71c0e981cd0e0e 0x1a1639a882703a2 0x28643cf480b9016 0x9dc2a048278486))))) (q (q (q (q (w 0x20fe07b84dd04ba 0x211c41f882b0a29 0x20ae0ef84250a9e 0x20ac0e582790501) (w 0x12c02681df047e 0x1b0c37487830e8e 0x1834151871f1032 0x198439a88190d86)) (q (w 0x209c38f480b9016 0x209e43183ff0546 0x16d241fc2430f3d 0x11fc4d783ff0bd2) (w 0x209c0db883f0446 0x1fd20dbc2a30e3e 0x134428b85190322 0x8f4121879f0a12))) (q (q (w 0x167c316829902b6 0x7ec13e81df0dd2 0xa8c38f81b70f42 0x724228879903be) (w 0x6de3ac88190d86 0x34c3bb8369119d 0x1d1c419883d0ed2 0x206436186e90f06)) (q (w 0x77c21287d10eb2 0x1dda2f4c2bf0e3e 0x132c22c80bf11fa 0x63c0c4819104be) (w 0x12242fc84250a9e 0x132c0ad85e88997 0x132e0ef87930eb2 0x8fc02b805d1055)))) (q (q (q (w 0x7ec2cf82ad04f2 0x1c7c26585e983be 0x1ba440c86c30eb2 0x1e641af87470f06) (w 0x1b0c03087070546 0x1d6434281b71032 0x28220dbc7351016 0x21b2265c01b1032)) (q (w 0x1d43ff4685861e 0x1d4c40a874c8dd3 0x1c7e3a787590eaa 0xa1239ac1c70535) (w 0x25fc34f42858592 0xe061c983808e8f 0x14223b4c1c70ead 0x238c3f643818702))) (q (q (w 0x1dde36186bd1062 0x1c823c9c62f0ca1 0xbbc24e47998546 0x1e7e0028a4a893b) (w 0x10623d0c3270665 0x1834331463b8c76 0x13c52789cc8feb 0xdec1ba80b08fff)) (q (w 0x138c1b784cc9017 0xf9e15f83e6904f 0xc32418c5371375 0x206c247430d9036) (w 0x1ca629b8728891f 0x1ffa365c1130d95 0x14cc2ea47ff81ea 0x14de29b86268a67)))))))) (q (q (q (q (q (q (q (w 0x146a2eac1df0559 0xd04305451b8a62 0x189e20284128c17 0xae23d6c7ad0b0d) (w 0x5fa1ecc3dd07b2 0x12042da417f89be 0x19cc12687368903 0x1d3c06987269037)) (q (w 0x34c2e148338d6a 0x20f606286908b87 0x1c323dac1d30f69 0x90c3cd47df8fbe) (w 0x1622420c71d107f 0x90c3bc48438902 0x1b040e98646908b 0x1a4c14687389093))) (q (q (w 0x98c290481f903e 0xeb417982c109c6 0x118c526846890a7 0x21b61888a6a90ab) (w 0x133a3dbc3150f6d 0xf444ad8075023e 0xdd448383150762 0x138442a43159482)) (q (w 0x21c6441828089c3 0xd443dc1890d95 0x1b2a440c25d04b6 0x1b12000c5810002) (w 0x1fb2444c669049a 0xa8c38e47fd8ffa 0x2276309871a9127 0x22864f3829d0055)))) (q (q (q (w 0x1cac06289770d25 0x9ec34a48a59292 0x145404c81fc914f 0x22ae0b780e29153) (w 0x1ca457ca1d0e29 0x71c251407383b2 0x32413d80e29163 0x233e12686669173)) (q (w 0x8fc4a081670a81 0x24c4de4167847a 0x57c0ab841291c7 0x2076243881c91cb) (w 0x1ea473c8f50679 0x1c2c451407b87f6 0x120216cc3fb05b2 0xfcc3974481905a))) (q (q (w 0x268438d470b8e62 0x23be0b787d291d7 0x2212478c1df0849 0x190a442c3430682) (w 0x34c1e548f38212 0x129247ec35d11ef 0x12e43b047b18f62 0x1024201876f0f06)) (q (w 0x1ae440a86be8973 0xe5c16047618d7a 0x2f605e89270a12 0xe5e4c785150d61) (w 0x1b043f781950d05 0x205621c890a8f07 0x6c44187b113fd 0x77c1a182a30852))))) (q (q (q (q (w 0x205640a82a51216 0x9c00f87a10179 0x1fca00fc0a10476 0x130c03f820d0e02) (w 0x20540038509003e 0x229408585ca803f 0x77c3e785150a9a 0x1b1c51d819480ff)) (q (w 0x221414c40bd8d12 0x8360ef84250b4a 0x153410689f30179 0x6c00f89e70f9e) (w 0x1fc358420d8546 0x6c00f820d131e 0x7e1cf82a50546 0x18a203fc8850035))) (q (q (w 0x42405f839701f6 0x14241c987db07a2 0xa940ef82c113e6 0xa8c19a807f0036) (w 0x1c1cf829d003e 0x78200fc33b0686 0xaac252407f8252 0x1a4c14e869083c3)) (q (w 0x19140e980fb0486 0x1a9446786a5021a 0x1c5c38786f8841b 0x84c08980670456) (w 0x38c2b08515039e 0xcee298827d01f6 0x259c4b58023126d 0xd7c1a68238872f)))) (q (q (q (w 0xd3645a82ea8473 0x5fe160817f0759 0x44c08b88590dc5 0x136630f84d88987) (w 0x115c294864d0966 0x165c2fd846d03ca 0x9f43f084250a9e 0x12ce32684d883cb)) (q (w 0xe8c3ad828913cd 0x16fc22984b1065e 0x541d342898b9e 0xf0403683630a86) (w 0x1e3414484bf11a6 0x16c417782f1085a 0x173c3c287490dd6 0x213c2cb85fb0926))) (q (q (w 0xe3c24c80290912 0x11b428d827d0fc2 0x5ce2e2873702e6 0xadc42583f30869) (w 0x146c2cb85fb02e6 0xa423684b30c9a 0x73409087370932 0x5ce3c281d10dd6)) (q (w 0x35a144c2a70d89 0x7bc43a840102e6 0x10cc0f284b3095e 0x10942a787850dd6) (w 0x11b413e84990052 0x215a014c7370f2a 0x8f401440d78512 0x3e402684948053)))))) (q (q (q (q (q (w 0x5ce14f81b6809b 0x167c0dbc1df03f5 0x132c1a1875883cb 0x2064361804f0cc2) (w 0x1a41e542898e0e 0x124c2a880cd0a2a 0x1160228522856f 0x1f820b9c1730511)) (q (w 0x4b6326812d0436 0x12fa144c2a31275 0x14e42ba81eb06b6 0x11f42ec85fd0bfe) (w 0x6440ae849b03d7 0x169c17780330032 0x213c25e87c30c0e 0xfcc22d83210912))) (q (q (w 0xa8c22e801a82bb 0xd6e028866885e3 0x13921b1c0530cdd 0x71432143a789a2) (w 0x221a1e0c353055a 0x199c08586430202 0x7ec2cf83c1051a 0x4041ad43c18cde)) (q (w 0x14b414f83c0884b 0x16d21e0c6890d0e 0xd0411c44358682 0xfcc23d85168473) (w 0x152c1ed862d048e 0xd3c14081cb039e 0xd5c33d84d303f6 0xd341b481730c86)))) (q (q (q (w 0xd041af823906a6 0x14b41e0867304fa 0x1a2424c866b0d0e 0x109433341cf8cfe) (w 0x118c34043c187be 0xf041e284a705f6 0x19ec47c84891012 0xe4c1ff864306ae)) (q (w 0xd4c1a681df06d2 0x73c344835f0472 0xd8a0e7c3410cee 0x190c1a086770512) (w 0x1f9c4ce434d86a6 0x73c50c834c86c7 0x123c374866c839f 0xd361b483b1120e))) (q (q (w 0x214c03b8235040d 0x21bc1b582f90762 0x8d60e7835f068e 0x190c1a0835b0ced) (w 0xaf436f43c186a6 0xbaa1edc35f0682 0xbae1af8341057a 0x92c22a818d03d5)) (q (w 0xb1c16683dd0062 0xd8c25386150bf6 0xfcc22d8445097a 0x187410b41eb85fe) (w 0x7ac30a82c707b2 0xd5c2228363094e 0x162434083f305d6 0x199c0ef83db0cf6))))) (q (q (q (q (w 0xd0433b83c10202 0xffc1af82bf070a 0x19f433a866b0cfe 0x5cc0e7850f0932) (w 0x2ac49d41eb846a 0x77c1b182c30766 0x21a407f84f28157 0xd6c055868108e6)) (q (w 0x8d40e7835f0caa 0x2ae0f583410cee 0x73e1af83470699 0xd4c32180ab0cf5) (w 0x1f2c33340ab839e 0x2ac34181c70202 0x73e2fb82a10ce6 0x1f2a0f5c1050c85))) (q (q (w 0x30c3334217838e 0x16a42eb42358216 0x1a0a163c0ab0d06 0x7860ef80ab03c2) (w 0x19c432182350b5d 0x78415682c703a6 0x2ac341850b0852 0x18142cf81cf0cd2)) (q (w 0x190a0fdc1df03f6 0x199c08582358c5e 0x7ec49d82c704f6 0x7ee0b981cf0cd2) (w 0x19ca156c1d301f5 0x20c01041fb83f6 0xb1e46288ad0cf6 0xb363f9834914a1)))) (q (q (q (w 0x73c334850509be 0x74c32142eb83f6 0x10a447a80370692 0x19cc400868905d6) (w 0xa24055868303f6 0xf9c1fd87e4806f 0x7ec0e78669059a 0x166c33d42cd8156)) (q (w 0x25d413880831016 0x167c2ac80610cee 0x71c16686890532 0x77c16380370cde) (w 0x7ec33981cf0cd2 0x1a1a01bc0ab0d06 0x1a2440081e10856 0x167c30282991062))) (q (q (w 0x7ec33981c7036e 0xdc33f80ab0d06 0xdc144801a806f 0x2ae0fd80dd006f) (w 0xdc47a834914bd 0x19dc0fd81cf0cd2 0x1f5433b40378156 0x73c01b86690686)) (q (w 0x2ac1e386428157 0xde01b81cf0cd2 0x5ca055c99902e5 0x25840b940dd9002) (w 0x7860448036839f 0x12dc0fdc4cf02e5 0x972163c35707e2 0x254a13fc27f03d2))))))) (q (q (q (q (q (q (w 0x30c35241e183c2 0x4240f042cd81ae 0x1ccc3eb828085d7 0x1554393428183be) (w 0xd36030875d0e9e 0x11ea1adc1df0f61 0x182c2e643c18322 0x34c2de43c787f6)) (q (w 0x7bc11e888087b3 0x201c0b943db82b6 0xdd61ba817287bb 0x5ca1f3c4c902e5) (w 0xfec0b94425899a 0x1006257840087f7 0x5ca105c4af0415 0x77c281445389c6))) (q (q (w 0xdae1b5817288ab 0x5ca1b7c36f02e5 0x12bc1c1437386e6 0xdee1bd81728707) (w 0x127a231c1df0945 0x77c28b447d83be 0x124e0ef85188913 0x5ca24fc4df02e5)) (q (w 0x77c25242038406 0x129625788768947 0x5ca1ffc4af07fd 0x22ec0b94325864a) (w 0xbf617e8172894f 0x5ca136c26d02e5 0x20140b944b19236 0x13263f28172896f)))) (q (q (q (w 0x1112265c62502e5 0x77c25e444583be 0x13360ef84e6897b 0x5ca09dc13b02e5) (w 0x77c28a44cf8c56 0x137e0ef893089b3 0x18e2271c7c902e5 0x12bc1bf44e7895e)) (q (w 0x13ce381817286ff 0x5ca281c4af1181 0x12bc2f145158e0a 0x14664b181728a2f) (w 0x552076c0ed02e5 0x25ec0b94155895e 0x25e0ef80968a37 0x5ca296c1df0a95))) (q (q (w 0x12bc1ac45318b9a 0x152e4cf817286b3 0x13c20bdc17b02e5 0x12bc46f44f1895e) (w 0x16264af81728aeb 0x5ca2b0c1df0ac1 0x22dc0b945a7934e 0x15960ef85648b7b)) (q (w 0x1652221c44302e5 0x24f40b9459583be 0x38e0ef80e28b9b 0x5ca2d7c1df0b5d) (w 0x29640b945d99192 0x17f647a81728bc7 0x29ca077c0ef02e5 0x77c01045ff895e))))) (q (q (q (q (w 0x122e257848a8043 0x5ca312ca7702e5 0x7740b946299482 0x5cc0ef80f083bb) (w 0x1316262817281e3 0x13d21f5c1df07d5 0x77c3fc44f5895e 0x18e60ef86f88c57)) (q (w 0x176a132c1df04c9 0x77c22d45db83be 0x9860ef826088b7 0xe02063c0c702e5) (w 0x12bc38f4381895e 0x12760ef849c8cab 0x1dda223c4af088d 0x77c3df4661895e))) (q (q (w 0x19be41381728cdb 0x22a2361c70102e5 0xc540b946f983be 0x1c60388172862b) (w 0x22e2380c1df10e1 0x77c3da470383be 0x1b4e0ef86d28e0b 0x5ca37fc1df0dfd)) (q (w 0x239c0b947078f6e 0x138627081728e3f 0x22aa16cc2d902e5 0x1ec0b9475983be) (w 0x5fe0bf817280f7 0x5ca257c4af0971 0x77c45844b98dea 0x12ce0ef84b28deb)))) (q (q (q (w 0xada075c0eb02e5 0x77c0ae42b783be 0x8e611c817282bb 0x5ca0efc1df06c5) (w 0x6242ea4173878e 0x8ac2a0827904b2 0x153c2d2823f047a 0xd8e3eb873284b3)) (q (w 0x8021e3c3f310b1 0xfcc2b542018a56 0x25c397452b897a 0x10ac303456b8e62) (w 0x1cbc515870c8eef 0x186c10747b18e62 0x1ede120871c8f6b 0x193a3dfc1ef0dfd))) (q (q (w 0x174422247c9821a 0x128a1f2c3e50fcb 0x6dc49d86051136 0x42c327810903a6) (w 0xd040fe47e78e3a 0x1f9c08581010d5e 0x1fe614f88c28fcf 0x1132400c0d704b5)) (q (w 0x12c41af444d833e 0x20444664805891a 0x201c2268358900f 0x30c06b444d900a) (w 0x153c12d824313ea 0x9d411388f10b5e 0x201c1ac82950522 0x89c3ef880503de)))))) (q (q (q (q (q (w 0x201440383590522 0x1134246841a81af 0x201c1ac819f01ae 0xa441544295900a) (w 0x89c14a880706b2 0xb041c980d5100a 0x123443486f30916 0x201c1ac819f01ae)) (q (w 0xa4427840d5900a 0x75c4a840d78256 0x12f20cfc127135e 0x1db410741d78f86) (w 0x159c2a3861b0bea 0x1b4414ac23d047e 0x61c28784990e5a 0x106e2228615111e))) (q (q (w 0x45414a82290c4d 0xa4428f84d10976 0x61c28784990836 0x111430a888f091a) (w 0x1c2c14881b48837 0xffc30184f90836 0x123406b87de836b 0x6d4490872e8523)) (q (w 0x6d624682270522 0x1a74148c27b0b5d 0x25f414a441b94a6 0x44c0b2876f10c6) (w 0x21d412d82430192 0x61c287849904f6 0x23c42a781ef07fe 0x106c2228615111e)))) (q (q (q (w 0x32606a8a07036a 0x1d1a226c3f30d3d 0x123428f84d10c06 0x90c22682948beb) (w 0x1a6c2fa819910c6 0x185420d80c90d1a 0x6d40f78445111e 0x61c287849907fe)) (q (w 0x67a064c0d5140e 0x147c1ac84d10c82 0x219425d41b5891a 0xd66222861507e2) (w 0xd6443182430599 0x27f40cc887504b6 0x9440f781b504ea 0x324503848d044e))) (q (q (w 0x111430a88f10a9e 0x27f41f684008333 0x1f7a0cfc48d033e 0x3240cf80d70332) (w 0x1bea064c48d044e 0x32440240d7837a 0x73c03b85bc8193 0xb942f140778a32)) (q (w 0xdd41da889505b6 0x2a426c86ae8333 0xf4405f81990106 0x1d42de40a986ea) (w 0xf4402180a90d9e 0x2512021c3750c52 0x10c07a80bb021a 0x66630a84448153))))) (q (q (q (q (w 0x1fb20cfc2790ad1 0x1eec3e741b59012 0xb6e1ae866c859b 0x14aa1acc7fd06f1) (w 0x6340bc437988da 0x11362d185d68837 0xd04442835b0d81 0x1c14362448d8036)) (q (w 0xd0c28586c10c8e 0xe9424684290682 0x1adc15184450ba2 0x2222246c08306ae) (w 0x2943f983930a12 0x34c2ab448d891a 0x195c32885cb0a33 0x44188829d0aaf))) (q (q (w 0xccc1ab804f05f6 0x20c03c848d073e 0x146628c859a873f 0xe7e1a1839f0bad) (w 0x17441d283430ffd 0x279c151801b088a 0x20c058801f053a 0xe7c246807906ae)) (q (w 0x13c1a180108163 0x2c405082a30036 0xb02008c48d00f2 0x1e8420088c706de) (w 0x247a050c42710c2 0x1dcc395869902de 0x156c2c988090796 0x155a058c535114a)))) (q (q (q (w 0x6c0588107009e 0x20c17d83130546 0xa74246863306ae 0x1f64199839f0022) (w 0xb344ed40118022 0x27fc00d40b186ae 0xb0c04180b0873f 0x1f7a008c0110756)) (q (w 0x153414f89f50832 0x13c50640b18f9e 0x2c400d448d8686 0x2cc0418109091a) (w 0x212429940b18022 0x1af41a183410d82 0x8c05080b10d8a 0x4403c80b7004a))) (q (q (w 0x28431a87f28143 0x10ac21683bc8143 0x128c1d283c50646 0x18142e7855108c6) (w 0x1ae442481b70f9e 0x1aec35986bd0d82 0x90c35240b186ae 0x3e414f80c5117e)) (q (w 0x20c28481090b32 0x1c143ba40c58fa2 0x142406287790cae 0x1f3c2e783a511e2) (w 0x8c05580b106ae 0xccc17d82bf0636 0xe4c05b8025000a 0x1e41c1837d070a))))))))) (q (q (q (q (q (q (q (q (w 0xac05980b90142 0xd0c1a080830022 0x1c5428c870c804b 0x1f7c28c88448143) (w 0x123416e40a18142 0xdaa058c0110036 0x2c43f983690702 0x28203cc079004a)) (q (w 0xe4c28482dd053e 0xccc26382fb0fe6 0x4401283ab00f2 0x4607f83570106) (w 0x4a446184a903fd 0x133c5218207101a 0xfec271811b0302 0x1202012c2bd0b9a))) (q (q (w 0x1b6c1b340798bda 0x176c166838700da 0x1364017805d0592 0x1bec1c789d48143) (w 0x1752058c7e106b2 0x2642e940b39092 0x5bc22d40b78e7a 0x31615a82b10036)) (q (w 0x444ba40ff8e4a 0x16fc197412984e2 0x7fe15882af0f9e 0x1aca103c0610d65) (w 0x4a439e4271854e 0x9f41ed82988637 0xacc15a886a86cf 0xe16030873a8707)))) (q (q (q (w 0xe1e15982b111ed 0xb321c1c1990705 0xdd43e343ab8132 0xef4197873a877b) (w 0x1f3c2a883870e7e 0xac415784bd0fc6 0xf161c38270865f 0x105a1c1c3830e49)) (q (w 0xabc15a813703ae 0x7fc1a0873a882f 0xad4157885c8903 0x12a409487408953) (w 0x1744447873b016e 0x1bdc359844500c2 0x62c49c44c78542 0x105e20b87408a33))) (q (q (w 0x11e187804704cd 0xe5a133c4c70705 0x89c20b839787f6 0x99c0ff873b0dee) (w 0x105e26380ff0e86 0x174c04681030ce9 0x105e3f284170e7a 0x15441c383bd0e7d)) (q (w 0xe5c3a084a90bde 0x99c3f28743016e 0x1cec20b86b301fe 0x1bdc263872503fe) (w 0x6d41c340ff844e 0x1c920ffc73f036b 0x99e07f829f065e 0x7fa197c29f01fd))))) (q (q (q (q (w 0xff4197872500ee 0x3fc138822704ce 0x99e15380fe83ff 0x1cf413383ab0d65) (w 0x7fe15982af03fe 0x7fc133c32f0705 0x2de05b827083ff 0x11ac121826d0e91)) (q (w 0x9b625e85fb1006 0xf1439f8077016d 0xfec3e785510b9e 0x7fc133829f0e4a) (w 0x1d2a05bc22701fe 0x12f42fd88d304da 0xac413380b70e86 0x2de2408745056a))) (q (q (w 0x3fe05b82a30e1d 0x114c3a5827d0ac1 0x16740a688a30582 0x123c39281e3017e) (w 0xc7419281fb07a2 0x1c3c1fd80ef0bb2 0xc2c22441ff816e 0x534451829d0582)) (q (w 0x1c3c1fd80ef0b3a 0x7fc1b7887d016e 0xa7439241ff87f6 0x1d0c05b870f018a) (w 0xa7438740c583fe 0xa8c06241ff816e 0x2352062c0b70e1e 0x1d0415a82af03ae)))) (q (q (q (w 0x1d2c13a844284cf 0xa7439280fb0b52 0x99c3a486f7038e 0x2dc38780c501fe) (w 0x1bdc1a08384818b 0x1d1415286b301fe 0x31605b870f018a 0x1c3a07fc36f0d85)) (q (w 0x1bda133c0b7054a 0x1aca136c2a5040e 0x2dc38782a5036a 0x31439f81ff0e4a) (w 0x6d61338206818b 0xe8c27f85090e91 0x1f3c29685cf09a2 0x31415982b5055e))) (q (q (w 0x1bdc0da873b0636 0x23542828748836b 0x1ea421483410e8a 0x14b422284d1111e) (w 0x31415982b5055e 0x1c3a062c1b50e82 0x31439d80b704da 0x2de05b870f0546)) (q (w 0xc5c3f9849f028d 0x21541ee83290906 0x1624110826b05ea 0x132c0b183e703f6) (w 0x5341fd8007000a 0x182c28a40c58156 0xfec15e84cf098a 0xd1c28a41b58996)))))) (q (q (q (q (q (w 0x6d41be82d90582 0x1e0028007018a 0x10fc270849f113d 0x58c1fd80070a12) (w 0xb02003c0ab0996 0x6e40bd832905ee 0x53c26580ab053e 0x1b0a062c00707f6)) (q (w 0x1fcc305814706e6 0x7fe0b18119062e 0x2c2c481b506f9 0x6e42e6832903fe) (w 0x53c26580ab053e 0x316062800707f6 0x2ac1fd823303f5 0xfec11984ce829f))) (q (q (w 0xdf20dac0c50156 0x2ac0a781b5007a 0x112201ec00b018a 0x113c15d829d03fe) (w 0x1c265816307f6 0xf405580c50292 0x10fc44f84e08293 0x5220a7c16307f6)) (q (w 0x2ac1fd814f0c16 0x80c08c41498996 0x31401e8149099e 0x1e1fd80ab000e) (w 0x1c1fd8329112d 0x14c2062c5fd007b 0x113c01381190626 0xfec24b81270c6e)))) (q (q (q (w 0xc5c00282e6804f 0xdcc1b580270682 0x1c19485cd07ba 0x3141fd803d057a) (w 0x4ec150814a8293 0x238421e894f0b12 0xf4267898d1436 0x3140a483fb07ce)) (q (w 0x8dc3fc85888277 0x49c1d88637089e 0xf7409d8497004e 0xaf400383290b9a) (w 0x3141fd803d099e 0xcc418b40c58292 0x1734062800b0277 0x3161fd80070652))) (q (q (w 0x98c19888d1052d 0x121c229852105f2 0xf426780c510c6 0x1c1fd83dd0b9a) (w 0x42c22986fc807b 0xbe417983550582 0x15642cf85d4818b 0x5241ad87828293)) (q (w 0x137c21088850852 0x60411982a50212 0x9d408d8025052e 0xbe42ec852106e6) (w 0xb7c16088a108a6 0x9ac06282e305ae 0xf40ce845f07f6 0x96003848508fe))))) (q (q (q (q (w 0x121401284cf112d 0x16d2012c00707f6 0x9425880c58fe6 0xfec062402587f6) (w 0xafc1988918818b 0x1c1fd84e3018a 0x5cc135817a800f 0xafc26780ed0682)) (q (w 0x117c01283fb057a 0x1a062c03d000e 0x3b20a4c0c50b0e 0x117c01282bb06be) (w 0x524062803d000e 0x9646e866c800f 0xf633b81950e99 0x3a2062c4ed0581))) (q (q (w 0x24aa076c3d3129a 0x232c07c4149945a 0xed41ba8006829f 0x16f4003416385ca) (w 0x167c418884082e7 0x43449d417b836e 0x28a40298a0d0303 0x17c02c853880a7)) (q (w 0x20c4ba4059816e 0x16ac07c405f8056 0xbb422a4195816e 0x1b820cec4310822) (w 0x6d608881171442 0x6e600d82a1141d 0xb9405541ff853e 0x197a011c1630046)))) (q (q (q (w 0x175c38e4163821a 0x8860d680e2840f 0x8ce1b187330502 0x6c06c80e5017e) (w 0x56c3ee40d98546 0x38c14081e90312 0x1e0437284d90ac2 0x2dc1b187330d82)) (q (w 0xfe41d88766846f 0x1d405f87cf0a9a 0x1c7406f86c100fa 0x26426c407581b2) (w 0x17540ad87fa81b3 0xf4206fc5a50a9e 0x99e1bd826380ea 0x1e72135c98b046d))) (q (q (w 0x116423585130a4e 0x19b41e984d105f6 0x9d42fd826306ae 0x1e445178565097a) (w 0x99c39981ef00ea 0x1e2a136c9d90036 0xfcc09782f70846 0x152416184bf0462)) (q (w 0x1fb422282cd109e 0xddc3b383570132 0x10043c882a70d82 0x224c13380750c42) (w 0x9c61b883070582 0x1c740f7829f0e65 0xf4c13382710546 0xa841cf807580ea))))))) (q (q (q (q (q (q (w 0x9c41b8833e84e3 0xa94136871c84e3 0x6c4ff827100ea 0x2794407407580ea) (w 0xcfc03a426d816e 0x6e403ac26306e2 0xfcc3c84271853e 0x1d409c87568503)) (q (w 0x164c37640758d82 0x1b0435084190ab6 0xe8413887330212 0x1d438e81ef0132) (w 0x1b0413382710e66 0xddc13140758ece 0x98e081807580ea 0xf3c03ac2a500e9))) (q (q (w 0x40c1d0426384c6 0x9c6152871d04cf 0x197c138862f0d81 0x42434187b70216) (w 0xa5c04084d8852f 0xa9e13182710d82 0xa9c157c10d03c1 0x1d5c52b82710d82)) (q (w 0x8da153c2710d82 0x204032860d053e 0xa5c13886c104c6 0x8de15383430cbe) (w 0x197c11b862f0e39 0x1b040458683021a 0x1b0404084d904e2 0x98e138829704c6)))) (q (q (q (w 0x8dc38e80a70691 0x43a153c2630ece 0xa5e153829704e2 0xa5c29287f314a9) (w 0x98c3b382a70cbe 0x17aa131c2710d82 0x2dc1dc4297816e 0xac605b853e854f)) (q (w 0x1512159c0b70a85 0x2dc15c42b5816e 0xaee05b85b08573 0x14f216bc0b70a71) (w 0x2dc1f142d9816e 0x34605b80d085bf 0x4ca171c0b70afd 0x2dc4b24133816e))) (q (q (w 0xb9e05b858c85cb 0x211a179c0b709b9 0x2dc24a4307816e 0x7e605b81f88637) (w 0x20aa18ec0b70c71 0x2dc2f44325816e 0x18e05b8062865f 0x132001c0b70005)) (q (w 0x2dc0ae404d816e 0x28605b80a082bb 0xec41b587f303fd 0x7ec1618a1e816f) (w 0x223c11881e3075a 0x6c1f484450a92 0x44041878b053e 0x4a414e871d016e))))) (q (q (q (q (w 0x229205bc29f0372 0xdbc3f941b981ea 0xa942b680db0fb6 0x1b020ffc00b053a) (w 0x197a198c0e10b52 0xcc6198804f0b52 0x2fc1a085a90465 0xd1e40f82a30036)) (q (w 0x15b21b8c0c301c5 0x15b21a3c86d068e 0xcc21a3c34701ce 0xcf419f852304ea) (w 0xc441e683690f5a 0xcc62b6801b068e 0x107436c83410731 0x148437e821d0476))) (q (q (w 0xdfc1c9844701b6 0xf34008879f0666 0x7fc14e8331068e 0x7fe151856d0622) (w 0x1eb443989570a45 0x36c14f83cd06d2 0xc4444881ff0082 0x1c5c18e421d800a)) (q (w 0x7a40f986af0e36 0x54c2b085af022a 0x1409781510ad6 0x35c0dd41518586) (w 0xccc1ff868502a2 0xa7c10e881f017e 0xc4444881ff0082 0xc4431480db01c2)))) (q (q (q (w 0x1bec0e98a0c82a3 0xc440a883d2843b 0xa7e10e884082a3 0x112c00680d7034d) (w 0xfc248829f0286 0x12942008399103e 0x1fcc19a83cd06de 0x7fc00583410686)) (q (w 0xc4400281510a76 0x36c01d80e70082 0x2642ae83f88077 0x1bf41a1807e807f) (w 0x144425581a1092e 0xe4419587ad0376 0xec34284670b9a 0x104188853b0666))) (q (q (w 0x54400280e701b6 0x1a2a002c31107a6 0xef201dc6c70e52 0x1fe34288b307fe) (w 0x1fc1fe80770f3d 0x35e0ff856d01ce 0x116c2dd846f0605 0x257438682b51372)) (q (w 0x1b34475871b0e3a 0x1fb42fc80990122 0x97c43c872282a3 0x2574104870d1372) (w 0x36c05f88eb0e36 0x1fb42fc88f10a9e 0x1fc0ff856d01ce 0x25a0d0c0050036)))))) (q (q (q (q (q (w 0x4dc15a842d0b6e 0x1ccc39786d10f62 0xa4434f41a78f7e 0x68404781a70e62) (w 0x1364447801502a2 0xefc19680d7088a 0x6c06d80bf005a 0x39c03f8341000a)) (q (w 0x205a06bc1ff0ada 0xc1c2e082cf002a 0x173c0e1802b0a82 0x1dc10a81ed031e) (w 0x13343ac87cf101e 0x1b040b781370f7e 0x1aa435f86bd0d62 0xff41df86af0d76))) (q (q (w 0x63e0f8823082a3 0x1fc1a080d702a1 0x1400d81ff005a 0x15b407080e7017e) (w 0x1fe1ab87c6805b 0x1a141f88199097e 0x6c3df81ef0d7e 0x7fc35780bf000a)) (q (w 0x15b407380e10d62 0x19bc3d6852281af 0x9d414181e30d8e 0x35c48187590dfe) (w 0x1400d868b0d62 0x38407380db017e 0x35e188856d005a 0x17343f9836f0619)))) (q (q (q (w 0xb42b680410622 0x1c3443380e28083 0xd5c252803f12ba 0x1400d800b079a) (w 0x35c19982c3017e 0xc4401688910056 0x15b4073804103fe 0x1c8c14180e28017)) (q (w 0x6c4ae86910e1a 0x2fc002800b01b2 0xac06b80e701b6 0x15b4188802d1122) (w 0x1fc01f400b83fe 0x35c19982c3017e 0x2c0ff88910056 0x87c016856d0622))) (q (q (w 0x160ff800501ae 0x47c00289d91491 0x181a005c94d000a 0x103423e402d83ae) (w 0xfe0db880f0c0a 0x1502020c1890d91 0x91c37d828b0496 0x35e4c5823280ff)) (q (w 0xd612d803504b9 0x3662b0822b09b1 0xa5206dc4610ba9 0xfcc13c87c30c2a) (w 0x3ec37d84bd088a 0x1b943c087910486 0x39e01886ca81c3 0x15020a8c04b05e5))))) (q (q (q (q (w 0xc3c005419985ae 0x69e1fd85888343 0xb320aec15d0a55 0x91426d41c38786) (w 0x17416c809c83af 0x13ba04ec0570b36 0xb9c09041ff86ee 0x85626884888413)) (q (w 0x1a8210fc2d90b65 0x16ba106c6a7041a 0xa43d1423394c2 0x8de11b85dc8053) (w 0xa461b5849f0849 0xb8a105c20b04e5 0xaf40ee429f80ba 0x33426c417f82fe))) (q (q (w 0x5c00c809683bb 0x6ce0ad81b2857b 0x27e411881e3058d 0x9e436b42c7826e) (w 0x1c5441e84d8859f 0xacc2b942e38fce 0xd74395413f827e 0xaac1ed430783de)) (q (w 0xc4604c876a861b 0xcba03ac0750bb9 0xae4112432b861a 0xae6268852c844b) (w 0x164c0db859f06cd 0x1ee439c43318fda 0x282a19ac77b0e46 0xb3400c82ed05b2)))) (q (q (q (w 0x168c19842d987ca 0xd9e3f38690868f 0x2c2004c0090f89 0x2a438840b184fa) (w 0x6fc06f40a98132 0xfdc15a85e486e7 0xdf6123894086ef 0x19421bfc10b0ca1)) (q (w 0x1440f08383821a 0xa8c38680b50b32 0x7260e487cf0a9a 0xe1639082af1489) (w 0xe1e121835303f9 0xe1400d82a3065a 0x84030801b0546 0x21ea0e4c1c9065a))) (q (q (w 0x90c38643918e2e 0x206a1cfc2a3072f 0x6040fe43a18212 0xeae084867a8747) (w 0xa8c1dac2430e29 0xee63bc80610036 0x29c418241c98392 0xd741f580910ebe)) (q (w 0x15402d897513ce 0x842a8884f0106 0xc1606987cf0fda 0xef615189e90035) (w 0xef40e483411451 0xa8c1a6801a8393 0x13c1a18650869b 0xf1609489e68787)))))))) (q (q (q (q (q (q (q (w 0x99412582790d45 0x1612132c2d70566 0xd1432843db85ce 0x744179854087bb) (w 0x8413c82770062 0x7bc2b084cd065e 0x1e1437587210f36 0x4e439343e381a6)) (q (w 0xf9e085898287cb 0x14dc45382a30036 0x1d5c07a88f10b4a 0x7241fbc3e50272) (w 0x105e12181fc881b 0x105c08681e10745 0x10343ef83e30042 0x42433b41e18392))) (q (q (w 0x10340f08a2887c7 0x7841dc874e83c3 0xee61a1879283c3 0x45436b441d83c2) (w 0x9e425786ff02de 0x25d40e38305048e 0x213c041801b1062 0x8415185a50afa)) (q (w 0xcb420588f10fda 0x27fa182c0d3044e 0x6c210c0d70216 0x1a92211c0f50546) (w 0x13c13d86630216 0xa8c2d2801b0a6e 0x1074211830511e2 0x19ea182c1c903c2)))) (q (q (q (w 0x1a64218c109049a 0x23c42d2853704f6 0xc1421ec7750ef2 0x2102182c1c9083a) (w 0x166a20ec3050392 0x15a430b87d102a2 0x9dc11f81ef0a82 0x102c0e980db04f2)) (q (w 0xc143ef40db81a6 0x279c3dc836682a3 0x8743e8827b0252 0x10740a8834311e2) (w 0x1de20a8c30503c2 0xc140a881e1876a 0x8404c83c482a3 0xabe157871a860b))) (q (q (w 0x17141b280990745 0xf2415b8389056a 0x105c15782ff0b86 0x34c010805d070a) (w 0x154402b84c30fbe 0xabe3f685f90f9e 0x194a1b3c40d03c1 0xabc5144385821a)) (q (w 0x544003840d06ce 0x42c15187f4855f 0x215a1b3c27b0d4a 0x167c2c8825f0546) (w 0x97e06983670a6e 0x8221b3c3b9055d 0x8262c086ff0dc6 0xed6202840708f9))))) (q (q (q (q (w 0x4a44f380910412 0x91c12582790c0a 0x16a40e381b70042 0x34c12f82a30036) (w 0x724003842306ce 0x97e157822702a2 0x1caa1b3c16f0dad 0x7260e4825f087a)) (q (w 0x1f7a0a8c151000d 0xc14390425f8392 0x9ec048831c860b 0x1f9c38d86910042) (w 0x91c12587170d9a 0x4a44f380d30486 0xabc0a8825f060a 0x860e481e10392))) (q (q (w 0x54607a82a31309 0xb04434839307a1 0x8820e4c48b0446 0x9d41e886fb017e) (w 0xb0443485230726 0x6c245847f06a2 0xc6c1be80fa83c3 0x16c3a886d50eba)) (q (w 0x88407d425f80c2 0x97c09c875d04fa 0x29bc151801b03c2 0x546010815107ca) (w 0x1320f0c0fb06d9 0xacc2bc422185e6 0x1cc3de417782ee 0x71c2a7830c80e7)))) (q (q (q (w 0x1c843cd832f11e2 0xc9212fc7850dd6 0x7340e8805700ba 0x1c843cd82af865e) (w 0x169a182c7850dd6 0x8c0e7895b10be 0x1882011c3fb02e6 0x23b40054173817e)) (q (w 0x5460a883f68017 0x1ba4057810901d1 0xf4448383b1091e 0x2be1af82bf06d2) (w 0x1ce06a847300e5 0x18ec34381090d49 0x6c03987a30482 0x1c84502809903de))) (q (q (w 0x24ea039c9e70e6e 0xe1c03940d58212 0x54407a8021015e 0x1d6c12f873680e7) (w 0x9ec0c0821c815f 0x1912074c6910e3a 0x90c3f3425f821a 0x90c3f380e886a3)) (q (w 0x54403980af0fbe 0x42c2a9407388a2 0x51c28d8355028a 0xfec46b87a705ee) (w 0x49c0c240af8046 0x2ac4518637004e 0x112407e830b029a 0xa8c1fd80ef0046)))))) (q (q (q (q (q (w 0x841de80af10fa 0x8e03983fb01ea 0x129c1b7807b034d 0x194203dc35f004f) (w 0x1c9c055c0510692 0x1a4406184d8815f 0xc141a883050486 0x2a4013807b015e)) (q (w 0x8c1fd807713ce 0x8c514802100e6 0x3b428886088047 0x1418787f307a6) (w 0x2e187800a80e7 0x1bb2011c0210046 0x1cdc39086a503de 0x2a60b5825a80f7))) (q (q (w 0x1bac39b8857059d 0x2be10c801b0f0a 0x3a6061827b01b1 0x1b92076c5bd13cd) (w 0x1362077c11114ca 0x52c2eb4127853e 0x260c0868676828b 0x25020a3c0f500c2)) (q (w 0x9340a3414d8636 0x51e151801b140a 0x283c03085a30eb9 0xd040a3415181ea) (w 0x148c23586f4834f 0x18142d48275053f 0x6c0d38075036e 0x23ec01080050546)))) (q (q (q (w 0xbde0a380230802 0xd0c3c985a31401 0x1447d807505ee 0x1004151801b0042) (w 0x860d38023028e 0x51c0108023018d 0x6c29b80d680eb 0x3d40db82a30b3e)) (q (w 0x51e03a881f034e 0x28bc07d827d06e5 0x23c439987810f3a 0xc16084867285ef) (w 0x1e1c3778a3f0dad 0x93418285a304f2 0x14dc0e38219015e 0x167c2be801b05ee))) (q (q (w 0x102c0db88f10546 0x840118147044e 0x7f2010c075034e 0x24ec4fa810d01d2) (w 0x8406a80210fbe 0x2be01087de80eb 0x3b2014c2430051 0x19c18e40ed8132)) (q (w 0x1c5c36681478426 0x30c07486ed0832 0x207c37d89f502b6 0x23c42a787cf0a9a) (w 0xbde04185bc834f 0x8721aac34100e9 0x1a4438e827b0686 0x4244fa43698fce))))) (q (q (q (q (w 0x2bc1b480e91276 0x86010807506aa 0xdc2014c0291081 0x175c390407584f6) (w 0x24418f894a815f 0xc7e00a83eb11fa 0x1e243be86e106cd 0xd9e121871886ab)) (q (w 0x15021b4c3310f31 0x11d422b436d8636 0x4cc136437182d6 0x33c06581e904db) (w 0x6c42b87590aca 0xdf63ca86eb0f0a 0x1a9408583411489 0xffc431816500ea))) (q (q (w 0x115c43f845a870f 0x180430f820f04a6 0x185413b82790a8e 0xf443bc43bd888a) (w 0x7a418e80bf01a6 0x14b425d835703e6 0x111430a86eb0f0a 0x5ac0c88456878b)) (q (w 0x5ac151837c82d7 0x1e1447283bd0df6 0x1e541f984990dd6 0xe1c222888f0f1a) (w 0x1ea1c3c7370f46 0x153c2fc838701aa 0x1ee01088f10fda 0xaac291846b08c5)))) (q (q (q (w 0xc3405740d584ea 0x1e1406a86fb0b52 0x153c0db86050e6e 0xaca057c45111e2) (w 0x136422d80150066 0x83c0f9825504a6 0x9e42a381210c3e 0x356222861504ee)) (q (w 0x2b417d85c70ef1 0x12d41c7831d04ae 0x1a1c10781d703e6 0x198c326810d0c3e) (w 0x1bec1e281d30436 0x1bac3c288e501aa 0x185444787cf0aa2 0x2bc3ca83f3088a))) (q (q (w 0x1ec3cd87ed0bf2 0x843c687370f46 0x1a74084867e80f7 0x2fc0e48434815b) (w 0x11fc37d80e3037a 0xfb413a886302ca 0x841ff85ff073e 0x21402582b2815f)) (q (w 0x1504260804d010e 0x934344404d8242 0x21ea042c81f0212 0x1a9c03a81ad0062) (w 0x93412586890212 0x1ce404286fb048e 0x1ec22880af0f0e 0x21e1a08a10810b))))))) (q (q (q (q (q (w 0x2be40d810d0f25 0xa8c33841c98fbe 0x1441a0869483af 0x42410dc10d0c8a) (w 0x52c00d41d783ae 0x3d4121824d03ae 0xa8c3f341d784f6 0xfcc0b7899a84ab)) (q (w 0x1a7c34e868d0d36 0x7240eb807a84af 0x1bb40f9831c83af 0x1a0433e866b0186) (w 0x91c478854f119e 0x4821c3c24b049a 0x7cc15982a30e2e 0x44c0c48031002a))) (q (q (w 0x86c03a84190dda 0x23c42a787cf0a9a 0x95c0d680748437 0xe1c10d801b037e) (w 0x91c12186fb0932 0x714479421b8496 0x86c1a982550036 0x75c37d8243049a)) (q (w 0x843f685f90392 0x128a042c08500f6 0x18140ebc42b0556 0x1ccc12ac1b70437) (w 0x84397807b010a 0xe0e0e9838284af 0x95c1c3c6fb1036 0x19fa12bc0850e66)))) (q (q (q (w 0xe3e126868303ae 0xd8a1e2c1090d39 0xe3c1e2810903ae 0xe3e0db860504f6) (w 0x233a073c0e700e9 0x73432180e70216 0x1a0c33e81d3038e 0xf16125824d048e)) (q (w 0x97e35081d304bd 0xc400a81f302ed 0x1bb408981ad0312 0x1f3c2a680750832) (w 0x97a1f5c8f10a9e 0x1bec1e283eb0212 0x21403d8451071e 0xe9a1c7c2570042))) (q (q (w 0x11ac2378527054e 0x19fc4d489e70242 0x1a0c01b867d0cd6 0x13c09e43a78d02) (w 0x235400e86450ae2 0xfcc3bb810d0ac6 0x208c34f868d0d36 0x90c222888f06c6)) (q (w 0x93412582ab074e 0x4240db860504ea 0x93412582ab074e 0x9ec13a81b70c0a) (w 0x18fa09ec27904ee 0x71c2b188d5003a 0x19fc1f9877702d6 0x1a04341867d0cd6))))) (q (q (w 0x4bc3bb877c803b 0x6c0dd826b063a 0x1d64089816503e6 0x30c03a86ed07d6) (w 0x111444780f504be 0x92c12388f10a9e 0x7408486fb037a 0x90c123824d0496)) (q (w 0x95c1c7813d0df6 0x1114447808500f6 0x7601087ed0bf2 0x4f63ce82550f1d) (w 0x90c2d485d70e45 0x1e74010807b027a 0xec085003a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,143617366974359995321851920390),(2,14698537099),(3,129208120197234),(4,571996610354788217590283305126),(5,129208120205519),(6,98967590600843),(7,1080962878159519856),(8,14161666199),(13,1425454),(14,1116994970491707423),(15,136903090692231),(16,136354945515551),(17,1117021915707818015),(18,136896915849266),(19,71032915284526946693070962),(20,76171477301774763857199159),(21,14362787926),(22,517972787999858726),(26,1414163272303001611),(27,14429650968),(29,96723363439837994205700126),(30,86446092236734625036361754),(31,34156139364758386114945066),(32,282280554095035138888916336658),(33,986406528108871734),(34,1139523969047036075),(35,9298240006267967594703),(36,86871619592222),(38,3189159026506806427909878288933909223140745241),(41,136353267761199),(44,1751943688910815250),(47,1040445325590577175),(49,23575750736072334194589702),(56,139104396075122),(57,9335110967619881484446),(58,32438411845661),(59,8338914727845095194738),(60,132506923581645),(63,14315236417679198126114),(64,8855419025868774957083),(67,1085469768670371871),(75,517972787932479526),(78,47521746761534239977301491585122500626),(80,282281462117727569246540783638),(83,118211795673235),(84,11585037196439035723821),(85,954865380886003743),(86,126450682527768),(87,1116994974450663455),(88,309521281802300121994276331554),(89,11806997157955764715550),(90,837755847655768095),(91,1080982120619196528),(93,963870386419859479),(94,708177872841491411419981119575),(98,1121531011081502901),(99,139103926083698),(100,139104395567159),(104,14942272545964605792262),(106,168799994745464305431037859481015535550495),(107,8855274911783164182575),(108,270248416926490650),(109,21101812698521865846865104342437366142515550609425),(110,16980582514),(111,1072090532096617398152890515498),(112,594281945260685584498571010096),(113,32989308600346),(115,2150183023828508648882609380909085),(116,32439284260893),(117,1058466323251191922),(118,66195551488298987227963415),(119,1360219032015683619),(120,563012631691485213),(121,1049465171444646094),(124,157232243359766),(125,8389091376),(126,9298240006262598221958),(127,1121520566727778418),(140,91819019944070),(141,94018043199622),(142,98416089710726),(143,124804368777350),(144,14905419600110310195234),(145,1053921485226065969),(146,950359037580492934),(147,15089792469102850465814),(148,15503909071),(150,1012672735236750122826550542370),(153,255045873156951779398740230154),(156,12281569311),(157,981896882577531018),(159,252553672137058329290067755014),(160,411078048925814595148352666896638757109794),(161,1121523315976298665),(162,16174735518),(163,17780452833154253218963821121847377943),(164,69520835506141546326384679),(165,16174530607),(166,2028387053007646364864442297180166),(167,2213875024314985824278),(168,9298239990313840402463),(170,76171514195260713998024819),(172,7302553858654636807934968194465862),(174,20605366676720917908702815054700265506),(176,623997044324487282064853745838),(177,131951663906832),(179,960732748074450555184060088354),(181,13355924648405873598509),(185,129207314800667),(186,247605539200129040543652315146),(187,262457192598933338477446643718),(188,10994736881380184383498),(189,1117024661197520943),(190,1085496717980688557),(191,75264155653179249926963314),(192,16644489361),(193,1121528262436683920),(194,8707921672960638042284),(199,11437499269896189689875),(202,122414291183444772698447894),(203,98967926169768),(204,247603725516224686323537100806),(205,16644489375),(206,113652235457531251960594505),(207,33798608172834084806772845579677294219875745857570),(208,129207314800774),(209,8855491084563197567006),(210,136904701542604),(211,623996740063656301879213121567),(217,166029410254889),(218,1612415116274950179),(219,413),(220,981886983817388059),(225,3357699275819103510550),(228,136351924568095),(231,1017933926738837618),(234,18611220377559431438428876180721778719),(235,1657391190909968445),(237,9335137998015349203089),(238,50029859618835),(239,58829979639878),(240,1135007169776148528),(242,321),(245,87421375152144),(250,11289668611578937106450),(251,11289920813158069854226),(252,34456525915544701768908806),(253,124258908258418),(254,927841588460568607),(255,8670956121173276205203),(256,37782326473739374294351901),(257,100617327632498),(258,86871686496284),(259,131948911968302),(260,2609342373603945598690324209241631496826208274),(261,465521978768795551508016021619),(262,1135043461646614556),(263,921139219441970303187357696050),(266,1711502556964683836),(267,62126366777373),(269,1855549574514270269),(270,1116992772810612796),(271,1472695771055865862),(272,963203790937091817228520792074),(273,1139543212648112304),(274,35364769950886800243654695),(281,65892287042749350055206967),(282,824242304356442136),(283,8855058725804159402039),(284,132506587947122),(300,1072173343515256494451364937751),(304,481941791085092943),(305,131951261278320),(306,6490670684883363956988357170511878),(307,131952066560055),(310,17115838815451127618241579473118052362),(312,16107430000),(319,11585073224685896048666),(320,8855491060922825105507),(322,103367400792108542871592982),(324,16644432024),(328,1121514519010885746),(330,4126125166683064173642484422404038145540980770),(331,264949393471234821048244518918),(332,175930249535536),(333,1657393389933256752),(335,1657463763710648367),(339,14942407690241203429452),(342,68727060520977),(343,34155844108744825942327327),(344,1787947744971800582),(345,1823976541990764550),(346,1841990940500246534),(347,50032745373715),(348,134697892724818),(349,1837523629186318408),(350,63229100089351),(354,16980582581),(355,7261870192064704909931283600498710),(357,4612208486017445126173),(358,47834259308566),(359,411078048925831928424744229995170410872866),(360,12027664488512367419398),(361,12027736552154121953286),(363,1751918947952836614),(364,19109721470519122455508624879827173386),(365,522480784801194034),(366,136351656951838),(367,30226576990133590396829724),(368,7933045807684426907800),(369,981884777949028374),(370,411077715827796721407849408258558233034758),(371,1823983689890258962),(372,138548666662967),(373,86315354021911),(376,13577627863510076457063),(377,14351814606019314769930),(378,98968060395688),(379,120410952581143),(380,16980025523),(382,9298276030116244635762),(384,130306826453197),(385,12175256455500821782538),(386,102265117949976),(387,65893319875754501448589363),(388,1139539912234213546),(390,777461105199692869253869215790),(392,93695994163116321102151711),(394,129207314866290),(396,927843788423381039),(397,14351832620417824284678),(398,17780452833154253255857309269266481170),(399,470969905621178990970224987485254044565527),(402,2028387053914156230609479690960902),(404,129207784546474),(405,52174531574135882342415471321664471071),(407,30226060341671993282936863),(408,37783175091530654948974638),(410,708177872841491424612241301535),(413,55010736960401652639285265),(414,16174973135),(415,14228775057),(419,37783175123059153626947639),(420,1736849),(421,16174973073),(422,9298140911130562191391),(423,563016481593065532),(424,12215099513),(426,50183103494211076549632043348065116204),(428,563012083009683516),(429,7584153648),(431,1974484),(434,12470512451469814947858),(435,126456051998822),(436,5030470898502723747742222989615150),(437,118211795902578),(438,2028387053007461865898507810070534),(439,120410819158130),(440,13356005718149585920045),(441,8782565638935489725668479438544938),(442,120410953375858),(443,34458297014635613919461382),(444,4612203994514123972650),(445,120410684416114),(446,337598991677406690229849861598260266106911),(447,102265117949968),(448,1121516168143847539),(449,837753650914213937),(450,113259965956112),(451,1116994969753059386),(453,1666466566462398514),(456,3691661007475349764659511394893834),(458,12617969311018801094687),(459,102266796187706),(460,1139544862251368652),(462,16644300855),(463,102266326425658),(464,136351925379130),(465,1117005969499799583),(466,1540279456911474710),(468,1540278906820018198),(469,119857304256536),(471,16980582613),(474,202317723639856),(476,932347389728473119),(477,12618117929806504124441),(478,4036603680928788265304912132200573380002644002),(480,277331515939561726011110653986),(481,932347381339775007),(483,109412029908202684592807978),(484,12765628834750780792858),(485,1558295504352788506),(487,131953610391664),(490,120410617364555),(492,11585118278274758623263),(493,1382630926407950354),(494,1085481322132488208),(497,113260234391576),(498,927843790101102623),(499,113260302147631),(500,8855473083357954695207),(501,4243228550952579751965),(502,139104396075196),(503,13651694059682874056754),(506,194620672491619),(508,1288077325875011610),(509,129208120270962),(510,15705358563),(511,15436898419),(512,15705333875),(525,10994750418568285085706),(527,4612231017761558331496),(528,1080966175754420271),(530,134154512908402),(536,119857304510554),(537,68727060914224),(539,891425031574052344718489354278),(541,12618090908207934595091),(544,29922832695026112912244742),(546,420),(547,986405980031524979),(550,100613703475259),(553,139104664330354),(557,58830449360938),(558,13577348635934797389871),(561,202317723697200),(573,277331515939561726010775109666),(574,1657386792527921200),(580,1711436585663037500),(582,1117006519255556127),(585,1711436585662906428),(590,1657386792527667271),(591,136905641074802),(592,1657386792527921199),(593,202317723664432),(595,120410818691186),(599,1666451723256750181),(601,20771621605576233810990787261303758882),(603,120410953326706),(604,118211795402866),(606,424),(608,2271877479334687806636249575604240),(612,1139534964968824946),(613,1058473471284658290),(620,2080587798),(624,9187537018878160076914),(626,544999334170386520),(627,1040451375120064627),(632,9335169523759611019379),(633,986399381619105906),(634,1135041810433212531),(635,1441220604195102737),(637,9335174029561348849864),(640,16711999689),(641,1058466323318284403),(643,16712106089),(651,981902930159935603),(652,2150183024433192946639856491315210),(660,68723436568618),(661,517973337956999210),(662,63779392733266),(663,28723617905),(665,66528037625904),(666,10552519497145680912406),(672,14315123789751604543522),(675,15089887040847405711394),(676,3449143),(677,1139547610761625714),(678,3514655),(679,3547451),(680,3514715),(682,562999985160183839),(684,3383583),(687,74957828277907669257617432),(688,32989308665882),(690,481918149437308975),(691,14794739135668052885538),(692,4125806661722910743014263376384913609589063714),(693,70730646787462470421659686),(695,3186987),(698,626472622134709627167352127603),(701,3481903),(702,3547439),(704,282280554095039643588122443794),(709,3547447),(713,3416379),(714,202317723312173),(715,28455182449),(716,10552375365460568563734),(717,1288079525166702614),(720,563012083009732650),(721,68727060521007),(722,3547457),(723,120410952908914),(724,7583793199),(726,3318087),(727,517946946456313882),(734,120410952876146),(740,9298240006267967471818),(743,3514711),(746,21475328048),(747,1499182),(750,1080944184179867760),(751,1139547610761756872),(752,1116972981198831736),(755,139104932995150),(763,1302574),(764,3416427),(765,3481963),(766,16711852146),(774,11677196305),(775,1531950),(776,9187577553474702426318),(777,136355146186807),(778,3449203),(784,129207314800794),(786,118211392749682),(789,517946396431958042),(791,12281176081),(792,16711999657),(797,4611951758295274070038),(798,9298276032309361516649),(805,14697521179),(810,7505070978810781986970028349177906),(816,70730646661362233630933022),(822,63779392602162),(828,202325776801809),(839,1121523315976626377),(843,139104932716732),(853,129207314800841),(854,9298240006267967209642),(869,262473513392659557448776220682),(873,62129655218224),(876,8670987648569691291822),(879,8486488680436583743688),(883,118210789040281),(888,1134987379708313724),(892,7600878292671192621082),(893,491568),(895,481917599077490714),(896,131953073455164),(897,50031738830877),(899,8670956121169920614514),(900,1116993320955535391),(901,8634112156672665083962),(905,13577871057889954422845),(911,136905372590194),(916,1441220607818981405),(922,1657393389933256751),(940,481918149437284378),(944,7505070978810781734718419558088734),(945,1139543207480066078),(946,9150638968851158327395),(948,1080977165501472815),(961,708174246064032567532456902743),(976,13893214406),(978,1666468759043063858),(979,1044962122311319758),(981,196819561537571),(983,9335137998015013798062),(984,7261682063565781206096727329161263),(985,176473696845846),(986,990463861641951598581708652594),(988,10551947485560669921311),(991,4243233054552609906714),(992,594245071879327059109264850984),(993,3481959),(996,100065826226192),(997,3959816221),(998,118211393175687),(999,428),(1000,3547423),(1001,11142297321521979711530),(1002,12550004767),(1003,1080949679992578107),(1007,136351925583930),(1008,563013732679901244),(1010,343),(1011,12215099446),(1012,2580767),(1013,124806650757288),(1014,416),(1015,8855419042361449373723),(1016,120410416455834),(1017,1736911),(1019,563013732679901243),(1024,6369290704535133238451958136061982),(1028,3416411),(1031,26391433527334),(1033,16980582641),(1037,136351925338170),(1038,139103993348269),(1039,138550948626493),(1040,14905514202091300945954),(1042,168229171781655),(1044,13208413754460270542886),(1046,1085496717980950733),(1047,8633787858466026315806),(1048,175929444237359),(1049,8043708259925788049435),(1050,8486340030308973068315),(1051,3481969),(1052,14429634631),(1053,139103993151661),(1055,136355548889143),(1056,136355549462640),(1057,9335137998015014060238),(1058,136354072313911),(1061,1630361895557636173),(1062,9298275992726473170974),(1063,3416435),(1064,13651153631026661179442),(1066,1058470170803470504),(1067,9150639005139001606187),(1069,1058466323385409671),(1070,13208332681418425950255),(1071,129207784136843),(1073,1139543212648317098),(1076,139104597450987),(1081,16980476085),(1088,52174349017582079009859655311515041832),(1092,136350046289950),(1093,98967590600871),(1094,247606446115881703097323814922),(1095,3449191),(1099,14228750535),(1100,16711065705),(1102,136355146809450),(1107,927827290380279867),(1111,8043618185727237677083),(1118,819734300642893855),(1126,16980541613),(1129,13356005721448725102666),(1131,1139539913509396685),(1132,1139539913509298381),(1133,120410080764061),(1134,2039925),(1137,11437373171306787553299),(1138,196819494387753),(1140,8486430102296889712670),(1141,8634112154473641828406),(1143,91277847448039477437923375),(1144,432),(1153,1040418382992457758),(1158,1121523315976560841),(1160,16712081609),(1161,98967590625448),(1162,927840490828922958),(1166,100616455241779),(1170,1139539913039519931),(1172,13208990287230585585702),(1173,8486430115490425069607),(1175,16712081577),(1177,139104932692168),(1179,118211392749703),(1181,16644489368),(1183,927841589400092719),(1185,14905419600110645796898),(1187,819754099772031030),(1188,981870484633411611),(1194,13651113095330338922551),(1197,98416425255046),(1206,1058470171944542378),(1207,11031603344631304355874),(1210,127008023109782),(1216,86871082917935),(1217,113260302041135),(1220,7600896314770914394139),(1226,69518842685763405895426071),(1227,9150620988537844391975),(1236,13577348635934797389872),(1241,1139544862318485692),(1242,139104932954293),(1243,139104932561077),(1247,1010267275345448851108805279782),(1248,487304290122605574901487157182466651111458),(1249,711652309847171095),(1257,747805852612901954708832616486),(1259,1058466322848374941),(1267,14362820694),(1273,16980582607),(1274,136351656935452),(1279,1080950781652107311),(1281,702640709861367836),(1287,1080977170870698031),(1292,16712081639),(1297,92487031332919954129707026),(1298,9298240005716868702286),(1300,136353267761230),(1301,108203104088588605979025455),(1304,6862891436128740794384),(1305,708163969013848120577982390350),(1307,1035941170838364191),(1309,9298140900131283918875),(1311,9298212957725321977899),(1330,1360149213027319846),(1331,131953677172766),(1335,1117005969567449119),(1338,2312442299146564760276648040136722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c02781cb0099 0x424343824506a6 0x3ec0ad83eb0d4a 0x12643c286eb0e6e) (w 0xf0203dc7cf0a9a 0xd3c244824b07c2 0x42440f86930df6 0x126428786d11036)) (q (w 0x1ec12384d30c5a 0x21600e81b708a2 0x12b423d84290f55 0x11ac0c88323015a) (w 0x6f40ad83eb049a 0x9f407d834f0912 0x1ec2698247010a 0x6dc222862d111e))) (q (q (w 0x114424c801d0042 0x56c122804c80f7 0x30c13f855e809b 0x4240d386a5044e) (w 0xdf40d4804d0d0e 0x15342a785f902d6 0xfcc47887ed02b6 0x1e5413e80fb0f9e)) (q (w 0x1e14375878d0e6e 0x126400e850f0042 0x11d42b3404d80f6 0x7d440f85830912) (w 0x206c121824b0212 0x1bc368872d0a1e 0x18b430a82470976 0x1c2c0db84450a5a)))) (q (q (q (w 0x11ea037c4d30e62 0x5140d340858dc6 0x5143f3413d81ea 0xc8c0c88085027a) (w 0x56c12182470912 0x6dc07d834f0c5a 0x9f426984990a1e 0x8403d804d00de)) (q (w 0xda2026c01d01ea 0x168c00d878508a2 0x104203dc79b0e6e 0x135415d842d093a) (w 0xd643f0812d1096 0x1ec3ca846d07e6 0x20dc3e185fb02b6 0x1e6c13e859701f6))) (q (q (w 0x1e14375878d0e6e 0x2144097891c80f7 0xec416183571052 0xa9c4f380a50dce) (w 0x92c23b84790242 0x107c12387df1036 0x1114215888f0c2a 0x1b44397873309ca)) (q (w 0x11ea042c4d30e5a 0x8343f3844d0dca 0x90c0ad850f07d6 0x6441a78323048e) (w 0x9f40db862d0912 0x4b607d807b09a6 0x14b40ce83890f81 0x4b4236878b07e6))))) (q (q (q (q (w 0x91c24483230322 0x188c316888f02b6 0x6dc22280fb069e 0x1ec042827d09a6) (w 0x7600e8021009a 0x158403381e90639 0x6b42eb404d89b2 0x9d4389852280f7)) (q (w 0x6e2096c387010b 0x18bc32b412f8742 0x1de412188af0216 0x4be0dc812f01a6) (w 0x741e8836f06bd 0x5160968732827b 0x1cbc0db8605027a 0x4f601087370e72))) (q (q (w 0x42433182890c19 0x64606186a50216 0x175c333810d1405 0x42411a419d8186) (w 0x279c1dd819d0216 0xf441ab801d06ea 0x6763e785cf017e 0x30c0ce835113e9)) (q (w 0x4bc05f813d0322 0x4f607b80a0825f 0x64602783dd0631 0x21e043839f0035) (w 0x181439c812d0e5d 0x1cdc0438733036e 0xd0c33140878042 0x4b653782a30c1a)))) (q (q (q (w 0x1c8407482eb0d49 0x962096c12d09b2 0x1364478804b05e6 0x21c097812c833b) (w 0x9e4033826c825b 0x1d6437f805504ee 0x1d543a886d502de 0x6ee26c80610ea6)) (q (w 0x6ea01ec10d0079 0x1c6151801b00e2 0x6ee33f810d0cb5 0xd2a038c34100e1) (w 0x90c43481fd08a6 0xff4264835e837b 0x43437c41bd837a 0x3d40de89e70176))) (q (q (w 0x8400e807109b2 0xb5425c82c0837b 0x9920e5c3b3066e 0xd0c327404b8096) (w 0x1c5c366804b03e7 0x72c4f383f90122 0x15340418015037a 0x6dc3e784d90b3e)) (q (w 0x1c600e802100e2 0x18441881d70ea5 0x18142cf80f5141e 0x842eb81bd836e) (w 0x4bc043812d00e2 0x21604281ba8397 0x4b40e582430745 0x7d604186248397)))))) (q (q (q (q (q (w 0x1e043c1804b02c5 0x16a20b1c0f50dca 0xa8c00d804f010a 0x6dc302859f02c6) (w 0x279c048808b002a 0x13643e7854d03ea 0x824203845c810b 0x9dc13c824b06aa)) (q (w 0x2120b1c5a9038e 0x4b4038801d0042 0x1c60e5812f010e 0x1c64044819d0375) (w 0x21626c877d0dc2 0x1f220fec1f509b1 0x24438b86cd0096 0x8264f380bb07f2))) (q (q (w 0x167c2a6801503fa 0x1c40db87cf09b2 0x4bc00e80f50396 0x1712038c12d010e) (w 0x19920e5c365056a 0xa8c306820d8686 0x199211ac071069a 0x1a9c0258689020e)) (q (w 0x1c8c074808f0112 0x136400a859f046a 0x1c43c386ef036e 0x12e043812f025a) (w 0x3d415181910035 0x6dc302814500e3 0x8439b87390e5e 0x260c2de803c810f)))) (q (q (q (w 0x1364030854d0106 0xa8c00d80f50f9e 0x1d642c28a22807b 0x1e54096c2e70dfe) (w 0xd0401e41458dd6 0x29bc0de801a807b 0xbdc26c41918546 0x64601e8190837b)) (q (w 0x175a075c0eb0fe5 0x1e420a2c227028a 0x6c0b186e5025a 0x64407581450546) (w 0x15f40de89e70122 0x6dc47884d90c0a 0x840438227007a 0xf6025812f003a))) (q (q (w 0x20c00e80ed0e19 0x20c0768720810f 0x3ac2de820881d7 0x7402580f5010e) (w 0x5404181b70b3e 0xf426c87cf0a9a 0x744000403d825e 0xa644188213039a)) (q (w 0x15642c9859f07b2 0x9f42cd814f0ab6 0x364390400181a6 0x1e6c0fa80008097) (w 0x1144384875b0682 0x12c1138785003a 0x1cdc13e877901a6 0x2440204001807a))))) (q (q (q (q (w 0x1364071856102b6 0x89c00089e701f6 0x1de413e80d30096 0xf400e87850e6e) (w 0x10619683e48003 0x104043c0d30861 0x29440d40418372 0x3d402088330c4a)) (q (w 0x73436580de814b 0x92c1a087ef0b46 0x1dbc07d88f1048e 0x29413e80d3019e) (w 0x114407a80411066 0x7f43934041844e 0x1dbc2c040a58082 0x7040df80670426))) (q (q (w 0x3ec26c85610aaa 0x10411382a30036 0xf409c80a504fa 0x22ba020c01d0002) (w 0x92c1c840a58486 0x9f40f0824301c6 0x11440308057072e 0x10400080a5048e)) (q (w 0x28a206fc03d0a1e 0x29426c80df03ea 0x106000801d0082 0xa8c00d82e71041) (w 0x33412386d10e5a 0x73414586fa814b 0x1cac1a087ef014a 0x6e409c8833010e)))) (q (q (q (w 0x21e01e800101ea 0x29609c83b90e4d 0x3ec03dc07b01c5 0xf404380a504fa) (w 0x38c0488a74810f 0x22bc38b84d90ac2 0x9f40f082430496 0x279c12380870fbe)) (q (w 0x143c00e80010082 0x74c1bf4001807a 0x1c43f7846d1352 0x1cc439787370372) (w 0x72a020c1b70c0a 0xf2415b83cb07ae 0x542a8805705fe 0xbc202bc4d90f9e))) (q (q (w 0x1c9a038c73308da 0x136404180570c4a 0x1b4439587310082 0x74000803d0042) (w 0x4240dc40418736 0x34c3bc824d0cf6 0x7dc1ed801a80af 0xa8c08a80670426)) (q (w 0x9f402b84d90ac2 0x74113803d0082 0x1c9c1a080708083 0x1cbc395873104c2) (w 0x6dc30289e70e6e 0x3ec02b807a80e3 0x84020807104fa 0x1f7c020c001007a))))))) (q (q (q (q (q (q (w 0x22bc069884480af 0x18c04e871480e3 0x4540338031002a 0x1584071875901b2) (w 0x2e4038833b09b2 0xe6c02b827d1276 0xf444e87cf0a9a 0x1f9a02bc0410002)) (q (w 0x1f7c0d3807107f2 0x153444e805713ce 0x143c00080410f9e 0x250c03f4001807a) (w 0x91c02a82e705ae 0x15e05f85a68083 0xa8c00d885706e5 0xf4c09e875b061e))) (q (q (w 0xefc3c286eb0f1a 0x3ec4f380bf044e 0x1c613e805711e2 0x1ee20484070911) (w 0xb7a03fc3e30d29 0x13fc24484930646 0xb341d282ed076e 0xff425382fd06ae)) (q (w 0x173c1df850f0c42 0x6dc316807b0f9e 0x93409c807f01ee 0x30c02b89e700e2) (w 0x400e8021017e 0x15e01e80af04fa 0x78c0e7831507f9 0x3e2038c59304ba)))) (q (q (q (w 0x9f4038855b05ee 0x62403d858080e3 0x56c31680910426 0x6dc26c856101c6) (w 0x15c03889e701f6 0x8411380af04fa 0x15e000803d003a 0x16f4051809f0bc1)) (q (w 0x90c1fe89f50e0e 0x10e021807701d2 0x1d6c31083410051 0x1e3439080990142) (w 0x279c1df850f0dd6 0x15c0e4893b0086 0x740008021007a 0x2fc06189f506a2))) (q (q (w 0x29d2000c0570392 0x38c26c824700ce 0x402580d90ac2 0x6dc0ad862d00f6) (w 0x15c0e4827d01f6 0xfe2000c01d007a 0x77c329401d82e6 0x128c0e981230cae)) (q (w 0x16ba014c1b70c0a 0x1e74399871d04fa 0x7a40a6403d8fde 0x3ec0d6852901c6) (w 0x16c2f3875d04fa 0x1c9c3a882a30036 0xa52021c0010daa 0x1e5a025c3f302d6))))) (q (q (q (q (w 0x1e3a02bc77f0662 0x1a3c49940718a52 0xfbc3c8407f91ae 0x382043c78b0a12) (w 0xc0428e404b8096 0x12fc26883570732 0x1684377409d8976 0x27e08981170dc6)) (q (w 0x8fc11e818906d9 0xcbc13e85290b5e 0x17437287810f3a 0x44409f40a183de) (w 0x12dc0bf40a382ae 0x28c11840a586ea 0x7ea051c1ef0196 0x802008c01112b6))) (q (q (w 0x1e741ae80af87be 0x19b205cc7750d42 0x62c0bb40cb89a2 0x18ac04781130062) (w 0xdda066c0150b5e 0x12e419f40df822e 0x3ae41c856a81c7 0x254047821f05a1)) (q (w 0x79c14b40958132 0x1524118805b03e2 0x84c0fc40ed888a 0xbc09b805b0462) (w 0x3e63e8858b01f2 0x1cbc39582850e4d 0x14451841238fca 0x4b607a84d91312)))) (q (q (q (w 0x12fc1ab83d508b5 0x1a2a097c4450c2a 0x21344aa413987ce 0x4f635886bd105e) (w 0xa0c35c823301e1 0x76400d40f18d16 0x5160d482a8827f 0x1b620a6c1a90309)) (q (w 0x6a43d7414f8352 0x5860d4816082af 0x1c0200dc1430035 0xd7401241438352) (w 0x263f58008804b 0xb720b1c09b0565 0x17dc0b5c2270002 0x5fe080881e82ef))) (q (q (w 0x90c000839d0d89 0x14241c580f2830b 0x1aac28b40f38a16 0xffc46c83af0582) (w 0x69e02d82e48323 0x238c089809b05c9 0x6a609b87d30462 0x89c0a241bd84a6)) (q (w 0x72628b89328383 0x1cbc3e980310a31 0x1b842b441cb8da2 0x72c0f782790352) (w 0x71c2d4823f0432 0x1854478858b0afa 0x12bc13881a9888a 0x53c46c81c90056)))))) (q (q (q (q (q (w 0x13e4228822707fe 0x61422286150a1e 0x102420184ba839f 0x1ac404c853483b3) (w 0x19cc081810900e6 0xac47887d10482 0x1ce11381850322 0xc3437d82750d2d)) (q (w 0x23c42a781ef03b2 0x114403984450c2a 0x2ac3584073830a 0x7bc07940ab8e4e) (w 0x18542fb83af0156 0x6460398185088a 0xfe4091864b0599 0xb2447887d10132))) (q (q (w 0x1ac2091c72f0e4e 0x1cc09181df8bee 0x1ce11381910056 0xdb2091c10d1385) (w 0xc441fc80170222 0x1a2c08486688223 0x1bec13c827b0222 0x1f44120823d061a)) (q (w 0x764478854f0b16 0x8fc222861503de 0x64401580730bee 0x61406e8451044e) (w 0x72a0c8c1c100e7 0x71c2d4823f047a 0x23c42be872d0e66 0x6a4079802a8397)))) (q (q (q (w 0x18540ec84f9044e 0x72c0f78267088a 0x143c2288191039e 0x61406e818500e6) (w 0x105444c866c80e7 0xecc1d882c306ae 0x23c42c582310106 0xc920c8c445111e)) (q (w 0x1b1c377805500b6 0x20c42d1823f04f2 0x1b020e7c1b70b3e 0x53c01ec1cf007a) (w 0x7641ff8073044e 0x72c0f784450c2a 0x168c36341cf88a2 0x64401541e18d82))) (q (q (w 0x6a60d4813703cf 0x13e411385a30f1e 0x7bc222861503b2 0x7d6120803683d3) (w 0x20c2cc81f78212 0x14240aa83930762 0x1ccc297854d0a2e 0x19ca0aac72b0e72)) (q (w 0x7ee08481f98482 0x55401580990b32 0xffc11380470e56 0x614399852f0a9a) (w 0x19ca0aac0730e72 0x207c12086fb0706 0x7f639380b5816a 0x1cc39986b102aa))))) (q (q (q (q (w 0x28ec06684d882ab 0x18540ec83310d8e 0x11c066c1ef088a 0x5541ff807308a2) (w 0x1e74157875c8403 0xcc436386ef0413 0x804222861503b2 0x1cc228815503de)) (q (w 0x40c0fa41558bee 0x73c0f48a0e83eb 0x6140aa81cb00e6 0xd416b41cf88a2) (w 0x59c11888e30136 0x1b941f4802b04fa 0x89c0f481f50f3a 0x23c42a7858b0afa))) (q (q (w 0x18540e581ef03b2 0x1cc22881cf088a 0xaa0aac18502aa 0x216c378401d803a) (w 0x1a9c00e800503fe 0x1f4411386c701d2 0x5cc06c401d91e2 0x20c071866482e7)) (q (w 0xcd426c819d0056 0x1b1c37787871476 0x1f440aa822700e6 0x6420a419d91e2) (w 0xabc031849b0ea6 0x111444782ad0966 0x8f4316807b01f6 0x9f40db80d9019e)))) (q (q (q (w 0x49c06f89be8033 0x643c5875700ba 0x111444780d9019e 0x7b41158229022a) (w 0x23c42a7823d1102 0x18b403d80fb02b6 0x1dd200cc27d036e 0x207a02ec5a30aaa)) (q (w 0x74c37d8241060a 0x1ccc03983430ca2 0x1ac4399807303fa 0x7413e817280c7) (w 0x82200ec06300e6 0x6600c86ef0f0e 0x61427c8451003a 0x76031815500e6))) (q (q (w 0x2cc06fc10d0cd1 0x74363827d0482 0x18c0db859f00e6 0x34c1d58948803b) (w 0x67413e824101b2 0x1cc27c84510032 0x74031818502aa 0x2cc08386688033)) (q (w 0x1b1c078827d0482 0x167c031801d0032 0x89c0a28073036e 0x90408686828033) (w 0x40440f85a90286 0x642fb8073003b 0x90408186888033 0x86411f81bc80c7)))))))) (q (q (q (q (q (q (q (w 0x162c2be86fb0fa6 0x1fa41ec407391e2 0xd0400c40d38f72 0x9d427589b281b3) (w 0x88c12d813f032e 0x11fc43185df02ca 0x1b7c16040f1905a 0xcc43ae41279222)) (q (w 0x7bc222861503b2 0x16602c8166827f 0x1bbc3c7813711c6 0x58c11841438eba) (w 0x5b40d5894311c6 0x14a407d823d0226 0x15f40f781d90286 0x111430a88f10b16))) (q (q (w 0x3c607888428287 0x7e20aac17f0d61 0x58e0288651021a 0x1ac40b6c10303f1) (w 0x5ce06c872702c6 0x5fe222861501e5 0x764478854f0655 0x65e222861503de)) (q (w 0x1bbc0cb80630d8d 0x7640788331027e 0x153c30a817303de 0x61422888f1088a) (w 0x3c600c83ff01b2 0xaa09fc0990c75 0x89c0f7817f0286 0x5cc1ff801902ae)))) (q (q (q (w 0x3660c280d901e2 0x3c6284849f06bd 0x6606c81850032 0x1b1206cc1030cfd) (w 0x8c11382430336 0x140449940238032 0x55e27389328287 0x185425d83070a59)) (q (w 0xc3c0044173888a 0x18c4162888b10aa 0x109a004c07f103a 0x3444588550276) (w 0x244a006c631058a 0xca40a688730036 0x2074004800d090a 0x2431887ea8013))) (q (q (w 0x360118019058a 0x20ec274830b0349 0x64011800d119a 0xac26881728037) (w 0x241f881570a12 0x64011801b044e 0x24193883a8013 0x76401e4009801a)) (q (w 0x2411384450c2a 0x8f40cf400d83de 0x1a4a00dc5a9047e 0x142408484d10596) (w 0x1ce401182410ce6 0x2c395835d0012 0x89c00c81290056 0x83203fc1df007b))))) (q (q (q (q (w 0x1e743bd86c701b6 0x13e422886ef0f0e 0x64011800b0012 0x42434c40db80fe) (w 0x34e069813f0cf6 0xd7408480af0d15 0x90406986b90cd2 0x2c094802b01b6)) (q (w 0x1fc0f782270032 0xf40aa407f8bee 0x1fc00487330b52 0x64005800c807b) (w 0x2e2006c03d00fe 0x34080881f0b52 0x2403f803d03de 0x6400581290056))) (q (q (w 0x1ac2006c341044e 0xf63998727016a 0x42c0fb85030305 0x18540ec830c80ff) (w 0x23c422286fb0a9e 0xf403f881f03de 0x34004802308a2 0x34004803c80ff)) (q (w 0x1fc0048451019a 0x17da006c227028a 0x28640068009003a 0x1e9a004c0230032) (w 0x138418582c1087e 0x9c05280470c62 0x8c1fd80dd000e 0x3600482270032)))) (q (q (q (w 0x132c03c849f112d 0xfec00684390a12 0x2600c80230012 0xc941f98371041d) (w 0x33c051823d0c32 0x1f4404c83f90636 0x1fb42fc88f10b16 0x111430a81ef03b2)) (q (w 0x7bc1f987a4801b 0x1e3200cc4450c2a 0x12c3c5401d86ce 0x1fb42fc888f0dca) (w 0x111430a81ef03b2 0xd5c15c83988047 0x3aa013c3d10fe2 0x13640158083045e))) (q (q (w 0x23c43e8822707f2 0x2fc0ef803d8012 0x1854385809d004e 0x2aa013c009088a) (w 0x5b43588001075e 0xa1c4464027804e 0x8f40e681748097 0x234c01c804b0df6)) (q (w 0x8fc013873906f2 0x1cbc38587310e66 0x243f685f90e5a 0x1afc4f98000804f) (w 0x20d201cc5f70012 0x90433f80850212 0xe4025c3f30d7a 0x1d5203cc2270bee)))))) (q (q (q (q (q (w 0x12c03fc6bf055e 0x18540f781d9044e 0x12e0048117088a 0x1a02042c2810f15) (w 0x90433f40a58482 0x12c08180a507e6 0x185404e8079010a 0x9c0f78009088a)) (q (w 0x90407480ac8097 0x44401540798d7a 0xdc426b8669006e 0x1f4411382e90482) (w 0x1fb42fc88f10b16 0x111430a84bb03b2 0x142410e409d83de 0x89c084810d103e))) (q (q (w 0x2b6000884c814b 0x134411f80a50139 0x111430a83f30976 0xdb42d740a583de) (w 0xdc426b815b0026 0x1b04070823704fa 0x12ec05286e50f3a 0x1fb42fc807907e6)) (q (w 0x111430a81ef03b2 0x240258057000a 0x1d4a009c5f7004e 0x2141f986bd055e) (w 0x18540f781d9022e 0x9f405940a5888a 0x5c00640af8d8e 0x184401580af0622)))) (q (q (q (w 0x27c11f809d021a 0x162c0db859f044e 0x134425f835711e2 0x185402b80a50976) (w 0x3627c81ef088a 0x3436080a10ead 0x15c05284bb015a 0x7bc00484450c2a)) (q (w 0x17dc009804b004e 0xf40fd81b8801b 0x111430a80010f4a 0x340ef80090e16) (w 0xe400c816a8027 0x6600985f700f2 0xfcc25d87a50159 0x15c222861500f2))) (q (q (w 0x4c004801903de 0x1fc3c840198bee 0x6d415740278dc6 0x89c01586550ec2) (w 0x18540f781d9111e 0x18440118039888a 0xd5c268816b09f2 0x9c05284bf0976)) (q (w 0x111430a81ef03b2 0x3400980190a1e 0x2430940238012 0x2340818680804f) (w 0x9c079802b050a 0x89c3aa87890ee6 0x18540f787cf0b9e 0x83a013c009088a))))) (q (q (q (q (w 0x7642b3861b0486 0x111430a83f3047e 0xf613c827703de 0x44c36e83c70da9) (w 0x153c12188008097 0xf40f7800911e2 0x17e4113801d0096 0x141c208401d8fda)) (q (w 0x184401586550592 0x12fc25d835709a2 0x1854447822707e6 0x36201ec1ef088a) (w 0x9c00e803d0482 0x3400980190a1e 0x7601180f50012 0xd5c26886110159))) (q (q (w 0x29401c84bf0976 0x15c0f784450c2a 0x2400e800d0032 0x2102006c5f70026) (w 0x4c0f7800d010e 0x242228615044e 0x4e000813c801b 0xa5c2b381f10f69)) (q (w 0x29940c582bd0033 0x10ac2178831047a 0x1ec43988733026e 0x1b44396872f0e16) (w 0x15f40db859f044e 0x111430a888f11e2 0x1e2200ec00d0012 0x76411387910352)))) (q (q (q (w 0x3400e861503de 0x1e5427c8009088a 0x23ba011c0090486 0x9e0f785650556) (w 0x9d4013829f0f15 0x740f780230aca 0x23c42be81b70c0a 0x1ce200ec50f001a)) (q (w 0x181439887330e6a 0x740068009036e 0x1e440f4889c8047 0x740068009044e) (w 0x9c03840398046 0xe401ec1ef02de 0x15f4006801d0046 0x5c051400d91e2))) (q (q (w 0x2641fc8017819e 0x840ef401d8622 0x111c27d4023801a 0x2ac15f84fa8073) (w 0x1a3c09485f70012 0x8c00680090802 0x1c601c872a8097 0x1c41ae81dd05b1)) (q (w 0x102c200832d121a 0x58c39340718da2 0x2641fc802f00e2 0x2447887d1001a) (w 0x12c0ef82270056 0x17dc16e40238046 0x1f5a010c2270042 0xeb411982c30052))))))) (q (q (q (q (q (q (w 0x10a43368357079a 0x434084832709a2 0xdc16085090a16 0xebc0f784010d1e) (w 0x142c33c86468053 0x743608669021a 0x89c3f980290056 0x162c3e881b70c0a)) (q (w 0xebc120800911e2 0x3420580230042 0x207c10a40238bee 0x90433981090a12) (w 0x6dc31680298e72 0x4398873908da 0x8c35880090e66 0x8c400b84d8806f))) (q (q (w 0x5e478858b03de 0x5c36387f70d81 0x19b41ab83b10106 0x5e0f7850909a2) (w 0xac00e80df015d 0x15c0108241002e 0x342058227006e 0x1f440db859f0046)) (q (w 0x17dc00488f10b16 0x761138145002f 0x72010c11301dd 0x6c3c8402382da) (w 0x111430a81ef03b2 0x6e478857d0042 0xb5c03680cb0a3d 0x118c09a802f08d6)))) (q (q (q (w 0x71c11f8a650a82 0x18540ec81b70c0a 0x23c42be8021088a 0x9dc13a87bf02de) (w 0xbe0f7856504f2 0xde113889d107e 0xbc13d81010d41 0xdc27c801b0aca)) (q (w 0x5c006840b0a1e 0x8c0f7801d0012 0x1e441a38796801b 0x111430a81ef03b2) (w 0x5bc29480628037 0x8c0f7800d0036 0x360048017003a 0x37400bc00103bd))) (q (q (w 0x11b4014401b801a 0x18b439c87310e66 0x6c00b8009036e 0x6dc3028462802f) (w 0x1cda00ec1c70037 0x8e006824301ba 0x1ce40e384330e61 0x1ccc00b80230012)) (q (w 0x8e07a8144802f 0xa600680dd02ed 0x1a8434d868d0161 0x3a408486a70d3e) (w 0x5dc27c8017001a 0x2c2017c0090052 0x1b0435f86a90d76 0x19ac05840378d8e))))) (q (q (q (q (w 0x90403d86810d06 0xbc174804b84fa 0x13e401b81b70c5a 0x3400b802902ee) (w 0x18b402540298012 0x17dc014402f836e 0xe7401bc1c10053 0x12c00680dc8097)) (q (w 0x1e442d1879680e3 0x5c2d1806280f3 0xa60388029006e 0xa43ce8103005d) (w 0x3427c8037002e 0x3603880090096 0x1f4a00bc3530c8d 0xa52014c169037e))) (q (q (w 0x153c1f983bd0152 0x1fb42fc888f11e2 0x111430a81ef03b2 0xaac01a402f847e) (w 0x26c471807305ae 0x1b8c0b381910056 0x89c09b80270462 0x23c42a7858b0afa)) (q (w 0x111430a81ef03b2 0x614409800c804f 0x111430a87a4806f 0x1bbc017878e8097) (w 0x18e11f89c0805f 0x1cbc09b8029047a 0x1b4439687310e16 0x23c42be800d0932)))) (q (q (q (w 0x1c60048445111e 0x32013c0270f11 0x8ac02540738682 0x424039810d025a) (w 0x1ac400082410ce6 0x12e2fb80090e16 0x4e00480370025 0x130411088dd0cc1)) (q (w 0xd408981890a82 0xbc13e852901f6 0x4c27c823d047e 0x23c42a787d10932) (w 0x7bc0ec8057001a 0xdc22286150096 0x1ba009c5f70012 0xdc39c807109f2))) (q (q (w 0x2272017c0130012 0x89c017803d004e 0x2401b88f10afa 0x3c400040138026) (w 0x1ac2013c00d0026 0x90433980270206 0x4c078816a804f 0xd62fb802f801a)) (q (w 0xcf447180590eb9 0x89c03b80ff0056 0x342c5801307fa 0x9c09b87870dde) (w 0xdc3c788f10afa 0x1e8a009c0350012 0xe74017403d8486 0x1dec38186a68097)))))) (q (q (q (q (q (w 0xdc51f80130202 0xbc01a80270012 0x40c0f540098096 0xbc004824109ee) (w 0x6dc2cf8027006a 0x2450c81848013 0x175c3574009801a 0x4e000800d8012)) (q (w 0x39a013c8e50099 0x15840c481d10426 0x30c13d80750df6 0x1f2c0e981f2805f) (w 0x1c3438e87e70d22 0xd61a085d70012 0x1c640db821b02f5 0x40848888806f))) (q (q (w 0x7141a186468097 0x12c345827b0baa 0x6dc2cf86b1006a 0xa940cd804d8002) (w 0x13f41ad404d809a 0x94c2f283f50976 0x15f430a81410a8e 0x111413b82790496)) (q (w 0x15e0e385a911e2 0x16a42be8277059d 0x1c7202cc1c711e2 0x1a4413d85a90682) (w 0xd4004870d0fce 0x1c60a2803480df 0xcfc1d880a70701 0x1994041831f13ce)))) (q (q (q (w 0x28ec3bd804f09b2 0x1fb402e88090dde 0x11440268071065a 0x1ce01a83ff029e) (w 0x38c4f381070179 0x20c43328083103e 0x1e743bd804f0b36 0x6dc02e854d0b3e)) (q (w 0x1de01a81e10f9e 0x1640b283090285 0x213c2be84af0042 0x102c00487ed11e2) (w 0x1c400f81290342 0x13203dc035009a 0xf0c358407f93e6 0x1fc0398087806a))) (q (q (w 0xd403f808703c2 0x1c400f81a080e7 0x1dc043408d809a 0x1ce039807f011a) (w 0xc4c41d8631001d 0x21c03d82630bba 0x1cc038801f058a 0x202418f4077809a)) (q (w 0x28ec3bd84d90fda 0x21c0f0805d0dde 0x114401a832d00ee 0x1cc046812913ce) (w 0x1ce039808d000e 0xb9c001861d041d 0x1ce2001c05b00aa 0x1ccc0e3829b01ba))))) (q (q (q (q (w 0x1340db86050e62 0x6cc06a4077806a 0x23c42be816f07e6 0x13c1a1865e80f7) (w 0x1e1c03d408d806a 0x16a404f80790f1e 0x1cc02684f90b46 0x23403f8087006a)) (q (w 0xed451f805880f3 0x71c04380210532 0x23c42cf86050afa 0x1fc03c840b036e) (w 0xd40398009011a 0x109424f87f280f3 0x134038820306f6 0x464008823a80f7))) (q (q (w 0x1403d811f023a 0x460268071003e 0x7e03c807300ed 0x13601a804f0419) (w 0x4400f805d0069 0x1cc063804d00f2 0x1fc0f0401180f2 0xd0400886b1006a)) (q (w 0x1f9c10b86908023 0x193a00fc70d0e3a 0x9ec37d81c5020a 0xd6004870d0d22) (w 0x4600882a500dd 0x9ec3e183f3004d 0x1a4425e802f0186 0x1c5c35787e70e32)))) (q (q (q (w 0x175c004870d0d9a 0x9e2fb8009040e 0x14432785fd0691 0x2435787110002) (w 0x17dc2eb80270022 0x7e004801e804f 0x4418c404d804e 0x9c008898280a3)) (q (w 0x18445385a880bb 0x14402e810b01ae 0x4e202ec0270022 0x17436085a904f6) (w 0xa94013801100a2 0x7440a34027809a 0x9ec3e584d90ac2 0x1abc348802f0186))) (q (q (w 0x1b3438b871d0fce 0x17dc2eb80090e1a 0x240a00fc01f005f 0x102c02c816f00ae) (w 0x1b1435886bb0d52 0xbc15280010012 0x45338027003e 0x434333404d803e)) (q (w 0x4412489830216 0x240c2a5815080af 0x118c23580570ad2 0x9ec13c816f04a6) (w 0xed402c827504ee 0x14401085a901f6 0x9c2058009038e 0x12f42bd883709f2))))))))) (q (q (q (q (q (q (q (q (w 0xbc02684450c2a 0x9e00f82a50022 0x7c01382a50841 0x434323401f805e) (w 0x1ac413d86fb038a 0x12c34588890002 0x752000c0010026 0x15840c4815b0426)) (q (w 0x30c13d80750df6 0x1b3438b87110d22 0x126400880090e1a 0x4242eb8013803e) (w 0x1840088384804f 0x204c40f86fb038a 0x7c00080270212 0x243f38012804f))) (q (q (w 0x4402182388013 0x175c0044013803e 0x8c03080128013 0xf9c51940138012) (w 0x1843e7854d0022 0x4c4f380270012 0x7a006c00d0013 0x13dc00b40119026)) (q (w 0x6dc008859f0d8e 0x2400686b1003e 0x286400f40098002 0x17dc000c0010012) (w 0x3608080008013 0x2400680350001 0x944000c001054a 0x1e341bc87a28013)))) (q (q (q (w 0xa3c000400d8f36 0x4e07280008023 0x200bc2730001 0x240bc401f8526) (w 0x9e14e80008047 0x2017c60f0001 0x9bc00040358542 0x12e13480008087)) (q (w 0x2026c9250001 0x24412405189e6 0x16600489d280af 0x202ec9d70001) (w 0x2420d406f82fa 0x1ce46d800080e3 0x203ac0b70001 0x82c00040778faa))) (q (q (w 0x1e600480f88003 0x1ca001c0090005 0x12fa004c01f008a 0x23c033806911d6) (w 0x1163b2878c803f 0x19e38c83790e45 0xbcc04a85f102b1 0x1c8c14685d480e7)) (q (w 0x1c7203dc7e70d22 0x1ea033c71b00ce 0x5426c407f83ca 0x1e5c31e8a2a810f) (w 0xda046c7230f1e 0x15ec53289970486 0xbc0b28037897a 0x1f4c0a4409b9082))))) (q (q (q (q (w 0x210204ec1c714ca 0x90c0334037806e 0x69a006c89d001a 0x7640e382190362) (w 0xbd403281531082 0x5c000881d03c6 0xdc089817b04ea 0x12f416e884f0af6)) (q (w 0x26c01783ff0fda 0x2860af84a0813f 0x28e0c3846b0242 0x194159857509e2) (w 0xed4000805b00aa 0x71c01082750432 0x15ec0db860502f6 0x27c16e8841097a))) (q (q (w 0x1ab204fc09b005e 0x71c1da84650146 0x11b405082968147 0x28c44e800d011a) (w 0x402d806505ce 0x8413a8219076a 0x15ec3e1817b038e 0x6dc25e82dd0c0a)) (q (w 0x27c04d802f07fe 0x1f4c0dd408d9082 0xb9204dc02f038e 0x6c404fc00100ca) (w 0x8fc04d80a182ca 0x16a410c82750482 0x15ec010805b009e 0x18140e383b5097a)))) (q (q (q (w 0xa04dc02f036e 0x128401f840f0876 0x29940e381b70c0a 0x65201fc4bd0af6) (w 0x64c09081330122 0x12f42bd8a65007e 0xed402a85a90432 0x2840db8605038e)) (q (w 0x1c544a3802b02a6 0x2364310881d0392 0x16c04d87190e22 0x23427c83ff00c2) (w 0x1f3c2e7854d0a1e 0x15ec01087ed109e 0x16a410c8275097a 0x6dc30281c7076a))) (q (q (w 0x25bc02c403f805e 0x8fc052c18b0147 0x1af435781370fa6 0x15ec0108451007e) (w 0xed42d48219097a 0xbc0db8605038e 0x594035812e807f 0x77400084d90e2a)) (q (w 0x1c6c0018065003e 0x23427c809b11d6 0x843f6884f0a1e 0x86413a84bd0af6) (w 0xe01f802f0b52 0x8fc0b282bd013d 0x1abc35f81370fa6 0xed401f80030d7a)))))) (q (q (q (q (q (w 0x71c01082750432 0x12f4302857b0b52 0x1c2001c02f036e 0x1bea01fc18d12de) (w 0x77411e894305ca 0xac0a98099032a 0x20743ba81c9001e 0x283c02d88d90c42)) (q (w 0x1f3c25e854d0af6 0x1e04372808d07fe 0xbc1f4871d0d82 0xa414a400f8006) (w 0x12f4427857b0f86 0x3c04287910fda 0x1b943c0871d0f16 0x13e4017850f0006))) (q (q (w 0x3440904003811a 0x11c26c828b0ee2 0x1f4c04e822d0f1e 0x8f411f85a9101e) (w 0x18140e383b500b6 0x12f42bd8021036e 0x8f402d80a1001f 0x8411f83b504ea)) (q (w 0x18141ff81c70b52 0x1c625e857b036e 0x1c403dc1c700f5 0x8a038c1b70b3e) (w 0x1504018809b8ade 0x8fc532828b050e 0x1abc36381370b52 0x1c435486bb0d7a)))) (q (q (q (w 0xc622884bd0af6 0x1c63c4829b0f1d 0xb940b280650001 0x16c03881370fa6) (w 0x8fc1da8275047a 0x18140e385a90042 0x27625e857b036e 0x27439187350e35)) (q (w 0x1b1a04ec1b70c0a 0x181404e86bf0e6a 0x162018c031036e 0x15dc4a186fb0516) (w 0xbec15b82b105ce 0x11c19c87750b92 0x1144507805b00aa 0x1b94027865f0f3a))) (q (q (w 0x12f42bd87810d82 0x1e44014806280b3 0x8f402c8029810a 0xfa425e857b0f86) (w 0x1b943c0871d0f16 0xbc1ff80030062 0x1b52001c08d09f2 0x101417d815d0666)) (q (w 0x25c016845b0586 0xb6030861307e6 0x62c3c280450529 0x44c0d686fb0486) (w 0x12f43e18499005a 0x179a016c4450c2a 0xd1451b403180c2 0x28a2022c04f0cb6))))) (q (q (q (q (w 0xd14331406380c2 0x193c1a2893e811b 0x1d6a04ec6af009e 0x13c3318061068a) (w 0xcc0cc409f8486 0x14ac22d82bd08ea 0x8c404c81e68067 0xbc2228549026e)) (q (w 0x104c0af84368143 0xb0c49440a7826e 0xac1d883b309ea 0xbc09b80830132) (w 0x2ae0a5802e8153 0xe017814b0005 0x29c1f983450cb9 0x4540f882e70be6))) (q (q (w 0x1f0c27c84990142 0x286017804f097a 0x84c47282970065 0x1cc26c823100d6) (w 0xfcc515809705de 0x1d543ae87510daa 0x16c03080550142 0x1f0c27c8499026e)) (q (w 0xbc2228549097a 0xbc0d680368067 0x59417c8016806f 0xc0088037101e) (w 0xb9200bc02f026e 0x1e3201bc0210f0a 0xc16280170486 0x1ce09586ac802f)))) (q (q (q (w 0x162050c3ff001d 0x594050878b026e 0x8441ff801700e6 0x150200bc02f0006) (w 0x29453240598136 0x26e0e385a9047e 0x1aec35e86c1026e 0xc10880170d52)) (q (w 0x114401784bd0af6 0x1434214847c802f 0x1c844da84eb08d6 0xadc09940a183ae) (w 0xa2c0b282fb14ca 0x28439180730b92 0x22f431083390e2a 0x71c2d48055127e))) (q (q (w 0x1c5c38c86af0e3a 0xc10883ff002e 0x12f42bd81b70c0a 0xbbc04a4017805e) (w 0x28ac04b817100e7 0xaac19683b501da 0x8411f889d14ca 0x26dc0bd80531082)) (q (w 0x15ec0db86050022 0x29609b84bd0f86 0x10bc030809501d9 0xbbc20281710226) (w 0x25c25e87c31456 0x3442080a7826e 0x15402c400d913a 0x29941da818b014e))))))) (q (q (q (q (q (q (w 0x71c2d48021047e 0x12f42bd81b70c0a 0x1e040144059826e 0x3427c80590dca) (w 0x15ec1088137014a 0x1e32006c4bd0f86 0x90c13a8071136e 0x343c581c70b52)) (q (w 0x12fa006c1b70c0a 0xa5c0f8823100d2 0x28ac2178a65057a 0x1b0435f882f026e) (w 0x84400686bb0d7a 0x152425e87c30af6 0x1c8a006c4450c2a 0x14cc39089b70e6a))) (q (q (w 0x1c6c2d481c704ea 0x5c00687190e3a 0xc01781b70c0a 0x142448880c48007) (w 0xe0558002801b 0xba00bc08f031d 0x4941d84029808a 0x1043314045926e)) (q (w 0x1a602786490cb2 0x1364041885f0089 0x10c1944045817e 0x1b54020875b001a) (w 0x184022875d0ea2 0xbc26c808f010e 0xd14034400d817e 0x1f0c04380a9007a)))) (q (q (q (w 0xbc26c808f097a 0x104497875a807b 0x1d743a886d5122a 0x23c015800d007a) (w 0xa426c80870132 0xc05f802f00c2 0xea2006c3ff00de 0x1af44748123058e)) (q (w 0x49c18b40298d6a 0x217c021832908d2 0xa401582dd07fe 0x15241a086b51302) (w 0x12f422285cf0f86 0xc017800d0f9e 0xfa006c02f013a 0x74007823f050e))) (q (q (w 0x1df43c7878b0b52 0xec2007c4510dc2 0x217c49b80fd00fa 0xfe401584d90106) (w 0xa605f87cf0a9a 0x71c01ec23f05c9 0x1d4436a823d1062 0x3c09b8029141e)) (q (w 0x1364043808f00aa 0xc05f83ff00c2 0x12f42bd81b70b3e 0x28a007c02f001a) (w 0x20c40e3823f0516 0x1b1c3608137047a 0x3c35486bb0d7a 0x15ec0db859f08a2))))) (q (q (q (q (w 0x3e017800d097a 0x167c007807b0e39 0x36017800d036e 0x218c23f804b0a45) (w 0x8b4172400f87fe 0x71c014c23f047a 0x1b843be878b1062 0x25b449b811a807f)) (q (w 0x217c46c81c90026 0x8fc01b401387fe 0x5ec11e8243038e 0xfc09b80131082) (w 0x15ec0db859f010e 0xac0478083097a 0x3400784d90132 0xde00180bf005e))) (q (q (w 0x2994418818b0045 0x283c36a82e70af2 0x23c02a80371256 0x12f426c859f0af6) (w 0xbc030800f036e 0x342288003017e 0xde12187628047 0x15ec11e809b0d82)) (q (w 0x1aec3548451097a 0xbc01186bd026e 0x163c1274023801a 0xac048808b0566) (w 0x1c844a3801302a6 0x16a410c81d70142 0x20c40e8055038e 0x136404387110c0a)))) (q (q (q (w 0x2fc1ff8061036e 0xbc38c86af0d9a 0xc006800f0e3a 0x10b404a400d8046) (w 0x104a007ca2b012e 0x1b94042885d00e6 0x4e09b84bd0f86 0x1843a983430cb5)) (q (w 0x27a011c02f009e 0xbc00680230066 0x4c11e80588067 0x136402a80230066) (w 0x3400180bf00c2 0x142c16e4023805e 0x12f43e18a2b0852 0x3401186bd0d7e))) (q (q (w 0x57404b4023805e 0x143c018802c8067 0x4dc007402d826e 0x1dfc11e809a801f) (w 0xb40098021001e 0x22402a81bb026e 0x2fc26c804f00c2 0x111444788f10afa)) (q (w 0x57c00c400f805e 0x28ac30a82bd0486 0xcc0b48445111e 0x1afc4178137047a) (w 0x3c35e86a90d76 0xbc00180230a1e 0x14cc107400f801a 0x16a40e380570432)))))) (q (q (q (q (q (w 0x1c72009c4450c2a 0x1c644758013068a 0x184388804f0c9e 0x7c173861d0b0a) (w 0x2fc222861509b2 0x1b34006802f0006 0xe287800f0d5e 0x19c23681ad08c5)) (q (w 0x1c6c0db86050e3a 0x1c4400183450e46 0x1abc02780610c9e 0xe017800d001e) (w 0x1d5c3b480290b51 0x23c01589750ea2 0x16c26c83f90106 0x15f401087d100c2))) (q (q (w 0xed4172400d91e2 0x18142d4823f038e 0x3e478857d036e 0x16c00b82310426) (w 0x23c42be80210b16 0xc0c16181c28027 0x115c17d83210666 0x5e3f685f908b6)) (q (w 0x16e400b823d0881 0x18402d80550562 0xbc09881b101ee 0xe341768224802f) (w 0x1b421d83a50cda 0x11c4237801700d6 0x4c0d783b50036 0x1f3c2e781b70c0a)))) (q (q (q (w 0xbc478857d0042 0x42c040401381ee 0x21044868039002f 0x4a4015801313fe) (w 0xbc001800d0802 0x662ca81208027 0x1d3c00080090d29 0xb9c0ca80650182)) (q (w 0x8f413a89b70032 0x1d5c51485a9047e 0x6dc30280610ea2 0x23c42be80210fa2) (w 0x62000c0f7017e 0xe411e877301a2 0x22742d4823f121a 0x4a400987910efe))) (q (q (w 0xc010800d0002 0x1814017805b0802 0x6478857d036e 0x286402782430119) (w 0xfe402f4009805e 0x4e47887d109b2 0x450c800900c5 0x92000c003005e)) (q (w 0x286416e40098452 0x37a00dc0010006 0x7e01789830482 0x24c00740238002) (w 0xb0c1d48015045a 0x1ae40a1835d0f42 0xb744868039047a 0x1b0401181290d6e))))) (q (q (q (q (w 0x1aa43e785cf0036 0x1004001802f0002 0x1424274833e8003 0x24fc45e8181001f) (w 0x601780010d5e 0x4a404d80090d6d 0x23c416e823d0afa 0x1b0400f800b0d72)) (q (w 0xbc35486bb006e 0x26001800108a2 0xfb400881db1229 0xc01780611306) (w 0x4600080c90012 0x5601780630011 0x6540a1804d0e9d 0x3dc11f823d0032))) (q (q (w 0x342d486050fa2 0x1b543a881b711e2 0x54507802f00c2 0xc000802f0022) (w 0xb4c1ca40118012 0x16b417383610876 0x181401083b50032 0x8fc11e85cf0afa)) (q (w 0x16a43e788f1036e 0x4a00ac05b038e 0x2c00a89ff002e 0xbc094802b0682) (w 0x2400180010816 0xba000c011065a 0x2e0008009927e 0xbc005800f1179)))) (q (q (q (w 0x22f2005c0010d5e 0x4357800b0302 0x28640014001805e 0x8a4036866c8017) (w 0x144c090809b05ce 0x15f423c823f047a 0x23c4006801d0b52 0x18436a8751141e)) (q (w 0x4030875d0156 0x36001802f08a2 0xbc4c1810b0075 0xbc47885a5141e) (w 0xb74006800b0002 0x289400e400b801a 0xbc0008061141e 0x584031400d8016))) (q (q (w 0x10040008003001a 0x72006c00b005e 0x2c007c6c10346 0xbc00680010d8e) (w 0x4e0b082dc8023 0x2c200800d0022 0x2e0008003005e 0x36017832d0029)) (q (w 0xac006834313fd 0x2c205802f0252 0xea006c0ab0006 0xbc47885a500ba) (w 0x1b04005800d0002 0x8a416d4011801a 0x20c414385130136 0x23c42be85a5003a)))))))) (q (q (q (q (q (w 0x4a435b80110d72 0x1aa4005802f0d82 0xc00086c70d76 0x2a008c451001a) (w 0x3c005c0110682 0xbc000800d0d8e 0x3400584010026 0xe0008003005e)) (q (w 0x2e0e3828d0da5 0x1a42004c0030011 0x23c42d287e70e52 0x4391802f0e3a) (w 0x9c00483410006 0x101c25087808003 0x1ca43334003880a 0x2612086890d06))) (q (q (w 0x374000c0350001 0x19dc1208710801b 0x19a412086ae801f 0x4e03c88f08023) (w 0x9c0088077001d 0x3449d400f806a 0xfec0234015804e 0x1a0c236801c802f)) (q (w 0xbc12086890d02 0x1a44236800a8033 0x1c743f3871b0e46 0x2e01780270032) (w 0x40078015002e 0x540058001000e 0x1c1a0800e800f 0x2405f87b2800f)))) (q (q (q (w 0xc3c017805d07a6 0x1f9c0874009801e 0x1f3405d80090686 0xc3c002805101fa) (w 0x3c00a8001004e 0x5400580270022 0x14000871e800b 0x4c33f4005801e)) (q (w 0x26000802f0482 0x914145813305c9 0x7742be805b00aa 0x1c8c47882490b52) (w 0x1c5c33887190e2a 0xbc0e380090d9a 0xdac17082908017 0xf3c00580108027))) (q (q (w 0x23c01e40178176 0x8403f8219132a 0x18142be805b0006 0x2c0db88f10b52) (w 0x4401781c7004e 0x4013801700ea 0xe0028007002a 0x401380130679)) (q (w 0x122001c003001e 0x2601380bb0012 0x2ec00482e30d5d 0x9c00380050006) (w 0xe01a80271276 0xbc2fe87f31305 0x6001810d0002 0x160008053005d))))) (q (w 0x14000848d005d 0x400682dc8003 0x1bec1468204800b 0x1b1c0868647038a) (w 0xc01780050002 0x35004e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h28 h32 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u104 := (R (R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u40 := (R u104 Z2011 104)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1274,(R (R Z2539 u97 97) u114 114),Z3817⟩,⟨(R Z510 u66 66),Z1507,Z2782,Z3935⟩,⟨(R u112 (R u80 Z807 80) 112),Z1867,(R u28 Z3091 28),Z4028⟩,⟨Z1065,(R Z2115 u97 97),Z3553,Z4145⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨Z546,(R u127 (R u95 Z1595 95) 127),(R (R Z2882 u40 40) u55 55),Z3957⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4048⟩,⟨(R u82 Z1115 82),Z2181,Z3615,Z4166⟩⟩,⟨⟨(R u65 Z237 65),(R u32 (R u28 Z1400 28) 32),Z2682,Z3886⟩,⟨Z619,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2946,Z3977⟩,⟨Z941,(R u112 (R u104 Z2045 104) 112),Z3323,Z4091⟩,⟨(R u32 Z1187 32),Z2281,Z3697,(R u32 Z1187 32)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1473 u31 31) u61 61),Z2745,Z3915⟩,⟨Z659,Z1790,Z2995,Z4005⟩,⟨(R u82 Z997 82),Z2080,Z3467,Z4116⟩,⟨(R Z1234 u96 96),Z2349,Z3765,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1283,(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z518,(R u32 Z1514 32),Z2789,Z3939⟩,⟨(R u112 (R u80 Z816 80) 112),Z1881,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),Z4032⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3575,Z4153⟩⟩,⟨⟨Z175,(R u28 Z1343 28),Z2647,Z3866⟩,⟨Z556,(R (R u95 Z1600 95) u96 96),(R u104 Z2897 104),Z3961⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u63 Z3235 63),Z4054⟩,⟨Z1129,(R Z2196 u59 59),Z3632,Z1129⟩⟩,⟨⟨(R Z295 u66 66),(R u32 (R u28 Z1411 28) 32),(R Z2694 u114 114),Z3898⟩,⟨Z628,Z1763,(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨Z961,(R u112 (R u104 Z2052 104) 112),Z3333,Z4099⟩,⟨Z1192,(R Z2300 u61 61),Z3718,Z1192⟩⟩,⟨⟨(R u1 Z421 1),Z1481,(R (R Z2752 u119 119) u125 125),Z3919⟩,⟨Z665,(R Z1795 u97 97),Z3003,Z4011⟩,⟨Z1027,Z2091,Z3493,Z4121⟩,⟨Z1242,(R u63 Z2398 63),Z3786,Z1242⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1288,(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨Z525,Z1535,(R Z2800 u114 114),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),Z1893,Z3194,Z4038⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),Z3589,Z4158⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1367 u31 31) u59 59),Z2655,Z3875⟩,⟨Z560,(R u34 (R u1 Z1666 1) 34),Z2920,Z3965⟩,⟨Z922,(R u104 Z1985 104),(R u63 (R u32 Z3268 32) 63),Z4060⟩,⟨(R u7 Z1141 7),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3641,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z309 7),Z1447,Z2700,Z3902⟩,⟨Z633,Z1768,Z2965,Z3985⟩,⟨Z967,(R u104 Z2056 104),Z3341,Z4106⟩,⟨(R u32 Z1200 32),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3726,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z437 65),Z1490,Z2757,Z3923⟩,⟨(R u80 Z700 80),(R u34 Z1813 34),(R Z3013 u114 114),Z4016⟩,⟨Z1039,Z2097,Z3500,Z4127⟩,⟨Z1251,Z2488,Z3793,Z1251⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u28 (R u18 Z1299 18) 28),Z2623,Z3842⟩,⟨Z531,(R Z1549 u96 96),Z2859,Z3951⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1901 u97 97),(R Z3200 u61 61),Z4044⟩,⟨(R u82 Z1107 82),(R (R Z2166 u108 108) u110 110),Z3595,Z4162⟩⟩,⟨⟨(R u1 Z213 1),(R u95 Z1384 95),Z2678,Z3882⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z3971⟩,⟨Z936,(R u104 Z2041 104),Z3317,Z4064⟩,⟨(R u95 Z1166 95),Z2231,Z3665,(R u95 Z1166 95)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1468 u31 31),(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨Z651,Z1780,Z2989,Z3995⟩,⟨(R u18 Z974 18),Z2065,Z3460,Z4111⟩,⟨Z1215,Z2336,Z3741,Z1215⟩⟩,⟨⟨(R u65 Z447 65),(R u32 Z1502 32),Z2768,Z3929⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1841 98),Z3071,Z4022⟩,⟨Z1048,Z2106,Z3524,Z4131⟩,⟨Z1260,Z2513,Z3803,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1277,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z512,Z1510,Z2783,Z3936⟩,⟨(R u112 (R u80 Z810 80) 112),Z1874,(R Z3092 u59 59),Z4029⟩,⟨Z1069,(R Z2116 u97 97),Z3559,Z4147⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1332 82),(R Z2643 u119 119),Z3858⟩,⟨Z547,(R u127 (R u95 Z1597 95) 127),(R (R Z2883 u40 40) u55 55),Z3958⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4049⟩,⟨(R u82 Z1120 82),(R Z2191 u59 59),Z3617,Z4167⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R u28 Z1401 28) 32),Z2690,Z3895⟩,⟨Z621,Z1746,Z2947,Z3978⟩,⟨Z950,(R u112 (R u104 Z2046 104) 112),Z3325,Z4093⟩,⟨Z1189,Z2294,Z3703,Z1189⟩⟩,⟨⟨(R u7 Z323 7),(R u95 Z1474 95),(R (R Z2747 u119 119) u125 125),Z3916⟩,⟨Z660,Z1791,Z2997,Z4007⟩,⟨(R u82 Z1000 82),Z2086,Z3488,Z4118⟩,⟨Z1235,(R Z2351 u48 48),Z3773,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,Z2594,Z3829⟩,⟨Z519,(R u32 Z1515 32),Z2793,Z3940⟩,⟨(R u112 (R u80 Z818 80) 112),Z1886,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),Z4033⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3579,Z4154⟩⟩,⟨⟨(R Z190 u66 66),(R u28 Z1344 28),Z2652,Z3868⟩,⟨Z557,(R u32 (R u28 Z1617 28) 32),(R u104 Z2901 104),Z3962⟩,⟨(R u82 Z910 82),(R u104 (R u98 Z1943 98) 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4055⟩,⟨Z1130,Z2211,Z3633,Z1130⟩⟩,⟨⟨(R u7 Z302 7),(R u32 (R u28 Z1412 28) 32),(R Z2696 u114 114),Z3899⟩,⟨Z630,Z1764,(R (R Z2960 u123 123) u125 125),Z3982⟩,⟨Z962,(R u104 Z2053 104),Z3335,Z4101⟩,⟨(R u32 Z1196 32),(R Z2302 u61 61),Z3719,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z423 1),(R u95 Z1484 95),Z2753,Z3920⟩,⟨Z670,(R Z1796 u97 97),Z3004,Z4013⟩,⟨Z1032,Z2093,Z3495,Z4122⟩,⟨Z1245,(R u63 Z2399 63),Z3787,Z1245⟩⟩⟩,⟨⟨⟨Z88,(R u28 (R u18 Z1290 18) 28),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z528,Z1536,(R Z2802 u114 114),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,Z3195,Z4039⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3591,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u95 Z1378 95),Z2665,Z3877⟩,⟨Z561,(R u34 (R u1 Z1668 1) 34),Z2921,Z3967⟩,⟨Z924,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 Z3269 63),Z4061⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3644,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z310 7),Z1452,Z2719,Z3906⟩,⟨Z634,Z1769,Z2966,Z3991⟩,⟨Z970,(R u112 (R u104 Z2057 104) 112),Z3385,Z4108⟩,⟨(R u32 Z1202 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3733,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1498 u125 125),Z2761,Z3924⟩,⟨(R Z722 u110 110),(R u104 (R u98 Z1826 98) 104),(R Z3015 u114 114),Z4017⟩,⟨Z1043,Z2100,Z3505,Z4128⟩,⟨Z1254,Z2499,Z3799,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u28 (R u18 Z1303 18) 28),Z2624,Z3847⟩,⟨Z532,(R Z1550 u96 96),Z2872,Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1903 u97 97),(R Z3201 u61 61),Z4045⟩,⟨(R u82 Z1108 82),Z2170,Z3596,Z4163⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1391 u92 92) u123 123),Z2679,Z3883⟩,⟨(R u80 Z592 80),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z3973⟩,⟨Z937,(R u112 (R u104 Z2042 104) 112),Z3318,Z4079⟩,⟨(R (R Z1178 u71 71) u119 119),Z2233,Z3670,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨Z653,Z1781,Z2991,Z3996⟩,⟨(R u28 (R u18 Z981 18) 28),Z2074,Z3462,Z4112⟩,⟨Z1227,Z2337,Z3745,Z1227⟩⟩,⟨⟨(R u65 Z449 65),(R u32 Z1503 32),Z2776,Z3930⟩,⟨(R u80 Z751 80),Z1852,Z3085,Z4023⟩,⟨Z1053,Z2109,Z3540,Z4132⟩,⟨Z1265,Z2525,Z3806,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z513,(R u32 Z1512 32),Z2787,Z3937⟩,⟨(R u112 (R u80 Z812 80) 112),Z1875,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4030⟩,⟨Z1070,Z2117,Z3560,Z4149⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1334 82),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z548,(R u127 (R u95 Z1598 95) 127),(R (R Z2884 u40 40) u55 55),Z3959⟩,⟨(R u82 Z903 82),(R u34 Z1924 34),(R (R Z3228 u110 110) u125 125),Z4051⟩,⟨(R u82 Z1121 82),(R Z2193 u59 59),Z3619,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R u28 Z1406 28) 32),Z2691,Z3896⟩,⟨Z622,Z1751,Z2948,Z3979⟩,⟨Z952,(R u104 Z2047 104),Z3327,Z4095⟩,⟨(R u32 Z1190 32),(R Z2297 u61 61),Z3706,(R u32 Z1190 32)⟩⟩,⟨⟨Z406,(R u95 Z1476 95),(R (R Z2748 u119 119) u125 125),Z3917⟩,⟨Z663,Z1792,Z2998,Z4009⟩,⟨Z1023,Z2088,Z3489,Z4119⟩,⟨Z1236,(R u63 Z2394 63),Z3774,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,Z2598,Z3830⟩,⟨Z522,(R u32 Z1516 32),Z2794,Z3941⟩,⟨(R u112 (R u80 Z821 80) 112),Z1887,(R (R (R Z3123 u92 92) u108 108) u128 128),Z4034⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3582,Z4156⟩⟩,⟨⟨Z194,(R u28 Z1349 28),Z2653,Z3873⟩,⟨Z558,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2907 u119 119) u128 128),Z3963⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1958,(R u63 Z3265 63),Z4057⟩,⟨(R u7 Z1132 7),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3635,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u32 (R u28 Z1413 28) 32),(R Z2697 u114 114),Z3900⟩,⟨Z631,Z1765,(R (R Z2961 u123 123) u125 125),Z3983⟩,⟨Z963,(R u112 (R u104 Z2054 104) 112),Z3337,Z4103⟩,⟨(R u32 Z1197 32),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3721,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z424 1),(R u95 Z1485 95),Z2755,Z3921⟩,⟨(R Z694 u16 16),(R u34 Z1801 34),Z3007,Z4014⟩,⟨Z1037,Z2094,Z3496,Z4123⟩,⟨Z1247,(R u63 Z2401 63),Z3789,Z1247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u18 Z1293 18),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨Z529,Z1546,(R Z2804 u114 114),Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R Z3198 u61 61),Z4040⟩,⟨(R u18 Z1095 18),(R u98 Z2152 98),Z3593,Z4160⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1379 95),Z2671,Z3880⟩,⟨Z563,(R u34 (R u1 Z1669 1) 34),Z2922,Z3969⟩,⟨Z934,(R u112 (R u104 Z2039 104) 112),(R u63 (R u32 Z3271 32) 63),Z4062⟩,⟨Z1156,(R (R Z2222 u111 111) u123 123),Z3649,Z1156⟩⟩,⟨⟨(R u7 Z314 7),Z1453,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨Z637,Z1777,Z2971,Z3993⟩,⟨(R u18 Z971 18),(R u104 Z2060 104),Z3424,Z4109⟩,⟨Z1205,(R (R Z2328 u111 111) u125 125),Z3735,Z1205⟩⟩,⟨⟨(R u65 Z443 65),Z1500,Z2762,Z3926⟩,⟨Z724,(R u98 Z1828 98),(R Z3016 u114 114),Z4018⟩,⟨Z1044,Z2102,Z3517,Z4129⟩,⟨Z1256,Z2511,Z3800,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1319 82),Z2636,Z3848⟩,⟨Z536,(R u127 (R u95 Z1592 95) 127),(R (R Z2880 u40 40) u55 55),Z3955⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4046⟩,⟨(R u82 Z1109 82),Z2171,Z3613,Z4164⟩⟩,⟨⟨(R u65 Z226 65),(R u32 (R u28 Z1395 28) 32),Z2680,Z3884⟩,⟨(R (R Z615 u92 92) u108 108),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z3975⟩,⟨Z938,(R u104 Z2043 104),Z3319,Z4081⟩,⟨Z1182,(R Z2249 u48 48),Z3684,Z1182⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1470 u31 31) u61 61),Z2732,Z3913⟩,⟨Z654,Z1782,Z2992,Z3997⟩,⟨(R u18 Z983 18),Z2076,Z3463,Z4113⟩,⟨(R Z1232 u96 96),Z2338,Z3756,(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u32 Z1504 32),Z2779,Z3932⟩,⟨(R u95 (R u80 Z753 80) 95),Z1854,(R u28 Z3086 28),Z4024⟩,⟨Z1058,(R Z2112 u97 97),Z3543,Z4141⟩,⟨Z1268,(R (R Z2537 u97 97) u114 114),Z3810,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1282,(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z517,(R u32 Z1513 32),Z2788,Z3938⟩,⟨(R u80 Z814 80),Z1880,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4031⟩,⟨Z1076,(R u34 Z2119 34),Z3574,Z4151⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z554,(R u127 (R u95 Z1599 95) 127),(R Z2885 u40 40),Z3960⟩,⟨(R u82 Z906 82),(R u104 (R u98 Z1932 98) 104),(R (R Z3229 u110 110) u128 128),Z4053⟩,⟨Z1126,(R Z2195 u59 59),Z3620,Z1126⟩⟩,⟨⟨(R Z244 u71 71),(R u32 (R u28 Z1407 28) 32),Z2693,Z3897⟩,⟨Z625,Z1752,Z2958,Z3980⟩,⟨Z953,(R u112 (R u104 Z2051 104) 112),Z3328,Z4097⟩,⟨(R u32 Z1191 32),(R Z2299 u61 61),Z3716,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z420 1),Z1478,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨Z664,(R Z1794 u97 97),Z3001,Z4010⟩,⟨Z1025,Z2089,Z3491,Z4120⟩,⟨Z1239,(R u63 Z2396 63),Z3784,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1287,Z2604,Z3832⟩,⟨Z524,Z1533,Z2799,Z3943⟩,⟨(R (R u80 Z824 80) u96 96),Z1892,Z3177,Z4036⟩,⟨(R u18 Z1087 18),(R u34 Z2134 34),Z3586,Z4157⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1355,Z2654,Z3874⟩,⟨Z559,(R u34 (R u1 Z1663 1) 34),Z2912,Z3964⟩,⟨Z917,(R (R Z1979 u40 40) u55 55),(R u63 Z3266 63),Z4059⟩,⟨(R u7 Z1135 7),(R (R Z2218 u108 108) u111 111),Z3639,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z308 7),(R u28 Z1418 28),(R Z2699 u114 114),Z3901⟩,⟨Z632,Z1766,(R (R Z2964 u123 123) u125 125),Z3984⟩,⟨Z964,(R u112 (R u104 Z2055 104) 112),Z3339,Z4104⟩,⟨(R u32 Z1199 32),(R (R Z2324 u110 110) u111 111),Z3722,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z426 1),(R u95 Z1487 95),Z2756,Z3922⟩,⟨(R Z695 u16 16),(R u34 Z1802 34),Z3010,Z4015⟩,⟨Z1038,Z2096,Z3498,Z4125⟩,⟨Z1248,(R u63 Z2402 63),Z3791,Z1248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1297 18),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z530,(R Z1547 u96 96),(R Z2805 u114 114),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1900 u97 97),(R Z3199 u61 61),Z4042⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),Z3594,Z4161⟩⟩,⟨⟨(R u1 Z212 1),Z1381,Z2673,Z3881⟩,⟨Z564,(R u34 Z1719 34),Z2932,Z3970⟩,⟨Z935,(R u104 Z2040 104),(R u63 (R u32 Z3273 32) 63),Z4063⟩,⟨(R u95 Z1157 95),Z2226,Z3651,(R u95 Z1157 95)⟩⟩,⟨⟨(R u7 Z315 7),Z1464,(R (R Z2722 u55 55) u61 61),Z3908⟩,⟨Z648,Z1778,Z2972,Z3994⟩,⟨(R u28 (R u18 Z972 18) 28),Z2064,Z3451,Z4110⟩,⟨Z1212,Z2335,Z3739,Z1212⟩⟩,⟨⟨(R u65 Z446 65),(R u32 Z1501 32),Z2767,Z3928⟩,⟨(R u7 Z735 7),(R u104 (R u98 Z1837 98) 104),(R Z3017 u114 114),Z4020⟩,⟨Z1046,Z2103,Z3521,Z4130⟩,⟨Z1259,Z2512,Z3801,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1322 82),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z542,(R u127 (R u95 Z1594 95) 127),(R Z2881 u55 55),Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),Z4047⟩,⟨(R u82 Z1113 82),Z2175,Z3614,Z4165⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R u28 Z1399 28) 32),Z2681,Z3885⟩,⟨Z618,(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z3976⟩,⟨Z940,(R u104 Z2044 104),Z3321,Z4083⟩,⟨(R u32 Z1184 32),Z2276,Z3686,(R u32 Z1184 32)⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1471 u31 31) u61 61),Z2736,Z3914⟩,⟨Z657,Z1789,Z2994,Z3998⟩,⟨(R u28 (R u18 Z985 18) 28),Z2077,Z3465,Z4114⟩,⟨(R Z1233 u96 96),Z2339,Z3763,(R Z1233 u96 96)⟩⟩,⟨⟨(R u65 Z452 65),Z1506,Z2781,Z3934⟩,⟨(R u95 (R u80 Z756 80) 95),Z1866,(R u28 Z3087 28),Z4026⟩,⟨Z1059,(R Z2114 u97 97),Z3546,Z4143⟩,⟨Z1271,(R (R Z2538 u97 97) u114 114),Z3813,Z1271⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
