import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2577098 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (lf 1400995) (lf 1663171) (lf 7047274567)) (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 3020251149) (lf 14027432139) (lf 16443662563)) (node (node (lf 47830836371463) (lf 105565330604086) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 16443482325) (lf 3449251)) (node (node (lf 120407194820755) (lf 136353804124246) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 53332555817037) (lf 3178821))) (node (node (node (lf 188423) (lf 13087408144) (lf 188423) (lf 188423)) (lf 30239321546759) (lf 12027736542807803314182) (lf 66528037642281)) (node (node (lf 96766755176584) (lf 133051511095326) (lf 96766755176584) (lf 96766755176584)) (lf 1433647) (lf 62128917192781) (lf 139104933028021)) (node (node (lf 118209782145159) (lf 13087752250) (lf 118209782145159) (lf 118209782145159)) (lf 12416622771) (lf 14430036119) (lf 3490077)) (node (node (lf 85837127663781805736280076) (lf 136354475212896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026797) (lf 121510733455517) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 102264782405656) (lf 84122371432583) (lf 84122371432583)) (lf 7046766631) (lf 5436416009) (lf 129207784521898)) (node (node (lf 10134659219) (lf 14631067738) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 63228026200147) (lf 1117025763931635894)) (node (node (lf 119309428007063) (lf 15369502784) (lf 119309428007063) (lf 119309428007063)) (lf 1396146124410372118) (lf 119311441764505) (lf 3309863)) (node (node (lf 1288047087694594070) (lf 136354877866086) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103916399665309) (lf 9298167940976408625308) (lf 3440993))) (node (node (node (lf 2885902347) (lf 95667980976156) (lf 2885902347) (lf 2885902347)) (lf 32438747488267) (lf 15772262603) (lf 876591)) (node (node (lf 99516339626131) (lf 102266258800686) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 8929206034056095482002) (lf 139104664395965)) (node (node (lf 32437673615371) (lf 15704342595) (lf 32437673615371) (lf 32437673615371)) (lf 94300641436780481642561560) (lf 1558296054712647754) (lf 3522871)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 1859683) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 696393) (lf 6913024039)) (node (node (lf 2080514059) (lf 100066161770526) (lf 2080514059) (lf 2080514059)) (lf 7315365933) (lf 14832771277) (lf 1099011914909499570)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (lf 8929043885775664726162) (lf 1761367) (lf 3244303)) (node (node (lf 120409073868947) (lf 15369715802) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272302936090) (lf 51133398229021) (lf 3293509))) (node (node (node (lf 4764917767) (lf 15369109520) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 118210990497927) (lf 7315742795)) (node (node (lf 936845489248239752) (lf 11678277678) (lf 936845489248239752) (lf 936845489248239752)) (lf 401455) (lf 62128917192721) (lf 9150688575524852891828)) (node (node (lf 7896026202252887867526) (lf 15369453626) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685090997) (lf 48934106603545) (lf 3440927)) (node (node (lf 103914386186381) (lf 15704342629) (lf 103914386186381) (lf 103914386186381)) (lf 68723570860085) (lf 139103322218709) (lf 3539287))) (node (node (node (lf 92919001391241) (lf 119856968712216) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 14564270279) (lf 68727060930605)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 102158438020455122562727954) (lf 1693419988130267192)) (node (node (lf 828746454143238280) (lf 133053792796736) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558581) (lf 119311441666201) (lf 3244331)) (node (node (lf 1302678) (lf 136355146301546) (lf 1302678) (lf 1302678)) (lf 139100906021021) (lf 1585320401323098192) (lf 3162467))) (node (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (lf 96218878664843) (lf 15772246155) (lf 7584194641)) (node (node (lf 117110136316053) (lf 117659421818926) (lf 117110136316053) (lf 117110136316053)) (lf 32439284441139) (lf 7852433491) (lf 139104597278908)) (node (node (lf 50031738707979) (lf 16241279043) (lf 50031738707979) (lf 50031738707979)) (lf 106115288719513) (lf 121510733439179) (lf 3359035)) (node (lf 53328528777233) (lf 106115557171377) (lf 8929260084949279064226) (lf 3178869)))) (node (node (node (node (lf 1597579) (lf 83572547584016) (lf 1597579) (lf 1597579)) (lf 1482921) (lf 1679561) (lf 15504007335)) (node (node (lf 3154370567) (lf 13087522846) (lf 3154370567) (lf 3154370567)) (lf 11611234445) (lf 14832738445) (lf 68727329415253)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 3825639475) (lf 1540279456911376406) (lf 3277077)) (node (node (lf 8043618172539944263826) (lf 133055537627226) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 103916399583387) (lf 68725987057693) (lf 3342663))) (node (node (node (lf 13355786375) (lf 133050571571216) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 15503777927) (lf 130307900334283)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 97318524510375) (lf 15101206729) (lf 2040023)) (node (node (lf 48932092846101) (lf 133053390143546) (lf 48932092846101) (lf 48932092846101)) (lf 16443220149) (lf 66526426882121) (lf 3178789)) (node (node (lf 121506572181645) (lf 16241279077) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311925) (lf 139103322218653) (lf 3440987))) (node (node (node (lf 900812294115631238) (lf 128653061865496) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416589993) (lf 14027399305) (lf 139104127639725)) (node (node (lf 14161240211) (lf 917539) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 120410819158163) (lf 136905641107641)) (node (node (lf 972878684850667656) (lf 14362894422) (lf 972878684850667656) (lf 972878684850667656)) (lf 66524816023607) (lf 136903762026649) (lf 3162419)) (node (node (lf 35736342749213) (lf 16912449648) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472877) (lf 12986944727638820388896) (lf 3178857))) (node (node (node (lf 13624500363) (lf 123155772080156) (lf 13624500363) (lf 13624500363)) (lf 129205167055019) (lf 5436448843) (lf 7583965233)) (node (node (lf 30238247673875) (lf 15369355310) (lf 30238247673875) (lf 30238247673875)) (lf 63225878470707) (lf 7852433429) (lf 3195139)) (node (node (lf 102815008792731) (lf 119861129461846) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 120960977617098) (lf 3522875)) (node (lf 53330676293657) (lf 12953551024) (lf 893029) (lf 3252619)))) (node (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (lf 1876149) (lf 1876173) (lf 1908841)) (node (node (lf 82209907429036952849055752) (lf 15369224222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906250925) (lf 1704138) (lf 112434676557187076642734132)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 7852204085) (lf 119311441649815) (lf 3490073)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 123709890977997) (lf 3342667))) (node (node (node (lf 891803995751907463) (lf 86871619387416) (lf 891803995751907463) (lf 891803995751907463)) (lf 8486322021408760414342) (lf 5973286983) (lf 129758144512202)) (node (node (lf 5570224147) (lf 1597603) (lf 5570224147) (lf 5570224147)) (lf 11812593830) (lf 123709085524113) (lf 1990839)) (node (node (lf 84122774184073) (lf 117660629778496) (lf 84122774184073) (lf 84122774184073)) (lf 11437233557518980268054) (lf 66526963769417) (lf 3309861)) (node (node (lf 990895282651873428) (lf 16913309820) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115557187765) (lf 8265136760400524181660) (lf 3277149))) (node (node (node (lf 2885787659) (lf 138548666662936) (lf 2885787659) (lf 2885787659)) (lf 15637881001) (lf 8560262142083443769480) (lf 925803)) (node (node (lf 10182981059645284720658) (lf 16643981347) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751783081) (lf 133605361344659) (lf 1711436585663037532)) (node (node (lf 50029859676187) (lf 1876035) (lf 50029859676187) (lf 50029859676187)) (lf 35737953542169) (lf 136903761928345) (lf 3359031)) (node (lf 53328528793625) (lf 7084401006900703232156) (lf 15101296856) (lf 3211631))) (node (node (node (lf 86321394720907) (lf 128653330300956) (lf 86321394720907) (lf 86321394720907)) (lf 8633859947400709554314) (lf 6241787981) (lf 1666395641519816786)) (node (node (lf 30238650327059) (lf 133052584837166) (lf 30238650327059) (lf 30238650327059)) (lf 102816619602099) (lf 14295916693) (lf 3293443)) (node (node (lf 102814874558603) (lf 126458199326806) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184537) (lf 990912328639266970) (lf 3440961)) (node (lf 352291) (lf 614467) (lf 1941733) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375485) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466531) (lf 1728707) (lf 7047274535)) (node (node (lf 112711552966797) (lf 10603487262) (lf 112711552966797) (lf 112711552966797)) (lf 7315234859) (lf 14832738507) (lf 16443662515)) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (lf 133603213598867) (lf 14832803989) (lf 3514795)) (node (node (lf 102815008776331) (lf 138552827412566) (lf 102815008776331) (lf 102815008776331)) (lf 33539064487963) (lf 68725987057755) (lf 3195205))) (node (node (node (lf 319495) (lf 117657408552976) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 14430052551) (lf 108807456308923179341512744)) (node (node (lf 114358941221000) (lf 136350046027806) (lf 114358941221000) (lf 114358941221000)) (lf 26941189349415) (lf 53331750395921) (lf 139104664330421)) (node (node (lf 6715326495144419672198) (lf 117660227125306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685058227) (lf 972895731106496662) (lf 3522845)) (node (node (lf 86322065875085) (lf 138553498501216) (lf 86322065875085) (lf 86322065875085)) (lf 35738222026781) (lf 139103053766861) (lf 3408215))) (node (node (node (lf 110510650499207) (lf 105563317338136) (lf 110510650499207) (lf 110510650499207)) (lf 3825606697) (lf 7047159881) (lf 1941613)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 63228026216531) (lf 2039929)) (node (node (lf 101715094446217) (lf 126456722931776) (lf 101715094446217) (lf 101715094446217)) (lf 100617327796375) (lf 123709622509769) (lf 3326247)) (node (node (lf 10671571094) (lf 138553901154406) (lf 10671571094) (lf 10671571094)) (lf 139100906021045) (lf 1843297) (lf 3490145))) (node (node (node (lf 5033385995) (lf 100066027552796) (lf 5033385995) (lf 5033385995)) (lf 58827831894059) (lf 129207314784459) (lf 843823)) (node (node (lf 117108525670547) (lf 105564793733166) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 1744981) (lf 139104127525053)) (node (node (lf 50029859659787) (lf 15705071722) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719541) (lf 1558296054712647706) (lf 3211577)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 106993846205060452603936802) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 11953940565911115726914) (lf 6912794663)) (node (node (lf 2080514055) (lf 102265185058846) (lf 2080514055) (lf 2080514055)) (lf 7315234829) (lf 15906513101) (lf 2007157)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 8929061900174174208146) (lf 48934106587159) (lf 3522833)) (node (node (lf 120409073868939) (lf 126458467762266) (lf 120409073868939) (lf 120409073868939)) (lf 1414162721943142426) (lf 68725718605853) (lf 3342661))) (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 127007083520135) (lf 7315742763)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 12396716465226405969936) (lf 9298262528114529304756)) (node (node (lf 7896026205551489900678) (lf 126456320278586) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416622741) (lf 53332287348809) (lf 3490079)) (node (node (lf 121506572230797) (lf 15705350250) (lf 121506572230797) (lf 121506572230797)) (lf 33539064438813) (lf 123709890928797) (lf 3293529))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 13490512009) (lf 68726792233005)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 120410953392339) (lf 1693419988130136120)) (node (node (lf 972861642219094152) (lf 136352327729216) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279136309) (lf 136903762043033) (lf 3309867)) (node (node (lf 10671571094) (lf 138554169589866) (lf 10671571094) (lf 10671571094)) (lf 106115557138589) (lf 1585320401323098144) (lf 3228003))) (node (node (node (lf 13624254603) (lf 13087506460) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 129207314768011) (lf 7584194609)) (node (node (lf 954862087519248530) (lf 119858445107246) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610018867) (lf 6241853525) (lf 139104060407996)) (node (node (lf 85231410240267290920763402) (lf 16241942642) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136902151184567) (lf 121510733439131) (lf 3391803)) (node (lf 53330676293661) (lf 106115490054320) (lf 8929278099347788546210) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 1745097) (lf 127008828350631)) (node (node (lf 1215997189231296518) (lf 117658348077086) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 15906218155) (lf 15906480269) (lf 68727597867093)) (node (node (lf 100615582834823) (lf 128655075131446) (lf 100615582834823) (lf 100615582834823)) (lf 7852171315) (lf 1540278906820018198) (lf 3326229)) (node (node (lf 8043618172539944263818) (lf 136354072559706) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 102816351084699) (lf 105180088500219139439820828) (lf 3162443))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 8486466154191170060422) (lf 130307900334251)) (node (node (lf 5570207763) (lf 12885426211) (lf 5570207763) (lf 5570207763)) (lf 96768768688294) (lf 14027399313) (lf 2039991)) (node (node (lf 48932092911641) (lf 136351925076026) (lf 48932092911641) (lf 48932092911641)) (lf 16443154581) (lf 48934106505241) (lf 3195173)) (node (node (lf 121508719730837) (lf 16242221170) (lf 121508719730837) (lf 121508719730837)) (lf 35738221912093) (lf 139103053717661) (lf 3490139))) (node (node (node (lf 900812294652502150) (lf 10201464856) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879653513) (lf 15638143177) (lf 1135037413930598604)) (node (node (lf 14161436819) (lf 1335408) (lf 14161436819) (lf 14161436819)) (lf 91882494582086001678942224) (lf 133604958691475) (lf 1121530463204868280)) (node (node (lf 972878684850651272) (lf 14630469699) (lf 972878684850651272) (lf 972878684850651272)) (lf 31339772715033) (lf 136904298930377) (lf 3277107)) (node (node (lf 53328528793629) (lf 136355683172466) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472861) (lf 123709890961617) (lf 3244397))) (node (node (node (lf 909820593553113227) (lf 10469810204) (lf 909820593553113227) (lf 909820593553113227)) (lf 129204361715851) (lf 6241755211) (lf 62129722695729)) (node (node (lf 30238650343447) (lf 126455514972206) (lf 30238650343447) (lf 30238650343447)) (lf 63225610002451) (lf 14564368595) (lf 3227907)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 990912328639266970) (lf 3350935)) (node (lf 53330676293649) (lf 12953518256) (lf 958565) (lf 3375481)))) (node (node (node (node (lf 73735) (lf 100065222246416) (lf 73735) (lf 73735)) (lf 1026919682631073954) (lf 1876181) (lf 66528037642343)) (node (node (lf 97316510998665) (lf 126454441230366) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 1704134) (lf 139104933028083)) (node (node (lf 100615985488007) (lf 138550679928886) (lf 100615985488007) (lf 100615985488007)) (lf 4094074901) (lf 14430134471) (lf 3522841)) (node (node (lf 33537319477275) (lf 128657893703776) (lf 33537319477275) (lf 33537319477275)) (lf 102816283967642) (lf 139103322218715) (lf 3211601))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 7047028807) (lf 129758144512170)) (node (node (lf 3422773267) (lf 14362001443) (lf 3422773267) (lf 3422773267)) (lf 11745444006) (lf 1008921229187940496) (lf 1892567)) (node (node (lf 101715094462613) (lf 119859653066816) (lf 101715094462613) (lf 101715094462613)) (lf 1396146674501828646) (lf 66526963769369) (lf 3326245)) (node (node (lf 990895282651873420) (lf 128658296356966) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557187757) (lf 9298167940976811344028) (lf 3318163))) (node (node (node (lf 221195) (lf 86871887822876) (lf 221195) (lf 221195)) (lf 15637749897) (lf 1663051) (lf 925799)) (node (node (lf 10182981059645553156114) (lf 16644333688) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97318524493969) (lf 8043744303020015894674) (lf 1711436585663037500)) (node (node (lf 50031738724379) (lf 1876163) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023605) (lf 9150593986187843240136) (lf 3408183)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 15101296848) (lf 3244399))) (node (node (node (lf 95117487743115) (lf 10469900316) (lf 95117487743115) (lf 95117487743115)) (lf 8633913990596238000266) (lf 5436448781) (lf 1666395641519816754)) (node (node (lf 47830836371475) (lf 136351119769646) (lf 47830836371475) (lf 47830836371475)) (lf 102816485367955) (lf 14832836821) (lf 3326211)) (node (node (lf 120407060603019) (lf 128657222615126) (lf 120407060603019) (lf 120407060603019)) (lf 9150449853405433594024) (lf 120410617757850) (lf 3506497)) (node (lf 417827) (lf 680003) (lf 2007269) (lf 3506553))))) (node (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (lf 1859747) (lf 1859779) (lf 57731273252903)) (node (node (lf 918828891648401546) (lf 10940039198) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 15906480331) (lf 134706483585203)) (node (node (lf 47832446984199) (lf 13087719478) (lf 47832446984199) (lf 47832446984199)) (lf 6863008549520194945170) (lf 16443416725) (lf 3547567)) (node (node (lf 120407194820747) (lf 123159932829786) (lf 120407194820747) (lf 120407194820747)) (lf 1414163272303001642) (lf 53332555816989) (lf 3227973))) (node (node (node (lf 581639) (lf 119856431841296) (lf 581639) (lf 581639)) (lf 30239724199943) (lf 15503794375) (lf 1117020815994978472)) (node (node (lf 114361021636748) (lf 138549069316126) (lf 114361021636748) (lf 114361021636748)) (lf 3288719399) (lf 62128917192777) (lf 9298276040563618513108)) (node (node (lf 7895918115861830975622) (lf 119859250413626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170901) (lf 1777753) (lf 3359007)) (node (node (lf 103914386186389) (lf 15435874405) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311931) (lf 121510733389981) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 7046766601) (lf 7047028745) (lf 68727060930667)) (node (node (lf 12013707411) (lf 1876003) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 50033618214931) (lf 66528305946681)) (node (node (lf 119309428007061) (lf 128655746220096) (lf 119309428007061) (lf 119309428007061)) (lf 828762948696850582) (lf 136904298930391) (lf 3375401)) (node (node (lf 10671571094) (lf 15704391786) (lf 10671571094) (lf 10671571094)) (lf 103916399599773) (lf 53332555800657) (lf 3514795))) (node (node (node (lf 5033517067) (lf 102265050841116) (lf 5033517067) (lf 5033517067)) (lf 90068884478223274941366282) (lf 15772377291) (lf 1648379043383132206)) (node (node (lf 99516339658901) (lf 11677491246) (lf 99516339658901) (lf 99516339658901)) (lf 864788446778294416) (lf 5973385299) (lf 139104597410012)) (node (node (lf 50031738740763) (lf 917571) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974297) (lf 1558296054712582170) (lf 3277113)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 133606435250403) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 1646787) (lf 15638257863)) (node (node (lf 3154370577) (lf 105563719991326) (lf 3154370577) (lf 3154370577)) (lf 11879686315) (lf 14027432077) (lf 68727597867123)) (node (node (lf 87421443301511) (lf 12214640694) (lf 87421443301511) (lf 87421443301511)) (lf 8929061901273685835922) (lf 1540279456911474758) (lf 3178773)) (node (node (lf 6862900449933387776138) (lf 128657491050586) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916399648939) (lf 68725987057749) (lf 3162439))) (node (node (node (lf 10134560903) (lf 128652524994576) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 15503909063) (lf 7181459531)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 385067) (lf 15101206733) (lf 2040051)) (node (node (lf 7896026205551422750854) (lf 128655343566906) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443187381) (lf 66526963769431) (lf 3522847)) (node (node (lf 121508719730843) (lf 917605) (lf 121508719730843) (lf 121508719730843)) (lf 68723570860077) (lf 139103322218701) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 15369175064) (lf 110512261177481) (lf 110512261177481)) (lf 11342766217) (lf 14564335817) (lf 110016382146554406048989228)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 118211795902611) (lf 1693419987324829752)) (node (node (lf 972878684850667668) (lf 138551351017536) (lf 972878684850667668) (lf 972878684850667668)) (lf 35737953558569) (lf 136904298930389) (lf 3326251)) (node (node (lf 18144022470681) (lf 16241279088) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472885) (lf 1585320401323032608) (lf 3309923))) (node (node (node (lf 11476885643) (lf 117658213859356) (lf 11476885643) (lf 11476885643)) (lf 129205167038635) (lf 8634058123378647646346) (lf 7584161873)) (node (node (lf 954862087519273109) (lf 123156980039726) (lf 954862087519273109) (lf 954862087519273109)) (lf 63225878454323) (lf 5973385237) (lf 3162371)) (node (node (lf 87421711769747) (lf 16644595832) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 121510733373595) (lf 3440955)) (node (lf 35736342700049) (lf 106115490054320) (lf 827491) (lf 3309941)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (lf 1482925) (lf 1876169) (lf 15503777959)) (node (node (lf 1187857) (lf 119857371365406) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 13960298694) (lf 68727597867061)) (node (node (lf 118207768879239) (lf 12214730806) (lf 118207768879239) (lf 118207768879239)) (lf 4094107701) (lf 14564384979) (lf 3375385)) (node (node (lf 8043618171440365453450) (lf 138553095848026) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103366643826858) (lf 105181121531399715324264476) (lf 3244363))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 127005338427527) (lf 1646665) (lf 130307900137643)) (node (node (lf 1812127763) (lf 12886237248) (lf 1812127763) (lf 1812127763)) (lf 96768768688294) (lf 15101206673) (lf 1990887)) (node (node (lf 84628054252200188107210772) (lf 138550948364346) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3227941)) (node (node (lf 846763051944411276) (lf 16643981413) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723839311917) (lf 139103053652125) (lf 3539291))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 14564270217) (lf 1067481769849749676)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783085) (lf 133605361377491) (lf 2072701)) (node (node (lf 1269787) (lf 14631329882) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 123709622395033) (lf 3309875)) (node (node (lf 18144022437905) (lf 138554706460786) (lf 18144022437905) (lf 18144022437905)) (lf 139100905971869) (lf 123709823844560) (lf 3309933))) (node (node (node (lf 15944059559947) (lf 15369207836) (lf 15944059559947) (lf 15944059559947)) (lf 129205167022219) (lf 7315497035) (lf 1990771)) (node (node (lf 47830836387863) (lf 128654538260526) (lf 47830836387863) (lf 47830836387863)) (lf 92484965266054652776169490) (lf 14832804051) (lf 3260675)) (node (node (lf 102814874558611) (lf 14362124374) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 120960977617050) (lf 3375425)) (node (lf 87046201075363972919787536) (lf 1597507) (lf 1876195) (lf 3408249)))) (node (node (node (node (lf 2617319431) (lf 102264245534736) (lf 2617319431) (lf 2617319431)) (lf 1368103) (lf 1026937276964864194) (lf 66527500754985)) (node (node (lf 114910844559501) (lf 128653464518686) (lf 114910844559501) (lf 114910844559501)) (lf 15906349229) (lf 1654982) (lf 139104664576213)) (node (node (lf 118208171532423) (lf 105565599039546) (lf 118208171532423) (lf 118208171532423)) (lf 7852236853) (lf 118211661586583) (lf 3244315)) (node (node (lf 51129505521691) (lf 15033303136) (lf 51129505521691) (lf 51129505521691)) (lf 1548349) (lf 123709890977949) (lf 3162451))) (node (node (node (lf 22541129293831) (lf 95667712540696) (lf 22541129293831) (lf 22541129293831)) (lf 3288670247) (lf 5973352521) (lf 1062978719843958954)) (node (node (lf 5570256915) (lf 14362632278) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 1728595) (lf 1892535)) (node (node (lf 101715094462601) (lf 123158187999296) (lf 101715094462601) (lf 101715094462601)) (lf 1396146674501828630) (lf 103972048106303450790821912) (lf 3162407)) (node (node (lf 990895282651824268) (lf 15435956326) (lf 990895282651824268) (lf 990895282651824268)) (lf 106115557187741) (lf 9298167940976811278492) (lf 3375457))) (node (node (node (lf 352267) (lf 10469269532) (lf 352267) (lf 352267)) (lf 1400875) (lf 12175328511995280900106) (lf 925743)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783057) (lf 8929188018558074372242) (lf 1711436585662906428)) (node (node (lf 32437673615379) (lf 15435874371) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023593) (lf 9150562459341049888920) (lf 3424567)) (node (lf 53328528793617) (lf 9298010295745849426076) (lf 15101264080) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 133051376877596) (lf 95118293082253) (lf 95118293082253)) (lf 3288703019) (lf 7315628109) (lf 1666395641519685682)) (node (node (lf 47832446984211) (lf 138550143057966) (lf 47832446984211) (lf 47832446984211)) (lf 133603213615283) (lf 16443449557) (lf 3350935)) (node (node (lf 120409073885339) (lf 14362214486) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433594008) (lf 1810525) (lf 3522881)) (node (lf 811043) (lf 811075) (lf 1892455) (lf 3539321))))) (node (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 368681) (lf 630857) (lf 6913024071)) (node (node (lf 918828892453707914) (lf 95668115193886) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 13758980237) (lf 16309313715)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 8929061901273753084066) (lf 9003002018649834406036) (lf 3383707)) (node (node (lf 120409073901723) (lf 14630559834) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272303001626) (lf 68725718605901) (lf 3260741))) (node (node (node (lf 2617434119) (lf 123154966773776) (lf 2617434119) (lf 2617434119)) (lf 88859811084653856798556166) (lf 13490512007) (lf 1925227)) (node (node (lf 114361021636744) (lf 11677319203) (lf 114361021636744) (lf 114361021636744)) (lf 3288719399) (lf 53331750363153) (lf 9298276040563618513076)) (node (node (lf 7896026205551489900690) (lf 123157785346106) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 16443154611) (lf 53332287348821) (lf 3408159)) (node (node (lf 121506572230805) (lf 15436914790) (lf 121506572230805) (lf 121506572230805)) (lf 33539064504349) (lf 139103053766813) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 117657945423896) (lf 110511187370119) (lf 110511187370119)) (lf 89464347826477860678582280) (lf 14027399367) (lf 68727060930637)) (node (node (lf 14161191059) (lf 1876131) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 1693419988130267224)) (node (node (lf 119309428007049) (lf 12885819456) (lf 119309428007049) (lf 119309428007049)) (lf 1515577) (lf 123709622509721) (lf 3424553)) (node (node (lf 1302682) (lf 133056611369066) (lf 1302682) (lf 1302682)) (lf 139100906021037) (lf 53332555800609) (lf 3539297))) (node (node (node (lf 10403029131) (lf 105563585773596) (lf 10403029131) (lf 10403029131)) (lf 102816082665643) (lf 14698504331) (lf 7584194665)) (node (node (lf 117108525703317) (lf 13087653934) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 6241820755) (lf 139104597409980)) (node (node (lf 50031738707987) (lf 1597552) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 1558295504352788506) (lf 3326265)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 8634112179769926238370) (lf 3539315)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 1745091) (lf 15504007367)) (node (node (lf 3154370571) (lf 10603749406) (lf 3154370571) (lf 3154370571)) (lf 12684992683) (lf 15906611405) (lf 66528306159701)) (node (node (lf 100615985504407) (lf 15369420854) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 1540279456911474710) (lf 3227925)) (node (node (lf 8043492070650799079562) (lf 14630649946) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 103916399648923) (lf 68725987057741) (lf 3211591))) (node (node (node (lf 11208302727) (lf 9664593936) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 14430036103) (lf 7181459499)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 385063) (lf 14027432081) (lf 2040039)) (node (node (lf 1253401) (lf 12483166266) (lf 1253401) (lf 1253401)) (lf 12685058197) (lf 53332287348761) (lf 3293473)) (node (node (lf 103914386137229) (lf 1876080) (lf 103914386137229) (lf 103914386137229)) (lf 68723570860061) (lf 123709890863261) (lf 3391835))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 15637749927) (lf 15638077641) (lf 139104127639757)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 133605361361107) (lf 16712114361)) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 123709622493337) (lf 3211569)) (node (node (lf 18144022470673) (lf 16643981424) (lf 18144022470673) (lf 18144022470673)) (lf 106115557073053) (lf 1585320401054597152) (lf 3342691))) (node (node (node (lf 13624369291) (lf 119857237147676) (lf 13624369291) (lf 13624369291)) (lf 102816082649227) (lf 1679437) (lf 7584161841)) (node (node (lf 1237015) (lf 11677769774) (lf 1237015) (lf 1237015)) (lf 32439284424723) (lf 6241820693) (lf 3187075)) (node (node (lf 87421711769739) (lf 16913031292) (lf 87421711769739) (lf 87421711769739)) (lf 106115288703129) (lf 120410684874907) (lf 3506491)) (node (lf 53328528744465) (lf 12953551032) (lf 860261) (lf 3342709)))) (node (node (node (node (lf 873787397950750854) (lf 10939924496) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876141) (lf 1745101) (lf 1044962122311188646)) (node (node (lf 3288473613) (lf 123155906297886) (lf 3288473613) (lf 3288473613)) (lf 11879686285) (lf 13960298694) (lf 112434676543674628493180980)) (node (node (lf 100615985488019) (lf 133053121708086) (lf 100615985488019) (lf 100615985488019)) (lf 3825639445) (lf 14564384967) (lf 3424537)) (node (node (lf 8043618172539877081226) (lf 15369764960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 103366643826842) (lf 123709890978005) (lf 3260747))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 5436416071) (lf 129207851638955)) (node (node (lf 3422740499) (lf 1335363) (lf 3422740499) (lf 3422740499)) (lf 11812593834) (lf 123709085556881) (lf 1990871)) (node (node (lf 84628054252200188107210760) (lf 13087801408) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 66526963769429) (lf 3260709)) (node (node (lf 990878240020267148) (lf 16644874360) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723839311901) (lf 9298167940976811344076) (lf 3244381))) (node (node (node (lf 106507) (lf 136349643374616) (lf 106507) (lf 106507)) (lf 12416524425) (lf 15638012041) (lf 1135037413527748780)) (node (node (lf 1220629) (lf 16241680498) (lf 1220629) (lf 1220629)) (lf 97318524526737) (lf 120410953375891) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136281) (lf 136904298930329) (lf 3326259)) (node (node (lf 35736342749209) (lf 138555109113976) (lf 35736342749209) (lf 35736342749209)) (lf 139100905906333) (lf 123709823844560) (lf 3342701))) (node (node (node (lf 42333143965709) (lf 126454307012636) (lf 42333143965709) (lf 42333143965709)) (lf 6862972516324592599178) (lf 5167996941) (lf 64329148424243)) (node (node (lf 47832447000599) (lf 11677859886) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 16443416787) (lf 3285391)) (node (node (lf 120407060603027) (lf 15369683030) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 120960977551514) (lf 3408193)) (node (lf 319523) (lf 581699) (lf 1908965) (lf 3424633)))) (node (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 1630279) (lf 66528037642313)) (node (node (lf 114910844559497) (lf 10604118046) (lf 114910844559497) (lf 114910844559497)) (lf 15906218125) (lf 1712209) (lf 139104664576181)) (node (node (lf 118209782210711) (lf 12482797626) (lf 118209782210711) (lf 118209782210711)) (lf 7852171285) (lf 14430134423) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 133055940280416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 139103053766869) (lf 3277139))) (node (node (node (lf 40133315338247) (lf 100065759117336) (lf 40133315338247) (lf 40133315338247)) (lf 3825541159) (lf 7047094345) (lf 129758144315562)) (node (node (lf 5570453523) (lf 14630469667) (lf 5570453523) (lf 5570453523)) (lf 35737416622125) (lf 63227757764691) (lf 1761463)) (node (node (lf 119307280507017) (lf 12885729344) (lf 119307280507017) (lf 119307280507017)) (lf 1396146674501730326) (lf 123709622509781) (lf 3211559)) (node (node (lf 1302559) (lf 133056342933606) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 9298154428528259072156) (lf 3408225))) (node (node (node (lf 614411) (lf 10940022812) (lf 614411) (lf 614411)) (lf 32438747504683) (lf 14698520779) (lf 876647)) (node (node (lf 117108257235091) (lf 100067235512366) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 8929206032956583854226) (lf 1711436585126035516)) (node (node (lf 50029859659795) (lf 15436636262) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023577) (lf 1794139) (lf 3506487)) (node (lf 53330676293663) (lf 1581121) (lf 123709823844560) (lf 3359091))) (node (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 7315496973) (lf 1666395090623021106)) (node (node (lf 30238650327047) (lf 102266795671606) (lf 30238650327047) (lf 30238650327047)) (lf 102816619585683) (lf 14564368533) (lf 3416479)) (node (node (lf 102815008776339) (lf 133055269191766) (lf 102815008776339) (lf 102815008776339)) (lf 9150418326558640242840) (lf 53332555817045) (lf 3547567)) (node (lf 1368227) (lf 1630403) (lf 57731273482311) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb1e16382d111c5 0xb1c40c82c5103d 0x2766226841c858f 0x276e24e84470931) (w 0x27764de865d11e5 0x277432d866311ed 0x1c96407872493bb 0x27860e089df8eea)) (q (w 0x1dd24f1c53b109d 0x14ec42949e5901e 0x7024f3c9cf133a 0x12bc24c49e982ca) (w 0x1df6382877c93d7 0x278e4e089e31331 0x1de44f6c7f90fed 0x27c60b2892693df))) (q (q (w 0x1f024f9c5490839 0x1fde3fb89f58ff2 0x173a4fbc6cb0b9e 0x186c36349f983be) (w 0x262c0b2892a93f7 0x27fe39287bc93fb 0x1da2500c80f0f79 0xe243de8769901e)) (q (w 0x26f4254882a9407 0x227c2548814940b 0x1e243dd8738940f 0x15c2504c40b0412) (w 0x107c24e4a0b88ca 0x283e217849c941b 0x126c508c48113b1 0x2856240849a9427)))) (q (q (q (w 0x285e25784b30839 0xaea396c7050e59 0x127c24d4a1984e2 0x263c2c2887a9437) (w 0xf9c33885ce943b 0x288608189e8943f 0x71a511c3a310f5 0x289e0e48a258192)) (q (w 0x28a644382711115 0x173a515c10d0391 0x26f2516c4a903de 0x28c632c8a2f8cbe) (w 0x1272509ca130939 0x76c4134a3388ce 0xc0c00b4a3583be 0x12d424d43038406))) (q (q (w 0x1d463ff8750946f 0xf8251cc3510675 0xc841824a3b874a 0xa3c14986e6947b) (w 0x29063b48774947f 0xe941f18a43870a 0x119443c4a4583be 0x1fc43874a4790de)) (q (w 0x176c2798a108e1f 0x29262bb85750bb2 0x102c3db87f10f09 0x25341de89349497) (w 0x293e1b7821a949b 0x2472528c5550bb9 0x293652683d30792 0x294e40288070f7d))))) (q (q (q (q (w 0x72252ac3c9072d 0x22f400b4a578222 0xd1c0a94a5992a2 0x2976383880294b7) (w 0x1f0a52fc36d0291 0x298e3bd8a618f8a 0x155c3694a658b9a 0x17dc2fd89b706f2)) (q (w 0x1c06380875c8da7 0x1dda3aec9ff0b99 0x1eb2533c805100e 0x29a63de87ad901e) (w 0x1daa535c7030edd 0x29be3938a6d900e 0x5a535ca6b0f65 0x200a460c9551182))) (q (q (w 0x169c4d14a718f5a 0x29d653283e494e7 0x25be46e896f002d 0x22d649b88b5002d) (w 0x230e4618957002d 0x22c649088b1002d 0x82438887dd0e6d 0xa541ee4a7781b2)) (q (w 0x107253cc3ef07e6 0x16b42d48a7b8962 0x29fe2ec85dd14fb 0x176a53dc59914f5) (w 0x10742d68a81895a 0x2a0e53f85550a9e 0x2a162d685a90839 0x1bac543c29907e1)))) (q (q (q (w 0xdd45274a8987a2 0x27ce2a089f2949f 0x2a0a545ca6307c9 0x642546c9551312) (w 0x10720c8c193001a 0x540c64193895a 0x231c00b4a8f8022 0x10042018570918f)) (q (w 0x2a4e40787589523 0x1dd254ac9ef0d95 0x2a6619f8a979526 0xcfc54dc7030ebd) (w 0x17ec3724a9d8e56 0x1fe43d24a9f8bf2 0x1444551c7291543 0x2a9e40787a0954b))) (q (q (w 0x1c043944aa98fe6 0x241445680169557 0xda40878148915b 0x2abe13482b6955b) (w 0xf44558c2d507e1 0x241c1a889809567 0x168c20e4ab59272 0x241c2968918956f)) (q (w 0x2a9c3de4ab99216 0x201640388049577 0x1e82381c7030e55 0xd444d0472b93ca) (w 0x1cca3d0c90b127a 0x1d8e10487631002 0x23a41dc82d90435 0xa544918977117a)))))) (q (q (q (q (q (w 0x2af60c181c693cb 0x2afe4878a831235 0x23745274ac1920a 0x2b0e1dd83bf1372) (w 0x1cdc17b86f70ea5 0x25dc45e821a8def 0x1d4e3c0840a8e6f 0x22f610082030729)) (q (w 0x2b162fc85fb0dcd 0x86a45ec8bd149e 0x22f446ec9b911ba 0x2742527c36f06ea) (w 0x1bf439d4ac78cba 0x41c0e246fd8412 0xe5a564c17f0e77 0x1b41ca4acb877e))) (q (q (w 0x2b3e0c181ca959b 0x1d6a568c2710c7d 0x2b561c38ad394da 0x179431d4ad78682) (w 0x2b6e0c081c495b3 0x1eba56ec2330571 0x2b863d18adf900e 0x108c24d4ae38ac6)) (q (w 0x2b9e261856295cb 0x12b424c84830bb5 0x140c0d980ea95d3 0xffc2194aeb865e) (w 0x1004241841c8867 0x259a576c5db092a 0x2bb2577c95f0cb6 0x3045754aed895a)))) (q (q (q (w 0x54c0a885d915e3 0x30c0d280ea95e7 0x2bcc0e284ff065e 0xda41f7810f155a) (w 0x227c32c889c955b 0x2bd611982ba95e7 0x26fc57bc4c31315 0xe941d1888095f3)) (q (w 0x24ac1d1887695f7 0x21f41d1893095fb 0x21841db88fc95ff 0x22a447380169603) (w 0x140c0d380ea9153 0x196c4e240c38186 0x55c43b4b038cbe 0xe52582c92b1136))) (q (q (w 0x23da583c3b905f2 0x23d2584c9c50cc2 0x2c26584865d0cb2 0x2c2e474852d11f5) (w 0x2c3647686611335 0x21c44d1858b1309 0xa3c14e863e961f 0x17e424586569623)) (q (w 0x104c20b84ba9627 0xdfc12883f0962b 0xdf619686cf06fa 0xdfa367c4310935) (w 0xe1258bc20f042a 0xaf415c476b8ed6 0x1f8e3fc87e29633 0x203c3ef4b1b8eda))))) (q (q (q (q (w 0x71258ec775101f 0x132c2914b1f8222 0x83c10a837a8997 0xffc20185229643) (w 0x2c9653383e29647 0x201c3ad4b278dba 0xe52595c7e11653 0x29743ef4b2d85ce)) (q (w 0x2cbe0b681c494bb 0xf7212cc25908b1 0x1adc4e644598652 0x1adc4df4b3192fa) (w 0x1ad44bf4b338d76 0xe5a599cb3312f2 0x1fd259ac3210652 0x116c5064b37900a))) (q (q (w 0x2cee52083869673 0x1cc459ec7ff0dd9 0x1b2a59fc2090006 0x14ec365468f8d1e) (w 0x2d0e34688a29683 0x1fca3f0c8070fc1 0x1abc4c04b45901e 0x2ccc4c189790d1a)) (q (w 0x1c1c3ef867a968f 0x2d2627f80ea8fbf 0x26025a5c45500a1 0x25e25a6c9c10d76) (w 0x2d365a686af0d62 0x25fa5a1cb431149 0x26025a7c6ad0d62 0x2d3e5a789d30d6e)))) (q (q (q (w 0x1bb637786ed0005 0x71a377c4470865 0x14ec2e84b5182e6 0x1c1c3ac833c8ba3) (w 0x2d4e01a849a8e0f 0x230a5aac68d0cf9 0x1bbc24c4b578302 0xa3413d46ef893a)) (q (w 0xaea5acc2bb0572 0x2d645adc1ff0402 0xd3c1a8885696b3 0x2d7e520838896bb) (w 0x2d8646f835111c5 0x1b72382c7050ee1 0xd5c5a047718d1a 0x2d8e08c81ca9683))) (q (q (w 0x72a5b2c465141d 0x183c24e4b67822e 0x8142fa85e88c1f 0x2dae3b4880296d3) (w 0x12725b6c5910db1 0x1bc3204b6f88d2 0x119424e4b7180da 0x87412e82ba96e7)) (q (w 0x2dde13882b696eb 0x2de6345839d0dd1 0x72a5bdcad30675 0xd444464b7d819a) (w 0x1acc358890696ff 0x24dc1a8896c9703 0x2e16178867e9707 0x17a25c3c06d038d))))))) (q (q (q (q (q (q (w 0x12ea5c4c6b90d7a 0x2e2e24e84990846 0x15c455bc59f156d 0x2a5e54b833c971b) (w 0x42c2914b8f87c6 0x15d25c8c01513e6 0x108c55b4b938312 0x2e5624e857107fe)) (q (w 0x2e5e37583310dc9 0x2e661498299056d 0xa3c5cdc295056d 0x2e665cc86eb173b) (w 0x8e25cfc249056d 0xadc15d82490066 0x2e8e03682ba9743 0xbc41c34ba596b2))) (q (q (w 0x2ea627b84dc974f 0xae25d5c2e10141 0x14043754bad85b6 0x1004201857a975f) (w 0x1e763ff879c9763 0x29ea3c9c7ff0f25 0x17642ee8a7b8b2e 0x2ed630c86169767)) (q (w 0x20ba5dbc3bf0dd1 0xa8416288f70586 0x2ee61ab894a8587 0x12725ddc4250935) (w 0x166420e4bbd885a 0x2f065c382b6977f 0x1daa5e1c4fb0839 0x1bfe3ad825d0dfe)))) (q (q (q (w 0xb923b5c06d056d 0x13f420e4bc5842a 0x14fc2a1841c978f 0x2f2e14a83d89793) (w 0x10725e6c5530839 0x2ca43d74bcf8892 0x2f462cb8bbe9653 0x12625e9c5350d95)) (q (w 0x9cc15d4bd580de 0x2f66224849a97af 0x2a1a0c9c4b10325 0x5a543cb13053a) (w 0xfc241dc8451076 0xb8c5edc3f30652 0x1e025eec211042a 0x1e062058003167a))) (q (q (w 0x28f4182832307dd 0xba41778b3e947b 0xfbc128837e967b 0x6140e34bdf87e2) (w 0x177424485d897c3 0x104420b855d17c7 0x2f9e06481c897cb 0x2fa61f9829507dd)) (q (w 0x2fae2ed844d0bb1 0x21b25f6c4fd0dc9 0x179a5f7c97102b6 0x13420e45e78bea) (w 0x2a2c2e5404d8426 0x16ec20b85bc9517 0x16f625485ce8b77 0x12525f8c06f0939))))) (q (q (q (q (w 0x166c3744bf388ca 0x237c046881a97eb 0x2fe637488fc97ef 0xada37bc6f70411) (w 0x27fc2e54bfb85ba 0x15ec241857497fb 0x300607a81c097ff 0x1c9a601c61316d1)) (q (w 0x1aec2f44c05900e 0x2ca419e45e98d6e 0x2ca626182f10ac6 0xf8a603ca6f0711) (w 0x1a143544c09876e 0x2a541f14685864e 0x302e0c38396952b 0x3036018844b00a5))) (q (q (w 0x303e2888abb0b9d 0x27a43d7cc050f5d 0x1072602c1650aca 0x2f32608c5550a9e) (w 0xcc41ca4bcd8a9a 0x27fc2e74c13864e 0x305e0ab81c0982b 0x306640881cf106d)) (q (w 0xaea60dc5830ac9 0x29a42e54b9f973e 0x19bc3644c1d8ac6 0x308612b8050983f) (w 0x117437d87730f31 0x193c31c4c238006 0x71a613c461184b 0x11a43204c2982e2)))) (q (q (q (w 0x2a6e54d87a69857 0x2aac19e4c2d867a 0x172a617c1c11557 0x7023d2c7a513ea) (w 0x2a940e049f5982a 0xfca60ac103154b 0xf4c1f74c3185c2 0x30d61e488609867)) (q (w 0x2fe42c1858511fa 0xfba5fcc57d0b06 0x3a40a74c37877a 0x1e2e3c5840a81d3) (w 0x1b7a3acca010eb1 0x1f143d34a0194ce 0x30e60e388868f4f 0x12523b0c77f0ec1))) (q (q (w 0xe1a61dc41f093e 0x202c36f4c3d875e 0xd023e1c7c30f8a 0x40c0e04c3f8ec2) (w 0x123c24585d49883 0x1e243dd87ec9887 0x143a622c40b0d2e 0x31263e08c479542)) (q (w 0x12623c2c7850815 0x1ad44ee4c4b88d2 0x97422d863e989b 0x31462308498989f) (w 0x315620e8c538326 0x315e23185990ae1 0x159262cc41f092d 0x1e242054c5b82ca)))))) (q (q (q (q (q (w 0x31763fb86c68f13 0x5940ac8c3511c1 0x317e1f288e2986b 0x15ea3d9c7c50f65) (w 0x40c19e4c618316 0x319608781c898c7 0x1b34633c9ef07c5 0x31ae08188de98d3)) (q (w 0x1772636c39d07d9 0x282a637c5db09f6 0xef41cb4c718b2e 0x31d65b586dc98e7) (w 0x2da263bc1cd1801 0xffc6014b69880a 0x179e10285e69807 0x8da185c2030615))) (q (q (w 0x17ec352423783fe 0x136e20184da8d4b 0x1aaa354c5fb0d51 0x8142f546ab8bf6) (w 0xc2610183088bd7 0x9da26fc40309bd 0x80413d42778402 0x9e6100827884f7)) (q (w 0x138226ec40309b9 0x7fc11c44e18806 0xc36101830c8473 0xc1a353c5fb0d4d) (w 0x80c18243078406 0x11b6200846c860b 0x284232ac5f90ca9 0x17dc3124a118802)))) (q (q (q (w 0x18962fc86568bef 0x2ea2329c5f90ca5 0x8145c446578806 0x1a162fd86849713) (w 0x9922f4c2050bd1 0x17bc311426583f2 0x1a5e2f986968c47 0x1a6222ec3f908b9)) (q (w 0x7ec17b46998be6 0xbd60fd82f485ef 0x1322326c5f10c99 0xfec26344c987f6) (w 0x89e0fb8226898f 0x178a210c3f70841 0x2b0c52745e383fa 0x2b0e5ad8ba0949f))) (q (q (w 0x308a51ec2031479 0x10445764b5b87f2 0x2e860ea89e895db 0xa37cc6f90005) (w 0x1bc400146fb8df6 0x1bce37980028de3 0x822001c6f50005 0x1ccc10446f58e62)) (q (w 0x1cce39a82088e63 0x91a104c7390411 0x1d1412347358e8e 0x1ce63c1840a848f) (w 0x1992205c7870815 0x1f6433247458fb6 0x1c7e403871e8ccb 0x1cd238bc7f90e2d))))) (q (q (q (q (w 0x1f1438c47358ff2 0x1c863e287208e33 0x1c6a385c77f0e15 0x1dfc391471b8efe) (w 0x1d1e3ff87c88e47 0x1cf23bfc7ff0f19 0x2004378473d8ffe 0x1cc640087308de3)) (q (w 0x1f2a39cc8010e71 0x1fc437947838fe2 0x1cce3f887328de7 0x1e5a3c2c7f10f09) (w 0x1f7400147878fba 0x102e3ee840a8007 0x1eaa397c7bb0e5d 0x1eec37c478d8f76))) (q (q (w 0x1e263dd87888df3 0x1d0a389c7730e25 0x1dcc3a647438ee6 0x1d5e3b987568e9b) (w 0x1bea3b3c7730ecd 0x7fc00b46fb8ee6 0x836106801683ff 0x5a102c205002d)) (q (w 0x80c00b42018402 0x82e10580168407 0x5a3b9c8b7002d 0x232c00b4797910a) (w 0x1eee46b80168f57 0x5a3e2c8d3002d 0x236c00b47c990be 0x1f6646780168f97)))) (q (q (q (w 0x86a00bc817002d 0x3c10d40098012 0x4e009821a801f 0x178a10dc8b90435) (w 0x231a2f1c5ed07fa 0x10142f347db92b6 0x17ae2fa85ea8fbb 0x1a123f8c4051711)) (q (w 0x10142f4468589ee 0x81620282048bd3 0x86a1fac3f50ee5 0x122c32a421b92b6) (w 0x1e5e44887968ee7 0x1eea3d5c95f0f55 0x259c3e247bb92d6 0x1f2643587c88f8b))) (q (q (w 0x1f623e5c96d0f95 0x208400b47d992c6 0x1fe61df88bc802f 0x23d23ffc41915d9) (w 0x29b41c348018cbe 0x205e0ad8c3c900f 0x217e00780090405 0x63a442c3a307c5)) (q (w 0x9e245bc39700da 0x22e61cd8397051e 0x143a45ec6f90ea9 0x2aa428748c7985a) (w 0x117c24c48cb8d96 0x234e0aa81c6919f 0x3102403c8070e4d 0xa7432a48d782b2)))))))) (q (q (q (q (q (q (q (w 0xed61da86fc91b7 0xfc247ac16f038d 0x120c24c495b879e 0x16bc25b85da95db) (w 0x2ea608e81c89713 0x1b32611c2bd07c9 0x22a24f7c3e713de 0x30f600780130012)) (q (w 0x300263cc0070329 0x14d46234c7b82b2 0xd1c6364c478e52 0x31f6538856298db) (w 0x158c63fcae10a1d 0x3206261853501ea 0x2c5c1ca8ac90611 0x12d41718215051a))) (q (q (w 0x199c3644c8384a2 0x158c3d889ed190b 0xd1c641888702b2 0xebc1f783f111c2) (w 0x15f436c86dd073a 0x23a426186bd10c2 0x1a344ee88f70d76 0x165c47588fb11fa)) (q (w 0x23c420e85a90b56 0x320e62688f911ce 0x158c0aa81591871 0x15f464188030f5a) (w 0x1aec47484c310c2 0x165c47589dd0b56 0x23e447388f1083a 0x307c1f04c83989a)))) (q (q (q (w 0x2034404877d13da 0x238c5b08b010dba 0x16ac2be86bd1906 0x313447c88fb0d1a) (w 0x23c420e85a911fa 0x31bc47b89dd11ce 0x2c0647388f1083a 0x2772465c0f71195)) (q (w 0x2c065808c1f8d5e 0x1b72641c7af0ac5 0x31f61d7815b18fa 0x205c643c6770ac5) (w 0x277c1f14c898dba 0x32360448b5a9917 0x6e2527ca4f07dd 0x56437488610a0a))) (q (q (w 0x144a61ac155186a 0x30ba647c49d083e 0xf243744c9185e2 0x325614986249927) (w 0x311a64bc6390c82 0x1aec4ee4c4781ea 0x143a64dc8e91933 0x2c042ec4c9d81ee)) (q (w 0x232e1ab88ca993f 0x232c4ee86bd11bd 0x3dc17888c69943 0x277435e88df06ae) (w 0x1a3447e83bf11c2 0xf82463c4c31942 0x3dc163850f0e56 0xd7c35e88df096a))))) (q (q (q (q (w 0xe7446388e313ba 0x328434688fd0dd2 0x23dc47d8b0118de 0x153c41e84fd0a4a) (w 0x327c29f88e90986 0x23e447388f1083a 0x3d4287472b989a 0xf8c5bc86ca918f)) (q (w 0x1ea4553877d0fe6 0x19343c487d49947 0x329e3038678994b 0x2c22654c11b0391) (w 0x28342864cab9416 0x32b62328b08941b 0x1b2a657c56f0931 0x3002658c33d0cee))) (q (q (w 0x13cc6554cb383aa 0x107439588eb193e 0x1cae58088e711e2 0x31f2580c47516b5) (w 0xe741f74c7d8b16 0x199c1a386db193f 0x1fcc40186c70d96 0x32d626188e89957)) (q (w 0x325a395cc1f0e55 0x56c6444c9788ca 0x162c2b14c898b16 0xcc43544cb782b2) (w 0xfba65cc6e50dd6 0x238c41e83d306d2 0x30f265dc1df03b2 0x7ac5454c3d91e2)))) (q (q (q (w 0x16cc2da841c9517 0x2fb627d8bec997b 0x1f4c3264cbf9972 0x33062f1867a8fa7) (w 0x32ee0e98cbb10c1 0x330e1ba836f1879 0x1b1c36683190d2d 0xf341708c3c998b)) (q (w 0x2a241f783f3198f 0x7ac0f488e31032 0x19e405f84c69993 0x1f342f144c78cf6) (w 0x135c0bd88a89997 0x3a666c5710aee 0x330c41e4ccf8796 0x7ac0f28cc911c6))) (q (q (w 0x334652985ca9993 0x334e1f18a630b95 0x33560c5846b0aed 0x172a66bc1071151) (w 0xe8c5454c499892 0x336619183089517 0x33761cd8cdb8732 0xe623aec75d0381)) (q (w 0x338613a8cdf82f2 0x338e2bb80d109b9 0x105c2cc846318ae 0x544578815299cb) (w 0x3040754af187de 0x1072060c15102a6 0x3252673c5a50b42 0x325631c8641091e)))))) (q (q (q (q (q (w 0x33a6399874904c9 0x30e23e1c7c30b99 0x238a675c86102e6 0x332666481eb1512) (w 0x1072676c2f111c1 0xfca2a8c5590aa2 0x12244ec455986f2 0x338c2b849d989f6)) (q (w 0x194458886ea99c7 0x33c61d283e299df 0xf92679c1770ae9 0x118c6124cf5874a) (w 0x19441e386ea984b 0x33e639f822699ef 0xe541cc80cf0611 0xcc619886aa99f7))) (q (q (w 0x33f632883d70dd5 0x1caa67fc04902a1 0x2182680c413082e 0x340e2be858519fa) (w 0x1582682ca690ac9 0x3cc0e04d078f5a 0x123c24285709a13 0x3436244841c9a17)) (q (w 0xfb2687c07d0141 0x116c62c4d118776 0x32261d78c8898b3 0x344e0aa81651871) (w 0x1eb42868c590ac1 0x105c6714c59954e 0x126268acc97192a 0x33ac4434d1788ca)))) (q (q (q (w 0x282a675c1d903ca 0x117c6714d1989e6 0x1e4420384209a37 0x18c05a86fb16b6) (w 0x14342b085630052 0xa4c13b44078a1e 0x282611e8a089a3b 0xb4e16987310e9d)) (q (w 0x1d3e3a9879308b9 0x1a623c9cb690c71 0x347e33c867f0626 0x347a690c6510dcd) (w 0x1e243f587cd0bc6 0x109424e47eb8816 0x140427b8a0a9a3f 0x32762978c9c9a47))) (q (q (w 0x3452692c4171a35 0x339c2bb4d1588ca 0x143401484209a4f 0x199c36c4d298a1e) (w 0x32e2695c68d0d8e 0x101a696c41d0c9e 0x13ec68c44078986 0x34be21284949a33)) (q (w 0x1f0440289ed1a55 0x2832695c5c90f7e 0x2adc506ca0b097a 0x347c23288f111ce) (w 0x1b3433783e69a3f 0x282c65785769a63 0x11945064caf88ca 0x34ce06f80d4941b))))) (q (q (q (q (w 0x30f23fbc7f70b95 0xb7c6634d35879a 0x34d2663c3f307de 0x104c2dc4d3587a2) (w 0x34d46908c3c9a6f 0x34d6663837506de 0xb2e16582cf0df9 0xefc5274d3987ce)) (q (w 0x1b6459b86c6949f 0x1a3469586690cda 0x23ac2328d1e966f 0x1ef455387ad080e) (w 0x189c68fc8a711ca 0x277459b88fd0cb6 0x32644748b0b11ee 0x23b447c8c1f11f6))) (q (q (w 0x12542128ab69a57 0x101c4758465195e 0x1b1c3f98aa70f5a 0x34ac2e4849f0cda) (w 0x229c47288f111ce 0x23f432d89dd0c4e 0x2c2c47b88e9166e 0x23e460f88fb1932)) (q (w 0x19dc19e48a791da 0x23a468f88f89a57 0x23b460f8c991616 0x277447b865b0c4e) (w 0x1fcc2618c589a3f 0xd5c67586cd11d6 0x28ac0b78cd698b3 0x218444381c9038e)))) (q (q (q (w 0x34d447181eb03be 0x19b440c8c59107a 0x172c2e4849f0952 0x23f4453868b1a3e) (w 0x277435e88df166e 0x23a447c88fb11ee 0x23b460f8c991616 0xd1c6638b60914f)) (q (w 0x330e6618cc698b3 0x1aa2453c8a71611 0xdac1f74cc7865a 0x335e2418bc286d7) (w 0x7244438cbb18d5 0x312c4544c6b81de 0x32ee259849b084e 0x10744f5c46113d5))) (q (q (w 0x32ee47888e71976 0x347e20884170ab5 0x127469ac06f038d 0x229e62688a69a77) (w 0x1ef455387ad080d 0x1e243f644078b96 0x34f629685ce8fdb 0x14442e7841f1435)) (q (w 0x11945078ccc9a7f 0x23ac2c888610afa 0x2c2447688a70b06 0x10c424e4ccd91fa) (w 0x3440bd88a91a83 0x119468a857716d2 0x15f46668b091416 0x1644430858311d6))))))) (q (q (q (q (q (q (w 0x350e47e88ed114e 0x173c3de8aa71419 0x15f4657849f11da 0xbc45c74a0d914e) (w 0x286c2e74b8f874a 0x33ce26c8cf2995f 0x20026a2c6b51a85 0x23a46a288f3141a)) (q (w 0x23f42c188eb199a 0x2c2a47ec8a711da 0x333447e8d45983e 0x1ef465748fd91da) (w 0x33362168b6e995f 0x1ef43d68d130acd 0x2ec68982f49a8f 0x159c33f835b06a2))) (q (q (w 0x2b7c3f087c1143e 0x1ea43d18aa10efa 0x1d1c3bf85e31a52 0x23bc3c587530eae) (w 0x173a3abc4c311ca 0x238c6a38757094a 0x1ba45fc83d311c2 0x21842bf85810afa)) (q (w 0x130c47688a70b0a 0x173a470c8fd0c4e 0x287e252861f18ba 0xfbc1ba832d1879) (w 0x287c3ab88e307a6 0x23843458ca1107a 0x116c35788fb1a06 0x15fc2c088fd092a)))) (q (q (q (w 0x23b4453858510c2 0x23ac47c8c9b0986 0x1d5e47b85fd0c4e 0x23863a9877f1a51) (w 0x218461986bd16c1 0x1b341a388fd0b0a 0x17f455388e10c3e 0x239445385810afe)) (q (w 0x1abc47d88f711de 0x23ac64d84c30f7a 0x173c3e089ed11f2 0x1d5e4768757093e) (w 0x1ba41ce83d318bd 0x19c43f586c70d16 0x1fcc2e784a50cda 0x2a9c3be87e10f82))) (q (q (w 0x14343d487a31542 0x23944778757083e 0x15fc2c086d50afa 0x23b4453858510c2) (w 0x23ac47c8c9b0986 0x23dc2fe88fd0c4e 0x1fae3d387e48eaf 0x3514584875713b9)) (q (w 0x1d5e4768c9b0a12 0x2c2a470c42d16e5 0x1d5c4768a0d0d5e 0x23be58486bb11d2) (w 0x348c32b8cbb1715 0x34413b83910dd2 0x33bc2bb864116e2 0x15f45058465184a))))) (q (q (q (q (w 0x23bc5b488fd0eae 0x122c20e4657914e 0x23cc32b88008eaf 0x122c46d465791de) (w 0x195a400c6e90dca 0x105c32a4657989a 0x23be213849a91b7 0x20640ee8b51110d)) (q (w 0x23de6268d4291e7 0x31ac47ec4c30a1d 0x32d42b34a0d91d2 0x126424d845b085a) (w 0x55461a8c38943f 0x14343d18adf143e 0x1094474841d0986 0x126c230841f085a))) (q (q (w 0x2c2447888e70932 0x23dc32b85c70afa 0x23e447688a711d6 0x283635d8a0c943f) (w 0x1a2c19e8bf919d9 0x1fcc62c86cb18d6 0x23ec47488df0ec2 0x1aec35e87a9154e)) (q (w 0x229c2e38a0d0d5e 0x23e4476865711ee 0x1abc66348fb91d6 0x238c1e986e907de) (w 0x23ec40c8b1503e6 0x1614430857d143e 0x195c47b88a711d6 0x2a24661481991da)))) (q (q (q (w 0x23ee261850c91d7 0x2066626881913b9 0x221c0ef88eb11c5 0x2184675883d16a2) (w 0x195c47b88191992 0x23cc47688a70afa 0x23b440c8cc910c2 0x23dc32b88a70afa)) (q (w 0x20663468a948caf 0x1cac453c4611611 0x64c24c849b0892 0x239c47886571a02) (w 0x195c68081930baa 0x144a471c8e711e2 0x2772475c56115c2 0x34040c9849b084a))) (q (q (w 0x1cac479c8e711e2 0x195c47185af0cae 0x229e453849891c7 0x23de680819317b1) (w 0x64c2ed8aed0b7d 0x239c47886571a02 0x29ac1c448e391c6 0x64c4678bc8941b)) (q (w 0x239c47886571a02 0x2a566568494943f 0x2c22576c72b0892 0x2bb433a865719ca) (w 0x23c432b8d010326 0x287e4718a1f11ce 0x23c4680819315c9 0x195c2cc872b11ce)))))) (q (q (q (q (q (w 0x2da468a8b0895cb 0x64c2ea8ae50cea 0x195c47388f11a02 0x2a52572c8e3143e) (w 0x16643958ae5084a 0x34040c98a1f0baa 0x195c47188e711e2 0x1cac62688f88e57)) (q (w 0x15142cc8ce28e57 0x64c45348e3979a 0x195c47388f11a02 0x195c47388f1179a) (w 0x287e5428d2c914f 0x239c47888f70cad 0x239c4788d01143e 0x2c2445386570e56))) (q (q (w 0x2a144798656914f 0x34040c988a70baa 0x1cac32b88e711e2 0x154c5424657989a) (w 0x1ba22a9c5dd0bb6 0x1a7c373472b8d3e 0x239e07b8b28914f 0x6f2478c4ad1799)) (q (w 0x121c04248f3828a 0x2a560ad856291ef 0x18fa572c11d0395 0x9bc1cc4aed84e6) (w 0xc5c0598a769617 0x90c142813109da 0xf940d0819f0ac6 0x1df439187ad07c6)))) (q (q (q (w 0x2ce1d187c70f7a 0x2462098c16d1159 0x9c41cd44ed86be 0x160c5328cf494ef) (w 0x2d8616e82b894cb 0xe245c5c25d056d 0x4c60b7813097f3 0xe6a500ca0119e9)) (q (w 0xd7c6694c3584ea 0x58437d4c398a76 0xec41f14c4d82ba 0xc6436e435b86b6) (w 0x31661d883e30633 0xb0615f82c10de9 0x31761d28b5f19e9 0x317e0af81630df1))) (q (q (w 0x31ae2d785ab0839 0xd661cf835907c5 0x326e1cc83230735 0x3286489865f1221) (w 0x32b6488865b1229 0x243c009800f1159 0x32ee0be8398996b 0x330e48986591229)) (q (w 0x331e48789051425 0x3072664c4490826 0x2465a4ceb8b0a 0x33b60aa8388996b) (w 0x18d41ea8b9f1969 0x218c5f686e919fa 0x243c2c185851236 0x346448484fd09f6))))) (q (q (q (q (w 0x34062c1840699df 0x341a681c2710731 0x172448387bd0986 0x116c2928cef0d76) (w 0x1ad448b8d191212 0x244424d849f19df 0x197446f849d0cb6 0x241448789151426)) (q (w 0x3bc63f85669a0f 0x71c0e484c302aa 0x341c4858bc9120e 0x116c35a8909122e) (w 0x284c24e84171a32 0x241448a865b1222 0x21263fc525121e 0x23fc0dc81b7078a))) (q (q (w 0x31ec5d0815510c6 0x127439684691802 0x245c261850f0f52 0x24440ea80f50d6a) (w 0x153c32d8907107e 0x245440d84ff0a7e 0x149425a8193095a 0x2414487849b13b2)) (q (w 0x24525d0cc7f1112 0x31fe46f8c7b8cba 0x126c24e849f19de 0x2e866568ba11216) (w 0x33be2618b5b0acd 0x237a5d0cba1198d 0x346450948df8cba 0x2422663c905121e)))) (q (q (q (w 0x2e866618cc71742 0xaea663c4f309b5 0x9cc3208ba10c26 0x196c32c89111226) (w 0x185415d4d07922a 0x2e7c11c82ba9a27 0x1ba2696c2731a47 0x344c5d04d438646)) (q (w 0x244c32f891100e2 0x341e63f8d0708d2 0x24026a2c5830b91 0x1a3465586cb06be) (w 0x153c48a8919107e 0x127c6a2890b11e2 0x1ef4292890f120a 0x13ec2ed4d478fe6))) (q (q (w 0x5940e388889a93 0x242c2c1856302aa 0x2a9c2618d471a92 0x149447d87a315be) (w 0x2b8a6a3cba1083e 0x27e26a4c8fb0986 0x1abc68f49f99576 0x32b42168c510326)) (q (w 0x2e844878905082e 0x158422d849898a3 0x347e6a28583093e 0x1e0c4808cab0e89) (w 0x19e436585e306be 0x304448c883f0d1a 0xa8468f890b179a 0x1f8456f84c30c4e))))))))) (q (q (q (q (q (q (q (q (w 0x2a9c3f987bd0f46 0x149468c890911f6 0x2fb448d8ba1083e 0x243c6648c51083a) (w 0x32b463f85fd120a 0xa740de4745922e 0x32dc4318625053e 0x130c27f84fb0daa)) (q (w 0x242447d87a315be 0x3324628841d1a32 0x245c2928905121e 0x241c3a28ba1083e) (w 0x27a40ef85948e8b 0x2d6c3c381010f72 0xe24239806508ba 0x24040b28d490ace))) (q (q (w 0x6641e483d311fe 0x1c1439684c31156 0x23ec3d18adf0f52 0x20fa3c1c39d1236) (w 0x16144858c1118ee 0x1e0c43181591a92 0x244421888ad0156 0x246c37489150cb6)) (q (w 0x23ec3d4872d0e8a 0x2e8420f8525120e 0x13ec27186271a0e 0x107468c890909fa) (w 0x24144878cc918a2 0x1d165d08517122e 0xe2228bc5171741 0x246c374839d11a6)))) (q (q (q (w 0x97413888ff1a8e 0x13f427d86150576 0x241c47d87a90e0a 0x24243a288890a2e) (w 0x3324628841d1a32 0x245c2928905121e 0x31fc6568ba1083e 0x1d1601b82ba8a2f)) (q (w 0x145e28b86b51959 0x1b6a3c1c6751805 0x13ec5df47878c56 0x15dc06885708f73) (w 0x2e861ea86e88ae3 0x172a28bc5171985 0x1a243604bbf8afa 0x120423645e78bce))) (q (q (w 0x172c53485608903 0x159c570850c94d3 0x31de17e839498a3 0x3312655c06f0395) (w 0x243c65a47ed8fda 0x331625a85da996b 0xb84664c37507e5 0x347e1b783ee9a0f)) (q (w 0xb7c4ad4d478796 0x352616e8c7e92b7 0x126424d8483179d 0x2f3e5c48c108907) (w 0x30326a5c3cb07dd 0x303605180a504a6 0x35361e783cb1969 0x4a26a7c6150471))))) (q (q (q (q (w 0x27ea290c0350a42 0x8b41594d5193da 0xeec1dc8cb49aa7 0xe6406783949aab) (w 0x6e414d80849aaf 0xdd465a4d59836e 0x109420e4d5b86de 0x357e10e82ba9abb)) (q (w 0x19ea6b0c1e910b5 0xc9c1844d6385e2 0x2d165a286789acb 0xf9256dc11915b5) (w 0x2a641f34d6796be 0x35a608e88c29533 0x34326b5c0cb0405 0x34362bd857709ea))) (q (q (w 0x348c11c820f04f5 0x35b6691806d16b2 0x120624e84810935 0x2d626b7c26f19b9) (w 0x7fc15d4d718462 0x100424e4d738402 0xd3c54c4d7587fe 0x35de0b781c29533)) (q (w 0x230a6bcc1f11091 0x4640e44d7b9752 0xe8c0f383e49afb 0x2d5e0c28b569aff) (w 0x18925bdcb7b070d 0x347431c4d81891e 0x46441d4d1d8c82 0x111c6864d83908e)))) (q (q (q (w 0x1902223c49d0932 0xbc433e4d8588ca 0x116c321863e9b0f 0x362e24484ba9b13) (w 0x2cfa6c6c2f10675 0xcc259fc3fd0bda 0xa7431243318dc2 0x2d165a286c68dc3)) (q (w 0x2df26c7c4a91399 0x45c52c4d918302 0x13d42bb4d938236 0x4a2630cc6109ba) (w 0x13726cac005001a 0x16ac0c94d9789ea 0x154a6cdc5dd1b33 0x13ec2414d9d91e2))) (q (q (w 0x1214320448393b2 0x40c2874d9f8c76 0x22340ee881e9b43 0x196c4d34da3927a) (w 0x21ea6d3c9af1b4b 0x36a6497889f02ae 0x251a6d5c5910b95 0x1b841cc4dad8cba)) (q (w 0x2522370cd9f0c76 0x1eea6d7c83105ba 0x36c64d9800f0012 0x36ce16c82d50011) (w 0x24a400780091161 0x36d60c3839a9163 0xaca6dbc1810e75 0x3c004820103fe)))))) (q (q (q (q (q (w 0x4c4584db98436 0x36ee0c183989163 0x137a6dcc0131b71 0x1e5a6dec56b09ea) (w 0x4c44c8009001e 0x14043544dbf9132 0x22d26e0c6eb0dce 0x2504004800f0026)) (q (w 0x31f63468c7c9b87 0x1fdc3654dc58986 0x5fc0c188b48fef 0x37265ce83989b8f) (w 0xaca6e5c3290729 0x33ea6e6c2510496 0x13d426d4dcf878e 0x2ebe5d786a89ba3))) (q (q (w 0x2d626e9c0470295 0x18ea6eac2bb04d6 0x37226ebc26b0ca2 0x92c15c4dc984ce) (w 0x372e1908dca9bb3 0x2202353cbaf0d4d 0x230a5d7c5830b0a 0x376e493818302fe)) (q (w 0x377643081e51079 0x6f26efc16d16c5 0x37862d785db091a 0x8026f1c17f16c5) (w 0x61c5d88ae515b6 0xddc0044de584de 0x47c0e54de786e2 0x21bc2c889949bd3)))) (q (q (q (w 0x2f8c2df4deb975e 0x1e9447e4ded8bb2 0x1f4639e87d08f4b 0x284053848d010d) (w 0x5445a481489bdf 0x19525a4c10d008a 0x1b9c1388df1891e 0xcb46e58df38dd2)) (q (w 0x8ae11582b89beb 0x2126fbc2350575 0x12460da81b90922 0x28626fcc2710c81) (w 0x37f60e48dfb8066 0x16fa2f3c6b50bcd 0x2c3a6ffc4110826 0x37fc5f54b0f9bd6))) (q (q (w 0x38061bb83f29bd7 0x37c63738df10dd1 0x37d61dc8df507dd 0x1a2435b856b1ba1) (w 0x381611a82b89c07 0x381e25b84b90839 0xe52704c0330571 0x5ec2bb4b9b9736)) (q (w 0x12c0a5446b88d6 0x38361e48cba9c17 0x2272707c3bf07d9 0xddc7074e118cbe) (w 0x385635086e49c27 0x17da70bc17d0ae9 0x160c44a445388a6 0x386e32e889e9c33))))) (q (q (q (q (w 0x14d44654e1d910e 0x387e25a84989197 0x20fa710c2d5056d 0x17da711c9190a6a) (w 0x14d44254e25889e 0x14bc4d04e278a5a 0x211a713ce2710ae 0xfca714c9730a76)) (q (w 0x2602715c2d906ce 0x1b6a713ce271c52 0x14bc4284e2994ba 0x14bc4cf4e2d9336) (w 0xf441f64e2f90aa 0x11440284e3185aa 0x38d613582b69c67 0x38de1e783cb1b7d))) (q (q (w 0x36fa71cc273056d 0x228271dc37706e2 0x1fac33f4e3d8d6a 0xae271fc4c311fa) (w 0x276a127c255049e 0x3422720c41108da 0x35d40ff4e43839a 0xe641378d6a9c8b)) (q (w 0x1d343cc4e47872e 0x39261bc8c368f33 0x225a725c44b00a1 0x28d651a881503e6) (w 0x393616f82e11969 0x2222524c59d1491 0x14fc0c94bf797ee 0x2f242ee4e4f8bb6)))) (q (q (q (w 0x394e07281529ca3 0x29d61d181eb14e9 0xdce2a883731ca5 0x22b22a8c5430f71) (w 0x17aa3dcc107021a 0x17d43f845eb880a 0x17a62fa85e88fe3 0xcc23b9c2990ee5)) (q (w 0x3446de43318a02 0x23de03588f69b7b 0x356a6c9c11f1b25 0x28d46d14d5b86d2) (w 0x353e01b8d4e946b 0x1ee266bc40119ad 0x4c42f47b9821e 0x7f60fe8b3e90bf))) (q (q (w 0x1d3a3ffc4170ffd 0x2ec4686474f87f2 0x343610a8df4967f 0xdca5a4c2111691) (w 0x153447143738432 0x49c003812a8a9b 0x4ae10d885e824f 0x2d2242fc00d1add)) (q (w 0x7c461c48e3800e 0x2ce0ad80b29693 0x24a61cc2930ca9 0x2da2049c6f30e12) (w 0x2202384c6110d0e 0x22c26b7c9a303a6 0x1c0c648b19252 0x119470f4da3800a))))))) (q (q (q (q (q (q (w 0x39561db8b269beb 0x1dc272bc59b0ae1 0xcc0e44e598b16 0x3840b684909cb7) (w 0x15d2248c00d0796 0x1463c4e5d8afa 0x397e232844698f3 0x39861b383631b71)) (q (w 0x30f2731c27b056d 0xf72732c36706c6 0x5b45b34e67973a 0x120472084329cd3) (w 0x107c22d8c509c83 0x7944334e6b8932 0x39be66b85da9cdb 0x36fa738cb9d07e1))) (q (q (w 0x46c6b94e73879a 0x11945ac4e75822e 0x39e61d787709cef 0x189273dc46513b5) (w 0x35ca312c63b1b3e 0x36cc6cfc00f0026 0x39f616a82d90436 0x36cc00780130f55)) (q (w 0xd8c73fc2d905aa 0x1f2a740c9a71286 0x26dc004800f0026 0x3a1623486ee9d07) (w 0x23f44b94e87800a 0x1a344c14e89930a 0x3240c74e8b92fe 0x32dc53886dc9d1b)))) (q (q (q (w 0x3a3e064839694e3 0x3202748c4c30cf1 0x17d47304c818b16 0x26cc34689b89cc3) (w 0x1a346d849b9936e 0x3c00987cb12de 0x8124b7c9b90012 0x17d4004800f0026)) (q (w 0xbe617c812a9373 0x3442749c01303fd 0x1a344e64d1185aa 0x162c4c84e9593a2) (w 0x1c2415d4e9790fa 0x3a6616c83ec8e13 0x355c1cc806f031d 0x3a7630d86c89d37))) (q (q (w 0x125a74fc23516d1 0x68224bcb130c26 0x1d40d04097812e 0x12a42e6407580c6) (w 0x3a8e601849c9d43 0xae2180c3010729 0x14d447e4ea58462 0x370446d86a89d4f)) (q (w 0x12a44fb48db9be2 0x3aa619688da9b83 0x19f25dac41f1769 0xbfc1ca4eab8fd6) (w 0x189414c863a9d5b 0x3ac611482b89d5f 0x1dc252eca5d0ee1 0x354a529c5cb14a6))))) (q (q (q (q (w 0x196c44d4eb385b2 0x17641298af09d6b 0x9c47594eb787e6 0x3ae6178833c9d67) (w 0x3aee6e58dcd1371 0x360e284811d1b05 0x213400780131075 0x1f6275ec84d0012)) (q (w 0x26ac009800f0012 0x3b061338d569d7f 0x3b0e00980090401 0x22a645486610fb1) (w 0x3b1633186611375 0x55c4374ec78cae 0x3b2e32f8ebe9d93 0x24aa764c1651d91))) (q (q (w 0xefc1ca4ecd8cbe 0x3b4633187aa9d9f 0xaca769c3bf0dcd 0x211a76ac21d04ba) (w 0x230276bc10301e6 0x243e488c30b0a 0x230a76cc00f0026 0x3b6e00780130012)) (q (w 0x3b763e481e9002d 0x3b7e0f481e51021 0x6f40dc80670109 0x34260b28d089dc3) (w 0x216a731c0051cc5 0x2192771c15b02ca 0x3d44914ee582b2 0x241a773c8411116)))) (q (q (q (w 0x3ba676b883f01ea 0x3bae0ea81d9104d 0x1722776c00f002d 0x265c76d4eef8a76) (w 0x4c00487aa9db7 0xfba778c9a7001e 0x4c6d84ef3879a 0x3bd6081833e9b63)) (q (w 0x2e7a77bc1571c85 0x8c450c4ef984e2 0x3bf616283e49df7 0xf8a77fc10d0395) (w 0xada780c34f03ae 0x1841324f039d5e 0x2672782c385070e 0x2672783c99b0cb2))) (q (q (w 0x3c2e4768f098cba 0x6e40da807f0b6d 0x361e2618d869e1b 0x722787c65b1339) (w 0xb1c4a34f11820e 0x254460842c38586 0x151c4bb886d0b5e 0x213c0eb889a858f)) (q (w 0x3c5616e83f09e27 0x29c61db858b14e1 0xfc278bc4fd0ab9 0x11242ee4f1985be) (w 0x64c4774f1b8936 0x283650685649e3b 0x3c7e4838ee91921 0x25ec790c65912f9)))))) (q (q (q (q (q (w 0xadc32b4f2399fa 0x3c9e5cf86569e4b 0x23a4411808d1125 0x1f563ea864c9e53) (w 0x345a795c58d0f11 0xec41da4f2d893e 0xed60b78a588763 0xed40e34f2f9456)) (q (w 0x364e6c981c8876b 0x1e2a5c5cb8b0709 0x3caa798c58f0b1a 0xbec1cb4f2b8b1e) (w 0x3c1410382269e67 0x3ae41788d8d004e 0x1bf2103c7691526 0x2e6a782c3550696))) (q (q (w 0x5d452c4b9b84de 0x3cde03c81b49e6b 0x1b6a39dc16d0e75 0x321640289ed190a) (w 0x358a79cc25d0715 0x89a6b1c97f1d16 0x3cee37a873d8e7a 0x9ac56c4f3d804e)) (q (w 0x3cfe2c185cc95b3 0x12aa7a0c23516b1 0x58437642cd859a 0x3d0e32d8b328957) (w 0x2d347a2c65b12f9 0x1ccc3e94f4786a2 0x3d267a289788fa7 0x19d47a2cf451665)))) (q (q (q (w 0x3d3615e82b69e97 0x9c2f18c4d0f9d 0x28e475c83871ac6 0x253c5498769101e) (w 0xbc41d286d51176 0x19ac6524f4f92fe 0xa1c275844308fa 0x1b2c36487710db6)) (q (w 0x1dd43f988031476 0x260455a8e8b1e9e 0xe9436a8975129e 0xa1e483897f1272) (w 0x1be43a0874b040d 0x12d42ee406180c2 0x17f43578286840f 0xa1e4498f4b1e92))) (q (q (w 0x381a3a5cbcf040d 0x2f3e2ee85d90b56 0x3a2e411874b10d9 0xa1e4918f21050d) (w 0x76c0e88e8b12e5 0x211c4a8897703be 0x5540e54e8b83ae 0x3ae41c380ef1e43)) (q (w 0x3d3e1788a930ed2 0xae470480c91c89 0x28ec15e81c9038e 0x3d461d28f4f0eea) (w 0xe1405a802700c1 0x1da475c8d8d070e 0xbc41f187751526 0x2d63578ab480c3))))) (q (q (q (q (w 0x3d4e5eb861116e1 0x188a7a8cf51038e 0x110c01382270fa2 0x1b2c75c8d8d047a) (w 0x1fd43ad8a3b0d92 0x3d444bf40278eee 0x25ec7a58f49016a 0x358a11ec939120e)) (q (w 0x29b43f083850c5e 0x2d1c1788351004e 0x25e435a8b33169a 0x241c11e86590cbe) (w 0x24e41d286d50542 0x8f601b8480804f 0x188e15d8d23000a 0x3ae23e8c06d14b1))) (q (q (w 0x8741a04b4795aa 0xa1c01389229ac7 0xadc70487d0804f 0x3cbc43642878192) (w 0x3240f681e7108e 0x1dd23e8c1c9038e 0xe947a7c3e31e9e 0x3d5613986409ea3)) (q (w 0x1cda7abc3cf0e6d 0xfc41f983cf06ea 0x92c39b4f599a8e 0x3d7611682b89eb7) (w 0x233a7afc32b1dc1 0x30445d948cf895a 0x3d8e10e82b29ec3 0x2d325fcc70517f1)))) (q (q (q (w 0x351c32d886d1cb2 0x39664bb8e7d12fa 0x3d641f98b9d08b1 0x27a47748e5907e2) (w 0x1dbc3b487031006 0x241c17886d5070e 0x3c7a72cc92302ca 0xb541a387371a8e)) (q (w 0x21b41f883ef05b2 0x59472c839d075e 0x11943074e599246 0x196c4bd89791a2a) (w 0x25c436a897d0cb2 0x1cda72cc97f1cb2 0x3d646a382d905aa 0x105c2cc8d1a9eb3))) (q (q (w 0x396672c88929a37 0x6e27abc3cb1ead 0x3d8a7b2c3ef0656 0xd1c22c833b051e) (w 0x39627b1c3f107e6 0x25e272cc0271e96 0x21b27b3c65b0d6a 0x7540e788471a8e)) (q (w 0xb7416a88230e6e 0x55c56a4f6985b2 0x248c36a886d1ec6 0x3ae256ac3f1073a) (w 0x3d5c7748dcd0dfe 0x25fc1788ad51eb2 0xe7449189071e96 0x3da41f9834707e2)))))))) (q (q (q (q (q (q (q (w 0x1bfe0138e591126 0x2b5c52c821d17ad 0x5540778107075e 0x71c51581c910da) (w 0x389c6e04ad59a8e 0x18dc30b4dc192e6 0x1b3c6a082bb1c4a 0x72409485210066)) (q (w 0x241c3578ad5144e 0x196c4bc865912f6 0x12a479f4ad592fa 0x1cdc56a86fe9cb3) (w 0xbc401382d905aa 0x248c4838f4b12fe 0x8740778ad68dff 0x2b5e1b88d4a95ab))) (q (q (w 0x3d6a731c6351cc5 0xfcc5ed82b9173a 0x9e37f802707e2 0x3ba41a78a971e01) (w 0x345a37fc907108e 0x3fc3764a978916 0x3b5676a83849e7f 0x1e027adc4ad1821)) (q (w 0x13c40568021087a 0x173436e847b00ae 0x6840cf81c10b96 0x1c843818a611006) (w 0x16441c3876f0ed2 0x1cda21ec3af02ae 0xfbc16c82d50642 0xf5c39b447b87e2)))) (q (q (q (w 0x194456c4f6387aa 0x196432d897b12f2 0x3d744bc4ad992fa 0x1cdc7b5c97d0cb6) (w 0xa5c0da4ad995b2 0x3dbe60885d89edb 0x5340a4802f1695 0x1f1a7b8c329065e)) (q (w 0x3dac7b14bf997f2 0x1ba434f8ad89ed7 0x3dce1168f4895b3 0x1cda7bac48b1821) (w 0x17527bbcf630e56 0x161454a4f798326 0x18405a89789ef7 0x22ec4a786590cb6))) (q (q (w 0x25f44bf89071272 0x13a434c40618542 0xe743748982816b 0x180c1208f3c8d33) (w 0x2ad43648a391d72 0xbc445d89751302 0xe7c1d0890712fe 0x18245a64f3d9272)) (q (w 0x1741c54f7d8d86 0x3e407f81fd02c2 0x3df46c68341069a 0x1a64345867b1e7a) (w 0x2a4c3b4880f13da 0x25fc17887750ef2 0x24e41cf83a1120e 0x1a6632d8b4c83fb))))) (q (q (q (q (w 0x241c0fe8f4707cd 0x7f649c82bd0542 0x1ba27a3c0611126 0x1abc4bc4f7d9ed6) (w 0x248a7bfc97d0cb6 0x15d44b8406180c2 0x19f40aa8165097a 0x3e063b4880f070e)) (q (w 0x1cdc1a380e50669 0xae410e8f731b1a 0x3cf27c1c9231e46 0x27b47c1868b1efe) (w 0xa843ba87791526 0x241c4bf80271306 0x1f7a79ec39d1246 0x1b243e787f30bc6))) (q (q (w 0x2ad41f3866f0596 0x24e445d89751302 0x25e4357865b0cb2 0x25fc178897d0cb6) (w 0x1ba43458923120e 0xe7401389831e7a 0x248c49c8061073e 0x196432d85e28cdf)) (q (w 0x248c7a3866e8fbf 0x24e2337cf4b004e 0x398c24e4c239846 0xadc3578d4f0472) (w 0x28fc6a7c2b91ee6 0xadc01389830dca 0xa3c14986ea8dcb 0xadc37286a10e6e)))) (q (q (q (w 0x9c4c182b91ee6 0xb2c3e785e28dcb 0x28fe4be86590cb6 0x308c1f186e51569) (w 0xbc41c387690eea 0xe8c0ab890712fe 0x19bc491893910da 0x3d1a337cf4b1126)) (q (w 0x3b5451c46e59e96 0xf8c3ba8a930ed2 0x241c4918981156a 0x18435682e71272) (w 0x19bc01389230dca 0x33c06281b880c3 0x1a0c37446e5861a 0xe741d1886d0dca))) (q (q (w 0x260c491866f00c2 0x3d12030c939004e 0x241c491866f85e2 0x1bfe37f88928dcb) (w 0x1bfc4498f4b03f9 0x2b644c141fd9272 0x7f449c86ff073a 0x248c01386e500c2)) (q (w 0xadc31a86549847 0x3c7c0aa8579090a 0x1c0c4f489711e46 0x12f401389830ebe) (w 0x1d6c3f0868b0cfa 0x248c4838ee91d72 0x308c4bf86e90dd6 0xe741d1886d03fa)))))) (q (q (q (q (q (w 0x184423834f0dfe 0x9c4c189071246 0x18637288931272 0x7f627284710f01) (w 0x173407c80ff00be 0x27a462d85630b96 0x1dbc38187b314c2 0x10d44b98165070e)) (q (w 0x169c65e85b112e2 0x22ec4bb8975129e 0x1bfe2be889312a2 0x1bb259dc1571675) (w 0x305c07c80ff00ae 0x1c0c0d082850dea 0xd241c3876f0e42 0x253c1f283e3069a))) (q (q (w 0x24e448388bb12ea 0x21b459d81570afa 0x15e44989070dfe 0x3e407f805d03f9) (w 0x316c2b185cb0b9a 0x1eb453081c10716 0x1dd43bd87250ed2 0x29ac62d41fd82ca)) (q (w 0x1bb402e805f0716 0x5940e080f901fe 0x172c260853c850b 0x1c9456f87bd0ac6) (w 0x1ab44bf82850e4e 0xd3437a82090f1a 0x25d44a78ab506a2 0x10d409789071176)))) (q (q (q (w 0x25f229ec93902ca 0x253c14286f5059e 0xb32167c8bb12ea 0x1ce410482cb0f36) (w 0x139423887890f16 0x316c2b185cb0b9a 0x1c9c3928adf0f7a 0x7f429e83e7059e)) (q (w 0x25c421a897302ca 0x21b42d38cbd0b62 0x15c1d083a3073e 0x22ec4bb8975129e) (w 0x224c49c890712a2 0x139450440578afa 0x158c19c85cb0742 0x3c041ac83e708e2))) (q (q (w 0x1d7456f87010f7a 0x1c9c394872503fa 0x25cc0b289e9180a 0x32f42d88971086a) (w 0x25dc4ba894f0b4e 0xd3c2be89511176 0x55c4038ef683fb 0x3ba40fe886d0746)) (q (w 0x1b940308057108e 0x9c4c189071246 0x3dda02bc8931272 0x2b62030c2d705b6) (w 0x3a2c02b41fd9ed6 0xe1a02bc9391126 0xb363ba876911a6 0x7f4167c2bd07ca))))) (q (q (q (q (w 0x15c49189390dca 0x19ea19cc0271306 0xf947be868b147e 0x1db43b487e30eea) (w 0x25d47a783491716 0x1b9416789831176 0x248c013893900ae 0xb3e483833912fe)) (q (w 0x15c7a58f4f12fd 0x39479781b88673 0xb341f044e58e76 0xbc42728847069e) (w 0xb6c4bf8f630e6e 0x208c15e806105ae 0x28ac1da40618fa2 0x1840fe42cd8e76))) (q (q (w 0x248c4838939059e 0x186013898300ae 0x2d1a0fec287038d 0xd3c0e488d301de) (w 0x25fc17882cd108e 0x15c483892300c2 0xb3402b40619272 0xb3e0aa8f38850f)) (q (w 0x3bc10e81cb0576 0x25fc1788eb91b1a 0x1dd454987691e96 0x211c1a782bd07ce) (w 0x7f60fe81c889cb 0x24e4143892309ca 0x6f2143c90700ae 0x381c04e84e589fe)))) (q (q (q (w 0x25cc29ec5d90bb6 0x25dc166884703e2 0x7f43e8882312a2 0x24e4030839d050e) (w 0x19bc1c3406180ae 0xf943ba8769120e 0x248c030886d0746 0x71c0aa82bd1272)) (q (w 0x153c703428780ae 0x25cc337c5d90bb6 0x1f440f588230dcb 0x24e44a88977050e) (w 0xa1e030886d00ae 0xd3c49183a30671 0xa1c42381e3120e 0xa1e030886d1272))) (q (q (w 0x2e746a78e1507b1 0x9c4c18f4f156a 0x18443683a300ae 0x25fc48382871272) (w 0x25f219ccf4b1246 0x1de44f686c90c36 0x1a6c4c08ab507c6 0x1ad437489790d16)) (q (w 0x21b41d180271306 0xce449c892300c2 0x1bac5cc8d4e8d37 0x9c4c18f4f156a) (w 0x18443683a300ae 0x241c19c82871272 0xa1e491869b12fe 0x211a19cced51b19))))))) (q (q (q (q (q (q (w 0x78c0f588230dca 0x25444bb82870fa2 0x18443680571272 0x29446ca819480c3) (w 0x72425c81c70192 0x25444bb8a850b36 0x15c03080271306 0x71c0d58c0c850f)) (q (w 0x25f425488230936 0x1dec53085cd093e 0x7c42be82bd07ce 0xb3442385b112e6) (w 0x1b9632c897a8d37 0x211c1a7869b03f9 0x9c4c18907059a 0xb3603080571272))) (q (q (w 0x3242b68bd50329 0x127c24c81c9038e 0x15f402b897314ea 0x248c166886d00c2) (w 0x1cd234dc2bd1272 0x1bcc01e82230c3a 0x197c132403d8e66 0x260455a803d0e92)) (q (w 0xa0435a86ad12f2 0x25fc17482ef00b2 0x2e9c1c483870342 0x1ddc3bc87690e3e) (w 0x208c0f38d7f0eea 0x1a6c2cd828717de 0x22ec4ba894f057a 0x9c4c182a1120e)))) (q (q (q (w 0x21b41d180610afa 0xf649c8923059a 0xf601e81fd00ad 0x15e3ba8769174d) (w 0xd5c2de87591d71 0x211c7748e2712fe 0x26044838f591eee 0x208c4be82d505b2)) (q (w 0x1864b98f6905ba 0x159404c84770ea5 0x1c2c3d6803b050a 0x1f1c3de814f0e5a) (w 0x16143ae85cd01de 0x119432a403b82ae 0x2664b88ce3090a 0x14e429b82f10076))) (q (q (w 0x27dc6e0897f0a4a 0x1a7c3518333065a 0x253c37486eb0d16 0x12a44c088bb12ea) (w 0x1bd201dc97d12e6 0x1cb47c082850756 0x16142e687c70f7a 0xbc445d8975129e)) (q (w 0x1a8c1aa897f0132 0x1bac01d868b0d3e 0x241c030886d0dd2 0xf341878981057a) (w 0x3da416a82d90e6e 0xb7441189730952 0x362c24c403b92fa 0x1194372406193b6))))) (q (q (q (q (w 0x18422d8c5b12e2 0x15f42e687bd0f5a 0x208c4b984a90076 0xee7b4897d05ba) (w 0x1ba41e6832d07dd 0xd1c1f74099879a 0xb6404c873683fb 0x3c7c7a1428585aa)) (q (w 0x16c42cd8bef1a3e 0x3da401d81fd050a 0x1cdc1e6897d1126 0x25fa01dc2d505b2) (w 0x3bc7b387611d72 0x7bc2e881c90f8e 0x30cc7ac8347108e 0x7f62be88230952))) (q (q (w 0x2fbc2b2845b00c1 0x17343de87ad12e2 0x12a42be886d03d2 0xa164b9897d1046) (w 0x19644bd846500c1 0x2640fe828512fa 0xb5416c873712e6 0x2664c0897d05ba)) (q (w 0x7f654284b11e35 0x2641f7832d0dd2 0xb5439b83cd0076 0x248c4a8897705b2) (w 0xf40138983120e 0x26619686e88077 0xfc41e88dd90e6d 0x9c4c18bdb07e6)))) (q (q (q (w 0x9e7bf803b007a 0xee474865d12f9 0x5742554027804e 0xa1607c8f3e807b) (w 0xa1e1038b891799 0x984112821f1679 0xdc41f7421f84be 0x9863d68c1a844b)) (q (w 0x64c166cbcd0bb9 0x2f32177c5ab0b5e 0xcce2ed85dd0b5e 0xf82255c7470bc5) (w 0x2d433f45d19486 0x1d1c3f785e30cf6 0x23a205ac6f50dfa 0x1a74374461d8cba))) (q (q (w 0x1a7677488928d37 0x1bf634480d11c05 0x176c2ec8f75197d 0x2a142ec46ff8b36) (w 0x190403684468e17 0x1d263d68c5a8e6b 0x1d6614682990c7d 0x1e3619683290dcd)) (q (w 0x3d223cdce690769 0x28a3e8c0270d7a 0x1f40de413f827e 0x201e228814a8fdf) (w 0xc8c1088f710689 0x23a658189ba9177 0xd441f149bb9462 0x28fe1a888629413)))))) (q (q (q (q (q (w 0xbda521c4c316a9 0x130c33e48bd917a 0x29d633184208cfb 0x2ad63d5865f0fb1) (w 0x337a56cc08d0cad 0x196443d4b3b84de 0x196c43d4b3d90f2 0xa4c1cc4b4790ee)) (q (w 0x2e6632f89c89717 0xfde1fb83fb0a25 0xa945f7c2b90cad 0x22f2152c2bd043a) (w 0x263a05dc1fb0176 0x1ad475a48bd8cb2 0x198432b4c0d913e 0x40c5558c409837))) (q (q (w 0x1dd408187069847 0x337e2c186dc8e0f 0x195a6a7c2d7056d 0x19644a34d8b9b92) (w 0x19644cd4dc1928a 0x3856046882e9c07 0x2632731c52d0b95 0x197432b48bd917a)) (q (w 0x3bde2c187a49dab 0x20fa78dc65d10a5 0x210a276cb5d09da 0x20e25aecb5d1772) (w 0x2ee62848ee901ee 0x3ac278fcf1b0cad 0x3c7614eb185b6 0x2344184ec38436)))) (q (q (q (w 0xb1616289cc9e47 0x235e46b858517f9 0x2ff6009800f031d 0x3cbe1e383c31db5) (w 0x273a79cc78f0841 0xa941f34f3d8cba 0x36c64d98db09e7f 0x206a5c5c3c71715)) (q (w 0x9e27a2c83306a2 0x2e2c2bc80710c6a 0x1ba41cb86eb0d0a 0x38342d383c902fa) (w 0x1a1670c88a48af3 0x2e2e43d83b713a1 0x383643d8159131d 0x2ff67618bfd0735))) (q (q (w 0x38661a082ab0715 0x334e296835119a5 0xe227a3c65d125d 0xf943ba8769055a) (w 0xaa41568c5c9e97 0xaa47a542ad82ca 0x17cc2f786c69e97 0x25c408189088bdf)) (q (w 0x30fe61f87a89e9f 0x273a7b1c07f0145 0x5e479a4f6986a2 0x3dae03e81ba9e6b) (w 0x3dc60028007031d 0x2ff27b9c26d0c75 0x4c7764bfd8256 0xc9c0954eed8012))))) (q (q (q (q (w 0x1400381969eeb 0x3df62c189d09eef 0x5221ebc3d71ed5 0xf540dc4f6b81ca) (w 0xdb467f4f7f81ca 0x5e40ba88c299ff 0x1bcc38e816a9f03 0x7ac0f9881282d7)) (q (w 0xd4429686cc8de7 0x13ec281814a8e3b 0x3e1617e83969f07 0x3e1e1e283c11b7d) (w 0x3a0a51fca3f10fd 0x54a7c4ccb506a2 0x4c3e44f8b81ce 0x1f127c6c00f0012))) (q (q (w 0x3e3e00780090026 0x3e4617884c30cfd 0x3e4e4e585831319 0x3e5610e80ef067d) (w 0x59e0b381690df1 0x219a3b1c76306c1 0x16144334f9783a6 0x3e6e0bc88b49f33)) (q (w 0x21927cec28d1d85 0x7744094f9f83a6 0xf346f84fa183a6 0x35bc4524fa3842a) (w 0x3e961e68d1e9adf 0x35867d08d611029 0x305a7d3c659135d 0x196c3e24fa983a6)))) (q (q (q (w 0x21c27d6c7ab1f57 0x1c0470c4faf839e 0x3866393872914da 0x1f1246bc1d311ad) (w 0xeec78c4fb18cba 0x385670a8e1a9f67 0x3ed642981f1128d 0x3ede0ef81d91085)) (q (w 0x3ee60ef81f11071 0x4c00780091181 0x7640e988369183 0x20e40f2885a9f77) (w 0x26bc7c74fbb9f76 0x23064c488c09f1f 0x208a7decec31d9d 0x3bb27dfc84703de))) (q (q (w 0x7bc4094fc19052 0x3e3276fcedf106e 0x3c627e1cebd03ca 0xb847004fc587a2) (w 0x7740f788389f8f 0x20540ec88109f93 0x14bc4274fc99f92 0x214c0f2887a9f97)) (q (w 0x3f3e0b883989f9b 0x3f0c75e81e510e9 0x3f461e58db09f87 0x23027e9c4651a39) (w 0x27a27eac3cf0796 0x27727ebc8fd1546 0x3f6e1508fd98d7a 0x23244ae8d01137d)))))))))) (q (q (q (q (q (q (w 0x3db2680c98b1386 0x5944ca4f6d879e 0xa845844fdd926a 0x333e1e78cce9fbf) (w 0x15ca7f0c6591391 0xa844ee457382f6 0x86c0048e929fc7 0xf446904e93801e)) (q (w 0x284e2008a129a43 0xf4432886a71a41 0x351c1e78f8e8ca3 0x20a46a38eec8d4f) (w 0xfaa776c1dd1f42 0x284c24e4fa1999e 0x3f960248baa9427 0x21ba7f3c2e11f19))) (q (q (w 0x19027f4cc1713d2 0x21d47c64feb8402 0x3fb61de83ea9f1b 0xfcc1dc83bb1fcd) (w 0x3f9e61b887507de 0x3fbe429852f12f9 0x21b2716ce2d12f5 0x9da7f8c8370a5e)) (q (w 0x286c2e64277970e 0x3fce32e8fcc970f 0x14a7fac06f0ddd 0x3fde05080a508a2) (w 0x360a161c2a10585 0xcdc5dc4d838222 0x39fe4d38e7e9773 0x3a3a328c2150ca1)))) (q (q (q (w 0x8542484e8f8196 0x3ade1ba8eb68923 0x1f4a652c5f11949 0xca445d47d38be2) (w 0x7ee0fd821e9177 0x10f210fcbb11a4d 0x104c78e443d83a6 0x1fb62f787ec9a4f)) (q (w 0x18ec1ca85f90255 0x19145b64b07960e 0x3e3c46e896f1f1a 0x3a545e94b6d9d7e) (w 0x3c7642989cf12fa 0x3ef2149c2931d85 0x56c6754fbd8256 0x20740f7884099d7))) (q (q (w 0xa3614682789ff3 0x19e2779c3631de5 0x27b447d86c70bfe 0x200c4048aa7101e) (w 0x32044274ffb8986 0x2c144c589c310ee 0x1774637855c960b 0x3206644898e8abb)) (q (w 0x17627fec65d1399 0x2122272c5ab09ca 0x3ffe44a882503aa 0x20e2800c1d51025) (w 0x73443d4c199832 0xee47415003913e 0x284467150058776 0xef465d4a118bb6))))) (q (q (q (q (w 0x401e60885dc9977 0x19bc2cb85991c0e 0x402e1e583eaa013 0x400660c81cd2001) (w 0x15762ee8bd90ab9 0x18921fbc3f7129d 0x14d4428500d853a 0x56c4c5500f92f6)) (q (w 0x166c2ed501190ee 0x405616c8656a027 0x273a80bc2ff0405 0x196c4cc50199fc2) (w 0x1af44dd501b933a 0x2c1e1388b06a03b 0x24ba80fc65b1a01 0x27344e8887b1cf2))) (q (q (w 0x172c3df8805203e 0x14b44935021961e 0x40847a450239246 0x40842968f48a043) (w 0x249c6e288709e93 0x268c4b9899f130a 0x196c4e04dc59e92 0x213a810c9cf1e93)) (q (w 0x2dda812c9790a6a 0x2492813cb0705aa 0x1fcc55388fd1a2a 0x3b9c29a868d13f6) (w 0x24d4498892f1256 0x2da449988411246 0x25e468a8b049247 0x2da432d89bf1136)))) (q (q (q (w 0x201468a8c80960b 0x32cc3938a6d15be 0x214c6d4889f10f6 0x27344e8897d105e) (w 0x40844918b69160a 0xeec13886249247 0x320668a8dc4960b 0x20244f689fb1de1)) (q (w 0x3af432285350db6 0x1cdc4b788dd1f1e 0xe741dc83bb1d7e 0xeec5828c3c8c8b) (w 0x2da44dd89230772 0x248e56e865691bb 0x30f64e5865f1385 0x37164e3865f137d))) (q (q (w 0xb645b48b071375 0x19148024b0785aa 0x2c1e16c8b07160a 0x2c144dd4ee796d2) (w 0x3b9e5b48ee707e2 0x39fc404852d1aa1 0x3b6c5b68e8312de 0xee458289e51f1e)) (q (w 0xfcc1f78d1105b2 0x195c5b48ee706d2 0x409c765496f8702 0xd8c12882d51d02) (w 0x25bc1de83ef07e2 0x195c1ef86bd16d2 0x196c7c7496f9fb6 0xb641ef83631d02)))))) (w 0x3b7c640436385aa 0x40843138b692036 0x4f2c2dd1376 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,117660227911766),(29,14362722390),(30,117570471193471488694116358),(38,7822338328240803946633),(43,11843327642267988451354),(48,123160135024784),(58,703177750375228977241928114187),(73,19948973277228446670471174),(75,703177749821777115434740563985),(76,1139531664621772981),(89,58654213782778251633642296189116481565),(90,4125806661722910743014263376384913609589063714),(93,282270278373146871828672757766),(96,65289816507438526236926088),(97,121508115734677),(116,65289853400927223210492040),(147,963870386419859607),(149,1026919683100868776),(152,6715331001493094449206),(159,8006823760835212615820),(179,122407096840672632358789126),(181,1338782645162543749576811622776838),(200,981886983952629915),(201,1026944424327389378),(253,247607957310063223079140941863),(254,1139536065151606978),(255,873790146729820294),(256,873792345753075846),(257,873796743799586950),(258,124804368777350),(259,15101264017),(260,14905419600110310195234),(261,873793445264703622),(262,873797843311214726),(269,107214464712872),(271,8412701696994047139994),(274,136902151209141),(275,10847144907794660253702),(277,96768768680071),(283,819750800968704134),(284,1035927981128999046),(286,1053962170780434567),(291,124523196595302106745061384),(295,15637799081),(300,65289669010057027776749704),(304,15237573608169932406810),(306,10994736874783114616842),(315,837765199746654367),(316,1053937981860438154),(317,1053944578930204810),(322,117570471175457090184601610),(323,9187505493130475708561),(326,1053939631262097546),(329,1067478468093370536),(338,401447),(342,37782289463144991374442527),(352,117269494144196338226946082),(353,105562780344367),(354,1089933786348920879),(355,8302030247994227081244),(357,123616834470152191827386402),(358,9187505493131415617730),(359,1414224301640867890),(361,2271877479334687806636249575604240),(375,9187505493132287951005),(378,11289668611578937106450),(379,11289920815357093109778),(380,8412557571359201657000),(384,1094478076094898346),(385,8965991420966902775942),(386,837769598330101906),(387,1089973376620331187),(388,1089971177462849682),(389,1089973376486105234),(390,1089973376620322962),(396,14020088496554242416693),(408,134706416558269),(409,9187505493131415535773),(412,52178486817342868605389232924977979442),(428,11806208973589042167833),(429,11806479223652350337056),(433,8486371570351584190639),(437,136902151209143),(441,75263159416390583672053896),(446,1103485275215413400),(472,123617277192009961460531234),(474,7895922622209901772886),(491,9335043388333347782801),(506,80273610948675),(507,188030850195478),(515,156547503123621811077211596800598703620128),(517,14794739153262386675778),(528,1468229558448218118),(537,1035945575462789254),(542,2535548817783202240660741470543901),(547,1026941125121294490),(553,136355079987368),(556,9298010295746184970396),(558,1486246156249423882),(565,1058466873409249419),(566,1053962173263995018),(573,7896075761641877528662),(576,128657491804298),(577,125359158403266),(584,7121258451406152687760),(587,76171071432868898383691943),(597,213862125977699),(611,916177787583101432530488442964),(612,12470512453668838203410),(613,8080646800016091431062),(621,981902380739747986),(622,1089988771796639890),(623,1089990970819895442),(624,1089990970954113170),(626,1013427026764472460),(630,1116992773347090489),(651,14564114486),(656,896316391606640786),(670,564568668108927922370963021969),(678,616567287988934789903635005634),(680,68917073748282960992985282),(681,9335174022963675136194),(684,136902151110809),(686,1117016417009008792),(696,120960977551507),(697,8117553796212875042955),(700,9335169514413695025309),(733,1135030266232520860),(734,12987016787981636993041),(744,19647258443769736931442730),(753,194620672491619),(755,5030641769895663112414069523923122),(756,1859799),(757,16242262243),(759,206716307021912),(763,136355079848104),(775,15504007370),(782,117659422040150),(785,8634112174269348044970),(786,1135036313881641130),(802,2810231495336737612647318540102437805617250425),(806,13429734148749316948012),(808,9335169527061300125869),(809,138554371817676),(810,130307833036972),(811,1425454),(818,1765472633694765102),(823,8412728728487013326993),(830,13651113095329869389874),(834,9298140884736309698590),(839,13872496542212319518776),(843,13724936101522781667380),(844,8053989462),(845,1139544311153205436),(846,7896026205551489368087),(850,1135043461982863572),(851,7121294485150974025840),(852,1117027414004367540),(853,1135041812513849524),(871,15503851655),(873,1031448022679232632),(880,9298217483319410770074),(882,128657222672470),(886,14351864145614343323654),(887,126458200146054),(888,14499438098204019736582),(889,702640713217089569),(890,14315123789751604543522),(891,2312442300355490579888528234397714),(892,14942159955973048975366),(893,15089733908562725388294),(894,9003105606939358675099),(895,626472622208469602208008650905),(896,3449143),(897,3514655),(898,3547451),(899,11843201539279130345503),(900,124806583673002),(901,9335079445721628868802),(903,3252501),(905,3350805),(907,3449113),(908,3514649),(909,3547417),(910,113643491624268673533354039),(911,3416349),(912,3514653),(913,3547421),(914,3383583),(917,1139544311153000629),(918,3547423),(919,3318049),(920,14499591230488700059682),(921,14647165183078376472610),(922,71032804635591001436078219),(923,963869287847886934),(924,14499591248083033849922),(925,87421711753363),(926,14352026281799475060742),(929,3350823),(930,109413152407687),(931,3187043),(932,15237424986082553323551),(933,8412728714190879137937),(934,3350827),(935,32040223946946570214768650),(936,3186995),(937,14315123807345938333762),(939,8744783628215627874498),(940,129206173704365),(942,29319845686869884500394006),(944,3547447),(945,2434136759790973803798492227059736),(947,3350841),(948,3383611),(949,96768768565387),(952,14020088512500852293692),(953,130307833077937),(958,3547457),(959,3187015),(960,2028448957264014187361744988487686),(961,124807925784691),(962,14647165200672710262850),(963,14020088509751536091179),(964,14942313105852063088706),(965,15052993570294320398402),(966,139104060121269),(969,1090000867968205002),(971,711649014735487006),(972,2711851),(973,7896030709701208490070),(974,3187027),(976,9150593972441799458873),(978,284755528881373903497283764246),(979,3514711),(981,1035908187906162790),(982,3383643),(983,2842911),(985,3514715),(988,716156463526002742),(989,1089951383434608754),(993,37782916796576829731733536),(994,80273610948720),(996,702641815480746012),(997,1116972981198831736),(1000,14362820694),(1001,277331515939561726010775109666),(1002,14905473674646081077292),(1004,1053922586415644778),(1005,125903880405126),(1006,15705358563),(1007,23757463651),(1008,3416435),(1009,3449203),(1013,3039575),(1014,62476231120297846563851675032787419202),(1015,8117414164280441471121),(1016,1859767),(1019,36574286124867380446691360),(1020,9334921798841869369497),(1023,15101173958),(1024,1139544861848600785),(1026,3416445),(1027,7969934802675834208404),(1031,3383667),(1035,11585118278274758623261),(1036,309521584070535900715876286496),(1053,684627416971264024),(1071,8929066404873044705419),(1090,11806208973589243494429),(1107,1139544312226742453),(1108,1053937980115337350),(1110,819735405792378934),(1112,837768498281513018),(1114,864771402066083904),(1115,539798683541831705747122258066),(1116,8633918497494601515146),(1117,6973693518110090510480),(1118,15705260122),(1120,981883686357368922),(1121,1008886590141939808),(1123,12617969311018800898073),(1125,4464634531228745654297),(1127,15101288653),(1129,1302555),(1131,29319808829440772280672285),(1133,76473708765685620539818156),(1134,23021416409797889584238392672805292368673352319022),(1135,100067235995702),(1136,129208120205527),(1137,6789163014883785252999),(1139,2332704912893443004169322554933273),(1140,15705358442),(1141,27808651550416138681237526),(1143,13960290439),(1144,9187505493132019638466),(1145,66498926812511039862808716),(1146,10671595659),(1147,111611974123661),(1149,12618090910408166268998),(1150,12618090910408166268950),(1169,127005875372078),(1197,106114483200145),(1207,623996742129880821210642079927),(1244,124806650757288),(1245,1917158),(1260,1026942225639678146),(1261,1654985),(1262,1884334),(1263,2629919),(1264,1445673074652561430),(1265,9150621011629736509529),(1266,2810231495336656468153623461982662421852160152),(1267,1117015863091658841),(1268,10551947470165694996502),(1269,15772262545),(1270,3449209),(1271,36573843362462369216593952),(1272,8264979067335235330075),(1273,8412692696941886718105),(1274,29319698112917294823981078),(1275,36574286124865180886564896),(1276,12654903332112488210463),(1277,13872496542763753201752),(1278,8486484160886587252763),(1279,2892063),(1280,309517654212968340240143351840),(1281,1589803657770385434),(1282,1035907085978312785),(1283,711647912471961630),(1284,11806461178467179749408),(1285,129207382008018),(1286,27808651491857247890653210),(1287,14430060679),(1288,599231896087867832412541731028),(1289,125358889926854),(1290,13758980294),(1291,1026937277300359313),(1292,129205167055014),(1293,1622097),(1294,981870488190722141),(1295,5132063721132041249219137427275970),(1296,86441553801713007995387935),(1297,702623118883528763),(1298,10671546515),(1299,1302675),(1300,8670739917045080899614),(1301,10671562887),(1302,12987016787981636935697),(1303,15435956331),(1304,1884267),(1305,14698463371),(1306,1008911880251637793),(1307,15101116561),(1308,11437526296992653131814),(1309,11806479192865622130736),(1310,869296994879168658),(1311,9150404801458388541468),(1312,2629947),(1313,111830250545370408986271794),(1314,309514328670813196232205615135),(1315,914316493377454108),(1316,8412728727937257545882),(1317,12876277769596593307714),(1318,851266649557827642),(1319,9334921798840996798588),(1320,123709018415257),(1321,309521584070576447957808676896),(1322,1139513522008596634),(1323,14429708441),(1324,963850593868234838),(1325,972861642084778041),(1326,13688047119174080364604),(1327,6752269523437428572296),(1328,3514721),(1329,2892097),(1330,309514329630138468605683433504),(1331,3121473),(1332,29319845736440270149992480),(1333,2842939),(1334,3416379),(1335,2580767),(1336,37783211917454912755327005),(1337,8265136760946588352608),(1338,1468213065706496006),(1339,1058448728716075162),(1340,9298028310144627409052),(1341,8412728729038447321282),(1342,9335079445721964486850),(1343,1139536065151566018),(1344,15101296845),(1345,1139536065151385753),(1346,9335079445721964413122),(1347,138554371612865),(1348,139102986444973),(1349,29319845722916825340444701),(1350,1139534415413846106),(1351,878304192523108507),(1352,14765744323),(1353,3383607),(1354,12765561280206010277917),(1355,130307900268749),(1356,19647073926779507122053142),(1357,2810167),(1358,1292563883072208918),(1359,16980418780),(1360,3449175),(1361,2810143),(1362,26599578080260235488083990),(1363,3383639),(1364,3088727),(1365,1292563883072307222),(1366,8301904128513366237320),(1367,96768768712843),(1368,106115489980589),(1369,139101174358189),(1370,1053968766440915078),(1371,9335079443522806939842),(1372,9150593984536427307062),(1373,2892119),(1374,12550660235),(1375,8301908631562834903094),(1376,1013409981985161270),(1377,1035927981598785687),(1378,16980418748),(1379,16912449583),(1380,102815008759955),(1381,1139516821147631770),(1382,846779546229497995),(1383,102815008735371),(1384,1062978718233223343),(1385,2580791),(1386,50478224155869445255217178),(1387,136902151151773),(1388,11677196305),(1389,120410952949907),(1390,127005875372207),(1391,3416411),(1392,2842967),(1393,1544785255830536218),(1394,118208171556999),(1395,12765664863547799822362),(1396,1843405),(1397,121508719665298),(1398,1062978718233125003),(1399,1884355),(1400,8154433764214355206280),(1401,15704768542),(1402,127005875364010),(1403,8486484121853924925523),(1404,8929260079443331440723),(1405,1134992872366907451),(1406,8486340029205837258813),(1407,8929061886975671803965),(1408,32947139632030936394186758),(1409,1917031),(1410,76170997623355912838668463),(1411,2810231495336656473105383619128690419745284248),(1412,1917102),(1413,846779546028163211),(1414,128657894260832),(1415,1135030266030686301),(1416,129206173802669),(1417,138554371612844),(1418,123159598211216),(1419,1116994424628682904),(1420,11745411121),(1421,3039547),(1422,3039553),(1423,118208171557017),(1424,1116998273120780461),(1425,118761685803158),(1426,1715907196183052320),(1427,37783211921949166198521888),(1428,2332704912893443004169322554933270),(1429,3039543),(1430,103366643761203),(1431,87421711728787),(1432,7651328086),(1433,7651246166),(1434,102816753819802),(1435,37783396492999085485949016),(1436,614471),(1437,846779546028187787),(1438,15704752156),(1439,8412701700842472407194),(1440,13872496542762679066649),(1441,9298275992726473170974),(1442,36574286205938771480477778),(1443,15436316700),(1444,4464548965583463874585),(1445,977373487780929670),(1446,8053899350),(1447,8053997654),(1448,14698143901),(1449,13959880839),(1450,13651153631026661179442),(1451,8265127720761850642528),(1452,1053944579131490442),(1453,32039338462675541940060166),(1454,1116998270905163831),(1455,1445688469694529562),(1456,106114617491601),(1457,118208171557011),(1458,129207314866311),(1459,100615985512595),(1460,16242229475),(1461,3121467),(1463,15772205195),(1464,129207784136843),(1465,15772377286),(1466,11744403495),(1467,129205167063215),(1468,139102985822269),(1469,18136064262251954405949466),(1470,116009148301459),(1471,7084261359569871495198),(1472,16710811702),(1473,1116999922856960055),(1474,13651108582383788974135),(1475,1585375926995877920),(1476,123708816728209),(1477,1134992875521056829),(1478,76472970792326687528386754),(1479,309519768837001462063827255318),(1480,68916704763853643288092819),(1481,990912328639144083),(1482,9335079442423026958538),(1483,139104060407989),(1484,136355146301543),(1485,842270998598623371),(1486,12685009069),(1487,11745444009),(1488,1139544860908757149),(1489,96218408771723),(1490,1053944579131490459),(1491,11585073225236054728730),(1492,14429708423),(1493,869287646546985096),(1494,96218610188433),(1495,1134992874514653275),(1496,14698438810),(1497,1026944424797208770),(1498,1040455769877454919),(1499,1139544860908855483),(1500,711652309847171095),(1501,15503851721),(1502,15503909066),(1503,1585388571379564576),(1504,96768768598155),(1505,8412710712439907877058),(1506,864790646137094288),(1507,9039931536143424225474),(1508,8412728726839155589314),(1509,7084401006900703273116),(1510,9187505493132019597506),(1511,8412728726287990104209),(1512,8412728729038447247554),(1513,13872496542762007986201),(1514,13959913611),(1515,129204361674891),(1516,14564327625),(1517,12953493680),(1518,106115020210320),(1519,9150454358654328406168),(1520,14698143883),(1521,15101264077),(1522,1117016417008984216),(1523,10671579283),(1524,12953518253),(1525,15101296841),(1526,139104060383445),(1527,11812519982),(1528,13288824971),(1529,129207314809030),(1530,1139544861244612796),(1531,819750800297426998),(1532,13024194045784655093786),(1533,106114617524369),(1534,564566551271195428713596698780),(1535,120410617782426),(1536,10551929440923711389721),(1537,133056142303399),(1538,27808651491856696322809878),(1539,1292566082363932698),(1540,11806479192865420607517),(1541,986391685037965471),(1542,16308748318),(1543,29319698144468883111936022),(1544,8412728726838417309849),(1545,134702725243050),(1546,26599578080272879938953242),(1547,10551803340134145040406),(1548,5829873772406635765784),(1549,1425515),(1550,29319845736440270149648410),(1551,2039982),(1552,900821639964467334),(1553,26296202859679909463449626),(1554,1139539913509396685),(1555,139103993348301),(1556,12550660253),(1557,129207784259723),(1558,1544765462205054998),(1559,16926990841650492131721238),(1560,106115221495953),(1561,139101174431901),(1562,1058448728715903115),(1563,106115422945437),(1564,130307833036971),(1565,13556654151),(1566,138554170458236),(1567,1544764912113598486),(1568,10551929453568162258970),(1569,130307229155533),(1570,2515308503280075497729613917339700),(1571,10588976081698453446681),(1572,29319845722928921511723030),(1573,15772287115),(1574,123615100291544634567647238),(1575,129758143275051),(1576,27506309415048039130251290),(1577,8670996659067816616130),(1578,8670996659067816575170),(1579,1058469622188753101),(1580,114859759342597481028821024),(1581,12765561280205473407007),(1582,37781330205425513064038426),(1583,122407096840658888262115334),(1584,599229175598864247485581377675),(1585,11437373169657520209951),(1586,12282224793),(1587,1697892797673570336),(1588,36573843362462369485094944),(1589,8412728729037172129949),(1590,106114683740217),(1591,15101239504),(1592,1058469622188777682),(1593,869297544366366874),(1594,1418702609883824188),(1595,1094478076094881962),(1596,981886983818403975),(1597,12214255663),(1598,37783396492986989851140125),(1599,12215238710),(1600,2810223327396775874273482198655050101507833888),(1601,1292583676697788442),(1602,1042471548207216034318083653688),(1603,104576400452743212436971546),(1604,940939013525403965817992208413),(1605,1292568831210225696),(1606,262466260686238046720335421446),(1607,1540342129074257942),(1608,284744042757759830836367278102),(1609,1139544860908806301),(1610,1135036313882042570),(1611,1135036313882026188),(1612,1761454),(1613,102816485294234),(1614,12618009843415447429145),(1615,12953518141),(1616,128658296979510),(1617,849303339624973870246088081440),(1618,277331515939597768003812868140),(1619,13651113095330674655303),(1620,12282224775),(1621,111611101757579),(1622,15436529718),(1623,1855591904638074912),(1624,7626953570371634206016490371997718),(1625,10551929440373620023313),(1626,819754099772031030),(1627,12765709898993713274909),(1628,9335169527061367455956),(1629,986394433816969373),(1630,9335079443521531822237),(1631,9335169527061367455961),(1632,111838699131638170830815282),(1633,15704965174),(1634,15101296785),(1635,981904030141407378),(1636,106114684625049),(1637,222108463186019),(1638,129208120172683),(1639,8412584596254762442891),(1640,1715924790516842528),(1641,299610809352780439751368302624),(1642,1058466873409495179),(1643,1026942225639629000),(1644,1089975025887764626),(1645,73146911988722182323912850),(1646,8929066404872709161106),(1647,14020088509750865256508),(1648,1058449279075721355),(1649,8929215044004330766538),(1650,8929282601297611768013),(1651,8412710713539151020189),(1652,2150183021712667094620374800023562),(1653,29319808829438023770046493),(1654,1414215499172503594),(1655,470969905621178990970151087914569603039238),(1656,11806479192865622130720),(1657,1094495670428213395),(1658,11806479192865622065184),(1659,1139539913106481325),(1660,14462706746241732370438),(1661,8929070911221921120426),(1662,1139539913106366621),(1663,7969817691493336531089),(1664,41875590779867242140325605497897672736),(1665,1058449279075868826),(1666,1589821252104175642),(1667,106114214731921),(1668,86441553675610017862246425),(1669,130306826453197),(1670,1139516821147656367),(1671,792728652710289544),(1673,127006949105834),(1674,9298249013467222335702),(1675,15772377296),(1676,129207314882773),(1677,1089994819580379341),(1678,8670987639222433071242),(1679,106115490029721),(1680,1139544861915488429),(1681,1035927981598785670),(1682,1089992070801309901),(1683,1026944423589068935),(1684,103375185313602399407587400),(1685,93696068076206599713513494),(1686,8671005642625087791238),(1687,127007553306825),(1688,931027628072796158036596424736),(1689,64383048328715367900954771),(1690,13624402059),(1691,8265136760399987286172),(1692,8296297843674519892463142905856032),(1693,13288857739),(1694,12987052816778589241376),(1695,106398090135931332912742422),(1696,15503802503),(1697,1139544860908757171),(1698,12987070831177367224400),(1699,106115020071065),(1700,869294795520090166),(1701,106115221594269),(1702,7121294492848293650486),(1703,96218878656657),(1705,1040428282691272873),(1706,7121294495598012334134),(1707,103366643761299),(1708,66498447057536491931697290),(1709,869296444452053046),(1710,8523422699330777702594),(1711,11745443879),(1712,711654512695975969),(1713,1396207697397170198),(1714,1103514961828012178),(1715,19647258443765338347929626),(1716,67707778714526292569571424),(1717,873796744135131270),(1718,70730646787499311108415622),(1719,9298167906338033598497),(1720,8633913996643820191879),(1721,873794544776331398),(1722,195),(1723,87421711728779),(1724,8043465016613079097377),(1725,8265109706362737213536),(1726,14429708435),(1727,11806208973588706598929),(1728,138554371711148),(1729,968361341193633816),(1730,129207784661162),(1731,111829918476942290041921591),(1732,129204025663563),(1733,102815948292142),(1734,11437499272096421175334),(1735,1089933788496666641),(1736,120410684514451),(1737,100615985381462),(1738,963870386017198219),(1739,1089992620221554834),(1740,8412728729037776109725),(1741,8412728729038245871773),(1742,9335174022963675209922),(1743,68915929865478614002499718),(1744,12617969311018801094687),(1745,837756402579759239),(1746,15436914801),(1747,1884389),(1748,837756402579406875),(1749,12987070831177165439005),(1750,12885426223),(1751,8929021365024385925136),(1752,1089970077414260850),(1753,8412584591307564245127),(1754,986391134678106271),(1755,120407194804371),(1756,8412526042313250930856),(1757,846779545692659851),(1758,133055739748507),(1759,810742502202261534),(1760,15705047104),(1761,864790096045736000),(1762,133056612319346),(1763,7084391984856363483200),(1764,102816082665626),(1765,102816753819818),(1766,101716571013289),(1767,76473487157030168680571050),(1768,995415378779332754),(1769,7969898747490334834823),(1770,837765749569536138),(1771,1139539913509036205),(1772,101716638163113),(1773,8264857502583775559738),(1774,6420169582762187407393),(1775,118208171581587),(1776,1013422628717961364),(1777,118210050646163),(1778,8080642281020750913695),(1779,9187505475537685807239),(1780,118209782210714),(1781,1135030815786868892),(1782,9298172442927037055132),(1783,6494028618853308776584),(1784,1139544861848338604),(1785,76473560948512811589664939),(1786,129207717552273),(1787,127005338452103),(1788,1058470170803527855),(1789,1058448728514551943),(1790,1058448728514617479),(1791,1135028616763613340),(1792,136902151110825),(1793,128657893761120),(1794,127005405601927),(1795,8412728724089973784721),(1796,96768768532615),(1797,7969898747490334834833),(1798,981870488190181403),(1799,1139516821147680944),(1800,128653464494110),(1801,9335174003719671251113),(1802,86871083188271),(1803,990912328639144093),(1804,86742604520875811462660118),(1805,10603585566),(1806,11678236702),(1807,15101149329),(1808,106114617548970),(1809,9150404799260976144438),(1810,136355079921832),(1811,1117015867252736089),(1812,1670904189016703036),(1813,106115154436265),(1814,8634085150470546735193),(1815,8929233021562488823895),(1816,1139516820946280621),(1817,941344690761965702),(1818,129204428857517),(1819,7121294485151041167390),(1820,129204428857483),(1821,9187347845151808798750),(1822,127004197142558),(1823,34760233285634986286137366),(1824,8634112174271495225478),(1825,10551785325185745502233),(1826,91819019944070),(1827,58639839069350577686372486),(1828,1121502422637977753),(1829,896308694488260742),(1830,7121262966551994310710),(1831,8412728728488557338818),(1832,8412728725739174199490),(1833,7969822201690302128264),(1834,37783211921949165929889821),(1835,1139534415481356435),(1836,106390084321065885076029457),(1837,11208482951),(1838,120410617364573),(1839,1058471271456063642),(1840,68613661539609205741576364),(1841,12987052816778924843040),(1842,7121276478999942758446),(1843,9298010295745849450652),(1844,100615985537171),(1845,62871484833978003927744538),(1846,7084252339176946802713),(1847,8412728726838685819080),(1848,106114684674221),(1849,76471679385112646035685406),(1850,7158160955549053804682),(1851,8080588237275466612874),(1852,114852565094406981989916701),(1853,15772377289),(1854,1026926829993599151),(1855,8486371567602402451558),(1857,1116991675178483832),(1858,1058472370631696518),(1859,129208053055627),(1860,846818694760842776950768074774),(1861,963817603619627039),(1862,8043492070650799120522),(1863,103366643605651),(1864,13651113095330339184727),(1865,1026919682631073959),(1866,1135040155125457008),(1867,8929206002164486258781),(1868,869298094524981417),(1869,65893947393870761792094364),(1870,13872496542763753201720),(1871,1089995916138832007),(1872,12987016787981905428497),(1873,133056142327975),(1874,100617126535303),(1875,103367622207080622914215958),(1876,626472622319213121990771024044),(1877,1544798451580682290),(1878,846779546565165203),(1879,1135036313881682090),(1880,100617059377297),(1881,8671010152272834715817),(1882,126454441320478),(1883,1013428676367556761),(1884,11437499272096421175318),(1885,8375664084311025746090),(1886,810742502202212376),(1887,1053941280395296874),(1888,846779546028318867),(1889,1026919682631098536),(1890,15705358383),(1891,15705358510),(1892,981870484633411611),(1894,126456320319546),(1895,1139516821147631786),(1896,1035908187906162735),(1897,1139544861982597307),(1898,1425521),(1899,963853886832238615),(1900,564568365803622983227350941789),(1901,1008905284121591904),(1902,47153494062834282639663137),(1903,702645114417979425),(1904,66498447197157976588845200),(1905,711654509138894875),(1906,6862891406993494630427),(1908,963870386016215063),(1909,1008885483583037465),(1910,477896845173195353846318374943),(1911,12987052816778924785689),(1912,1035926881885814886),(1913,139101174423733),(1914,11437373169657520111647),(1915,309519770017737215563647942678),(1916,129205167055017),(1917,1058448729051619463),(1918,11806425149670160719904),(1919,87421510426759),(1920,11806208974138932191257),(1921,1135036313881665706),(1922,123617129618052973334986786),(1923,15705309280),(1924,15033172015),(1925,15033811040),(1926,5111721883152100232445456947511441),(1927,15033229408),(1928,10671562899),(1929,8486213926217247629345),(1930,106115489980561),(1931,9150688561780017922200),(1932,106115489964177),(1933,10200932376),(1934,931007081019916737689854804024),(1935,11678187544),(1936,10671538203),(1937,1089950282311655455),(1938,11812552750),(1939,11409891374),(1940,963865988373282902),(1941,122408351372412926619615298),(1942,15772377169),(1943,9335061411529963667552),(1944,123315045737123898500644930),(1945,846779546430816403),(1946,7896048723000072126550),(1947,6936682921528617214091),(1948,1765467133854670854),(1949,2069053383298060412922936460328966),(1950,16643981359),(1951,1441187618644877344),(1952,8634116660276319305863),(1953,7651336278),(1954,9150404794861318774800),(1955,12482723887),(1956,136354877866097),(1957,2398346977998631338010),(1958,11745443889),(1959,8043744286519219970071),(1960,393702715667657787947958591520),(1961,1058472917770395787),(1962,1058470170803429515),(1963,7896075762190894997590),(1964,7896075754493575372886),(1965,8412728726838752854169),(1966,127005405601961),(1967,544755279439176704206725947536),(1968,8412728727937928937625),(1969,936861432972189832),(1970,8117436690526526218394),(1971,133605024997462),(1972,1116954284601581623),(1973,6789217056979600720008),(1974,7121240444704224657556),(1975,8412728728487684751513),(1976,981871590655615111),(1977,1062978719843836077),(1978,1103507265045233832),(1979,981886983952621703),(1980,8412728728488490205378),(1981,12765583798204147130397),(1982,1134968685258842203),(1983,9335043392731394293913),(1984,8264983604474263158880),(1985,995412625906122888),(1986,1094478076094881946),(1987,6973711525362110013470),(1988,74960116241692341310070841),(1989,7969952807728763314312),(1990,810742502202245148),(1991,98967590600816),(1992,111829881506892948957519927),(1993,9298212975316300472413),(1994,1396207703839670327),(1995,7084252339176946802719),(1996,7084252339178893434944),(1997,58035339130936131205513280),(1998,1026919682966642856),(1999,6862891410292029530143),(2000,68915892990005414580166795),(2001,1139544861848379573),(2002,139101174407321),(2003,1876075),(2004,10551974491763392094230),(2005,80273610948711),(2006,126453636219014),(2007,8264843959342521901073),(2008,80273610948655),(2009,106115422855313),(2010,864774698855833633),(2011,864774697848676383),(2012,711652310518341665),(2013,711654513232846881),(2014,76472970675220451356410024),(2015,7895891089862395871265),(2016,810742502202146832),(2017,54408008319310178454085665),(2018,139101174341777),(2019,136902151053457),(2020,711652313672720417),(2021,8486186877131357364311),(2022,702645112270495777),(2023,846779545692659869),(2024,73147133381172415805235314),(2025,8670987648568281907338),(2026,8043649714780571410522),(2027,284753715345052498618726211606),(2028,1499310),(2029,1499183),(2030,9298140900131283918875),(2031,1916975),(2032,136355146301553),(2033,1884207),(2034,869287647083896972),(2035,869297544768921628),(2036,86446239585456102966550550),(2037,71032730740514567887077510),(2038,869297544769175709),(2039,963853890657984601),(2040,7895909108658951888924),(2041,702645111263453217),(2042,1035945572442398854),(2043,6494010602255776055430),(2044,6862873421734660751393),(2045,943346884221665707694387560535),(2046,16241279023),(2047,8043492068451037167649),(2048,5829873772406635765791),(2049,711654510547968025),(2050,9150454359204419666040),(2051,8412728721890614984857),(2052,8412728727937257513105),(2053,869295895300407453),(2054,9298226495469085237418),(2055,8634040080387332194393),(2056,8486484144393913065499),(2057,139103322202320),(2058,106114751733806),(2059,7158178974346951868550),(2060,16644915320),(2061,15436873824),(2062,1917111),(2063,41875590779867242398598036928340877344),(2064,16644882552),(2065,8265105217604838694970),(2066,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577098,get4 s2577098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35844138faf112d 0x2db45b48c8096db 0x43c4dd90210c4e 0xda41f783dd1176) (w 0xb7416a86bd13ca 0x2f6c73383f093cb 0x196c73f49e593ca 0xf2c688cf8f1903)) (q (w 0x27941b183ef1aa3 0x39fe35e82d505b2 0x1a9e6a38c810d4d 0x320632d89a71b71) (w 0xf3c1b38f8f0d7a 0x39fc5ed83f107e6 0x3f6c32b896f13ca 0x2da45838fd892df))) (q (q (w 0xb6468849e58d7a 0x3f6435e82950772 0x27964f2836907de 0x3a0c35e8b050c89) (w 0xda41b38e651cc2 0x2f6c1f883f30776 0x35ca322cfdb13ca 0x32a45778a271d0e)) (q (w 0x3f6c32b86bd1376 0xfbc16c82dd11ba 0x3f6c32b86bd06c6 0xb641b183ef1aa2) (w 0x3f6c32b86bd05aa 0x237674389ba86c7 0x54a4f2c65b0f8a 0x26ea582c5dd1c66)))) (q (q (q (w 0x27943d5801118aa 0x44c582854f0aaa 0x86419788bb0212 0xb5416e82d907ba) (w 0x25bc353836907de 0x191432b86bd05b2 0xd8c1b483ef1fb6 0xd9c6408f8e86c7)) (q (w 0xda41e78e6686d3 0x2f6c7ed86450cae 0x1af41b183f307e2 0xf3c55843638d72) (w 0xf76766892c86d3 0x21c2322d00310a5 0x1afc1b146a7839a 0x22ee12e838886c7))) (q (q (w 0x25be497865b1255 0x27444f2c65b1385 0x2c1e16a8e349563 0x32061e782d507d9) (w 0x3bc2688c583166d 0x55c1c34d518cb6 0x39e2732c3af1cc3 0x78440a4e678b16)) (q (w 0x30668008c1910b6 0x26726a8cd511f1d 0x39e64e7897d0a5a 0xfca73fd0231265) (w 0x38ac6a84e8185b2 0x3f641b18ef31566 0x38ae10e8b5886c7 0x3b2e7718ec91129))))) (q (q (q (q (w 0x176c1f887730dd5 0xd8a3b9c5b107a6 0x7742de43638d7a 0x3b3617083ea8b7b) (w 0x337a773c2671d85 0x8043124ef39ff6 0xadc1488ff69f5f 0x3edc7dc888c9ff7)) (q (w 0x250c32d8946a003 0x409e1388f02a007 0x40ae5b490299376 0x2772816c29d1aad) (w 0xe94779502ba056 0x26f474a89cd131e 0x28c468a901f13a2 0x389c4b790031376))) (q (q (w 0xd8c3e88b690b86 0x7c44204ef3a056 0x196c427501f923a 0x3ed480181f12057) (w 0x1afc35c83631de6 0x126414c8b129de7 0x9cc23482b70c7e 0x40c632d87aaa05f)) (q (w 0x25e2370cb710dc1 0x9c432084651a02 0x2da44dd8a310cb6 0x3ad2680c9dd0d7e) (w 0x3bcc68081df18ca 0x1b82680c3632006 0x40b43e246e184de 0x1b84138863b0c4a)))) (q (q (q (w 0x77c632889e8dc3 0x1b8637089ba9de7 0x34065b489dd1a02 0x14b432d86bf12f1) (w 0x2da468089dd0dc2 0x11942b846e18d72 0x15f42c1898b1a03 0x270c4df9031166e)) (q (w 0x27744dd865b205e 0x160c6688cdea05b 0x119464a857099a3 0x21ec734889e992b) (w 0x263c66881eb03be 0x26ec81787c5192a 0x40b44e88e95074a 0x27745b4896f2006))) (q (q (w 0x1f42816c3630dc2 0x40ce29690318d7e 0x1bba370c6e1205a 0x1ae4370502d88ca) (w 0x40d66ba8d728dc3 0x74c43381751f35 0x8026e3cdc7111a 0x3e6e1cc839705fe)) (q (w 0x40de0bf81710f91 0x15dc25e857d1891 0xf540094c498af6 0x12c65e83d70372) (w 0x22321ebc0dd0092 0x13a43a74f979f2e 0x287281cc5650ac6 0xaea81dc18102da)))))) (q (q (q (q (q (w 0x3a144dd43438686 0x30ae61589ba9d0b 0x1dd43c583591a71 0x7044fa8725094a) (w 0x193c04e84ba86b3 0xadc24c89db00e6 0x26ec13984690c7e 0x1afc7424d398b86)) (q (w 0x9c417f839a9d0b 0x16042bf8358a07b 0x11944c58165180a 0x226c1af86ef08b6) (w 0x3bc0848117109e 0x26944ae88c91376 0x1eb465741098cb6 0x45e6288567083e))) (q (q (w 0x45a1acc6b915f1 0xd6408bc6ef08b6 0x2be632d898b02ca 0x4240e5889b1cbe) (w 0x269c4a18aef0fa2 0x26ec81e896f0cb6 0x1df44f68d308213 0x27ba628c7c70f82)) (q (w 0x31442e786710cda 0x40cc35f810893df 0xd8c4dd8fad207a 0x24ea084ce8513ba) (w 0xd6460e4c519f32 0xd664c589790a5a 0x262c43b85850d7e 0x5540c481750cb6)))) (q (q (q (w 0x32be0848e851f5a 0x21dc0b68af91135 0x5544c583590b0a 0x24ac0848fad2066) (w 0x3a14657865b12f2 0x42481689ba8213 0x77c42d41098d7e 0x15d21accf9703d6)) (q (w 0x77c44d492b8b4e 0x32be32d8af99286 0x2d2e0a68b4b0291 0x1eac0f58e6910ed) (w 0x424742865b1286 0x77c3cb4d3186c6 0xd646e381751cd3 0x39a673488b49b8f))) (q (q (w 0x4241b18d31195d 0x34e45b387c48213 0x2d9e08489dd0dc2 0xe8c5a48c6510a5) (w 0x614497887b143a 0x2d264a3818302de 0x172c1d182bd17f1 0x40cc497887b1516)) (q (w 0x1f140bf816d2076 0x2d9c0aa89471692 0x2a2e08489dd06c6 0x1f144ee903d1375) (w 0x1ae44e64b498212 0x25f408b8b678986 0x227c4c786bf02ca 0x45e084892f1516))))) (q (q (q (q (w 0x1f1400a89af1cbe 0x42469c8b491376 0x39e2545c6e113ba 0x170c5458b498d7e) (w 0x2da46154a8b8212 0x34c635f897c97f3 0x263c50e8c1d16ce 0x45c0aa81750312)) (q (w 0x3a143e285c31692 0x2e3208bc1091516 0x45c4dd846513b6 0x3a143e2801501a2) (w 0x2a2c08489af0dc2 0x45c7798fb4822f 0x40841b18109128e 0x5fc0c187ca8213))) (q (q (w 0x19042008202822f 0x80e81e82710736 0x3bc2370cb0b1f35 0xc9c6a14a8b8cbe) (w 0x2d261d183889617 0x294a5b3ca911fd5 0x384444d4d39875e 0x38460ef8dc29a87)) (q (w 0x371e1ac81791b8d 0x1bcc43381e9103d 0x22640ef89408de7 0x34742188b689d0b) (w 0x3476002846516e6 0x3bce6628483040d 0x2abe73e8aaf001d 0x3186006818b18c1)))) (q (q (q (w 0x3e5e1ff84010929 0x15145e4848b197d 0x2c9659286da8917 0x315a58dcb1b174d) (w 0x2e9a28acbc90a2a 0x119c6304cbf873a 0x1a765dc869c98c3 0x20425dcce9b0c81)) (q (w 0x135462b4f9983ce 0x14fc54f8a1f1792 0x315e6f2839a8a7f 0x37960f181ed1025) (w 0x214a7cccf99106d 0x3eba7cdc82f03da 0x1a345934faf8416 0x8147d74feb876e))) (q (q (w 0x29c14b80869f5f 0x60c3e2502d8146 0x2f2453f503382fe 0x40f61378d22a077) (w 0x40fe51381290391 0xfcc1f88b1708b1 0x26bc4b3841c88b3 0x410e0198616a083)) (q (w 0x24026f2cde51f31 0xd5c4284b5d96ba 0x41165ac86569f33 0x411e0ed81d11025) (w 0x158a824cb610cad 0x27a43d7904b82ca 0x212c7758896a09b 0x3bb476d4eeb9f92))))))) (q (q (q (q (q (q (w 0x266c0ef89449ddb 0x22540ef893a9f93 0x41467e4889ca09f 0x219c42181cd1119) (w 0x41560eb8836a0a7 0x21426bccd791275 0x35aa82bc94503e2 0x75c49b5059823a)) (q (w 0x3c0407989e0a0b7 0x104420985b693c3 0x417682789849e03 0x20aa82fc4b90bb9) (w 0x74482a506185a2 0x3a061ba8e80a0ab 0x225a82bd0571335 0xd6449e887103a2))) (q (q (w 0x2a7654e81c0a0c7 0x419606e810b0295 0x5a69bc4111a6d 0x341c7c65067839e) (w 0x3baa834cfa51566 0x288c4a3506b9e2a 0x41b627683e69447 0x41be4968659125d)) (q (w 0x415441c81e310b5 0x5647215053a0a6 0x367e0048d9ea0e3 0x1772839c171163d) (w 0x93c2fb50758a8e 0x5e40ba8204a0ef 0x3fb61ba8feca0f3 0x205283dc26f0401)))) (q (q (q (w 0xf9a83ec85b03ce 0x7ac4ce4f4d9e9a 0x77c451507f90f6 0x77c44450819342) (w 0x2f745ef50839216 0xefc45b8ece97bb 0x411e823907c916f 0x399e7338b6b102d)) (q (w 0x2dae1c38b6b0ee1 0x1a76774869d1111 0x144a774c15b1419 0x2a3c5d8507d9546) (w 0x421e5358a94a10b 0x3b960e089e91dc9 0x383c1df837119f5 0xdc45628ee6a113))) (q (q (w 0x383c1df8e132112 0x2ee61388bb89c1f 0x72408e81190f75 0x2d444c84e1391ea) (w 0x3b9e2c8858310fa 0xf9477e82bd1245 0x3bf61398af49247 0x20c2844ccbd0379)) (q (w 0x2f43c0508b8142 0x2bc3c0508d89ce 0x5b43dd40af89de 0x21f46bb8a2b038a) (w 0x22840f8885503d6 0x23d43dd44ef83be 0x13bc083810d0f03 0x7ac450885510fa))))) (q (q (q (q (w 0x1eea277c1df03e2 0x2f7a847c10d020e 0x3f141e98de70132 0x15f477389d51866) (w 0x21540f788311366 0x6f404e86ce9dcf 0x2f7c32d832b137e 0x30cc7e28de707e2)) (q (w 0x1ef26f3c9cd1366 0x1274777845b04c2 0x196c4df86cf093e 0x3c6456b8db084c3) (w 0x275413089d31f8e 0x264442a89cd1bce 0x9860e38b5102aa 0xf2c0d48bab1b61))) (q (q (w 0x197447c41a9879e 0x2846f3c2dd1757 0x6a413089cd0356 0x46c01680351dce) (w 0x13bc4a487bb038e 0x423c42a81ef1062 0x2eaa130ca2511ea 0x1b44e68de7056e)) (q (w 0x2154418908f038e 0x98443e81e503d2 0xfca130c4ef1292 0x25246d780a1027a) (w 0xb846d84a259062 0x4ec07280a117d2 0x3ff447c4de78272 0x215403c8a251dcf)))) (q (q (q (w 0xdbc6d84a259062 0xb7c17081531ddf 0x28c05081bd13b2 0x42464b589b31bce) (w 0x65e2af8fe7032d 0xcd427e8c330d49 0x65c4c8817d061a 0x36c41b7837302a6)) (q (w 0x1f40d4896b05c2 0x65e43e81a300fe 0xfac849c3751ddd 0x6a4848807d032e) (w 0x28943dd8113005a 0x20c442a89490192 0x424c1f9419790fa 0x30cc78641a980fa))) (q (q (w 0xc32512c87d0b86 0x1a9419a80cb1fce 0x6e427d8a250b4e 0xf2c1b98e531fb6) (w 0x26c47c8db101ca 0x424c0d482dd05c2 0x21f44b5807d00fe 0xf2c7f28db08353)) (q (w 0x6a46f381b5079e 0x2154418819710fa 0x22840ec81dd03a6 0x65e277894904c2) (w 0x424c0728c311b61 0x1247e841a992b6 0x424c0d48149036a 0x3b346d841a992b6)))))) (q (q (q (q (q (w 0x424c07281af04c3 0x26c8058db0861b 0x6a418681490092 0x20c443e895b2126) (w 0x71445081dd03a6 0x6a60cb84ef1292 0x5240248d471b61 0x394130430da126)) (q (w 0x696849830d034a 0x9860a589d90151 0x20c443e895b0349 0x13bc4a481dd03a6) (w 0x22820d2c1a9032e 0x65c0d281a98392 0x21540ec81a8834b 0x28a0cbc197034a))) (q (q (w 0x2740de41a58356 0x65c662899e8353 0x31ac2248a368357 0x65c4cf8bcf0356) (w 0x31aa0d5c9b312d6 0x25ac4d985db17b2 0x39f2186c197133e 0x4a47708e090796)) (q (w 0x384c51381c909fe 0x23c4256819306c6 0x267c32e865706d2 0x20c40ea88a1032e) (w 0xc344ec88550356 0x6ae4e689b312d6 0x6ac186cd9b0bb1 0x65c4cf896b1366)))) (q (q (q (w 0x25ac4d98ef28357 0x7844188197133e 0x6ae42a81ab10fa 0xdce0a6810d1609) (w 0x85432e8aaf0cad 0x26cc0e4908f041e 0x30d2277c9cd0356 0x1cbc10446a58306)) (q (w 0x25419f81f506aa 0x23e4171825f03f6 0xba446a89691362 0x7d620f87fe812b) (w 0x1b7c4018aa70a22 0xcfc1aa8ce90506 0x2c1410e85251822 0x25415082dd0576))) (q (q (w 0x1c141c4838705d2 0x26c44b589b30ec2 0x65c4cf83df11aa 0x3bc84981bf025e) (w 0x25fc0878917021a 0x44484789d500aa 0xaea04ac6270356 0x190c32b863d1d46)) (q (w 0x25440686df0cba 0x2644108832f0b16 0x1b40c2887d14f2 0x71c0aa806f02de) (w 0xe741f986a51262 0x424c1f7810719b2 0x27544e6810f09de 0x271a04ac1ab211e))))) (q (q (q (q (w 0x273404a810f8cb2 0x25ac4d989d31506 0x2560d58197133e 0x2bc4575809f06e5) (w 0x155c2ec85dd1d6e 0xfbc1f98107012a 0x267c0d584ef2126 0x264204ac1c9032e)) (q (w 0x6cc540409f82ca 0x30440a481cf10fa 0xb8475b82531062 0x22840d5896b1366) (w 0x267c1f783f3012a 0x36bc5d541b3832e 0xf2c0fdc87d039e 0xfbc14a81b31b62))) (q (q (w 0x22844e683df07e6 0x73c43e41b3812a 0xfa416f8de11062 0x25ac4d98c112126) (w 0x6ac0a28197133e 0x20c4130866e84bf 0xa6c1e7887d039e 0x5140a3825f07e2)) (q (w 0x65c4cf896b1366 0x6cc84980951142 0x81c41841478356 0x22841e7887d039e) (w 0x73c6cc887c84bf 0x97c1f882df1062 0x424c0a385d90bba 0x267c4b589b30366)))) (q (q (q (w 0x25445081ab032e 0xb7c79188f8828f 0x424c04a88a105aa 0x73c84541b38356) (w 0xfc414d83cf10fa 0x6ac849813d0366 0x51e0a380951142 0x22844e683df03f5)) (q (w 0x2560a383f3012a 0x3adc60885af1501 0xa5404a8d471b62 0x26cc0a383f307de) (w 0x6ac0cb899f12d6 0x31ac2588a50812b 0x25ac4d981e710fa 0x2544a48197133e))) (q (q (w 0x4fc10341479062 0x71c0e4908f00ce 0x51c0cb899f096a 0x7443a5887c827f) (w 0x25ac4d9813f1142 0x2544a48197133e 0x26cc337413f828e 0x4fc0cb899f12d6)) (q (w 0x51e0e388a0827f 0x252409f883103b6 0x28ac3dd41ab812a 0x21f40d5816d02de) (w 0x20c40ed88a103ce 0x4fe04a8949027e 0x71c0648e090f75 0x21540eb88a10392)))))))) (q (q (q (q (q (q (q (w 0x2544a482bd027e 0x6ac16288f88357 0x417a0d5c0951292 0x31ac0d9ce0717b2) (w 0x267c4b589b30b56 0x21f40f68831032e 0x252409f885503c6 0xf5429e41fb812a)) (q (w 0x2d7c51d425f8b62 0x36c412f89d5074a 0xaec6ea82db04ba 0x245c0198e09069e) (w 0x39d449881550f76 0x72461481c70192 0x26cc0d58ffd0cae 0x20c40f1887d12d6))) (q (q (w 0x21540eb88a103da 0x267c04a8949027e 0x5bc0db41ab832e 0x13fc0d5825f80f2) (w 0x2f3c0fd85db1c0e 0x78c450883110fa 0x4fc42a81d703da 0x65c4cf80951292)) (q (w 0x195a04ac96b1366 0x2eec542413f9df2 0x11342248bf2832f 0x7ee47e893a8357) (w 0x2f4a14dc26f0685 0xb16753868d1552 0x22d2174c68d17a5 0x308a1a1c11d0232)))) (q (q (q (w 0x1136178837382ae 0x1442277c2f11845 0x130c2b344ff9536 0x18f619486e88a7b) (w 0x361a397c7eb0a25 0x1ebc2b347eb9636 0x23e60aa85628fff 0x33ea0cbcf97032d)) (q (w 0xbc44974a259b96 0x14cc525859494f3 0x165615d86568a67 0x179e34487f10bcd) (w 0x292e42180f71201 0xa0e14482830711 0x2dea144c4ed16b9 0x2a8c0e04a8185e2))) (q (q (w 0x15dc25e81550a1e 0x1762242c4851a16 0xbc41a04aa38b62 0x1c2e82f870a955f) (w 0x2bae0088015002d 0x266a58dc6b112a1 0x24925aec9990cbe 0x27825afcfe91dca)) (q (w 0x9c47a649e183ae 0x231e29a88c696f7 0xe2a19ac3d50669 0x1e641324b7596ea) (w 0x194239879988ba 0xe1c825856704fe 0x1f9438287b30716 0x2eae0b2867f0fce))))) (q (q (q (q (w 0x30025ddc26b1a9d 0xbf474f4bd983ae 0x2dec32b4c319432 0x342e232857a986b) (w 0x78449c8d1f108d 0x30a44494d4f83ce 0x2af452c4de790da 0x224c5648a2b157b)) (q (w 0xcdc5c083629c27 0xb7401d4b81804e 0x71c449403b97b6 0xfc41de886d039a) (w 0xb841f98375108e 0x2e047d9803b0e6e 0x60c04380a09d3f 0x25cc4498be51d3e))) (q (q (w 0x21b442381e5039a 0xfcc1de837504ae 0x1cdc1708e0107e2 0xee5c08fb30076) (w 0x78c0e88e13108d 0x21e01d89390fa2 0x21c4368c290fa1 0x2e0602080a2810f)) (q (w 0x24e40438e8b1125 0x1cec1da403b8076 0x7a443681dd1126 0xec4b98fbf1046) (w 0x3efc0ee88931456 0x21e01d882312e6 0x9c1de88f3186d 0xb1c2ed848d06c6)))) (q (q (q (w 0x25dc4a885571822 0x3ca2163c199010e 0x224c0ed89391eb2 0xed601d88231456) (w 0x21b40e78a2b1125 0xed601d8823076a 0x224c6148d93004d 0x211c0f081d510da)) (q (w 0xec4118005076a 0x7843cd886c876b 0xec4118aad108e 0xfcc12983b5010e) (w 0xb1c75b436786ce 0x73c0ea886d108e 0xec41183671126 0x31944234087810e))) (q (q (w 0x21b40e781e11126 0xec41180871eae 0x21c1b58362810f 0x21b47e78892810f) (w 0x211c7ce81e103aa 0x208c4bb837906e2 0x94404380270076 0x2962163c3f107de)) (q (w 0x9c1da8ac91b76 0x21b479a839886cf 0x3e741b38893039e 0xec411897717be) (w 0x9440438027076a 0xb1e16383f107de 0x224c0e284910251 0x211c43681d51e6a)))))) (q (q (q (q (q (w 0xfbc163836f1a9e 0x9c1da803b1046 0x2b2455e42c7810e 0x73c0f08893108e) (w 0x9c16383bd10da 0xed401d8823010e 0x79c0ed8de6810f 0x208c04387d11272)) (q (w 0x44c52f403b8076 0x160c2e54087808a 0x8ae1158656858f 0x3aa1b3c375186d) (w 0xef41cc40eb8a06 0xed61338e2086d7 0x1e6e1dc83bb0e6d 0x3572124c2491431))) (q (q (w 0x285c24c849b08be 0x211e2128bf29047 0x155482f48f3883a 0x25ce3378a8512a3) (w 0x1a6252fcf6712fd 0x1a6649c890706a2 0x1b9419d82711659 0x2dec3724aad9526)) (q (w 0x16142b24abd8eea 0x1a6401d8abc965b 0x2af6013861d1272 0xf0c39b8249056d) (w 0x1b945568271078e 0x9c30e8907157a 0x350452c42498d32 0x29660c4818b08ca)))) (q (q (q (w 0x21b42c58c871ca9 0x29644b88df71e6a 0xb9c4bc8a7702aa 0x2a4c3d6833b0cb6) (w 0xec1388b7b0eea 0x1a6412489830dca 0x1874483893914be 0x3acc5b44249804e)) (q (w 0x9c41df879b0c4a 0x184450c4699876a 0x1a6423d83948f37 0x92437282711ece) (w 0x1872124c0270c3a 0x92410e80271432 0x1a846f840278dca 0x9c4be4249842a))) (q (q (w 0x1b7c3148564804f 0x3ae43628d8688f7 0x1ed43b081031b42 0x130c3d887e31542) (w 0x149c295878a8c3b 0xfbc1288f9c8d33 0x1ad456146e587e2 0x185a483c26f10be)) (q (w 0x23f24b8c6b50bd6 0x25e629785cf1576 0x1abc30b824f1c49 0x120431b8cad1307) (w 0xcc15d8b53000a 0x39da52cc035093a 0xd424e8a59030e 0x7240e380050066))))) (q (q (q (q (w 0x297e68285cc94b3 0x22b2556cd131a45 0x2ab424e8469144e 0x22b255eccc314b2) (w 0x330c55e827317ce 0x2cb252cc1c714b2 0x145c2ec4abd82b6 0x30de09881c4965b)) (q (w 0x26e025809b2111 0x128e25184a70ea5 0x126424d844919ad 0x14fe2a1853e894f) (w 0xbd469485ff0cfd 0x317c37887550f1e 0x4046d0816502c6 0x10ec261850f01f6))) (q (q (w 0x2fe43e2410191f6 0x8c41198d570602 0x17fe13889ba85eb 0x3e3a17ac23305ea) (w 0x8a417a83c3078e 0x1d5653b89ba85eb 0x1d541c886251375 0x8a44d782f90fe2)) (q (w 0xbd65ce823305ea 0xbd411889670dc1 0x33c61587c48dc3 0x8cc5b482310dc2) (w 0xe5413382f50602 0x3ab2180c2f504ce 0xbe456687c50bfe 0x8a411989af0602)))) (q (q (q (w 0xbd611886e105ea 0xbd435e8a191375 0xd941b68f8e85eb 0xc062618c4685f3) (w 0xdb649983511239 0x17fe4508c15122d 0x81c2aa8cd71989 0xee468f46e19c3e)) (q (w 0x594497475597fa 0x3edc49e4acd931e 0x30ae53b865697f3 0x1a96352827519b5) (w 0xe121b1c6b306c5 0x1e1e53688050f0e 0x3992623c42b0c2d 0x2a6c75c4c5f94de))) (q (q (w 0x3dc643c51118cb 0x3b3a682c53519b7 0x1a1c3ee8ed30c66 0x25fa340c6b50d02) (w 0x41f40e047dd8d76 0x34a608187dc9a27 0x1cd26a7c4691ea9 0x196c4e6473588ca)) (q (w 0x2cd43724d5d937e 0x5c41e483991866 0xfbc19086e49b27 0x53422a8bc29bcf) (w 0x155450f4bc38292 0x9d46dd4a1f8a9e 0x10e02180a284eb 0x213a6ddceab0a1d))))))) (q (q (q (q (q (q (w 0x384e44d899903b2 0x212c44b81d717f1 0x299c66f4e21a002 0x19747f74a6787ca) (w 0x367453f4e559e12 0x7ee0fd89389b3b 0xf9273bcfef1339 0x225a745c9471716)) (q (w 0x3a144cb46858d0a 0x1403d8ff69d0b 0x37766ee88ec80f7 0x36aa74fc2710c75) (w 0xb7c1f94eab8a5a 0x92c59a8ec29d5b 0x3b4e16e83f29d9b 0x14bc772c0f70a21))) (q (q (w 0x64c4778c549de7 0x39d477e8e8691df 0x3fd273acd75023e 0xb745e04efd800a) (w 0x1b457a8ff49783 0x285650a849c9e1b 0x1ba262fcc5f182d 0x337a791c6bf1e2e)) (q (w 0x12f42864cdf8cee 0x34962d18d249e53 0x373a62bc18718ad 0x30e432a8dcf842a) (w 0x3cd61e38db09873 0x404c27e848b1421 0x3a3c0e5448b8bb2 0xa4e2fc829289fb)))) (q (q (q (w 0xfaa508c92b20c5 0x207a747c2e106ea 0x411c433888d039e 0x3d560c190369e9b) (w 0x29227abc5b10bb5 0x83c03d4a499762 0x349e2068d2680f7 0x33a26cfc21b1b3d)) (q (w 0xd5c68241f983f2 0x287e2ab8a1e99d3 0x4232329cc390ca5 0x343524c3987f6) (w 0x83e1078ffa8d4b 0x40e2477c00b11dd 0x123c2424d058be6 0x4263618108890b))) (q (q (w 0x1cd2247c4151a4d 0x1478647358022 0x14fe2a2853e9a4f 0x22107c2d7041d) (w 0x2efa786c37506de 0x357c19f4bbf8f7a 0x179c20286889eb3 0x3d9e651850e8bcf)) (q (w 0xe5c5db86810df9 0x14b43fb4681877e 0xf1c1e189b89f3b 0x2dfe5bf88889f6f) (w 0x1b92302c6050841 0x1d5c24c4fbf9a8e 0x794529475793b6 0x21c2529c5910a76))))) (q (q (q (q (w 0xf343954fcf82b6 0x3f4675a889e8e57 0x3ef2738c2d51ce1 0x21527dec3bf158a) (w 0x3f9645088311966 0x3fa644a8a431145 0x212a7fad01f124d 0x4aa353cfbb0d4e)) (q (w 0xd7c4994ff79616 0x42044a54ffb9082 0x402e5bf88a29ffb 0x251a1b6c36d11fd) (w 0x33c27b4c9151ed2 0x27cc832501f86a2 0x5541ce8d02a06f 0x2eb61168baca073))) (q (q (w 0x2bec43283b71269 0x2bee34f8ba0876f 0x15ee2bb8d970af5 0x3bac5d0cd4716d9) (w 0x28061d28a009b2f 0xa405b806316b5 0x18e41498640a103 0x387c73782068527)) (q (w 0x22d2737cdeb096a 0x3702844c1850302 0x280c2e6508b9a16 0xd45b98b589407) (w 0x422c0c381c90066 0x4234844908aa11b 0xd45b98dc0a117 0x422c6c888b50396)))) (q (q (q (w 0x127421890029b23 0x42240c2908b0ade 0x36442338446a113 0x36464a089372112) (w 0xbc42b38a6b0715 0x1ad480150898986 0x97448e90891292 0x47415d8a191272)) (q (w 0x34ec22d88b50066 0x289c6c8893b093a 0x39d448081c702aa 0x184c32049398392) (w 0x1bc0368bd71a46 0x39d449c8035116a 0x24e60e481c7144e 0x36461a08a9b0a25))) (q (q (w 0xae43b580370401 0xac44c1508b856e 0x3a5c4ea42b18c6e 0x13e02780c09d2f) (w 0x21c449e81e7104d 0x3a0451a40c18de6 0x20e41af88a28de7 0x1bce3798eeaa11b)) (q (w 0x424616b82db1b7d 0x92c5798a290569 0x425632d889e856b 0x424415c822d1fa1) (w 0x3b4c15a8dbea12f 0xa841dc83bb05ba 0x8b46a142b58702 0x3e1c1e0909116ee)))))) (q (q (q (q (q (w 0x414c1e090910572 0x84484b42b5856a 0x286411a8eb4a12f 0x33840ba8797113e) (w 0x426615a8af31a06 0xad484c8f1520a5 0xee41dd8dbe856b 0xeee16e8e8107e2)) (q (w 0x81c337895119ad 0x224444c8cd79c3e 0xeee15a83bb20c6 0xe543cb8c311d5d) (w 0x2ddc6708d572122 0x2bcc1c082a11452 0x30c61dd90971f0e 0x372c3cb8dfb0291))) (q (q (w 0xe041508a291aae 0x224444c809b15e6 0x26e0728f871676 0x26e04d8b7715e5) (w 0x3b043cb80411a1d 0x2cec04d90911b7e 0x425c1dd8f871862 0x2fac5e3409b856a)) (q (w 0x394215ac5b11546 0x399a1ddcb89096a 0x23e453b4b3b85e2 0x197440186570f5a) (w 0x197451448f98ee2 0x222c47c839d072a 0x40e43b848f98986 0x1ecc40186570ac6)))) (q (q (q (w 0x3fa43f2880f0cba 0x224c26188f905ce 0x228c59d888b0d76 0x2f4444a857d0d5e) (w 0x22844448c6b10b6 0x2a1445286bd181a 0x227c57988991122 0x28a626188ca91f3)) (q (w 0x195a47cc8f91fa1 0x196c8304bb99772 0x2a146d29040978f 0x30c657785ad0b52) (w 0x30c420a844914fd 0x12c424d444987fe 0x1f22224c4491862 0x4400a889120ce))) (q (q (w 0xdbc1f54c318016 0x30440278a8499c3 0x16c4108821306ea 0x1b9a027c5ad0b52) (w 0x52a6d2c6b70d52 0xf9a760c1510656 0x3b8c4324f8783a2 0x25045424ee382b2)) (q (w 0x21ac5424fe9926e 0x2a1281cc5b110ea 0x2492820c9291242 0x21e2764cec91dc6) (w 0x29a771c82d039e 0x702026c2e1009a 0x2e0c6084c839906 0x31b45d34b838a2e))))) (q (q (q (q (w 0x1c043938a6d1d72 0x2de46c34c6d8e52 0x2de63f08a6d174e 0x41861b183d317bd) (w 0x419e424834f1275 0x425e49d81db1049 0x21ea84cc24f0cad 0x407284dc89f03a2)) (q (w 0x1af42244cf799ee 0x38942ee4cf799ee 0x14d441c445388a6 0x357c32b509d9146) (w 0x427e35e88629abf 0x219a850cb5505e2 0xd5c1af886306c6 0x18f6196863ca147))) (q (q (w 0x130c47e8ae11529 0x428e8518836a14b 0x2a9c5498d2b0a1d 0x1a6e2d9869a9a57) (w 0x20dc42581eb1085 0x42a60f18870a14f 0x42ae4858c23112d 0x346668c81ab0839)) (q (w 0x42b62e7866d0d99 0x1902857c441015d 0x31d41c450b18bd2 0x3e161dc8f8498eb) (w 0x227a63bc3b918ed 0x42ce4a3882f03b6 0x42d6261861d2095 0x1bba85bc68d1b0d)))) (q (q (q (w 0x1af48014037806e 0x388285dc3632173 0x282a85ec3631952 0x397c2678da319ce) (w 0x12d463750bf8826 0x43060b2856698df 0x431622d90c38986 0x52a77dcefb2039)) (q (w 0x2a7c7fb50c789e6 0x26c474889749fef 0x17ce2f985ed130e 0x20944198a431069) (w 0xd8c6548a3492eb 0x290e84b8894930f 0x23c617788f10bb1 0x3a4635e8efb13b9))) (q (q (w 0x3bee45089f5133d 0x214a84bc09d0369 0x2f6644f8acd17b2 0x432667889df13d1) (w 0x2ce629e8b390a25 0x21644528fdd1801 0xd961b28f6a9fbb 0x39c0a584fb0351)) (q (w 0x1f414a80a3142e 0x1ae41854f6b9a1e 0x39c213855a8617 0x8bc0438cff0072) (w 0x3a141b28f6b0012 0x10435f8ca920c6 0x1acc1b1800b130e 0x13e486340878226))))))))) (q (q (q (q (q (q (q (q (w 0xc2e1858344845f 0x42f21b2c0051ae1 0x11a45764087810e 0x3340648d0a884f) (w 0x261e002903c8ab7 0x250444c81d110e9 0x418c3708f4c95db 0x411a654caed20a6)) (q (w 0x418c82a88750dc2 0x37da67fc85b07be 0x195c43c8d7184e2 0x17327b5c65d0cb2) (w 0x2f1281ec6df0cd2 0x96c2fb4bc58422 0x42411c425b88ae 0x21da22bc02f049a))) (q (q (w 0x415632d90478d76 0x1ddc3bc839d1909 0x32161388b7b1aae 0x1dd4285880f16a9) (w 0x19cc36d4b55971e 0x3c1443143e187c2 0x22ec432467386c6 0x190c36b8ad10c7e)) (q (w 0xeb433988668daf 0x21744398865076e 0x37dc3e446738daa 0x2d1245dccd504e2) (w 0x3cc42f185390c3e 0x1b6a30fc68d0f9e 0x1fd438288050dae 0x38a485046d78ffa)))) (q (q (q (w 0x196c43b868d0cce 0x14b482a886c968b 0x1b5c5a286c699ab 0x219430f8cd50ce6) (w 0x15dc2b881551176 0x21dc43c8a0b097a 0x196c32c8861148e 0x1a3443488730cba)) (q (w 0x187e36a8baf0afa 0x19e42f086bb1a29 0x21e44078a0b097a 0x2d1c36586590fe6) (w 0x21fc34686750daa 0x203c3ef84c68ce7 0x1fcc74e9046898f 0x1d4c3e6879d098e))) (q (q (w 0x14b429c886d1e56 0x16342c7861f0ce6 0x21cc2be8b0f175e 0x21fc34686d510d2) (w 0x335443f44c790e2 0x21c42638b3710e2 0x64c47944c790fe 0x178433c84bd18e2)) (q (w 0x187e33a8d1b1a2a 0x2dc014810102d5 0xc442b190a100c6 0x130c2b088fd11f6) (w 0x21b430f886f0cfa 0x2a9c3d6880f20aa 0x1b1c33386d91006 0x217443588750d96))))) (q (q (q (q (w 0x196443c86d510d2 0x42042b140298d1a 0x130c2b088fd11f6 0x21b430f886f0cfa) (w 0x21e442e886b10ea 0x201436c86470d76 0x1fd455387ad101e 0x1b545a380290fe6)) (q (w 0x21fc3468659098e 0x18e27a85d88053 0x2de43a886b0326 0xd8c36e83b710cd) (w 0x18743d688631006 0x1a3436a88652096 0x32140aa8cdc8203 0x19d467f8a3f1906))) (q (q (w 0x19744308271037e 0x40435e88630206 0x21b432d887710f2 0x21fc346865920aa) (w 0x3adc1da875482d7 0x6fc080816b10ce 0x20dc32e886110ea 0x149482a886d0a6a)) (q (w 0x21bc014887f098e 0x21941a38b288203 0x3d541398b9f160a 0x1f24431850302aa) (w 0x39d42ec81c701de 0x216c0e4810d020e 0x2dc638886f0202 0x21ac43a84b50326)))) (q (q (q (w 0x20dc32e886110f2 0x149482a886d0a6a 0xa443f84c70cb2 0xa426385250bba) (w 0x2f4453d88468053 0x12f4261886f1416 0x21dc82a886d0052 0x131c43588750cb6)) (q (w 0x20da014c65910f2 0x21ba05bd0a305d2 0x21ac43a90b70c3e 0x406436868d0daa) (w 0x17642ed8f5b016d 0x21d4080880f0fe6 0x219484f886d10d6 0x196443c865b10ee))) (q (q (w 0x2ddc3848eae816f 0x3682080c271072a 0x5ae3d385d90a4a 0x19f456487e510b6) (w 0x1a3433a82e719b2 0x1f92188c4c310c6 0x130c346867d02d6 0x14f40458c8c82d7)) (q (w 0x18ea30fc7e50f66 0x187c33c4673a01a 0x3d5442d816b05e6 0x204c1888a7702aa) (w 0x28a426188370cde 0x217443588750b0e 0x218c43c857d0d1a 0x291c2b888ba82d7)))))) (q (q (q (q (q (w 0x19cc2f0816b10de 0x1af41388f6b0202 0x21e482a886d016e 0x196c32c886110ee) (w 0x131c014857d0cba 0x1762014c6d510fe 0x1f0a05bc5db1eb6 0x33c2080c66b0ce2)) (q (w 0x7bc00b416b94c6 0xc4608c811d1b06 0x131e1e583cf0025 0x15822c3cfcb1331) (w 0x31dc5b445618f66 0x9c45bb8e7d1e06 0x289c84581c68c3f 0x22c01e466f8936))) (q (q (w 0x19644e6403d8382 0x1b5e0bf87ba8d8f 0x2aaa36ec4310f75 0x1c260798e4306ae) (w 0x1772112c2250dc9 0x5f4639479d894e 0x1f7e2ab8eb68f87 0x51e0aa8165028d)) (q (w 0x274a3fac7351fa5 0x387a409cb330a5a 0x6c40a948479a6a 0x1e0639d878090bb) (w 0x3a041f78ab31ddd 0x300c69d48619dce 0x1eec434cd4f17ae 0x21b67738a2b144e)))) (q (q (q (w 0xe7447a827515fd 0x126c158849c84eb 0xaec32d89bf0563 0x1eec70480350066) (w 0x25240e480c904ea 0xe747738f15038e 0x196c79d4275939a 0x375454c82e50476)) (q (w 0x382408d8033122e 0xa844d888d50032 0x273416883df1dce 0x1eea439c0ef1062) (w 0xe7c0e48873144e 0x21ce04a89310742 0x340c0bf8dfd0f75 0x260c24c48bb9dce))) (q (q (w 0x1b0415d86330c6a 0x1eec290811d0066 0x72451383631dce 0xdf46d886e706e2) (w 0xfbc1f88ab304a2 0x22ec439894906c6 0x215413a839d1dce 0x9d6773886910da)) (q (w 0x21a600d83830175 0x273432d86bd137d 0x21ce29687dc90db 0x127445dc6371305) (w 0x10c411a8df70d9e 0x24c44f4899091e7 0x12f40aa8d031a16 0x3b9c0818da11882))))) (q (q (q (q (w 0x1cb45538b331307 0x21cc2e787c70f7a 0x2541ce886d122e 0x196c4df86af13a6) (w 0x21b448b4a3f939a 0x1fcc3968aa71306 0x138c29687ed0ffa 0x1094216841d12fe)) (q (w 0x19b441889eb0936 0x127c25484a50942 0x25ac4d98969147e 0x274c04a86d5073a) (w 0x273432d89bf0d5e 0x16c18d8868894b 0x310409a8137067a 0x25a4396871b0ec2))) (q (q (w 0x228448b8103012a 0x1fa400f873c8637 0x1c0434b8137067e 0x188418e84e90e2e) (w 0x144436686cb0e52 0x1ea43fe89831b42 0xa8429a83570636 0x40c04a839d1dce)) (q (w 0x215200fc8a1122e 0x1af4599801f1506 0x1abc4e984a5133e 0x25ac4d9865b137e) (w 0x9d445089cd0daa 0x9d65158780803f 0x337218dc6c7138d 0x9bc0068a770536)))) (q (q (q (w 0x3a8c50c429b9dce 0x3b9c14d8b7100de 0x32453b429b8636 0xc6c6fd87bb1ad6) (w 0xa6e773896b0536 0x26fa18ec357067d 0x1886773865b11e6 0x1eea336c65b137d)) (q (w 0x1886773862117ae 0x4a41398ccd1a45 0x3b9c31080330f76 0x19343a687d68c43) (w 0x16403b862b04ca 0x20140d086df0502 0x397c4c842658e3e 0x26cc0aa815b0c9b))) (q (q (w 0x1dc3cc469792d6 0xe242b2828100b2 0x1c7c5368adf0342 0x1de29a8ee480b3) (w 0x2dcc23284310f25 0x5ec3dd42819eee 0x9c460946c782ee 0x1e061e18f348e9b)) (q (w 0x289c310c6210391 0x19647f289c70f27 0x12b45e489cd12fe 0x331405b85d90bb6) (w 0x1e661b1896b1366 0x3641a98221048d 0x2d6c01f870f0e66 0x131418f8d050f2a))))))) (q (q (q (q (q (q (w 0x67c4bf807508ba 0x21f435d85650ac6 0x31ac4c8883109c6 0x12c453d84b50326) (w 0x25ac4d989b111aa 0x191c33389bf0afa 0x196c32c86490cd6 0x1b7c63a879d139a)) (q (w 0x245c4d987990afa 0x1ecc381872106c6 0xe243b488030ede 0x31ac258879c807f) (w 0x36c41958de11dc2 0x3c5443e82d505b2 0xe741d783f107de 0x3b9c4b589b3007e))) (q (q (w 0x175c5c18288807f 0x15f474b89230666 0x26fc6fa84b513d6 0x196c4e388310dbe) (w 0x26cc32c82d10cd6 0x252436a83e312d6 0x1da43ba8803139a 0x252462e83a50712)) (q (w 0x2c4c140403f807e 0x15dc68b87bb02e6 0x2644232846b0ae2 0x1d636a857d0b06) (w 0x1882110cd290381 0x884450849104ea 0x1d42e687c70e5a 0x91e4e68363122e)))) (q (q (q (w 0x21f41d785911405 0x271c32d89bf048e 0x27346d884a90cb2 0xb5416c82dd1b5e) (w 0xfc4cf83811dce 0x200c81e424787be 0xe243b7876914c2 0xa041ce83f08503)) (q (w 0xa06123803f133e 0x25ac4d98e5f021d 0x160c43e89910d8e 0xfc4cf82810b22) (w 0x273477382471c0a 0x9ac03a42479aba 0x19642c889c710fa 0xadc77389cd0202))) (q (q (w 0x252462e83a5057a 0x3b9c01f899f048e 0x7c6b340758702 0x43c4a4807513aa) (w 0x2152087c2bd139a 0x21cc4fb835710c2 0x1a844e9865b137e 0xd8c48b86e90d16)) (q (w 0xb6416a8db1079a 0x2734254807513aa 0x3b9c08783df1b5e 0xc6c00f8388848f) (w 0x1f1c382807513aa 0x267c123857d1d42 0x43c1ef8daf139a 0x7f43cc42479dce))))) (q (q (q (q (w 0x26cc1c4876f0e06 0x91c18d801f12d6 0x43e03a89d5021e 0x7f61338cf71b9d) (w 0x91e7738d8f1b5d 0x9ae08186bd122d 0x24c2140cef91b61 0x3b9c12e8271007e)) (q (w 0x6fc1358efa807f 0x38bc29d8b4e86a7 0x204a22ec5c310aa 0x24c2235c5fd0d5e) (w 0x2547738b7b19e2 0x185433644c586a2 0x127c77382b90936 0x8c4119810889c7))) (q (q (w 0x127460186408baf 0x91c57f83e48c8f 0x1eb43be87bd0b9a 0x264455e85850f6a) (w 0xaec323845b08ca 0xe0415e80951dce 0x27ba123c31b0332 0x1abc4e689d309da)) (q (w 0x2546ae845d15ea 0x124431046499dce 0xd8c16e8e7d139a 0x3b9c4d986491292) (w 0x91c43e82750636 0x43e04a810f04ba 0x26fc0e58df70dad 0x2b3c13889cd0cb6)))) (q (q (q (w 0x1202123cee70536 0x72c0c3817f0dba 0xa6c56782471b8a 0x24c4469810e848f) (w 0x38143dd410f848e 0xadc139816d1aba 0x91e08781c71dce 0xd5c53089ed2159)) (q (w 0xe244e9876f0eda 0x117400f86af122e 0x35744ea8233139a 0x91c43e869700ea) (w 0x215404a82711262 0x3b9c15c82b704ba 0x72200fc31b021e 0x3b9c087876b211e))) (q (q (w 0x9cc8474247803e 0x43c77382b70396 0x7e18d8247003e 0x11e427387390cc9) (w 0x173c731843709c6 0x2a843de85110a1e 0x26c44b487290e4a 0x2ccc04a8ee70542)) (q (w 0x397c04f8220821f 0x24c404a896b1366 0x7c4508ee716ee 0x275204fc9170636) (w 0x59403a8389094a 0x9744988e5f1322 0x25ac4d982b716ee 0x7c45080951dce)))))) (q (q (q (q (q (w 0x27c3938a6d0636 0x1d66ae8ee715ba 0x1abc235810f13a5 0x55404a82210bfa) (w 0x25fc35e89170206 0x22846ae80750d76 0x1d618d8627003e 0x170c04a83530fb9)) (q (w 0x196c4df801f1142 0x9ac552409f939a 0x286c20f842d12fe 0x7c4508095013e) (w 0x11ac4e6865b137e 0x27e4e6865b137e 0x5944c884650eb1 0x3b9c14a8d031262))) (q (q (w 0x55403a801f1142 0xc8c1404075813e 0x3b9c1388d030736 0x1d603a809f02aa) (w 0x1d449881650c99 0x7c450896b1366 0x34fa00fc09f02aa 0x1ca43928aa10f7a)) (q (w 0x7e00f831a80eb 0x267c20b896b18a5 0x228204fc9b3003e 0x87407b8a9d0f26) (w 0xfc84982bb10aa 0x3b9c04a81471ce2 0x27544e689310fba 0x7c4cf8363122e)))) (q (q (q (w 0xd5c7ac410f868e 0x2c143ad885501ee 0x56c01f8df700b2 0x36c41e5832f10fa) (w 0x36bc16a82d9073a 0x43c1f983ef1da6 0x25415085d90afa 0x24c431387dd1dce)) (q (w 0xf7c4ea86af13a6 0xd8c48b801f133e 0x1643938798821f 0x56c110c41d09f6) (w 0xf2c43e8e971bd6 0xb5416c839d1b62 0xa841f983ef1b5e 0x157c1ef80951dce))) (q (q (w 0x7c4cf896b1366 0x37ac1d78220848f 0x25ac4d9887d1d2e 0x275404a8ee70542) (w 0x8862af801f133e 0x88477089d90f39 0x7c4cf896b1366 0xca41958daf05ba)) (q (w 0xfc6e68db117b6 0xf7c4ea8ee7012a 0x189c4988247162e 0x26cc0878c110d5e) (w 0x7c4cf896b013e 0x43e498814706c6 0x26444b589b31a31 0x26cc08789911766))))) (q (q (q (q (w 0x27c00f899f12d6 0x55401f82ba813f 0x26cc5b98e5f1806 0x267c04a8ee712d6) (w 0x1f742848d15003e 0x2bd4773410f93aa 0xaec7ca81c88443 0x1c945498a211142)) (q (w 0x245c26283510eea 0x26440a3803f0442 0x275404f8949021e 0x3b9c00f899f012a) (w 0x1abc4e989310fba 0x126c45d82ba807f 0x2a7420f821d093a 0x25481f88a10bfe))) (q (q (w 0x2a0c42a80f70a12 0x245c3ee89b312d6 0x3b9c00f899f0d7a 0x2a0c42a853506ae) (w 0x245c3ee896b1366 0x51c00f899f0d7a 0x274c4988ee711e6 0x1cd204ac03f0d5e)) (q (w 0x119472b87bb0c1e 0xfc04a899111e6 0x7c4cf8ee71366 0x3b9c3cd8df8803f) (w 0x355c77c8780807f 0x23cc01f84690f76 0xfe773801f04e2 0xfc04ac79b204d)))) (q (q (q (w 0x357418d801f1dce 0xfe2618baa803f 0x27e0ce819b0ee1 0x43e42986bb2055) (w 0x214a0a3caa320a5 0x37ec32b419b8cb6 0x8868158852833b 0xbc43b087050671)) (q (w 0x196c158884e848f 0xd415d8b5910a6 0x20ec135ce090066 0x71c0e480c902e2) (w 0x3c0213acf1f11ea 0x1ad400f428187aa 0x171c2858562852b 0x15fc2c087528537))) (q (q (w 0xf7c13a90a68563 0x20ea13ac84b1f72 0xc6e47a8ba91bbe 0xbc46c682a30709) (w 0xcbe35b801e8547 0x213a19ccfc71d79 0x196432d885111c2 0x3c5478f435390a6)) (q (w 0x3c6c5fd883c88bb 0x2ea441d81c700da 0x9d44218fbb1afa 0x3aa46f8446b9096) (w 0x3ef434f86808923 0x2b14766824b0726 0xed415b82b9077e 0x37ca1c9c3bf07da)))))))) (q (q (q (q (q (q (q (w 0xb547de8c770d3e 0xe4e1df839305b2 0x129620284011bf1 0x131616c8d0d1f79) (w 0x383c51282710921 0xe4c26283ed06c6 0x99c6e74491877e 0xe4e1b183930922)) (q (w 0xd8c6e7826d1612 0xe5434186e68923 0x2b141f886e50532 0xa662488215077e) (w 0x2f72248c393183d 0xbf434044c586c6 0x3dc48a44e38d3e 0xe4c4ee44e790a6))) (q (q (w 0xd8c1c98c7e89f7 0x17fe69587bc8a17 0x1a2c6958bbf176d 0x188632e88ec8c1f) (w 0x18642e586cd1341 0x87430b89ed0f7a 0x2a7420f87290e4a 0x18663538c151882)) (q (w 0x216c0f2860f0fed 0x186441c88a3112e 0x9c2bc8c0b0d3a 0xc841a3850b09f6) (w 0x18cc0aa84e3003e 0x2cd403683f1051a 0x2edc2be878d1b96 0xd8c5ef8e27065a)))) (q (q (q (w 0xe4c1df83ef0922 0x724290904289c7 0x16e42fb840f0402 0x2b146c9817f1a6e) (w 0x18cc3278bb704a2 0x2cd403683f1051a 0x2f7c3c68dcb065a 0x103e1df83ef06c6)) (q (w 0x185c12d8e250349 0x11740ec8f0a84b7 0x15e61f78347153a 0x18341008c471979) (w 0x15e410e825b07fe 0x1a7470d861902ea 0x9c71384e3081e 0x195c28584fb158a))) (q (q (w 0x5542628251068e 0xfc41c9828d0c66 0x1e346e58b3500da 0x2f7c1968bb70afa) (w 0xefc1f7849106c6 0x2a14212861684b7 0x22dc7b88015046e 0x18cc19084fb158a)) (q (w 0x372c59a806d051a 0x2fd45db85b10f1a 0xfc41288453065a 0xefc1f7836317be) (w 0x103e12d84910726 0xffc542842b0401 0x185c72d823687ff 0x114c207817f07fe))))) (q (q (q (q (w 0xa345db863304b6 0xcb459a878d00da 0xfc45ef8dcb04a2 0xd8c24884fb07de) (w 0x8de1c983bf158a 0x33e06786831ac9 0xa6411b87f907dd 0x3240944237877e)) (q (w 0xd8c0e38c790392 0x96e079810e8193 0x15d2146c5fb1ee9 0x31b40e042998b36) (w 0xffe2cd8a908727 0x71a207c6ad003d 0x3642215ca27032a 0x15f482644538986))) (q (q (w 0xbb41c3449196f2 0xb458242ed874e 0x96e12d8ed6874f 0x16fa271cdd907e5) (w 0x39bc66284190836 0xb9c6b182ba89f7 0x24647599005072a 0x1ca4380901906c6)) (q (w 0x142c13890188a17 0x15e632d89ce8a17 0x20ca2dfcb991381 0x73c42b89a119ae) (w 0x25b44db81cd03a6 0xf0c6dc460d90fe 0xaf44eb8b111aa6 0x14f41f28cb708b6)))) (q (q (q (w 0x355c00f839d0986 0x252c80c89b70d6a 0x1c942858adf0eea 0x24640818c410e4e) (w 0x270435d86bd1302 0x21fc4c9860d0af2 0x5fc0ba81891146 0xecc37b457982aa)) (q (w 0xd341a484c3017e 0x252c1a0851307ca 0x142c3808aa10eea 0x310454e87290e4a) (w 0x246410e841f0206 0x264c43f82bb093a 0x1bc69389810c1a 0x1aec451818b02f2))) (q (q (w 0x26d46fb81170f96 0xaf41c0815511b2 0x2fe2bc9021056e 0x326c1cc8b9d1d05) (w 0x81a05fc0bf173e 0x2bb480441178a8e 0x11ea1d9d0531e9a 0x1a9a23dcadf100a)) (q (w 0x142e0df8bf906d2 0x15e607b82751495 0x1562307c2751085 0x3844848455985ba) (w 0x250a319c2d705b6 0x222a324c82b03b6 0x193644688a51476 0x251a332cbbb0cad)))))) (q (q (q (q (q (w 0x1234770466d97b2 0x1a061958329037a 0x1a0e40a81d71021 0x1a0c0f681db1071) (w 0x1a5e014887a8d07 0x1a7e0b283a5070d 0x15ce2338ce70ae5 0x7a350cad30715)) (q (w 0x1ae400f44d589aa 0xbf617e801e8d5b 0x7a344c689003d 0x19d435445e58bca) (w 0x1aae33a86aa8d53 0x17aa181c303003d 0x1a1c00f45eb8cea 0xc2633a83088d0f))) (q (q (w 0x7a26fc67509bd 0x134c00f44cf899e 0x137633a84dc89a7 0x7a270c67509c1) (w 0x19d436044d989b2 0xc1e33a83068d6b 0x32e235bc67516d1 0x19d467146b98cea)) (q (w 0x1b1e33a8ce48d83 0x34522a6c6750a99 0x33cc00f46d78cea 0x1b9633a885e8dbb) (w 0x36f2198c6750661 0x1bf400f46f78cea 0x1c3e33a8e948dfb 0x346a390c67511b5)))) (q (q (q (w 0x303400f47338cea 0x1d6633a8cfa8e6b 0x19423c0c6751e39 0x19d468e46518cea) (w 0x1e4e33a8c608f1b 0x7a3cac67519b1 0x19d435245e78bce 0x194e33a86528d4b)) (q (w 0x33723ccc6751a49 0x19d4245479b8cea 0x1eee33a8a1e8917 0x15ea3e5c6751b9d) (w 0x19d437f457b8cea 0x1cae395801e8dff 0x7a3ebcafb003d 0x3e1400f469b8d36))) (q (q (w 0x1fa663b801e8fbb 0x7a2f9c6750be5 0x19d40fe47eda17e 0x191e33a864683fb) (w 0x207a00fc8a7003d 0x288c49746759e8a 0x2ea40c190348ff3 0x2ea481a481182fe)) (q (w 0x20c61a88fea9027 0x204e4088b631025 0x204c6f48907159d 0x421c40b48119022) (w 0x205e0028d2c9027 0x3ae241dca57021d 0x264a41ec7751526 0x173242ac9850a5a))))) (q (q (q (q (w 0x21fc2c28ceb0166 0x26d446c89a11296 0x7c413a40b39266 0x21e40e9889c84eb) (w 0x28ac3dc8c3690bf 0x1fbc6ad486191ea 0xc0460047ef87a6 0x148c37b832e8603)) (q (w 0x32d4559837a8def 0x36dc5f088ac90d3 0x21b6444883f1456 0xfc2439c9731035) (w 0x7c44808fc71a9a 0x218c0f2890a90fb 0x24144878cbd150a 0xf4c78a8c7e9143))) (q (q (w 0x794480881b10c6 0x417a453c1f103de 0x218c0f0881b0a2e 0x2284453890b0b62) (w 0xf3472648a1907e 0x3f146ad83f307de 0x7a4541890a914f 0x241448788a71036)) (q (w 0x21cc48548b79142 0x241448781eb03ce 0x21cc45b890090e7 0x21a463f48b79142) (w 0x30cc6a3837906ea 0x242c45081f31202 0x21a645b88630b62 0x35dc70580dd1159)))) (q (q (q (w 0x235647a87b89177 0x24144878cbd1176 0x4340d38e0a9177 0x241465e88bb1dfe) (w 0x69477f41a7921e 0x28c03c87b8834b 0x69409888bb8386 0x32f402581a713b2)) (q (w 0x343a0d2c90f120a 0xfbc1b78d5b1c9a 0x694841890107a6 0x16c4434881b0096) (w 0x228445b8863197a 0x343a025c905121e 0x1fbc6ad8e4d0286 0x24041e983ef06de))) (q (q (w 0x243c4b9804b2106 0x1ee40e441a5920a 0x69643081a4834f 0x218c43988a71201) (w 0x145c38541a5834a 0x243c43181e51216 0x1fbe0d2883f120a 0x30cc1f880991c99)) (q (w 0x145c551409987a6 0x26448081f11216 0x1fbc0d2883f0096 0xf4c15a86e88133) (w 0xcb40a29060834b 0x17643748de10da2 0x2a246ad42b587a6 0xad4485432d907e))))))) (q (q (q (q (w 0x206c025832d03de 0xcb215acc330132 0xad40d2890b03de 0x12c482890f1866) (w 0x20fa0d2c0991036 0x7cc0f6890b1582 0x206c36a81a51202 0x2cb448541a58132)) (q (w 0x69443181e9056b 0x12e02580991036 0xfca04cc51717c5 0x20405241a59a92) (w 0x6941b78d5b1c9a 0x79441f81e91036 0x12bc43180991216 0x26448581e91036))) (q (q (w 0x356c0d2408190c6 0x1974792409985be 0x356c14781a5922a 0x26604c83f307e2) (w 0x26441f81e50569 0x3dbc485409990c6 0x206c0f081e9107e 0x218c482890f0132)) (q (w 0x74c43640998102 0x12c48585bb03ca 0x13ea147c8630132 0x241448782b5a012) (w 0x10aa16fc28f0096 0x355465a8bd100f6 0x243c1668e010972 0xb7c1478099120a)))) (q (w 0x1ee1f88bdb0102 0x2f442cb84b90099 0x2f6c03d837f09f6 0x12c482890f07e6) (w 0x20416f828f0132 0x7b9a92 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1139540460714762354),(19,14362787926),(20,9150287690829002579996),(27,1035945575597007015),(29,14362001441),(30,7890565457472423925014783756255249),(31,2332739577330310879197648960995359),(33,936859233143586951),(37,139100435169313),(38,64080743203950998997770385),(39,76472860120860647828562073),(43,11843327642267988451354),(44,567608602161276513951392656056229189337105),(48,123160135024784),(49,123709555384531),(58,10588867995857487921174),(59,12618117929805699014681),(61,58337386127406800346464289),(67,123157584338977),(73,19948973277228446670471174),(74,1135036314217308335),(75,703177749821777115434740563985),(76,8117436687226312769569),(77,6899870500373311791134),(79,114852565094406978030247963),(87,16617236399593237087901235419493253126),(89,41210611604508805926315721856813498400),(90,4125806661722910743014263376384913609589063714),(91,1026944424864137369),(93,282270278373146871828672757766),(95,1116995523670524024),(96,1008911880117420065),(97,121508115734677),(100,65894353244757831045054616),(103,134702389682331),(116,65289853400927223210492040),(117,995394484165582994),(128,37783101264017565484982304),(132,1035928528602734689),(135,14429650968),(139,123709487784081),(147,963870386419859607),(149,1026919683100868776),(152,6715331001493094449206),(159,129205167005742),(163,76472860098341547831132193),(179,122407096840672632358789126),(181,13023964301730452537376),(200,981886983952629915),(201,1026944424327389378),(203,9335092958170382573776),(205,10201391128),(206,1058448726903808046),(210,100067370680374),(211,87421443194934),(212,66498631664601462463430801),(213,129207314882761),(217,8412728724089436913809),(250,15101173831),(252,262473513392659557448776220682),(253,846816881224440323224990384150),(254,9335065914029274144883),(255,873790146729820294),(256,873792345753075846),(257,581900129672843494267743715462),(258,124804368777350),(259,15101264017),(260,14905419600110310195234),(261,873793445264703622),(262,873797843311214726),(263,788225052747374726),(269,107214464712872),(271,8412701696994047139994),(272,15436283928),(274,1121521664494370987),(275,10847144907794660253702),(277,96768365748270),(279,959382729375531144),(283,139102583791803),(284,1035927981128999046),(286,1053962170780434567),(291,1072109273214080734491128037431),(292,1139547610627408053),(295,15637799081),(300,65289669010057027776749704),(301,83566574952471),(303,8117283551094550700171),(304,37887480772766443021092091777892057224),(306,567611759483417171079223152980776848670737),(309,56221507657136220717244440),(314,1008889885924794401),(315,837765199746654367),(316,1053937981860438154),(317,1053944578930204810),(320,67708000341195045775777949),(321,1414190210337841178),(322,117570471175457090184601610),(323,9187505493130475708561),(324,1116998272919207993),(326,134702188298408),(327,8265010639815989182497),(329,1058470170803470504),(330,1892466),(332,1139534415481421978),(333,856683826994317094600625569815),(337,6369444173129812637842476311650351),(338,401447),(342,37782289463144991374442527),(344,117269494288334069109948482),(346,76170739364435828818518161),(352,117269494144196338226946082),(353,105562780344367),(354,309521584070549423609117614102),(355,12987070831177367224352),(357,123616834470152191827386402),(359,1414224301640867890),(361,2271877479334687806636249575604240),(372,113643639274792352479641625),(374,11585073224685896048666),(375,9187505493132287951005),(378,102816619552880),(379,11289920815357093109778),(380,833266547921461360),(382,102816485367922),(384,299616249482075199291347124249),(385,7158178972145177116786),(386,837769598330101906),(387,837769598330101875),(388,819754100241612915),(389,56221839838157080735432850),(390,1026944424595701917),(392,64985629549024475609833505),(396,14020088496554242416693),(397,968361341596401688),(398,11437526291493953937430),(407,1761394),(408,134705007009907),(409,9187505493131415535773),(410,76473560930495114746503316),(412,75262753524965619140796440),(417,7932964730244871307328),(425,120410952892440),(428,864778000343506977),(429,11806479223652350337056),(433,1581239),(434,1053944579668435079),(435,869297543762387097),(436,106114617548957),(437,869297543829495962),(438,9150449853955188408377),(441,215419400557778545337688121373),(446,1103485275215413400),(457,3914940843157395123115444261830678),(467,4564077006535383627082362455720073),(472,123617277192009961460531234),(473,68010157901031067291451425),(474,106115422871725),(475,1135009371148263485),(477,8412728725738234290321),(491,5132014189020481973251133469237385),(494,128658297012282),(496,7708107968795989421022639869624376),(506,80273610948675),(507,188030850195478),(511,139103322202307),(515,156547503123621811077211596800598703620128),(517,14794739153262386675778),(519,2039922),(528,1468229558448218118),(531,129758144094347),(533,981886984019738762),(537,1035945575462789254),(542,2535548817783202240660741470543901),(547,1026941125121294490),(548,139103657795805),(550,284752505349182113926925770781),(553,284753715308082447079826571286),(555,1035919732711039073),(556,623996740321928747607938793624),(558,869298092377251864),(565,67707778701016043375304728),(566,1053962173263995018),(573,126035128862779262621941786),(576,128657491804298),(577,125359158403266),(578,586849774873455586068528357398),(581,626471714997582543624598995059),(583,15101141127),(584,4650049758758457268843672161872494016852082710),(587,76171071432868898383691943),(593,117269494288329120636485649),(594,129205704024239),(595,125359158403280),(597,213862125977699),(610,9150454358653791305872),(611,8412584596254762442899),(612,12470512453668838203410),(613,8080646800016091431062),(615,120410819158130),(617,117112149532786),(618,120410953375858),(620,120410684416114),(621,981902380739747986),(622,963886882650996851),(623,981901281160478835),(624,981902380672106611),(625,106114684674217),(626,1013427026764472460),(627,819738702582046743),(630,1116992773347090489),(631,284752505349182113926925770778),(637,1135030815786500241),(638,846779544954421395),(639,1400667868462891030),(645,67706303038051334840655903),(650,71032804631087402815512770),(651,14564114486),(656,896316391606640786),(665,168796671290074395025922142542957067337753),(670,12765664862997775466522),(671,626468692572330524061378207938),(678,616563056637858651560983674995),(680,68917073748282960992985282),(681,9335174022963675136194),(684,1121502421832638609),(685,129207314342035),(686,1117016417009008792),(688,1932094823784398922),(696,120960977551507),(697,68916852337804033672847499),(700,554655172754491303161277718551),(701,8080637785666051260531),(707,8486511163792654278743),(714,11409866798),(734,12987016787981636984849),(735,136355147202680),(744,19647258443769736931442730),(747,824254950284402785),(753,194620672491619),(754,129208120270962),(755,74962403881174953736159346),(756,1859799),(757,15705333875),(759,206716307021912),(761,1666451723256750181),(763,136355079848104),(767,874021033058849703535061688342),(770,12027750053606685204486),(774,1116978477548183583),(775,1008911879848075288),(780,1520408451906820673887040109669524083173931992390272499734),(782,859166961513258265664530341919),(783,76170997641389553070071983),(784,123156980179040),(785,8634112174269348044970),(786,1135036313881641130),(793,475423383278404302773246763041),(798,139102986379445),(802,711654513232969761),(803,1058456974516346995),(804,8486367044206531452959),(806,792357794553666578273781809182),(808,9335169523210190692467),(809,8744810645413869043827),(810,130307833036972),(811,1425454),(818,129204227285038),(822,708167596012793995239099334743),(823,936855386933551263),(825,1135036313881780394),(826,9150449851753615007760),(830,13651113095329869389874),(832,66498631651092863611281552),(833,711652313672458273),(834,9298167939323516395550),(835,15235178610),(836,1099002567986659442),(839,13872496542212319518776),(843,1116978477884399644),(844,123314123386405015691821122),(845,1139527816330846322),(846,963870386419859479),(847,94905288935630121780789279),(848,1400651923061030938),(850,71031291804385585078034547),(851,8264852999535111446559),(852,1117027411990839411),(853,1135041810500321395),(854,1499250),(858,1117019165787865203),(859,15436898419),(860,9335169523761758765171),(864,8117553798412569755763),(867,8670983144970533838963),(871,15503851655),(873,1031448022679232632),(875,9298217483321558614131),(878,990912325082046578),(880,125359426314385),(882,6899902034917157068915),(886,14351864145614343323654),(887,126458200146054),(888,14499438098204019736582),(889,8264929567876005888033),(890,14315123789751604543522),(891,8154433776309922652310),(892,14942159955973048975366),(893,15089733908562725388294),(894,9003029042994028437618),(895,626472621691947254045046153331),(896,3449143),(897,3514655),(898,3547451),(899,11843201539279130345503),(900,36572035410387666330664985),(901,9335079445721628819601),(903,1134973634403524720),(905,3350805),(907,3449113),(908,3514649),(909,3547417),(910,113643491624268673533354039),(911,3416349),(912,76473708729631534216478835),(913,3547421),(914,3383583),(917,1139531664957284466),(918,3547423),(919,1670883296013762582),(920,14499591230488700059682),(921,1013430327044579443),(922,10604134430),(923,963869287847886934),(924,14499591248083033849922),(925,87421711753363),(926,14352026281799475060742),(929,3350823),(930,109413152407687),(931,3187043),(932,15237424986082553323551),(933,8412728714190879137937),(934,1103511113872875695),(935,32040223946946570214768650),(936,3186995),(937,14315123807345938333762),(938,4624929189827279935860759852187801),(939,1067478470241108162),(940,6936818044912748806259),(942,29319845686869884500394006),(944,3547447),(945,2434136759790973803798492227059736),(947,3350841),(948,3383611),(949,96768768565387),(952,14020088512500852293692),(953,1139539363686260893),(958,3547457),(959,3187015),(960,931007081019790602812944941112),(961,124807925784691),(962,14647165200672710262850),(963,126035128903319903525101618),(964,14942313105852063088706),(965,15052993570294320398402),(966,8670956105228142829683),(969,986405978688807027),(970,851280397144834163),(971,711649014735487006),(972,1139531116610953331),(973,6899902032168378056819),(974,125359426871504),(976,9150593972441799458873),(978,284755528881373903497283764246),(979,3514711),(981,1035908187906162790),(982,3383643),(983,2842911),(985,3514715),(988,716156463526002742),(989,626468692683033505400716730483),(993,986394433817034909),(994,80273610948720),(996,702641815480746012),(997,9334894774494520754291),(1000,14362820694),(1001,277331515939561726010775109666),(1002,14905473674646081077292),(1003,1139531664151781490),(1004,1053922586415644778),(1005,125903880405126),(1006,869297544567668850),(1007,1121520015226773657),(1008,3416435),(1009,3449203),(1012,869297544567799922),(1013,287236849089221411937397956634),(1014,4766930823712604493709898532577394),(1016,1859767),(1018,8670996659618042036398),(1019,36574286124867380446691360),(1020,864793393506418749),(1023,1292583126337929242),(1024,1139544861848600785),(1026,3416445),(1027,7969934802675834208404),(1031,3383667),(1032,118210050777247),(1033,37782326473739374294351901),(1035,1058472368484507787),(1036,309521584070535900715876286496),(1041,8523422703179605229713),(1048,309521584070553915114050027549),(1053,14429708312),(1054,11843327641718031310870),(1059,123705729622155),(1066,9150593986729276547159),(1070,66801121355896757796577416),(1071,8633787881006215995425),(1072,819742553893183542),(1086,5050770654682094807741033244532761),(1090,11806208973589243494429),(1108,1053937980115337350),(1110,819735405792378934),(1112,837768498281513018),(1114,864771402066083904),(1116,8633918497494601515146),(1117,515031116937019153477515935798),(1118,15705260122),(1120,981883686357368922),(1121,1008886590141939808),(1123,12618117929806504124441),(1125,4464634531228745654297),(1127,15101288653),(1129,1302555),(1130,716158662683582518),(1131,29319808829440772280672285),(1134,15436791947),(1135,100067235995702),(1137,6789163014883785252999),(1139,2332704912893443004169322554933273),(1140,15705358442),(1141,27808651550416138681237526),(1143,1058471271858864263),(1144,9187505493131482644637),(1145,129208119844999),(1146,10671595659),(1147,111611974123661),(1148,1013431425616298014),(1149,12618090910408166268998),(1150,12618090910408166268950),(1173,1139531116342124698),(1180,1058451477293686848),(1192,123708548259985),(1197,106114483200145),(1207,15436562490),(1208,1053969871657287846),(1209,9335079445720152088721),(1210,7505115550092362133623752429551632),(1212,284755528844462396549617623062),(1219,1035930730847658123),(1244,124806650757288),(1245,1917158),(1260,1026942225639678146),(1261,1654985),(1262,1884334),(1263,2629919),(1264,2398346975798534291481),(1265,9150621011629736509529),(1266,138553901154417),(1267,1117015863091658841),(1268,10551947470165694996502),(1269,15772262545),(1270,3449209),(1271,36574175444400737622622240),(1272,8264979067335235330075),(1273,8412692696941886718105),(1274,29319698112917294823981078),(1276,12654903332112488210463),(1277,13872496542763753201752),(1278,8486484160886587252763),(1279,2892063),(1280,37782916774043986778521632),(1282,1035907085978312785),(1283,711647912471961630),(1284,11806461178467179749408),(1285,129207382008018),(1286,27808651491857247890653210),(1287,14430060679),(1288,626465367804920604102992543777),(1289,125358889926854),(1290,1679558),(1291,1026937277300359313),(1292,129205167055014),(1294,981870488190722141),(1296,86441553801713007995387935),(1297,864776897878794299),(1299,1302675),(1300,36574286205931623916429337),(1301,10671562887),(1302,12987016787981636935697),(1303,15435956331),(1304,1884267),(1305,14698463371),(1306,1008911880251637793),(1307,15101116561),(1308,11437526296992653131814),(1309,11806479192865622130736),(1310,869296994879168658),(1312,2629947),(1313,8043645194136902647841),(1314,309514328670813196232205615135),(1316,1026944424796725402),(1317,7084369463005371957271),(1318,851266649557827642),(1319,9334921798840996798588),(1320,123709018415257),(1321,37783396492990286909382681),(1322,1139513522008596634),(1323,14429708441),(1324,100067303481398),(1325,972861642084778041),(1326,13688047119174080364604),(1327,29319845736435871566266394),(1328,3514721),(1330,309514329630138468605683433504),(1331,309520072249192106574746091552),(1332,29319845736440270149992480),(1333,2842939),(1334,3416379),(1335,2580767),(1336,37783211917454912755327005),(1337,8265136760946588352608),(1338,1468213065706496006),(1339,1058448728716075162),(1340,837732760126152755),(1341,8412728729038447321282),(1342,9335079445721964486850),(1343,1139536065151566018),(1344,34758831188952601950732314),(1345,1139536065151385753),(1346,9335079445721964413122),(1347,138554371612865),(1349,1035926881885814891),(1350,1139534415413846106),(1351,878304192523108507),(1352,14765744323),(1353,3383607),(1354,12765561280206010277917),(1355,130307900268749),(1357,2810167),(1358,16926990787607296603275286),(1359,16980418780),(1360,3449175),(1361,139103322177693),(1362,26599578080260235488083990),(1363,3383639),(1364,3088727),(1366,896316393150300294),(1367,11437499272096353927190),(1368,16913318012),(1369,139101174358189),(1370,1053968766440915078),(1371,9335079443522806939842),(1372,9150593984536427307062),(1373,2892119),(1375,8301908631562834903094),(1377,1035927981598785687),(1378,16980418748),(1379,16912449583),(1381,1139516821147631770),(1382,981886980864598043),(1384,1062978718233223343),(1386,50478224155869445255217178),(1387,136902151151773),(1388,11677196305),(1389,120410952949907),(1390,127005875372207),(1391,3416411),(1392,2842967),(1393,1544785255830536218),(1394,118208171556999),(1395,12765664863547799822362),(1396,1843405),(1397,107212048482320),(1399,1884355),(1400,8154433764214355206280),(1401,15704768542),(1402,127005875364010),(1403,8486484121853924925523),(1404,8486367051903113371681),(1406,8486340029205837258813),(1408,32947139632030936394186758),(1409,1917031),(1410,557138306461838821665126088838),(1411,129205569708205),(1412,1917102),(1413,139102986346675),(1414,128657894260832),(1415,1135030266030686301),(1417,138554371612844),(1418,123159598211216),(1419,1116994424628682904),(1420,11745411121),(1421,16711704662),(1422,3039553),(1423,118208171557017),(1424,1116998273120780461),(1425,118761685803158),(1426,37783211994006760236449824),(1427,37783211921949166198521888),(1428,2332704912893443004169322554933270),(1429,3039543),(1430,123709823565878),(1431,87421711728787),(1432,7651328086),(1433,7651246166),(1435,37783396492999085485949016),(1436,856757874586221213378177875990),(1437,37783396492986988307603485),(1438,15704752156),(1439,8412701700842472407194),(1440,13872496542762679066649),(1441,9298275992726473170974),(1443,15436316700),(1444,11584848044703789326362),(1445,55616786497414924738887814),(1446,8053899350),(1448,14698143901),(1449,13959880839),(1450,3579439765654531617179110517549393493321203744),(1451,8265127720761850642528),(1452,1053944579131490442),(1453,32039338462675541940060166),(1454,128658297323616),(1455,86446239720617418101612566),(1456,106114617491601),(1458,129207314866311),(1459,581900130890490747562029564038),(1461,309521584070553912365539541018),(1462,1008893188419747873),(1463,15772205195),(1464,129207784136843),(1465,15772377286),(1466,11585343440663337033754),(1467,129205167063215),(1468,8458391268877788209022059355234330),(1469,96722736381154319414001696),(1470,116009148301459),(1471,7084369466306188484638),(1472,936832844864520327),(1474,13651108582383788974135),(1475,1585375926995877920),(1476,123708816728209),(1477,1134992875521056829),(1478,76472970792326687528386754),(1479,309519768837001462063827255318),(1480,68916704763853643288092819),(1481,990912328639144083),(1482,9335079442423026958538),(1483,139104060407989),(1485,842270998598623371),(1486,12685009069),(1487,11745444009),(1488,67706967156870089911959585),(1489,96218408771723),(1490,1053944579131490459),(1491,11585073225236054728730),(1492,14429708423),(1493,2332739577330310856679650824142879),(1494,127005338443921),(1496,14698438810),(1497,1026944424797208770),(1498,1040455769877454919),(1499,1139544860908855483),(1500,581900130816564151433211117614),(1501,129204361732241),(1502,15503909066),(1504,869290946021433483),(1505,564567458592812495182448738452),(1506,105565264421008),(1507,1035907086716248113),(1508,8412728726839155589314),(1509,7084401006900703273116),(1510,9187505493132019597506),(1511,8412728726287990104209),(1512,8412728729038447247554),(1513,13872496542762007986201),(1514,13959913611),(1515,129204361674891),(1517,12953493680),(1519,9150454358654328406168),(1520,14698143883),(1521,15101264077),(1522,1117016417008984216),(1523,10671579283),(1524,12953518253),(1525,15101296841),(1526,139104060383445),(1527,11812519982),(1528,13288824971),(1529,129207314809030),(1531,819750800297426998),(1533,106114617524369),(1534,564566551271195428713596698780),(1535,120410617782426),(1538,27808651491856696322809878),(1539,1292566082363932698),(1540,11806479192865420607517),(1543,29319698144468883111936022),(1544,8412728726838417309849),(1546,26599578080272879938953242),(1547,10551803340134145040406),(1548,711654513233231905),(1549,1425515),(1550,29319845736440270149648410),(1551,2039982),(1552,900821639964467334),(1553,26296202859679909463449626),(1554,1139539913509396685),(1555,139103993348301),(1556,12550660253),(1557,1058448728715903022),(1558,1544765462205054998),(1559,16926990841650492131721238),(1560,878288799226003489),(1561,139101174431901),(1562,96722736381093845670412320),(1564,2028471242300489109506482273075206),(1565,13556654151),(1566,138554170458236),(1567,1544764912113598486),(1568,10551929453568162258970),(1569,130307229155533),(1570,2515308503280075497729613917339700),(1572,542278793642921171429886263318),(1573,15772287115),(1574,123615100291544634567647238),(1575,129758143275051),(1576,8043645193034236928064),(1578,8670996659067816575170),(1579,8080642281020952273055),(1580,114859759342597481028821024),(1581,12765561280205473407007),(1582,37781330205425513064038426),(1583,37781108803955435071840278),(1585,11437373169657520209951),(1586,12654984380961251581974),(1587,1697892797673570336),(1588,36573843362462369485094944),(1589,8412728729037172129949),(1591,15101239441),(1592,1058469622188777682),(1593,869297544366366874),(1594,37783211921946417352228890),(1596,981886983818403975),(1597,12214255663),(1598,37783396492986989851140125),(1599,12215238710),(1600,869295894897729693),(1601,27808651527870649867649046),(1603,284752808613717738307371589654),(1604,940939013525403965817992208413),(1605,1292568831210225696),(1607,1540342129074257942),(1608,284744042757759830836367278102),(1609,1139544860908806301),(1610,1135036313882026131),(1611,1135036313882026188),(1612,1761454),(1613,102816485294234),(1614,12618009843415447429145),(1615,12953518141),(1616,128658296979510),(1617,849303339624973870246088081440),(1618,277331515939597768003812868140),(1619,13651113095330674655303),(1620,105563720744993),(1621,111611101757579),(1622,15436529718),(1623,8486367051903851569185),(1624,7626953570371634206016490371997718),(1625,10551929440373620023313),(1626,819754099772031030),(1627,12765709898993713274909),(1629,986394433816969373),(1630,9335079443521531822237),(1631,11585406521845049909274),(1632,111838699131638170830815282),(1633,15704965174),(1634,15101296785),(1635,981904030141407378),(1636,106114684625049),(1637,222108463186019),(1639,8412584596254762442891),(1640,37783211944481459865616416),(1641,299610809352780439751368302624),(1643,1026944423118971025),(1645,284752808613717738307371589657),(1647,940872213031940002235445379123),(1648,869298094323663001),(1651,8412710713539151020189),(1652,36574249186331140179812377),(1653,29319808829438023770046493),(1654,1414215499172503594),(1655,470969905621178990970151087914569603039238),(1656,11806479192865622130720),(1658,11806479192865622065184),(1660,14462706746241732370438),(1662,1139539913106366621),(1663,711654507393851420),(1664,129207382007955),(1665,1058449279075868826),(1667,106114214731921),(1668,86441553675610017862246425),(1669,129207314825370),(1670,1139516821147656367),(1672,37783396492999085485940824),(1673,26297162157915841098891286),(1675,15772377296),(1676,8670996655769617268930),(1679,106115490029721),(1680,1139544861915488429),(1681,1035927981598785670),(1683,963870937316548747),(1687,127007553306825),(1688,12281839702),(1689,64383048328715367900954771),(1690,13624402059),(1692,2535600816706162261670368614023197),(1693,13288857739),(1694,12987052816778589241376),(1696,15503802503),(1697,128658296782878),(1698,12987070831177367224400),(1699,106115020071065),(1700,869294795520090166),(1701,106115221594269),(1702,7121294492848293650486),(1703,129207784300683),(1704,126455918198952),(1707,103366643761299),(1708,66498447057536491931697290),(1709,869296444452053046),(1711,11408883751),(1712,711654512695975969),(1715,19647258443765338347929626),(1716,67707778714526292569571424),(1717,873796744135131270),(1718,70730646787499311108415622),(1719,9298167906338033598497),(1720,1058472918575865991),(1721,873794544776331398),(1722,195),(1723,87421711728779),(1724,8043645190835213647905),(1725,8265109706362737213536),(1726,14429708435),(1727,11806208973588706598929),(1728,138554371711148),(1730,129207784661162),(1731,111829918476942290041921591),(1732,129204025663563),(1733,102815948292142),(1734,11437499272096421175334),(1738,963870386017198219),(1739,8265010639266368323617),(1740,8412728729037776109725),(1741,8412728729038245871773),(1742,1139547610225057986),(1743,1026919682832433320),(1744,12617969311018801094687),(1745,837756402579759239),(1746,76473708738653579025809588),(1747,1884389),(1748,837756402579406875),(1749,12987070831177165439005),(1750,12885426223),(1753,8412584591307564245127),(1754,986391134678106271),(1755,120407194804371),(1756,8412526042313250930856),(1757,35063091916325800731099158),(1759,810742502202261534),(1760,15705047104),(1761,864790096045736000),(1763,58035339135439730027274273),(1764,102816082665626),(1766,101716571013289),(1768,995415378779332754),(1769,7969898747490334834823),(1770,837765749569536138),(1771,1139539913509036205),(1772,101716638163113),(1773,8264857502583775559738),(1774,8264925057129149480993),(1775,118208171581587),(1777,118210050646163),(1778,702645114417717281),(1779,1026926830530486443),(1781,1135030815786868892),(1782,9298172442927037055132),(1783,6494028618853308776584),(1784,1139544861848338604),(1786,129207717552273),(1787,127005338452103),(1788,1058470170803527855),(1789,1058448728514551943),(1791,1135028616763613340),(1792,136902151110825),(1793,128657893761120),(1794,127005405601927),(1795,8412728724089973784721),(1796,96768768532615),(1798,981870488190181403),(1801,8486511167094544711713),(1802,86871083188271),(1803,990912328639144093),(1804,86742604520875811462660118),(1805,10603585566),(1806,11678236702),(1807,15101149329),(1808,1008911880251703329),(1809,9150404799260976144438),(1810,136355079921832),(1811,1117015867252736089),(1813,1053944579131260967),(1814,8634085150470546735193),(1816,1139516820946280621),(1817,941344690761965702),(1818,129204428857517),(1819,7121294485151041167390),(1820,129204428857483),(1821,9187347845151808798750),(1822,127004197142558),(1823,34760233285634986286137366),(1824,8634112174271495225478),(1826,91819019944070),(1827,58639839069350577686372486),(1828,1121502422637977753),(1829,896308694488260742),(1830,7121262966551994310710),(1831,8412728728488557338818),(1832,8412728725739174199490),(1833,7969822201690302128264),(1834,1008923974476439599),(1836,106390084321065885076029457),(1837,11208482951),(1838,120410617364573),(1839,1058471271456063642),(1840,11584825526706189361181),(1841,12987052816778924843040),(1842,11585118260681968443421),(1843,37783396492986988307562525),(1844,58034269170230913495998497),(1845,62871484833978003927744538),(1846,7084252339176946802713),(1848,12953444525),(1849,76471679385112646035685406),(1850,1058446529491361943),(1851,1008923974476628057),(1852,1117015867252408409),(1853,15772377289),(1854,1026926829993599151),(1855,9150593984536695742522),(1856,106114617516185),(1857,1116991675178483832),(1858,1031447472856350753),(1859,129208053055627),(1860,846818694760842776950768074774),(1861,96723363592960381469196320),(1862,8043492070650799120522),(1863,869298093518168209),(1864,12550856839),(1865,1026919682631073959),(1868,869298094524981417),(1869,65893947393870761792094364),(1871,1062978719843836079),(1874,100617126535303),(1875,103367622207080622914215958),(1877,106390084357094681826557981),(1878,106115221528721),(1880,100617059377297),(1882,126454441320478),(1883,1013428676367556761),(1884,11437499272096421175318),(1885,8375664084311025746090),(1886,810742502202212376),(1887,1053941280395296874),(1888,972877035583225992),(1889,1026919682631098536),(1890,15705358383),(1891,15705358510),(1892,8043618172539943247899),(1893,981871590654828571),(1895,1139516821147631786),(1896,1035908187906162735),(1897,106115221545105),(1898,1425521),(1900,564568365803622983227350941789),(1901,1008905284121591904),(1902,47153494062834282639663137),(1903,702645114417979425),(1905,8633778867209890963487),(1908,27808651491857247890653213),(1909,1008893188151312417),(1910,4543737650481146651058823999266847),(1912,1035926881885814886),(1913,12618009843414642122777),(1914,11437373169657520111647),(1915,309519770017737215563647942678),(1916,129205167055017),(1918,126458199761035),(1919,87421510426759),(1920,1135030266232520905),(1922,123617129618052973334986786),(1923,15705309280),(1924,15033172015),(1925,15033811040),(1926,8412584594056007590023),(1927,15033229408),(1928,10671562899),(1929,8486213926217247629345),(1930,106115489980561),(1931,9150688561780017922200),(1932,106115489964177),(1933,10200932376),(1936,10671538203),(1937,626472621396763309622911492248),(1938,11812552750),(1939,11409891374),(1940,1540347076943732806),(1942,15772377169),(1943,9335061411529963667552),(1944,123315045737123898500644930),(1945,846779546430816403),(1947,6936682921528617214091),(1948,1765467133854670854),(1950,16643981359),(1951,1441187618644877344),(1952,8634116660276319305863),(1953,7651336278),(1955,12482723887),(1956,136354877866097),(1957,2398346977998631338010),(1958,864778000343892001),(1959,8043744286519219970071),(1960,393702715667657787947958591520),(1961,1058472917770395787),(1963,139103322112157),(1966,127005405601961),(1967,544755279439176704206725947536),(1968,8412728727937928937625),(1969,936861432972189832),(1970,8117436690526526218394),(1971,42041297796418856933272514776873041942),(1972,1116998272918880313),(1974,7121240444704224657556),(1976,981871590655615111),(1977,1062978719843836077),(1979,981886983952621703),(1980,8412728728488490205378),(1981,12765583798204147130397),(1982,1134968685258842203),(1983,9335043392731394293913),(1984,8264983604474263158880),(1985,995412625906122888),(1987,11806208971939439173661),(1988,74960116241692341310070841),(1989,7969952807728763314312),(1990,810742502202245148),(1991,98967590600816),(1992,111829881506892948957519927),(1993,9298212975316300472413),(1995,1704131),(1996,8633760840166997958711),(1997,684626315714240545),(1998,36574286124867380379582496),(1999,6862891410292029530143),(2000,68915892990005414580166795),(2001,1139544861848379573),(2002,139101174407321),(2003,1876075),(2004,10551974491763392094230),(2005,80273610948711),(2006,126453636219014),(2007,9298217465724473000070),(2008,80273610948655),(2009,106115422855313),(2010,864774698855833633),(2011,1139535512979595432),(2013,711654513232846881),(2014,9334921798841533825192),(2015,8412584595705207955609),(2016,810742502202146832),(2017,54408008319310178454085665),(2018,139101174341777),(2020,8634085138372831223839),(2022,702645112270495777),(2023,8264843959346414444571),(2024,15436333086),(2026,8043649714780571410522),(2027,284753715345052498618726211606),(2028,1499310),(2029,1499183),(2030,5801393134317497642352485331558432),(2031,1916975),(2032,136355146301553),(2033,1884207),(2035,869297544768921628),(2036,9335065932722649694272),(2038,7121285482350571135129),(2039,963853890657984601),(2040,7895909108658951888924),(2041,702645111263453217),(2042,8265006138415116664865),(2043,1139531664017686696),(2044,6862873421734660751393),(2045,9150422813657874776121),(2046,9150593972440189042721),(2047,8043492068451037167649),(2048,864778000075071521),(2049,15436611648),(2051,8412728721890614984857),(2052,8412728727937257513105),(2053,9150449851754554531870),(2055,8634040080387332194393),(2056,8486484144393913065499),(2057,139103322202320),(2058,106114751733806),(2059,7158178974346951868550),(2060,16644915320),(2061,15436873824),(2062,1917111),(2063,96718677800160054364004384),(2064,16644882552),(2065,8265105217604838694970),(2066,8486466127797655748697),(2067,1135036313881764015),(2068,1135033565102694575),(2070,7674764354758795935880),(2071,138554237116555),(2072,12483747926),(2073,842260551895662704),(2074,96217066455174),(2075,564565645204083058395279679624),(2076,1139534415615557660),(2077,9335079445721561792706),(2080,9335065932722649645114),(2082,1053944578527281198),(2084,106114013339694),(2085,12765561280206010277919),(2086,27808651527885493341773846),(2087,8043645194133748531233),(2088,8634085138376321482785),(2089,864778000343957537),(2091,8634085138375918829601),(2092,7932973748439779303562),(2093,878307482668359705),(2094,8265123235304366096417),(2095,123709555286161),(2096,9335169500119573962904),(2097,1008911880251736097),(2098,7969961800084342595720),(2099,8043645190834743615543),(2100,76471679322053454152736796),(2101,67706967188404633487999009),(2102,96723215973969593341706272),(2103,15704997946),(2104,10551947467966604615705),(2105,968376734893449369),(2106,123709488234649),(2107,136355079848111),(2108,1022419930287661190),(2109,7158178969948368552070),(2110,1292580927314640918),(2111,1008892085954682913),(2113,8264961087019841667105),(2114,986395533261389980),(2116,284753715308100463677694885914),(2118,9150296712868308394014),(2122,10604044318),(2123,63173310847859545213141137),(2124,15637749806),(2125,711654510548230177),(2126,9150296712869919252510),(2130,284754017687192385712879280150),(2132,8264843959344669401113),(2133,4543710409148386094868209466605594),(2135,136128400686889749762659555718424179056646),(2136,129207046324394),(2137,864777999538323489),(2138,299616249518986732075724759071),(2139,916113412467674390415538610231),(2140,12886401088),(2141,1499200),(2144,12765556771658043711519),(2145,104576326557677776622018591),(2146,104579573292723340455665695),(2148,309512515282083774287235506198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc42288a2b00a1 0x1f7c2ab83790bba 0xb3616a8c7e8103 0x356c166806d0349) (w 0x276475b805115e2 0x37fc0868905121e 0x20fc0e487b9030a 0x71c03d881b03c2)) (q (w 0x218c04c804b051e 0x1ec28b85dc80f7 0x81c40d407b851e 0x2224431828f039e) (w 0xad203dc51700f6 0x12c0f1883f120a 0x7ac48581e71036 0x243c431807b1202))) (q (q (w 0x105c2818bc280f7 0x304442e85de8133 0x24046a38e4c834b 0x1ec0a487b92106) (w 0x22ec8418900851f 0xa3c07281a31c9a 0x29c03f8079034a 0x1ec482890f0146)) (q (w 0x240477f9082814f 0x68c06e83eb115a 0x69603d8079035e 0x1ee484183f31201) (w 0x1ec03c81a50292 0x3e2c703409d813a 0x243c246809d1822 0x393204ec07b120a)))) (q (q (q (w 0x97c3dc41a58796 0x6a40d289012106 0x243c0a9814913b2 0x420a0d2c07b120a) (w 0x394726890110c2 0x274050874b034a 0x1ec482890f014e 0x353413081bc813b)) (q (w 0x243c1b783751c9a 0x5140a0807b120a 0x6960e49082814f 0x6f412883291969) (w 0x381c2d78b210152 0x1ec482890f050e 0x5140a081a5082e 0x692054c901013a))) (q (q (w 0x243c05481459822 0x240404e8141120a 0x2a403f81448153 0x1ec482890f1202) (w 0x29a054c09d0282 0x1ec0548d5b00fa 0x3bfc45640a7813a 0x1ee40a580dd0346)) (q (w 0x2a603d8079014e 0x2404054874b2105 0x2414487807d1ab6 0x282054c09d00f6) (w 0x6f41948cb504a2 0x243c14385ab1642 0x420a0a0c07b120a 0xf7c0a0814591aa))))) (q (q (q (q (w 0x27409d80a900f6 0x50672680a08277 0x381c0a241a386de 0x68c480813b0146) (w 0x27403d8905121e 0x381c0d2409d8152 0x2a4482890f0146 0x29c04e814b01ce)) (q (w 0x504480413b80f6 0x2a404e8ec10276 0xca41bd409d814e 0x1ec482874a814f) (w 0x4c40e340a9921e 0x1ec6a689012106 0x2a404e80490082 0x4e479b87b88093))) (q (q (w 0x10403d81310386 0xfba098c049013a 0x4c48418901027a 0x4e604e80490152) (w 0x145c0a6895b1ab5 0x2a409890831202 0xfaa09cc07b0272 0x1ec07281431c9a)) (q (w 0x4c484189010272 0x12604e80a90092 0x23d412987b90291 0x35347408bf71992) (w 0x276024807b07de 0xf3c0de829707e1 0x27603d809d1ab6 0x24040f980b71215)))) (q (q (q (w 0x206c482890f013a 0x2d44444409d8092 0x242c25d81dd1e02 0x206c244807b0096) (w 0x1ec482890f1b32 0x401a054c09d0092 0x23d444441318b5e 0x2a4098890b03ba)) (q (w 0x243c482807b013a 0x22240d380491036 0x2a4098890b03ba 0x1ec482890f013a) (w 0x176a04ec0491036 0x39c48789050326 0x64c098807b013a 0x2740738905121e))) (q (q (w 0x2184444409d80f6 0x206c04e890b03ba 0xc32024c07b0092 0x145c03d8905121e) (w 0x24445d688de813b 0x21f45ef8d4d0cb6 0x24040f7881b1c9a 0x20fc04e890b03e2)) (q (w 0x2a648a807b0092 0x7c448083cb07e1 0x2a4024883f00f6 0x7b45e7881a8263) (w 0x242c28b8bdb1202 0x1ec482890f0262 0x2a60548049107e 0x206c4858517179d)))))) (q (q (q (q (q (w 0x241448781ed03e2 0x1ee024883f00f6 0x242c0f78d491035 0x2a403d8901013a) (w 0x3c5a024c049107e 0xf4c3748a7f17d6 0x27672785d880f7 0x31ac2d784b11ca1)) (q (w 0x243c6cd409d813a 0x2a65968517120a 0xcca098c66b0db5 0x193c608413991e2) (w 0x17643b98bdf0dd6 0x172209dc5b107a6 0x2e7432b413d893e 0x2c0f38aea8283))) (q (q (w 0x16b420e8fe92072 0x21ac0f188448287 0x235c4454145926e 0x219449289272046) (w 0x26120d1c337004e 0x56c4c941a59f9e 0xd4463386c8834f 0x69e0d3887e835f)) (q (w 0x140c0a68c211f05 0x98632586de84bf 0x1e3c39c8731075a 0x90421d802b0842) (w 0xa1e6cb8a348483 0x2c0088e6912ad 0xad600a9036851f 0x2f0c1b783750025)))) (q (q (q (w 0x74c43a42cd802a 0x54a16fc9971132 0x3a0a9cf0d0082 0x5a196c36f06ea) (w 0x2b12199c8c303ba 0x36fa16fc2df07a6 0xda4835837b9d02 0xf4c4438f15050e)) (q (w 0x3b5221dc89f0cba 0x38844ce83d320d6 0x21fa244c1bf0b62 0x12364378865216a) (w 0x73442090a51091 0x417c2a98525091a 0x96c60c840d0972 0xec35383630096))) (q (q (w 0x12360df9053046e 0x40e454281cd1089 0x1a9c2cd857d091a 0x73443a448d837e) (w 0x381c72844af909a 0x123408781cd10d6 0x1a9c2d485ad095e 0x1222246c1bf1832)) (q (w 0x195c78d848d03b2 0x16c471083d320d6 0x40d2244c1bf091a 0x289c69d848d91e6) (w 0x213c32b8851084a 0x214c32d865d0cb2 0x2134422841d095f 0xd1c61645539072))))) (q (q (q (q (w 0x39dc61982f111fa 0x16ee11b892f131e 0x3a2447e8a2d1049 0x249a2e4c7a714c2) (w 0xdc476d464b9ff2 0x1d7c2e4852f1c4e 0x9441a3864b1d72 0xda478a83f107de)) (q (w 0xf4c2dd865d0cae 0xd8c02580f7046e 0x169c2da85530076 0x172624485b10b66) (w 0x38fc30486af1285 0xd3c83382890266 0xbc419b8eb90682 0x7ec0f88e888c13))) (q (q (w 0x181c35789988c97 0x26142618f910a26 0x1f84325852f1c4e 0x18243af875b0f4e) (w 0x14be01d83370af2 0x389a2b1c8d30ac5 0x154c29780490d66 0x16cc2d385b50912)) (q (w 0x158a297c5b10b92 0x38844c285638986 0x35e22bcc7a315be 0x1e8c56f85790ac6) (w 0xec2a9852f0c96 0x16cc2d385b50912 0x16c42e48e210afa 0x14bc07781c88a5f)))) (q (q (q (w 0x16c42e48e211fea 0x16c42e48e211852 0x23d45d488b48a5f 0x14bc2d88e211bbe) (w 0x2ea47d886568aa7 0x377c1e98f1511ea 0x72418888c28ac7 0x158c6ef85b11752)) (q (w 0x122421d88f50a5e 0x4646b443118b62 0x4645978d7a8233 0x154c0f8843b91ea) (w 0x14bc1888e210c1e 0x7c485443118b62 0x14bc736893c8a5f 0x6cc40f452f8c1e))) (q (q (w 0x219c4218fe903c2 0x14bc2d481451282 0x19c0e141b38622 0x70e81680a31b2a) (w 0x78e42681e310e9 0x40b40518067038d 0x78c38584551c0e 0x3794297814520a6)) (q (w 0x16b40d981e3150a 0xc440a2852f0b52 0x11545e481c2828b 0x6ce542870b1c0e) (w 0x16a40a283630622 0x4cc85241c38b5a 0x4ce0ad80f711ce 0xec0f1c6bb0891))))))) (q (q (q (q (q (q (w 0x21d47de88b10266 0x15f410c8213109a 0x3f141b1804b0622 0x100470f4455828a) (w 0x70e22a81c30aa7 0x70c4c489550365 0x16a40a283630622 0x21220d9c5ad0b36)) (q (w 0x70e412886f03c2 0xec11b81331039 0x78c0f083630096 0x166c0e181450afa) (w 0x1abc43f44558622 0x158a2bcc3570ac7 0x3ae43af87a71d4e 0x3dc43284490af2))) (q (q (w 0x11540f1803b046e 0x70c0a283630096 0x6ce188859b0366 0x213442284af1509) (w 0x4cc44541b38366 0x12e4728803b046e 0x20e444a8c1910b6 0x6cc47c88911132)) (q (w 0x12242be859b0b5a 0x5141b1804b0622 0x70e7dd88968367 0x3f340f1c65d1bb9) (w 0x13222ac3cd1e2a 0x21d422a8fc3142e 0x104c20881e510d6 0x51418881b31f8a)))) (q (q (q (w 0x28412b83f2895f 0x19c22a8fc305c2 0x2ea46be87c9038e 0xfca2b1c1e51f8a) (w 0x3f0c75c82e1068e 0x23f43d484550ec2 0x8dc7f880f710ca 0x2adc43785630076)) (q (w 0x79443a886b095e 0x70c7e283630096 0x51424483110366 0x255c259804c88ab) (w 0x3c540f1899c895f 0x168c2578edb079a 0x4cc4c2859f156e 0x15f401d8237124e))) (q (q (w 0x5147e283630096 0x1154438899712ae 0x722099c3110366 0x2fec78541198232) (w 0x4cc08c81c700da 0xc440d981c308aa 0x32fa099c1450912 0x56c3da845d0e0a)) (q (w 0x4f20f1c4c3152a 0x38040268a611c4e 0x2e9c7e1876f05c2 0xd8c025839d079a) (w 0x167c2d1845d11a6 0x8dc42081e31092 0x212c41b846b0076 0x15f47e28133108a))))) (q (q (q (q (w 0x6cc0e183630096 0x1360a284890622 0x209c42581e110e1 0xc440d9804d1dbe) (w 0x71c5158b56809b 0xdd41b78eda8267 0x1a2c1f7899b1a42 0x19f47c8839d0c5e)) (q (w 0x1c143f18ba70716 0x130c54a87b50f62 0xbc44698133130a 0x15f401d8237124e) (w 0x21c41b1804b009a 0x3e32099c04d14ae 0x2c2209ecfc103d2 0x41c76e806f0c7e))) (q (q (w 0x9dc0e380c30292 0x4f44718e8104a6 0xf441df86e3079a 0x4cc02683ef07e6) (w 0x20b2061c0c116da 0x195c330887903d2 0xdbc09e8ab30ca2 0x4cc061837506f2)) (q (w 0x30e02680c116da 0x4ce55986511611 0x19741718967009d 0x30c04081330542) (w 0x289c0ca413d809a 0x196475f81c71a9e 0x195c7408f8f1372 0x2047d28133027a)))) (q (q (q (w 0x4f602680c30b36 0x2a5435d84c30075 0xe1c3b784490f66 0x3e3445882f102b6) (w 0xfc4664839d1182 0x3e94099857d027a 0x166c04083630096 0x4cc527804d0186)) (q (w 0x30c02686d50102 0x3f040f38f8c8103 0x103453f41339b86 0x84c09ec1430aaa) (w 0x30c2d4804d0266 0x86409e41338102 0x30c09985a90102 0x85c09e4133809a))) (q (q (w 0x16a402680810266 0x85c54140818186 0x20461880c3009a 0x230485a88b08267) (w 0xde41b78e831b7e 0x1aec01d823715e2 0x166c2be84510892 0x12c0268c31009e)) (q (w 0x4cc0408f4d06c6 0x20a2099c0c30ba6 0x40e454288f9039e 0x10540999006827b) (w 0x16b40408c31027a 0xea040c04d0186 0x3ef445890b5022e 0x86410b86d31312)))))) (q (q (q (q (q (w 0x166c2be804f12e6 0x7447f483630096 0x13e02689512072 0xec11b90b52081) (w 0x17742ab854712da 0x12c0278955096a 0x23e40e88fe906c6 0x15f42cd89512072)) (q (w 0x23f2025c081009a 0x2612027c4c315c6 0x3b6a061c86f03a6 0x3c545598e81079a) (w 0x4ce0e9899d0c42 0x21ec32e90690cad 0x3a0473941338266 0x3b5409ecf151566))) (q (q (w 0x12c8318133113e 0x28420a1c081009a 0x5ec456415b8532 0x31418441b382ee) (w 0x78e1cb81b9064a 0x232a0f3c323060d 0x2cac7c842778d1a 0x297485b42e39b1a)) (q (w 0xf8c1c1867e8623 0x1ef4316877d101e 0x30742038a690f8e 0xc8e29684c31cc6) (w 0x21ea192c1830dc9 0x5221c1c92f19d6 0xa040284045808a 0x39472981b5036e)))) (q (q (q (w 0xa060348269001e 0x145c47e82f1187d 0x5fc27e43878a4a 0x3a4c7d38ebe879b) (w 0xc9472283cd0786 0x5fc64d8e92879b 0x129474f81ff0bf2 0x8d430883cd04e2)) (q (w 0x7fe35e8325045a 0x95471243cd9432 0x95636784310c2e 0x35d412a8a2720f5) (w 0xf342f582bb0572 0x7fe32b86af03fe 0x9521e6c4c304ed 0x289c81a8e05046a))) (q (q (w 0x1af419286af0bd6 0x289c81a4095812a 0x195c0ff809484ab 0x7fe2c58ae6812b) (w 0x2262192c59b153d 0x11560b2840d838e 0x116c494908902aa 0xa4c74f898904ba)) (q (w 0x243c0138c970c76 0x1af435d86571356 0x369c32e8659052a 0x84c2fc84190bea) (w 0x26aa22ec9af0432 0x3a7c76a44899f4e 0x97477489af1252 0x1224149863b08b6))))) (q (q (q (q (w 0x40e410985f50432 0x17ec373839d082a 0x262454f857d0bf2 0x1f6a192c45d064a) (w 0xb7c6db8be11456 0x85c10982191f86 0x1b9c1e985b9132e 0x2a7c19285f90bf6)) (q (w 0x369a16fc4190836 0x55c2064415852a 0x1f1c3828ba702aa 0x1aec4db87371cc6) (w 0xb7c20a8da70d5e 0xd8c1e9890f10ea 0x265c10b82130432 0x17ec373839d064a))) (q (q (w 0x24a454f857d0bf2 0x3e24191873685bf 0x1abc35e86bb136e 0x84c10c865f134e) (w 0x265c4ac88c5042e 0x11545064323864a 0xa4c31d845b04ba 0xe7410985f50432)) (q (w 0x15f42fc85fb0dce 0x10364c48929153e 0xa5419181c71d09 0x370c192865f134e) (w 0x26ac10b82190426 0x6b42d38989081a 0x86449482df07b2 0x17e42fd86e7042e)))) (q (q (q (w 0x2a2a0d6ca9f0afa 0x85c10c82130d5e 0x197c35d89a685bf 0xe744878cd312ee) (w 0x21d40f58a9f0afa 0x17e42fd86e70792 0x3ef46e18325132e 0x85c10c8213035a)) (q (w 0x2a2a16fc2df136e 0x86410982df0d7a 0x11941494217842e 0xf242dc82171356) (w 0x8643738a9f035a 0x10642fd82130bea 0x117419285f90836 0x84e74f8656835b))) (q (q (w 0x42210bc59d1c2d 0x14b44f7421986ca 0xef41f8429386a2 0x2a3c2ce8a9085bf) (w 0x6b48038c188647 0x1ab43c984e0864b 0x143c55486cc87b3 0x105635e8fd0881b)) (q (w 0x10664f481650ffd 0x11a40388af51375 0x11562ee8e208837 0x3a445b983651d8d) (w 0x49628f80cd024a 0x44c6b98ed10cad 0x4960668403024a 0x4941b2c4e10d59)))))))) (q (q (q (q (q (q (q (w 0x49635e851f019a 0x28d403c8bf1036d 0x6da22ec3631952 0x1172035c06b00de) (w 0x374426d84f90bb2 0x4920dbca33198e 0x98c5a4441b8836 0x24ec4c6892510de)) (q (w 0x1c9c5368adf0ace 0x195c0358b5f1d92 0x3bc22d84690836 0x10540db8363097a) (w 0xf6426d84f91ba2 0x1274066851f024a 0x111a035c1251466 0x6b42b584670806))) (q (q (w 0x5ec6548d12824b 0x12f4092857702aa 0x1f44233841f06c6 0x33420a80ef07b2) (w 0x177a092c06b0a3a 0x77c4a341b7896a 0xf6670a865684c7 0x136c20986bd0865)) (q (w 0x14740668035024a 0x14741b2412580d6 0x2ad220ac0cd00d6 0x81420a86bd1b0a) (w 0x1ac01a81250402 0x26ea035c0cd0806 0x334096803516e6 0x93c584412580d6)))) (q (q (q (w 0x2db2127c6af1c4a 0x93c4b844159ab2 0x2dcc0198b53024a 0x1ac066812d006a) (w 0x49c6e880b6824b 0x1ac06681250806 0x196c4c5424f835a 0x12ec5a9441b931e)) (q (w 0x104c035812d049e 0x33409284db082e 0x11764fc850e849f 0x2d8480144898a5a) (w 0x106473f44a593ba 0x12946fd81df08ba 0xa5439a80ef13ba 0x136c20b846d0066))) (q (q (w 0xd424e845b000a 0x93c0db8b53093e 0x12f4035812d004e 0x331c6e884e1081e) (w 0x54a22ec0cd024a 0x24ea0a9c1ad1a42 0x12264c989850912 0x54c244845d2035)) (q (w 0x13dc27c80ef081e 0x105c23682950e6a 0xd424e800509b6 0x93c0db8b53093e) (w 0x331c6e884e1024e 0x3340968027024a 0x35120a9c4bd00d6 0x14b422ec50f1576))))) (q (q (q (q (w 0x11b632d89c11386 0x14b430d8a5b0819 0x3bc236898b1326 0x11744e8440d804e) (w 0x406c206898f1cf2 0x54c207802701de 0x12f45a9849f052a 0x136c27c84e1005a)) (q (w 0x93c6638dd1036e 0x3340968127024a 0x1e5a016c51f00d6 0x764420406b8666) (w 0x76442441259116 0x147424d4153912a 0x177427a8192836f 0x93e0d68403016e))) (q (q (w 0x34ea206c29513b9 0x13cc031445d8a3a 0x6b420180638326 0x176c5e88cc688db) (w 0x100c0948a510bba 0x6da244c1ad019a 0x2d4c24441b788da 0x1ab20dbc46d036e)) (q (w 0x175427a846d89ba 0xb40db811f019a 0x1224279846c8913 0xb40db811f019a) (w 0x1ab472f84e0836f 0x6da236c1ad0806 0x18e0d6840300c6 0x100c6b98d27038d)))) (q (q (q (w 0xb408f811b019a 0x47c2368b09036f 0xd92236c02d019a 0xb408f846d030a) (w 0x3347d8411f819a 0x6dc32b802d0236 0x1aec4dd411f823e 0x105c22f84da836f)) (q (w 0x11b62b781c686cb 0xa52244d0351151 0x3347d544a589c2 0x13766da84a4895f) (w 0x137425287f51151 0x1aec20182011ad6 0xb481a84af0f56 0x100e0d680cd040a))) (q (q (w 0xa540e3856f09c1 0xd424e811d019a 0x389a252c02d0806 0x43408e8063081e) (w 0x159c20d4063805a 0x1e8c56f81c702aa 0x12f407780630a1e 0x474270811f004e)) (q (w 0x11b422d80cd005a 0x100c01a849d094a 0x11746ca4063805a 0x100e0168063023e) (w 0x104c69d82950865 0x1406684e109b6 0xb4201811100c6 0x100c5f0802c8807)))))) (q (q (q (q (q (w 0x351c007402d80c6 0x3e82031c1ad12b6 0xb7415c80a1049a 0x6b4134832d00d2) (w 0x28474082808143 0x348c0368269065a 0x27400283630d76 0x284a050c1ad0022)) (q (w 0x9360d685190a82 0x1c44ed85730141 0xd8c12686bb1a46 0x6b40168011000a) (w 0x4b435d812313ba 0xfca038c363000a 0x6b466740a184a6 0x4b60d683ba8247))) (q (q (w 0x93620b84630d81 0x2a0a134c1ad0839 0x6b453f4281835a 0x100e0d68a848777) (w 0x2eca20bc1ad13e5 0x6b455b441d835a 0x118e0d68b9488bb 0x64a236c1ad1721)) (q (w 0x6b45e44193835a 0x12be0d68c54894b 0x304226dc1ad1799 0x6b400944dd835a) (w 0x3e0d6800e8027 0x2762004c1ad0011 0x6b467344e1835a 0x13d60d6854c89e7)))) (q (q (q (w 0x120a27bc1ad1979 0x6b459f4483835a 0x111e0d6844689fb 0x2e32095c1ad0255) (w 0x6b46d94519835a 0x147e0d68a7a8a3b 0x39f22a6c1ad1b71 0x6b476c4555835a)) (q (w 0xbbe0d682ee8ac7 0x1d2a2b5c1ad1ec1 0x6b45fe456f835a 0x15e60d68ec28ae7) (w 0x145210fc1ad043d 0x6b45e84515835a 0x16a60d6903a8b47 0x367a2d9c1ad18d5))) (q (q (w 0x6b43aa45b5835a 0x129e0d684a68b73 0x1b822e4c1ad1ca1 0x6b452445f5835a) (w 0x17ee0d689728bf3 0x285a304c1ad1785 0x6b4749461b835a 0x18ee0d68fbe8c43)) (q (w 0x3672245c1ad0915 0x6b4477464b835a 0x19ae0d687ba8c9f 0x3c32368c1ad0ead) (w 0x6b437f46d3835a 0x1b860d688228db7 0x397a371c1ad19ad 0x6b43ce46e5835a))))) (q (q (q (q (w 0x1c2e0d68f788dff 0x2da263c1ad098d 0x6b430f40b7835a 0x1cde0d687f48c3f) (w 0x1fb239cc1ad1bcd 0x6b468c474b835a 0x8960d682248eab 0x65a3abc1ad2011)) (q (w 0x6b41eb4197835a 0x1dce0d68a7c87af 0x2f3a04cc1ad0131 0x6b403d4793835a) (w 0x2760d6809c80f7 0x4e2186c1ad0619 0x6b409d4139835a 0xad60d682b48277))) (q (q (w 0xcb2166c1ad0599 0x6b42a8432d835a 0xc7607b831c835b 0x11e409a90af026d) (w 0xb1403d88a488f3 0x20e436188910e6a 0xb1439a407b8a12 0x20e403d85b1114a)) (q (w 0x1fcc1f086c880f7 0x203c1ce888d07c3 0x41e433c8d0306d6 0x9c48138df70bc2) (w 0x226c579868d0daa 0x227c32e86570cb6 0x4c21b5c8090ef2 0x1b54446864d074a)))) (q (q (q (w 0x4c644588090ef2 0xd8c05b869d00f5 0x1424261836b0262 0x1ee44f868d1122) (w 0x216c03d86bb1125 0x1b542af858b0d0a 0x227c32d889b0afa 0x1e5c3098bd680f7)) (q (w 0x12745de84310dae 0x1ec44a84650ae2 0x226c579857d0daa 0x227c32e86570cb6) (w 0x224c34e897880f7 0x351c1bd41319072 0x1abc75a436b86d2 0x40c1fb437b913e))) (q (q (w 0x1aec11b4551929e 0xfec1fe8b848c27 0xfec1fc90c08c9b 0x159c790888e8cf3) (w 0xb3c32046798cf2 0x19e2167c46509fa 0x18e227ec3fb07f2 0x19e62328c97152e)) (q (w 0x11943cece7b0a31 0x197447244d589aa 0x1ef42de47ab92ca 0x259432d895c8f63) (w 0x1f9432682950f73 0x1544570853c8c9b 0x1aec4478953129e 0x5541fc817f0312))))))) (q (q (q (q (q (q (w 0xa5433f82e714ee 0xfec1fe87e50f72 0x247c4b2865912c2 0x125a0bfc7ab0c9a) (w 0x11a45cf8a191f6e 0xfd45cd84271a9e 0x19fc173839502fe 0x247c13882951bee)) (q (w 0x1f9432c89610c9a 0x1ee44b283fb07fa 0x62c4a9417f8f56 0x37dc0aa83f50ace) (w 0xfe41388a77092f 0x19644b0464d87f6 0x1ecc3dc89650c9a 0x340a326c7ab02fe))) (q (q (w 0x19644b08271092e 0xfec1fc864d0f2a 0x1ee43d58965066e 0xaea24bc17f0f66) (w 0x1eac13984690c8e 0x3bc08e83f68c9b 0x254c5d584fd111e 0xfec1fe843116e6)) (q (w 0xfd21fec9610542 0x19644b083fd0c9a 0x259424b891f05e2 0x1ecc3d387b90f56) (w 0x159c4a943f582fe 0x3bc0e581550302 0xfe42a883f7111e 0x5fc3d987a707f6)))) (q (q (q (w 0xa543dc83f50d76 0x65c2ea417f8f72 0x5fc35e890287eb 0xfde32d896482ff) (w 0x5fe1fb817f12b9 0x342a1fbc3a31cc1 0x3bc08f81c102aa 0x1df458c83e6823f)) (q (w 0xfee0c9849a87f3 0x7021fec3c11e65 0xbd449744979916 0x127428d846289fb) (w 0x15c40c6446388ca 0x3be411c451b8aee 0x326c2da42399432 0x15461388ef91b92))) (q (q (w 0x702326c4cd1a65 0x754446467f980e 0x1a0e3418843103e 0x1e56448905b1089) (w 0x19fa147c015051d 0x1abc4dd47ab82ca 0x1eee32c89d08f73 0x2cdc35d852d004d)) (q (w 0x15fc62247c99376 0x24ba2bfc17f0b02 0x251c48a89cf203e 0x1aec01347db93a2) (w 0xf9c3ba8a931dea 0x3da448a82af0552 0x34e23efcfe307be 0x5542a847ed8b22))))) (q (q (q (q (w 0x398c4ce47ef9882 0xf623fac57d0b36 0xd9c6a38f8f05aa 0xd9e1de907307e2) (w 0x151c83282570299 0x9b43ac425781ba 0xb744a3426d878a 0x11fe23f87d2878b)) (q (w 0x1f523e9c1a118b2 0x11d402f828b0df2 0x68436f80b90042 0x20140e08cb70aca) (w 0x1ddc39287ad0e3e 0x860bf858b0eea 0x32dc2b280b91601 0x200c3e940b98b16))) (q (q (w 0x2e43da87ad0e46 0x11dc5ad40b98b16 0x6840cf8565015a 0x203440187230f5a) (w 0x2b62c580b90dbe 0x68462c847f0dbd 0x704393871f100a 0xafc048808f015a)) (q (w 0x90c15e8b770cae 0x162c0108c091d16 0xf7c46889d11716 0x263c43d889f0c4e) (w 0x26742fd882e811f 0x227c32281d3039e 0x1fe44f040ad90f6 0x1abc4e740b9928e)))) (q (q (q (w 0xbc443d889f0e12 0x1e6432a41a1925e 0x3e3c3fa8b9717e6 0xb6416a849f0f7a) (w 0xe4c4fa8725083e 0x39e40818c41154a 0x1b6c4ce86bb12fa 0x227c05686af139e)) (q (w 0x5540d08853125e 0x310435d897c815b 0x1c0c3ab882f039e 0x10f4732899d0ede) (w 0x234400a80ad13a2 0xbc443d889f135a 0x5dc0d08853125e 0x5fc0aa81810312))) (q (q (w 0x31045048b4c815b 0x1dbc3b487030eea 0x251c3fc909b07ee 0x60444f8155015a) (w 0xbc42fe817710f6 0x2b648a8189125e 0x1fe449781551e95 0x6044a3909b0312)) (q (w 0x18e20d0c65702ee 0x1194505859f0da2 0x1adc121c9bb192a 0xa2e06880150d5a) (w 0x1adc06880150485 0x26743ab882e8487 0x227c32281d3039e 0x99439342bf90f6)))))) (q (q (q (q (q (w 0x25f40818c410cfe 0x2744417832f075e 0x227c0aa859b1bea 0x245443d8189125e) (w 0x15f44de86630516 0xafc4dd80d11416 0x540c081770486 0x103c1978e7884cb)) (q (w 0x267439287bd0b96 0xe4c6208b308727 0x26ec505857d04ca 0xa2c48a8243057e) (w 0x227c0688155002a 0xa54121c1770302 0x90c35e80ac84cb 0x40c70c8c40815b))) (q (q (w 0x1aec48a897d05e2 0x2b432b81a106c6 0x24bc0c0889f02aa 0xafc13282430312) (w 0x2b600a818102ee 0x1fda0d0c2f51171 0x90e4e7899d13ce 0xafc0ec859d1339)) (q (w 0xf42514265913e 0x182c120428b82fe 0x27b418e85110d9a 0x1a543b08aa7100a) (w 0x1ef43df87c10d26 0xd5c7318f9d0f8e 0x15f44d688d104ca 0x9060bf889f0206)))) (q (q (q (w 0x2b414a8d0b1375 0xafc62f426589b2 0x342c0db439390f6 0x271221ec0d3015a) (w 0x2b40698d0b145e 0x24ac7d187f888eb 0x904304885288ef 0x1abc4ce8e79139e)) (q (w 0x227a120c97d0b3a 0x2ffc49782410726 0x245444f81030aea 0x125a120c97d0d7a) (w 0x56c6d489471ed2 0x24ac1248fa308ee 0x227c081824113a2 0x79c18383210396))) (q (q (w 0xb9c23a86bd122a 0x3400a8d6b018a 0x34c0568d0b000e 0x31621e897d04ca) (w 0x342c006823316b1 0x342c584415b9376 0x3d72119c0ad03cf 0x3e3c120c9bb05b2)) (q (w 0x31417d8233076a 0x8ce06980ad1a16 0x11b2124cb9f1f1d 0x1fdc73c83938846) (w 0x85c279899d0486 0x99400a883110f6 0x2e4c2be80ad17fe 0x2672121c3510d86))))) (q (q (q (q (w 0x227c15f81df042e 0x9943878242842f 0x1ee44e7424393a2 0x9241c686e70486) (w 0x342c32982fb122a 0x85c1328bff05fe 0x346b580ad0396 0x3141198947000e)) (q (w 0x3146e4801501a6 0x34c6858b09015a 0x1f0c4a340d3815a 0x8ce44f82bf03be) (w 0x2b40698a77183d 0x5422342438f72 0xfec73c4249815a 0x3684289841f0d5e))) (q (q (w 0x40c00a84bd09a2 0x147c24d43fb92fa 0x26741198b868847 0x8ce2be8a610846) (w 0x14442d182431cf1 0x2e4c119841f084a 0x25444f810307f6 0x54150839b04ce)) (q (w 0x24544be8265015a 0x22e421ec0d30f4e 0x54134850101a6 0x119422f80ad001a) (w 0x108c73c44759726 0x144423a86af084a 0x227c08187a7002a 0x108e5c9897d122a)))) (q (q (q (w 0xbec28086af0d51 0x107c119847581a6 0x99400a8b930846 0x1abc3858e788467) (w 0x13442b48da10a4a 0x1e9c00a8233097a 0x9244be8915113e 0x72c1988e468467)) (q (w 0x99400a8007087a 0x2b41198b7d1726 0x108c23a88b88847 0x9242328b7d1726) (w 0x994056800d0466 0x9262b484468467 0x68600682ff0341 0xbfe37286e11375))) (q (q (w 0x2b400a86e52039 0x105473c85ce8847 0x127c0c987bd133a 0x10941fd849b154e) (w 0x197c4de86e10d5e 0x117c1348423122a 0x31c26884d7001a 0x92406681cb113e)) (q (w 0x2b400a86e5138a 0x2b400a82490aee 0x79e05681e7019b 0xd02124c0ad038d) (w 0x1db438083fb9c56 0x2b40668d0b001a 0x99449782f103ce 0x1d6c1fd441581de))))))))) (q (q (q (q (q (q (q (q (w 0x2b40668d0b001a 0x99449782f103ce 0x397436f43fb81de 0x27444a383a50c56) (w 0x24bc68589c51256 0x10541c283fb100a 0x251c1d2826505e2 0x2b4066892b13a2)) (q (w 0x75c5c743fb925e 0xc9c183441581e6 0x1052062c265018a 0x35406e8853069e) (w 0x24bc132894707f6 0xcdc0628249113e 0x2b4066892b13a2 0x4e473b8134864f))) (q (q (w 0x1fcc417878103aa 0x2a4c0db82ff0e32 0x99400a8eb90ebe 0x35c495892f1a16) (w 0x37442980f301c6 0x33419b80c501aa 0x35e124889f015a 0x32047c782d91c01)) (q (w 0x35c1a38357139e 0x35407080dd10a6 0xcdc06280cd015a 0x348a062c1e7064e) (w 0x49c640827b0d76 0x334685800d000e 0xc9c1248337015a 0x35e1a380c503ce)))) (q (q (q (w 0x3861f78e81098d 0xc9c0f3834701ae 0x9ee2ce80b681af 0x273c73c870f0d95) (w 0xbfc1bc80e085ff 0x99400a810b04f6 0x38605680cd1256 0x1fcc07086bb024d)) (q (w 0x35c75c8a931376 0x342c19380c501de 0x24bc13280ad019a 0x316124833703ce) (w 0x1abc2ba87f5139d 0x317c39289d10f7a 0x1aec4be81031882 0x24bc1788d0b1376))) (q (q (w 0x31415f8da910f6 0x33400a8249113e 0x2452062c265015a 0x342c0f380c502b6) (w 0x1f0a062c0ad019a 0x251c06bc6ab01a6 0x85c49585a107fa 0x2b400a8a27057e)) (q (w 0x3140668b9304ca 0x16841fe80d681c3 0x2e4c13280ad1256 0xa3206bc0cd018a) (w 0x33468580d30482 0x56e06283b5015a 0x3b406a81b7024d 0x17042588cc90cde))))) (q (q (q (q (w 0x2ffc68581a104d2 0x2b2c0668b9301ae 0xe5c1dc8f8f05b2 0x541da80ad02b6) (w 0x1ac44e740ed818a 0x214c0938a5303cf 0x202c3b889ce824f 0x197c4de82330d5e)) (q (w 0x342c0d08265138a 0xe740668b930afa 0x56c1cb8acb13a2 0x49a10bc0c5015a) (w 0x35410b8c570216 0x3b42cb8503133a 0xe5c565839d13a2 0x99406b887b02b6))) (q (q (w 0x33468581a11726 0x8ca06ac0c5015a 0xf8c4dd877b0d76 0x2b40628d0b0342) (w 0x3544a380e1019a 0x35c1218f6881af 0x9941cb839d0662 0x33468581a11726)) (q (w 0x35606a80c5015a 0x140435486af145d 0x271406a80d305f6 0x3145c982651a16) (w 0x342c58480ad019a 0xfda056c0ad019a 0x3e3a062cfa914de 0x2212066c37506de)))) (q (q (q (w 0x3561a780d3907a 0x35e42985f52165 0x2a7439287751e7d 0x263c4978acd1a12) (w 0x386429834f04b6 0x3b64ee82391375 0xdf43444127852a 0xb9c25e83ef02b7)) (q (w 0x1eac1c58419073a 0x1bbc12e845b0c6e 0x29b414a89bb1a46 0x34244a38727013a) (w 0x103400a898f01c2 0xcdc0938acd125e 0x96c42980ad000e 0x3312070ca27113e))) (q (q (w 0x1e4c093c4b5094e 0x214c07081d5105e 0x386513889f002a 0x2dc18684e10dfd) (w 0x38600a80e10343 0x38607086ad1229 0x1c2a10bcb03044d 0x8ce34586cb0a4a)) (q (w 0x273c18081a110a5 0x25f407080150d66 0x289c44f8acd0d7e 0x3f62120c0ad131e) (w 0x14ca120c24105ea 0x2a84239850f0a52 0x3d4394904d0832 0x263c4d684c30cda)))))) (q (q (q (q (q (w 0x5fc429892f113e 0x92600a856e8487 0x9040eb88532166 0xd8c4a38a27113e) (w 0x9963f08d868483 0x22c044862d16b5 0x24bc5668f910a7a 0x1b2a13dc98f11a2)) (q (w 0x6e438783bd1ed2 0x1fcc13d81750502 0x1e8c5538adf0fc2 0x11bc2d784c31b42) (w 0x155c26e897d139e 0x2ac00a85250a8e 0x289c44f80ad131e 0x3740708241122a))) (q (q (w 0xc32124c249105e 0x272124c249002a 0xbbc4e7427b802a 0x542d889d104ee) (w 0x9244298241122a 0x38413d897d0986 0x3562146c0ad131e 0x12b40c9815501c6)) (q (w 0x1ea439685db1966 0xa342ec852511fa 0x54417827b12fa 0x384056898f001a) (w 0x227c124825b10a6 0x3861208915144e 0x382071c7ef0cad 0x3860708207024e)))) (q (q (q (w 0x49e4978acd1921 0x2b7c4c784c31671 0x7043948aa10e4e 0x227c05680e11c1a) (w 0x1c0764241944e 0xa0442940ed866e 0x54076812706ae 0x1aec0568a27113e)) (q (w 0x25f40f3824112fa 0x2b444e240ed8482 0x92622d86430c52 0x92436c870f03cd) (w 0x162c6448565125e 0x21ec4c780ed13a2 0x1c9c4028adf14da 0x2b40708e0d0382))) (q (q (w 0x9044be8a27113e 0x3b6120897d1932 0x14942a3804f12f9 0x17ec4e8858b040e) (w 0x3b432281cf105e 0x383443d898f002a 0x2b4513889f01c2 0xc1c0c8864c81db)) (q (w 0x37c28386a30472 0x151c35d870b099a 0x2b642248007002a 0x1aec0778337015a) (w 0x3b4081897d04b6 0x6460708a27113e 0x24ba0f3cb3b03cd 0x263c4e881e72052))))) (q (q (q (q (w 0x79e35b810312fa 0xf640f381911375 0x2b4070887b105e 0x3b4081897d0d76) (w 0x151c1038a27113e 0x3b4081825b12fa 0x2452076ca27113e 0x273a0c8c0ed0d7e)) (q (w 0x130c538870f0d66 0x263c4e8819112fa 0x251c056889f10f6 0x384076891506c6) (w 0x25c6bf4191944e 0x195c17a84fd0ff2 0x214c2fd882f1c2a 0x1ed407a877d0e46))) (q (q (w 0x21ec44f8ae71906 0x130c1b189472136 0x8a412982b8812f 0x12c406f814f00a2) (w 0x375c2ea870b05f2 0x1af435b89bb0cd6 0x15f4003808d0cae 0x38340768915012e)) (q (w 0x3bc056898f01c2 0x3d442985fb105e 0x64400a8a27113e 0x2b7c5508b38811b) (w 0x2340e087270e52 0x227c706898f0986 0xd8c4a3909b015a 0x289c07080ed122a)))) (q (q (q (w 0x17242d685da811b 0x24540468d30812f 0x37e356808d81da 0x3da207ac015016d) (w 0x3a2c60482bd15ba 0x27144dd847b0eee 0x251c5c589d110f6 0x23c01087da829f)) (q (w 0x2e2c0a786270d5a 0x21ec4c788d113a2 0x32a44a3889f1c1a 0x11243b981968043) (w 0x542be840d0042 0x289c04680f5015a 0x86046840f01c2 0x1032047c1930bb9))) (q (q (w 0x32c06685e7160e 0x3adc25a825f160a 0x104c26985010a06 0x3d400385dd011e) (w 0x842078b310a12 0x3052047c015011a 0x1b8c41740cb83ea 0x149426e80cb039e)) (q (w 0x841b18915011e 0x383443d80151662 0x2b4513889f01c2 0x182c18e4021811a) (w 0x103c4e7808f80ee 0xcbc4be8295137a 0x41c43948aa10e02 0x214c4c78363122a))))))) (q (q (q (q (q (q (w 0x2e41a78b7a8197 0x10344dd86ad122a 0x1c943ba89471c1a 0x263c06f891520e2) (w 0x8432280cb10a6 0x234056889f10f6 0x23414a8a2701c2 0xb1c189857e8043)) (q (w 0x27b43de86cb0b96 0x308c3948725086e 0x40c6208c1513ea 0x251c7b481df0173) (w 0x32e4e78915135a 0x1be2001c17f0005 0x5fc37d40df82fe 0x3d60bf878481c3))) (q (q (w 0x1e220a7c17f0815 0x5fc3a9419182fe 0x79e0bf878a832f 0x1bc20fac17f0dd9) (w 0x5fc203424182fe 0x9ee0bf8c4c8493 0x3cc2146c17f1949 0x5fc14242f582fe)) (q (w 0x2ee0bf80ba850b 0x2ba0b3c17f02cd 0x5fc34c40af82fe 0x24e0bf809285f3) (w 0xac201ec17f0079 0x5fc23c42b182fe 0xbfe1c087d082ff 0x3b22183c1bf0d4d)))) (q (q (q (w 0x340384327837e 0x70e18381c280e3 0x28f213ac5c304e9 0xd8c5ef430786c6) (w 0x6b60d6853e8663 0x9b21dac2150d01 0x1ac46d24215842a 0xf663598f2284db)) (q (w 0x111a1fbc36308b1 0x15ea1fdc01108ce 0x1ab4233800d0d7e 0x1afc35e8efc87fb) (w 0x1b8c82943fd87fa 0x348a203d0631e9a 0x119c5de800500da 0x119c008844707fa))) (q (q (w 0x18545d184468817 0x102c377849d0022 0x3102205c467000a 0x330a206c10320fa) (w 0xc9220acaf30206 0xc962ce851f0b32 0x1b423390b11d0d 0x102c32b8ec507f6)) (q (w 0xafe32e82be8847 0x5ec20586570022 0x387221ec3fb030a 0x111e1fd81850816) (w 0x2c2222cc2950845 0xbc462f445f8816 0x1d7443889271346 0x14645058c710afa))))) (q (q (q (q (w 0x554081840d097a 0x107c4ed818b02f6 0x10f424c849f093a 0x2ef40138459088e) (w 0x1b431f86d107fa 0x108c1fd846708be 0x102c32b8c7b0022 0x34045b343fb87fa)) (q (w 0x15c41fd820507f6 0x102e0fa819687fb 0x108e19e868f05e6 0x32c221ec7bb1395) (w 0x2dc461e444786a2 0x11660368af50fe2 0x205c5eb86470529 0x10f422c806f00da))) (q (q (w 0xc2c12885b488b3 0x31bc32742518572 0x146ea8251178a 0x286415c8363000e) (w 0x1ff4174430b8462 0x1acc7fd893307f2 0x1f441188841126a 0x11be08f899288bf)) (q (w 0x220425e859d0ae9 0x11d617488c71fba 0x11d408fc11f1091 0x70460b815508de) (w 0x11d63e880ef13d2 0x20e445182e91149 0x27b435987d108ea 0x1dd43bc8725154e)))) (q (q (q (w 0xae415e845f07ce 0xc2c08d81210226 0x47a23ac2311432 0x1dd4392846f06be) (w 0x9741d28cf50f56 0xd7c4eb411f81de 0x1acc846811f10b2 0x44c15d845f08ea)) (q (w 0xaf4185811b0242 0x42ec1188a190572 0x47c51b8682823f 0x44c01a811b06c6) (w 0xf541ec411f8616 0x51c7588beb0b6a 0xd8c341814520a6 0x2f145e586ea828b))) (q (q (w 0x51e24e8a370c6a 0x359c4c581651135 0x1bac121839d0cb6 0x51c31a819912de) (w 0x112485d849d16e6 0x47c36a86bd028a 0x146ea85c306c6 0xae415e82bb04ba)) (q (w 0x1f4408980350236 0x8c450c830b0242 0x28ac3e241138d5a 0x214c58f816f0237) (w 0x2ac07e80f10fa2 0x1bd414281f5113e 0x26b449787f9073e 0x214a055c3df11a2)))))) (q (q (q (q (q (w 0x77c0eb899d0ade 0x227c4b3909b2166 0x1043e240f1928e 0x3f60a6815101ba) (w 0x49a02bc05707c9 0x1f4208fc34f01e6 0x51661181218d76 0x51e566892f05e2)) (q (w 0x26b4118c05d03f1 0x3f2121c6270542 0x7043e880ef0a96 0xe2c3b787031882) (w 0xe843fc8d4f0486 0x1adc566892f05e2 0xd341a3811f10a6 0xd241ef83371ed2))) (q (q (w 0x310435887d08487 0x90c5d3876f0e06 0xcdc7b48acd125e 0x1aec4de8b0307be) (w 0x31043e882c9105e 0x195c3b4877507c6 0x2e9c3b787030552 0x90e566892f00ae)) (q (w 0xb4c15dc0890509 0xd341a482430dea 0x1dd40e083e30552 0x15c3b787690e06) (w 0x24bc46889ad174e 0x3f44174243959a 0xa142a580550112 0x31040e087d101de)))) (q (q (q (w 0x198c118405591a2 0xe2c05a89ad0c4e 0x1543938a6d0fc2 0xd347b483510dea) (w 0xcdc46889ad068e 0x47c4298acd05e2 0xf7c3fc83a1073e 0x24bc3138243074a)) (q (w 0xeb414186de80ab 0x6c2c080ae81fb 0x4d42e585cf0882 0x1d7c38c8a61026e) (w 0x76419e8c2f00b6 0x58c0bf40af81e6 0x7042e585cf0036 0x1c643818a61026e))) (q (q (w 0x307200dc0f303b2 0xbdc0b185810cee 0x1c443a881f5029e 0x2c427880db0e1a) (w 0x4dc09a8445003a 0x2ea058c31303b2 0x8c2c0843f0846 0x7042e585cf02c6)) (q (w 0x1c5438d87250f8e 0x1b3419f83130162 0x6c3fd875f1682 0x14ec0ec80f3015e) (w 0x20ac0f7884e815f 0x1bf431880608163 0x2ee47a8085036a 0x183a06dcbdb0a99))))) (q (q (q (q (w 0x396c81a417f97b6 0xa1651388f503eb 0x7d2154c12f1dbe 0x7944338a271782) (w 0xa16154828503e2 0xf1432c893920ad 0x2c2154c2b905ba 0x2e94417865b11e6)) (q (w 0x23d40e3903502e2 0xaa476f81ef144e 0x4bc2e181f1050a 0x8b410780da8163) (w 0x36e16e812f046a 0x2d8406d90951c25 0x170c0588e211dd6 0x3df2058c1d9025e))) (q (q (w 0x3fbc14a804f0b76 0x4740aa898f004e 0x71c3e28b5101de 0x170c51388f50392) (w 0xd8c32b865d025e 0xd8c0248fcd13ba 0x387432b865d025e 0x7c44a381d90162)) (q (w 0x2c605886570cba 0x1f1206dc65d10a6 0x197447a80db0e76 0x28ac42940db8cae) (w 0x2c432b865d01b6 0x5c4086826a81b7 0x289c0e381c9206a 0x36e05888f501b6)))) (q (q (q (w 0x7be41781dd113d 0x351c1b48e811f81 0x195c2e18eeb03ba 0xdac06d81ef0cba) (w 0x3bac0f7865d0cae 0x3f0206dc5c301b6 0x195a0eec3cf0796 0x91c6c683850556)) (q (w 0x3b720f7c7610e0a 0x28ac51381c71ea6 0x195c415882d03e3 0x20bc32e865b0cb2) (w 0x83e06d8d611dbe 0x195c43b81f110f1 0x21ec32e865b0cb2 0x358476f820f03d2))) (q (q (w 0x24e44a240db81b6 0x251c32e86590cae 0x23d4515825483e3 0x5a12ac657041f) (w 0x28d447a8a2b1e22 0x130c397426b8182 0xa162f085e51f22 0x36c058826b0c1d)) (q (w 0x72451a426b8b86 0x41c47a88b48553 0x9ac0f982a9021a 0x36c3078a350182) (w 0x46a060c0b10b86 0x1974513810791ea 0x191a08dc20f0cae 0x8345eb82731a6a)))))))) (q (q (q (q (q (q (w 0x2eb451582950b6a 0x197432b8a271776 0x183c0f8811b20fe 0x3046ba85c30162) (w 0x7c6131889e8237 0x7ce30b86af20ed 0x38fc3f285c70ac1 0x130c0f985e11f22)) (q (w 0x116c07781150076 0x127401c82f1209e 0x8d402484b316e6 0x21c36784310082) (w 0x38f42e180b10c1e 0x197432b809b1116 0x21e08d80c103e2 0x1e9c3d9829b11f5))) (q (q (w 0x17841428f910fca 0xec02481550c82 0x10b457a904f00e6 0x1e41fd8469083e) (w 0x21c3cb8b6f04e6 0xd6471e809b1116 0x46c0f8865d0cae 0xa1432040878182)) (q (w 0x413c0398dc7123a 0x1e41fd84690206 0x10b4734803b04e6 0xd64060841f0862) (w 0xea039c1df0236 0x4542f082f1007e 0xa5401c81f3123a 0x413c02082351ae2)))) (q (q (q (w 0x126c5b98e690966 0x42ec024807316de 0x2c4307808703be 0x197432b86270b86) (w 0xe608d80c103e2 0xfe48e81df1115 0x1ce45281df1299 0x3fdc31e86a30669)) (q (w 0x123203cc22d0c42 0xf540d44087944e 0x32ba0f9c3590c66 0x33f480080e700f2) (w 0x1e60f882b906b2 0x802107c65912cd 0x29ac57342639aea 0xc8c5d8426b8712))) (q (q (w 0x2a442d39084850b 0xaa653c89148537 0x3ce1ab80f3185d 0x3ca164cb751471) (w 0x290450442d385e2 0x1a846c642f7974e 0x14e4205430b84ba 0x1734238805f0982)) (q (w 0x298462d8f7b0b96 0xcea189c5850f66 0xfb41598347043a 0x2e9c1c5839d04ba) (w 0xace178875f0ede 0x2472191cb770cad 0x28d219ac93b02ca 0x1bca16bc2d705aa))))) (q (q (q (q (w 0x10476042db85b6 0x3e7c445433b822a 0xcfe7698656867b 0x3bac19c8ad71f75) (w 0x3bac4ad85c30162 0x2fa219ccfbb0b86 0x2daa1a4c363162e 0x21640b282f10b06)) (q (w 0xe741de83d31082 0x20e442b832f07e2 0xd8c02483531092 0xce41a48ebd05c2) (w 0x170c77580b11f76 0x195c16e817e8673 0x170c19c8eeb0cba 0x5fe05888530162))) (q (q (w 0xce62e1846b1dbd 0x30cc1a4c63d20c1 0x5fc18d833886a7 0xc6e21d817f8162) (w 0x3c2c16e8e391e0d 0xc6c43881e1104e 0x5fc08c817f021e 0x198439b87d88233)) (q (w 0xc6e1508adb040a 0xc6c21585530259 0x416218dcba90232 0x61c6da81c51762) (w 0xce476784fa8673 0x71c0b88de304c6 0xc8409543399752 0xe3c1f883ef05c2)))) (q (q (q (w 0xc6c7d981c70672 0x4ae08c88470232 0xb8632e89670139 0xb8443d81e1105d) (w 0x4ac08c810f0cba 0x142458d896c8257 0x35b4817903485c3 0x1aec5d48a27038e)) (q (w 0x4641b18be30b52 0x35d409586571022 0xa659d80288257 0x35d40958ae90949) (w 0x151410341198232 0x4ae09682dd07ee 0x3ecc0e68dd91f19 0x464087812b0136))) (q (q (w 0x3b4c78a832905ba 0x100c2ec412b825a 0x25c25b84b9094a 0x37341bf40978256) (w 0x5417082630d86 0xca404b800b0022 0x25e1b18ed31e2a 0x4ae44881d51041)) (q (w 0x7760ee82d909c5 0x3064170c12b0139 0x25e08c810f012e 0x196c18dc6bb1331) (w 0x25e0bf8097133a 0x259a18dc6630635 0x5fc784812d0cba 0x3b520bfc0970cae)))))) (q (w 0x4640bf8645012e 0x3064170810e812f 0x25e08c80971dd6 0x98c858820f12c5) (w 0x2c00880150802 0x1a5c4404119813a 0x2ff 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,71281879755114352782148243267682295833),(15,1139540460714762354),(16,15100698736),(19,14362787926),(20,5030423856781267796783771928715319),(22,1728663),(27,1035945575597007015),(28,8671010151720326799393),(29,14362001441),(30,963203790936997240536834424849),(31,7084387480703087362081),(33,936859233143586951),(34,6789163011584847675527),(36,12214255649),(37,76472860120840854135791649),(38,1139532211961094177),(39,34760011924706101771321366),(42,39050494402023955194540573574253772831),(43,284745856294081232413839851546),(44,567608602161276513951392656056229189337105),(48,123160135024784),(49,7121199903511216791691),(53,67705675727151245697269793),(56,869281600038428811),(57,9298023791147810037793),(58,10588867995857487921174),(59,12618117929805699014681),(60,42041602277712822292936779901342326817),(61,1039917390181825225978125156382),(64,9335047882586253582369),(67,1058472917770428554),(70,123704924070000),(71,103374595103368679958962201),(73,1697253587065287819270),(74,8523238029752802369582),(75,118210453241889),(76,8154420253965228908694),(77,6899870500373311791134),(78,123709488119965),(79,114852565094406978030247963),(80,106115221495945),(83,9150449855604658192552),(84,123707273224246),(85,30906822692825546287289583558893584390),(86,14698045552),(87,164713282907300581937537245383196120678425),(88,6509830169),(89,41210611604508805926315721856813498400),(90,4125806661722910743014263376384913609589063714),(91,123709823664281),(92,1349350269887736214376939605601358411091664922),(93,182604127662120494316996671493578742112355993785598066),(95,1116995523670524024),(96,9664471073),(97,8265123215508592926751),(98,29318849468124207614500886),(100,65894353244757831045054616),(101,337592013149150625783680413238704514261018),(102,869296444452053104),(103,134702389682331),(105,284745856257174233466464870422),(106,284745856257169717222252421142),(107,8301899611166688419864),(109,106112536551457),(111,1823976541990764550),(112,1841990940500246534),(113,708172733762614003680923615263),(116,65289853400927223210492040),(117,995394484165582994),(118,1013390737981440055),(120,105563720384545),(121,36572035410388216220696601),(122,1787984033285242952),(126,114859537981668596111482906),(128,37783101264017565484982304),(131,716158662683541616),(132,1035928528602734689),(135,14429650968),(137,1058469619772547207),(139,123709487784081),(140,15101255837),(141,8671010151721199214625),(143,4422025842051427991240077463511065),(144,15503671382),(145,869298643206905995),(146,6862900447730471485473),(147,4422025842051427950707680817176598),(149,878288798419787801),(150,1013428126678753425),(152,35560540677029360042707556189195206686),(153,626465366845446696448867704863),(156,136904298741917),(157,626472621581127163719884112029),(158,76471679322054553664364574),(159,129205167005742),(160,12684992558),(161,9335047883686570516513),(162,571984515266740828984932818970),(163,4685776416519958161382829168263199),(167,1805998431794724936),(169,8043492068447883051041),(173,559612373299330689999435923570),(179,14942272559708702466054),(181,13023964301730452537376),(191,1135043456009134108),(200,1824012830304206920),(201,123709286916290),(203,1747451636638908488),(205,10201391128),(206,1058448726903808046),(208,123708078530713),(209,4543799557759496850596632258363447),(210,8265123215508995792923),(211,9150566931048664883227),(212,66498631664601462463430801),(213,129207314882761),(214,76473229073770266035413186),(215,36574286156377732552253472),(217,8080493645739030790198),(219,1917143),(225,1008893188419813409),(238,7121294488999264649232),(241,66497856896849515814010995),(243,1837523629186318408),(247,1072109271000223747116519317554),(248,864777997390716961),(249,344402313333372839851149252068897962336289),(250,788221754682261642),(252,262473513392659557448776220682),(253,846816881224440323224990384150),(254,9335065914029274144883),(255,104576695600647841765367834),(256,873792345753075846),(257,581900129672843494267743715462),(258,124804368777350),(259,15101264017),(260,14905419600110310195234),(261,873793445264703622),(262,873797843311214726),(265,1062978719843835950),(266,8670811987840976789619),(267,10847739382945473159174),(268,70730646787499860863950945),(269,107214464712872),(271,986399382491603098),(272,15436283928),(274,136902151209131),(275,10847144907794660253702),(277,96768365748270),(279,959382729375531144),(280,32040223802814887383883816),(281,931004964551083104409664561208),(283,139102583791803),(284,8671005645374336917638),(286,1053962170780434567),(288,1769933346462318598),(289,4422025842051427991242827786092575),(291,1072109273214080734491128037431),(292,19109802627395240610011181250072821792),(294,8670960626972396986483),(295,123709555368089),(296,460569009612024922586586726546),(298,87421711753262),(299,68010010214469245141696659),(300,65289669010057027776749704),(301,83566574952471),(303,547234787217611050929297162374),(304,14020088496555383291949),(305,94018043199622),(306,126034796857414182844719159),(308,116561924391106),(309,284754017687187867269845041178),(310,9335115469020821160116),(314,83569393803297),(315,37783396492984790827851801),(316,1053937981860438154),(317,15089702383366206349318),(320,139103321997465),(321,1414190210337841178),(322,1013430325769355422),(323,1008905832937685025),(324,1116998272919207993),(325,389299645075102643614248539636182877913105),(326,33853944816845430664527916),(327,1008913531800895521),(329,36574175444400187866800160),(330,1892466),(332,1139534415481421978),(333,1139531115335729310),(337,6369444173129812637842476311650351),(338,401447),(340,837769593967476787),(342,37782289463144991374442527),(344,14315123814493904920648),(345,1059735010793124028277760385050),(346,7933018772341022417032),(349,14351814606019314769937),(351,8080547689484381446177),(352,117269494144196338226946082),(353,105562780344367),(354,309521584070549423609117614102),(355,12987070831177367224352),(356,6369444191265950461862153529212954),(357,123616834470152191827386402),(358,547231159702156343303824638099),(359,777497377402035896648162828338),(361,299616248301339463385859964953),(363,8264938578374802260001),(365,8264938578374533824545),(367,106115422879901),(369,284755831075917288663650066470),(372,113643639274792352479641625),(374,11585073224685896048666),(375,1121520017106026653),(378,15053106169082507141192),(379,299616248522722925113529073690),(380,15052993577442018517068),(382,102816485367922),(383,14362001467),(384,299616249482075199291347124249),(385,7158178972145177116786),(386,837769598330101906),(387,106115355795602),(388,819754100241612915),(389,423410252229882007121058643994),(390,123709555228829),(392,2535600816705977789725482202652727),(393,39187862002565851698234421603996783075202728869894),(396,14020088496554242416693),(397,123159731503151),(398,11437526309087280939033),(401,129205167063086),(402,68010231800598452325449761),(403,981886983817388059),(406,869296444452053131),(407,1761394),(408,1116998823077904536),(409,67705232996282978609143839),(410,8043645209524696244251),(413,7969961813278482112647),(414,6862900449929494741025),(415,106115221299246),(417,7932964730244871307328),(420,76473708666583888547782808),(425,9335169514963853353112),(429,11806479223652350337056),(433,1581239),(434,963886332492996754),(435,64986884089758222277279856),(436,106114617548957),(437,7121231429258632699934),(438,9150449853955188408377),(441,215419400557778545337688121373),(445,16711401502),(446,1103485275215413400),(449,460560846853634004508767567904),(451,537320987417808517285672173590),(457,7933045819780531167379),(467,4564077006535383627082362455720073),(472,123617277192009961460531234),(473,68010157901031067291451425),(474,8117508746471296704656),(475,1135009371148263485),(477,139103322177730),(486,37783396492986990186651673),(491,626456298573625006223850086537),(494,128658297012282),(496,68462949890891963628448042178331508792),(506,1139537714419007696),(508,15975668589031089176608),(509,1794187),(510,1058466873409618054),(511,139103322202307),(515,873803891430621217),(518,26297162157928485549760538),(519,2039922),(522,1053942378966736919),(523,977399330331181209),(524,27506087995559712257204246),(525,15436824666),(526,123709756735682),(528,1468229558448218118),(531,129758144094347),(537,1035945575462789254),(541,1008924524702572640),(542,16913350780),(547,7626953570371634206016490975977494),(548,139103657795805),(550,284752505349182113926925770781),(553,284753715308082447079826571286),(554,7969930294128740073505),(555,1035919732711039073),(556,1135003323767808124),(558,1139532216458084546),(561,139103993290967),(566,7933045819780329840787),(573,126035128862779262621941786),(576,128657491804298),(577,14832836802),(578,586849774873455586068528357398),(580,128652659474566),(581,76473598008652290116305011),(583,15101141127),(584,4650049758758457268843672161872494016852082710),(587,19647258430245742634549270),(594,1013429227600052418),(595,14832836816),(597,213862125977699),(599,1058469621718909122),(610,9150454358653791305872),(611,869298643206906003),(612,12470512453668838203410),(613,8080646800016091431062),(615,120410819158130),(618,9335110967620418420850),(621,1121520016837673154),(622,1013429226861772953),(623,981901281160478835),(626,1013427026764472460),(627,819738702582046743),(630,1116992773347090489),(631,284752505349182113926925770778),(633,995415927595483293),(634,75263934292251464387018867),(635,1139532215182966941),(637,1135030815786500241),(639,1400667868462891030),(645,67706303038051334840655903),(650,8670983144970735247554),(651,14564114486),(652,9335038905077705801922),(653,66499000662538279307149450),(654,869293696008708231),(655,1013431426891784386),(656,896316391606640786),(663,1008911880117485601),(670,12765664862997775466522),(678,810744701695393960),(680,129205167055002),(682,106114953126063),(684,1121502421832638609),(685,129207314342035),(686,1117016417009008792),(689,67707889489577873350295645),(693,1013430326373400729),(697,65893357062023359596052636),(700,98967590625448),(701,8080637785666051260531),(703,2515308503280075556285756197109812),(707,8486511163792654278743),(714,11409866798),(721,1013431426891710658),(729,1013431425616593053),(730,98967791960232),(732,539800194699079200786558976153),(734,12987016787981636984849),(735,136355147202680),(744,19647258443769736931442730),(747,824254950284402785),(753,194620672491619),(754,129208120270962),(756,1859799),(757,15705333875),(759,206716307021912),(761,1666451723256750181),(762,15100747921),(763,136355079848104),(764,123709756252314),(765,1139534413803233425),(767,874021033058849703535061688342),(770,12027750053606685204486),(772,66800678679089828448092308),(774,1116978477548183583),(777,139103724642491),(780,1520408451906820673887040109669524083173931992390272499734),(781,116562259886225),(782,859166961513258265664530341919),(783,9298217485518836818095),(784,98967590600871),(785,8634112174269348044970),(786,1135036313881641130),(793,475423383278404302773246763041),(797,869298093652418713),(798,139102986379445),(803,1058456974516346995),(804,8486367044206531452959),(805,139104932864194),(807,129207717494919),(808,9335169523210190692467),(809,8744810645413869043827),(810,130307833036972),(811,1425454),(818,129204227285038),(821,76473229073769164979773555),(825,1135036313881780394),(826,9150449851753615007760),(828,138554237534427),(830,13651113095329869389874),(831,18136064199188913963876374),(833,864778000075456545),(834,9298167939323516395550),(835,15235178610),(836,1099002567986659442),(845,1139527816330846322),(846,963870386419859479),(847,94905288935630121780789279),(850,71031291804385585078034547),(854,1499250),(858,1117019165787865203),(859,15436898419),(860,9335169523761758765171),(864,8117553798412569755763),(867,8670983144970533838963),(871,15503851655),(872,130306356625602),(873,869296444452053127),(875,9298217483321558614131),(878,990912325082046578),(880,1040451924674494609),(882,129207314694298),(890,14315123789751604543522),(891,8154433776309922652310),(895,15101305040),(896,3449143),(897,3514655),(898,3547451),(899,11843201539279130345503),(903,1134973634403524720),(905,3350805),(907,3449113),(909,3547417),(910,113643491624268673533354039),(911,3416349),(912,76473708729631534216478835),(914,3383583),(917,1139531664957284466),(918,3547423),(920,14499591230488700059682),(921,1013430327044579443),(922,10604134430),(923,1058470171944370350),(924,106115490013355),(926,14352026281799475060742),(929,3350823),(930,109413152407687),(931,3187043),(932,15237424986082553323551),(933,581898015011939406143068102770),(934,1103511113872875695),(935,32040223946946570214768650),(938,1058466323519602882),(939,1013430325701976209),(940,6936818044912748806259),(942,29319845686869884500394006),(944,3547447),(945,2434136759790973803798492227059736),(947,3350841),(948,3383611),(949,96768768565387),(952,14020088512500852293692),(958,3547457),(959,3187015),(961,124807925784691),(963,126035128903319903525101618),(966,8670956105228142829683),(970,878307491057958945),(971,711649014735487006),(973,6899902032168378056819),(974,9335110967620082942146),(976,9150593972441799458873),(978,284755528881373903497283764246),(979,3514711),(982,3383643),(983,2842911),(984,15200626076826783178769),(988,2040042),(993,986394433817034909),(994,80273610948720),(996,579410949122581451492041695324),(997,9334894774494520754291),(1000,14362820694),(1003,1139531664151781490),(1004,1053922586415644778),(1005,792357796619728951528634843168),(1006,869297544567668850),(1007,74960115935388734656348191),(1008,3416435),(1009,3449203),(1012,869297544567799922),(1013,287236849089221411937397956634),(1014,309521584070576445756839034909),(1015,708172733763010338040922243103),(1024,1139544861848600785),(1026,3416445),(1027,7969934802675834208404),(1031,3383667),(1032,118210050777247),(1033,37782326473739374294351901),(1035,1058472368484507787),(1036,309521584070535900715876286496),(1053,14429708312),(1066,9150593986729276547159),(1071,8633787881006215995425),(1090,11806208973589243494429),(1114,864771402066083904),(1118,15705260122),(1125,4464634531228745654297),(1127,15101288653),(1131,29319808829440772280672285),(1134,15436791947),(1140,15705358442),(1141,27808651550416138681237526),(1145,129208119844999),(1146,10671595659),(1147,111611974123661),(1148,1013431425616298014),(1149,12618090910408166268998),(1150,12618090910408166268950),(1173,1139531116342124698),(1197,106114483200145),(1207,15436562490),(1208,1053969871657287846),(1210,7505115550092362133623752429551632),(1212,284755528844462396549617623062),(1219,1035930730847658123),(1244,124806650757288),(1245,1917158),(1262,1884334),(1263,2629919),(1265,9150621011629736509529),(1266,138553901154417),(1268,10551947470165694996502),(1269,15772262545),(1270,3449209),(1271,36574175444400737622622240),(1272,8264979067335235330075),(1274,29319698112917294823981078),(1277,13872496542763753201752),(1278,8486484160886587252763),(1279,2892063),(1280,37782916774043986778521632),(1282,1035907085978312785),(1283,711647912471961630),(1284,11806461178467179749408),(1285,129207382008018),(1287,14430060679),(1290,1679558),(1292,129205167055014),(1294,981870488190722141),(1296,86441553801713007995387935),(1297,864776897878794299),(1299,1302675),(1300,36574286205931623916429337),(1301,10671562887),(1304,1884267),(1306,1008911880251637793),(1307,15101116561),(1308,11437526296992653131814),(1309,11806479192865622130736),(1313,8043645194136902647841),(1314,309514328670813196232205615135),(1317,7084369463005371957271),(1318,851266649557827642),(1322,1139513522008596634),(1323,14429708441),(1324,100067303481398),(1327,29319845736435871566266394),(1328,3514721),(1330,309514329630138468605683433504),(1331,309520072249192106574746091552),(1334,3416379),(1336,37783211917454912755327005),(1337,8265136760946588352608),(1338,1468213065706496006),(1344,34758831188952601950732314),(1347,138554371612865),(1350,1139534415413846106),(1353,3383607),(1357,2810167),(1360,3449175),(1361,139103322177693),(1363,3383639),(1366,896316393150300294),(1367,11437499272096353927190),(1368,16913318012),(1369,139101174358189),(1372,9150593984536427307062),(1375,8301908631562834903094),(1377,1035927981598785687),(1379,16912449583),(1382,981886980864598043),(1386,50478224155869445255217178),(1388,11677196305),(1391,3416411),(1394,118208171556999),(1396,1843405),(1399,1884355),(1400,8154433764214355206280),(1401,15704768542),(1403,8486484121853924925523),(1404,8486367051903113371681),(1406,8486340029205837258813),(1411,129205569708205),(1412,1917102),(1413,139102986346675),(1414,128657894260832),(1415,1135030266030686301),(1417,138554371612844),(1418,123159598211216),(1422,3039553),(1425,118761685803158),(1426,37783211994006760236449824),(1427,37783211921949166198521888),(1428,2332704912893443004169322554933270),(1429,3039543),(1432,7651328086),(1433,7651246166),(1435,37783396492999085485949016),(1437,37783396492986988307603485),(1438,15704752156),(1441,9298275992726473170974),(1443,15436316700),(1445,55616786497414924738887814),(1446,8053899350),(1448,14698143901),(1449,13959880839),(1450,3579439765654531617179110517549393493321203744),(1452,1053944579131490442),(1453,32039338462675541940060166),(1454,128658297323616),(1455,86446239720617418101612566),(1458,129207314866311),(1461,309521584070553912365539541018),(1462,1008893188419747873),(1463,15772205195),(1465,15772377286),(1468,8458391268877788209022059355234330),(1469,96722736381154319414001696),(1471,7084369466306188484638),(1472,936832844864520327),(1476,123708816728209),(1479,309519768837001462063827255318),(1481,990912328639144083),(1488,67706967156870089911959585),(1490,1053944579131490459),(1491,11585073225236054728730),(1492,14429708423),(1493,2332739577330310856679650824142879),(1494,127005338443921),(1498,1040455769877454919),(1499,1139544860908855483),(1500,581900130816564151433211117614),(1501,129204361732241),(1502,15503909066),(1504,869290946021433483),(1506,105565264421008),(1507,1035907086716248113),(1513,13872496542762007986201),(1514,13959913611),(1515,129204361674891),(1517,12953493680),(1520,14698143883),(1522,1117016417008984216),(1523,10671579283),(1524,12953518253),(1526,139104060383445),(1527,11812519982),(1529,129207314809030),(1538,27808651491856696322809878),(1543,29319698144468883111936022),(1546,26599578080272879938953242),(1547,10551803340134145040406),(1548,711654513233231905),(1549,1425515),(1550,29319845736440270149648410),(1553,26296202859679909463449626),(1554,1139539913509396685),(1555,139103993348301),(1557,1058448728715903022),(1559,16926990841650492131721238),(1560,878288799226003489),(1561,139101174431901),(1562,96722736381093845670412320),(1564,2028471242300489109506482273075206),(1565,13556654151),(1566,138554170458236),(1568,10551929453568162258970),(1569,130307229155533),(1572,542278793642921171429886263318),(1573,15772287115),(1575,129758143275051),(1576,8043645193034236928064),(1582,37781330205425513064038426),(1583,37781108803955435071840278),(1585,11437373169657520209951),(1586,12654984380961251581974),(1588,36573843362462369485094944),(1593,869297544366366874),(1594,37783211921946417352228890),(1596,981886983818403975),(1597,12214255663),(1598,37783396492986989851140125),(1601,27808651527870649867649046),(1603,284752808613717738307371589654),(1604,940939013525403965817992208413),(1607,1540342129074257942),(1609,1139544860908806301),(1610,1135036313882026131),(1611,1135036313882026188),(1613,102816485294234),(1614,12618009843415447429145),(1615,12953518141),(1616,128658296979510),(1617,849303339624973870246088081440),(1619,13651113095330674655303),(1620,105563720744993),(1621,111611101757579),(1622,15436529718),(1629,986394433816969373),(1632,111838699131638170830815282),(1633,15704965174),(1634,15101296785),(1637,222108463186019),(1640,37783211944481459865616416),(1645,284752808613717738307371589657),(1647,940872213031940002235445379123),(1648,869298094323663001),(1652,36574249186331140179812377),(1653,29319808829438023770046493),(1654,1414215499172503594),(1655,470969905621178990970151087914569603039238),(1656,11806479192865622130720),(1658,11806479192865622065184),(1660,14462706746241732370438),(1663,711654507393851420),(1664,129207382007955),(1667,106114214731921),(1669,129207314825370),(1670,1139516821147656367),(1672,37783396492999085485940824),(1675,15772377296),(1679,106115490029721),(1681,1035927981598785670),(1687,127007553306825),(1693,13288857739),(1694,12987052816778589241376),(1696,15503802503),(1697,128658296782878),(1699,106115020071065),(1701,106115221594269),(1703,129207784300683),(1704,126455918198952),(1707,103366643761299),(1709,869296444452053046),(1711,11408883751),(1712,711654512695975969),(1715,19647258443765338347929626),(1719,9298167906338033598497),(1721,873794544776331398),(1722,195),(1723,87421711728779),(1727,11806208973588706598929),(1728,138554371711148),(1730,129207784661162),(1731,111829918476942290041921591),(1732,129204025663563),(1733,102815948292142),(1734,11437499272096421175334),(1738,963870386017198219),(1744,12617969311018801094687),(1745,837756402579759239),(1749,12987070831177165439005),(1750,12885426223),(1755,120407194804371),(1757,35063091916325800731099158),(1759,810742502202261534),(1760,15705047104),(1763,58035339135439730027274273),(1766,101716571013289),(1769,7969898747490334834823),(1770,837765749569536138),(1771,1139539913509036205),(1773,8264857502583775559738),(1775,118208171581587),(1778,702645114417717281),(1781,1135030815786868892),(1782,9298172442927037055132),(1783,6494028618853308776584),(1784,1139544861848338604),(1786,129207717552273),(1787,127005338452103),(1788,1058470170803527855),(1791,1135028616763613340),(1793,128657893761120),(1796,96768768532615),(1798,981870488190181403),(1801,8486511167094544711713),(1802,86871083188271),(1805,10603585566),(1807,15101149329),(1808,1008911880251703329),(1809,9150404799260976144438),(1810,136355079921832),(1811,1117015867252736089),(1814,8634085150470546735193),(1816,1139516820946280621),(1817,941344690761965702),(1818,129204428857517),(1819,7121294485151041167390),(1821,9187347845151808798750),(1822,127004197142558),(1823,34760233285634986286137366),(1824,8634112174271495225478),(1828,1121502422637977753),(1829,896308694488260742),(1834,1008923974476439599),(1836,106390084321065885076029457),(1841,12987052816778924843040),(1842,11585118260681968443421),(1843,37783396492986988307562525),(1845,62871484833978003927744538),(1848,12953444525),(1850,1058446529491361943),(1851,1008923974476628057),(1852,1117015867252408409),(1853,15772377289),(1855,9150593984536695742522),(1856,106114617516185),(1862,8043492070650799120522),(1863,869298093518168209),(1864,12550856839),(1868,869298094524981417),(1869,65893947393870761792094364),(1874,100617126535303),(1875,103367622207080622914215958),(1877,106390084357094681826557981),(1878,106115221528721),(1883,1013428676367556761),(1884,11437499272096421175318),(1885,8375664084311025746090),(1886,810742502202212376),(1887,1053941280395296874),(1888,972877035583225992),(1890,15705358383),(1893,981871590654828571),(1898,1425521),(1901,1008905284121591904),(1905,8633778867209890963487),(1909,1008893188151312417),(1910,4543737650481146651058823999266847),(1912,1035926881885814886),(1913,12618009843414642122777),(1914,11437373169657520111647),(1915,309519770017737215563647942678),(1919,87421510426759),(1920,1135030266232520905),(1922,123617129618052973334986786),(1923,15705309280),(1924,15033172015),(1927,15033229408),(1928,10671562899),(1929,8486213926217247629345),(1930,106115489980561),(1932,106115489964177),(1938,11812552750),(1939,11409891374),(1940,1540347076943732806),(1942,15772377169),(1943,9335061411529963667552),(1948,1765467133854670854),(1950,16643981359),(1952,8634116660276319305863),(1953,7651336278),(1955,12482723887),(1956,136354877866097),(1958,864778000343892001),(1959,8043744286519219970071),(1960,393702715667657787947958591520),(1963,139103322112157),(1967,544755279439176704206725947536),(1969,936861432972189832),(1970,8117436690526526218394),(1971,42041297796418856933272514776873041942),(1972,1116998272918880313),(1974,7121240444704224657556),(1976,981871590655615111),(1977,1062978719843836077),(1979,981886983952621703),(1983,9335043392731394293913),(1984,8264983604474263158880),(1987,11806208971939439173661),(1990,810742502202245148),(1992,111829881506892948957519927),(1993,9298212975316300472413),(1995,1704131),(1996,8633760840166997958711),(1997,684626315714240545),(1998,36574286124867380379582496),(2002,139101174407321),(2004,10551974491763392094230),(2006,126453636219014),(2007,9298217465724473000070),(2008,80273610948655),(2009,106115422855313),(2010,864774698855833633),(2018,139101174341777),(2020,8634085138372831223839),(2024,15436333086),(2026,8043649714780571410522),(2027,284753715345052498618726211606),(2029,1499183),(2031,1916975),(2032,136355146301553),(2033,1884207),(2035,869297544768921628),(2038,7121285482350571135129),(2039,963853890657984601),(2041,702645111263453217),(2046,9150593972440189042721),(2047,8043492068451037167649),(2049,15436611648),(2053,9150449851754554531870),(2055,8634040080387332194393),(2056,8486484144393913065499),(2057,139103322202320),(2058,106114751733806),(2059,7158178974346951868550),(2060,16644915320),(2061,15436873824),(2063,96718677800160054364004384),(2064,16644882552),(2066,8486466127797655748697),(2067,1135036313881764015),(2071,138554237116555),(2072,12483747926),(2073,842260551895662704),(2074,96217066455174),(2082,1053944578527281198),(2084,106114013339694),(2085,12765561280206010277919),(2086,27808651527885493341773846),(2088,8634085138376321482785),(2089,864778000343957537),(2091,8634085138375918829601),(2094,8265123235304366096417),(2097,1008911880251736097),(2098,7969961800084342595720),(2101,67706967188404633487999009),(2102,96723215973969593341706272),(2103,15704997946),(2106,123709488234649),(2108,1022419930287661190),(2109,7158178969948368552070),(2111,1008892085954682913),(2116,284753715308100463677694885914),(2123,63173310847859545213141137),(2124,15637749806),(2126,9150296712869919252510),(2133,4543710409148386094868209466605594),(2138,299616249518986732075724759071),(2139,916113412467674390415538610231),(2140,12886401088),(2141,1499200),(2145,104576326557677776622018591),(2146,104579573292723340455665695),(2148,309512515282083774287235506198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1c4dd8f730b71 0x17742ec804b1d6e 0x20d459d881d0d6e 0x5fc0e78833104a) (w 0x37fc47c86b10d76 0x4642a385d90096 0xc941b18049012e 0x4642a385d91862)) (q (w 0x25c08b832f012e 0x240098fac8097 0x351c4ad8d0700c6 0x3b6a031c0970d76) (w 0x4667c68dbf03a6 0x196432b8bbb1335 0x3c6408c420f8cba 0x18c02580971d1e))) (q (q (w 0x1dc40f7880c85c3 0xcf42c8832f05e2 0x228c7e28fb31ade 0xdd41bc83e90232) (w 0x25c1b18049068e 0x12c44b82e1073a 0x7be756806310b6 0x25c0f78d071b7d)) (q (w 0x464683809683df 0x3b52190c04b00c6 0x74c0bf887b0ab2 0xf440f78063012e) (w 0x26720f7c2e10642 0x12c19081ef041e 0x466683811883df 0x21ea0f7c1ef065d)))) (q (q (q (w 0x7ba107c89f03a6 0x83c4ce41ef97b6 0x18c170c65d041f 0x7bc16e86570096) (w 0x25c0258ba100c7 0x54199889083df 0x22190c00b0022 0x11608a86d3008a)) (q (w 0x25c085807100d5 0x1c6025806316da 0xf3c1ba8eed1c6d 0xa5c16f432596da) (w 0xfaa16fc0451eee 0xca61ba814904a6 0x20c15a8e4b08d9 0x1ac06883290026))) (q (q (w 0x6f403382df00e2 0x18c5b680970372 0xc6a033c1ef0096 0xdd405042b58182) (w 0x2db403384c705bf 0xc6e04b804b00c6 0x1ac091832d0141 0x19c1e780450636)) (q (w 0x7bc025806316da 0xc940a44123812e 0xf3c02280710246 0x18c5b6809700ce) (w 0x1aa033c1ef0096 0x48e5b6817b02ee 0xc945a580a10291 0x25c1e7804500e2))))) (q (q (q (q (w 0x7bc025806316da 0xc426582688143 0x20c20b814b008e 0x6f40918115008a) (w 0x25c03380a10372 0x12c031832116da 0x4546e9403183de 0x3db419640678a92)) (q (w 0x148c26b83f100d6 0x18240a583250896 0x152403380710246 0x2db404b84f30b4a) (w 0x7bc02580630642 0xa7c16640838062 0x6d4197826d09be 0x112c1e986f70a46))) (q (q (w 0x104420985491e02 0x28416f80508143 0x12c0318b6d012e 0x1c4041803103de) (w 0x52419283f08063 0x18c0f780710062 0x3b52028c0970096 0x14476d899d05ae)) (q (w 0x1c4018814906ea 0x36c02581ef012e 0x19741b3403180c6 0x14740da86571eee) (w 0x1141e78083052e 0x12c0318b6d03de 0xf3c1f880970062 0x2db40f78031008a)))) (q (q (q (w 0xc60258063012e 0x3e004800f00d5 0x7bc01880dd17d2 0x25c025806316da) (w 0x3a0415a8656808b 0x11404b804b00c6 0x14603180da808b 0x209c44b836915b1)) (q (w 0x3741ba800f00a2 0x12c0318b6d03de 0x295c04b8031008a 0x7844334031812e) (w 0x962022cde5103e 0x1f413480090852 0x28d2004c00b00fe 0x2ea40188b810bba))) (q (q (w 0x177c02185b28097 0xc40258e210d06 0x1152021cba90016 0x19a025cba90062) (w 0x2c2ef85b30362 0x52c073800880a3 0x28d4020833b02a2 0x10c025811500a2)) (q (w 0x418a004cba90062 0x2ea401880090bba 0x10e57c89988013 0x3d8a01fc03f124d) (w 0x105c8318a350082 0x2ea400580310a8e 0x4b434140098012 0x24710804ba0a6)))))) (q (q (q (q (q (w 0x265d4800b0062 0x3d342a385b30bb1 0x2c0188683146a 0x14600484511752) (w 0x3884031c12d20a5 0x2c01880510082 0xc402540519752 0x64a025cba90016)) (q (w 0x52c004800b01ce 0x1440258547022a 0x19c07585d880cf 0x4542a38ec10296) (w 0x12e02880070096 0x4540a580e70c35 0x28d48318e2100a2 0x2c0188ba90096))) (q (q (w 0x150430d40518012 0x12c7108a3500a2 0xc40058ba90012 0x414432c80f08013) (w 0x14603989a28097 0x14ba033c61b0931 0x10ec035c03114ae 0x44413a834280e3)) (q (w 0x23d403881c90062 0x94c029406b80d6 0x43a029c0a3014a 0x1c652b8031008a) (w 0x22d400b81ed1075 0x23d46ef80090062 0x121c029407180e2 0x10040048543094a)))) (q (q (q (w 0x12d408b8e1f0bba 0x1f12029c07100d6 0x95c719406b81da 0x151c004810b20ca) (w 0x5c0ed88b480e3 0x7c44ce40178f2e 0x1f6561865680e7 0x7c203fc23f0ec5)) (q (w 0x1aec041c0430cb6 0x1aec0218f0f0062 0x68204bc0530062 0x3d3403880170022) (w 0xc404b84b50d06 0x28d2004c0530012 0x1c6018868320ea 0x3c204bc0090bb9))) (q (q (w 0x25c021c0430cb6 0x12a04bc03100a6 0x15242a0826913d6 0x151c0048071051e) (w 0x12e0298031012e 0x12c710879500c5 0x24029803100e2 0xc631986568013)) (q (w 0x402a004c6bb0011 0x1f62025c67503b6 0x28ac0e3816f02da 0x414482b81eb10f2) (w 0x3afa029c5c3128a 0x14c1e583cf1a0e 0xfac16e8b0880c7 0x3afa038c05300c6))))) (q (q (q (q (w 0x3a3c038836f12b6 0x2142031c05300c6 0x18e06080630162 0x7a44168bc11611) (w 0x18c43c805310be 0x14c78887d880a7 0x217c0f288511456 0x34ea029c06310f2)) (q (w 0x71c3ec806d155a 0xd8c5848a2b144e 0x1c601681c880c7 0x21e204bc2951375) (w 0x14b40ac89c91c92 0x8dc7c987a51906 0xd8c489810300a6 0x25c2618063113a))) (q (q (w 0x2860db897b131a 0x16141a38c3310f1 0x5948268c231f26 0x130c050892d05e2) (w 0x40c029898d012e 0xd8c48981b712f6 0x195204bc063113a 0x1d8c718852d090a)) (q (w 0xaac11f86eb0cae 0xd041ce831504fe 0x29b43808ba70716 0x308c3938729068e) (w 0x14c4d488cd1882 0x25ec081812f07be 0xbc4031889d036e 0x25c1b18913125a)))) (q (q (q (w 0xa7c24986548143 0x21e41e981bb0dd6 0x2274050815502ae 0x1fa050c92d00c6) (w 0xbb41a08e630756 0x29b438087bd174e 0x113439387290e4a 0x169c43c81571f52)) (q (w 0x26a446680a10afa 0x40c09783df00a6 0x18c44e81b712f6 0x244c49682f1012e) (w 0xea403f40a186c6 0x2e9c07e83411cc6 0x29b440287010f7a 0x308c39387290e4a))) (q (q (w 0x1fe17881031882 0x1d941d68261029d 0xc62051c3610ec6 0x14ac051c0a3062a) (w 0x398c2e5823f0a4e 0x1c043de8eb90682 0x1c9c3948725100a 0x149c6dd40a585e2)) (q (w 0x4112075c4bf0d22 0x1d841a0821d055e 0x14ac2e587c707f6 0x6dc4bd810300a6) (w 0x18c44e83631226 0xa2c04940f1812e 0xd042e682af0046 0x2034405876114c2))))))) (q (q (q (q (q (q (w 0x20b42ac8b0881fb 0x29842e6810b8516 0x28c11f83410ebe 0x29407e80f11392) (w 0x4bc03f815d02c2 0x2844e580eb07be 0x25ec081892d05e2 0x244c031889d036e)) (q (w 0x23344d4805306c6 0xd0401180de8147 0x1f1c1d687610412 0x398c1aa834b0ee2) (w 0x58405280fd0146 0xf7c097807f02ba 0xbc405089cb01d6 0x6dc4bd8103125a))) (q (q (w 0xd8c4898063113a 0x1fe46689a900a6 0x398c2e6810b1391 0x1fc631875f14c2) (w 0x14c4d488cd014a 0x272c075812f07be 0x40c49682f10142 0x18c44e83631226)) (q (w 0x321a03fc1b712f6 0x127c2e2849b083e 0x20b42ac86568147 0x65c13d803d0122) (w 0x26a4466852b05f2 0x6dc4bd810300a6 0x18c44e83631226 0x10dc0128c38807b)))) (q (q (q (w 0x321c6d080918b9e 0x1e9c611805b0206 0xbc4631875f14c2 0x14b401e89c8814b) (w 0x308c3af8703014a 0x14c4d488cd18c6 0x40c49682f101d6 0x18c44e83631226)) (q (w 0x1fc2c781b712f6 0x3102052c0a11396 0xd8c4898053007a 0x14b44e48063113a) (w 0xaca01ec1b712f6 0x195c13d830f0aaa 0x8fc157802306c2 0x1ca438187010682))) (q (q (w 0x14b417c8767007a 0x4bc1ef89a9119a 0x40c49682f101d6 0x18c44e83631226) (w 0x1fc2c781b712f6 0xf605280a11396 0x85a075c05300e9 0xabc01182410e7e)) (q (w 0x3c63af8341047e 0x29846d080910a21 0x5740b080f10f4e 0x14c01e80eb1882) (w 0x22740db897b0206 0xbc44d488cd00c6 0x163c1b18913125a 0x29405089cb00fe))))) (q (q (q (q (w 0x78c2be8e62807b 0x39241de817d1392 0x6dc4bd836300a6 0x67a03fc097007a) (w 0x8fc1b08317062a 0x1c7c0818c230682 0x310439487010e4e 0x36464f819e8123)) (q (w 0x1d9c04882f305d6 0x1c7c09783df0e26 0xd8c4898c410e4e 0x2712048c9c906f2) (w 0x24417c40a18942 0x16443ae85270142 0x1fc43c8dab1d56 0x26a462087250f7a))) (q (q (w 0x244c4bd810300a6 0x272c031889d06c6 0x1fe0db803d046e 0x272c1b187c91389) (w 0x2460db803d046e 0x244050c7b91391 0x21e41de81e28123 0x554048857d0b22)) (q (w 0xf411b89cb00fe 0x3fb201ec1b706c6 0x1a475f827905b2 0xbf41cc81bb0522) (w 0x1a63e183bd02fa 0x3afa03fc3751d31 0x103203fc07f06d2 0x65c13d877f14ea)))) (q (q (q (w 0x9a400c843505ea 0x12f423383650fb2 0x1fc32b85750aee 0x6e407280e701ba) (w 0x14c4b189a9119a 0xd8c48981b712f6 0x16342c78063113a 0x164443c8069125a)) (q (w 0x1fe04b803d0afa 0x149413d80eb1881 0x11c21a815105ea 0xd943ec82690032) (w 0x15dc267802d08ce 0x26a446686dd0aea 0x25ec081805312c6 0xdd42c888790afa))) (q (q (w 0x1fc1e783cb1d7e 0x18c44e83631226 0x21e4034892d036e 0x25c01e857d0b22) (w 0x2c247a089ba808f 0x11c0bd81770fb2 0x25c2c8887900d2 0x3afa023c57d007a)) (q (w 0x1cac5848ab31d02 0x15f402389cb007a 0x27244fd89c4808f 0x1f044f68421081e) (w 0x13a420482410f1e 0x16c001879f0992 0xf42888025119a 0x1f1c3968c41017a)))))) (q (q (q (q (q (w 0x2a9c28780970abe 0x11c02985cb0f7a 0x22741b189130206 0xe0db897b00c6) (w 0xc296840f1391 0xe0db897b007a 0x27242e186b11c59 0xf600188510a76)) (q (w 0x2272023c6bb11d1 0x5540c0892d05a6 0x24b202dc5751726 0x272c5db87611d72) (w 0x327413b868b0f52 0x214407b83571196 0x18e1b189130006 0x227430c859110f1))) (q (q (w 0x8dc0c3817d1396 0x5543ec8235174a 0x18c25e857500b6 0xd5c1fd80530b86) (w 0x17ac023897b01ee 0xf43dc89c9052a 0xd8c489800310a2 0x172c2ff8f9c80b7)) (q (w 0x14c14a805b0afa 0x1ee44e48357007a 0x2144023897b01ee 0x23a41b189130006) (w 0x12746ca8caa807b 0x180c39e40478902 0x110400e82450562 0x4dc18e8e630d9a)))) (q (q (q (w 0x1c6c3b087bd0fe6 0x1dc60787a9154e 0x2e200ec35701ee 0x2bc3af8eb902ca) (w 0x11c44e88d70036 0x2841ab801d083e 0xa8402989a9119a 0x25ec07b803d131a)) (q (w 0xd8c489800310a2 0x1ac44e4401b836e 0x170c00d8e2d0a76 0xe584800310a2) (w 0x251402989ef1389 0x99c32b401b8006 0xf60c887cc803b 0x2062023c8fd1325))) (q (q (w 0xcd4180405b874a 0x319447e40639276 0x1fe0b582c680d3 0x2f4c18f84410afd) (w 0x4dc2e582c70bde 0x1c6c3de87f3026a 0x3bcc60787a9154e 0x32c39a409181ee)) (q (w 0x28630f8656812f 0x195c5bd89df0fdd 0x2be2a88656814b 0xc02031c0631119) (w 0x242444488ff1d96 0x18e03183630152 0x1ff447e82e91329 0x329c47d40b98f52))))) (q (q (q (q (w 0x160c261868d0492 0xb1c3de880f154e 0x2a84223850e817b 0x195a065c9ed0e02) (w 0x37e432b40d9960e 0x89c06f874081cb 0x3ae4f8898481bf 0x7ec55080cb008d)) (q (w 0x14b47f040479542 0xac464140f19cf2 0x40c2618165136a 0x2ae442a852d0a56) (w 0xa4c4c740fd85fe 0x4464f7889e8217 0x190208ac65900e5 0x45e00a840104c6))) (q (q (w 0x1f12091c103155d 0x3d2473c412d815a 0x402c088412f8a5a 0x1c9a088c88d1146) (w 0x40c7eb41358922 0x52e1208f388293 0x218a0a7c5b30bbd 0xe9463e82f70152)) (q (w 0x3e009800e82a3 0x4e47f81a31265 0x3f22085c10b1325 0x77c8014115822a) (w 0x5b61d182f682d7 0x24644eb83a5174d 0xe9417b416f9296 0x20742fa884082f7)))) (q (q (q (w 0xbc41a890aa8323 0x126a0cbcab90a5a 0x14b40a4419f9cd6 0x1c0c51081208347) (w 0x59448c816f0ede 0x6c62be90b482df 0x4820dac6bb1cfd 0x16c466241b78a5a)) (q (w 0x24547b481468373 0x27bc49341478d7a 0x6ee0da893306da 0x1f9c39682bb13d1) (w 0x2d617886f5016a 0xe7c05a834d0289 0x17f416880570742 0x3f205ac2f102ca))) (q (q (w 0x130c0a48bab0956 0x246417889a10fa2 0x19642fe86bb01fb 0x1af40a381bb0cba) (w 0x16043d68cee828b 0x1ef4045808901f6 0x2ae469e8fd70492 0x22ac25486bb0fa2)) (q (w 0x17f41a887a10cea 0x4820f0c1bb02ca 0x206c41381e38526 0x40c2de890a83cb) (w 0x27a435d87d1032e 0x1dd43bd872514c2 0x7840f282d107ce 0x7860dd8165037e)))))))) (q (q (q (q (q (q (q (w 0x186c43180e70299 0x3f5c0cf8ceb01de 0x1aec3e88ab90986 0xd4427687a10a2e) (w 0x5366ba8165068e 0x65c0a489ef1215 0x7840a686bb0fa2 0x19640dd8165028a)) (q (w 0x51635e81bf028e 0x263c4c281e31211 0x51635e81451326 0x23644da86590169) (w 0x30ba05ac9191266 0x20cc2fd828904b6 0x59417886d5016a 0x25b4499891902de))) (q (q (w 0xac298814a816b 0x36840b1815f0a26 0x130c62081031dea 0x2a4c55386bb0fa2) (w 0xb441f387750e4a 0x33120a5c8af0bfa 0x130c08188eb0afa 0x1aec22d841f0fa2)) (q (w 0x207425a8e1f0936 0x2d447f836d0296 0x52e35e8145028e 0x14f42c480fb16b5) (w 0x1c943d6805913d2 0x22c04487750eee 0x218c3e883a31afe 0x22ac05482d10d76)))) (q (q (q (w 0x59405a83510cea 0x2d6a0a6c6590cba 0x1eb402c853d0b12 0x2243ba877701f6) (w 0xe8c7c384970116 0x2a440d886305a2 0x1f4427781651156 0x197432c814d0d76)) (q (w 0x17ec48d405982ca 0x67c20681511c46 0x28dc3e8841f0986 0x16425a8f970d76) (w 0x51c05a814b02ca 0x3ae202cc1450d7a 0x1dd435d8a931e9e 0x24244c782d107ce))) (q (q (w 0x265454688488113 0x3d3c20f8b8f19d2 0x209435d8a370fa2 0x264c48483510112) (w 0x1af40a28059124a 0x116c3d38c8e80b3 0x187475c85670ebe 0x1af402487a10206)) (q (w 0x3ff482e80eb0986 0x77c01d81bf007e 0x25d201fc0590012 0x20841408eb91656) (w 0x2401d86830096 0x53a025c04905e2 0x67c24d8525084a 0x59402584b51f2e))))) (q (q (q (q (w 0x1240818cff0322 0xec0df84c30d7a 0x240eb81d103b6 0x2122025c03f00b2) (w 0xfc0258a430bea 0xfe0df805903ae 0x308c39386c504c9 0x1aec3e881491442)) (q (w 0x42ec480804b85e2 0x16648e83351276 0x2512044c03f2171 0x39c32c81f300f2) (w 0x160c24c806700a2 0x24dc7108a35127a 0x3c143e740518afa 0x2eac3b085e318c6))) (q (q (w 0x1fac32c87e7075a 0xa044a6868d216e 0x116c0288e1f0d06 0x42d432e853d0cae) (w 0x22402482f10c3a 0x2401d8ca90986 0x24744a5894700b2 0x22cc49f893b066a)) (q (w 0x17f40df803f126e 0x6ec497403f852a 0x1661498e0280a3 0x1b92033c0e105e9) (w 0x39ec279407982aa 0x1f4408180c510fe 0xbc46a083fd0d76 0x25b449989191342)))) (q (q (q (w 0x40c065408988ca 0x241473d845c8117 0x22c48a8b371236 0x1f442968e630f82) (w 0xff205ac57d0d76 0x119405a80e19a82 0x2e3c5398870816b 0x1aec3e8810306e6)) (q (w 0x1e841788d4107fa 0x22405a89271216 0xa5401f84650d7a 0x27d461d8c148113) (w 0x14b40818c4902aa 0x1af448086bb0fa2 0x1194044893d1296 0xa141dd4089807e))) (q (q (w 0x168c28f8d2e816b 0xa1423280e101cf 0x2260df803f0112 0x3ae21284b30929) (w 0x1b040168041045d 0x3ac2798a0b07fa 0x3884004803f08ca 0x22451a9063051e)) (q (w 0x382016c295037e 0xecc020c59d08ca 0x22401681bf050a 0x2334033402d807e) (w 0x14b400d40679352 0x1964096401b9336 0x3d0480c83510036 0x330c35d8b090fa2)))))) (q (q (q (q (q (w 0xfc1fd802d0d7a 0x310200dc02d1b82 0x404a044c10300ea 0x166c1ff848b1002) (w 0x3ee016906e81c3 0x6c01680e1007d 0xb4661412d852a 0xd447f041458d7a)) (q (w 0x2e3c21e41479ed2 0x51408180fb028e 0x4b435e86bb0fa2 0x370207dc295005a) (w 0xf8207dc0fb005a 0x1a341d288050eea 0x3ae421e875b1526 0x51c06b8fe120de))) (q (q (w 0xec08181bf03ae 0x38435e80490012 0xfc016801b01f6 0x1a0a00dc02d1b82) (w 0xa5201fc1a1198a 0x18f41a2401b8036 0xe2c111823081c3 0x3ee54987691472)) (q (w 0x25ba096c0650715 0x2c2c07041458036 0x3074077857d04a2 0x1f4429684c31fae) (w 0x4242eb86bf000e 0xc2c15b40e182ca 0x1dd41f382bd054a 0x189c4d689bd01f6)))) (q (q (q (w 0xe841cf89dd0542 0x106c0b2835105ee 0x1da416440fb85e2 0x16040f3414b9526) (w 0xf9c33882cb0b9a 0x14e40a587750f7a 0x27bc4d288c90a6e 0xbdc1cf80fb0cb6)) (q (w 0x38465682f106a2 0x106c0b289dd1bae 0x514810901b0d6e 0x39e479440e18036) (w 0x283c28c841f0fa2 0x2b43e28e7b16e6 0x6a207dc46507f6 0x12ec27c8d67073a))) (q (q (w 0x5546d1845d0a32 0x15ec73d86d1057a 0x1afc0038d171d4a 0x18e414d8c250212) (w 0x1adc232864104ba 0x1ea438282ce800f 0x53607d8e7b1a2e 0xff426b839308b9)) (q (w 0x278c3e88b651f5a 0x53432d89ef0526 0x1c65682f106a2 0x40844b789dd0536) (w 0x11941fd86b7184a 0x6c0df80e12036 0x412a003c01b1376 0x1eb4402869f19be))))) (q (q (q (q (w 0xe943ba87770ed2 0x1f4473f80bc81c3 0xd740fc414d915e 0x243402e827d06b6) (w 0x5ec63a80e1164e 0x1a340b2858314ce 0x190202ec2ad074a 0x1dd412e87ad218a)) (q (w 0x53e67a8c5d01c3 0x106a0a8ccd10835 0x14b43e886bf00ba 0x408434683a502a2) (w 0x1adc33c405d8036 0x6c4b78ab100ba 0x6c80d80070c4e 0x6c0038c3d00bb))) (q (q (w 0x6c02e85be800f 0x3b1410c865682a3 0x3fc3c3806682bf 0x1ddc0b0815d0886) (w 0x6bc02d8b8f164e 0xbc41a8901f02f6 0x544346815f1942 0x1741ee8007074a)) (q (w 0x6c02e8b5d0036 0x17600d9020800f 0x21dc033c66b1545 0x1d5405a415192be) (w 0x214c08f891482bf 0x288c7d681a10226 0x27746a7896f0042 0x26ec35b8c2702be)))) (q (q (q (w 0x32b208fc1bf15de 0xc0416987d10d7e 0x213a0b1c96f02ca 0xe8c08f865b02a2) (w 0x359a08fc9bb12de 0x17ec5e383e501c2 0x1f44046865b109e 0x32b408986bf1f5a)) (q (w 0x5940b1811f05ee 0x309c6a7815f0836 0x2bbc4ee86b7037e 0x6c55889bb12de) (w 0x40c202ec05d000e 0x2f1a070c165029e 0x106c42780e10bea 0x3eb40468c950cb6))) (q (q (w 0xd7c6568113205e 0x408436a86b706a2 0x164a046c9bb13ba 0xa0c3db816502ae) (w 0x199c221828d01ea 0x11f43b489ed0d92 0x13ac3ba87790be2 0x16c6788b27164a)) (q (w 0x25bc1d28a31011a 0x170c02e90210d1a 0x6c801801b000e 0xa644958870800f) (w 0x2367968d3c80bb 0x2bf2070c8cf02bd 0x25a07aca230cb6 0xcbc3e8812f0526))))))) (q (q (q (q (q (q (w 0x1c81081bf2036 0x5140b2801b195a 0x1ba434d8232812f 0x1ca41ce80f513da) (w 0x1f440818c41092e 0xd4404b8449065e 0x106c5778cad02ca 0x1c0a290210d5a)) (q (w 0x25e00d8ab10036 0x3ec14986ad1959 0x406c04687bd154e 0x26ec26a87d101c2) (w 0x6c81081bf0536 0x6c5588007012e 0x40c19787d0812f 0x1ab465683512192))) (q (q (w 0x1c00d841b2042 0x3122070c097028a 0x310207dc1c102aa 0x1c9419787d100f2) (w 0x1ab4656901f0eea 0x38457789bb2042 0x1c00d8145012e 0x1c00d9002800f)) (q (w 0x77c00d901a800f 0x17d47894079800e 0x35a04bc1bf0c92 0x6fc03c80970cb6) (w 0x1e00381d70036 0x1e62b28d890dbd 0x1e00d80072005 0x25e11f81f701bd)))) (q (q (q (w 0x2acc16e8fa50a99 0x25c1a040df9d02 0x25e1788eb902ba 0x1072070c9ff01f5) (w 0xd8c66140fb8a4a 0x14643f6891a823f 0x6cc0c680d110c6 0x2dcc3728e7b0862)) (q (w 0x246455c811f08ca 0xfec0df8363120a 0x2b46b940d18b86 0x306c32c8f41023f) (w 0x5166ba83fb0006 0x5541fe857d0eb9 0x345c3728431093e 0x35d40a2846516e6))) (q (q (w 0x3463e880d10206 0x145c482841d1215 0x3e644e4414586c6 0x19647a0806a829f) (w 0xa142b5814f1836 0x5fa0a7c3fb0e66 0x368425e805d0bf2 0x874091875f0f4e)) (q (w 0x305c0aa8b0916b2 0x51408183fb1882 0x53c75c405d9e0e 0x6fc02e87290e02) (w 0x3c1c3e881450206 0x3c1c6ba80fb01a2 0x29b4732405d81a2 0x13cc39389a310e2))))) (q (q (q (q (w 0xff462080e708ba 0x1b9473d843102aa 0x1742328d7516e6 0x1f44068814505e2) (w 0x14b4070405d852a 0x1762068c465011a 0x249c36380e70eaa 0x2484837846501a2)) (q (w 0x1f441b188ff0206 0x1aec02e8933052a 0x1d7c53085bc80bb 0x5740b080970126) (w 0x9427f83408127 0x356c1f740238046 0x246c431865107a6 0x3f5c05e8ceb0d3a))) (q (q (w 0x2ae448486270986 0xd8c45589191986 0x273a012c5c3037e 0x310204bc98f0346) (w 0x8c45f80750126 0x8e17881030292 0x8c42a852d01f9 0x9404b86590cba)) (q (w 0x1aec2e183630fa2 0x2072011c05d0bfa 0x368478a8aa70f62 0x4c0a684c3149a) (w 0x170c0df83df0fa2 0xd8c47f89251266 0x9668889348027 0x197432b86bb0025)))) (q (q (q (w 0x41bc0da892f0c4e 0xa542e1805d0046 0x1f440d880b68027 0x259c16986bb10a6) (w 0x2b344c7892f139e 0x1741b1899d122a 0xa5432b865d0026 0x20fc63e8abe8047)) (q (w 0x1f4403188630986 0x242c48486bb0152 0xf7c48288ff1232 0x594025406386c6) (w 0x12e45e906f2032 0xd5c75c87610171 0x21bc0d088490a6a 0x40c178899518be))) (q (q (w 0x3d9409d407592aa 0x55419383d30b62 0x1d4140884905a6 0xd8c4aa8993130a) (w 0x11cc275803c80eb 0x413421c85ed0bc6 0x5242068bab0832 0x40c03a81650986)) (q (w 0x17f4090803d85e2 0x12c31380230542 0x1740df801300c6 0x15f41938c828047) (w 0x1ba2025c0b70342 0x1a2c49a83d30b62 0xc045148277064e 0x40c261804b1082)))))) (q (q (q (q (q (w 0x249449386bb0fa2 0x18c01189211266 0xa540df805d0026 0x2b43c682048027) (w 0x195c584865d0e6e 0x1abc009402387f6 0x1b1c3aa841c8027 0x2de44e8404b8012)) (q (w 0x267447e85830f46 0x214a02ec57d1cf2 0x331405b882f03aa 0x263c85a857d00ba) (w 0x24bc4e78967159a 0x12408180230cba 0x4c004803b06c6 0x3a011c6af0cae))) (q (q (w 0xb6416e82d5050e 0x35d408f406387e6 0x3c1c7a080530cb2 0x169c0a1409387f6) (w 0x119436b8d4107fa 0x201a049c0090126 0x342c5f98eeb018e 0x5dc21281ab01d6)) (q (w 0x25e2ad846509e6 0x2eec37085030599 0x25c0e18b6d13d6 0x35041fe82050ab6) (w 0xfec20285eb08ca 0x8c00981bf0126 0x2e60bb85f88127 0x3b8c0e6875710a1)))) (q (q (q (w 0x258c3ec80b9167a 0x1247a0806b0cb2 0x24c1fd802306c6 0xa14025406b8026) (w 0x4c0df809300d6 0x159c3168e3e80d7 0x130c02980f10c3a 0x22f4783901902ca)) (q (w 0xbc4004803b0206 0x3382049c3630092 0xae411686211faa 0x36c0a982dd1776) (w 0xb742a640b9930a 0xda46a38e81001e 0x318c54d88fc801f 0x18c00783471c4e))) (q (q (w 0xec08181bf0172 0xd8c02482f10012 0xa46b7400f8126 0x2db4107860d0266) (w 0x6fc00780c30386 0x92007c3630092 0x249c09280db01be 0x24cc49281b5125e)) (q (w 0x8c00981bf001e 0xfa42a6400f80d6 0xddc1b8906b0a16 0xf7c007806306f2) (w 0x3e0118013037e 0x9666284b50dfd 0xa040d081cf02fd 0x6fc4aa8fff104a))))) (q (q (q (q (w 0x351c740821a8127 0x7e205cc3690342 0x8fc18a827f0c5e 0x2e9c1c590c300be) (w 0x1d843828adf1d72 0x38fc3d487a30bda 0x40c292838711fa 0x12417880090076)) (q (w 0x4ac422405f82ca 0x1832061c0b9061a 0x1764061857d216a 0x2401d81bf00be) (w 0x30e15083630092 0x73c42081a110c9 0x31e490881d03aa 0x31c03580c30125))) (q (q (w 0x4c0078023004a 0x5944aa8138801f 0x1abc0074013864e 0x2ca42e388fc801f) (w 0x18c15983470f4e 0xd8c02480090076 0x306c0298b0c8047 0x14e029899a80d7)) (q (w 0x20ba007c00f0529 0xc4cd40938cb2 0x12743a28d228007 0xda47408ef08187) (w 0x142c75e40c79a8e 0xf7c1bc837706e2 0x33206fc1bf00c6 0x18c107885306d2)))) (q (q (q (w 0x3ee00789ba81c3 0x59457786e50835 0x3f607d800f02aa 0x2d94589859f07f9) (w 0x31043e88d170da2 0x9741c5876f0e06 0x1adc17886390c82 0x40c068411f88ca)) (q (w 0x103c810832f0fa2 0x32b45778b07023e 0x1ef2068c363001e 0x19042e6845b0e92) (w 0xe2c16e825d140a 0x1614189876f0566 0x3e407f80c710ee 0x269417886b72036))) (q (q (w 0xb4c32d884f1192 0xd8c65686b12042 0x1cc40008cf88243 0xe2c1a0827f03f2) (w 0xd2c5368701174e 0x30bc393872906aa 0x269446481210382 0xbc415086270cb6)) (q (w 0x1ac48108363195a 0x160c64f8c748003 0x18944e8870f04ba 0x4861698853019a) (w 0x48e5368c9f174d 0x126c12e842f1a45 0x17343b7849f0716 0x30cc43d8a1d0626))))))))) (q (q (q (q (q (q (q (q (w 0x3fc09081230f7e 0xbc435b841b01f2 0x214c06689ad11a2 0x32b4358902105a6) (w 0x1c9a07ccb0706c6 0x33407c81c10246 0x4084169800110a6 0x106c80d8b070d62)) (q (w 0x1d3a000c363195a 0x29b42f68473025a 0x14ac5d58419209a 0x52426187270a4e) (w 0x43e881031882 0x32b4150862705e2 0x406c068841b06c6 0x600780fb01fa))) (q (q (w 0xcbc3e8812f0111 0x406c6568001081e 0x2774007836301fa 0xdc15c4001801e) (w 0x36c16e846516e6 0x400480fb001e 0x3c80d800f13ba 0x8e16e8022806f)) (q (w 0x382044c0c71c25 0x115c6f780890cb6 0xae4011840f2042 0xb7446e81651c6a) (w 0x76406d89dd0836 0x40c00780fb037e 0x402480090076 0x3c80d803706c6)))) (q (q (q (w 0x9a43a584328003 0x8e6ba8e7b16e6 0x25ba01bc6e513f9 0x60008089801e) (w 0x8a063c42f04bd 0x310c64b4023919e 0x2d62328639016a 0x2d427a85150d69)) (q (w 0x6fc1b18465050a 0x2d600786b70002 0x12c40c980c70a45 0x17742ec824f1646) (w 0x96c3e880250a8e 0x31e07780010206 0x3460078363195a 0x35445d3839d1a3d))) (q (q (w 0x2d7c193872714da 0x3c0008e810172 0x386079902081b7 0x59419389550139) (w 0x1ac407040f38002 0x36c178810f01e6 0x3c58380b501a2 0x3840cd40f38112)) (q (w 0x170c01e807502ca 0xf6178800f0002 0x19427584390e9d 0x10341c585f308e6) (w 0x29b43f08419209a 0x106c39381490986 0x1f4401e80130382 0x417880db01e6))))) (q (q (q (q (w 0x2c1c15080890c4e 0x32b406880b5001e 0x3c4ee800f06c6 0x3c0df80228027) (w 0x8e0008013065e 0x2dc6f58099095d 0x24140548d5b0502 0xd8c07780c70d3a)) (q (w 0xf65838001037e 0xe746028c4f0cfd 0x2dc68f857d1b02 0x2bbc20d8d510502) (w 0x22474080b9064e 0x8c01e800f160e 0x1960098001065e 0x1d632d808f10a5))) (q (q (w 0x181411387430f21 0x1b340158445048a 0xc741ab8077026e 0x2a8403a884f204a) (w 0x1ca44f687170e02 0x1f4420d90211442 0x8c01e8065195a 0xd8c150832f081e)) (q (w 0x27740098089001e 0x1f5c09d4013801e 0x45a011c3630b62 0xae202800b0022) (w 0x241b1864b0d69 0x15f41ce826a807b 0x1ad42ec825d044a 0x2c1c0b2805f0c4a)))) (q (q (q (w 0xf44ee841b0542 0xec025896f0d6e 0x400983630012 0x233c3aa403d801e) (w 0xa0460c404b883a 0x120c7af40238046 0xc346a583cb17ca 0x2bc202fc0090342)) (q (w 0x35441b78099074e 0x37b460c85031d02 0x1964ee830d0bb2 0x1de0ee81d50441) (w 0x68403b805f0661 0x17e0008025001e 0x30646f5854f095d 0x103c011806500be))) (q (q (w 0x6fc4ee8b07004a 0x4009804b007a 0x26ec0078aef001e 0x92c2da4001801e) (w 0xae45dd833f17b6 0x1e72007c2a105ba 0x40d2009c46500e2 0x289c24e8521021a)) (q (w 0x712011c6570392 0x2dca01ec1810ab6 0x81451581c90a42 0x8c1508737007a) (w 0x8e1fd836308ca 0x71c51381f51749 0x12e0b38cca807b 0x7c1958a150175)))))) (q (q (q (q (q (w 0x30cc1e9837d06a6 0x28ac704851d006a 0x7241838d73032a 0x71c5138b07102e) (w 0x7e207829506c6 0x71c311806d0079 0x227c72c88a480bf 0x40d2032c895102a)) (q (w 0xff203bca27102e 0x195c00788f300c2 0x227c32d865d1136 0x457984650002) (w 0xf460d800280c3 0xfec03080230113 0xdac740856280c3 0x14b409882491f4a))) (q (q (w 0x2acc45187d1140e 0x195c35786bb001e 0x227c32d865d1136 0x225c44183630e6a) (w 0x23e3138001112a 0x216c1b586bb0261 0x1c143d688051912 0x1943e387bd0f7e)) (q (w 0x226c32b800f140e 0x1cd444f865b0cba 0x23c452889506c6 0x444b888b00c2) (w 0x1ad2032c00115e6 0x2ea456183d3044a 0x289c03b81c9032a 0x1adc4ee8d4f038e)))) (q (q (q (w 0x2ab45b7408f86c6 0x71c04388f300da 0x18f4066833080db 0xe0c2be8c3307a6) (w 0x23444c784c30492 0x195c32e899d1cf2 0x1abc3e8865100da 0xd8c04785fd0d76)) (q (w 0x3c00f40998c4e 0x18404c829513ba 0x3e94094401f80ca 0x17c0e48555177a) (w 0x340e3876b00de 0xc0448c1b000a 0x1940308363003e 0x16dc1da8d4a800b))) (q (q (w 0x382458a8a150aaa 0x7240ca8b53006a 0x289c007881700ee 0x361b189dd038e) (w 0x40d46258a87084d 0x1f1200fca2711e6 0x2662168ba91a76 0x204c7f7810710f5)) (q (w 0x2643e884c30492 0x23444c782a90b06 0x289c4ce89d1125e 0xd8c00f86570cba) (w 0xa5400685fd0c4e 0x140328061001a 0x1efc1d7847a8133 0x173445e906f167a))))) (q (q (q (q (w 0x2f545878155093e 0x306c47a81c708b2 0x26478380030112 0x160328061000a) (w 0x12030c36314b1 0x118c35a40059aea 0x2267a087c480cb 0x166c04cc1ad0bb1)) (q (w 0x16c41a440a987fe 0x31e40e340b59866 0xfec28d40b980ee 0x35d432540bb88ca) (w 0x3465158fae818f 0x139206dcbe11b6e 0x147404282690796 0x2e424781c91c12))) (q (q (w 0x1dc583881715d2 0x195a042c363001e 0x9340af40e185ba 0x1a2054c59b0152) (w 0x14943e8869d06ae 0xa041dd86bb1072 0x471e888b06c6 0x38f445180a9112a)) (q (w 0x1ccc3aa40a98002 0x471e841d0d76 0x20e451487d081e7 0x225401481a1013a) (w 0x2a44528b4301e6 0x38f4451889f1116 0x39c05d40298002 0x2d4064409d88ca)))) (q (q (q (w 0x2a635d80230502 0x399c42981a102fd 0x1c3c4c789d11452 0x197449789cf0552) (w 0x1f44054801f0cae 0xa541b180230d76 0x2d601a81c88153 0x195a05dc2290cad)) (q (w 0x9c432b40c984e6 0x3ce11a865681cf 0x195a07cc26f0cad 0x2f5c32b40fb845a) (w 0x3fe691865681fb 0x195a083c51d0cad 0x375432b410f9a1a 0x4866e68656822f))) (q (q (w 0x195a091ca190cad 0x382432b41258aaa 0x4ae75d86568253 0x195a096c2a10e6d) (w 0x41ac32b412f8406 0x4ce78a86568263 0x195a09bc5b50cad 0x296432b41399d02)) (q (w 0x50e6eb86568277 0x195a0a2cd4f0cad 0x39c432b41499bee 0x53e73a8656829b) (w 0x195a04dc09b0cad 0x261c32b41518e9a 0x55e813865682a7 0x195a0aec2a10989))))))) (q (q (q (q (q (q (w 0x2fc32b415f83fa 0x5861238656817f 0x195a0b1d07b0cad 0x2eb432b413d827a) (w 0x5de40b865682df 0x195a0bdd0350cad 0x2e9432b418d9022 0x65e1b586568323)) (q (w 0x195a0cdc3f90cad 0xb6c32b41a38472 0x44e08986568353 0x195a043c0870cad) (w 0x18432b41ab83e6 0x1ae150806a80c3 0x195a01ec03d0cad 0x1dc32b40898112))) (q (q (w 0x30e061865680ef 0x195a06fc0df0cad 0x18c32b405f80be 0x3e007865680c7) (w 0x195a036c06d0cad 0x52c32b401f803e 0x2e605c86568297 0xea042c0850cad)) (q (w 0x3c060403b8012 0x361a007c89b0cc6 0x3c00241ad9686 0x46a18001112e) (w 0x352c35a815a801f 0xf2c0048363060e 0x2dcc24e80b90c6e 0x4a401a8595024a)))) (q (q (q (w 0x1dc0e48a2b0066 0x141b18a2700e2 0x103a0adcfe3001e 0x56c0078023011e) (w 0x56e011800e811f 0x3c0ad808f0019 0x17c1fd803c801b 0x19840068363001e)) (q (w 0x2daa006c00d0006 0x2294406809f0b22 0x65c09e816110b6 0x3840998839073a) (w 0x3e17880c10162 0x38ec0e183cf0261 0xd1c00788a306f2 0x4445889700c6))) (q (q (w 0x3e0068295000a 0x41245ed814d0c41 0x1b202fc16f01c2 0x1b2a031c00d06c6) (w 0x18c007408f8ffa 0x3c1c02f80c0801f 0x3e0068005001e 0x8c02fc0011c36)) (q (w 0x3bc02e804e80c7 0x39e40e381c902aa 0xec004898f125e 0x3414a8063000a) (w 0x1abc007865d00be 0x14007806b001a 0x17847c885e4800b 0x222463d8060801b))))) (q (q (q (q (w 0x141b18001001f 0x226c3578029000b 0x444f8af30cb6 0x2a4063801e8053) (w 0x25bc497906f0cba 0x21200fc0050052 0x144dd8fe30046 0x8c05480048047)) (q (w 0x107c22940058052 0x176077821d117a 0x6440c28d3b004e 0x71c01e86bb0392) (w 0xd8c17880051fbe 0x160148023003e 0x1200fc2950045 0xa4011801f0d5e))) (q (q (w 0xd8c000800f1aea 0x40038fd08003 0x2c9c188803a800b 0x22941d288950d0a) (w 0x7e0009002801f 0x2a4c5538075004d 0x5543ba8ae51dfe 0xd4419b82f707c6)) (q (w 0xaf409481c88047 0x2aa014c77507ce 0x28e475c81690446 0xe840148a930296) (w 0x289c7d680190046 0x3f8c17883510cb6 0x9c52b89e28033 0x644de829313de)))) (q (q (q (w 0x3f8c80d841b02ee 0xd44002833712de 0x1dc51582748033 0x17e7f18029a036) (w 0x14032801f0032 0x9a030d021066e 0x18e19b8293065e 0x146420f8aa71e51)) (q (w 0x23473d8b730f7a 0x1d2032c52d08ca 0x3d43b08aa704aa 0x1c7463487fd0fe6) (w 0x3bfa042c3510002 0x244429825518f2 0x1944c780850c02 0x3eb419780271cf2))) (q (q (w 0x406c0318a27137a 0xd444b78d7500c2 0x1419b8177003e 0x7c00283370052) (w 0x62014d0211fc6 0xa400f86b70cf2 0x106c530808c8033 0x1f6c4e8807f0ef6)) (q (w 0x7c1a882930a5a 0x64197802712de 0x406c19b80290002 0x6402f801e8033) (w 0x1b9200cc337000a 0x64810402982e6 0xa66ba80288033 0x1b94061825d19d9)))))) (q (q (q (q (q (w 0x2a8c654406188ca 0x2fb431a849c80c7 0x7240c9803500fa 0x1f60158aa31eae) (w 0x2cc45498aa700e9 0x288c44280230eea 0x289c7d6807d10f6 0xd4419b81770cb6)) (q (w 0x8e01582812006 0xc7203ac07d00ed 0xe24599825d1abe 0x1da4030901105ee) (w 0x2bf450487751526 0xa04011884f00ea 0xac19b80012006 0x3f8c002801912de))) (q (q (w 0x6f428286888047 0x18dc1ed83052112 0x2f1412e845b11ee 0x45c24e8a370b56) (w 0x193c09480270b2a 0x55408e8033006a 0x289c03b80710836 0x401481c70392)) (q (w 0x3f8c19b817712de 0x1da403080b88067 0xcc1db8a090eea 0x3f8c4b7900315de) (w 0x6401183370002 0x4c05c4023800a 0x4e0158012806b 0xcdc00980750171)))) (q (q (q (w 0x4e7f180050032 0xcdc019c0330171 0x18600280130032 0x36c0148df51bc9) (w 0x1400980230032 0x3f8c5778061003e 0x55401b4013a042 0x5542bb40199846)) (q (w 0xac232811f0b4e 0x702011c6b70286 0x27f44c58af7026a 0x9c08188770046) (w 0xa619b80130d62 0x21ec0118055024d 0x40c06280290cb6 0x1ac4013896f05e2))) (q (q (w 0x4a011c3370026 0x406c7e88023081e 0x8e0008043003e 0xac19b82550069) (w 0x2bdc64e40298046 0x107c3af8b730f4e 0xd3c07b8cdb1d72 0x196c014884f0b0e)) (q (w 0x4c3588027081e 0x400c4b7901b066e 0x38fc20d40298002 0x336c20f860716e6) (w 0x214c73b84e7069e 0x289c4de8fad1456 0x25bc80182f10052 0x9c20781770002))))) (q (q (q (q (w 0xcdc00980230d62 0x2e2482940239fc6 0x18c2ab84db0d06 0x8c32580128053) (w 0x155c3ca40238056 0x2d32014c02900c6 0xbc400986c30032 0x361200ccfd115de)) (q (w 0xe94522824304ba 0x8c00c865b13a2 0x406c4b782f10d6e 0x667e880012006) (w 0x27f42c1810100ad 0x400c1d2865b0836 0x19e402a89e50002 0x406c8018fd10032))) (q (q (w 0x25bc35b80230002 0x28043348a648033 0x270c1d285830202 0x65477f40358cb6) (w 0x3d441a7885304aa 0xd44e88a271f5a 0x406c80186790836 0x44b7801902ee)) (q (w 0x3f8c35b8023066e 0x6400080428033 0x7c19b805e806b 0x270a00cc019006a) (w 0x154536865b0d3e 0x8c0e08c2f0e4e 0xd620d816505e2 0xd408186b1004d)))) (q (q (q (w 0x8c19b86791fa2 0x25bc00f80130d6e 0x8c33c8032803f 0x7c19b80190d6e) (w 0x101c177803e803f 0x640008aef0067 0xc3200fc01f0026 0x19e457480b909b6)) (q (w 0x4c19b801f1aea 0x3f8c00c86b70046 0xf8a009c013081e 0x14448e40198e0e) (w 0x14b4088401f8002 0x1b92011c8a3112e 0x9c011817b0302 0x11940158d410d76))) (q (q (w 0x28c4bc403587f6 0x95414488431496 0x24ec296824918a2 0xcdc459894b127a) (w 0x10e6ca8d76806f 0x14619b8255010e 0x15a02ac10b1309 0x69c05983a30ce2)) (q (w 0x40db8e7910fe 0xcdc01380550986 0x33ac149887e80af 0x15426180570706) (w 0x5b202ac337004e 0x1544d08871034a 0x8c01b805100ab 0xd42fe8627004e)))))))) (q (q (q (q (q (w 0xcdc009802d003e 0x7e00986bb0002 0x3d9a01ac6bb0025 0x16c40d0909d0d3a) (w 0x407a01bc8a3004e 0xdc45281ad163a 0x9c02088950986 0x216a01bc8a3066e)) (q (w 0xdc04e8ecb02da 0x228c5bf888b111a 0x7c0008013005a 0x1b200fc337006a) (w 0x7e009801f066e 0x2c008801502f5 0x25c680401f803e 0x97415e85d0806f))) (q (q (w 0x2a02028c59517de 0x14410e82e30096 0x129c760404b85e2 0x3747bf83d7212e) (w 0x12cc27b81aa80a3 0xc40288155033e 0xe2a028c0dd0076 0x178c53687cd02ce)) (q (w 0x9746c682e30eb6 0x1445f78f25043a 0x3bc082804b073a 0x12e01d84c305e2) (w 0x12c4518b43001d 0xe401b889500d2 0x388483188970a5a 0xec2fe8627146a)))) (q (q (q (w 0xcdc4518b7f003e 0xb4441888d1116 0x1ea007c0010026 0x6b41d283110fc6) (w 0xfa01bc8a3114a 0x10444a80370b62 0xcdc4518b7f0076 0x222c0078407111a)) (q (w 0x7c0008013005a 0x32432380fc801f 0x7e0e3808700de 0x19ac2fd80810bb1) (w 0x4c00f800e806f 0x2d5402d400f8056 0x1067a3800e803f 0x12e0008dad001d))) (q (q (w 0x3438e821d1769 0x203c4f68a390a1a 0x1dd43bc8a93154e 0x178c15382e2801b) (w 0xf9c1cf82c10e8e 0x189c261800d1412 0x361a882f10bfa 0x27440068065131d)) (q (w 0xd40138e7900b6 0x197446889ad133a 0x4c007833706a2 0x3c79e804b0082) (w 0x328c753898e801b 0x14945a8885309ce 0xd62d88aa300ce 0x21ec069828109cd))))) (q (q (w 0x19741a88337006a 0x274400f87da806b 0x197435d8027006a 0x3c70d833706a2) (w 0xbc40008013005a 0x3cf4025800d0082 0x19c01b400d801e 0x386c08d8f08803f)) (q (w 0x4009802d001e 0x134662402d801a 0x15ea00fc01f1f36 0xa8c51d403588ca) (w 0xe943be87610e0a 0x6f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,128657894416490),(2,136354878406814),(3,136352328269855),(4,1761313),(6,74962071659622242330271776),(7,9150643508734669021230),(9,129208052826167),(11,58034269170234212299620385),(12,215421214094086426220741001247),(13,1117019714067316767),(14,102815948431406),(15,626468692572213373289414271009),(16,15100698736),(17,614085966415816501887655739422),(18,1843345),(19,14362787926),(20,9335174021312192692257),(21,1925315),(22,74962071794734633963118647),(24,475423383278327734429534240801),(25,9187491965289029156897),(26,8670956120619963531379),(27,1072093857196046178592678666287),(28,8671010151720326799393),(29,704545),(30,1053944578057519150),(31,68010194794519214710562849),(32,9150643508734669045815),(33,7896026206101581267083),(34,7084252369418885275673),(35,69955653855569445169670854628402978838),(36,12214255649),(37,9150643508734669094967),(39,34760011924706101771321366),(41,128657893703713),(42,2765606862747638193856467350061620575263449120),(44,579423642696077408315296374816),(46,4746623649261840723458704741425202),(52,284753715345052498620337020950),(53,128657893220385),(57,1008911880251375649),(59,8671005642624014008366),(60,7708172374925484602595248007774234),(65,8486511185786644996129),(68,70730683680967664834838574),(69,1042382087327481035551121268767),(71,1945621567262883896),(73,9664552976),(74,8523238029752802369582),(76,76473229073770815925444802),(77,6899793932026177134622),(80,9298217485518836817966),(82,4766829272729370187430001906024479),(83,9150449855604658192552),(86,14698045552),(87,129205166882862),(88,6509830169),(90,13355966599),(91,123709823664281),(93,100616656707630),(94,20771641890459601515178760084308377632),(95,1116995523334570030),(96,9664471073),(97,1035938977184825390),(101,1042382087327481035551121268758),(102,869296444452053104),(103,134702389682331),(104,76170997479222030648885386),(106,284745856257169717222252421142),(107,8301899611166688419864),(108,129205569691694),(111,75263897281575707069374488),(113,708172733762614003680923615263),(114,1058470170803527726),(115,129205167022126),(116,65289853400927223210492040),(117,127007150645393),(118,1013390737981440055),(120,74962034901257475687391319),(121,127004801294382),(124,102815813951534),(125,127004935774254),(127,1035927981262946350),(131,869293696008380462),(132,1035928528602734689),(135,1139516821147656238),(137,1058469619772219438),(138,8634085138376320884767),(140,4543737650481146606024477597900833),(144,101716235460654),(145,129205166981166),(146,106114953125934),(149,8375664084310824402990),(150,1058470171944370223),(151,581900129672843482721797849134),(152,67706967188395287235641377),(155,98967590600750),(156,106114214731822),(157,100066228879406),(159,129205167005742),(160,12684992558),(161,1139539913509019694),(162,129207784005678),(163,74962034757124693277745207),(164,127005002620974),(166,12953428014),(167,1058446528417554478),(168,1103511113872875566),(169,1035930730847363118),(171,1135036313881763886),(174,9150454358652314845231),(175,9335065914029139451950),(177,7158178967747667476526),(181,1035933473921310751),(189,80273610948654),(191,1135043456009134108),(198,118210050646062),(200,1053944578527420462),(201,123709286916290),(205,15975628001108501577760),(206,1058448726903808046),(208,123708078530713),(209,8671005645374336581678),(212,8264938575075259826209),(215,36574286156377732552253472),(220,139103321694353),(225,1008893188419813409),(248,864777997390716961),(255,104576695600647841765367834),(256,873792345753075846),(258,124804368777350),(259,15101264017),(261,873793445264703622),(262,873797843311214726),(265,1062978719843835950),(266,8670811987840976789619),(271,986399382491603098),(277,96768365748270),(283,139102583791803),(286,1053962170780434567),(298,87421711753262),(315,37783396492984790827851801),(320,139103321997465),(330,1892466),(332,1139534415481421978),(351,8080547689484381446177),(353,105562780344367),(354,309521584070549423609117614102),(368,1008893188418953249),(382,102816485367922),(385,7158178972145177116786),(388,819754100241612915),(390,123709555228829),(401,129205167063086),(407,1761394),(433,1581239),(445,16711401502),(472,123617277192009961460531234),(473,68010157901031067291451425),(486,37783396492986990186651673),(506,1139537714419007696),(509,1794187),(515,873803891430621217),(519,2039922),(522,1053942378966736919),(525,15436824666),(542,16913350780),(576,128657491804298),(580,128652659474566),(587,19647258430245742634549270),(622,1013429226861772953),(627,819738702582046743),(637,1135030815786500241),(651,14564114486),(670,12765664862997775466522),(686,1117016417009008792),(697,65893357062023359596052636),(700,98967590625448),(714,11409866798),(735,136355147202680),(756,1859799),(757,15705333875),(763,136355079848104),(764,123709756252314),(777,139103724642491),(797,869298093652418713),(805,139104932864194),(807,129207717494919),(809,8744810645413869043827),(818,129204227285038),(825,1135036313881780394),(828,138554237534427),(830,13651113095329869389874),(833,864778000075456545),(835,15235178610),(846,963870386419859479),(850,71031291804385585078034547),(854,1499250),(858,1117019165787865203),(859,15436898419),(860,9335169523761758765171),(871,15503851655),(903,1134973634403524720),(912,76473708729631534216478835),(914,3383583),(921,1013430327044579443),(924,106115490013355),(940,6936818044912748806259),(961,124807925784691),(973,6899902032168378056819),(978,284755528881373903497283764246),(982,3383643),(983,2842911),(993,986394433817034909),(997,9334894774494520754291),(1006,869297544567668850),(1007,74960115935388734656348191),(1012,869297544567799922),(1026,3416445),(1118,15705260122),(1131,29319808829440772280672285),(1208,1053969871657287846),(1212,284755528844462396549617623062),(1244,124806650757288),(1245,1917158),(1294,981870488190722141),(1299,1302675),(1301,10671562887),(1306,1008911880251637793),(1322,1139513522008596634),(1327,29319845736435871566266394),(1336,37783211917454912755327005),(1368,16913318012),(1379,16912449583),(1386,50478224155869445255217178),(1391,3416411),(1401,15704768542),(1415,1135030266030686301),(1426,37783211994006760236449824),(1438,15704752156),(1443,15436316700),(1448,14698143901),(1454,128658297323616),(1465,15772377286),(1500,581900130816564151433211117614),(1523,10671579283),(1527,11812519982),(1548,711654513233231905),(1557,1058448728715903022),(1562,96722736381093845670412320),(1568,10551929453568162258970),(1593,869297544366366874),(1609,1139544860908806301),(1613,102816485294234),(1620,105563720744993),(1622,15436529718),(1629,986394433816969373),(1632,111838699131638170830815282),(1633,15704965174),(1693,13288857739),(1707,103366643761299),(1712,711654512695975969),(1722,195),(1733,102815948292142),(1750,12885426223),(1760,15705047104),(1763,58035339135439730027274273),(1773,8264857502583775559738),(1778,702645114417717281),(1784,1139544861848338604),(1798,981870488190181403),(1802,86871083188271),(1805,10603585566),(1807,15101149329),(1810,136355079921832),(1824,8634112174271495225478),(1834,1008923974476439599),(1852,1117015867252408409),(1862,8043492070650799120522),(1864,12550856839),(1869,65893947393870761792094364),(1905,8633778867209890963487),(1915,309519770017737215563647942678),(1923,15705309280),(1938,11812552750),(1939,11409891374),(1943,9335061411529963667552),(1950,16643981359),(1953,7651336278),(1960,393702715667657787947958591520),(1972,1116998272918880313),(1976,981871590655615111),(1984,8264983604474263158880),(2007,9298217465724473000070),(2008,80273610948655),(2010,864774698855833633),(2024,15436333086),(2029,1499183),(2031,1916975),(2033,1884207),(2035,869297544768921628),(2041,702645111263453217),(2049,15436611648),(2055,8634040080387332194393),(2058,106114751733806),(2059,7158178974346951868550),(2060,16644915320),(2061,15436873824),(2073,842260551895662704),(2089,864778000343957537),(2097,1008911880251736097),(2102,96723215973969593341706272),(2103,15704997946),(2108,1022419930287661190),(2111,1008892085954682913),(2124,15637749806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x19ec4c785e10259 0x1c3c01b87e70cfa 0xbc432e801f13a2 0x3c1a8802d0082) (w 0x3cf4025800d0076 0x4c14a802b001e 0x343578012801b 0x3e32e8072801b)) (q (w 0x542008e1f002d 0x2e019800b0022 0x3702008c00d1375 0x10a009c00d0002) (w 0x2241fd805504aa 0x40648378059144e 0x9c000801b15e6 0xcdc008800d0d76))) (q (q (w 0x2cf45a888bc802b 0x403c07b80d500d2 0xcdc013835110a2 0x3540218b3c802f) (w 0x3b442984e70112 0x5414080170cb2 0x1aec57980271aea 0xcdc000801b2032)) (q (w 0x3483780130022 0x3c1a00ac0110d5e 0x2bcc00381df0052 0x17469d40178002) (w 0xf40e4819107f6 0x41bc1788017038e 0x3400980150076 0x560d088508027)))) (q (q (q (w 0x4457986af000d 0x51a00bc001001a 0x370400b8f510d5e 0xcdc000843d20de) (w 0x5e0098011001a 0x41fc7da825503e1 0x37040298659133a 0x2bcc00580068037)) (q (w 0x642005c0010036 0x71c0e4815515aa 0x37041d282f10016 0x4c00b843d20de) (w 0x347ef800d0002 0x2c14a80108017 0x3632c80528017 0x2c09d814f0391))) (q (q (w 0x2c6564005800a 0x1600289ba8023 0x1c00586bd1111 0x4ea000c0050002) (w 0x1400086bd0016 0x1abc00886b30003 0x167f180018002 0xa0434181b920a5)) (q (w 0x245432e8000800f 0x1af400240018016 0x11442140018002 0xe0400040059bca) (w 0x460d180008017 0x4e000832f046d 0x407384650185 0x3da4052897c802f))))) (q (q (q (q (w 0xf7c48a832f113e 0x1ab400b401f8002 0x423280e50d6e 0xa60578000802f) (w 0xae6b081d30135 0x2016ccbb0001 0x76406f402b8056 0xde17d80008067)) (q (w 0x201ec2fd0001 0xf0c00040418772 0x1161e080008087 0x2025c0e70001) (w 0x62c000404d8606 0x14e0c4800080a3 0x202ac17d0001 0x60c0004057830e))) (q (q (w 0x1760bc800080b7 0x202fc1710001 0x5d40004061877a 0x1961ca800080c7) (w 0x2033c3970001 0xe6c00040698792 0x7600e800080db 0x2037c0f90001)) (q (w 0xe340004071877e 0x1d61e3800080e7 0x203dc3910001 0x43c000407d9aae) (w 0x2e0058dda80ff 0x2040c3990001 0x362c00040858246 0x22674d8000810f)))) (q (q (q (w 0x2046c12b0001 0x3e0400040919e5e 0x26e7f38000812f 0x204ec12f0001) (w 0x41e4000409f9b8e 0x2a681980008147 0x2055c5730001 0x2ee400040af8eb2)) (q (w 0x2e661580008167 0x2062cc730001 0xc8c00040c78426 0x34e09f80008193) (w 0x206acc350001 0x194c00040db8d4a 0x37e3cd800081bb 0x2070c0e50001))) (q (q (w 0x324c00040e58f96 0x3b63ee800081cf 0x207ac7e90001 0x54c00040f782a2) (w 0x3f60ab800081f3 0x2050c0a10001 0x3a4400041018f86 0x42e0ce8000820b)) (q (w 0x2087c2370001 0x326c000411182be 0x2fe05f8000822f 0x208dc1630001) (w 0x254000411d831a 0x47e3098000812b 0x2091d0170001 0x85400040e381c6)))))) (q (q (q (q (q (w 0x4a652a8000824f 0x4da000c0a50001 0x45c04380a59e4e 0x45e0cc802a810f) (w 0x2d72095c0171375 0x4b608285bf0212 0x26ea097c23d17dd 0xdd42bc41338052)) (q (w 0x3f44dd413586de 0x4f602589ba8277 0x4666b081190385 0x1fe038807f015d) (w 0x2947b880f701cd 0x1eb42b2857d0022 0x400c1a880d50eea 0x116c03f8cad0836))) (q (q (w 0x55407e81430c82 0x4f44dd86b7017e 0x29207bc12b0266 0x3d0a09fc0f501b2) (w 0x400c1a8801f0002 0x4fc05f8fd1195a 0x1652000c13d01ee 0x194026801f847a)) (q (w 0x600089ba81ef 0x1d602180750149 0x4ea01ec03d0149 0x2435b8083021e) (w 0x199401e80648277 0x4c8318a3500d2 0x4c05080828027 0x53403081188027)))) (q (q (q (w 0xc4097403d81ea 0x418c51a809f008a 0x4c09580f7007a 0x3e409e80010276) (w 0x17a407e40018266 0x6000901a8027 0x106c07187af0a79 0x5547e88027195a)) (q (w 0x12c320845b0052 0x103c35889bb0d6e 0x28a018c12b0002 0xa201ece8d0216) (w 0x5aa022c1c102aa 0x4018837b0066 0x10c0524001a036 0x41408480be8063))) (q (q (w 0x34c04840338096 0x48c03286b701fa 0x12c0008105028a 0x1ab400080330d6e) (w 0x4242df40838002 0x20c0964091820a 0x18c10640838002 0x1acc04140a580ba)) (q (w 0x2d472040018002 0x20e08e80f90902 0x72205ac35101a9 0x12c00080ff0216) (w 0x42c03b40d39376 0x24203bc1c90106 0xa45ae40338066 0x408280330016))))) (q (q (q (q (w 0x606986b301a6 0x3b409b81070455 0xce03987208017 0x7e07c801f01fd) (w 0x3f400080990d69 0x26ec35b86410ada 0xb92039c133027a 0x3c9c0648f710372)) (q (w 0x3f403f81110022 0x7c03fc0010d6e 0x1cc00fc13d0266 0x32b405a900280e7) (w 0x33c2d880e68107 0x1d403e8065031e 0x5c07c81330002 0x137407440758096))) (q (q (w 0x193c09b80a708c2 0x2840a0869d005e 0x4479380c3010a 0x12c00080450026) (w 0x4cc03a80fd007a 0x2d1a008c01701f2 0x20c03c80610b16 0xe74025841b1562)) (q (w 0x1c9456f88050eea 0x4cc0aa80110e4e 0x1d402580bf002e 0x4434380648023) (w 0x1d407e804b00e6 0x492008c9bb1fa2 0x1547928ca901ea 0x4400486b50052)))) (q (q (q (w 0x1fc01440138096 0x1a009c0130096 0xfca003c009021e 0x3d404689b9202a) (w 0xfa017c04b01b2 0x32a4051864f0b56 0x400380fd005e 0x26ec01480130022)) (q (w 0x15e409c8c188023 0x6842e9855c8027 0xbe004803f061a 0x44207812b003d) (w 0xa402b80768023 0xd12008c9bb0022 0x3a3405580bb0242 0x12c03280690086))) (q (q (w 0x274032829d01fa 0x1adc06381450246 0x408980170d5a 0x1ae200bc04b0022) (w 0x7e2cd829909a2 0x5ea00bc0171375 0x26ec5f3805b0226 0x5c00880010266)) (q (w 0x3ec80a8bee8003 0x5e02080118af2 0x16432c80031b81 0x1aec0138cc32032) (w 0x2b400680b90002 0x3c477b40038172 0x3c1c20a88bd087a 0x2e435d8027023e))))))) (q (q (q (q (q (q (w 0x160c094843c801b 0x39e446b87a5167a 0x22f46e08059133a 0x8c6619019082a) (w 0x2e435d8027001a 0x18431d8130801b 0x47c783811702fe 0xc006801b0172)) (q (w 0x19a001c0b90002 0x36000801d002e 0x1a345928667035d 0x370480c843d06a2) (w 0xe7406e801f1986 0x435d80670e66 0x125a00bc0210172 0x19c59e839d02b2))) (q (q (w 0x540bf401b8252 0x10f43468a71058a 0x19641a884c30036 0x2bcc20a88bd1b82) (w 0x3400b8cc32032 0x2e400086bb004e 0x4a006c0030042 0x7403380c50082)) (q (w 0xbc2034013804a 0xc0068013002b 0x113c84c85f68007 0x3cc218849b0c2e) (w 0x17ac001811b001b 0x414a80b90002 0x38944b8400380da 0x3cc21886cf0422)))) (q (q (q (w 0x12c000811b0612 0x4c01b80108027 0x46000801d0006 0x74008800b0099) (w 0xca005c00300de 0xc00980370096 0x66c0474011803a 0x1641a8868d1cf2)) (q (w 0x330c80c8dc1087a 0x5e02586bb004e 0xec43f387cf1981 0x23344d480190336) (w 0x10f432c83510d1a 0x330c80c8af31b82 0x3ec00880170042 0x9c01b85790476))) (q (q (w 0x42fe86bb0026 0x2c001801d05ce 0x6a45f740118096 0xdc2bc80fb002a) (w 0x4400e80010026 0x414a800b0006 0x2e02387288007 0x39e2001c003010d)) (q (w 0x1ca46e0808b00b2 0x460138cc31882 0x145c081800b1881 0x1a8c0c983f50a4a) (w 0x1aec01380111be2 0x740aa800b95e6 0x3408d805300f6 0x47c001804b0bd6))))) (q (q (q (q (w 0x2b7c0ff40118002 0x3104393843d117a 0x4e0bf8af31986 0x46c03180530022) (w 0x1aec0139019001a 0x55402585eb0002 0x1c8400940118006 0x46c02980630022)) (q (w 0x435d8027001a 0xc03d801d02aa 0x418a008c04b0bd6 0x5e000811f000e) (w 0x941f781351831 0x370400e804b1e0e 0x5fc0158af303a2 0x3408d8063002e))) (q (q (w 0x12c2f5807b0002 0x414a80030022 0x14410280e0801b 0x2ba008c46500a6) (w 0x1741068faf00d2 0x1e0c24e401980c6 0x6e05980890b2a 0x6c00fc0e50061)) (q (w 0x40a480110032 0x1652010c00d0006 0x84011c6730c22 0x52400880190036) (w 0x8600680030002 0x144014c1490911 0x34001800100a6 0x174014402f8042)))) (q (q (q (w 0x7c009402980c6 0x1c8200fc6bb004e 0x2fc08f80e50016 0x840178029003e) (w 0x40018155001a 0x1aec01380290026 0x3400181550002 0x6a005c02f0042)) (q (w 0x4400c80170046 0x25a008c0010292 0x47c0038017013e 0x18405740138002) (w 0x24c7714017814a 0x2bcc78381cf004a 0x4400b817f0056 0x3400081490026))) (q (q (w 0x25a008c0030016 0x44654809f002a 0x3400180010292 0x1af400082950016) (w 0xe00086af0002 0x82a005c1410101 0x16c000801d0292 0x74005800317ce)) (q (w 0xa540008003012a 0xe7f180018002 0x2005ce1b0001 0xa006c11f1b5a) (w 0x19743ef40118d5e 0x3600680028027 0x4400580130001 0x2b1c000400d801a)))))) (q (q (q (q (q (w 0x2dcc21882048027 0x561fd8679015a 0x1aec0138e790179 0x544c78025133a) (w 0x19744688e15139e 0x4c00086270d5e 0x47ef8003001a 0x1ce2006c0011fb6)) (q (w 0x4e080802d00c2 0x5602a80eb043d 0x28d400a84650229 0x56001800d20c6) (w 0x17e200bc00d0766 0x5600a801700aa 0x4c00682bf0001 0x3c0004013802a))) (q (q (w 0x33404d400f801a 0x49c05880c110a6 0x66432e806b133a 0x4007836305c2) (w 0x75c06b400f801a 0x34000865d128e 0x81c4174015801e 0x383402781cf0a4a)) (q (w 0x2dc0d0857d02fe 0x130c4e7827710a6 0x19744e8898f0d5e 0x541b180490206) (w 0xec000800f000e 0x47f18013001a 0x2e0e380078016 0x289c7f180391339)))) (q (q (q (w 0x2a2006c65d00d6 0x25e4429400f8cba 0x263c24f80ef021a 0x9c01a86cf0396) (w 0x37c06d86bb0402 0x4e4ce86bd000e 0x127424f845b14bd 0x263c50e84310d9e)) (q (w 0x55402b805f0152 0x3f8c7ef899d0026 0x1c000865d144e 0x1c000800d0027) (w 0x261472a804e801b 0xec0e480ef1fe6 0x15c02f8b0f02aa 0x4c0058009021e))) (q (q (w 0x3440008007001a 0x1c0058be700b6 0x340098009021e 0x26000801300d6) (w 0x1de429a84e70195 0x214c35d906d004e 0x3f8c4a389cf122a 0x1416181050cba)) (q (w 0x4008800f004a 0x1c004800b00be 0x1c4325815c800b 0x240008005004a) (w 0x27441e68914801b 0x19744e7898f10a6 0x1ec33985e9004e 0x13ec008800102ba))))) (q (q (w 0xd8c02f8057001a 0x2400280070016 0x3ec2002c0011fbe 0x16c5f380051456) (w 0xa5400080070016 0xd750006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h95 h103 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577098 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1692 65) 98),(R u55 Z2600 55)⟩,⟨⟨Z289,Z3960,Z289,Z289⟩,(R u18 Z1082 18),(R u98 Z1932 98),(R u123 Z2940 123)⟩,⟨⟨Z530,Z4035,Z530,Z530⟩,Z1274,(R u98 Z2160 98),Z3333⟩,⟨⟨Z657,Z4122,Z657,Z657⟩,Z1447,Z2331,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z925,(R Z1769 u39 39),Z2665⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z3978,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,Z1129,Z2025,Z3004⟩,⟨⟨Z558,Z4052,Z558,Z558⟩,(R u82 Z1316 82),(R u123 Z2216 123),Z3456⟩,⟨⟨Z695,Z4139,Z695,Z695⟩,Z1502,Z2362,Z3716⟩⟩,⟨⟨⟨Z172,Z3924,Z172,Z172⟩,(R u18 Z974 18),(R u34 Z1812 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z434 65),Z3998,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,Z2070,(R u123 Z3068 123)⟩,⟨⟨Z601,Z4072,Z601,Z601⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3505⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4156,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1532,Z2381,Z3760⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3943,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1037,(R u103 Z1881 103),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z491,Z4018,Z491,Z491⟩,Z1225,Z2116,Z3222⟩,⟨⟨Z632,Z4093,Z632,Z632⟩,Z1420,(R (R Z2297 u47 47) u61 61),Z3579⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),Z2488,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1720 34),(R u55 Z2607 55)⟩,⟨⟨(R u7 Z302 7),Z3964,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u18 Z1094 18),(R u98 Z1942 98),(R Z2963 u125 125)⟩,⟨⟨Z541,Z4040,Z541,Z541⟩,Z1285,Z2170,Z3385⟩,⟨⟨Z663,Z4126,Z663,Z663⟩,(R (R Z1471 u31 31) u61 61),Z2338,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3911,(R u1 Z103 1),(R u1 Z103 1)⟩,Z948,Z1781,(R u55 Z2703 55)⟩,⟨⟨(R Z405 u80 80),Z3982,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u55 (R u7 Z1139 7) 55),Z2031,Z3015⟩,⟨⟨Z562,Z4058,Z562,Z562⟩,(R u82 Z1325 82),Z2227,Z3463⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1507,Z2367,Z3724⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,(R u82 Z997 82),(R u98 Z1827 98),Z2768⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,Z2089,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z612 u80 80),Z4076,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1395,Z2258,Z3521⟩,⟨⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z4160,(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111)⟩,Z1536,(R (R Z2456 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3947,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1052,(R u103 Z1894 103),(R u55 Z2862 55)⟩,⟨⟨Z501,Z4023,Z501,Z501⟩,Z1236,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z638,Z4097,Z638,Z638⟩,Z1426,Z2307,Z3589⟩,⟨Z792,Z1643,Z2538,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z907 82),(R u98 Z1735 98),(R u123 Z2635 123)⟩,⟨⟨(R u7 Z317 7),Z3968,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1108 82),(R u98 Z1949 98),Z2971⟩,⟨⟨Z545,Z4044,Z545,Z545⟩,(R u18 Z1290 18),(R (R Z2195 u47 47) u59 59),Z3417⟩,⟨⟨Z667,Z4130,Z667,Z667⟩,Z1481,Z2345,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,Z960,(R u103 Z1791 103),Z2732⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1156,(R u103 Z2042 103),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z581,Z4062,Z581,Z581⟩,(R u82 Z1332 82),Z2231,Z3488⟩,⟨⟨Z715,Z4147,Z715,Z715⟩,Z1513,Z2371,Z3737⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3935,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1007 82),(R u98 Z1838 98),Z2788⟩,⟨⟨(R u65 Z450 65),(R Z4009 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2097,Z3113⟩,⟨⟨(R Z616 u80 80),Z4082,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1401,Z2265,Z3553⟩,⟨⟨Z780,(R Z4164 u120 120),Z780,Z780⟩,Z1541,(R Z2461 u64 64),Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3952,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1064,(R u34 Z1906 34),(R u55 Z2869 55)⟩,⟨⟨Z515,Z4027,Z515,Z515⟩,Z1248,(R u34 Z2137 34),Z3319⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,Z1433,(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z796,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3854⟩⟩⟩,⟨⟨⟨⟨Z88,Z3900,Z88,Z88⟩,(R u82 Z914 82),(R u98 Z1740 98),Z2647⟩,⟨⟨Z379,Z3974,Z379,Z379⟩,(R u82 Z1115 82),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z2991⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,(R u18 Z1303 18),Z2205,Z3437⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,(R (R Z1497 u95 95) u125 125),Z2357,Z3670⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3919,(R Z139 u71 71),(R Z139 u71 71)⟩,Z967,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z3992,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2055,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z593,Z4068,Z593,Z593⟩,(R Z1362 u31 31),Z2240,Z3495⟩,⟨⟨(R Z720 u80 80),Z4152,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1527,Z2377,Z3746⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3939,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1011 82),Z1850,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R Z483 u2 2),Z4013,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1213,Z2109,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,Z1406,Z2269,Z3572⟩,⟨Z784,Z1547,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3820⟩⟩,⟨⟨⟨Z275,Z3956,Z275,Z275⟩,Z1072,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z524,Z4031,Z524,Z524⟩,Z1262,(R u98 Z2152 98),Z3325⟩,⟨⟨Z652,Z4118,Z652,Z652⟩,Z1439,(R Z2327 u125 125),Z3616⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3873,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1694 65) 98),(R u55 Z2601 55)⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,(R u18 Z1083 18),(R u98 Z1936 98),(R u123 Z2942 123)⟩,⟨⟨Z531,Z4036,Z531,Z531⟩,Z1280,(R u98 Z2161 98),Z3337⟩,⟨⟨Z658,Z4123,Z658,Z658⟩,Z1453,Z2332,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,(R u103 Z1777 103),Z2670⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3979,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,Z1130,Z2026,Z3010⟩,⟨⟨Z559,Z4054,Z559,Z559⟩,(R u82 Z1319 82),(R Z2218 u111 111),Z3458⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,Z1503,Z2363,Z3718⟩⟩,⟨⟨⟨Z174,Z3925,Z174,Z174⟩,(R u18 Z981 18),(R u34 Z1813 34),Z2753⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,Z2076,Z3071⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,Z1381,Z2254,Z3506⟩,⟨⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z4157,(R (R (R Z772 u71 71) u80 80) u111 111),(R (R (R Z772 u71 71) u80 80) u111 111)⟩,Z1533,Z2435,Z3762⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3944,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1038,Z1886,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z492,Z4019,Z492,Z492⟩,(R Z1231 u120 120),Z2117,Z3223⟩,⟨⟨Z633,Z4094,Z633,Z633⟩,Z1421,(R (R Z2299 u47 47) u61 61),Z3582⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),Z2511,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),(R u55 Z2613 55)⟩,⟨⟨(R u7 Z305 7),Z3965,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u18 Z1095 18),(R u98 Z1943 98),Z2965⟩,⟨⟨Z542,Z4041,Z542,Z542⟩,Z1286,Z2174,Z3399⟩,⟨⟨Z664,Z4127,Z664,Z664⟩,(R (R Z1473 u31 31) u61 61),Z2339,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,Z949,Z1782,(R u55 Z2704 55)⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u55 Z1142 55),(R Z2034 u39 39),Z3016⟩,⟨⟨Z563,Z4059,Z563,Z563⟩,(R u82 Z1328 82),Z2228,Z3465⟩,⟨⟨Z706,Z4144,Z706,Z706⟩,Z1508,Z2368,Z3730⟩⟩,⟨⟨⟨Z185,Z3931,Z185,Z185⟩,(R u82 Z998 82),(R u98 Z1829 98),Z2773⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,Z2091,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z613 u80 80),Z4077,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1398,Z2259,Z3524⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z4161,(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,Z1538,(R (R Z2458 u47 47) u64 64),Z3769⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3948,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,Z1898,(R u55 Z2863 55)⟩,⟨⟨(R Z510 u66 66),Z4024,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1239,(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z639,Z4098,Z639,Z639⟩,Z1427,Z2309,Z3591⟩,⟨Z793,(R (R Z1653 u80 80) u95 95),Z2539,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u98 Z1736 98),Z2636⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z3970,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,(R u82 Z1109 82),(R u98 Z1950 98),Z2977⟩,⟨⟨Z546,Z4045,Z546,Z546⟩,(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3420⟩,⟨⟨Z668,Z4131,Z668,Z668⟩,Z1490,Z2351,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3916,(R u65 Z128 65),(R u65 Z128 65)⟩,Z961,Z1796,Z2733⟩,⟨⟨(R u1 Z415 1),Z3987,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1177 u95 95) u119 119),(R u103 Z2044 103),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z584,Z4063,Z584,Z584⟩,(R u82 Z1334 82),Z2232,Z3489⟩,⟨⟨Z716,Z4148,Z716,Z716⟩,Z1514,Z2374,Z3739⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3936 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1839 98),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z452 65),(R Z4010 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1205,Z2100,(R Z3123 u128 128)⟩,⟨⟨(R Z617 u80 80),Z4083,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1402,Z2266,Z3559⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,Z1542,Z2472,Z3813⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3953,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1065,(R u34 Z1910 34),Z2872⟩,⟨⟨Z518,Z4028,Z518,Z518⟩,Z1251,(R u98 Z2145 98),Z3321⟩,⟨⟨Z648,Z4115,Z648,Z648⟩,Z1436,(R Z2324 u111 111),Z3613⟩,⟨Z797,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1742 98),Z2652⟩,⟨⟨Z391,Z3975,Z391,Z391⟩,(R u82 Z1119 82),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z2992⟩,⟨⟨Z555,Z4049,Z555,Z555⟩,(R u18 Z1305 18),(R u123 Z2210 123),Z3439⟩,⟨⟨Z674,Z4136,Z674,Z674⟩,(R (R Z1499 u95 95) u125 125),Z2358,Z3690⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,Z970,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z3995,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2063 u120 120),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z594,Z4069,Z594,Z594⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3496⟩,⟨⟨(R Z721 u80 80),Z4153,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1528,Z2378,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3940,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1012 82),Z1852,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R Z484 u2 2),Z4014,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1214,Z2112,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z628,Z4090,Z628,Z628⟩,Z1407,Z2270,Z3574⟩,⟨Z785,Z1548,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3821⟩⟩,⟨⟨⟨Z276,(R Z3957 u120 120),Z276,Z276⟩,Z1074,(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z525,Z4032,Z525,Z525⟩,Z1267,(R u98 Z2154 98),Z3327⟩,⟨⟨Z653,Z4119,Z653,Z653⟩,Z1442,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1695 65) 98),Z2604⟩,⟨⟨(R Z296 u66 66),Z3962,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R u98 Z1937 98),Z2948⟩,⟨⟨Z532,Z4037,Z532,Z532⟩,Z1282,(R u98 Z2163 98),Z3339⟩,⟨⟨Z659,Z4124,Z659,Z659⟩,(R (R Z1469 u31 31) u61 61),Z2333,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z934,(R u103 Z1778 103),(R Z2699 u120 120)⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z3980,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,(R u7 Z1135 7),Z2028,Z3012⟩,⟨⟨Z560,Z4055,Z560,Z560⟩,(R u82 Z1322 82),Z2223,Z3460⟩,⟨⟨Z703,Z4141,Z703,Z703⟩,Z1504,Z2364,Z3719⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,(R u18 Z986 18),(R u34 Z1815 34),Z2755⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,Z2077,Z3087⟩,⟨⟨Z607,Z4074,Z607,Z607⟩,(R Z1388 u95 95),Z2255,Z3508⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z4158 u120 120),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,Z1534,Z2446,Z3763⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3945,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1046,(R u103 Z1892 103),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z497,Z4020,Z497,Z497⟩,(R Z1234 u120 120),(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z634,(R Z4095 u120 120),Z634,Z634⟩,Z1423,(R (R Z2300 u47 47) u61 61),Z3585⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),Z2525,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),(R u98 Z1730 98),(R u123 Z2628 123)⟩,⟨⟨(R u7 Z308 7),Z3966,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1103 82),(R u98 Z1944 98),Z2966⟩,⟨⟨Z543,Z4042,Z543,Z543⟩,Z1287,(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨⟨Z665,Z4128,Z665,Z665⟩,Z1478,Z2341,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,Z950,(R u103 Z1789 103),(R u55 Z2712 55)⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 (R u7 Z1145 7) 55),(R u103 Z2039 103),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z564,Z4060,Z564,Z564⟩,(R u82 Z1329 82),Z2229,Z3467⟩,⟨⟨Z707,(R Z4145 u120 120),Z707,Z707⟩,Z1509,Z2369,Z3733⟩⟩,⟨⟨⟨Z186,Z3933,Z186,Z186⟩,(R u82 Z999 82),(R u98 Z1836 98),Z2776⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,Z2094,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z614 u80 80),Z4078,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1399,Z2261,Z3525⟩,⟨⟨Z778,(R Z4162 u120 120),Z778,Z778⟩,Z1539,(R (R Z2459 u47 47) u64 64),Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3950,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1058,Z1903,(R u55 Z2865 55)⟩,⟨⟨(R Z511 u66 66),Z4025,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1242,(R u34 Z2132 34),Z3317⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,Z1428,Z2311,Z3593⟩,⟨Z794,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z910 82),(R u98 Z1737 98),(R u123 Z2640 123)⟩,⟨⟨Z353,Z3971,Z353,Z353⟩,(R u82 Z1113 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2978⟩,⟨⟨Z547,(R Z4046 u120 120),Z547,Z547⟩,(R u18 Z1299 18),(R u123 Z2199 123),Z3432⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,(R (R Z1495 u95 95) u125 125),Z2355,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3917,(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,Z1799,Z2736⟩,⟨⟨(R u1 Z417 1),Z3988,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1178 u71 71) u119 119),(R u103 Z2046 103),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z588,Z4064,Z588,Z588⟩,Z1337,Z2233,Z3491⟩,⟨⟨(R Z718 u80 80),Z4149,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1515,Z2375,Z3741⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,(R u82 Z1009 82),(R u98 Z1840 98),(R Z2802 u120 120)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1210,Z2102,Z3177⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,Z1403,Z2267,Z3560⟩,⟨⟨Z782,Z4166,Z782,Z782⟩,Z1545,(R (R Z2482 u111 111) u128 128),Z3816⟩⟩,⟨⟨⟨Z249,Z3954,Z249,Z249⟩,Z1069,(R u34 Z1911 34),Z2912⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,Z1256,(R u98 Z2148 98),Z3323⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,Z1437,(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z802,Z1659,(R u98 (R u82 Z2577 82) 98),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,Z917,(R u98 (R Z1745 u66 66) 98),Z2656⟩,⟨⟨Z395,Z3976,Z395,Z395⟩,(R u82 Z1120 82),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z2997⟩,⟨⟨Z556,Z4050,Z556,Z556⟩,(R u18 Z1306 18),Z2211,Z3445⟩,⟨⟨Z675,(R Z4137 u120 120),Z675,Z675⟩,Z1500,Z2359,Z3697⟩⟩,⟨⟨⟨Z147,Z3922,Z147,Z147⟩,(R u18 Z971 18),(R u34 Z1810 34),(R Z2749 u119 119)⟩,⟨⟨(R u1 Z424 1),Z3996,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1182,Z2064,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z599,Z4070,Z599,Z599⟩,(R (R Z1364 u31 31) u59 59),Z2247,Z3498⟩,⟨⟨(R Z723 u80 80),(R Z4154 u120 120),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1529,Z2379,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3941,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1023,(R Z1875 u39 39),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z486,Z4016,Z486,Z486⟩,Z1216,Z2114,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z630,Z4091,Z630,Z630⟩,Z1412,Z2273,Z3575⟩,⟨Z786,Z1551,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨Z287,Z3958,Z287,Z287⟩,(R u18 Z1077 18),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,Z1268,(R u98 Z2157 98),Z3328⟩,⟨⟨Z654,(R Z4120 u120 120),Z654,Z654⟩,Z1443,Z2329,Z3619⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),Z2594,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z890 18),(R u34 Z1719 34),(R u55 Z2606 55)⟩,⟨⟨(R Z298 u66 66),Z3963,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R u98 Z1938 98),(R u123 Z2953 123)⟩,⟨⟨Z539,Z4039,Z539,Z539⟩,Z1283,Z2166,Z3341⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,(R (R Z1470 u31 31) u61 61),Z2337,Z3637⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3909,(R u1 Z102 1),(R u1 Z102 1)⟩,Z940,(R u103 Z1779 103),Z2700⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z3981,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,(R u55 Z1136 55),Z2029,Z3013⟩,⟨⟨Z561,Z4056,Z561,Z561⟩,(R u82 Z1323 82),Z2224,Z3462⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,Z1506,Z2365,Z3722⟩⟩,⟨⟨⟨Z176,Z3929,Z176,Z176⟩,Z995,(R u98 Z1826 98),Z2767⟩,⟨⟨(R u65 Z441 65),Z4004,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,Z2086,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z611,(R Z4075 u120 120),Z611,Z611⟩,Z1394,Z2256,Z3510⟩,⟨⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z4159,(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,Z1535,Z2448,Z3764⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3946,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1051,(R u103 Z1893 103),(R u55 Z2860 55)⟩,⟨⟨Z498,Z4021,Z498,Z498⟩,Z1235,(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z637,(R Z4096 u120 120),Z637,Z637⟩,Z1425,(R (R Z2302 u47 47) u61 61),Z3587⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),Z2537,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),(R u98 Z1732 98),(R u123 Z2634 123)⟩,⟨⟨(R u7 Z314 7),Z3967,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1107 82),(R u98 Z1948 98),Z2968⟩,⟨⟨Z544,Z4043,Z544,Z544⟩,Z1288,(R (R Z2193 u47 47) u59 59),Z3415⟩,⟨⟨Z666,(R Z4129 u120 120),Z666,Z666⟩,Z1479,Z2343,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3914 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,Z951,(R u103 Z1790 103),(R u55 Z2713 55)⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 (R u7 Z1148 7) 55),(R u103 Z2041 103),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z565,(R Z4061 u120 120),Z565,Z565⟩,(R u82 Z1331 82),Z2230,Z3473⟩,⟨⟨Z714,(R Z4146 u120 120),Z714,Z714⟩,Z1510,Z2370,Z3735⟩⟩,⟨⟨⟨Z187,Z3934,Z187,Z187⟩,(R u82 Z1000 82),(R u98 Z1837 98),Z2787⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1200,Z2096,(R u123 Z3101 123)⟩,⟨⟨Z615,Z4081,Z615,Z615⟩,Z1400,Z2262,Z3546⟩,⟨⟨Z779,(R Z4163 u120 120),Z779,Z779⟩,Z1540,(R (R Z2460 u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3951,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1063,Z1905,(R u55 Z2866 55)⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,Z1247,(R u34 Z2135 34),Z3318⟩,⟨⟨Z646,Z4102,Z646,Z646⟩,Z1432,Z2320,Z3595⟩,⟨Z795,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3899,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z912 82),(R u98 Z1739 98),(R Z2643 u119 119)⟩,⟨⟨(R u7 Z356 7),Z3972,(R u7 Z356 7),(R u7 Z356 7)⟩,(R u82 Z1114 82),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z2990⟩,⟨⟨Z550,Z4047,Z550,Z550⟩,(R u18 Z1302 18),(R u123 Z2204 123),Z3434⟩,⟨⟨Z670,Z4134,Z670,Z670⟩,(R (R Z1496 u95 95) u125 125),Z2356,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,Z964,(R u34 Z1800 34),Z2745⟩,⟨⟨(R u1 Z420 1),Z3991,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2052,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z590,Z4066,Z590,Z590⟩,Z1341,Z2235,Z3493⟩,⟨⟨(R Z719 u80 80),Z4150,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1516,Z2376,Z3745⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3938,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1010 82),(R u98 Z1841 98),(R Z2805 u120 120)⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,Z1211,Z2103,Z3197⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,Z1404,Z2268,Z3561⟩,⟨⟨Z783,Z4167,Z783,Z783⟩,Z1546,(R (R Z2483 u80 80) u111 111),Z3817⟩⟩,⟨⟨⟨Z262,Z3955,Z262,Z262⟩,Z1070,(R u34 Z1912 34),Z2922⟩,⟨⟨Z522,(R Z4030 u120 120),Z522,Z522⟩,Z1260,(R u98 Z2151 98),Z3324⟩,⟨⟨Z651,Z4117,Z651,Z651⟩,Z1438,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,Z922,Z1746,Z2664⟩,⟨⟨Z398,(R Z3977 u120 120),Z398,Z398⟩,(R u82 Z1121 82),Z2011,Z2998⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,(R u18 Z1308 18),(R u123 Z2212 123),Z3452⟩,⟨⟨Z694,Z4138,Z694,Z694⟩,Z1501,Z2361,Z3703⟩⟩,⟨⟨⟨Z148,Z3923,Z148,Z148⟩,(R u18 Z972 18),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z426 1),Z3997,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1184,Z2067,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z600,Z4071,Z600,Z600⟩,(R (R Z1366 u31 31) u59 59),Z2250,Z3500⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,Z1530,Z2380,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3942,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1025,(R u103 Z1880 103),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z489,Z4017,Z489,Z489⟩,Z1222,Z2115,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z631,Z4092,Z631,Z631⟩,Z1413,Z2276,Z3578⟩,⟨Z787,Z1606,(R (R Z2487 u80 80) u128 128),Z3833⟩⟩,⟨⟨⟨Z288,Z3959,Z288,Z288⟩,(R u18 Z1081 18),(R u34 Z1924 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z529,Z4034,Z529,Z529⟩,Z1273,(R u98 Z2158 98),Z3331⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,Z1444,Z2330,Z3620⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1689 65) 98),Z2597,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
