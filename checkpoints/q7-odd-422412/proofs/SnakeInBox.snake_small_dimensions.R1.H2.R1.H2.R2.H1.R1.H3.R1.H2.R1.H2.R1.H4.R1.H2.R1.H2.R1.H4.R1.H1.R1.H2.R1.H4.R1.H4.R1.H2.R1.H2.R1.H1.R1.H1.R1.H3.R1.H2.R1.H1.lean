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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630559834) (lf 155655) (lf 155655)) (lf 7583703085) (lf 12617996332616565440534) (lf 3408183)) (node (lf 12013707411) (lf 12282290327) (lf 1044962122311188646) (lf 3539307)) (node (lf 120407060603019) (lf 1745097) (lf 1657395039200706664) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 1504253957890457670) (lf 14020102025498824900668) (lf 16644333688))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 63225878454323) (lf 52232909840411) (lf 3473729)) (node (lf 47830836387863) (lf 1414163272303001626) (lf 132506789404841) (lf 3539315)) (node (lf 52228882915351) (lf 118210990497927) (lf 134706483716275) (lf 100066027552796)) (node (lf 58827026571307) (lf 1646737) (lf 1056881) (lf 102266795671606))) (node (node (lf 13624254603) (lf 8929061900174174208146) (lf 68725718491165) (lf 3162451)) (node (lf 118209782210711) (lf 68723570860061) (lf 130307900334283) (lf 3539325)) (node (lf 352291) (lf 15638012041) (lf 112434676557187076642734132) (lf 100066161770526)) (node (lf 3288703019) (lf 118211795902611) (lf 3211535) (lf 12483076154))) (node (node (lf 3154370567) (lf 16443154581) (lf 827491) (lf 3514795)) (node (lf 1269787) (lf 1532063) (lf 68727060930605) (lf 9664225296)) (node (lf 30239724216359) (lf 129206509461643) (lf 70926621122649) (lf 12215148598)) (node (lf 3288719403) (lf 6241853525) (lf 3309861) (lf 119860592590926)))) (node (node (node (node (lf 1335431) (lf 133055537627226) (lf 1335431) (lf 1335431)) (lf 7583703057) (lf 118211594469526) (lf 3522871)) (node (lf 12013756563) (lf 136901614297241) (lf 66528037642343) (lf 3342701)) (node (lf 120409073901723) (lf 47834058006599) (lf 1657395039200673840) (lf 117657945423896)) (node (lf 3288670217) (lf 16174932173) (lf 139104597409980) (lf 102266258800686))) (node (node (node (lf 22541666230281) (lf 138554169589866) (lf 22541666230281) (lf 22541666230281)) (lf 63225610002451) (lf 12765570287405265141786) (lf 3178821)) (node (lf 47830836371475) (lf 12685107355) (lf 136905372803273) (lf 3252619)) (node (lf 1302683) (lf 127007486173319) (lf 134156727894194) (lf 117658213859356)) (node (lf 58827831861259) (lf 1728595) (lf 3227907) (lf 119858981978166))) (node (node (lf 909820593553113227) (lf 7852171315) (lf 6376054863) (lf 3408215)) (node (lf 7896026205551489900690) (lf 8389107741) (lf 129758144512170) (lf 3441023)) (node (lf 1400995) (lf 58829979623499) (lf 139104664576213) (lf 117658348077086)) (node (lf 7315267629) (lf 133605361377491) (lf 3490073) (lf 133053390143546))) (node (node (lf 9961593105863934033926) (lf 170427993702438) (lf 1892455) (lf 3359079)) (node (lf 50029725442067) (lf 102266796621982) (lf 132507057873101) (lf 9664503824)) (node (lf 56628540203047) (lf 1053962173263995018) (lf 1693423836756607080) (lf 13825761358)) (node (lf 11879702699) (lf 134154714497172) (lf 3162411) (lf 131955220676686)))) (node (node (node (node (lf 89070240874630) (lf 16107044965) (lf 89070240874630) (lf 89070240874630)) (lf 132503030849705) (lf 66526426882073) (lf 3473723)) (node (lf 117108525703317) (lf 1116994424628740264) (lf 66527500754985) (lf 3457393)) (node (lf 8043618172539877081226) (lf 56630151012359) (lf 1990771) (lf 128653061865496)) (node (lf 15637749927) (lf 13893181585) (lf 139104597409980) (lf 119858445107246))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 14698561690) (lf 3342661)) (node (lf 47832447049751) (lf 12550758555) (lf 1080992019110232232) (lf 3449251)) (node (lf 1302681) (lf 1035945575462789254) (lf 68727597867123) (lf 128653330300956)) (node (lf 129205167038635) (lf 63228026216531) (lf 3326211) (lf 131953610063926))) (node (node (lf 5301739531) (lf 12416622771) (lf 63229100089443) (lf 3539287)) (node (lf 48929945346057) (lf 139100906021021) (lf 1941613) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 139104933028021) (lf 128653464518686)) (node (lf 11611234445) (lf 981902380739747986) (lf 3408159) (lf 14362001475))) (node (node (lf 1812111379) (lf 12416639155) (lf 1612345848116068390) (lf 3506535)) (node (lf 50029859659795) (lf 175930450870320) (lf 130307900154029) (lf 133050571571216)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 16712106216) (lf 14631067738)) (node (lf 1450033) (lf 52232775720983) (lf 3457327) (lf 119861129461846)))) (node (node (node (node (lf 581639) (lf 128658296356966) (lf 581639) (lf 581639)) (lf 1080961228892078224) (lf 1794139) (lf 3350935)) (node (lf 17044108140563) (lf 33539064487979) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 103914386186389) (lf 98531217821732469624815622) (lf 1666395641519816754) (lf 138548666662936)) (node (lf 15637881001) (lf 1974477) (lf 8658067569) (lf 131953073193006))) (node (node (lf 2885902347) (lf 133602945163411) (lf 51133398294557) (lf 3342667)) (node (lf 118209782161559) (lf 4094124077) (lf 1630362445917470794) (lf 3219847)) (node (lf 1286289) (lf 7047159881) (lf 68727329415221) (lf 138548935098396)) (node (lf 129205167022219) (lf 102158438002440724053245970) (lf 3482023) (lf 12482797626))) (node (node (lf 5301985297) (lf 12685090997) (lf 133606435250403) (lf 3440987)) (node (lf 10268893333) (lf 1135011022429913244) (lf 68726792478797) (lf 10939924496)) (node (lf 1482921) (lf 129207314784459) (lf 1117027414004367540) (lf 138549069316126)) (node (lf 15906349229) (lf 1744981) (lf 3522847) (lf 16107044931))) (node (node (lf 3422773267) (lf 101717107859607) (lf 127008828350631) (lf 3359083)) (node (lf 50031738707987) (lf 680003) (lf 1135039063399416012) (lf 86871619387416)) (node (lf 127005875364007) (lf 15906480269) (lf 2072701) (lf 16107044899)) (node (lf 3288719377) (lf 12617996333166656897094) (lf 3277107) (lf 131955757547606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126458467762266) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695672337) (lf 118211661586583) (lf 3424567)) (node (lf 10403111059) (lf 828762948696850582) (lf 127558852591782) (lf 3178861)) (node (lf 120409073885339) (lf 1745101) (lf 13577380161132188991536) (lf 102264782405656)) (node (lf 1384489) (lf 13893198023) (lf 14020102025498824769596) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 63225475784723) (lf 12765570287955625001034) (lf 3506497)) (node (lf 30238247673863) (lf 1414163272302936090) (lf 136904835915977) (lf 3277173)) (node (lf 6375596059) (lf 127007083520135) (lf 134706483585203) (lf 102265050841116)) (node (lf 58827831877675) (lf 16174882961) (lf 3162371) (lf 12214362166))) (node (node (lf 11476885643) (lf 8929061901273685835922) (lf 6376087639) (lf 3277139)) (node (lf 118209782145159) (lf 4094074909) (lf 130307900137643) (lf 3359103)) (node (lf 417827) (lf 1663051) (lf 139104933028083) (lf 102265185058846)) (node (lf 4094009387) (lf 133605361361107) (lf 3244303) (lf 126456320278586))) (node (node (lf 5301854215) (lf 1499191) (lf 860261) (lf 3162467)) (node (lf 32437673631771) (lf 1499311) (lf 110016382146554406048989228) (lf 113259361976336)) (node (lf 56628003282983) (lf 129207314768011) (lf 66528306077785) (lf 12482723875)) (node (lf 3288719399) (lf 16443416787) (lf 3326245) (lf 13825253454)))) (node (node (node (node (lf 1204363) (lf 136354072559706) (lf 1204363) (lf 1204363)) (lf 91882494582086001678942224) (lf 14430027926) (lf 3359035)) (node (lf 14161240211) (lf 136901614280857) (lf 62129454243913) (lf 3285391)) (node (lf 120409073868947) (lf 56630151028807) (lf 16175177961) (lf 119856968712216)) (node (lf 7046832169) (lf 13893214353) (lf 16980541628) (lf 11677491246))) (node (node (node (lf 40133852274697) (lf 133057014022256) (lf 40133852274697) (lf 40133852274697)) (lf 63225878437907) (lf 120410684874907) (lf 3195205)) (node (lf 47832446984211) (lf 103916399648939) (lf 136905372803241) (lf 3375481)) (node (lf 1302679) (lf 127008023044231) (lf 134156727763122) (lf 119857237147676)) (node (lf 90067113590792198824411146) (lf 50033618231379) (lf 3260675) (lf 12214640694))) (node (node (lf 95118293049483) (lf 4094074901) (lf 6376054815) (lf 3424599)) (node (lf 7896026205551489900678) (lf 95509714816837451367415836) (lf 129758144315562) (lf 3473791)) (node (lf 1466531) (lf 58829979639883) (lf 139104664576181) (lf 119857371365406)) (node (lf 7315234829) (lf 120410953375891) (lf 3522841) (lf 136351925076026))) (node (node (lf 1187857) (lf 170427993702422) (lf 57731273482279) (lf 3408231)) (node (lf 32437539397643) (lf 21475328048) (lf 132507057873069) (lf 126453501706256)) (node (lf 56628003266567) (lf 1679437) (lf 1693423836756607064) (lf 14362001443)) (node (lf 11879702695) (lf 1761367) (lf 3309867) (lf 133054732320846)))) (node (node (node (node (lf 73735) (lf 16241279077) (lf 73735) (lf 73735)) (lf 132503030849681) (lf 66526426865689) (lf 3506491)) (node (lf 954862087250813074) (lf 1116994424628740248) (lf 57731273269289) (lf 3482023)) (node (lf 1286173) (lf 56630687883271) (lf 64329148424243) (lf 131951596797976)) (node (lf 12416589993) (lf 1974479) (lf 1056863) (lf 11677769774))) (node (node (node (lf 221195) (lf 138554706460786) (lf 221195) (lf 221195)) (lf 133603213615283) (lf 14698496154) (lf 3162439)) (node (lf 47832446984199) (lf 102816351084699) (lf 1117024664621220008) (lf 3473785)) (node (lf 1302673) (lf 1646665) (lf 66528306159701) (lf 131951865233436)) (node (lf 129204227498123) (lf 50033618214931) (lf 3350935) (lf 133053121708086))) (node (node (lf 2080514055) (lf 12685058227) (lf 106993846205060452603936802) (lf 3211609)) (node (lf 1261021641035644936) (lf 139100905971869) (lf 68727060930667) (lf 85771570872336)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 136905641074869) (lf 131951999451166)) (node (lf 15906218155) (lf 1089988771796639890) (lf 3440927) (lf 14630469699))) (node (node (lf 1812127763) (lf 101717107957927) (lf 1612345298024710182) (lf 3211625)) (node (lf 32437673615371) (lf 21475885104) (lf 139104396091597) (lf 136349106503696)) (node (lf 127005338443943) (lf 1679563) (lf 136905574121656) (lf 15435874339)) (node (lf 3288719405) (lf 52232641470535) (lf 3522863) (lf 14362124374)))) (node (node (node (node (lf 2617434119) (lf 131956831289446) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 52233044189267) (lf 3375425)) (node (lf 30238247673875) (lf 33539064487963) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 846763051944411276) (lf 118211393167559) (lf 1666395641519685682) (lf 86871887822876)) (node (lf 15637749897) (lf 1679505) (lf 1056893) (lf 133052584837166))) (node (node (lf 5033385995) (lf 133603213598867) (lf 51133398229021) (lf 3408207)) (node (lf 118208171532435) (lf 4094124061) (lf 1630362445917470762) (lf 3375485)) (node (lf 1253521) (lf 1646791) (lf 64329148440629) (lf 10603487262)) (node (lf 6862972516324592599178) (lf 102158438020455122562727954) (lf 3514795) (lf 113262180548666))) (node (node (lf 3154370571) (lf 12416622741) (lf 128658297348258) (lf 3490139)) (node (lf 12416393367) (lf 1135011022429847708) (lf 68726792478765) (lf 95667175669776)) (node (lf 1482925) (lf 120410282221707) (lf 1135041812513849524) (lf 11677319203)) (node (lf 15906218125) (lf 5973385299) (lf 3178789) (lf 16241279043))) (node (node (lf 5570256915) (lf 12282388647) (lf 127558852821190) (lf 3391851)) (node (lf 85232590957988797898440714) (lf 811075) (lf 1080994218401956012) (lf 10200834072)) (node (lf 127005338427527) (lf 1695823) (lf 68727329366109) (lf 16107462768)) (node (lf 7583703087) (lf 12617996333166656897046) (lf 3309875) (lf 133055269191766))))) (node (node (node (node (node (lf 1138823) (lf 128657491050586) (lf 1138823) (lf 1138823)) (lf 3288670225) (lf 14430126278) (lf 3473719)) (node (lf 12013723795) (lf 136901614297269) (lf 127008761233574) (lf 3244397)) (node (lf 120407194820755) (lf 14228750536) (lf 1657386792527921200) (lf 10201096216)) (node (lf 3288670247) (lf 13893189830) (lf 14020102025498287898684) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 12765570287955625000986) (lf 3522881)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 136904835915945) (lf 3309941)) (node (lf 1288081172555055126) (lf 127008023109831) (lf 133605898215603) (lf 10469531676)) (node (lf 32438747488267) (lf 1974417) (lf 3187075) (lf 113261912113206))) (node (node (lf 13624369291) (lf 1482805) (lf 6376087631) (lf 3342675)) (node (lf 6715326495144419672198) (lf 8389107765) (lf 129207851638955) (lf 3383707)) (node (lf 811043) (lf 50033081294923) (lf 136905641320661) (lf 10603749406)) (node (lf 7315234859) (lf 120410819158163) (lf 3457297) (lf 128655343566906))) (node (node (lf 5301985287) (lf 30239992635415) (lf 893029) (lf 3309923)) (node (lf 50029859676187) (lf 1499295) (lf 110016824881924623227781164) (lf 117657408552976)) (node (lf 56628540153895) (lf 981897982156300426) (lf 70926621024345) (lf 12483584058)) (node (lf 3154468903) (lf 14295916693) (lf 3162407) (lf 126457662455886)))) (node (node (node (node (lf 1335435) (lf 138553095848026) (lf 1335435) (lf 1335435)) (lf 132503030849709) (lf 118211594469526) (lf 3391803)) (node (lf 14161436819) (lf 136901614182553) (lf 62129454243881) (lf 3375473)) (node (lf 120409073868939) (lf 56630687948871) (lf 16175177905) (lf 10201374744)) (node (lf 11879653543) (lf 1695945) (lf 16980476092) (lf 113261375242286))) (node (node (node (lf 92919001325703) (lf 136355548954736) (lf 92919001325703) (lf 92919001325703)) (lf 92487031301390908245950482) (lf 14698561738) (lf 3227973)) (node (lf 30238650327047) (lf 12550824107) (lf 132506789159081) (lf 3408249)) (node (lf 10671579287) (lf 963883583378350214) (lf 133605831098546) (lf 10469810204)) (node (lf 90068884478223274941366282) (lf 63228026200147) (lf 3285391) (lf 126456051843126))) (node (node (lf 918828891648401546) (lf 7852171285) (lf 6375989279) (lf 3473751)) (node (lf 7896026205551422750854) (lf 139100906021045) (lf 1062978719843958954) (lf 3506559)) (node (lf 1859747) (lf 50033081278475) (lf 134706483601589) (lf 10604027934)) (node (lf 11879686315) (lf 133605092909203) (lf 3244315) (lf 138550948364346))) (node (node (lf 3288473609) (lf 170427993604118) (lf 1612345848116297798) (lf 3424615)) (node (lf 50031738724379) (lf 175930450870320) (lf 139104127639757) (lf 128652524994576)) (node (lf 56628540137479) (lf 6241755211) (lf 1693423836756508760) (lf 14362632278)) (node (lf 11745452199) (lf 52232775721043) (lf 3359023) (lf 136353267253326)))) (node (node (node (node (lf 188423) (lf 16643981413) (lf 188423) (lf 188423)) (lf 132503030833297) (lf 66526426767385) (lf 3522875)) (node (lf 954862087519248530) (lf 1116994424628641944) (lf 66528037642313) (lf 3539313)) (node (lf 10537361557) (lf 98530627489893313900199942) (lf 63228563054643) (lf 133051108442136)) (node (lf 11879653513) (lf 1695889) (lf 25636634718) (lf 126455514972206))) (node (node (node (lf 352267) (lf 138555109113976) (lf 352267) (lf 352267)) (lf 133602810945683) (lf 120410617757850) (lf 3211591)) (node (lf 100615582834823) (lf 1548349) (lf 1925227) (lf 3539321)) (node (lf 10537345169) (lf 5973286983) (lf 66528306159669) (lf 133051376877596)) (node (lf 129205167055019) (lf 63228026183699) (lf 3416479) (lf 136351656640566))) (node (node (lf 3154370577) (lf 12148170901) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 1261056275853262868) (lf 139100905906333) (lf 62129722712141) (lf 86871082516496)) (node (lf 1482915) (lf 120410416455883) (lf 139104664330421) (lf 133051511095326)) (node (lf 12685025453) (lf 1089990970819895442) (lf 3473695) (lf 15435874371))) (node (node (lf 3422740499) (lf 12416639143) (lf 128108608643271) (lf 3309929)) (node (lf 50029859659787) (lf 581699) (lf 139104396091565) (lf 138548129792016)) (node (lf 127005875314855) (lf 15906480331) (lf 16712106168) (lf 15704342563)) (node (lf 3288719401) (lf 52232641470487) (lf 3211569) (lf 126458199326806)))) (node (node (node (node (lf 11208302727) (lf 133056342933606) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 51133398278171) (lf 3408193)) (node (lf 17044108140551) (lf 11584825526706189451290) (lf 136905372803303) (lf 3473779)) (node (lf 1302559) (lf 127007486189767) (lf 1666395090623021106) (lf 10469269532)) (node (lf 1400875) (lf 16174915729) (lf 8658034801) (lf 136351119769646))) (node (node (lf 5033517067) (lf 6863008549520194945170) (lf 68725718605853) (lf 3457359)) (node (lf 118209782145171) (lf 8389107771) (lf 1630362445917274154) (lf 3391869)) (node (lf 86871888822416) (lf 15638012103) (lf 68727597867093) (lf 10940039198)) (node (lf 8633913990596238000266) (lf 120410953392339) (lf 3547567) (lf 117660227125306))) (node (node (lf 5301854219) (lf 16443187381) (lf 133056343859362) (lf 3539291)) (node (lf 12416393365) (lf 1532087) (lf 59930564993069) (lf 100065222246416)) (node (lf 98967590600866) (lf 129207314800843) (lf 1135043461982617780) (lf 11678277678)) (node (lf 1433647) (lf 6241820755) (lf 3195173) (lf 16912449603))) (node (node (lf 5570453523) (lf 12282388631) (lf 127558852821158) (lf 3441003)) (node (lf 120407194837147) (lf 11953940565911115726914) (lf 1135039063399170220) (lf 10939990040)) (node (lf 127005875298439) (lf 6375989323) (lf 68727329366077) (lf 16241279011)) (node (lf 62125695688721) (lf 12617969311018801217558) (lf 3391797) (lf 136353804124246))))) (node (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 7583703081) (lf 14430126230) (lf 3506487)) (node (lf 14161207443) (lf 136901614297257) (lf 1908841) (lf 3309933)) (node (lf 120407194820747) (lf 1630279) (lf 1657395039200706608) (lf 113259898847256)) (node (lf 7046766631) (lf 1695949) (lf 16980541676) (lf 100067235512366))) (node (node (node (lf 891803995751907463) (lf 136355146301546) (lf 891803995751907463) (lf 891803995751907463)) (lf 63225878470707) (lf 12765570287955624935450) (lf 3547567)) (node (lf 30238650327059) (lf 12685107379) (lf 128108608430249) (lf 3342709)) (node (lf 10671579287) (lf 118211393151111) (lf 134156727894226) (lf 113260167282716)) (node (lf 58827831894059) (lf 1080977173958426768) (lf 3195139) (lf 117659958689846))) (node (node (lf 13624500363) (lf 4094074931) (lf 6376087583) (lf 3359063)) (node (lf 7895918115861830975622) (lf 8389107757) (lf 129758144512202) (lf 3408255)) (node (lf 1368227) (lf 58829174317131) (lf 136905641320629) (lf 113260301500446)) (node (lf 4094042157) (lf 133604958691475) (lf 3424537) (lf 131953878499386))) (node (node (lf 5301985311) (lf 1396146124410372118) (lf 958565) (lf 3342691)) (node (lf 32437539397651) (lf 1433759) (lf 139104396091627) (lf 119856431841296)) (node (lf 30239724199943) (lf 1053955576194228362) (lf 13872528070710125199448) (lf 13825064995)) (node (lf 1360113478899417126) (lf 16443416725) (lf 3309863) (lf 128656685744206)))) (node (node (node (node (lf 1335443) (lf 15435874405) (lf 1335443) (lf 1335443)) (lf 97318524493969) (lf 48934106505241) (lf 3440955)) (node (lf 29139004497941) (lf 833265998702641304) (lf 66527500755017) (lf 3441009)) (node (lf 6862900449933387776138) (lf 47834057990151) (lf 132506990739632) (lf 126454038577176)) (node (lf 12416524455) (lf 16174932169) (lf 139104597409980) (lf 117659421818926))) (node (node (node (lf 900812294115631238) (lf 138554572243056) (lf 900812294115631238) (lf 900812294115631238)) (lf 92487031319405306755432466) (lf 120410617757850) (lf 3293509)) (node (lf 47830836371463) (lf 12550824091) (lf 136904835670185) (lf 3424633)) (node (lf 1302685) (lf 1035941177416278150) (lf 2007157) (lf 126454307012636)) (node (lf 129204361732267) (lf 63227623530515) (lf 3293443) (lf 128655075131446))) (node (node (lf 2080514059) (lf 11363716799950764785684) (lf 1859683) (lf 3490135)) (node (lf 1253401) (lf 139100906021037) (lf 129207784521898) (lf 3539327)) (node (lf 368681) (lf 58829174300683) (lf 139104933028053) (lf 126454441230366)) (node (lf 12684992683) (lf 133605361344659) (lf 3359007) (lf 13825065027))) (node (node (lf 1225005488064790536) (lf 1396146124410372118) (lf 1612345848116297766) (lf 3457383)) (node (lf 32437673615379) (lf 21475885116) (lf 139104127639725) (lf 131951059927056)) (node (lf 88858040197222780681601030) (lf 7315497035) (lf 136905641238713) (lf 14630469667)) (node (lf 96768768688294) (lf 52232775721031) (lf 3440943) (lf 138552290541646)))) (node (node (node (node (lf 319495) (lf 16912449637) (lf 319495) (lf 319495)) (lf 132503030800529) (lf 12691900403601361141784) (lf 3277117)) (node (lf 1237015) (lf 1531963) (lf 66528037642281) (lf 3359091)) (node (lf 12684861595) (lf 98531217785703672605851654) (lf 1666395641519816786) (lf 136349643374616)) (node (lf 15637815465) (lf 16174932113) (lf 8658067577) (lf 128654538260526))) (node (node (lf 614411) (lf 133603213631667) (lf 68725718605909) (lf 3342663)) (node (lf 118207768879239) (lf 4094124085) (lf 59930565173291) (lf 3187075)) (node (lf 1286297) (lf 7047028807) (lf 68727329415253) (lf 136349911810076)) (node (lf 129204361715851) (lf 102157552558725185994768402) (lf 3449251) (lf 138550679928886))) (node (node (lf 5301854225) (lf 16443154611) (lf 106994141370980030466244642) (lf 3391835)) (node (lf 1261056275853262856) (lf 851282596235411612) (lf 62129722712109) (lf 9663963152)) (node (lf 1417385) (lf 129206509478091) (lf 1135043461982863540) (lf 136350046027806)) (node (lf 15906250925) (lf 1089990970954113170) (lf 3490079) (lf 15704342595))) (node (node (lf 5570224147) (lf 12416639127) (lf 128108608643239) (lf 3342697)) (node (lf 50031738740763) (lf 614467) (lf 139104127393965) (lf 85772107743256)) (node (lf 127004935774343) (lf 1941709) (lf 16712007864) (lf 15704809578)) (node (lf 62125695688745) (lf 47834326425623) (lf 3162419) (lf 128657222615126)))) (node (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 63225610018867) (lf 52232909905947) (lf 3440961)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 132506789404873) (lf 3506547)) (node (lf 2080595991) (lf 127008023060679) (lf 134706483716307) (lf 95667980976156)) (node (lf 32438747504683) (lf 1974473) (lf 1056889) (lf 138550143057966))) (node (node (lf 11476770955) (lf 8929061901273753084066) (lf 68725718556701) (lf 3490127)) (node (lf 118208171532423) (lf 68723570860085) (lf 1630361895557480490) (lf 3416479)) (node (lf 319523) (lf 1908937) (lf 68727597867061) (lf 95668115193886)) (node (lf 1417261) (lf 133605092925651) (lf 3383707) (lf 119859250413626))) (node (node (lf 5301985291) (lf 16443220149) (lf 133056612294818) (lf 3318163)) (node (lf 828746454143238280) (lf 1532079) (lf 68727060930637) (lf 102264245534736)) (node (lf 1368103) (lf 120410416439435) (lf 2039929) (lf 12214255651)) (node (lf 26941189349415) (lf 7852433491) (lf 3260709) (lf 117661569302606))) (node (node (lf 10403094675) (lf 100617327796375) (lf 1044962122311188646) (lf 3457387)) (node (lf 120407060603027) (lf 1679561) (lf 1974385) (lf 95667712540696)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 14020102025498824900700) (lf 16643981347)) (node (lf 3288702993) (lf 12617996333166656798742) (lf 3359031) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a41bc3c90809 0x11b241cc20903f6 0x11ba41dc2f505f6 0xe1241ec13f028a) (w 0xc1c202483f8676 0x210e41c85089083 0x173a422c6c50cd1 0x211e30d85cf8d8a)) (q (w 0x1ac42f74849824a 0x212e362861a8bdf 0x1892426c0f70249 0x16ec31146258b7a) (w 0x1aba311c5d705e6 0x214630f884f8d62 0x1abe35786b10d1d 0x11ea429c20905e5))) (q (q (w 0x1b142f6485588b2 0x159e244856690af 0x21662df86c30b29 0x1b0a42dc6c50d55) (w 0x2114355485d8d8a 0x12242b3846d10bf 0x182e362860a90c3 0x544317865f0bc1)) (q (w 0x16e4337486385fa 0x1aaa433c47310cb 0x21a62ca885d90ba 0x17fa2f6c84b0bd9) (w 0xd74216485b90b6 0x21b6183838490d7 0xe12437c1910965 0x1b143464871864e)))) (q (q (q (w 0xe2c1c8830490e7 0xe462de85d88717 0xbca43ac16903cd 0x1b342ca487783f6) (w 0x16542de86ce90f3 0xaec39945d98bb2 0xbbc15d872a90f7 0x1cfc0da874290fb)) (q (w 0x220605b840a90ff 0x210a441c35f0709 0x8ec00848438912 0x1adc2fb48858296) (w 0x221e15e82ec8bef 0x19a2444c33b0815 0xc12334c50110e6 0x222e19d832f0712))) (q (q (w 0x1622446c2510479 0x186a447c1cf03a6 0xbbc14f88918c16 0x22563b680109127) (w 0x1b2c44bc6930c79 0x18fe330863e9133 0x18722dbc5b70c05 0xbc444dc6bd0d7e)) (q (w 0x227e221874a913b 0x184a450c6c50ca9 0x1afc30646138b76 0x196a451c5d10c1b) (w 0x1dc400846138c26 0x229645086ba8ee3 0x229e40684430ffd 0x42454c7850021))))) (q (q (q (q (w 0x1b242ca47658eca 0x22b61aa84329157 0x22be22284490fe1 0xc122f8c5b90be1) (w 0x112c3ff48b1870e 0x112c3ef48b38eb2 0x11243a448b58e8e 0x1ea245ac8b5089a)) (q (w 0x17fa45bc7a70886 0x21442b545ff8d8a 0x22ee2ff861a9173 0x1ae431548bd84da) (w 0xa82329c2fd0ca6 0x1ac432548bf8436 0x191a461c5d31183 0x231e35588c58d8a))) (q (q (w 0x42464c5b70ba5 0x16f42f947618ec2 0x232e35f86bc8be7 0x191a2ddc5bb0bad) (w 0x16b42fc45d79096 0x5722d6c5df045e 0x18a417e45f98eda 0x1db63c2815c8c8f)) (q (w 0x16ce0a885b30bc5 0x10c22f1c35f0865 0x150c2ba4785810e 0x233e1e58406919b) (w 0x14a2468c0890021 0x116426448d38a86 0x235e35f865691ab 0x167c3ab48d98c92)))) (q (q (q (w 0x23761cc830491b7 0x15dc254c54f0952 0x167c3fe48df8aea 0x1fbc1c9882e91c3) (w 0x23962a1857091c7 0x239e3fc849d0fe9 0x1e3a2f7c5ef0c05 0x1cfa301c73f0896)) (q (w 0x1d22474c78d089a 0x111c3f8489f913e 0x10b244fc89f0896 0x5e424148eb86be) (w 0xaf415d873891db 0xbc442586c291df 0x23c6164884b8b2a 0x23ce38f82c90f3d))) (q (q (w 0x23d63ab84471015 0x23de3ab844d0fd9 0x23e63ab844b0ff9 0x4247dc75d0021) (w 0x11443a847698ed2 0x1b3247fc75511fb 0x16e434846cd8cc2 0x114265845e9203)) (q (w 0x73c0ec84ca9207 0x241e1bb84fc920b 0xa8a484c6c50cf1 0xa4a485c2c1034e) (w 0xbca149c29502b2 0x1ac434d429583f2 0x19e2307c60f121b 0x21ce281867990e6)))))) (q (q (q (q (q (w 0xa42487c6c50d2d 0xbba148c15702b6 0x244e2c189119136 0x1aea44dc89b0b05) (w 0x243c34649159212 0x1a6435f8600922f 0x246e46586ac9233 0xa8248ec5690afe)) (q (w 0x168a48fc2ef1122 0xc2ed89218d6e 0x121c2b4492382a2 0x14ce299856a924b) (w 0x1a62493c5310ead 0x246413549298d7e 0xfc4135492b8a32 0x16d435586010ad6))) (q (q (w 0x164c34b86990b7e 0x9ac42d856a8b6b 0x16d428d83f507da 0x1afc33543f58b26) (w 0x249c3ac45b58d32 0x16942d180028cd7 0x169619d83308b47 0x146a34bc52f0b01)) (q (w 0x16941c246998a62 0xa8a42dc35f0b4b 0x249e17788919122 0xc12496c593057a) (w 0x16f430a438f871e 0x21c61ae88708b7b 0x1172497c16908e5 0x16e4302445d829a)))) (q (q (q (w 0x24ce1b083849263 0x24d60218045099d 0x146a49bc35d0709 0x14c41fa49399232) (w 0x24f6244856c9277 0x188249fc4e70991 0x14bc2c345b98b72 0x164c15d891e9283)) (q (w 0x16e62dc86909287 0xad42c5494585e6 0x161a4a4c52f128f 0x89c4a1494b89ce) (w 0x253e113851c929b 0xbbc4a8c8bb04d5 0x145c268894092a7 0x255e297858a92ab))) (q (q (w 0x19fa4acc10b0861 0x256e308867f8d26 0x25762c6825f0b0d 0xa82498c9310cdd) (w 0x256c151495f844e 0x1afc33d495b897a 0x25861f183d28cf7 0xad44b1c4d10b19)) (q (w 0x1a6c358867c92cb 0xa7a34dc5170972 0x134425c49678b7a 0x190635b864092d3) (w 0xbf41db896b8c52 0x25be29887ee92db 0x229e45381051151 0x214a4b8c35d0869))))) (q (q (q (q (w 0x153c2c548538b26 0x1e640fc86ee92e7 0x25de0ee81fb12eb 0x24f24bac83912e9) (w 0x134c2c2493d8b26 0x25ee243857092f3 0x102a4bec31b0815 0xf2421a497f8706)) (q (w 0x260e26985069303 0xe124c2c6b10cd9 0x2f42034987864a 0x262e04184069313) (w 0xb5a10cc15b0431 0xc9c206498d83aa 0x264619d8304931f 0x79a4c9c40b06e6))) (q (q (w 0x9742ad45ef8bde 0x15aa4cac5710aee 0x4a421949978822 0x266e1c184049333) (w 0x1a324aac9550971 0x24c4136499d8bfe 0x14bc2b8499f88e2 0x94414749a1890e)) (q (w 0x15d40cc84b09347 0x19fc25e49a58ae2 0x26a60bf847c934f 0x241a458c38d1161) (w 0x26ae26384cf03a6 0x161237ec6fd0021 0x141a4d6c5bf0d76 0x18a22dfc5bf0d1a)))) (q (q (q (w 0x18a617e80031242 0x248610e82251245 0x26be3f684451015 0x1e924d8c39f0609) (w 0x1c2a4d9c7a9088a 0x1f7a4dac707088a 0x22be45787e10886 0x1fda4dbc2b50b19)) (q (w 0x1b8a4dcc7e70892 0x1e3a4ddc6e50892 0x1fa24dec78d0892 0xa824dfc7f90892) (w 0x110c3df49c18b7a 0x110c40149c38f7a 0x110c3c849c58fea 0x110c38549c78f1e))) (q (q (w 0x10f42c249c98e12 0x201a4e5c59309a6 0x101a4e6c7f90886 0xd6421949cf8792) (w 0x274e1e1843093a3 0x27562b881990ae9 0x275e13588bb05e5 0x27663c380550db9)) (q (w 0xbba2d6c5ad02a1 0x130427d49db8c36 0x161c293837503b2 0x28409249dd8b16) (w 0x8dc29649df8896 0x278e23c845c93c3 0x15aa4f2c6bf0ba1 0x14c442ec59510ba))))))) (q (q (q (q (q (q (w 0x108c46b86c693cf 0xd3431449e98b2a 0xb244ed49eb868a 0x120a4f7c59f13db) (w 0x149a4f8c33f0676 0x7642c349f388b2 0x1141b349f58b16 0x5724fbc431085a)) (q (w 0x27542c3825903b2 0xb2417749f98aea 0x22e417749fb8b36 0x4e41d348b98b3e) (w 0x19524fec3030602 0x27fe2118655935a 0x195a500c4d30971 0xeac31449e593ca))) (q (q (w 0x12340b743ab8766 0x1652246c47308da 0x280e34986298d96 0x179c246866f8cde) (w 0x2bc00185af0cbe 0x2a41a6830d089a 0x5c24583ab0802 0x192c336847308da)) (q (w 0xc3422686c90d62 0x26c21a2c345069a 0x394213448d8732 0x16644f449b18696) (w 0x281e0718124940b 0x282618283bd06c9 0x18e2505c83905e5 0xc1a985b10c32)))) (q (q (q (w 0x283627684c686a7 0x13ac2594a0f86ae 0x28462a6854502ba 0x1c7a509c0570db5) (w 0x232413540918122 0x1e7a50bc125142b 0x13ac0ae4a1989ce 0x27544d282511437)) (q (w 0x28643cc4a1d8aea 0x11f250cc59d0b2e 0x28860ba8a1f8942 0x1c7a511c3a50db5) (w 0x160421e82b50236 0x1b343274a258afe 0x2132366c3ff0b2a 0x1b1c2ca4a278bb2))) (q (q (w 0x1af435f86c69453 0x28b62bf8a2b8b2a 0x1602318c63105f9 0x287a517c6c50d76) (w 0x287e0ae84fd02ee 0x11ec518c02508f9 0x152450f81571422 0xc0c22c85270a9a)) (q (w 0x28d62ec81249467 0x111c16e8a270f11 0x101c04b80c10e7e 0x19be337846c946f) (w 0x269251cc7990912 0x286e11989d51436 0x286c51dc88d0ae9 0x14ac20380851437))))) (q (q (q (q (w 0x19a42364a3d8a8a 0x74c267844f0cd3 0xe4c3cc84fd0912 0x13442a48405060e) (w 0x15b251fc7950606 0x1e64244846d10be 0x1224334485f8f2a 0xc1c1c987991483)) (q (w 0x28fc293844f080a 0x1d7451b8a3d0f3a 0x28de3c8879509a2 0x1e2251ec50b0ae1) (w 0xcc41c24a3f857a 0x28742954331946e 0x193a51bc75d0a8a 0x2c43664a438cc2))) (q (q (w 0x1b0c15e89ac8d9b 0x1cfc17085950f12 0x29160dc8884935b 0x26b4097843d0e3d) (w 0x15243cf86cd0e7e 0x1e34186844509a2 0xaf44e086ce948f 0x1e242ca89ad083a)) (q (w 0x1e7c32782e107f2 0x217c43c84e70cc2 0x113c10d86cd0e7e 0x1e1c52385270a56) (w 0x1e34186844509a2 0xaf4517441d8f2a 0x193e3c485950d86 0x14bc2a4879f05ba)))) (q (q (q (w 0x1e443c6844509a2 0x217e51c87948d9b 0x1b3c07b82bd1381 0x26b617285950e7e) (w 0x1e2442f84e70f3e 0x14ac227821b046e 0x111420e86cd0a4e 0x1e3c51b879d061a)) (q (w 0xcc43c6832f080a 0x19ba366c7950f22 0x12240e984cf089e 0x1524181879909fa) (w 0x1b0c36289ee945f 0x1e7c09b85950e3e 0x27be3c684450a92 0x10f4048c09107d1))) (q (q (w 0x11b42b1857f1473 0x1b1435886bb0cda 0x1e7c2ca86c30d92 0x113c520879909ce) (w 0x104437f89ef0a4e 0xc3422284d10d9a 0x10143c78a370f3a 0x1e44198878d065e)) (q (w 0x15c39f43318f2a 0x4c451bc6db0d9b 0x29263c68a418276 0xa94525c5bd0d9d) (w 0x10b41984a4d8b2a 0x2141b080108663 0x293e2028407065e 0x15fa528c2e10e7d)))))) (q (q (q (q (q (w 0x1b0c21e86c50d76 0x76c08d85950e3e 0x4427e808903b2 0x13443ae83610726) (w 0x28ac5124a538f3e 0x294c1b28041008a 0xc0c2688791138e 0x1e7c1f3852f0a5a)) (q (w 0x294e26085270a92 0x294c1b188d10861 0x13043ae852d149e 0x1abc28043318662) (w 0x1e543cc84890ace 0x295631289fa94a7 0x1b3c304c6270c11 0x29452bc59504d6))) (q (q (w 0x1014011840694b3 0x13441c98a5294b7 0x294e2a2879d0a5e 0xb9452ec3a5146d) (w 0x294c3c6830d145e 0x297e3ca85450f3a 0x8dc530c9ad0f11 0x2996295821b14c7)) (q (w 0x296c3c789c714be 0x291a52fc3310f22 0x1b0a523c79514a6 0x1e642ca89750b7e) (w 0x16fe2688393072a 0x16fc20e8a1d0f39 0x297c3c38a470a56 0x296c3c789c70eba)))) (q (q (q (w 0x28ba20ec3310f22 0x15143ce839310da 0x1e7420886ff13de 0x292437f486d8a8a) (w 0x16fc50d879d0822 0x1c3ae886d0a56 0x1e541988a5b0f1e 0x16fc4368a648b7f)) (q (w 0x296c3c789c7083a 0x10763c883310f2a 0x16fe39f82e1147d 0x1cfc36780f71381) (w 0x1e2411e82e50b2a 0x162c15a82a704a6 0x1c436c21b0eba 0x271c19885490a56))) (q (q (w 0xcc420e879f14b6 0x2c452b441d8f22 0x8f43c382e10e7e 0x271c531821b0eba) (w 0x86c52d879f0f1e 0x149c296854d0a92 0x1c3c8841d0982 0xb04150441d8662)) (q (w 0x27be216841c9383 0x1e7c4de82af0c9d 0x274c297854914b6 0x13041ae85270a5a) (w 0xcc4268841d13de 0x107615981ba8663 0x13f40ae8a210479 0x193e22c81d3148a))))) (q (q (q (q (w 0x5fa4f7c26f0f0d 0x1164508847d04fe 0x9f40af89ee9437 0x55c27e84a108fa) (w 0x1af435f86011436 0x133c0208045144a 0x25c04280110c9e 0x28cc18184d1080e)) (q (w 0xf9c2a6852f0eba 0x15243cf852d0436 0x193e19884590a4e 0x5fc1b082390021) (w 0x133c23d847d065a 0x11640ab81d31422 0x11ec1c9832c8d7b 0x1af427e815d0942))) (q (q (w 0x28cc18187910c9e 0x1524296854d0eba 0x193e19884590a4e 0x274c216804511a1) (w 0x1164519852d0c9e 0x2872198c75d0662 0x1514293852b08b2 0x1d741988a190f3a)) (q (w 0x296c19784048663 0x1af614385768c9f 0x234638f812f0e7d 0xcc44f7c3770609) (w 0x1076021841c8663 0x1bfa508c1310e7d 0xf8c4d24a1b8512 0x1a465018690943b)))) (q (q (q (w 0x2c40924a038a02 0x28be1df89ee944b 0xddc50eca1d0609 0xf8c51e4a338662) (w 0xcc451984e9060a 0x1e642448a029467 0xf0c1df89c709a2 0x28641988377060a)) (q (w 0x280e3ca8a330f3a 0x104402b8a110dfd 0x1b24358864b07f2 0xe9418686db0b2a) (w 0x271c3c783930f1a 0x13a418283c3077e 0x28cc3ce8a191406 0x280e3ca83310752))) (q (q (w 0x10a2508c48908d9 0x2bc05489eb023e 0x1ac432b864b0802 0x28ce36386c90d7e) (w 0x15da51fc2710ae9 0x291e252847d031e 0x151c18284f102b9 0x1164523857507c6)) (q (w 0x294e0dd84ce9493 0x11f252fc2710a51 0x162a531c4a502ea 0x1e1a4fcc54313f2) (w 0x10742194a1b9436 0xc141ba84f1099e 0x27ba20ec4590786 0x27fa532c33107c6)))))))) (q (q (q (q (q (q (q (w 0xd0c38f88f3087a 0x9c414784cf026e 0x291c524815b03a6 0x2341e8830309fa) (w 0x10642218a650a52 0x1e7c22c83a909a2 0x1e3c501875d13f2 0x6ea4ffc331145e)) (q (w 0x133c21980430562 0xf0c182837509e2 0xcc43ae89ff0f22 0xbf24ffca0308b2) (w 0xd84196462d8c5a 0x11ec23e80250022 0x55c0e984b3099e 0x11f4012832c9493))) (q (q (w 0x1212533c47b14cb 0x21bc2424a698652 0x28bc198486f88f6 0x14a443684fc94d7) (w 0xc0c1e383e31492 0x271c198875d13de 0x280c22c8a6b0832 0x12cc5184a4993fe)) (q (w 0x157402181590022 0x13b429484cf0866 0xf3c182841d06ea 0x21bc52487910786) (w 0x1164198875d13fe 0x12742b8441d9406 0x28c61b28a5293ff 0x14196817f0909)))) (q (q (q (w 0x57411882331462 0xe4c22c8a670942 0xf0c1df83e30a52 0x107427584e9060a) (w 0x280c22c83310eba 0xc141f18570883b 0x16643cc84e9093a 0x28643ce89f90f3e)) (q (w 0xcc43ae8a03083a 0x107647982ee8663 0xa7c15280f70b7d 0x280e2a1858693f3) (w 0x1e7a50cc8b10c9d 0x29262cc8a319406 0x1e22529c52f1349 0x99439f89f905c2))) (q (q (w 0x5b41d584010162 0x67423684730916 0xd3426384cb089e 0x19b431e83810686) (w 0x1ac434986150c96 0x1b3c36486cb0c4e 0x1e4c3ad878b0b2a 0x26f43c3830506d6)) (q (w 0x1e3c458878d061a 0xcc43cc8a491432 0xd64216436b8f2a 0xdac536c79114d7) (w 0xdae1988a31060a 0x14b41c0844f0689 0x26b4349821b0c7a 0x165439f87890d96))))) (q (q (q (q (w 0x1d6c3c582e505ba 0x26f41b582630f26 0x1e3c458878d061a 0xcc43cc8a491432) (w 0x28c41828a6d0f2a 0x18bc17e43458662 0x14b412b855c86d7 0x21a42b6462f8a4e)) (q (w 0x1e34186866e8c7b 0x21a634888428d97 0x1e742ce89ad8736 0x29b62dc82f09463) (w 0x29ac50c89c71461 0x1e641a283050f2a 0x11cc0c3849a868b 0x23741a24a1988da))) (q (q (w 0x23764b582fc868b 0x132c0dc827d1475 0x296c0428a4f0022 0x1e224b5c75d080e) (w 0x86c0ce82ad13f2 0x196e330865a93f3 0x1e7c2cd83930d95 0x15c44d284871406)) (q (w 0x10644b5878f138e 0x149c22787950662 0x1b2e1a285450a56 0x4451d810d0869) (w 0x15d40428277149e 0x28ea4b5c40714b6 0x10d41568089147e 0x29443c444358996)))) (q (q (q (w 0x15c4243866e9463 0x1e3418689bd0b36 0x25ac3c7843506ba 0x165221ac7950eba) (w 0x10d43cf466f9496 0xcc436587911406 0x1514293844f0a56 0x2c41354435868a)) (q (w 0x131c227885e8d97 0x193c18383830726 0x21a43ca496b880a 0x28ee1ca88698f32) (w 0x23cc45c4a4b8726 0x4ec527c6ff0822 0x294618189fd074e 0x1cfc09789fb0e3d))) (q (q (w 0x1b0c362861b00ae 0xe94537c6db0b2a 0x1e34539ca5114e3 0xcc44b5878f1496) (w 0x1e7c29784350f3a 0x1e424b5c3450a92 0xe0c39f842d088e 0x101c202864f0256)) (q (w 0x271c43589bc94eb 0x25ae4b58a7594ea 0x29643c382dd14c1 0x3940768a3094b3) (w 0x28e421380911463 0x195c4fc84cb0686 0x1b1c31386bf0c2a 0x29642ca86ff0d9e)))))) (q (q (q (q (q (w 0x25ac1a2852b0436 0xa82048c78f0662 0x161c3cf46578cde 0x25ac19880910cdf) (w 0xc1c1c9885e8123 0x1e7404884050c9e 0x25ac293844f086a 0x4a4157810e8123)) (q (w 0x10c40408363022a 0x2443c883e9085a 0x29d44b5852b068a 0x131c02383648123) (w 0x15242c341158992 0x217e2cb879f0d8f 0x2424b5c3a51425 0xd1421a879d10be))) (q (q (w 0xc341c040918662 0x55c2598a66868b 0xacc00881bb14b6 0x11c1b284310112) (w 0x55c25989a88567 0x221400881bb0472 0x151443782b30652 0x11c29685270606)) (q (w 0xaac0e781ba8567 0xe940948a368557 0x11c3c683650862 0x1d7418182b30726) (w 0x10d61b983048567 0x235422c84c70566 0x1012048c3310122 0x22642ca42b3864a)))) (q (q (q (w 0x226622289ac90bf 0x26a6524859d0f39 0x1b3c313861513f1 0xaac2c7879f0b2a) (w 0x149426484c7008e 0xf8c3c883310eba 0xbba155c091060a 0x11b419c8a330b7e)) (q (w 0x186c325866d07f2 0x1b0c36486c50d62 0x1d6c3c5830d0b2a 0x210a2c7c7950f26) (w 0x292c3ce4615872a 0x163c3c68393143a 0xf644e3878f0752 0x1e7c3c8844f060a))) (q (q (w 0xf8c15585290b0e 0x271c0488331060a 0x116e0a6845a8557 0x5fa120c14b0481) (w 0x53422f417f828e 0x6ee0a481ba88bf 0x6020dec1490379 0x52c1214181828e)) (q (w 0x8fe0a5823e8487 0x223211ec14b0479 0x5040d6458f8296 0x159e2ce8566835b) (w 0xc6224cc4630931 0xbdc1a8431985ea 0x126e231849a86a3 0x8ba2a0c4670a81))))) (q (q (q (q (w 0x50c116422f8286 0x5be09f816e845b 0x138a272c46509c9 0xbe41dd44e388ca) (w 0xede17c83b68777 0x6aa1dcc2f90771 0x4fc0b841ab8282 0xc5e17a831682e3)) (q (w 0x115218ac2f50629 0x5142294455828a 0x115e0a2845688a7 0x2182325c4471099) (w 0x229c459466d8b3a 0xd4e17b83528d87 0x27aa362c14d1205 0xbe41d546c985ee))) (q (q (w 0x1d762cd88f08757 0xa426c009143d 0x16c400145af8b5e 0x169e2d380028b63) (w 0xa2d4c5a90005 0x176c0a840038b56 0x176e2ee81508b57 0x5422eec5df02a1)) (q (w 0x17f412741518bc2 0xbf631582fc849f 0x93a2cac6cf0b29 0x1ac42e3424f8d7e) (w 0x171634985c48b8f 0x172a2e4c6610b91 0x1adc33145cb8c4e 0x178635b86328bbf)))) (q (q (q (w 0x17a22f2c6b70bc9 0x1ae42d345e98d6e 0x176e35c85da8b4f 0x16a217ec6b905f9) (w 0x1aa431645a98d52 0xe34580028bfb 0x16ba2eec68b0bb9 0x197c1b545af8cbe)) (q (w 0x16c630c85b086d7 0x420a3c1470021 0x534008415582aa 0x5260a48010829b) (w 0x420a5c14b0021 0x1cf4008415382a6 0x189e3bd80108c33 0x42315c7810021))) (q (q (w 0x1b64008462d8eee 0x26004815c8023 0x572006c00d02b9 0xbec22a400f801e) (w 0x114e17d845282bb 0x57222ac2fb08ad 0x1184229415d88c2 0x1156230845488a7)) (q (w 0x289222bc59b110d 0x167442146338896 0x198602186c48cbf 0xefc1e1859b0555) (w 0xc141f185870f3e 0x131a155c3310122 0x29ba331c51f06e6 0xa0c3c3468b8736))))))) (q (q (q (q (q (q (w 0x1aa61c3878c8d27 0xcc42c3879f0d16 0xcc4331468b8556 0x198e34580910556) (w 0x198c345c4450d51 0x166c3cf46638556 0x1ac61cc87988d53 0xcc433186b79352)) (q (w 0x16fa331c7910556 0xe6c15186db00ae 0xac43c48a290c1a 0x132c219819d01c2) (w 0x161c3cf859b06b2 0x131c4de878d0a3e 0x198c1e483591162 0xaac18180910662))) (q (q (w 0x5f4156858e8557 0xca443784850aea 0xd940a485290726 0xc141e183c707c6) (w 0x5f411e451f808e 0x23541b9851e8cc7 0xcc422c84c70122 0xd2c1a242ab8556)) (q (w 0x1344269866e868b 0xaac3cb84890a02 0x1e6450e879d0a3f 0x1afe30682a08d73) (w 0xd161c983450f19 0x149a362c0ed1381 0x2942367c2ab08b6 0x18a444b83451476)))) (q (q (q (w 0x1e543c8878f138e 0x15a236cc79f0b2e 0x1404347873d909e 0x1e6424484d30eef) (w 0x165c36c864f0726 0x15242a2879f0f3a 0xc143ca86cf0a5e 0x1ae2367c2ab0f2e)) (q (w 0x18a444b8901068a 0x1e3c1f182ab0f2e 0xd163ca8305077e 0x28f435cc5870d51) (w 0xd142cf879d143a 0xefc4e383e30f22 0x180a1a2c3050d9e 0xe4c1ca88690252))) (q (q (w 0x1e740a5859714b6 0x15242a2835f0f3e 0x149c044842d13ee 0xd141e189d30a5a) (w 0xd16155845b060a 0x1b3e00680090295 0x24041cc851f0f31 0xbba28fc68b0c52)) (q (w 0x147c1a246d98576 0x147e3ce87950f22 0x147c1a283991349 0x1b6c02b878c8a3f) (w 0x28bc35c477b8e7e 0x14a4181808d07a2 0x147c155845b0a4e 0x22643c6451f868a))))) (q (q (q (q (w 0x1ae61cc83870f32 0x123e247849110c5 0x1e723c0c8590c35 0xd143c887950d72) (w 0x1a4634885068d73 0x16e428348439072 0x1114421486185e2 0xe1c3cc878d09a6)) (q (w 0x150c3cf839b0732 0x1e5c3c883450d72 0x1e1a35cc51f0556 0x294434c73f05ca) (w 0x1ac2446c3fb0142 0x1ac61a2879d0b3a 0x1aa635885430d51 0x1ae2358c5af0bf5))) (q (q (w 0xa8228fc51f0d52 0xd6c21946a9857a 0x15ac46383fa8d73 0x229e07182a09133) (w 0x4a436648c78576 0x1b6c219878d11e3 0x147c1cd8373070e 0xddc35b4345868a)) (q (w 0x1ade35f85d08a3f 0x18ca35fc60904d5 0xf8c296490381ca 0x165c3ce49ad8a52) (w 0x27062a485450f3e 0x1a344f5c2090a0d 0x1e6436d84d310b2 0x3e40d549f9872a)))) (q (q (q (w 0x17ac2d1842901f3 0xd41b586470756 0xc3c18484db09b2 0x196c1c084b9097e) (w 0x18a443c88970cfe 0x113c3ad878b0f26 0x4ac06243ab8696 0x101c52d80d904fa)) (q (w 0x25a42c340d98102 0xeac314879f0cfe 0xf641f480d90f1e 0x366295834b089e) (w 0xeae3cf837b14e5 0x280402b8a230f31 0x18ec095867b0e7e 0x101420383070702))) (q (q (w 0x1e7c3ce83ab0f1e 0x36429785490a8a 0xdec4fb87910696 0x113c15583050f2e) (w 0x18ee26989ea81b3 0x2164436868d0f3e 0xe5404087990db6 0x1e5c29583e90726)) (q (w 0x3643c683050556 0x280433f862890db 0x25a61c987970f32 0x25a43cf839313b9) (w 0x21b43c8842d0686 0x3643c6844f0556 0xe4c4fc879e90db 0x3643c6886d0a92)))))) (q (q (q (q (q (w 0x36615583050f2e 0xc1c42fc85f0701 0xd2c1d5878f080a 0x14bc3c689f70f22) (w 0x149c2a485450f3a 0xaac3cb830501b2 0xeac1c989f88757 0x36429385490f3e)) (q (w 0x36615583050f2e 0x191c2f580f90b45 0xc240e2837106d6 0x108c2148035061e) (w 0x196c1c084b9097e 0x18a443c88970cfe 0xd2c3ad878b0f26 0x1a3431d879881f3))) (q (q (w 0x13ea1d5c79710b2 0x161c2c5863b83b2 0x3a407888d090db 0x199418780330b5e) (w 0x196c0ae83810852 0x18a443c80f9112e 0x1e341a5875b0f16 0xf6423487970a22)) (q (w 0xeac3cf40e98f1e 0xe4c1ca886d0db6 0xefc1f1879101d2 0xc1406c83a90786) (w 0x1e4206cc2ab068a 0x26f422283bf13ee 0x4a421840e98f1a 0xacc4e3860301f3)))) (q (q (q (w 0xf0c1df89c6861f 0xaac06c80e9061e 0x141a06cc305068a 0x16ca074c3951072) (w 0x229421343ab858e 0xb0421e80ed0b0a 0x23462a289fe914b 0xaca4b4c2bd14d9)) (q (w 0x10f44d849dd877e 0x2876480850693f3 0x23cc21e86551361 0xbca32ac5790e3e) (w 0x287e41c89b18f02 0x1cfa511c5b10ccd 0x16c432246558caa 0x3c00488fa944b))) (q (q (w 0x57c2414a2f801a 0x186c1794a33890e 0x28e64ba89b0946f 0xbb2509c39b1425) (w 0x134c3cf858d056a 0x216430d868d0a0e 0x28ee15587971072 0x1e62348c4d30d21)) (q (w 0xe6c1bb83991476 0x25d44254a3b81b2 0xaf408187889493 0x292e4fd82ef0e3e) (w 0x384528c3a90861 0x298616e878894b3 0xf24536c3730859 0x17662ec89de94df))))) (q (q (q (q (w 0x26f2345c68b0f21 0xdcc1c3842d0792 0x36606c8a3b0d16 0x1e6443684f91351) (w 0x36418289c10556 0x13e62cf879c8557 0x36418282ab11a2 0x36606c851f068a)) (q (w 0xbba155c6250839 0x23641fd43458c4a 0xec420880a1084a 0x1a2e05288988a3f) (w 0x109244cc78105dd 0x235c2c186c50a26 0x216451486bb0c1a 0x195246cc0ed0582))) (q (q (w 0x175c17946558266 0x1cfc20880a107f6 0x4dc09788390dfe 0x39428f45d78272) (w 0x4cc09d873f0dfe 0x26a631282f28a3f 0x28c421288390cba 0xec42eb871f0a3e)) (q (w 0x147e06c879b0f32 0x1cfc37f80e50bb1 0x19761d381330276 0x1e1c39f86230c65) (w 0x188e16e82e11072 0x2a4057804f06a5 0x89c43440af940e 0x22841508429015e)))) (q (q (q (w 0xbc430d85cf0c16 0x188c3c488390576 0xdec1ca86db1462 0x1c7c28f843b0cba) (w 0x12d43cc875b0bae 0x1e7406c879b0762 0xd4e26884c6815f 0x23cc28fc3e30b15)) (q (w 0x25c1778407056a 0x39442c8a350c36 0xe9c38f81330e7e 0x285a311c30513fa) (w 0xe5450f4869844e 0x2bc3c787990c46 0x133c0e984fc815f 0x21ba4e0c4c71143))) (q (q (w 0x29543604a17864a 0x1b0621e82c90b06 0x26dc3cf4a318a62 0x3a45188a4909a2) (w 0x175c38f865d072a 0x216434687990762 0x1e522ebc0d90f36 0x188c1ca865f142e)) (q (w 0x117c3cc85d70f1e 0x2bc3ce88590d1a 0x24a428b40af81b2 0x1e1c15e8a608baf) (w 0x188e298868b1172 0x19762c582b51131 0x45250bc6230f3e 0x290437f4a3189ce))))))))) (q (q (q (q (q (q (q (q (w 0x25242b54a3b8822 0x231431286ab05de 0x1e7c4468a558ca2 0x28ec52086ff0c46) (w 0x188e1c9878d0762 0x1a1a446c1310d99 0x1b32271c4e306d6 0xe4c3c684070256)) (q (w 0x188c3c783a50db6 0x1e32311c0d90f36 0x288c2294687911a 0x27ec21e889a911b) (w 0x1cfc097871f11e6 0x226e2bc853100ae 0x1e7c31183e30cb9 0xc141d286db1136))) (q (q (w 0x3643cd83930f1a 0xb7404f87868c47 0x1e7431180ae8cbb 0x188e1ae8432815f) (w 0x104437f813b1471 0x296c04188fa9137 0x10b42188045080e 0x28ee18288f3877a)) (q (w 0xfec3288a550555 0x176407084310752 0x4ec39f86ff0142 0xc141d389fd0266) (w 0xaae51d878f1136 0x1e7415583951471 0x22e2155c0af0f22 0x293a2ecc6ff0822)))) (q (q (q (w 0x15c39f812f0262 0x176244dc5790a62 0x14bc4b5873f0262 0x139c2c68587056a) (w 0x1e6c4fb889b0f3e 0x1b6c1c9878d01b2 0x1a1c36d45d9874a 0x104450b4687874a)) (q (w 0xea41f186870dfe 0x3643cd83050bb2 0x23cc3c745d98726 0x1e7418282ab0bb2) (w 0x2512057c0af0f22 0x1cfc09986151072 0x1e341c98799088e 0x4ac20542ab888a))) (q (q (w 0xaac3ca83250bb3 0x1cfc222878d138e 0x26f2155c791088e 0xc3c3ca468791e6) (w 0x214c31089010c2a 0xe4c1ca87990db6 0x19ba187c2ab0d0e 0x15ac074853109a2)) (q (w 0x187c310884f1202 0x1b6c3cc841110a6 0x4c409983930dfe 0xef43c78603137a) (w 0x1e6c155830f07c6 0x1e7418280d9015e 0x138426f8862815f 0x41c08288fa8557))))) (q (q (q (q (w 0x185615e88b8861f 0x236451a865d0f11 0x1cfc37f80e5087a 0x27f4099813b0e3e) (w 0xc1406c879b074e 0x19741d2877a8cbb 0x182c362465d8f22 0x1e1c17782270c36)) (q (w 0xb942df871f0f12 0x16fe08e812f05c2 0x1e4406c879b0cba 0x13bc12c8a2e8cbb) (w 0x27542ba85870b16 0x19743cf466f8a9e 0x197618280af0cde 0xe9c4fe84d30ca9))) (q (q (w 0x1956182878d0f32 0x1e6c32a85bf14b9 0x18ea32ac78d01b2 0x153c2c3858b147a) (w 0xc1405786550f3e 0x18ee3c8865d0f2e 0xe4c1ca8a1f0f31 0x153c436463b8c76)) (q (w 0x10c232ec79f0cab 0x21644f6468781c2 0x1dee18289fd0e3e 0x226e1a180e10865) (w 0x1dee3cf8a710ef5 0x1e3418280af0cde 0xad42c5877a91b3 0xf8c42c861b05de)))) (q (q (q (w 0x18ec3c688d913ee 0x18cc50d477b860a 0x292c30d85cf13be 0x15d407081290e7e) (w 0x19bc1f184330f3e 0x23cc3c7886b06ba 0x25ae2a7858691b3 0x3a426884d30f3e)) (q (w 0x23643cb88590d1a 0x18ec3bd83930f32 0x10b2074c0af060a 0x270231dc3a90686) (w 0x16e4284477b86ba 0x1e424e0c2f311b3 0x1e344de844511e6 0x16fc3cf49ed860a))) (q (q (w 0x22744e545bf8cde 0x16fc3cb865d0592 0x1cfc41c812f0e3e 0x1e641ca8791088e) (w 0x236417845bf8726 0x19be4a888528cbb 0x1e1c05288d9844e 0xb8417286ff0f12)) (q (w 0x23cc3c786030262 0xe4c3cc80d90f36 0xc144f683950db6 0x2bc07489ed0b7e) (w 0x2be06c879b060a 0x3a6072843d0849 0x15622dfc25f0b19 0x4e450548f384be)))))) (q (q (q (q (q (w 0x161c479858c9397 0x27a61a589e891e7 0x1a2218cc0190631 0x21c1ea49ed8b66) (w 0xc7c1eac40b080a 0xc7c24f847a942f 0x285e1808a169437 0x102a50fc31f08f5)) (q (w 0xcfc2874a39863e 0x29061df84069477 0x18ba18cc3190701 0x11642634a4b88b2) (w 0x15241df8526949f 0x139c27989f694ab 0xdc00a85b094bb 0xd8c21940378702))) (q (q (w 0xeda538c10114c3 0x1f628c851700fa 0x29ce2748359098d 0x12e253ac3070815) (w 0x16c253bc37106da 0xc04048405180a2 0x237403e40919496 0x10cc02184ce91bb)) (q (w 0x11f253dc36314f3 0x163253ec485067a 0xcac2054a7f8552 0x2a0e19083049503) (w 0xf4a542c33b0809 0x29ac543c4330116 0x1232544c30306b2 0x2a3606c8a8b8602)))) (q (q (q (w 0x10c429580e1117d 0x2a3e15e884a917f 0x2a461b2800b07a1 0x2a4e1cf8399015d) (w 0x140220ec9cb0839 0x10743cc49cb89be 0x10762ca86251526 0x2a56180833b07a9)) (q (w 0x10ca54bc3a90a35 0xc0c4794a998686 0xddc4794a9b86ee 0x2a7e181841d153b) (w 0x2ba550c4f311e5 0x25142834a9f953e 0x2a4c3cc83a11072 0xc0420e88f309a2))) (q (q (w 0xd9c2194a9f953e 0x27dc1e9800b0116 0xf4e104850886cf 0x21744a4c94905dd) (w 0x2a365468a9e90bb 0x13442c682b51491 0x36420e83a11086 0x10765468799153e)) (q (w 0x2a02524c4a31329 0x2fc2054a8d817e 0x282447d8321153f 0x10cc4e883cb06c6) (w 0x940bf48fb8862 0xea41a189549413 0x11ea4aac4310866 0x9d4504c47d1412))))) (q (q (q (q (w 0x9d623e8a470aee 0x11ea551c4e9098d 0x128c50f4aa58946 0x2a9e0618a80943f) (w 0x2aa61d486870c65 0x1632543ca870859 0xc12482c4ef120a 0xaf41774aab89da)) (q (w 0x2abe07f8430955b 0x5fa558c3e313ed 0x1204010818f04f2 0xa142b942798816) (w 0x16bc2f344818aa2 0xd64506416f82de 0x13bc167858c941b 0x1544166858a9567))) (q (q (w 0x2ad61a18a86859b 0x4cc38f88390eb9 0xcfc4ca475d825e 0x284c0574ab78602) (w 0x1e643ae873f156e 0x1d7620e879f1526 0x2bc1c083011569 0x284e3c78a89061a)) (q (w 0x17a62d585e90355 0x2a040e7845d0999 0x424187812705ae 0x1b3408b83591512) (w 0x161c2c686db0aa2 0x1074276839b13a2 0xa3a187c7910eba 0x15dc1728131031e)))) (q (q (q (w 0x15c2a889f10e7e 0x134450985870f2a 0x1e6443c88430c7e 0xe8436d833f1526) (w 0x10743ae830f015e 0x49c47d475d8f22 0x1b6c3ae88890d9a 0xdec18780af0742)) (q (w 0x23c4219430f8f22 0x1e441cd83730db6 0x22ac48685168d9b 0x9e43ca84510ebb) (w 0xd9c2b885770a5e 0xc0419f833b0752 0x117c36680af13ee 0x1e6c1bd830f0f2e))) (q (q (w 0x163213cc791083a 0x291a187c4ef05aa 0x154428b8a2f089e 0x153c2b846cd8a5e) (w 0x143c0c985769087 0x23ee27388f18956 0x284e1808303015d 0xc242008075006d)) (q (w 0xde332866706d6 0x6c132834d02dd 0x11c41c08075030a 0xdc229830d0802) (w 0x14042bd85170a36 0x1e2c3c984370a12 0xde4e583b10eb6 0x168c18480150801))))))) (q (q (q (q (q (q (w 0x81c10085ab0556 0x14e403c85090a02 0x113c28b851d0a6e 0x1d6c3c58793098e) (w 0x108c1a184250076 0x292405783770762 0x261448680370cb6 0x21e431f8a431156)) (q (w 0x265424388590d1a 0x1e7c54987991426 0x1e6c13c84b5083a 0x11741a9850082df) (w 0xdc211834302de 0x290c32d8985121a 0x21e4455868d0c7e 0x26543cc848710b2))) (q (q (w 0x284c20e84b51526 0x9e43cd83b10f3e 0x5be4b48508806f 0xddc1b98475098d) (w 0x10641ea833d015e 0x1e3c509899504f2 0x156a184c41d006e 0xd364d284b102b2)) (q (w 0xf5419e8a930612 0x106401b878f132a 0xde509841d04f2 0x145c0e7844f0991) (w 0x16342c3852f0d9a 0x452184c0af09da 0x1b3428b84ef089e 0xbfc25185710a5e)))) (q (q (q (w 0xdec455890d0612 0xec401b841d0832 0x1e1a184c2790f36 0xa141a9c6ff014a) (w 0x10de2a885750516 0x13bc05784af145d 0x99434944af89da 0x14bc2b7851b0436)) (q (w 0x12bc2c3815f012e 0x121c23883b1086e 0xa1c1468352895f 0x3b41a18428850f) (w 0x73c38f8789099a 0x13bc2c6830f1566 0x10dc2bb8287145e 0x243420084af0762))) (q (q (w 0x22ac521865b130a 0x1e5422e830d10f2 0x1e6c13c83b10612 0xf4a143c037083a) (w 0xe6c36d88590d1a 0xbba184c0af0f32 0x2bc276858d056a 0x106442c861b152a)) (q (w 0xdc143878f04f2 0xc341ea878e806f 0x128c1844287860e 0x9d420e8487093a) (w 0xc2620e803708be 0xc243ca828710bd 0xdc3cb834b1426 0x282201bc2790832))))) (q (q (q (q (w 0xf3c2964279948e 0x9d622c8274850f 0x22413882af0479 0x492138c52b04a2) (w 0xdd42164309813e 0x107627a858886a7 0x282a21bc61b13f5 0x36442c861b0742)) (q (w 0xde5498799006e 0x12be3bd8303150d 0x2a1a266c32508f5 0x74c0dd453786aa) (w 0x82c2ed85f48adf 0xc042a789a48417 0x147412485408bb7 0x8142d945f58a2e))) (q (q (w 0x1b361f1886a8d27 0x14da32ac6550609 0x25ac18245378606 0x12be1ae84ae8db7) (w 0x1d6e18284ed11e5 0x1e1e180831b07a9 0x160a3c4c3571545 0x81c2d947938a62)) (q (w 0x59423747958402 0x144c13547978922 0x25a61e3830490bf 0x149a4b5c3cd1311) (w 0x272e1df89898a8a 0x101a1c7c389071d 0x2c43254a0b879a 0x2926129823c945f)))) (q (q (q (w 0x14a2549c52f0a55 0xca41c24aa38436 0x2ad61e284309567 0x29a255cc1a9097d) (w 0xf3c5574a6982fa 0x2aee1948482955f 0xc944994abd82fa 0x102c04382b29267)) (q (w 0x6342414abf864a 0x2a861818aa0831b 0xa8a552c31d1549 0xec41fd4ac18576) (w 0x2b1629888b89587 0xdc3c68a131161 0x2b1e2a88574806f 0x1e7e3cf859b006d))) (q (q (w 0x1e6601b85a10f31 0x161a564c54b0b15 0x15c4246854f0a16 0x13e4565c48d0a9e) (w 0xde01b879f0f32 0xa8a27cc5d70c91 0x14f415545d78b7a 0x3b421246498a7e)) (q (w 0x1e6622c886e884b 0x1e7e0108087028d 0x102a566c35d1565 0x11642674acf864e) (w 0x125424b82aa95a3 0x110426f85848557 0x16e62dc89828b0b 0x16aa569c2c505dd)))))) (q (q (q (q (q (w 0x221a56ac1f303ea 0x16ba448c2bd1122 0x54256bc0f101ea 0x1b7256cc1f303ea) (w 0x343b04adb80ae 0x7ac2414add801e 0x1a4e0ff869295bf 0x1e9256ec00915b9)) (q (w 0x14444f14ae180ae 0x10cc045842c93c7 0x2b960b9847c95c7 0xda2573c2bd1589) (w 0x75c2c64ae986e6 0x11644504aeb83aa 0x151c29448a1949e 0x25c35f4aed8466))) (q (q (w 0x2bbe0f881ee8d7f 0xb0438d4af182be 0x19ec494895495e7 0x2bd6113851892ab) (w 0x14021a6c34d1329 0x16d428b4917922e 0x145c48c826c8b6b 0x7ba48cc5710a5e)) (q (w 0xb5c0ab81d50302 0x10143cf840a83ab 0x9b44988472932b 0x11bc0ef84ba9263) (w 0x2404432867f0a06 0x164c4a941df8b26 0xbca57cc2bb15ef 0x2140a54afb917a)))) (q (q (q (w 0x2bfe12b823c95fb 0xe12580c52d0a4e 0x22f41774ae995d2 0x2c0e2c982bb117b) (w 0x14b2582c3c90a59 0x2c1e1e4852704ae 0xf24583823d0a59 0x275e2c989d6960f)) (q (w 0x16e610485b9110d 0x5fa45ec5931179 0x2c2623d84850322 0x1d41138a2308a9) (w 0x11cc0d381a5002a 0x21140f3826d04d2 0xbcc30d88570bfe 0x288e0fc81690b26))) (q (q (w 0x131a585c22715ed 0x12122b7c4cf0ade 0xc7c1824b0d864a 0x2c461928b08961f) (w 0x5ae0b581631245 0x146a589c4510a2d 0x89c28d4b158c1e 0x2c66494851a962f)) (q (w 0x102a58dc22704d1 0x17b40f34b1d864a 0xbec23089228bdb 0x2c8619e840a963f) (w 0x2c8e30d85ff04d1 0x15d44ea8259051d 0x74c0ed8048964b 0x221e0fc88868093))))) (q (q (q (q (w 0x160249dc2271275 0x274c182491b9236 0x2ca624e847c964f 0xafe10e82bf053d) (w 0x2cae2c980a515f5 0x4c437389c903f2 0x2cb6221889f0266 0xea4289852b1011)) (q (w 0x121c241830707fa 0x10442b5856d0a5e 0xff610d84430b26 0x121c24e85091399) (w 0x110c1fe880b0aee 0x186c46280a513ae 0x1884480861f109e 0x164c09889c905e6))) (q (q (w 0x4cc37381f9113e 0x2cb40af8169138a 0x1ea21fec443113e 0x110c44f83fd05ca) (w 0x2024298880c87fb 0x27161138af88a27 0x270c2a280a51012 0xb941708571116e)) (q (w 0x2724221812f0e56 0x1424243889f0262 0x18844808393139a 0x4cc37381f905e6) (w 0x110c4588593113e 0xb9414948b7915e 0x227c1fe8131116e 0x141b085a48527)))) (q (q (q (w 0xbcc428893c87fb 0x271a45bc5930822 0xa4e44f829305ce 0x1b3c27782cf0b11) (w 0x15d44ea858f04a2 0x150c2948527011a 0x13241ba84ce927b 0x16403386d486eb)) (q (w 0x271e02a86e29387 0xda4e1c9c30e8e 0x2c41fd49c991d2 0x1d1c0718726939b) (w 0x38c3994b2d8f76 0x1322597c7c70ea6 0x18cc3a94b3189d6 0x9a2473c7b111ce))) (q (q (w 0x239e3d888e71192 0x140431985990eb1 0x181430389010b76 0x10f45024b3384d2) (w 0x28163d487b70e42 0x17fc3ff84370e51 0x227c50282691666 0xca4242815f11ce)) (q (w 0x121c10d83610296 0x2c2221bc4690686 0x239e1b28005065a 0x181448081fb0a09) (w 0x1cca282ca0504d2 0x1414403875301ca 0xd0c243821b086e 0xca4242815f113e)))))))) (q (q (q (q (q (q (q (w 0x46c47383610296 0xb8416f82af0662 0xc144e583c307ca 0x2cc41d4893d134a) (w 0x76426884cf06ea 0x163c0d884c903b6 0x27542ba82510d9e 0x14a4293808d0ae2)) (q (w 0xcc62d0882e84a3 0x9462b8833f04a1 0x165221bc9c31391 0x17aa282c2bd12ce) (w 0x1d920d5c1ab0b5e 0x163e007800d0012 0x3c004800d0c31 0x10f444e89788ecb))) (q (q (w 0x246c2b4489d8592 0x259e53e832c9237 0x155a4bcc4590909 0x139c28745578b1a) (w 0x28161a583809393 0x1faa1e0c3c10609 0x14c4412496f92de 0x1bd429886f09667)) (q (w 0x2cde22887ac966b 0x2ce62038a5b0189 0xc12591cb2305d9 0x1d9259dc39b0742) (w 0x6bc5984b3d83a6 0x2d062448502967f 0xcec23d4b4383f6 0x1172256c4ad168b)))) (q (q (q (w 0x16fc4a54b478a42 0x127428745bf89ce 0x2d2e022810e9693 0x27545a6c54f0919) (w 0x2d462a789d4969f 0x2d4e2a882590b15 0x15d25aac4e70b11 0x1d945a9c55116a6)) (q (w 0x15442c34b4f969e 0x109e1a5842696af 0x11b25acc3a30609 0x28fc29445b58b6a) (w 0x9425adc4c104a2 0xa8a52fc45914be 0x2d760d3860b0066 0x26925afc1a70975))) (q (q (w 0x1d0a5b0c52908b2 0x1cfc0fd82dd02de 0x121c3a985a105c6 0x2d865b085430eb2) (w 0x5cc11e800b0add 0x29143b28b6382ea 0x1164293852d0a8e 0x2d9e523876496cb)) (q (w 0x293a5b4c4590a8e 0x2db61b08b6b86ee 0x24f41188a630ec9 0x18641b08b6d1142) (w 0x2da429489ff011a 0x25a25b4c32908b2 0x6cc527861906ae 0xc741948b6903a6))))) (q (q (q (q (w 0xc141e3861892d3 0x25a4267837506c2 0x25a618e832908b2 0x1d945b4c4a508f9) (w 0xd5c52784f116ca 0x15142a3830506ea 0xca422c89690a4e 0xd5c5b544f1863a)) (q (w 0x25a61c988a086af 0x2dae38d82b50235 0x293430680ed053e 0x139c3a9859d1452) (w 0x10c01f874312d2 0x293c267819d148a 0x1d2c44f861906c2 0x86c1e183e5078e))) (q (q (w 0x11f201fc459135a 0x29143b284a116c6 0x293c26788a103a6 0x46c38d496988b2) (w 0x13f445281db03b2 0x25a25b1c75909a2 0x149c2a685490706 0xd5c18289ad007e)) (q (w 0xca418e84f10eae 0xcb201fc459064a 0x5cc53e8357880e 0xfc22c87650376) (w 0xcf41ab44f1808e 0x13c40ab81af1412 0x23411a8239010a 0x13c601f8459000e)))) (q (q (q (w 0x2db60ab82e30375 0xfc023837306c9 0x2bce08d8af296df 0x293430680e1053e) (w 0x1d940e881cf1452 0x8f43ac859716da 0x149c2a683e70a92 0x2dbc1ac83050786)) (q (w 0x18641958323116a 0xfc22c874309e2 0x86c023819d0eae 0x1c1e841d1855a) (w 0xf3430c44f1865a 0xd642784b6d8656 0xf3c30c4b6f860a 0x2dbc17f8323022a))) (q (q (w 0x74429689ad16da 0xfc22c84c3008e 0xf3c1b1861883a3 0xd5a548ca9116e3) (w 0x12ca1abc007010a 0x213453381571662 0x15241ab86190656 0xd8c1e185270a9a)) (q (w 0xc144d684c9007e 0x11640e883750676 0x160421e8b6a86af 0x165c42c86bb0afe) (w 0x149c3ac852f07ce 0x11419683bf14aa 0xd9422280050082 0xcec18283570e96)))))) (q (q (q (q (q (w 0x744264837509a2 0x1d5c01f874708b2 0x149c2a6896883a3 0xc0c4d683bf14aa) (w 0xcb44f7835788b2 0x744527803f000a 0xd5c555862e8aff 0x293c22c832b16da)) (q (w 0x13b4317435783a2 0x13c622c830509e2 0xc0c527850b1141 0x1934480850092d3) (w 0x37c37c841107f2 0x16740cc83a907ca 0x15243a984b30a4e 0x8c278896909ce))) (q (q (w 0x299c1968487003e 0x11142bf83570e92 0x1d1c18384590e96 0x293c2688757007e) (w 0x1524426401f83a2 0xc0c1e185270a9a 0x74c01f832d13de 0x11640e884cf149e)) (q (w 0x10c1ab4199803e 0x133c00f81991302 0x7e19d845903a2 0x2d9a0ccc4110d15) (w 0x2a4452784cf03a6 0xfc22c82ff0646 0x74600f85470a8a 0xdd452784a51679)))) (q (q (q (w 0x7441828b6f14ce 0x151401f845916da 0x2d920e8c01f0a8e 0x1d94252847d004a) (w 0x7c22c8a4f03a6 0x9411c861886af 0xd5a278c47d1412 0x1514182837506e6)) (q (w 0xd5e22c801f0a8e 0x76435d8af30b01 0x166442c84d103b6 0x2cfc0d787530992) (w 0x2d9c22c815709e2 0x221404480810e86 0xc7c19188b50c32 0x74429683570946))) (q (q (w 0xfc22c852f0a8e 0x9420e8c759003e 0x11641abc5290462 0x23451f823c89e3) (w 0x15fe22c85270a52 0x13c42bf823704a1 0x7c22c81d10a52 0x13bc44788d483a3)) (q (w 0x14a41188a630eca 0x13c622c8543127a 0x6cc2648b5b099d 0x116400f84f103a2) (w 0x29f413985768aff 0x15fc2a283050946 0x298c3b281b306ea 0x7c27881d10462))))) (q (q (q (q (w 0xb7c13c427388b2 0x29141ba83050946 0x11642a28547047a 0x13c40e8800b000a) (w 0x9cc1288273003e 0x2a42139c01f08b2 0x133c1ba8305063e 0x13c40e88005007e)) (q (w 0x9cc4d6852d003e 0x6cc5b3403f88b2 0x9cc2948547007e 0x116400f84f103a2) (w 0x13a424f8304803f 0x12cc17f88a0807f 0x151c0e8c54b007e 0x1d941188529135a))) (q (q (w 0x6dc0d98a4f1612 0x12140c88005008e 0x9ce00f885508b2 0x6ec046817b0c31) (w 0x151c57685270a52 0x18640bd81ba8aff 0x149c294808d0466 0x1a2c2a681d08d17)) (q (w 0x74c26187650afe 0x215422c84850322 0x6ea0e8c273003e 0x79a426c17905ba) (w 0x1d411785f715aa 0x17cc304826d04d2 0x1d3439d85690d6a 0x144439f81bb052e)))) (q (q (q (w 0x6740af8855090e 0x1d642cb852f048a 0x152c42687410eae 0x9cc0ad857f0d16) (w 0xa5e22c801f090a 0x10a407681370e35 0x221439e8658910b 0x1d2444f81990df2)) (q (w 0x18645b883cd0e96 0xa5c0ee817b10fe 0xea42cb884d0e82 0x15342a5862f0eb2) (w 0x15fc34587570a5e 0x121c22c848502b6 0xd0c139801f10aa 0x2c2214bc1d1149e))) (q (q (w 0x1c251849d16c2 0xf8c29183d10aba 0x64414b8765035e 0x116400f848510aa) (w 0x196633186188aff 0x26542bf4663811a 0x1574251830506b2 0x9cc3318529135a)) (q (w 0x15e40d881d1149e 0x12140c882970eca 0x15fe00f885508b2 0x196400382391611) (w 0x7442c64659890a 0x14b42bf8759039e 0x6c413981af0cb2 0x12140c882970eca))))))) (q (q (q (q (q (q (w 0x6c600f885508b2 0x139c0e8c33f0965 0x2154242819109e2 0x11640d884c9003e) (w 0x5e416f823c84e7 0x6440e8429782b6 0x116400f8855090a 0xc142a2825089e3)) (q (w 0xdd400f88550946 0x2d8a2bfc4590362 0x8dc3a18659008a 0xf94149874b0afe) (w 0x149c14b87490786 0xc142a289ad1396 0x16640ad84f10946 0x121442a875309fa))) (q (q (w 0xd0c1ba84c9003e 0x1d6422c81b1099e 0xe4c473423784e6 0x104022811a852f) (w 0x1c6c14b817b0c32 0xf0c3a5889f114a 0x9542938743077e 0x165c118823304a6)) (q (w 0x1d5c3b289ad0a9a 0x127424f8b31007e 0x6441398759046e 0xdd400f8855090a) (w 0x132426884cf0686 0x26b2020c4590362 0x2cc401f8765046a 0x7c42a84850322)))) (q (q (q (w 0x10422c81b10992 0xc042a28798807f 0x18bc25183048463 0x149c3b284ef0462) (w 0x12140c8808d046a 0xdd4264801f10aa 0xfc02084590362 0x1d94277855c8083)) (q (w 0x56c2a584fc8463 0x26b418284a30462 0xdd401f80410a52 0x12140c881b10992) (w 0x7e22c801f10aa 0x218a01fc2810815 0xb6a014c02b0052 0x18a2015c2d902b6))) (q (q (w 0x1c0a020c45110ce 0x1c020d8c7cb0822 0x902118c7b50822 0x8ce12b8523011a) (w 0x8d61808303074d 0x8de202833d0c9d 0x270a12ac3790099 0x2bfa139c393074a)) (q (w 0x101c293808504fa 0x1d5214bc9ad077e 0xb943a142d9803e 0x13b42c642db85ba) (w 0xde657086dc867b 0xddc2c585550609 0x2762278c15b120e 0xfac149454d872a))))) (q (q (q (q (w 0x15562cc89828527 0x1e4a2bfc00f0d9d 0x112c4e6462f8b2e 0x110e2218ac28cb3) (w 0x27e2074c44701d1 0x165c5694663888a 0x1b3e0a28b1e8d17 0x16e239ec59d1685)) (q (w 0x5040d545b98b42 0x1e4e2cb89e68357 0x5ba426c59b1225 0x118c155416f8b32) (w 0x192623286488557 0x5aa2c2c5990b09 0x118c247416b827e 0x219e2d0889c891f))) (q (q (w 0x32606480070195 0x221a065c59b1121 0x168443b487f8b36 0x221622289e890ef) (w 0x1412443c59b151d 0x82443345058b36 0x16a42e1806890cf 0x26b42ae85288b87)) (q (w 0x14003810e911f 0x2276164884c9123 0x116453248a58f9a 0x114423748e790aa) (w 0x135c26a88629227 0x2606333845492d3 0x260e23e8a7d0965 0x272e41084891069)))) (q (q (q (w 0x132426380470375 0x27361ae883e8377 0x2766264837509f9 0x279e40e84891061) (w 0x18aa4f4c2d70b15 0x18ae004800d001e 0x1ffa4b3c9670909 0x12fa4fcc7fb0a62)) (q (w 0xf8c2034a3f8696 0x298e04180c4948b 0x155e27a85570839 0x24006800f0299) (w 0x2a3e007814694cb 0x20aa2adc3e30ab5 0x17a2548c82f0a62 0x177430b4aab8386))) (q (q (w 0x8c611887a68c2f 0x296a561c4890ad1 0x24042aa4ad38792 0x2bb619f857695c3) (w 0x1322579c9290a31 0x1b5257fc9d903ae 0x5d44b34b1f83fa 0x165c515862e82eb)) (q (w 0x1d5400f87509457 0x2d0e113826a967b 0xcb44b384ad02fd 0x164c57d417f9612) (w 0xb24104865c895b 0x2c54152465d8b26 0x10cc21680e10752 0x3c0048148962b)))))) (q (q (q (q (w 0x34004876896b7 0x5a43d24b61801e 0x13cc2c64b638fca 0x2d9e071872a96cb) (w 0x256a2b9c5430ae5 0x3dc5b3495b834e 0x2dae11387c496cf 0x2db6058809f0e11)) (q (w 0x1eba4cfc169133d 0x1c6a5b7c7a1034e 0x1d1a5b8c0ed01ee 0x1c8a5b9c445088e) (w 0x2843de4b7581ca 0x1e9a5bbc7030e86 0x2de65b687010142 0x10c25bdc33b106d))) (q (q (w 0x16643144b7d8792 0x2e06058826c96ff 0x1cf25c1c0e30611 0xbb24a2c1fb128a) (w 0x7ec1784b858bda 0x2e26112826e970f 0xa7c15080390359 0x15a419c84988073)) (q (w 0xec458b4b8b8ad6 0x22d40718656962f 0x167c4164b8d8e92 0x134c5af4b8f8b42) (w 0xa2c1468b609723 0x1e9c5bc88689727 0x1b9402a874890d3 0xeaa5cbc78f172b)))) (q (q (q (w 0x214417643ab858a 0x2e6600d817090a3 0x2bd25cdca7d0609 0x25b25cec7fb13f2) (w 0x140220dc41b07ba 0x15a42b683350c92 0x2404432884f1422 0x12241038b7f1156)) (q (w 0x192633f84ba8adb 0x223a4b6c35d15c5 0x243c46e4b7f82b6 0xa8c44d84be91bb) (w 0x168a44dc60b1212 0xf0c4584b9f81e6 0x2e8e45a889f1743 0x1f7a5b4c17316d1))) (q (w 0x1fc25d2c6e500ae 0xa8c07080f70866 0x13145d185950b7a 0xaf42cd85290a56) (w 0x2e9e3fb819d0e92 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,1094503917570736158),(20,16617053857904990317674203731435069449),(21,138551150198940),(27,11677712430),(28,777516413555760094553181634604),(31,118210789040295),(32,38689869460746878073749542),(36,1067464173972308107),(40,123615579938415747535085574),(62,916177787583101432530488442964),(72,623996742166823858300951838766),(87,918844286824349742),(100,963870386419859607),(101,562982392235900954),(108,133604085973038),(116,12765709898993713274909),(124,14698561695),(138,8707921672962785788108),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(168,14905419600110310195234),(169,95117554827398),(170,99515601338502),(174,194621209362531),(181,2089335797133173826439968242941962),(183,563012082808086576),(184,10847144907794660253702),(186,69823804974949733793865862),(191,596756922740528242235104673926),(192,1035927981128999046),(198,1044962120431968425),(204,316949224343168704206558650393),(213,163425616307353245215308726278),(214,10994736874783114616842),(216,9150422813659485626426),(221,8707921672960638042284),(222,1053944578930204810),(232,136355549880488),(234,4665422206396500108919018169270406),(239,8620303888645783627377463232553007),(261,2271877479334687806636249575604240),(268,1080963428250878096),(278,11289920813158069854226),(279,11289920815357093109778),(280,9150548930945954291766),(281,134704335896755),(282,131955691208848),(283,1049465171444646094),(286,837769598330101906),(287,1089973376620331187),(288,1089973376486105234),(289,1089973376620322962),(295,15385107008019447037972),(296,9187577560622870315190),(298,1067447679351627914),(312,1099011913835552923),(313,16174530607),(314,9187573052624995147950),(316,9187523510829667762350),(323,1094498968963268755),(328,136351858475181),(329,14630510679),(330,175930450763793),(331,1094498968695120058),(341,2535600816102142132265419658395682),(345,127008023134415),(351,11585118260682304167978),(358,139104932552885),(364,1058472916629209118),(365,12281397278),(382,14499591248083033849922),(388,10551960978765486702617),(391,139103992914077),(394,12027664488512367419398),(395,12027736546106405347334),(396,827042477460491792596377092168),(408,138554572284028),(414,139103993176252),(418,29059186748),(422,76171514204273412018962632),(424,12175256455500821782538),(425,130306826453197),(427,9187577560622870315189),(435,73148646149317541506957516),(437,14942313105852063088706),(442,129207784546474),(444,927841588460568607),(453,14228775057),(455,16174973135),(456,3547423),(469,15089999657227509891106),(475,12470404365078758055954),(476,12470512451469814947858),(477,12470512453668838203410),(480,968389932053233811),(489,1657395039200673809),(490,1089990971021230278),(506,36574286205933822939684914),(510,1058472370632253579),(525,2028476197083329784508317662986258),(526,1139544862318100653),(530,104575551798932480008347677),(531,104576031423286146071388186),(538,14228742344),(539,113261375897744),(545,12618090910408166268950),(553,194620672491619),(554,194621209395299),(555,175930249535536),(557,15705358563),(558,16242229475),(559,16242262243),(576,1139547610493149365),(582,1974484),(583,2454431560583041301546289728946210),(588,13282160193960348811304),(589,13282196226605859799080),(596,1139547611366039785),(598,427872204391497750),(599,623994928667413969166757707983),(614,1044962122311327951),(625,2271899778577775247328590166507564),(626,13429788193594314162220),(632,1080994216120123573),(636,1544798451580813394),(642,563001634427650090),(649,9298249004114326233178),(655,139102516830396),(665,13872528070710057959509),(667,1089991520709894349),(672,13724936103172250435636),(678,932345190101205023),(682,1657393389933256752),(683,76473708765689468830515373),(685,1135041812513841332),(691,13872496542763753201752),(694,21270183533374755887200729799795810338),(695,8670987639222433071242),(697,1139547611231748280),(703,98968060395688),(706,14020088508100255383581),(711,837768498281513018),(714,28992077918),(721,14351864145614343323654),(722,1035945575932575878),(723,14499438098204019736582),(724,14647012050793696149510),(725,14315123789751604543522),(726,2312442300355490579888528234397714),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(730,35063091988392191936053318),(731,3449143),(732,563012083009413137),(733,3514655),(734,3547451),(735,139104396075189),(737,193138595101796551330933850118),(738,3481873),(739,3449113),(740,3514649),(741,3547417),(743,3383583),(747,1950091627960025114),(748,14430027935),(749,1139547611030405333),(750,14794739135668052885538),(751,3187043),(752,3187015),(753,120410416038027),(754,3186983),(756,2028384577127457100133599765872650),(758,1445681871819456550),(759,1400645875545751590),(760,3481903),(761,3547439),(762,921139219441970303187357958226),(763,3186995),(764,963869287847886934),(766,14647165200672710262850),(767,3383607),(769,963865988372881454),(772,3547447),(773,3383611),(774,3416379),(775,3039547),(777,2842939),(778,563016481660141627),(779,11695686131284848214050),(780,711649014735487006),(785,129207314800794),(786,3547457),(787,1080944184179867760),(788,28455207006),(789,1116991675178483832),(790,1053922586415644778),(791,14020088512500852293692),(792,15052993570294320398402),(793,1288077325875011610),(797,14697521227),(798,576527279736995928),(799,3514703),(800,3187027),(803,14315123807345938333762),(804,1914089222441812010),(805,1288079525166702614),(807,1035946125889749192),(809,12728703817006916894786),(810,9335174029561348849864),(811,4722789854223926706202),(812,12617969311018801094687),(813,3514715),(814,4612194982366260994065),(815,13577587343758350753895),(816,1090000867430719627),(817,104576695564619044209549341),(820,38689795678274733222936646),(821,9298275992726473170974),(822,36574286196931022469922886),(823,4169392032862884249617),(828,3023211),(829,3416427),(831,3481963),(835,14698561563),(837,175930250043445),(840,4722929494952654913584),(841,15089887040847741206545),(843,14020628948305098670140),(844,13651153631026661179442),(845,35063092006408789468790858),(852,1414199006430904346),(855,3088753),(856,11326598117525976858630),(859,1292566082363998234),(860,120410281820299),(862,136904768413865),(863,238054401302578),(864,576529479565533213),(865,76170222540319003232927839),(866,11585118278274758623261),(867,139104530301141),(868,2028466290842674116885172300431366),(869,1396163716932059167),(870,1103511116020621519),(871,29922832695026112912244742),(876,175930450862109),(877,1139547610761756872),(894,684627416971264024),(926,13577348635934797389871),(941,9335169527061300281544),(942,4722888963654916227154),(944,819735405792378934),(946,810742502202261534),(948,927821796849270862),(950,1135006073687965820),(952,981864992377716826),(955,4722911482203815641192),(957,76171182131347190535807180),(960,21542994014),(962,120406859243667),(963,1089990971021189321),(964,1085496717980852429),(969,563016481593081944),(970,15089945614031377539106),(971,13208413748962376736809),(972,74962367014719950362837190),(975,116009685147786),(1051,133605361377478),(1052,95667176218673),(1053,196819561537603),(1054,196819561537571),(1055,13893189833),(1056,14430126151),(1057,139104932921557),(1058,3383655),(1059,2629919),(1060,1445707159513022486),(1061,70375052902448),(1062,68727262117948),(1063,3449209),(1064,207266532261936),(1065,175929444524049),(1066,1094503917638443206),(1067,3383599),(1068,27717009502),(1069,8486488679886424727686),(1070,11807055688256702890072),(1071,11437508310083813433366),(1072,576522881958641712),(1073,2028448957264014187371642338213922),(1074,3481959),(1075,4612194984015260000273),(1076,4340886311299181669023284824629274),(1077,129207314825423),(1078,1139544862251368652),(1079,9150666051479267770566),(1080,1058466323385409671),(1081,13392912720395093475376),(1082,11142297321521979711530),(1083,21475762223),(1084,28723642462),(1085,1080949679992578107),(1086,11806898077663377440827),(1087,1441220604195102737),(1088,118210788794503),(1089,120410416398475),(1090,4722848418613416312911),(1091,68725785452592),(1092,14430052502),(1093,1085493968262193286),(1094,262474119589653374185372729350),(1095,9298276039463032750258),(1096,837756402579759239),(1097,576493741612089386),(1098,963850593868234838),(1099,3481935),(1100,8590704700),(1101,124829671031053787297439786),(1102,68727262117917),(1103,119861130018911),(1104,76171292834334579537576138),(1105,2580767),(1106,9297996746458153828381),(1107,11584825526706189361181),(1108,1134987379708313724),(1109,28186771550),(1110,120410416455834),(1111,119861130412127),(1112,1736911),(1113,1135024764445753439),(1114,117661569892447),(1115,36574175471426185153871897),(1116,66528238829628),(1117,2629943),(1118,427874953640329238),(1119,94909679945351480543248443),(1120,3449175),(1121,2810143),(1122,3383639),(1123,1414162721943052317),(1124,2547999),(1125,3416445),(1126,139104933011640),(1127,120410952876179),(1128,1121529914053157077),(1129,1139547611231699122),(1130,1094504467595583658),(1131,3416411),(1132,34760786705955651015852049),(1133,136350046101534),(1134,562165746292053944971454513336003915743298),(1135,139104932995256),(1136,136353804197974),(1137,138546787516494),(1138,139104933011688),(1139,73450914556265487358607560),(1140,927837191353917486),(1141,120410617798795),(1142,1044962120432017583),(1143,138548934582331),(1144,136905372827817),(1145,1139547061408858324),(1146,1117012564959494239),(1147,1117005967889727583),(1148,1117010365936238687),(1149,1139547611097555113),(1150,8633787858466026315806),(1151,8929278060856559296542),(1152,3481969),(1153,10551947485560401289245),(1154,139103993151661),(1155,138554573168812),(1156,3383659),(1157,94905289007684416478355482),(1158,3449203),(1159,3383667),(1160,25569525820),(1161,13208386729564038815782),(1162,3121515),(1163,1670905838082818152),(1164,616564261504849560192244039702),(1165,38690238458685894813351996),(1166,38690238458685894813352028),(1167,576493741612089370),(1168,16616688732438838669006218255830958086),(1169,2028404384168011861222355525255174),(1170,1693481561586868340),(1171,576493741612023834),(1172,3416435),(1173,4280162592937524740118),(1174,563002184183398426),(1175,13208332681418425950255),(1176,3800470670434248212502),(1177,1058472920455176331),(1178,129207784136843),(1179,129207314800838),(1180,1400683263504826418),(1181,37783396492989189209940023),(1182,9335174031210683580598),(1183,1139543212648317098),(1184,16980476021),(1185,427874403548897306),(1186,4722911480554212614191),(1187,16980541501),(1188,175938840035445),(1189,139104597450987),(1190,4243179011357081313306),(1191,13651108582383788974135),(1192,176475307655190),(1193,576493741343653910),(1194,126039851733699377004109922),(1195,16980082805),(1196,120410617634963),(1197,32644945066126123295170586),(1198,16980476085),(1199,11585073225236054728730),(1200,1103514963975757970),(1201,16980082797),(1202,16979435581),(1203,8523413693231168536710),(1204,18777556488058129388781529378379333666),(1205,133605092679827),(1206,129207314800787),(1207,9298248997517256466510),(1208,1058466323049865370),(1209,139104932765884),(1210,131953073455153),(1211,131951059410991),(1212,1094503917571063974),(1213,16712106089),(1214,118211393167510),(1215,118211393183894),(1216,224308023345251),(1217,9150666051479267508390),(1218,3449191),(1219,127008023109834),(1220,1121529913046376658),(1221,118211594117267),(1222,851282596235452572),(1223,968389382498336903),(1224,14228750535),(1225,118211728728214),(1226,118210788909194),(1227,13872528070710125060121),(1228,14698496159),(1229,118211594543307),(1230,3023159),(1231,3837386676579804241942),(1232,16711065705),(1233,833265998635532440),(1234,1121530463741853896),(1235,1914089222441615402),(1236,29059186736),(1237,1135039063265132746),(1238,133605831123122),(1239,1117012568180719711),(1240,8590704688),(1241,981897980679020598),(1242,981897978665754648),(1243,16980475965),(1244,1053959974374162527),(1245,963883579619401744),(1246,963883581632667694),(1247,1080981572138434655),(1248,70376328331312),(1249,113260302041135),(1250,4243179011357081313302),(1251,927820693310398495),(1252,1139543212648366256),(1253,9298276032309361516649),(1254,129207314800841),(1255,133605361377430),(1256,129207314784410),(1257,133605361361050),(1258,16712106153),(1259,427872204525797398),(1260,9298240006267967209642),(1261,27649900604),(1262,1094501717474189519),(1263,1288077324264357913),(1264,1094498968359362743),(1265,124807925784691),(1266,2842911),(1267,9150675058121249792105),(1268,9335151481872773906588),(1269,1657395039200706577),(1270,13466573562360965169186),(1271,15906537672),(1272,15503794342),(1273,1099011915513651410),(1274,16980541613),(1275,1053962723422486732),(1276,9298249001915302977622),(1277,21475860509),(1278,131955691208861),(1279,136905574195431),(1280,13356005721448725102666),(1281,139104933011692),(1282,12322906978081263181894),(1283,10551960980964509982742),(1284,8560329705972183711912),(1285,133605092409491),(1286,1139539913509396685),(1287,1139539913509298381),(1288,13208413754460270772294),(1289,117109666349102),(1290,157783609982998),(1291,1089998118048161993),(1292,7302553858654636807934968194465862),(1293,1085494518957662409),(1294,1914100217960824880),(1295,1121523315976626377),(1296,1085494518957400233),(1297,2089323418942223355135155673251857),(1298,12507189738243388162054),(1299,4722789871266356781078),(1300,27918336094),(1301,4612231017210527318076),(1302,4722929496601989464156),(1303,10551947485560669921311),(1304,76473450479738995181469900),(1305,127006881423399),(1306,576512431430516758),(1307,27649900592),(1308,127008023060630),(1309,132506990485680),(1310,136905574195437),(1311,13355924648408021327914),(1312,133605092925590),(1313,3514711),(1314,134704604553366),(1315,136904701657257),(1316,851282596369686674),(1317,76171477315286115515269330),(1318,4722789853673566847002),(1319,1094504467595583690),(1320,14698102867),(1321,1121528264047263861),(1322,1139544311555875029),(1323,576512433041326102),(1324,14697521179),(1325,14430126215),(1326,9335137999114055860430),(1327,9187577560622870356153),(1328,129207314366603),(1329,6715326496793754263686),(1330,124806650757288),(1331,8560329705974331457736),(1332,1040455772629557383),(1333,129207314825421),(1334,14698561741),(1335,133605361377485),(1336,129207314391179),(1337,1085496717980950733),(1338,14429634631),(1339,1630361895557636173),(1340,1058470171944501387),(1341,129207784661131),(1342,127008761258150),(1343,139104060137627),(1344,127008022642823),(1345,968390481809039495),(1346,14430126281),(1347,1089991520709935306),(1348,1090000317138518221),(1349,1974473),(1350,127008022716551),(1351,6641602578041531351174),(1352,9298249016208954138736),(1353,133604757094517),(1354,133055538454729),(1355,1666447868389384242),(1356,14698102859),(1357,139104865894605),(1358,1139547061408661709),(1359,118210788843655),(1360,1139547061408899277),(1361,134156727894067),(1362,1121523315976560841),(1363,127008022913159),(1364,10552523946314583957535),(1365,2028392006581302911773276692037642),(1366,175930451402811),(1367,133605360902291),(1368,9039958558841304105164),(1369,127007486197895),(1370,120410818691219),(1371,138555177189577),(1372,13355924648406880313355),(1373,1044962121035858055),(1374,1044962121035997319),(1375,127008023109779),(1376,1414162721406165018),(1377,13872528070710125273191),(1378,563016481593032764),(1379,139104932528309),(1380,139104529907893),(1381,16980582641),(1382,1058472920723611783),(1383,118211392749703),(1384,1094503917571096746),(1385,133605361377415),(1386,14315123789751940145186),(1387,122407096840658888262115334),(1388,14905419600110645796898),(1389,819734302320672799),(1390,819754099772031030),(1391,1044962120431968431),(1392,1914098568693375024),(1393,14698496147),(1394,1044962122311000233),(1395,563016481593032763),(1396,1053962173465280650),(1397,16979992749),(1398,16711753912),(1399,96218677297201),(1400,96218676338727),(1401,1878064824006230066),(1402,13651113095330338922551),(1403,427874953640427542),(1404,3505147116622755110934),(1405,576490992094724118),(1406,98416425255046),(1407,9298240006267967250602),(1408,8966135548799832473746),(1409,3505147116621949804566),(1410,1094498968963571890),(1411,73450582456316567458594962),(1412,8523413684433464967302),(1413,4243179011907105775638),(1414,1040455773166624934),(1415,1040449725651321031),(1416,69823804979453883109982342),(1417,13651113095330943262802),(1418,66196141630987508627423274),(1419,111829918476942290041921591),(1420,1878064824006098994),(1421,1396179110363324454),(1422,127008023109782),(1423,5829819707764255350814),(1424,128107534688406),(1425,4722636729087213043750),(1426,1121530460318908568),(1427,1094495119666118810),(1428,1121528813870399654),(1429,3505273217412187340825),(1430,7600896314770914394139),(1431,8855274911783164182555),(1432,1085496717980573866),(1433,8929278042715825545322),(1434,9298248963432396005392),(1435,8486321992267675230262),(1436,7933045807683017572498),(1437,1736849),(1438,1040418382992457758),(1439,1085496717980590253),(1440,111225898316026438285582384),(1441,1396179110363324438),(1442,127558852821193),(1443,134705611301043),(1444,1121528814205984944),(1445,7490215850328657715346),(1446,139104933028081),(1447,9335174030106943537182),(1448,139104932765865),(1449,16980582581),(1450,1139544862318485692),(1451,139104932954293),(1452,132505379897489),(1453,810742502403670154),(1454,15237492523033526919179),(1455,13355929156955920621615),(1456,927840490828922958),(1457,8486430115490425069607),(1458,139104395829436),(1459,981870484633411611),(1460,1121523315976298665),(1461,8633913959255793655859),(1462,963853886832238615),(1463,8633913996085943459883),(1464,711654509138894875),(1465,113260301639771),(1466,6862891406993494630427),(1467,7896044219949998620695),(1468,963870386016215063),(1469,133605361377481),(1470,133605361377434),(1471,9298276039463032733869),(1472,1396163716931960863),(1473,86441664356074460052430873),(1474,4722636725238720970790),(1475,1441222257086529583),(1476,11437247068317056942099),(1477,931039717589282765553613455400),(1478,4340945734234935676001249523023901),(1479,16644964481),(1480,109412398870107956040917039),(1481,9187406391946964574286),(1482,963857191340261423),(1483,963865988373282902),(1484,10847144907794660253719),(1485,1040455772965273766),(1486,7505115548278825726657081645686839),(1487,963137300016918435382201303046),(1488,133605361344719),(1489,1094492371356467295),(1490,963883579619328031),(1491,40546383026865761802092853852094775355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea615e859b1131 0x22d444f86cd1161 0x2e9e3fb8ba71752 0x15d25d5c59b05dd) (w 0x186c5d54bad8516 0x1fec113829f0c16 0x2e9c3d382bd175f 0xe943724ba7833a)) (q (w 0x175e2eb85949763 0x2ece2958ba31751 0x10cc1e84bb58f7a 0x6f400580470086) (w 0x26b4296888f02b6 0x24542c041bd8af2 0xe4c3fc84d30976 0x6f42278ba9116a))) (q (q (w 0x12d40ce82bd0b36 0x1ef45d38bb50a5e 0x245645888b4837b 0x160435d8bb790b2) (w 0x166c24687f909a6 0x2e9c0de8545057a 0x6f65da852f0f7a 0x186c35dc2bd1755)) (q (w 0x6740de8bae974f 0x6f63de82bd0f4e 0x22625d5c33b10a9 0xaf41c98baf916a) (w 0x2dfc4ec4bb58b36 0x166c2b6888696ff 0x246c5d18a928adb 0x227c1ae84cb09a2)))) (q (q (q (w 0x1fd4244856d116a 0x1fe45bf844f08b2 0x1dac3e887fd176a 0x15b615e859b0af2) (w 0x2eba48dcba31131 0x166c5d985451162 0x15b63fb856d057a 0xa82549c3b70a39)) (q (w 0x182c42c8b430242 0x89c15e859b0bfe 0xaf42cd89db0ff6 0x22d41ae889e8243) (w 0x1d2409087a693b7 0x1b922b6c56d0243 0x2e842954b7f8412 0x244648885809747))) (q (q (w 0x134c2cd8ba30a5e 0x227c15e83930ff2 0x15b62b68ba9116a 0x4825d1c13b0dc9) (w 0xb9c3de81bd0ada 0x6f6468848c8243 0x15b63d38b7912a5 0x15b24a9c0ff12e1)) (q (w 0xa840718729026e 0x7c4178861b0c16 0xaf42cd81210436 0x168a2b6c7bd0e92) (w 0x6740f74971815a 0x99c14f8ba982be 0xbbc30d85ff0c16 0x166c133c7a716f2))))) (q (q (q (q (w 0x38c48f4baf857a 0x15b45d781370e52 0xaf42cd81210436 0x48617387bd0e92) (w 0x15b616982d50bf1 0x24925d7c4a11391 0xa6c52b4bb38a5e 0x12e43fb4bb5946a)) (q (w 0x134422783430982 0x15b456485f89773 0x2eee5d084309593 0xa8c28184b708a9) (w 0x1fd415c84891422 0xc1c19485ab0cca 0x14c01385a30b5e 0x3840808895009e))) (q (q (w 0x216455788b51776 0x9ac3f8821d044a 0x182c42289010c96 0x186c31085cf0bfe) (w 0x1b942d087fd05e6 0x83c0ca87f90ae6 0x60c10881970326 0x7c40f58aeb1592)) (q (w 0x1ffc3b587f30fa2 0x9e3d385110e92 0x64e2948bb90b0d 0x192c3f881170865) (w 0x15245db41958e92 0x173c48481950326 0x1d245bc82ef0c36 0x150c4ea4193856a)))) (q (q (q (w 0x64c2cf87fd032b 0x2ed444c41938ada 0x167c48a87a716f2 0x162c2a185490ffa) (w 0x4843a487ff0326 0x246a0c9c1370f7a 0x14ac3de87290576 0x15d43fe859f0326)) (q (w 0x161c0ec82d704b2 0x64c09087ff0b16 0x4ec4588ba483d7 0x4843ff81eb0a92) (w 0x1ac09e41eb8e92 0xd42d385c100d2 0x12b400b82a3044a 0x182c184844d15f2))) (q (q (w 0x1f44175861b0b9e 0x1c2407182bb0ed6 0xa8a034c7490e52 0x182c1848b031752) (w 0x1ae07182bb0b9e 0x234c4a589ff08b5 0x16843fe87f90a86 0x1ac30d82ef0b3e)) (q (w 0xaec0ee806903e2 0x2de43a487290e12 0x1e9c3de819303d6 0x1a63a481210ffe) (w 0x16aa035c3df0a81 0x2dfc3fc41eb8bca 0x2e3417883930276 0x38c150860b0c36)))))) (q (q (q (q (q (w 0x1e9c3fd82270e92 0x15c5d1420f8576 0x16843fc83930fbe 0x4dc394820f07bf) (w 0x83e3de80690e92 0x182c09b88a70e51 0x7c43a482f10c36 0x94c12b858a895b)) (q (w 0x83410885f9096f 0x1ffc25685a10ff2 0x2ea414e44ad8436 0x186c2ff860b04d2) (w 0x1ca407187a705de 0x12b410d8749026e 0xf7c3de8121041e 0x4d412a429d8e92))) (q (q (w 0x56c12b811b0b22 0x8fc00580890102 0x76c12a423f8486 0x20408d813503b7) (w 0x8cc580800b0112 0x8fc2c5858d0a42 0xa7415a82bb0e52 0x4843ff87bd041e)) (q (w 0x89c03487fa841f 0x1a63d387bd0436 0x2de40f8895105d5 0x2b2211fc7a70e92) (w 0x150c50184f513aa 0x93406942438ffa 0x81403680530d9e 0x4e428d851d0dca)))) (q (q (q (w 0x70421887fb0752 0x38407780f30fe2 0x192c14f82eb0486 0x1834494861b024a) (w 0x18042ff85c90b76 0x168413587f90c0e 0x1ffc11f82670b3e 0x1e9c3a48b7915ee)) (q (w 0x1adc5c1406d8e12 0x2bdc036872901c6 0x1e9c384874916f2 0x34e2978a9680db) (w 0x24a43f8858b0862 0x21a430080e101ee 0x9c4eb87fb1686 0x2de406487ff03e2))) (q (q (w 0x1ca415a87a70e92 0x76a013c06d0576 0x224040811b0272 0x14841198b010016) (w 0x1ffc0c9858b0b1a 0x1b415d8729056a 0x1ef40908069041e 0x64e34388688103)) (q (w 0x6743fa817b03dd 0x1fdc152889508a2 0xd7c1ae80e101fe 0x1fc445a8431085a) (w 0xea40c987490c96 0x162c29785190a36 0x1834494864b0fe2 0x2d0c30386010b76))))) (q (q (q (q (w 0x1ca401380810ff6 0x2de403682b50576 0x1ffc3d387bd041e 0x9e03487490242) (w 0x9a034c5430b15 0x182c4af402785ce 0x1674561406d8c36 0x94426886968103)) (q (w 0x9c174412191aa 0x11cc19b849a82f7 0x11543cb419388de 0x168c2d785ab0cca) (w 0x9b40d2819f002a 0x215c2ff884503ce 0x186c113821d044a 0xaf42cd84571646))) (q (q (w 0x4cc37241db82d2 0x123211fc1f9041f 0x5fc0038b010786 0x16c20bfc02708b2) (w 0x59c0398667034a 0x2d0c4af8453053e 0x1fec5ce82271636 0x22ba121c76b0fa2)) (q (w 0x1fd4443839302fe 0x17fc305890f0486 0x8fc0ed84570c36 0x1f443f9876b02f6) (w 0x1ffc15e87fd096a 0x1ef43d380270f1e 0x260c0ac888e82ff 0x79c14f815f0436)))) (q (q (q (w 0x140c2438a08849b 0x23544ec84d102ae 0x5fc3fc824d033a 0x243c480824308b2) (w 0x1fd442b85ff0c16 0x115c0ed861b0c42 0x1fcc3e884b5047e 0x166c3c787a70ed6)) (q (w 0x9c3ff82bd02f6 0x115a0bfc7fd0f7a 0x5a411f81db8bda 0x90e3fb81a70ffe) (w 0x199426d815d16bd 0x8942d185af0b56 0x2d7414f82bf044e 0x59c0b0860b1212))) (q (q (w 0xaf422b81db0c36 0x90c11f824d834e 0x1fcc3e8817f0fee 0x5ec3c787a70ed6) (w 0x5fe3de80270ffe 0x124c121c37f0629 0x18dc22a846f08e6 0x16bc2d885ab0cca)) (q (w 0x211413680150b46 0x89c10e82250bfe 0x2c8c30d81a5033e 0x166c443845703b6) (w 0x1fcc3e88169057a 0x8fc25a87ff0ed6 0x113c2978af484ab 0x9d413c85710ff6))))))) (q (q (q (q (q (q (w 0x17e2133c7a7093a 0x11f40df8547094a 0x16bc22c815104a2 0x58411382250ff6) (w 0xa8c019815f02ce 0x1f440ed829f057e 0xaf43d3876b0fe6 0x9d622b861b0c16)) (q (w 0x1462090c4590241 0x199c0a884530a72 0x58403985b10b5e 0x89c58d8b4302ce) (w 0x67c09087fb12be 0x232c13a819d034a 0x18742ff860b121e 0x1fcc3e884570c36))) (q (q (w 0xaf42cd87a70ed6 0x8fc12a87f5096a 0x932090c7ff0f4e 0x69c11f81db02d2) (w 0x5ec0bf81210fee 0x1e9c3b587f30fa2 0x1ef43ff80270f1e 0x5fe0b082688243)) (q (w 0x25c2077c0ef173d 0x58449041db814e 0x9360cf81a502ce 0x24842d889810f2d) (w 0x177c2294255844a 0x2d243fc42758b56 0x79c26881f103f6 0x11643fb81a70976)))) (q (q (q (w 0x1ac28e4279889e 0x1a9c229806b8a32 0xa762d585b30bbe 0x11f215fc4591279) (w 0xcde22c85291766 0x5a439e899d04d1 0xf7e2f7826886ff 0xee01d89630979)) (q (w 0x134424385030ff1 0x116446a847d127e 0x114c29a85188937 0x2482256c66502a2) (w 0x16c2d744db802a 0x15242c5450380c2 0x7e45d887f88a43 0x54136453983f6))) (q (q (w 0x67c2ff884504aa 0xbb45c2861b034a 0x1dac3f987d10a72 0x2e1212ac1690b3e) (w 0x9542a0c1a70a72 0x2c8a12ac1690b3e 0x89c12a456d8a72 0x9560b4859f0ada)) (q (w 0x15ce0fc81390dc9 0x17060f38857146d 0x167c14c85c98ae6 0x95415d872902d2) (w 0x139c1bf87f88bdb 0x1d221bfc58d09a2 0x79c09181f9041e 0xdfc3fb81a7054a))))) (q (q (q (q (w 0x18242f8860d0b2a 0x17b413486050c02 0x167c0b48255056a 0x1fe424b84da8247) (w 0x213c49f856904da 0x6940cf852f0bfe 0x14a430d861f033a 0x14e422c82ed170a)) (q (w 0x167c3b587f30fa2 0x83e11387fb0436 0x167c10785410fed 0x4843fe81230fea) (w 0x1ef43d380270f1e 0x14e44288336841f 0xdf41a842558b3e 0x2d7c25f84dd0842))) (q (q (w 0x16c4332863902ba 0x216415189210b5e 0x186c305890916ba 0xa96112822705da) (w 0x93412a87f70a72 0x83c0af816702c2 0x1f4410d82270ff6 0x1fd42cf876b0fe6)) (q (w 0x1e3c09087fd0246 0x83e3de87a7004e 0x16bc256849b0ff5 0x1cc0ce81a5033e) (w 0x240413582a1053e 0x18842ff860b121e 0x1fdc29c82ed0c36 0x1fd43b587f30fa2)))) (q (q (q (w 0x5840b3815f0246 0x224a12ac59f0ada 0x83c12a8337834e 0x1e3c09087fd0b3e) (w 0x83e3de87a7004e 0x17e418284a71755 0x48c3fa830f09da 0x1634013878f0ffa)) (q (w 0x1ca42c5854b0a92 0x1fec10782b50576 0x4843de87a7044e 0xdf62cf85c884ab) (w 0x1a04312857305e5 0x16ac2ef815d16be 0x9543fb837d02c2 0x89c14c858d09a2))) (q (q (w 0x48c2cf876b0fe6 0x1e9c013878f0ffa 0x1ca415b82b9056a 0x4843de820f0576) (w 0x11642a48b9a84ab 0x14644d486a086fb 0x177c229837d0ff6 0xf7c0af81610b56)) (q (w 0x1fd42cf876b0fe6 0x18121bec52f0fee 0x4bc3a4437f943a 0x5fc13585ab03b6) (w 0x1fe41be81a506fe 0x162c26884e709da 0x1f443fb85390b1a 0x48c2cf876b0fe6)))))) (q (q (q (q (q (w 0xdf629c83de82ff 0x19ec039803b0b5d 0x1f445148a57149a 0x26a4340403b8ed6) (w 0x5742c684d116be 0x227a0aec59f0a22 0x213c5c543df825e 0x2c541a184bd0cfa)) (q (w 0x162c2c6852f09a2 0x2de43a443df87be 0x9ac09781370843 0xf7c2c684d106fe) (w 0x48c2cf815d0ff6 0x1ff40d3837d02c2 0x19dc01d85730f4e 0x5442d585b30bbe))) (q (q (w 0x69c1be816702c2 0xadc394825502fe 0x83c15a82b90576 0x1ef43b587f30b3e) (w 0x484013878f0f4e 0x164372403b8ffa 0x57615a80688247 0xa940bfc2bf0fed)) (q (w 0x5a40b381610fea 0x1dac3f987d1170a 0x18dc121420f8f4e 0x16c423784730926) (w 0x9e405187f51242 0x6940cf824d04da 0x894469844f041e 0x1dac3f987d10436)))) (q (q (q (w 0x21142ff88570f4e 0xbb430d88591212 0x69c0bf87f4841f 0x2c8c14f817f82d2) (w 0x186c30587a7041e 0x25ec237420f85da 0x113c2a182790fea 0x5a44ff87f48487)) (q (w 0x150c10d88d30486 0x5fc13442438ff2 0x21144848243053e 0x186c42b85ff0c16) (w 0x1c2410785a105d6 0x1e9c3de815d0262 0xec0bd823f0242 0xeda0aec0270f1e))) (q (q (w 0x146428e853b083e 0xa74332864508a6 0x6940cf85af0b62 0x257c14f8073034e) (w 0x182c48788591686 0x5a40b381610bfe 0x89c1768b230c36 0xaec097872880e7)) (q (w 0x1fd413387f682c3 0x2c6c14f8169034e 0x186c2ff860b121e 0x1cc2d087f905d6) (w 0x15e43b587f30fa2 0x89c3c7823f0abe 0x5743fd81610f4e 0x48401387bd02f6))))) (q (q (q (q (w 0x29e42b740278076 0x75c265403b86ba 0x7ec4434073839a 0x5761ce8b588243) (w 0x1b6a0b0c4510a39 0x27b4272417b94e6 0x67e1b784e482ff 0x13920d2c1fb1095)) (q (w 0x12fc2d9836f0d12 0x19dc0c941d796be 0xb9444f420f8b66 0x90e1c1886e847f) (w 0x19c37283950fbd 0x26842c0424d80aa 0x99e1d287f884ab 0xa1a13cc50315b1))) (q (q (w 0x9343c742878472 0x936172874905c6 0x47413942a5804e 0xdf65a6858685db) (w 0x22c21bfc2e51169 0x2b84310439d8bb6 0x1cd42988738876f 0x107e358822e87bf)) (q (w 0x3ea249c0550eb1 0x100207dc5a90b9a 0x107a24dc2f505f2 0xbca20fc14300f2) (w 0x285431944a7840a 0x185c16544db8162 0x1376186892e8597 0x3ee02e806301f5)))) (q (q (q (w 0x148e291852504a1 0x1bd2292c0550ddd 0x154369453980aa 0xbe1a0802e8a77) (w 0x3a21a0c0570de1 0x194c20b45418762 0x152e2528482882f 0x1be22b6c0670fd9)) (q (w 0x15ce1f58b79014a 0x2d6a2d4c0670ea9 0x15445d645c9801a 0xc5e31a83168b9b) (w 0x17b641684e7104d 0x132a2f7c0670ea5 0xf9c04a45f186c6 0xb24417409580fe))) (q (q (w 0x19c3a145f98e66 0x19c3dd46078f76 0x1f8407687268c2f 0x221c0f085d68c6b) (w 0x15da2ebc0f7057a 0x2c43d44653893a 0x95c2bf46658fe2 0x1400381108cfb)) (q (w 0x1a5e07b87a08d0f 0x1b4a358c0550021 0x7ec4d846b78576 0x166c2eb46cf8b3e) (w 0x6962d081a48baf 0x11ca32bc2270cad 0x16437a473d861a 0xb4c2c747498fde)))))))) (q (q (q (q (q (q (q (w 0xa343b642d385aa 0x3c313476b8516 0x218a007c00d0012 0x1db6400876f0fa6) (w 0x244a0e6c1cd0b91 0x2b0c3e547f382d2 0x1fa2428c7c30f8e 0x2c7c3a945ef8bde)) (q (w 0x1f1c0d3882290af 0x124e24986f490c7 0x28d2292c5250ea5 0x2b1a434c067165a) (w 0x2cb44ef4893850a 0xd742b749158e0e 0x234e2bf88d29237 0x203249ec4e70375))) (q (q (w 0x46a4a8c7cd01ee 0x3dc36f404b8096 0x258e09280550dce 0xf524b8c1d10999) (w 0xf5619282b307c6 0x2a3a0dcc1b9099d 0x18f24bdc00d0012 0x13dc558463d8912)) (q (w 0x13de2c5858d0ab2 0x1562120c2570481 0x134c5994559948a 0x267602a86f89303) (w 0x1fb44d0c0570de5 0x281c325872a9353 0x28562698a2c93db 0x1692522c149099d)))) (q (q (q (w 0x1643f64a8f808a 0x98404a4a978de6 0x9861318572812b 0x2812169c2d105a5) (w 0x16841e94573888a 0x28162ce8b4087a7 0x17a22abc15b0aad 0x50455545e98282)) (q (w 0x138e23284e29557 0x5fa20dc2f90835 0x16844a2417f88ca 0x24860a18920928b) (w 0x21b2213c445084d 0x167c14a4aaf8a92 0x26c62cf89b09563 0x1722348c5990d21))) (q (q (w 0x71414f4ac783a6 0x1bcc20886d09593 0x2bae0d887bc95c3 0x159a24dc49b0fa1) (w 0xda357ca050d5e 0x18dc18a4a0585c6 0x2c8e02b86ee963f 0x25c2599c3c90c9d)) (q (w 0x13362668b0d0322 0x229a4b8c3c90859 0x22241d348a78582 0x245648a87469683) (w 0x1b7a357c4d10d5d 0x23c1274b5980ae 0x2d7615a895a96b7 0x233a4ecc14913b1))))) (q (q (q (q (w 0x7ec0f348cf817a 0x2dfe1ae85a483cf 0x14aa5c1c1010865 0x22241974b8b877e) (w 0x1e76171879c865f 0x1e725c6c2b70459 0xa523cec7ed00ce 0xec40b047818f02)) (q (w 0x216430d885c82c3 0x24fc0e7893c90bb 0x2e6e12c82d6927b 0x226044808b0a59) (w 0x9325cecaa7047d 0x22ca5cfcaa70896 0xc144b98ba382de 0x32a5d2c45f1512))) (q (q (w 0x1a43a888b3034e 0x45c0fd8ba5003e 0x180c3a987431122 0x128c24e82e501c2) (w 0xca42418485090e 0xb745cf82e302fa 0x2a9c1bf8aa7173a 0x22cc2dc8750803f)) (q (w 0x1d4c4d289730d9a 0x1b541c988b1071a 0x1d0c44881170272 0x27a64fa89e88197) (w 0xb94065844b0549 0x77a065c37f003e 0x187431088cb04aa 0x164c16484d305e2)))) (q (q (q (w 0xe7445a41df83f6 0x1d4c47f81de84ab 0x2a9e3a7871b0ea2 0x1fdc3fd845103bd) (w 0x112c3fa87290ff2 0xb7406541df954e 0xd341bb858c8197 0x2242553c48d060a)) (q (w 0x2a9c08b82dd05ca 0x2b4c20583bd0642 0x7c06580c3080e 0xb741728686803f) (w 0x112c3fb401f803e 0x2eec45a40cb8ea2 0x1a1c47f8b908d0f 0x7ec22b861b1212))) (q (q (w 0x1d3c12a87531166 0x10cc4ed83930196 0x7c152844b05b6 0xb9445a82e30c06) (w 0x2e4426988728d0f 0x22b432a47f78b26 0x188c06587f70eb2 0x112c3a982db03f6)) (q (w 0x121c251849d089e 0xca42418485054a 0x180c00f868702fa 0xb7417288b505c6) (w 0xc141b984328d0f 0x101c20583bd0642 0x7e00f86870186 0x11343f04687847e)))))) (q (q (q (q (q (w 0xb94439cb730e96 0x30c205832716e7 0x186a00fc01f0d0e 0x22dc37c46879136) (w 0x1aba44dc44b026e 0x1abe2c5858d0a5e 0x255415d861d05e1 0x25562c988910e36)) (q (w 0x2e464e9889b1121 0x1fdc3ac889b12a9 0x22c45c8875511fe 0x23e445a874f0912) (w 0x112c3a981fb0196 0x1fdc55787589137 0x117c24383871162 0xca42428483089e))) (q (q (w 0x1d4c0fd889b02fa 0xb8c30188b5003e 0x32c152844b05b6 0xb9445a839305ca) (w 0x162c2438ba2803f 0x45c0be83290906 0x1b3444883c308ba 0x22c421981fb10d6)) (q (w 0xd7448d83930ea6 0x180c22582db003e 0x22d400282e3054a 0xfbc2da401f85ca) (w 0xfbc35743ed87da 0x21141788a11056a 0x197c34a868d0c4a 0x164c45b86f90276)))) (q (q (q (w 0xb7400f43ef8896 0x1abe0618ace803f 0x270c474489b803e 0x102c1de8a829237) (w 0x11343f2495594b6 0x2cec4e14a838e9e 0xb8c47483031723 0x7c061889b12aa)) (q (w 0x1d4c22687e8803f 0x7e172801e9137 0x111c3a74955847e 0x111c3ac4b9d9006) (w 0x2b3c4394b9f901a 0x7e4aa80c3003e 0x30e40184450fc9 0x1fa200fc2e5003d))) (q (q (w 0x1b9a4aac807088a 0x11142894ba3888a 0x2294391451392de 0x112c42d8618914b) (w 0xa1c00f82dd054a 0x25be1bf82e508b6 0xdfc4b7801f16fd 0xf2413e852c92df)) (q (w 0x1da25bfc3c9080e 0x1fba3b4c619089a 0x21325d2c759089a 0x10b25d4c8a511de) (w 0x25ac0a68bab86c6 0x25bc1e48b7f08b6 0x111c3b8496b803e 0x111c3a947718c32))))) (q (q (q (q (w 0x111c39f496f900e 0x15245c5473f8f22 0x2e2e1df88b096ff 0x23d45d6c4891381) (w 0x14ac45881fb0a8a 0x2e2c171827d0e7e 0x25bc4398b9d0b26 0x2e2e4b5823f0182)) (q (w 0x26925d6c5931759 0x111c3df4bb18a8a 0x2ed652088b09767 0x8fe4b5823f1716) (w 0xbbc42986b70dbd 0x25ac11f8b728d6f 0x22542258618847f 0x1fd4225874e912b))) (q (q (w 0x1fe422587528feb 0xfcc4878b1292d7 0xfb42b3866d0d56 0x12243aa88ff0cd6) (w 0x22ca1f6c8f90896 0x23e424487f707de 0x115a1f7c60303f6 0x95445982bd0d0e)) (q (w 0xb6c47f81a707de 0xa9430181fb0896 0x227c11f82dd05c6 0x25b4065896b0fea) (w 0x22d444f801f112a 0x23ac4b0886c84ab 0x2c44f88b50a6e 0xfce086843287df)))) (q (q (q (w 0x227a1f6c3ed0195 0x22d400f825510b6 0x25f41e0840684ab 0x95443980bd070e) (w 0x266c21640bd8ee2 0x159e45883bd0783 0x233c12a801f0ed2 0x111c3a8466d84aa)) (q (w 0x7c05e4687900a 0x111c37340bd8cda 0x1dc61de88b08cdb 0x76427b47f791d6) (w 0xef447984fb02b6 0x13de54d815b93ee 0x3408082d50095 0x120435e813d0126))) (q (q (w 0x40409e404b8016 0xcfc32a835b0866 0x13dc2ed8b3b0096 0x95405e87f70172) (w 0x2a740ad404b847e 0x12c197840a8127 0x2f412a801f0fee 0x2f43fb82548097)) (q (w 0xb561ad842c82b7 0x1144197c44d0fd5 0x1a344848a0111fe 0x12062c984d30a02) (w 0x13de3a8844d0fcd 0x2c4a197c32f0ea9 0x10b448784fb8752 0x120428083430d1a))))))) (q (q (q (q (q (q (w 0x134c2c984890a62 0x193a240c32f09ee 0x2adc1a687f7877a 0x226c541848111ee) (w 0x12c12a8481974a 0x29e2025c15b047e 0x12c1b1823f08ba 0x20e45d6404b817a)) (q (w 0xb8c4b78b9d072a 0x56e02588f510e6 0x2eb42b482091669 0x1d5242dc4890b26) (w 0x15da4bec809088e 0xc1c334848704ee 0x134c1f18407080a 0x26941ce8b9f069a))) (q (q (w 0x164c343845102b6 0x21cc3c3896f173a 0x8fc025897d04aa 0x176c4a288f482b7) (w 0x13440db84fd0e7e 0x133c1c388b10092 0x56c1b08935098e 0x12c5ce887312de)) (q (w 0x12611f845d017a 0x164c25c86790a01 0x134c48b8b128097 0x19b442b40bd8b26) (w 0x2ad20adc96f03fa 0x41c2f1423f820a 0x9de45b870684ab 0x19a63fe84490fd9)))) (q (q (q (w 0x1fb2024c2e50091 0x9de22487e504ee 0x1ada336cab7074d 0xe4c02446798b26) (w 0xb745d982da8d6f 0x1ae608386b885b7 0xdfa3fec2c91171 0xd6c1f9437f8d6e)) (q (w 0x1eec22287be86b7 0x203422287ee916f 0x25163fb848c922f 0xe7c1bf86b710e6) (w 0x2562024c2e50092 0xd6e1ad87690796 0xdfe3dd844d0e85 0x54216ac2d513ed))) (q (q (w 0x1f3c3f3836b0342 0x1e3422287908d6f 0x25665d186e28f23 0x266e39384450e55) (w 0x2a6e371844d0da9 0x1da454ecbab13ed 0x21cc18283bd119e 0xe4c1cf8399116a)) (q (w 0xef45c84ab5803e 0x2dce43988b505aa 0x4f41bb80b91681 0x10c0808b3b0996) (w 0xd8c2168433077a 0x22d4467876916e6 0x23a455a801f10e6 0x112c37240b985c6))))) (q (q (q (q (w 0x7f64b581fd10ae 0x115c42bc44b0e85 0x215c3de48cf854a 0x22c41de82b28f7b) (w 0x121c0b748578092 0xb6c14088390906 0x25bc5cf840b05c6 0x12455a832510ae)) (q (w 0x1982140c0b9072a 0x2b8c219814d09a2 0x24044ed877b0a0e 0x233c2dc86210196) (w 0x1ef4152844b0daa 0x22cc17182dd1072 0x164c140889f12d6 0xe1c1ca8ab5003e))) (q (q (w 0x215c05c42818172 0x134415a886085b7 0x161c2c588390cc3 0xb6c4b783d505c6) (w 0xe5455a80490b26 0x2b8a16dc2810172 0xfbc43788950706 0x2ad400f845f0caa)) (q (w 0x2e41c3838d0092 0x215e14082db113e 0x1b342c586610b0d 0x22c4171883910ae) (w 0xa0416d889f12d6 0x2e41ca8ab50b26 0xb6e4ee88b08503 0x198614080b90092)))) (q (q (q (w 0x1a3430181fd0aa9 0x12e4243890911da 0x134c143844f0096 0x225436183430706) (w 0x10c421680cb155e 0x22c41e1886b11d6 0xa04330889f12d6 0x2ad405c8395070e)) (q (w 0x7e1728049003e 0x7c3a0844d0f49 0x2e62c989108093 0xbfc1ad832b10dd) (w 0x29b44fb41fd916a 0x226c2dc84f68503 0xef459d8a9b091a 0x257a226c8b50502))) (q (q (w 0xad428d86618c1e 0x161c2c680e10a5e 0xc141b983770866 0x257a361c227143e) (w 0x2a9c21982b501c2 0x2d0a41cc2ff06e6 0x20e41828889012e 0x147435086090b7a)) (q (w 0x24c3618a8308a2 0xcbc113844d174a 0xea422f84f70092 0x22d414083bd091a) (w 0xc7c19f847a889b 0x123445a81fd060a 0xcac010848483fb 0x7f4336835b1502)))))) (q (q (q (q (q (w 0x123422f85790902 0x22d414083bd1676 0x10ca0fec44d06fe 0xc141b9837714fe) (w 0x37a240c8b5143e 0x2405b828d005a 0xb441678095027a 0xd6c55389a50866)) (q (w 0x2cec24682ff06e6 0x214a016c2cd116a 0x2c4c35080958c4a 0xc1419f85710a5e) (w 0x24c2408a83005a 0x11341bf81fd174a 0xea422f84f7065e 0x2cec54d848d1136))) (q (q (w 0xb645a8281077a 0x10c454e80830ed1 0xef452d840703fb 0xa3645a8399091a) (w 0x296c2038a6b03f9 0x67426541fd916a 0xb361b98377162a 0xc1435086bf1111)) (q (w 0x14c411382cd0d32 0xdfc16f891a85a3 0xcbc47b82d106b7 0xef459d83a90092) (w 0x113645a802d03fa 0x2a041bf809711b1 0x132c02181490562 0xdcc1bb89d1069a)))) (q (q (q (w 0x2a6c226866d156e 0x7f41e583bd1676 0xcbc45a828d1136 0xac62bc802d0092) (w 0x122429a814504e9 0x14740c5820308c6 0x24a428385010a36 0x2d0c30286011202)) (q (w 0x1d6c2688889012e 0x12d42c988f711e6 0x89c59d8a9b116a 0xb32101c32f0092) (w 0x24e213ac3771282 0x25c2b88b430a5e 0x9d41828889067e 0x12419782270406))) (q (q (w 0xef41d4828d1136 0xb41588ba503fa 0xef459d835b116a 0xb645a802d03fa) (w 0x15a2024c48d0125 0x1a3c312884f1292 0x1d02049c5930d2a 0x80e00f844b1276)) (q (w 0x7c3a0844b0f4d 0xa36225875484eb 0x1ef422582030ea9 0x12a101c01f004e) (w 0xb2025c4d308a2 0xac601687710782 0x22cc4fc85310519 0xe34121842c851b))))) (q (q (q (q (w 0x90e016839308be 0xca41c183f31129 0x90c1e2886f059b 0xe4c22f88b1071a) (w 0x2f2197c02d0562 0x12243fd804b0c76 0xb41c9896b07da 0x32c47c828d1166)) (q (w 0xcbc101404b8562 0x23e4459804b0fea 0xb3449b404b8562 0xac44ed8ae30406) (w 0x12c257845d005a 0x22cc016839311f2 0x16e436a404b8562 0x7c01387bd0896))) (q (q (w 0xb7c43b8602817b 0x140434a8625017a 0x10b41c1847b090e 0x25ac26983950b26) (w 0x112c36a42038726 0x8244e0428d8dca 0xcbe2b88487059b 0x164c10183c512c2)) (q (w 0xe5414688b112d6 0x32c22f804b1166 0x80e01683930562 0xd3606585b90f79) (w 0x40c16f81df0c05 0xe4c4b58431069a 0xb44598395051a 0x40e15882030096)))) (q (q (q (w 0x40c1e289611349 0x22c41c9838d0406 0x40e02582b1005a 0x12c08186cd065d) (w 0x22c41c9896b0b26 0xb41ca82b1051a 0x4dc130866e8097 0xfa429783f48207)) (q (w 0x89c081810f00fe 0x9c3de844b0eaa 0x22c44b58275003e 0xe4c47c8395051a) (w 0x1fe218802d0562 0x122416f80930cbd 0xf8c03f82430fea 0xe1c1ca83ef10da))) (q (q (w 0xe4c47c88b112d6 0x1fe01682b10096 0x89c4af860f0a39 0x112c49a8755089e) (w 0x7c01387bd021e 0x45c15480e104ea 0x10cc1d4858b056a 0x21ac366810395c6)) (q (w 0xac4458807f13b6 0x21aa03fc04b005a 0x19542a789db0206 0xac4458804b00fe) (w 0xb41c9838d070e 0x1d0422387a8805b 0x12243bb404b803e 0x25bc26684d3173a))))))))) (q (q (q (q (q (q (q (q (w 0x164c343845f0726 0x23d42988873113e 0x1b7a03fc02d12fa 0x111c3a1410390a6) (w 0x249424141df8f7e 0x21cc1928593132a 0x243c3558933113e 0xacc22783a90a2e)) (q (w 0x23d44be889f099a 0x40a101c02d10e6 0x6d44bf80971686 0x56c39f84c70992) (w 0x2404280850909a2 0x1ad435986250c12 0x12c44f85930ad2 0x80c5ce848908ba))) (q (q (w 0x2e7c298807f072a 0xe4c4b788f512fa 0x1b5203fc02d10e6 0x312081c6e7088e) (w 0x102c2ba802101b6 0xc941ea8abf161a 0x31644f8873003e 0x5a439f82df03bd)) (q (w 0xc1c49582271262 0xf8c2038405012e 0x2e744d284510a5e 0x25f4343845f018a) (w 0x227c4588ab70096 0x2bbc4ba404b90e6 0x11dc4c384c51382 0xf540628571090e)))) (q (q (q (w 0x21cc4b7889f0b26 0x10141c189aa82b7 0x56c22e89a507c6 0xe4c1ca88b10096) (w 0x21cc44f807f156e 0x2104508404b805a 0xf8c2b486ab108a 0x22c42c9886d0a5e)) (q (w 0x1a1c228804b070e 0x13345ce848912fa 0x25bc47a845f113e 0x1fe01688730726) (w 0xe4c03f80c50739 0xb4025887308be 0x161c260898680ff 0x1fc1c984cd07aa))) (q (q (w 0xb4439804b113e 0x13440498500818b 0x122422e8593098e 0x25bc47a80c5173a) (w 0x21cc025807f0726 0xd1434a4093805a 0x162c26882b50a02 0x164c20283e30b0e)) (q (w 0x2e7424480930706 0x25bc45888f5018a 0x21cc025889f0726 0x56c1ce4093805a) (w 0x1fc1c983950126 0xb601688730096 0x12e1e483c10501 0x254340407f805a))))) (q (q (q (q (w 0x26b2049c28d12d6 0x280422780bd055e 0x10b41a1896b0126 0xe5445883c30862) (w 0x22cc45a8393005a 0x1082049c07f0196 0x2abc458409584c2 0x22d405ec393070e)) (q (w 0x1fe016809300fe 0xb41e4886b03f9 0x2e84435409380fe 0x1fc04988b5018b) (w 0xe54081407f805a 0xb32049c07f10e6 0x23d424480930b26 0xefc1598b9d1762))) (q (q (w 0xe4c1c688b112de 0xb403f889f10e6 0x1fe2c9891c805b 0x10cc049c1290059) (w 0x1b742dc87a08197 0x17e445c41038f5e 0x56e016812f1522 0x20c439b894d0f95)) (q (w 0x7f61048bac83bf 0x80e3da87ad0dba 0x4cc121c01f0f62 0x25343e14275805a) (w 0xb4097881d0e5e 0x245c28987fc851b 0xabe17387908553 0x141a06cc2e701b1)))) (q (q (q (w 0x82450e42b18b26 0x22e41778b350c42 0x111440242cd8b26 0x2604166432f8fce) (w 0xb409982c91172 0x141c29a8968868b 0x125c24a856b0a66 0x18844e0884f1202)) (q (w 0x1bd410488530c3e 0x20a43c187dd102e 0x164c0ad83451066 0x20920adc02d0266) (w 0x1904269845300fa 0x122432380b90bbe 0x14021a6c4630ac6 0xd6e2c985691302))) (q (q (w 0x214a1a6c7d70699 0x1cc41bfc209076e 0xede39987390da6 0x2cd21e0c1270861) (w 0xb3405c856307a6 0x101a166c02d0266 0x2a8a1e0c02d0782 0x157412783d588b2)) (q (w 0x1224122808f0186 0x1f4c3b785690556 0x164c21e843f0af6 0x19721f6c917135e) (w 0x25543e787670556 0xfbe4d7853f0a7a 0xf4c3e9876f0555 0x14f429f83ef088a)))))) (q (q (q (q (q (w 0x27da1e9c955135e 0xf521f7c3030786 0x22e457b82770a5e 0xb2405284110412) (w 0x4cc39387071376 0x1124016812f0262 0xf5622487ee84ef 0xfce0a58155111d)) (q (w 0x2022210c2e70059 0x2cd4548882510ce 0x1fa1efc3df0a62 0x1cc439784d30912) (w 0xf7c42682c90bf2 0xb405d8a0a80ff 0x201c21e807e87bf 0xfca223c733105e))) (q (q (w 0x227436943f3829a 0xfca225cb350dea 0x54c4ec43df87be 0x1136170802687e7) (w 0xa4c23dc02d003e 0x12be04984308903 0xf0c4e981091601 0x1762260c02d003e)) (q (w 0x1eea27bc02d063e 0x1643e787671446 0x4ac3c8840b060e 0x7c4d982e105ce) (w 0xb40998959115e 0x1fac22288088a03 0x16431a82a2888b 0x160a299c2bb034e)))) (q (q (q (w 0x14d641785f91522 0x2a42225c44b0de5 0x5341f9453d83fa 0x14fe0838a6087e7) (w 0x1c9a1eac3d50ffd 0x1faa2aec7290892 0xb22c1c7fb0892 0xb2405c45d985c2)) (q (w 0x180e05289d68c03 0x2132302cb0f106d 0xa2307c5710a5e 0xa606a80d7011e) (w 0x7c3d384490f49 0x1c1c22487088c6b 0xb41938a9e8c77 0x27544d18528864f))) (q (q (w 0x242c3d0465f8aea 0x1eea336c7af0e42 0x9c22480a5138a 0xb84337c635003e) (w 0x1a1e09584068d03 0xb8445b468f877e 0x186c30585330d2b 0x266c21087911562)) (q (w 0xb41d28959025e 0x2a3401646b5935e 0x22dc29987908d7f 0x186c30582e105ce) (w 0x4cc4cd895910a6 0x1ad40168955025e 0x4c40164533865e 0x19144878a928d6b))))) (q (q (q (q (w 0x1f4c3b785b10c36 0x28c07680eb05de 0x27144a682bb0136 0x1b0e1498593044e) (w 0x2344372c3bf0c9d 0x154c14785768e13 0x154e4ff8a47093a 0x30c22886c30d29)) (q (w 0x1c2422f84450aa6 0xdfc4aa848d07b2 0x2564097899b065e 0x1ad44da802d0266) (w 0x7c4d988af0a66 0x150c59280688d2b 0x2c9451e85908e53 0x1cfe00f848d0a9e))) (q (q (w 0xa3c394845f148d 0x15dc1d3837716ae 0x256410489c1090e 0x245c39f89550266) (w 0x14cc35a85930d2a 0x193a3b4c01f005a 0x14bc3b480c309f6 0x186c243890f0ae2)) (q (w 0x255410488531382 0x245c39484450e7e 0x1ad409989590d2a 0x22bc01685930a66) (w 0x245a27dc01f065e 0x1ad454a872906fe 0xe844aa89590a66 0x22bc19784fb073e)))) (q (q (q (w 0x7f440c432f803e 0xe4c223882c83fb 0x209a223c32f072a 0x27044e5837f00fe) (w 0x164c223844b0412 0x1fe19783950726 0x272c1bf81fd104d 0x7f62c982091382)) (q (w 0x112e016812b1769 0x10f436944fb865e 0x1fc0fe86e70dea 0xe54016812f088e) (w 0x13ec22f84cd065e 0x1b0a03fc32f0726 0x1ccc3e3844788a2 0x20ac3d888231036))) (q (q (w 0x4bc1978393003e 0x3b414644fb805a 0x4bc401872f0f86 0x111c3e5428d805a) (w 0x279c24488270e6e 0xa3427d802d025e 0x1b4c22386de8a67 0x270410486ed0de2)) (q (w 0xe542c9828d0a66 0x13ec016812f065e 0xe5400f84fb0406 0x3b44a64203865e) (w 0x1c2c38087150dee 0xf642ec82030e06 0xe4c05e845f099a 0x7c03f86b5065e))))))) (q (q (q (q (q (q (w 0xcbc458802d025e 0xb9c588407f8902 0xb400f82db08be 0xb2101c32f064e) (w 0x80c4d283e30d0e 0x1fc4588393071a 0xa0203fc481065e 0x1fc101c48d077a)) (q (w 0xf2416a83de85b7 0x28c028432780fe 0x12640c388bd0136 0x11041b586310cea) (w 0x14d420a84130ad2 0x232c427815b1522 0x1c4c4fd861d0c3e 0x1f6440887330bf2))) (q (q (w 0x1fa43d8882d0ef2 0x4c4097859305b6 0xc9c234801f005a 0x80c37740518d7e) (w 0xb403f813300a2 0x1fc569832680a3 0xc9e1cf894485b7 0x227430d844111b9)) (q (w 0x27ec22884150826 0x20ac40d815b1522 0x1f6440887330e26 0x10640288327105a) (w 0x4c409783eb00fe 0x208a028c2db005a 0x14603f80510406 0x80e03f83c90501)))) (q (q (q (w 0x20bc24683bd0781 0x1f22028c07f00a2 0xb6e37888250b72 0x137c269843f0699) (w 0xd14166862f092a 0xb2403f841906b6 0xb4099812f076e 0xdfc37942cd89fe)) (q (w 0xb6c1668827064f 0x1874465861b121e 0x1884480861f109e 0x4cc09783b713f6) (w 0xb417084ff005a 0x2092166c05107d6 0x1b7a197c6f106fe 0x16042aa82bd0412))) (q (q (w 0x1ab435988cb1202 0x134c2c985310ad6 0x80c1664327864e 0x87c1618b5a859b) (w 0x135c26a86310b66 0x240424b85630a0e 0x104c30e86211382 0x56c42984150412)) (q (w 0x4cc39c87190dea 0xb42c9812f0262 0x1f743c1882909fe 0x7c3db8833102e) (w 0x14410182cd106a 0xf241de804880a3 0x12603f80510502 0x126024856700fd))))) (q (q (q (q (w 0xdcc1d385530609 0x193c2038127085e 0x4cc35a8567003e 0xaf45854051805a) (w 0xdcc06541278dbe 0x2adc02883bd060a 0x12403f804b08be 0x146095802c8097)) (q (w 0xa3c35f84b10aed 0x97c16b815702a6 0x1ae4084858d0b0e 0x264c32a843306ee) (w 0x8d41e580511112 0x4cc025873f0502 0x1242b386b5025e 0x12603f802d003e))) (q (q (w 0x18ea025c93b0f75 0x4bc098855d0d02 0xb424683ef0b06 0x26ea028c04900fe) (w 0x26e4016813306fe 0x32e0248051137e 0x161c29789970899 0x213c480850709a2)) (q (w 0x214c104861f0c42 0x4c4099863b1376 0x19a4016801f0b26 0x32c1ea8051137e) (w 0x69c06c40518092 0x1302065c38d005a 0x184433f84bf089e 0x1ccc16080cb0546)))) (q (q (q (w 0x38408480fd0f8e 0xf0c21684310686 0xdec471823f1046 0x1fc1c3838d060a) (w 0x3660288393005a 0x20ac49d82e10f8d 0xdec01688e301b2 0x1ec441680490ff2)) (q (w 0x3660288393003e 0x10c411381090f8d 0x20ac29783e307ea 0xc1406c80bd10da) (w 0x7c3fc882d0f62 0xe1c024807f005a 0x366028838d0726 0xcbc193893b0f89))) (q (q (w 0x9c06c8051072a 0x1b420a9c01f0092 0x32c496415b86fe 0x10c4070837f0dbe) (w 0xe1c18283950786 0x57c55d40cb871a 0x5bc595862d090e 0x22c410481fd047e)) (q (w 0x32c37687c50e22 0x14412a80d9072a 0x124013807f005a 0xdfc36e40cb803e) (w 0xe5400f80cb0f5e 0x32e35a80d900a2 0x54c0d8893b065d 0x9c06c8051072a)))))) (q (q (q (q (q (w 0x1eba0a9c01f0092 0x54c1978231064e 0x1441ca8049003e 0xb409880cb01b2) (w 0x209c1bf80d88197 0x1441ca80cb0de6 0xca451989c08197 0x164c10481fd1656)) (q (w 0x22a41ca86f501b2 0x1fc12a88b1047e 0x124013802d00a2 0x1c6400f80cb0f6e) (w 0xb8401681310196 0xfc45a140cb805a 0x15ac38087150e06 0x54e00f8593132e))) (q (q (w 0x213c0a981df0f69 0x9c30d861f0bfe 0x4c407081090cf2 0x14bc1f18431025e) (w 0x32c43688b1017a 0xe1c1c9839501b2 0x1fc016801f00a2 0x29458540518092)) (q (w 0x1c4c3e385f91056 0xb4097801f0f62 0x3660ad87108197 0x8241bf8b6b0c05) (w 0x9c06c80a5024e 0xb6c081801f0092 0x2944e240d9803e 0x1c643e688330e72)))) (q (q (q (w 0x4bc06580d90f6e 0x7c0248027005a 0x1fc1f7848c8197 0x26ec1f78b3a81b3) (w 0x1fc06c89bf06fe 0x160a06cc0491372 0x29415e80d91616 0x18d431d83d50f76)) (q (w 0x7c02480270892 0x22c41e184ae81b3 0xe4c065407f80fe 0xb8406c807f072a) (w 0x1ca42c1407f805a 0x7c097855d0cde 0x18ec03f8051005a 0xe3432a40498092))) (q (q (w 0x14602883870726 0x1fc02885d90091 0x160a024c02d0262 0x12a028c55d0cde) (w 0x9c33485830892 0x12e00f863507aa 0xac41f683d31751 0x12424689550412)) (q (w 0x213c30e88b7057a 0x27ec31089010c3e 0x4cc4ac89171336 0x22bc016868f005a) (w 0x1a6203fc02d025e 0x1194220890f0836 0x2ea430d809b082a 0x27ec4e282a90c02))))) (q (q (q (q (w 0x144c48b82931336 0x7c4d98445044e 0x26bc016812f116e 0x93a03fc9b500fe) (w 0x291a047c08f043a 0x1db424580c308b2 0x151c1478183011e 0x15c421e857b087e)) (q (w 0x1614270860f0aee 0x197410482b1090e 0x2564097899b0092 0x1874465802d0266) (w 0x164c17786211202 0x7c4d989b5057a 0xe7c384848c811f 0x23e457808f12aa))) (q (q (w 0x14742298169055d 0x101c2d883a90cce 0x28c075813f0fa6 0x2c6c36280970136) (w 0x11141138b0b129a 0x17fc305890f011e 0xaf4177899b0c36 0x26cc45b807f025e)) (q (w 0x164c48b89b5115e 0x12425a802d003e 0xd8c56983de80ff 0x26fa047c04912e2) (w 0x22fc13b83c3091a 0xaf433486350092 0x185430d852f0c16 0x32e334841113f6)))) (q (q (q (w 0x157206cc12f0059 0x1eec1ea80d90196 0x1fc04780270892 0x1fc047863b003e) (w 0x1ec4168882a811f 0x32e024848d003e 0x13dc04989d10609 0x2072049c3bd0092)) (q (w 0x4cc065885b05a2 0xbbc30f884f005a 0xef41d48593057a 0x32e02483c10126) (w 0x89c58d846b0a39 0x20c439b882d0cba 0x9d4065881f0de6 0xea41de848d0126))) (q (q (w 0x23c025807f0782 0x17fc0168133025e 0xaf4177861b121e 0x34403740cb8b26) (w 0x138c13681ff0396 0x1f4229885b08d6 0x191c2b485df0c82 0x243c42785c506e2)) (q (w 0x2e420984150bfe 0x186c30f8621114a 0xb244fd8531158a 0x1ee436f87230f92) (w 0x32c3e587a10f82 0x106402484b50b26 0x23c02583eb00fe 0xb4099812f003e)))))))) (q (q (q (q (q (q (w 0x123429e845280df 0xef4333851b0a3a 0x10c42d8890f0752 0x28c07080eb0c36) (w 0x2c2c4a682ef0136 0x1f3441982bb044e 0x1e0c3ee86f50e72 0x4cc03788350f6e)) (q (w 0x12d40168593025e 0x23c025807f0092 0x294434c404b803e 0x186c4a1890f01c2) (w 0xaf409782ef0dee 0x89c38b802d0b26 0x1c0c38a801f0e02 0x1fc047804b0e32))) (q (q (w 0x1be1e483c08097 0x10fc31883390051 0x61c270860f0b66 0x19742838585090e) (w 0x187446585930412 0x1884480861f0b8e 0xf0c07c402993f6 0x26ec01489bf091a)) (q (w 0x1bc06c855d0266 0x2be4581821d005a 0x1f3c3f18635014a 0x157416084490ece) (w 0x1eec31d806f01b2 0x1bc1ea80270892 0xa6025807f003e 0x24c01583bd154d)))) (q (q (q (w 0xb455b812f0782 0xac09780508057 0xa4015863b005a 0xb4170807f0096) (w 0x21aa015c44b0053 0x314149404b8786 0x12400f802b004e 0x6cc483402b8052)) (q (w 0x11742b784cf098e 0x4ac20583250706 0xe4c024802d0842 0xa4c013802b0052) (w 0x5a4146406f803e 0x2b8c56683f280fb 0xd743bd845d04aa 0x124016802b00de))) (q (q (w 0x17640148393070e 0xae0ce8b848053 0xa601681310051 0x264c037c377098d) (w 0x12422c83bf060a 0x223203fc889080e 0x28c075813f05f6 0x253458d851d0136)) (q (w 0x1fc22289c5044e 0xea430d85ff121e 0x1e4420380c3052a 0xb9c0958501116e) (w 0x4cc4cd895905c2 0x12d40168593025e 0x7c4d988af0092 0x2cca047c6b5136a))))) (q (q (q (q (w 0x1232049c08f16f6 0x12404dc94b0a92 0x4b403f40a38052 0xb41e480930862) (w 0x27c4473407f811e 0x2bec243815f16c6 0x7ec22480a51382 0x18ec4df8027137a)) (q (w 0xb84173807f0c6a 0xb400f85930146 0xef44c9407f8092 0x4a409583c10866) (w 0x4c403f4093805a 0x14431d407f805a 0x36401682e10126 0xb4098807f011e))) (q (q (w 0x7c226844b00a3 0x90a00fc293005a 0x1fe02883950726 0x133c03e82b50055) (w 0x11742ed807f0b16 0x25fc2038b1d07c6 0x2bc45889750256 0xb42c982e105ce)) (q (w 0xe4c1c380490052 0x7c028838d072a 0x266200fc29308f6 0x124028801f06ba) (w 0x15c369401f805a 0xae00f88988053 0x2122016c13916b1 0x12600f82ef013e)))) (q (q (q (w 0x1af2028c01f110d 0x824376407d8956 0x7c0338a0480ff 0x24e0b2826c811f) (w 0x28e2b884750a4d 0x1fb2057c067006d 0x167c40540b98b3e 0x2be00f80ae8187)) (q (w 0x2162062c3211101 0x139c51d40cb803e 0x3665b882a081a3 0x1d22081c01f1095) (w 0x166c40641098b36 0x85410b858e824f 0x4b60b9854a8253 0x1ec20a9c59b0661))) (q (q (w 0x2a5a0adc81b02d2 0x7c4d8416f8b3e 0x61e16f878c82e7 0x234a0d9c4e70b19) (w 0x2bc413641cb94ca 0x77e312860905e6 0xfe2092c01f0249 0x7c21141fd803e)) (q (w 0x85600f83fe8407 0xfea10bc01f0801 0x7c214421d803e 0x8d600f83808463) (w 0x281a11fc01f0f25 0x7c52b4243803e 0x95600f8594849f 0x28a212fc01f1155)))))) (q (q (q (q (w 0x7c43c4275803e 0xa0600f862884ef 0x662146c01f0631 0x7c5264199803e) (w 0xa5600f8a348527 0x141201bc01f006d 0x7c21242a9803e 0x10600f8040855f)) (q (w 0xc22158c01f0eb9 0x7c51642cd803e 0xb6e00f8a2a85a3 0x482184c01f0d21) (w 0x7c2eb4121803e 0xc9e00f86ce8633 0x195a0d2c01f0349 0x7c31e432f803e))) (q (q (w 0xd1600f8a148663 0x258a1a6c01f13d9 0x7c434435b803e 0xe0600f849a86ff) (w 0x289a1dbc01f0f01 0x7c42e43c1803e 0xf4e1718036803f 0xf56565859b1065)) (q (w 0x1d021efca430429 0x1ffa04acb79012a 0x166c3db43ed8b36 0xfd62cd871887e3) (w 0x1fba1fcc59b1041 0x166c3ac43fb8b36 0xfc414483f487ff 0xa2200c0b10142)))) (q (q (w 0x85c32883911206 0x4f406e83e90752 0x174031841e8053 0x192c09286cb1076) (w 0x19341c8860910ca 0xfa41d482170ca2 0x4dc147824504b6 0xffc18683f10052)) (w 0x53 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,1080962878159519856),(8,657604719695413264),(15,139096811839576),(19,117660227911766),(20,12656132973589856730455805508529417104411243291683768182104086),(21,1048636),(22,837755847655768095),(23,1049431081818857606),(27,1425454),(28,777516413555760094553181634604),(29,8670987648569691291822),(31,118210789040295),(32,4722884455657577693222),(36,4722636729085937795097),(37,1094503916765880527),(40,8389091376),(52,139104933011644),(53,921139219441970303187357696050),(54,11843327642267988451354),(55,129207784546506),(57,129206173704365),(62,136905372393641),(63,1053921485226065969),(64,1693419988130340967),(68,133605830647955),(71,12281569311),(72,623996742166823858300951838766),(73,1396172513025007638),(74,963870386419859479),(77,139104530342123),(81,9187577560622601748679),(87,11677589535),(92,136353267327054),(94,139104530284751),(97,136354072633434),(98,118210990121095),(100,963870386419859607),(101,3383424),(104,1139543212648112304),(105,1666466566462398514),(108,94906506713487256108621874),(116,12765709898993713274909),(119,117570471193471488694116358),(124,14698561695),(125,1825612478804273427332050008104978),(129,8590426160),(132,1135020365459759151),(138,8707921672962785788108),(144,68727060521007),(145,963849490866495535),(146,157232243359766),(147,138553095888986),(148,8892168412026620747834),(150,1121523314097250473),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(168,14905419600110310195234),(169,16913399937),(170,99515601338502),(173,8855473083357954695207),(174,16174973073),(176,111829881547431942942285874),(181,2089335797133173826439968242941962),(183,1117005966950277167),(184,10847144907794660253702),(185,991280),(186,69823804974949733793865862),(189,626472924403067052012930293960),(191,307042983687456028022492430370),(192,1035927981128999046),(195,113262247657518),(198,1044962120431968425),(201,891425031574052344718489354278),(202,139104933011625),(204,38690090862199362336251929),(207,13429788193594314154028),(210,7583793199),(213,163425616307353245215308726278),(214,10994736874783114616842),(216,9150422813659485626426),(217,139104396075196),(220,1058470170803527819),(221,8707921672960638042284),(222,136905507086567),(229,9335174031206992150696),(230,98967926169768),(232,136355549880488),(234,4665422206396500108919018169270406),(235,33067857343278268256500813882572209388418291269666),(237,117570471175457090184601610),(239,15975668591234340282390),(243,1360149213027319846),(245,10884029392041627942946),(254,1540279456911474758),(257,1558296054712647754),(261,2271877479334687806636249575604240),(263,487304290122605574901487157182466651111458),(266,1540279456911376406),(267,1540278906820018198),(268,1080963428250878096),(270,1540279456911474710),(278,11289920813158069854226),(279,11289920815357093109778),(280,1558295504352788506),(281,134704335896755),(282,183623744045126),(283,1049465171444646094),(286,837769598330101906),(287,68727597850712),(288,1103514962096447634),(289,1288061931101593622),(294,14362796118),(295,70372435574806),(296,9187577560622870315190),(298,3539072),(303,3440768),(304,711652309847171095),(307,117657475874902),(312,1099011913835552923),(313,16174530607),(314,3408000),(315,3506304),(316,247607957051781782249547227154),(320,3473536),(323,1094498968963309715),(326,100957333674372041009610824),(328,136351858475181),(329,576493191252230170),(330,70370824765462),(331,1094498968695120058),(334,4125806661722910743014263376384913609589063714),(338,14362820694),(340,68723436568618),(341,2535600816102142132265419658395682),(343,12765561280206010277917),(344,576524531696156754),(345,127008023134415),(351,9335174031210683621558),(357,2515266397298923014271456770277404),(358,1288059732078313497),(360,576529479565672540),(361,1139514620849135674),(362,1053962723422486667),(364,1058472916629209118),(365,563016481593065532),(374,16173621279),(382,14499591248083033849922),(388,68727060914224),(391,139103992914077),(394,12027664488512367419398),(395,14462706763836066160646),(396,562999985160183839),(403,8121098287),(407,4722884429816101527578),(408,576527280341049432),(411,4722848401019082522671),(414,139103993176252),(416,1089950282311917599),(418,4722929496602325114972),(422,10552519480646496935958),(424,12175256455500821782538),(425,130306826453197),(427,9187577560622870315189),(429,86446239720610822038478870),(435,73148646149317541506957516),(437,14942313105852063088706),(442,129207784546474),(444,927841588460568607),(446,139104932995308),(447,510087517066062512721049673750),(448,188030850195478),(453,14228775057),(455,16174973135),(456,3547423),(462,1139547611030405327),(469,15089999657227509891106),(475,8590319633),(476,12470512451469814947858),(477,12470512453668838203410),(480,576510784042164246),(489,1499182),(490,1121529364296507506),(495,1932092624492609558),(502,138552827453526),(503,1094503367010066638),(504,138550679969846),(505,9298240006262598221958),(506,138548666703896),(508,138553901195366),(509,138552290582606),(510,1058472370632253579),(511,138549069357086),(512,76171513947507200765452311),(523,297135835857880420980431011864),(526,1139544862318100653),(527,282270278373146871828672757766),(531,12765628834750780792858),(538,14228742344),(539,113261375897744),(545,12618090910408166268950),(554,194621209395299),(555,175930249535536),(557,15705358563),(558,16242229475),(559,16242262243),(582,1974484),(583,2454431560583041301546289728946210),(585,1134993977180651567),(595,175930450714641),(596,1139547611366039785),(598,549957784193497929607120731413282958934050),(603,16980025523),(614,9150666051479267893455),(621,391843407506694170),(622,108202661326189092844003375),(625,277331515939597768003812868140),(626,13429788193594314162220),(632,1080994216120123573),(636,1544798451580813394),(641,14942159963120948469778),(655,139102516830396),(656,139104530112700),(657,9187573052623585460403),(658,1080950781652107311),(667,1089991520709894349),(668,1134986279256449055),(669,702640709861367836),(671,129207314407563),(672,104576695600647841765384221),(678,932345190101205023),(681,75264524642109967161540760),(683,9335169527061702738093),(684,9150688575523980214422),(685,1135041812513841332),(694,1117005965338992671),(695,8670987639222433071242),(697,1504261105521385542),(703,98968060395688),(711,837768498281513018),(721,14351864145614343323654),(722,1035945575932575878),(723,14499438098204019736582),(724,1089957978893312047),(725,14315123789751604543522),(726,2312442300355490579888528234397714),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(730,35063091988392191936053318),(731,3449143),(733,3514655),(734,3547451),(735,139104396075189),(736,576487143736950822),(737,193138595101796551330933850118),(740,98967590625448),(741,3547417),(742,139104932503705),(743,3383583),(749,1139547611030405333),(750,14794739135668052885538),(752,3187015),(753,120410416038027),(754,3186983),(756,247605539200129040543652315146),(758,9335169524304802873450),(759,1080977170870698031),(760,1062978719373934731),(761,3547439),(762,921139219441970303187357958226),(763,3186995),(766,14647165200672710262850),(767,3383607),(770,8966158071747718054092),(771,927843788423381039),(772,3547447),(773,3383611),(774,3416379),(777,2842939),(779,927843781712404511),(780,711649014735487006),(785,129207314800794),(786,3547457),(787,1080944184179867760),(789,1116991675178483832),(792,15052993570294320398402),(793,1288077325875011610),(799,3514703),(800,3187027),(804,1914089222441812010),(805,1288079525166702614),(807,1035946125889749192),(809,136905372786872),(810,9335174029561348849864),(812,12617969311018801094687),(813,3514715),(815,9187577560622265974936),(816,13688002049638943612954),(817,104576695564619044209549341),(818,8043744286519219970071),(821,9298275992726473170974),(822,6369256027706776000641441565368346),(829,3416427),(830,134702188298408),(831,3481963),(835,14430126239),(837,175930250043445),(841,15089887040847741206545),(843,6863008500583537827867),(845,35063092006408789468790858),(852,1414199006430904346),(855,118211393020039),(856,5387097863744825712671),(859,2609467597515479623713346385846942370609037346),(861,21475860539),(864,576529479565533213),(866,11585118278274758623261),(867,139104530301141),(868,2028466290842674116885172300431366),(869,1396163716932059167),(870,1103511116020621519),(876,175930450862109),(877,1139547610761756872),(882,8966153565948933161160),(894,684627416971264024),(900,75264598474116210959696072),(926,13208332681419566997542),(941,9335169527061300281544),(944,819735405792378934),(946,810742502202261534),(949,9298280511173198815356),(952,120410953375951),(957,76171182131347190535807180),(962,120406859243667),(963,1089990971021189321),(964,1085496717980852429),(970,15089945614031377539106),(971,13208413748962376736809),(972,74962367014719950362837190),(974,1117005969567449119),(975,116009685147786),(1017,108203104088588605979025455),(1019,8486488680436583743688),(1054,196819561537571),(1055,13893189833),(1057,139104932921557),(1059,2629919),(1062,68727262117948),(1063,3449209),(1064,931005871798895159291025457210),(1066,1094503917638443206),(1071,11437508310083813433366),(1073,8855491099955487432747),(1074,3481959),(1077,129207314825423),(1078,1139544862251368652),(1080,1058466323385409671),(1082,11142297321521979711530),(1083,21475762223),(1085,1080949679992578107),(1086,11806898077663377440827),(1087,1441220604195102737),(1089,120410416398475),(1090,4722848418613416312911),(1092,14430052502),(1093,1085493968262193286),(1095,9298276039463032750258),(1096,837756402579759239),(1097,139104932520117),(1099,3481935),(1102,68727262117917),(1104,76171292834334579537576138),(1105,2580767),(1107,11585118260681968443421),(1108,1134987379708313724),(1110,120410416455834),(1112,1736911),(1117,2629943),(1120,3449175),(1121,2810143),(1122,3383639),(1123,1414162721943052317),(1124,2547999),(1125,3416445),(1126,139104933011640),(1128,1121529914053157077),(1130,1094504467595583658),(1131,3416411),(1133,136350046101534),(1135,139104932995256),(1136,136353804197974),(1138,139104933011688),(1139,73450914556265487358607560),(1141,120410617798795),(1143,138548934582331),(1144,136905372827817),(1145,1139547061408858324),(1149,1139547611097555113),(1150,8633787858466026315806),(1151,8929278060856559296542),(1154,139103993151661),(1158,3449203),(1160,576529479565672508),(1161,13208386729564038815782),(1162,708163969013848120577982390350),(1164,616564261504849560192244039702),(1167,576493741612089370),(1168,2028404386284037923462673126735878),(1169,2028404384168011861222355525255174),(1171,576493741612023834),(1172,3416435),(1175,13208332681418425950255),(1178,129207784136843),(1179,129207314800838),(1182,76473450479738993235148974),(1183,1139543212648317098),(1187,16980541501),(1189,139104597450987),(1191,13651108582383788974135),(1192,9298140900131283918875),(1193,8670956118424497135763),(1195,16980082805),(1197,32644945066126123295170586),(1198,16980476085),(1200,1103514963975757970),(1202,16979435581),(1203,8523413693231168536710),(1206,129207314800787),(1208,133605361377482),(1209,139104932765884),(1210,131953073455153),(1211,131951059410991),(1212,1094503917571063974),(1213,98967590600871),(1217,9150666051479267508390),(1218,3449191),(1219,127008023109834),(1220,1121529913046376658),(1221,118211594117267),(1222,851282596235452572),(1223,968389382498336903),(1224,14228750535),(1225,118211728728214),(1226,118210788909194),(1230,711652307162562577),(1231,3837386676579804241942),(1232,1116971880478793759),(1234,1121530463741853896),(1235,1914089222441615402),(1236,1117005966950203423),(1238,133605831123122),(1243,16980475965),(1248,70376328331312),(1249,113260302041135),(1251,927820693310398495),(1252,1139543212648366256),(1254,129207314800841),(1255,133605361377430),(1256,129207314784410),(1257,133605361361050),(1258,16712106153),(1263,1288077324264357913),(1264,1094498968359362743),(1265,124807925784691),(1266,2842911),(1268,1139544858627047580),(1269,1657395039200706577),(1271,15906537672),(1272,15503794342),(1273,1099011915513651410),(1274,16980541613),(1275,1053962723422486732),(1278,131955691208861),(1279,136905574195431),(1280,13356005721448725102666),(1281,139104933011692),(1284,8560329705972183711912),(1286,1139539913509396685),(1287,1139539913509298381),(1288,13208413754460270772294),(1289,117109666349102),(1291,1089998118048161993),(1292,7302553858654636807934968194465862),(1293,1085494518957662409),(1295,1121523315976626377),(1296,1085494518957400233),(1298,12507189738243388162054),(1303,10551947485560669921311),(1304,76473450479738995181469900),(1307,27649900592),(1308,127008023060630),(1310,136905574195437),(1311,13355924648408021327914),(1312,133605092925590),(1313,3514711),(1314,8670987639219748421766),(1315,136904701657257),(1316,851282596369686674),(1317,76171477315286115515269330),(1319,1094504467595583690),(1321,1121528264047263861),(1322,1139544311555875029),(1324,14697521179),(1325,14430126215),(1326,9335137999114055860430),(1327,9187577560622870356153),(1329,6715326496793754263686),(1330,124806650757288),(1331,8560329705974331457736),(1332,1040455772629557383),(1335,133605361377485),(1336,129207314391179),(1337,1085496717980950733),(1338,14429634631),(1339,1630361895557636173),(1340,1058470171944501387),(1341,129207784661131),(1342,127008761258150),(1346,14430126281),(1347,1089991520709935306),(1348,1090000317138518221),(1349,1974473),(1351,8486466158036507517062),(1356,14698102859),(1358,986403780941152395),(1360,1139547061408899277),(1362,1121523315976560841),(1364,10552523946314583957535),(1365,247606446115881703097323814922),(1366,175930451402811),(1367,9335147007963584700620),(1368,175929981001745),(1369,127007486197895),(1372,13355924648406880313355),(1374,1044962121035997319),(1376,1414162721406165018),(1377,13872528070710125273191),(1379,130304208887976),(1380,11585046203638290464813),(1381,16980582641),(1383,118211392749703),(1384,1094503917571096746),(1386,14315123789751940145186),(1387,122407096840658888262115334),(1388,14905419600110645796898),(1389,819734302320672799),(1390,819754099772031030),(1391,1044962120431968431),(1392,9150269686874108518416),(1393,14698496147),(1394,1044962122311000233),(1395,563016481593032763),(1396,1053962173465280650),(1397,9150548933144977547322),(1398,16711753912),(1401,1878064824006230066),(1402,13651113095330338922551),(1405,576490992094724118),(1406,98416425255046),(1407,9298240006267967250602),(1408,8966135548799832473746),(1410,1094498968963571890),(1411,73450582456316567458594962),(1412,8523413684433464967302),(1414,1040455773166624934),(1416,69823804979453883109982342),(1419,111829918476942290041921591),(1420,1878064824006098994),(1421,1396179110363324454),(1422,127008023109782),(1423,15052930516600733884422),(1424,128107534688406),(1425,1080943082922958879),(1426,1121530460318908568),(1427,1094495119666118810),(1428,1121528813870399654),(1430,7600896314770914394139),(1431,8855274911783164182555),(1432,1085496717980573866),(1433,8966153568148090634440),(1435,8486321992267675230262),(1436,7933045807683017572498),(1437,1736849),(1438,1040418382992457758),(1439,1085496717980590253),(1441,1396179110363324438),(1442,127558852821193),(1443,134705611301043),(1444,1121528814205984944),(1445,7490215850328657715346),(1446,139104933028081),(1447,9335174030106943537182),(1448,139104932765865),(1449,16980582581),(1450,1139544862318485692),(1452,837748700830187551),(1454,57125729955436995786694682),(1455,13355929156955920621615),(1456,927840490828922958),(1457,8486430115490425069607),(1458,139104395829436),(1459,981870484633411611),(1460,1121523315976298665),(1462,963853886832238615),(1463,8633913996085943459883),(1464,711654509138894875),(1466,6862891406993494630427),(1467,7896044219949998620695),(1470,133605361377434),(1471,1139544310817661106),(1472,1396163716931960863),(1473,120410080518283),(1475,1441222257086529583),(1476,11437247068317056942099),(1478,92487031332919954129707026),(1479,16644964481),(1481,9187406391946964574286),(1482,963857191340261423),(1483,963865988373282902),(1484,10847144907794660253719),(1485,851282596570955932),(1491,27649876027),(1495,9335137998015349260457),(1498,133605092876438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2206ec64b16b1 0xecc2078461002e 0x20f42368471046a 0x261444b8217042a) (w 0x3742e985d51182 0xa414482dd07ea 0x27541ec83ff0802 0x15142b884870aea)) (q (w 0xb9c01b4029861a 0xfc4052899f01bb 0xa409883f505ca 0xc342b883a5090e) (w 0xfb41fd88d107f2 0x1c242a28a3d1406 0xf5424683010726 0xf0c13884308053))) (q (q (w 0x280c2ba8029024e 0xf542468545147a 0x49e46182168053 0x452122c59b0de9) (w 0xaba12dc3990a16 0x192c5ba42718c26 0x15401b42af824a 0xf5616f80368767)) (q (w 0x3721f6c25d051d 0x2e1c1e9405980b2 0xfd602a83d287e3 0x31a109c2130681) (w 0x27fa1a0c0050016 0x1c409243f98a9e 0xa4a038c09901aa 0x167c00f4401834e)))) (q (q (q (w 0x106e3308b16803f 0x54a210c9e50461 0x42401b44238726 0x108c02b83fa8213) (w 0x9160a983a5048a 0x9141ff82e70211 0x4260a983a50846 0x1f2a0a9cb250b15)) (q (w 0x167c41842458b3e 0xffe16f83b287f7 0x3a211c393171d 0xb9409e44258b42) (w 0x108c2a785750512 0xe341c383050212 0x153c09881528853 0xe1c18281090846))) (q (q (w 0x13bc0074153871a 0x21b42c389d50b9a 0x54c09e81090a9e 0xe1c18284230852) (w 0x3e1c985a1071a 0x4dc2a78b2512e5 0xc3c32a41538212 0x15d40a98285084a)) (q (w 0x108c2a7800f13aa 0xe341c383050212 0x167c413400f8726 0x4bc2cf873682a7) (w 0xa1607680f711b6 0x3a187c5a10ea5 0x2943da400f872a 0x256a211c59f0e2e))))) (q (q (q (q (w 0x1ed2214c245050a 0x167c40f443f8b3e 0x111617082448883 0x1fa2223c4f903f9) (w 0xc3a224c00f0b42 0x1bba187c5a11646 0x16618785a100b2 0x195412c84ef0849)) (q (w 0x2e3c084858b0b0e 0x2cec2a7857513aa 0x2e3c08483a10736 0x1a1c152405980b2) (w 0xc3e1d883a905c2 0x11121cdc2370ae1 0x5bc01b43a1850a 0xa4007813305ce))) (q (q (w 0x30a014c059061e 0x2b2c08440f981f2 0x1641d4802901f2 0x210c24680588053) (w 0x42402c850b02df 0x5be0b78108861f 0xc3c0b784a90b0d 0x299a0b7c10900b2)) (q (w 0x10a2187c00f07d6 0x5bc173803705c2 0x54c26882b50696 0x1644a585870b16) (w 0x10960b780c30212 0x1a7c32d83a10461 0x54c1a584510a2e 0x3c234845d1462)))) (q (q (q (w 0x1642888aa10052 0x14bc0b780c30212 0x5bc1d04429884a 0xe8420d84448743) (w 0x10fc297858d056a 0x10940b780c305ca 0x142c18743a18212 0x117c21484410742)) (q (w 0x1641cf816f0a22 0xe8434388e08743 0x109402c848d07c6 0x2d0c22243a182de) (w 0x182434388e10846 0x28c422785170d42 0x10fc24683a107c6 0x4c4014800f05ca))) (q (q (w 0x1640b785111542 0xe86212852f0212 0xbf443286731431 0xce417b83470d3a) (w 0x1a6c28b84630aca 0x114418685b5088e 0x12ec0f280dc85fb 0xc34432867f08e6)) (q (w 0x1a9c34982ea83cb 0x50c12486f30bea 0x1a740fe851d0ac2 0x119c0f286210c9a) (w 0x15e4186845105fa 0x5bc099802909fe 0x1102014c10900b2 0x13442858029061e)))))) (q (q (q (q (q (w 0x238415a815308be 0xef42c5894b0b0e 0x12341cf83d907c6 0x14441d0841901f2) (w 0xa6084805902de 0x162c142834b16b9 0x79649e81b281f3 0x152406184d101f1)) (q (w 0x42400783ef0d8e 0x5bc0a9802907f6 0xb9c02c8037091a 0x26c170816f048a) (w 0x1640b7802907f6 0x167c4d040298212 0x16401488db074a 0x139c0bd402982de))) (q (q (w 0x291c47d845e80b3 0x1232061c4ab11ca 0xdf408440f987f2 0xa4224800f0172) (w 0x2e4246854f147a 0x4240148449001e 0xa60658a36801f 0x1efa05cc3b1042d)) (q (w 0x452084c34d055e 0x161a0a9c4c706e6 0x1f44498b6109ea 0x7d40b185c082df) (w 0x2d7c25f836f02fe 0x58e13a867b034e 0x13d449f81cf0b19 0x58c171878c82f7)))) (q (q (q (w 0x97c48685190442 0x1fac22887670f76 0x15e40bd87e705ba 0x2d840df87e509fe) (w 0x1174297807d1126 0x3c07c816f0a86 0x10243ef407d8726 0x93c183809707ee)) (q (w 0x26142b8848708da 0x147429783a904be 0x24343f282270a32 0x3e403e87a504be) (w 0x2d820b1c00f0726 0x5be2c682cf11e2 0x15440b187bb14ba 0x3c29782b10752))) (q (q (w 0x1e320bdc3930fd6 0x60c19982df0d6e 0x12ec5b083050692 0x134427a84f30972) (w 0x5ec3f083ad02de 0x9d433d87670fc6 0x15440b187bb096a 0x146410f82b10a9e)) (q (w 0x3c12f890d0a5e 0xe4c03e87a50fd6 0x11bc5b1818682df 0x1eec0b78571090e) (w 0x26143f287eb02c6 0xe4c07c807d04be 0xb3c11e4163801e 0x17345c9808d083a))))) (q (q (q (q (w 0x150c32f85270a52 0x1f61c9807d119a 0x1f43f5845102c5 0xe4c3f284b508b6) (w 0x252c3f3407d81f2 0x1f65a6839300fa 0x299a046c09f15f5 0x28410e40f9968a)) (q (w 0x290c10b41638822 0x5ee58c827482df 0x9da0c3c9a70501 0x19c1ea41bf801e) (w 0x91616f802683fb 0x9262b883ed0aed 0x2442142c67f0501 0xa2167c4d30b32))) (q (q (w 0xbf60fd82eb801e 0xb845cb430f8f1e 0x1d42d64333804e 0x9a413682470673) (w 0x804312860905de 0xd1e0148255040e 0xc3a1a4c2470b59 0x202013c02705be)) (q (w 0x18fc13b430f8a5e 0xcce1228332869b 0x1f7c091802704cd 0xcca091c2450f1e) (w 0x9c3fc8123072e 0x48e1a58186804f 0xec40c3c34b0461 0x9163d487a50f5e)))) (q (q (q (w 0x248a133c00f10f9 0xa8c01a80150346 0xcce13a860d052a 0xaec1b7c00f0205) (w 0xc341ef827686fb 0x71c12589228743 0x1c406a81890026 0xb42009c0d705e6)) (q (w 0x2d2c21840718a62 0x4c17740d5885a 0x35e00782748027 0x1efa0c4c285097d) (w 0x3dc3e3424b84ce 0x89c1494267900e 0xb4645188a6850b 0xeb65a188bb1559))) (q (q (w 0xbdc17d84b90fad 0xfb61cb882a87bf 0xeea1fbc00f0b81 0x85610a821707b6) (w 0x4bc0fc837d0e69 0xb9c01b81330de2 0x13221fdc2e10f92 0x141a0e7c58d039e)) (q (w 0x1a3415a858d09a2 0x14406581031066 0x1b2a204c00f0f92 0x1f6c02e80631242) (w 0x1ecc1fd87551026 0x16ac0ed824e8837 0x3cc17782b70536 0x1d543be88130fb6))))))) (q (q (q (q (q (q (w 0x3c065861b07f6 0x107615b815081e7 0x17449085af0542 0x16f414a80a7015a) (w 0x3cc211c00f04aa 0x204c3ed83950fd6 0x1ecc1fd87550efa 0x8043cd86f105c6)) (q (w 0x102410381fb0412 0xfb61f680f38f92 0x76c15082b70b55 0x16f4490824f023e) (w 0x40a150c00f04aa 0x129c15081ff0572 0x14c00780cb0c36 0x1df440987db009e))) (q (q (w 0xb8c3d983fb0eaa 0x1f241fd87550766 0x27220ffc3ed0de2 0x14bc2b484870426) (w 0x213c1fd87551296 0x3c1fc88310c3e 0x132c21a893f08ba 0x127c56f421389ce)) (q (w 0xbca1f6c33b01a2 0x3c4e4840983e2 0x11dc20481ee884b 0x11741f68213084a) (w 0x54a109c00f127e 0x139c5a4845d00b2 0x14bc4a5405981a2 0xbbc30f884f0ad2)))) (q (q (q (w 0x6cc15a80591062 0x84c0f489c9090e 0x2e9a02cc7eb001e 0x16441981e98196) (w 0x1d54057882b001e 0x27da02cc7eb07f6 0x3dc4048213877a 0x1f6c20d84230ff6)) (q (w 0xfec3aa877d1026 0x3c12a86090fd6 0x20221f6c3030f66 0x48c25e80e11532) (w 0x71c0e081c90546 0x9d433d82550b7a 0x1fec28f84068247 0x2e0404b8833056a))) (q (q (w 0x6141368aad05de 0xfec3aa812307da 0x32c30d88250fd6 0x1ecc00782550c12) (w 0xb8c415848d05d6 0xfec3aa80670f36 0x7fc3f580f300b2 0xfec2d440598f92)) (q (w 0xd7453c40f3806e 0x70604187848247 0x1f7a0ffc09f0781 0x1fac3f387e502c2) (w 0xc3405c43ed8fc2 0x23fc57980d68173 0x1322204c7550e9e 0xfd436f41b5836a))))) (q (q (q (q (w 0x108e0028a8e8837 0x90a212c3730709 0x2b845ca42d185a2 0xef4218442980aa) (w 0x2cec1ca8212887f 0x15241e1852a8427 0xb8c43b80368883 0x111e1818aae888b)) (q (w 0xb52224c5a1170d 0x23ac54e42d591d6 0x11362cf84a68897 0x10a21d6c59b0759) (w 0x16641a24429823a 0x114e2d089c0868b 0xbc21f8c5a107e1 0x16741984463801e))) (q (q (w 0x1c62cb80708663 0x27ba12dc39304b5 0x10e41b54465907e 0x151405144398876) (w 0x11ae27481528147 0x11b6385809f0f51 0x1d1c3f080f70f75 0x61e07b818688df)) (q (w 0x8ee1e6823b0a59 0x28c21e6c2090051 0x764501447188d6 0x7fc38341d980d2) (w 0x1d1c3f087a50f76 0x1d4c10486d483ff 0x1c8c16487cc88eb 0xa9c2c5447791de)))) (q (q (q (w 0x101419d83050a92 0x131c56384ce88f7 0x12661af8b828903 0xd5e240854706ad) (w 0x36638d82bb01b1 0x1ec224dcb650609 0xb9c3a944a985c6 0xa9416e80268957)) (q (w 0xc342288a10895f 0x3945b887228963 0x1c9a25fcb670f7e 0x2c41bc44c18576) (w 0x69c49344c9852a 0x13a634b87a8899f 0x141a279c211175d 0x12c440144f783f6))) (q (q (w 0x12c640588050fe2 0x73a055c0ab1711 0x9640e541cf89de 0x1a603488cd032a) (w 0x29f2044c4590111 0x65622c831f132a 0x1f0a0e5ca7308d5 0x1eba235c7c508a2)) (q (w 0x69c43a44f9966e 0x1406007825489f7 0x25da034c1d900d1 0xba282c3950726) (w 0x3dc118402f8336 0x1d2c0b087508337 0xf9c18245138e9e 0x145e06f8aed0aea)))))) (q (q (q (q (q (w 0x146e5bb82950e85 0x1d4c13389df0e25 0x14a624e8abc8a3f 0xdc4ba89c10a49) (w 0x3c1ca82e3090e 0x14a629482e5157a 0x9400e84250a2d 0x7614480b50506)) (q (w 0x8cc12089891161 0xa242ba801d168e 0xd6a00ec529000e 0xa542dd84bf0272) (w 0x277a119c00f037e 0x90638c875912a2 0x954312850508ad 0xe4c1ce4457801e))) (q (q (w 0x6fc2dd84570482 0xdc00e82a50a52 0x8cc3a1424185c6 0xdc00e824116ee) (w 0x7635782e505c6 0x124a119c505006d 0x4dc070851b00a2 0x26941f180d50862)) (q (w 0xb940078305073a 0x14a41c38233006e 0x1abc16e801d05c6 0xe4c1c68395000e) (w 0x8660ac8218803b 0x12b2119c4770055 0x2b0c24b82ab048e 0x1384298859d0ad2)))) (q (q (q (w 0x1c448684df06d6 0x1c74396825f05b6 0x14c41a2859d0e4a 0x14c42ce856a8483) (w 0xaac06586aa8557 0x15a2155c7370b3a 0x1c7a1b5c59d092a 0x1b4c02a8477036a)) (q (w 0x113c098813b0e36 0x104c1ed86f70562 0x1aac268836b0482 0xaac06582db00e2) (w 0x15e42ce83450e62 0x5ca0dac7370a62 0x1cdc09d86d30412 0xdb414687268483))) (q (q (w 0x1b4c31b8631072a 0xbcc1e6868b0f2a 0x186c392871d0e5a 0x105420982770c7e) (w 0x167406586ab1586 0x6d437b84110a62 0x6d639b8241047e 0x90658484031601)) (q (w 0xa364bd8a651651 0x2c345888021159d 0x12341cf86e48557 0xd16542864e85b7) (w 0x28e18280a30809 0x5040a28a3f0ee9 0xdb631286ba86d7 0xe36092805301dd))))) (q (q (q (q (w 0x32a02cc2df00b1 0xe543f5439f801e 0x1d5402a86f101e6 0x8c2079c79b07f6) (w 0x196c078829500ee 0xa6c135427784ee 0x954304809f052a 0x16602c80f287f7)) (q (w 0x3e2079c1970319 0x93a0c6c49d0726 0x3c14a802b0536 0x1046208801e832f) (w 0x17f411183af0a39 0x5fc34186850b46 0x15c37c417f89ca 0xebe09c86d08447))) (q (q (w 0x1b42167c531059d 0xbc61d282f103f2 0x4e4368812f1339 0x186c17882c90dee) (w 0x88a164c6ff0196 0xb7c16442f1825e 0xb2638c87170b2e 0x1c0a16dc39305b5)) (q (w 0x1c5c2cb82c903d2 0xbc437b41e98e32 0x1c42178c43d0593 0x80c4428343098e) (w 0x28f413a88d705e2 0x117436883a90e16 0xd1400783bd07c6 0x1c6424682db074a)))) (q (q (q (w 0x7a61c9870703d2 0x16421e85311139 0x1c1c16487190e2e 0x9d61d286d10726) (w 0xb22178c34d0ae5 0x1b441c987070d82 0x14bc0078719074a 0x9d60f4827513fe)) (q (w 0x296c22581c10df9 0x1c2c164c3bd080e 0x9d61cc848d04ea 0x1c441f782f10e15) (w 0x2ce21a2c5970e0e 0xa5c4f0812b0476 0x1014183834508b2 0x23441df8717080e))) (q (q (w 0x7a41c9848d04ea 0x9f411e41e98e32 0x12dc203847b010a 0x12341cc8b7f077e) (w 0x1c1a13ac1e90477 0xe9436883930446 0xe4c18087f684fb 0xc043274345891a)) (q (w 0x5fa1a6c48d0726 0xd422684b9038a 0x19fc18583110876 0xbc44428625121a) (w 0x62412a825f0502 0x17d20bfc34b08a2 0x243418584390d4a 0x97c178888502fe)))))))) (q (q (q (q (q (q (q (w 0x1c44228834d0752 0x3c1a2870b1462 0x1b4413e812f0dee 0xf641c98707074a) (w 0x1c3c22e848d0606 0x13fc38687050df6 0x9d402c81e90af2 0x57c136870082ff)) (q (w 0x102c24280970182 0x117c12a83070c12 0x30600784b505e2 0x16fc4a5812b0ab1) (w 0xfe411180c10e22 0x1c1c13a81e9091a 0xb22060c17f0726 0x1c2a0bfc48d0732))) (q (q (w 0x5fc1d286d10182 0x4bc1be86f68183 0x1c0c060871303f6 0xdf20bfc0dd05c2) (w 0x8241d741c583f6 0x1c4c36c80290dee 0x1b42014c00f0182 0x186c01440c187ea)) (q (w 0x142014c00f0196 0xa438140cb8412 0xae007802a8053 0x7f438341e9857a) (w 0x5fc01486f9072a 0x7f41ff86d083fb 0xa6014817f0df2 0x1620bfc97900b1)))) (q (q (q (w 0x27c01441fd960a 0x95629680588447 0x95213ac3ef00b1 0x9f61d4844f0a2a) (w 0xbc2111c22316d9 0xd2c0c481ab0622 0x4dc11141ab801e 0xbc623a82ea8593)) (q (w 0x3c3e3887b0205 0x1f8418c87ba8207 0x239a185c0670fde 0x1aa2188c45904b6) (w 0x235402c431981ee 0xd361e48058868b 0x1621d7c52700b1 0x144422f43c988b2))) (q (q (w 0xbce00782f287df 0x15aa1fcc54900b1 0x3c2b443ff801e 0xefe1df80588827) (w 0x1621e1c3c300b1 0x14441eb43c7878e 0xf3e1e7805887af 0x160221cc00f0a0d)) (q (w 0x151402c443b801e 0x8e611c805888af 0x1422177c00f05dd 0x14444b04459801e) (w 0x1176288845c88bf 0x93a23dc9d300b1 0x280c02c424f801e 0x125636380588927))))) (q (q (q (q (w 0x162223c44700b1 0x292c02c449794de 0x131e28888f2895b 0x16226fca5500b1) (w 0x3c12f44e190aa 0xa06007828084bf 0xa4a0ccc00f0331 0x24402c4293801e)) (q (w 0x13964d680588123 0x284a14ac00f0529 0x293c02c4507801e 0x14562888a168a13) (w 0x2a1a1b3c51106cd 0x144454445178a22 0x149e288875a8a37 0x1e1a294c79900b1))) (q (q (w 0x2c1c02c452b8a22 0x94612880588a5b 0x162299c8a100b1 0x3c0204535964e) (w 0x14f652f80588083 0x162158c00f0561 0x239c02c4543911e 0x151e28885568a8b)) (q (w 0x16214bc29700b1 0x3c48f45499602 0x15565be80588a97 0xcda2abc9cf00b1) (w 0xafc02c4337801e 0x15665688058857f 0x129a2aec00f124d 0x3c42844a7801e)))) (q (q (q (w 0xcbe007832e8ac3 0x1622b1c9f300b1 0x3c1bf45659666 0xede00783b686ff) (w 0xf02143c28700b1 0x144455043c1801e 0x15a65da80588acf 0x162024c00f0091)) (q (w 0x3c0ef456b92e2 0x15ce302805883bf 0x232291c52300b1 0x14442ad408d801e) (w 0x15ee00786d88ab7 0xcca142c00f0509 0x3c1a34333801e 0x4e0078012868f))) (q (q (w 0x6221d0c00f0741 0x2f402c4189801e 0xfb628883ec817b 0x14da0dec1bd00b1) (w 0x144420445378a22 0x5ee007817a8813 0x162220c44100b1 0x76402c45119312)) (q (w 0x132600784c883b3 0xf3204dc09b00b1 0x3c4f543cd801e 0x100600784008b03) (w 0x1620ffc00f03fd 0x148402c435786ae 0x6560ca80588a43 0x162267c00f099d)))))) (q (q (q (q (q (w 0x28c02c40898112 0x90612080588147 0x162119c00f0465 0x290402c406980d2) (w 0x13de00784f68b07 0xfea025c04b00b1 0x3c13b43fb801e 0x9de16d8058801f)) (q (w 0x16211dc23b00b1 0x21ec3e340598622 0xc462288a3e85b7 0x2d0a138c2710d89) (w 0x19222c2c61b0bfe 0x61a2c9c28108a2 0x1043e145958752 0x122448945978f8a))) (q (q (w 0x1f0c3f987a08b33 0x89c127459b8f8a 0x167e11384008b3b 0x97a2d0c13b0db9) (w 0x16b622185a99182 0x16d63d081e90f6d 0x1ec409c83cd0db9 0x1d041c983788b73)) (q (w 0x16e62dc8139025e 0x10ee30e88cb0875 0x12322e0c2df1411 0x171e27a85c5892a) (w 0xaa2e6cb4d13e9 0x17342a385d5856a 0x219414045478b8e 0xbe01780de8b8f)))) (q (q (q (w 0x37e5c08b1b0e85 0x1b22e6c2bb0055 0x3b4036c57b0576 0x3b640287310f8a) (w 0xdba107c1f5041d 0x2e6413445d783e2 0x182428045d984d6 0x7f404285568bbf)) (q (w 0xcac2b240858a5a 0xd34206898f0642 0x2fc14a87408643 0x10c40708321012e) (w 0x20c2ab40bf869a 0x10c402280bf0ec2 0x2b6a022c34d0ad6 0x139c24940bf8276))) (q (q (w 0x47405f80948643 0x14c40cc4045808a 0x666486825e817f 0xa32249c8d701ad) (w 0x83432989ff04ba 0x5bc0df420d8422 0xa36269859282df 0x134e1c9839505e1)) (q (w 0x1082296c2fd07a5 0x1b7c1ad842181ee 0xd7c16e835b8dce 0xea402a83430022) (w 0x21c26986af070a 0x10843254565812e 0x15962b283d28843 0x15922c9c2fd0f8d))))) (q (q (q (q (w 0xe542144565872a 0xdc12f88c1043a 0x7416e82a505c6 0x21c1d48097018e) (w 0x4200ec56509a6 0xb8c01b8055072a 0x134c043801d016a 0x1cac0d38ac08023)) (q (w 0x235c11888050f7e 0x42425f85d10c1a 0x4d402a835a803b 0xd841718037003a) (w 0xd041d480970686 0x159400882dd09a6 0x460088883070a 0x761d4816f0499))) (q (q (w 0x7205ac525006d 0x442018307012e 0x7616f82328023 0xda063c50505d5) (w 0x4dc43680c7003a 0x109445883e30726 0x33401189370192 0x105a00ec011010e)) (q (w 0x80c1b884890916 0x196c21c8459043a 0xe7c0df868d1486 0x1d3c3a9874b08ea) (w 0x4261d4874d0e8a 0xdc39b8ab10da5 0xabc09282df01ca 0x5fc04b89a5026e)))) (q (q (q (w 0xe4431280230042 0x80e1e6880681cb 0x42428080e50dce 0xc0c1b4802102fe) (w 0x8c00283850686 0xc041ec83e3019a 0x7404383d707a2 0x4401380c9019e)) (q (w 0x761ca8393012e 0x1e82011c6b10c31 0x1402064c7a90842 0x2ba2064c0c903be) (w 0x33600e84030ee2 0x8c28081df006d 0x21c04b81490ec2 0xdba011c3950022))) (q (q (w 0x7c457f858b056a 0x46a067c45d03de 0x6bc026813d0baa 0xf941c98395019e) (w 0x13645883bf07c6 0x3cc147857503a1 0x2c3426281ef0432 0xb7c088804d0906)) (q (w 0xe542128385126e 0x13645883e30726 0x134063c0c7006d 0x1e7c0668023016e) (w 0x742018011010e 0x13617e87528047 0xe4c17882df0191 0x1dc41a18047072a))))))) (q (q (q (q (q (q (w 0x100c01180c7070a 0xea404b8011003a 0x142c27840118256 0x8f452481591412) (w 0x5240db84e50372 0xc042ac83c90a12 0x8e3c481ca803b 0xf6c03d8a250775)) (q (w 0x18c18683a102de 0x90a023c2950066 0x21e058857b108e 0x2de3e880b10701) (w 0xbdc01b81a70311 0x2c72063c7b905f6 0x8d2064c2b30022 0xbdc17a81bf0c7e))) (q (q (w 0x33e1738744819b 0x39617782b50365 0x3ce17c82fb129d 0x42617c82f70335) (w 0x5ba079c19901e5 0xd3443541118162 0x46c11a87ce8237 0x6fc32d81090fa6)) (q (w 0xbdc17a8281112e 0x66e08480ce8257 0x11ca079c0f30f71 0xbd417d81690b8e) (w 0x3341c987ce835f 0xbec17a892e8367 0x6e406487d48373 0x23044c287cf016e)))) (q (q (q (w 0x1e2c3a2825f00ce 0x6bc3ea41cb85c2 0xd74037877a835f 0x77e0e580f280df) (w 0xaaa0f8c3c90075 0x98c0d782318792 0x77c06687cf0f16 0x6be0e580c70fae)) (q (w 0xe0405281310e09 0x6be2d481af0fa2 0x196c084811b0fa5 0x8c43ea81b90ce2) (w 0x77c2d487d7016e 0x1f3c0d78745018e 0x1e2c0e587b9019a 0x124c08440c784c6))) (q (q (w 0x4ac3dc40cd8fa6 0x31a084c0c705be 0x214066412b85be 0x42422d812b0f72) (w 0x33606380cf04c6 0x1d12084c2e7018d 0x3343e881090222 0x3ca066c2f905ea)) (q (w 0x33606680f38256 0xbba05bc0b7019d 0x19fc1ef84d1136e 0x33e28082810c4a) (w 0x66c3e98085016d 0xf240df865b1486 0x33407982df0f72 0x1f7205bc263018e))))) (q (q (q (q (w 0xa0433f8a01019e 0xbec17b80b70fae 0x1ee205bc1b30fb2 0x1e8c01582bb05ba) (w 0x4e437040c7816e 0x1e2c06383b70e4a 0x2de05b87a305c6 0xd94458845703a1)) (q (w 0x12041a2837509d6 0x152412b82ad0afe 0x13840c883af04aa 0x5f41e48007000a) (w 0x96c29440c782fe 0xf2418084e50a46 0xe6429440cd89c2 0x3341e88195060a))) (q (q (w 0x5f40028007018e 0x115c21a400782fe 0x1c12884a306ae 0x5f427081910792) (w 0xcfc182400782fe 0xb7c0f6829706ea 0xf2458484e102fe 0xf1c28840c7800e)) (q (w 0xd94458825b03a2 0xf42067c191028e 0x33c0058549019a 0xb7c0f6855906ea) (w 0xf2458484e102fe 0x952063c0c7000e 0x3360bf83c904f6 0x5fc1e4827b09c9)))) (q (q (q (w 0xfc1e840f3818e 0x31c0bf80cd01e6 0x33c2b7403f8016 0xf2425982ff05ba) (w 0x5e400384e10322 0x33601f817f018e 0xf24251843506ad 0x96c06640cf8322)) (q (w 0x13840bf83c9019e 0x139411c8146819b 0x1c063803f019a 0x2642003c3c902fe) (w 0xfe00383c906ea 0xfc22b853d0ae9 0x51c1b08544818f 0x55c4c184b3004a))) (q (q (w 0xcb2012c3c909fa 0x941c98365000a 0x15641a283c7077e 0xfc180800706ea) (w 0x9ca066c0c70792 0x2b942a4809105c2 0x2cc433e8a210942 0xf241d7803f09ca)) (q (w 0x1522048c0c7019a 0x260c259827f0b82 0x13f40128157080e 0xdd42ac83450122) (w 0xfc2728301000e 0x24606680c70792 0x2c063c38306c9 0x1c1ba85590122)))))) (q (q (q (q (q (w 0x27f416b40918792 0x162c25b82a70706 0x24449f84ef07f2 0xd142ac803f09ca) (w 0x27a201fc0070792 0xe9c182813907f2 0x118a048c4b70676 0x147a066c5cf0c36)) (q (w 0x141424380cd08a6 0xb9409b850708fa 0x7416b81b704f6 0x162c1e382b50292) (w 0x12bc1fc84b70ac6 0xca418e8325060a 0x130c1e482ad0122 0x13b4273803f03a6))) (q (q (w 0x13944c8401d800e 0x1c1e484ed003a 0x2464588152803b 0x761e4801d092a) (w 0x452048c3c90121 0x142404883030706 0xa5a003c0070792 0x14cc1c98059055a)) (q (w 0xf24180830309ca 0xfc00384c3003a 0x1644f7800680b3 0xbfc24685328123) (w 0xfc00384c3003a 0xbba003c09100b2 0x1f7a00ec125108e 0xc1201fc70713be)))) (q (q (q (w 0x2b8c0874059877a 0xef459d40918866 0x2e02066c00b01aa 0xf242a140cf8c12) (w 0x42609c86f481e7 0xcac206834d000d 0x20bc35d87c68223 0x4ae2ab8006822b)) (q (w 0x2dc032805f0b45 0xbac0f180ce80cb 0x1cf43b940cf8a02 0x4920a3c13f028a) (w 0x17ba0a4c26b1192 0x5fa0a9c03705c2 0x8608880210656 0xaa088c13b0ddd))) (q (q (w 0xb6c024417985b6 0x7842ae40498ea6 0xb6c3e381030323 0x3fc08580e10207) (w 0x1fe2085c2e3006e 0x6fc2dd8633080e 0x1d4c045808301c2 0x22e08587b1020a)) (q (w 0x10c2082c0b10529 0x6561e7810b8116 0x13442be8591105d 0x10cc2978343097a) (w 0x19fc08583a902f6 0x218c19b8281056a 0x1f1c113808b1046 0x66e4b68037032a))))) (q (q (q (q (w 0x57c19f847f1035 0xc1c28e826f08a2 0x97c0b789290b6e 0x1fe41d480b101ae) (w 0x208c17387530796 0x654045862307de 0xf141aa83050952 0x89c16f87c6835f)) (q (w 0x6540d782e30f62 0x2d4045c08b0866 0xf141c540b585c2 0x66c3d840b5816a) (w 0x149405a808b05ca 0xfda045c08b006e 0x22a05ac0b704f2 0x22e08583c50716))) (q (q (w 0x54a0cdc09f0759 0x208a0a9c2df0116 0x23c3f441af88a2 0x231a0d9c7530116) (w 0x1ccc12185d10c1a 0x54c3e381370ea6 0x1fa409c8b228373 0x72c59780488397)) (q (w 0x89c05881b90e26 0x1f1c04581b30f62 0x1fe43a9819502a6 0x1241e5810a8093) (w 0x16142bd404985ca 0x2ee05d812a8117 0x1f1c13382270291 0xe442e580128217)))) (q (q (q (w 0x110c328804f0c4a 0x4ec1114013816e 0xe05b800282a7 0x16c20cac0b70b5d) (w 0x2dc2d141b3816e 0x72e05b85a68373 0x5aa0e9c0b715ad 0x2dc247416b816e)) (q (w 0x78e05b84e283bf 0x76a0f6c0b70a05 0x2dc49041db816e 0x3be05b80ee8463) (w 0x3ea11ac0b7083d 0x2dc19940fb816e 0x90e05b82a08473 0xe32126c0b70b85))) (q (q (w 0x2dc0d54255816e 0x11e05b80468357 0xdfa05bc11d097d 0xf0c4584257823a) (w 0xb942f1810101aa 0x1d4a12dc00b05ba 0x1bba135c107034a 0x9ae1358055034a)) (q (w 0x3841c981a50205 0x9e623b82e3006e 0x178a13dc0e30ab9 0x178a13cc49904f2) (w 0x9aa13cc279021a 0xe3c1c5858d056a 0xd7c21683bd08ca 0x9ae2f1803704f2))))))))) (q (q (q (q (q (q (q (q (w 0x11e401d839310d9 0x27a412982590506 0xf8c29b81010b16 0x4421183850a2e) (w 0xb741358279085a 0xb8c2f1835f04b6 0x25740ea858c8023 0xb7c21683bd08ca)) (q (w 0x261c00880430202 0x8e201dc00506be 0x8ac3a087af0f56 0x152c19781430442) (w 0x57c0c085970306 0x7ba0a1c307000a 0x117409181430bae 0xec23b80e1070a))) (q (q (w 0x261c008804305be 0x15ac080810706be 0xee1af843306be 0xf0c22f886d0465) (w 0xe4c4588387085a 0x4341af803b0016 0x49c31941438202 0xe5410c41278162)) (q (w 0x143403984fd13d2 0xddc23281ef0d9a 0x48c265855913c6 0xd7c2d283850286) (w 0x1408681010086 0x161af84330076 0xee41486bb0f89 0x48c1fe845d0235)))) (q (q (q (w 0x116c042842280e7 0x442f1810d00e6 0x18e426a83508237 0x1e840d98b5f0312) (w 0x13e43d787b116de 0x19ec05880a90ebe 0x25943db414381ae 0x19b43d08b5f0546)) (q (w 0x38427c87af16de 0x19ec28085bd0202 0x442f1810d01ae 0x606002803700e6) (w 0x6cc2458b1f0081 0x1f0c3b1859b02d2 0x1cc2020c59f0f8e 0x29c02087c500da))) (q (q (w 0x261400a81430302 0xdec08d825f052a 0x40407080310832 0x1cc1c98005006e) (w 0x10600885e3021a 0x190418980150429 0x7dc01385ab0462 0x91c11281c71486)) (q (w 0x133c0df83f7010a 0x69c0b4859f0526 0x1d443a787430ea6 0x10643a0874d0e76) (w 0x1cc1c9804108b6 0x1401b80110062 0x178c083810d01c2 0x1061d4886a8063))))) (q (q (q (q (w 0x48c22781990a3a 0xdc2cf82270ea2 0x443a080e1000a 0x178c08681070e86) (w 0x1104232858c80db 0xad4160821b0eb2 0x1b459e84cf0802 0x1401b871b0e86)) (q (w 0x41c086810101c2 0x1b61af85e30062 0x156445883c305a9 0xc42f1804306be) (w 0x1e844a3855c8087 0xea422f812716de 0x1401b800b085a 0x1b41c2830701c2))) (q (q (w 0xd7c0188987004e 0x178c08680430022 0x1edc160855c8017 0xdc5b787210f42) (w 0x384002800b020a 0x9c036810d0202 0x178c1af8031130e 0x104093400b8022)) (q (w 0x1b41c2830701c2 0x2c0088987004e 0x153401885e306be 0x16008800500da) (w 0x534002896d1489 0x244a005cae3000a 0x217c1ff40118b8e 0x1061e686de8063)))) (q (q (q (w 0x2ae2021cb2f0205 0x76c255406d869e 0x20443e382b70b56 0x27c08540738ef2) (w 0x25c58e82a48203 0x89c08584db0207 0x16aa083c2670f8e 0xf242a4410b8372)) (q (w 0x46e0db85f0821b 0x27fa091c09f0291 0x48a093c65304ba 0x6141054123844e) (w 0x5cc13482b70572 0xf2c4a9414385de 0x1ce40da87328303 0x5340a585428307))) (q (q (w 0xf2c07f842e8297 0x52e0aa814a81ff 0x28e05183010ae5 0xda0aac0f10529) (w 0x86c13e412d825a 0x6660b484dd04de 0x8720dac3c908e1 0x213c2db88c10062)) (q (w 0x6de0ca85e68063 0x75611383b10f7d 0x189a0f7c5bf0ec9 0x2c45a140498092) (w 0x85629782b083ef 0x203437380cb0f7d 0x1edc51787cc8197 0x72c18b4219901a)))))) (q (q (q (q (q (w 0x5bc00c83350397 0x150439040198b5a 0x1c8210dc5b90f52 0x244b3421d8b72) (w 0x8ae31982448013 0x21e3d480870e55 0x11605880450f49 0x1d620f5c1eb0bb1)) (q (w 0x6cc333423183d2 0x1a2c56a423988aa 0x1ebc2ca8406848b 0x88c09d86de84a7) (w 0x1e8401682af00ae 0x2bc0df85bb05c6 0x1ed40a989a884b3 0x9761d2837884b7))) (q (q (w 0x231c0a181370e59 0xa9412982270446 0x13fc072836b0456 0xb8c02b80f706f6) (w 0xb8c12d8037012e 0x19ec2dd8609006e 0x19c30d860d11ae 0xf0406b81bf0a02)) (q (w 0x50e12c837b073e 0xf0411982c90b71 0x50c033803705c6 0xfe4246414384b2) (w 0xbbc115c2b50b16 0x93c031823484a7 0xb8c3d08223052a 0x198c3458723026e)))) (q (q (q (w 0x35c46b82530f9a 0x1f2c02e85010c4a 0x50c00380af0f8a 0x94e2bd8720815f) (w 0x966517823b0549 0x964135c5b904a5 0x2c4331821c84b3 0xc32183b90432)) (q (w 0x61c213800f07ba 0xb8c12c803b0696 0xf040338063006e 0xdac02e80af01ee) (w 0x235c33d85bb0c4a 0x1c06b81bf0a02 0x4dc23640038286 0xb8c3d481970496))) (q (q (w 0x14043128067006e 0xda001c0030f7e 0x392057c2e305da 0x90a0a1c5010c4a) (w 0x2b415c81850352 0xcbc0b982851636 0x1fb43f387a50782 0x1f8c3b387bb08de)) (q (w 0xe4c2808609023a 0x6a600180af0286 0x966171830b006d 0x962137c3950dbd) (w 0x1fba13cc1a90726 0x9fe3dd827d8d76 0xa063e5823f0f99 0x1c8c141c1370361))))) (q (q (q (q (w 0x86c0748659145e 0x32415283b10432 0x16ec521862504fe 0x35c0df850111ae) (w 0x3a600181a904f2 0xbbc22682b90839 0x3a411d41a9832a 0x8b40f685fa8437)) (q (w 0x100426780a9048e 0xdc10d82a50782 0x1eec3b3826305c6 0x6d43f3811d08de) (w 0xa920dac00301d2 0x2c4290849b1112 0xac0cb82b5012e 0x1eec07481b50f4a))) (q (q (w 0xe5c36f40e98006 0x14c1238234836b 0xac14a824f009e 0x3a61c980e880a7) (w 0xc3dd81e90fdd 0x11dc00e40e981d2 0xe4c074401d816e 0xc1c987e081d3)) (q (w 0x324332400381d2 0x81c0ed85aa81d3 0xf0415c82b7006a 0x89c2a5829305d6) (w 0x20543bf87b5105a 0x81c121421b81ee 0x8ee04787ba845b 0xdc13cc1391385)))) (q (q (q (w 0x18941f884c105c6 0x23c3f4811d0a02 0xa3e001827f8476 0x4ec1118139055d) (w 0x6fc1e685bb0dbe 0x21ea149c7a10f8e 0x4041978713026e 0xa3c14980f70f62)) (q (w 0xae411641018006 0xac36b86e902e6 0x88c135422d86f2 0x174031822d0276) (w 0x15c28083c10c4a 0xa3c149821b0202 0x4dc38341018006 0x1e9419781230982))) (q (q (w 0xa3c14980f70202 0x4ec37341018006 0x1ea45a183cd08da 0x201c2808609011e) (w 0xc08087e10f7e 0x86e1ca841a8203 0xdc02181390a49 0x1cda149c11d05c6)) (q (w 0xa4a14bc6f30272 0x1ec2149c0030a5a 0xa4c0808003020e 0x136c0818148820f) (w 0x9ba081c22701ee 0x4040838149879a 0xa94517821c820f 0xac1c882bb0192))))))) (q (q (q (q (q (q (w 0x404083821d8a02 0x4e404341078526 0x80c37380c9054a 0x40414981070f7e) (w 0x44411140878006 0xf043d880570203 0x1fa43e38807011e 0x4e437341078006)) (q (w 0x176405681b68407 0x81c0078349049e 0xbbc193834b0402 0x1f2c3d087c502e6) (w 0x17430486250f82 0x35c33d836b0a02 0x9be0a987ae836f 0x19141dc80b104d5))) (q (q (w 0x109c00783dd0366 0x8b4137834b030e 0xf0402b806304b6 0x1741b581b701ee) (w 0x6fc32d85010c4a 0x92a007c0d70cf6 0x140431283cd0406 0x4ec3714187820e)) (q (w 0x3c0ff83cd0367 0x41c003828f030e 0x3e0438469023a 0xc043c1490f8d) (w 0x17343904003801e 0xa0a4c5b9020f 0xe149800f043a 0x1efc3d480e9032d)))) (q (q (q (w 0xe00782930006 0x3e08e82e3086d 0x10c41b780e10321 0x252c2c683e3056a) (w 0x159c27383a3060a 0x91402840e9806e 0x1f8c3b387ef01de 0x1404312806700c2)) (q (w 0xaf40c88050830f 0x3a40c3808f0fde 0x8ec3ce82e3006e 0x17aa007c003001e) (w 0x163a074c1ad032a 0x151c2df8129175e 0x61e279862a8253 0x24a414e82b70055))) (q (q (w 0xbac06b8201040e 0x1dfc3da882d044e 0x7a441a4191902a 0xadc10381ea835b) (w 0x18c12141b78572 0xbac100820700ba 0x2bf449a855480bb 0xf24095802103fa)) (q (w 0x7fe070862283fb 0xc2101c0b10759 0x2acc00540318162 0x87627384c68017) (w 0x43a007c00f04fd 0x112c0e08a63026e 0xef42188a5b080e 0x61a0e0c48d0606))))) (q (q (q (q (w 0x1cda0c3c5470b7e 0x66c1688717026e 0x89c01b8187106a 0x1f2c3da856d0162) (w 0x174c5544187854a 0x6c43818031017e 0xc63e68233026e 0x1e84018812916b1)) (q (w 0x7040c382a50f76 0xc6001811d001e 0x143c1488083005d 0x4f416b80d51122) (w 0xe942188117131a 0x16fc2c683e307ce 0xbe273821d1296 0x20e39082030e71))) (q (q (w 0x20c071832f04b9 0x2db40cb408388ee 0xbc04181370b72 0xc0e082a50062) (w 0x6b2017c00f023a 0xc63e581910af2 0x149c1b1879f13e1 0x10fc21984311326)) (q (w 0x4740668b588107 0x43c215898a817f 0xb404180bf0122 0xb423b40bf823a) (w 0x1eec05f802d8056 0x4ec36940bf8006 0xaec0148057019b 0x356083832f0246)))) (q (q (q (w 0x16e409b81230051 0x1e94260832e8053 0x20c070802901aa 0x38c19785b48053) (w 0xfca041c18308ee 0x102c19584070796 0x16e4538859d012e 0x2fc01480030106)) (q (w 0xa6007802f0006 0x20e09d81b1003d 0x44c05fc22901f5 0x20c1198295049e) (w 0x1e8405880570dbe 0x35620c87630f76 0x52407dc0b1032d 0xa415280d5021f))) (q (q (w 0x3c01784690062 0x2242007c003096a 0x14d41d381750272 0x283407c833f03a2) (w 0x6ea014c1fd0792 0x29f44c1802502ae 0xfcc1ac817d02fe 0xf2414381fd0ade)) (q (w 0x2bc0148a7b05c6 0x3c1e4811d0006 0xf0c044810c804b 0xcfc07c402988f6) (w 0xbe1e48a0d060a 0x15c018cb3b0dbd 0x16e2086c7bb0113 0xbc0868233032e)))))) (q (q (q (q (q (w 0x21415280450052 0xc00780250792 0x2e1ae800a801f 0x231a007c003001e) (w 0x1f2c3da8737044e 0x159c02c89f6804b 0xbba022c3ef1436 0x155c1524059836e)) (q (w 0x4fc0f38778810b 0x47413c8256821b 0x19c59d89c6822f 0x45c04b8407077a) (w 0x270c09d8706822f 0x2b52091c11d00ce 0x1044091412981de 0xdc2b68117054a))) (q (q (w 0x1fba08bc00305c6 0x4742f780670242 0xb8c01b8617022e 0x9d424640af815e) (w 0x48e1c980ae822f 0xad42c684d109ed 0x1241cf868d034a 0x1417180370246)) (q (w 0x3c1f78a690006 0x48429c413d815e 0x12409e83950836 0xdc001800514d2) (w 0x3c05783ef05c6 0x3c05e40498246 0x20ba024c0af0092 0x21dc28087c706da)))) (q (q (q (w 0xe7c171861b006e 0x162a024c0490246 0x27dc1b383e30baa 0x3c0018567008a) (w 0x2fc3dd40458466 0x167412782950ec6 0x16e409b82230226 0xc20c8045015f)) (q (w 0xddc10940458092 0x3542c082a50dbe 0x16f4012839f0d1a 0x134416d80490a02) (w 0x11401582b50b1a 0x1b4a012c003001e 0x1cb402e40bf82a6 0x130415d81070e3a))) (q (q (w 0x11401582db004a 0xc20c80af0092 0x11dc17740258092 0xe7c30d8025015e) (w 0x9602480030832 0xc012800f022d 0x1f1c1e68030808b 0xf3405f81968063)) (q (w 0x186c12985cd0e66 0x2c404240af873e 0x16e40cb8097010b 0x111c01880af017f) (w 0x11400180250092 0x41174031801e 0x17942fb85d902e2 0x1a2c16382070b56))))) (q (q (q (q (w 0x1f340b982ef068e 0x1d8c3e587a10c2e 0x16dc01284690f82 0xe7c30d811504be) (w 0x60188049008a 0x8ca022c0970aad 0x940188001017e 0xe4c000c0490006)) (q (w 0x1f1c04180408007 0xc26682a50f96 0x43c00783ef0002 0xfbc00184cd054a) (w 0x2f400780490002 0x16d4012c001001e 0xb3c3e640318092 0x17343e587c50f8e))) (q (q (w 0xa02024c18308ee 0x426682a50506 0x94001804907de 0xc40588197001e) (w 0xfbc00184cd054a 0x932001c00f0002 0x5c012c03300f2 0x33c14a8053049e)) (q (w 0x1f043b187c7068e 0x2c40cb80b106f6 0xe4c01880c9054a 0x9ea000c0010006) (w 0x20042d540038576 0x162018c0f701de 0x1eb41138173064e 0x186c40d880f0ee6)))) (q (q (q (w 0x12612f85b7073e 0x26a202cc16b0169 0xc39b81390726 0xe22e893f033a) (w 0xa6425d819f0311 0x16cc34486a700d6 0x97c48682b70572 0x68c0e484ba8107)) (q (w 0x460c28010815f 0xac17580830316 0x35c33d808388a2 0x205427f8003104e) (w 0x1f2c000881f0efe 0x15ec14b4003906a 0xe7c30d87cb079a 0x652001c003105a))) (q (q (w 0x95404e8099009e 0x2660a885ab0416 0x1bd204ec2050211 0x27404c8055074a) (w 0xae409b871905d6 0x1f3427f8477056e 0x6fc2dd8783102e 0x88c5a1409d8056)) (q (w 0x2760a1809c816b 0x1b7c02b83930f75 0x2cb205fc13b017b 0xb3410580570726) (w 0xb0c17187a10f2e 0x16ec27f811d0e46 0x1f0412f8985037e 0xbac0e387030ec6)))))))) (q (q (q (q (q (q (q (w 0x91c12740cf83ba 0x1e843cb82230596 0x2614067811305c6 0x1f0c3b187c104be) (w 0x2fc17581c708d6 0x33e1c98616817f 0xc01580bf006e 0x1c9a05fc001013a)) (q (w 0x4ec36980570726 0x124400840d5826e 0x1c7439686f70132 0x16e2008c7310e5e) (w 0x13fc05a801105c6 0x97c2db81bf0b76 0x4606a81dd05d6 0x1ba422881a703ad))) (q (q (w 0xe9437686eb0dae 0x4401b81f903ea 0xaec15b82b905d6 0x19ec04e84ff0006) (w 0xac05f800101ae 0xad44ab85608023 0x4008839f0d56 0x4e4375409d8056)) (q (w 0x2fe40d872f079a 0x35616d84450e41 0x1c4c24889770131 0x104c09c87791022) (w 0x3542c5852f0102 0x1aac30d80b5017e 0x16dc0df85bb073e 0xadc15d82b504be)))) (q (q (q (w 0x332040c2eb0572 0x20409b82db079a 0x44001802b0576 0x422001c09d0002) (w 0xbbc4178477079a 0x44001839f0c36 0x186c35d87ca8007 0x4e405e4011873e)) (q (w 0xc2bc802b08ee 0x26609b82328103 0xe7c30d86bb0101 0x10ec17740818006) (w 0x1c205ac4d1013b 0xf6c0ef84d914ee 0xac11f8413058e 0x186c355867b0d16))) (q (q (w 0x11ac1cf80d70562 0x14c43b187c30f8a 0x1224355841280e3 0x14c43e187c7073e) (w 0x4040801103d2 0x7841e940038006 0x7c13b8aea8103 0x162a00fc7cb026e)) (q (w 0xac05ec2b5061e 0x1aac00f8267017f 0x43e587c3073e 0x7e0018951016e) (w 0x2b4018816504d1 0x65c0e382b70536 0x3dc3b7817305de 0x97c2db839f0c36))))) (q (q (q (q (w 0x4e41fa86e68063 0x202c401803109d2 0x405b801f01ee 0x10c41e1848c803f) (w 0x2fc3e340318006 0xe7c3558031015b 0x43e587cd0f86 0x1540ae86f28063)) (q (w 0x11c1c787ec816f 0xdc17187b50162 0x207c3bf8419016e 0x4e41e686f2816f) (w 0xf0c15280b7105a 0x38439b84310aaa 0x4ec29d40b781c6 0x3ec39040cd8dee))) (q (q (w 0x38c06683d281ab 0x4e409b80c0819b 0xd341528163019a 0x38421883a90006) (w 0x16e2060c1bf1486 0xa9406080d501f6 0x2dc0718431069a 0xc00f80e10062)) (q (w 0x47c023401f8002 0x1540da86068063 0x314445840a816f 0x1c0c2c18b65060a) (w 0xbbc04f82a5056a 0xdc17187a10c66 0xe7c30d87cd019e 0xa5404b81bf0b76)))) (q (q (q (w 0x1f3405f87c28183 0x3043e3839f0d56 0x400f80030f96 0xecc1ca86f2817f) (w 0x1cda060c79d05c6 0xa543da85cd0592 0x30605f801f0182 0xadc15c807500b1)) (q (w 0x69c267840100b6 0x1f943f387e30ece 0xfa02cc29500ce 0x26c02c403f8276) (w 0x1baa02cc2e3006e 0x16203ac70f0276 0x137c24640598726 0xe7c30d80e508b6))) (q (q (w 0x25409d84c88137 0xa5408e809b054a 0x26e000800300b2 0xe2418d85830609) (w 0x13c0d440c58816 0x33e1ca86dc819b 0x2a43d5875f019a 0x26c06282a50c66)) (q (w 0x186c2dd8097002a 0x1641cf81bf052a 0x17ba02cc0030002 0xe7c30d811d10ee) (w 0x2fc060805907a6 0x4043d8409b803e 0x1d605e8074818b 0x27c3558057018a)))))) (q (q (q (q (q (w 0xe7c30d82ef052a 0x1fa405e87e4818b 0x186c13582ef018a 0x404d839f0d56) (w 0x7c05f80c100b2 0x2f604b85688137 0x204428f80cd0221 0x692062c11d0ef2)) (q (w 0xb8c01b805500ea 0xe7c355861b018a 0xa9405480a1002a 0xa540df85bb017a) (w 0x30402c80030002 0x16604d801f017e 0x168203ac0bd0529 0x2a43d5875f019a))) (q (q (w 0x25615280950c66 0x186c2dd801500ea 0x1641cf81bf052a 0x7c001811d0136) (w 0x1bd202cc0c1017e 0x96417183b3072a 0x4d437a409b80b2 0x27c39c80cd0e32)) (q (w 0x26c3db85cd014e 0xe7c14a80150c36 0x30402c88170f06 0xda02cc0bf003e) (w 0x2b408e82e3016e 0x1f343e1839f0d56 0xfa04dc0010f96 0x16ec04b89c30aae)))) (q (q (q (w 0x4740df829500ce 0x2e3201fc2e3006e 0x7b420084cf0bf6 0x2861c9803e813f) (w 0x22c2056c0450529 0x27c411404b8096 0xb8c01b82fd0ef2 0xa94054803f0096)) (q (w 0x98c0508295015a 0x16400f80030136 0xc04287a0807f 0x2143da404b812e) (w 0x155c04a4085812e 0x16408e804b010a 0x25c1cf861b0006 0xa540df85bb002a))) (q (q (w 0x4400fc01f007e 0x7a41bd823a8023 0xe4c2968266807f 0x47401f804b88de) (w 0xfc03a87ba807f 0xc00f808f03d2 0x5440b681d2807f 0x9dc1338207068e)) (q (w 0x1d8c3e187bf058e 0x5cc35d82ef0f82 0xe7c30d868b09d2 0x88c09b847680b3) (w 0xe7c30d87a105de 0x186c35d801f0af2 0x4402c8295073e 0x7c000803f0006))))) (q (q (q (q (w 0x1661ca80ca807f 0x12e08e808f0095 0x23c03ac21b0f75 0x144040855c810b) (w 0x7c0258085057a 0x3d40b682348097 0x1e843198b810d96 0xc00087c30f7e)) (q (w 0x16dc345804b0d76 0x6fc12f861b0b76 0x4401f82a5073e 0x10640184011803e) (w 0x3842aa82a500ea 0x1f0c3b180030022 0x2b6417540318002 0xe7c30d868b03da))) (q (q (w 0x155c15280a907a6 0x7c0188295012e 0x1d8c3e080110006 0xc600f81e90f96) (w 0x38400185550021 0x1e40498348807f 0xac12785b7058e 0xfc15280b104be)) (q (w 0x1d8c3e08003003e 0xc43d080010f86 0xc0228295007f 0x41415240038022) (w 0xc43d0803f0006 0x18ca001c01f03d2 0x81c179401183fe 0x1ec415e832e803f)))) (q (q (q (w 0xc6133882f0f8e 0xfe4ff855b080d 0xaa42ae82210251 0x1fbc15e805103c2) (w 0xb8c01b806100fa 0xc3b387bb0fc6 0x2d2427a8adc808b 0x194c10682490516)) (q (w 0x2d22025c49d0186 0x83415e852f016a 0x20a2028c7b713fe 0xaa4410407583d2) (w 0x57c1d4891880f3 0x28e42418405012e 0x2e6a03ec4a3063e 0x13bc2ba89d505a6))) (q (q (w 0xc1436d854f12e6 0x4645cd4081941a 0xef41f484ef0aea 0x1b6c2a78973087e) (w 0x283450f8085860a 0x21b41a98586811f 0x146428e852f0752 0x25635d882e8127)) (q (w 0x28a017c029005d 0x9c204dc34d092e 0x20bc1d8809f887a 0x5ea050c8070e66) (w 0x29cc18240a38a5e 0x3a2054c3c90052 0x29c0a080350386 0x5600a832f050a))))))) (q (q (w 0xe2a053c1450471 0x29d42cb40ad8b06 0x1efc05c87ba816b 0x5ba05bc5a90f86) (w 0x2ac05380b30332 0x5a418684dd00be 0x26142808609096a 0x9e438d405f84be)) (q (w 0x23f43358af4814f 0xda055c7430e9e 0x77417440b38422 0x2f60ee8a088173) (w 0xda05fc1dd0add 0x7740dd40c1967e 0x3160ee81e48187 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,16644522015),(2,14698537099),(3,129208120197234),(4,571996610354788217590283305126),(5,129208120205519),(6,98967590600843),(7,1117021915707818015),(8,86446867058562753167286303),(9,19109680905700217567891961347043409937),(10,284758247746820774868008779799),(12,19109721470519122455508624879827173386),(14,9298140900133431402518),(15,21475762217),(16,1058472920454586482),(17,132506923581645),(18,23575935257565063649820678),(19,14362787926),(20,71032915284526946693070962),(21,60),(22,1135009365980823583),(23,5132031531365883466520559225323634),(24,623994323392626722030972960799),(27,1425454),(28,777516413555760094553181634604),(29,1441290434928656490),(31,623997044324473762466791342195),(32,102264245985338),(33,8855274911783164182575),(34,72845381528109919834325023),(35,282281462117727569246540783638),(36,72544035498873317229379643),(37,76473745654668518661414966),(38,131951998918686),(40,623997044324473744324513194038),(41,4206118887822815576081),(44,9298140911680317431898),(46,34155844108744825942327327),(47,581866276650408881920485548079),(50,1751943688910815250),(52,16980582514),(53,921139219441970303187357696050),(54,13355924648407215857675),(55,9298240006267967594703),(56,70730646787467971402817594),(57,39880612835046621321395870992745816074),(58,138554169442363),(60,9298194897142962077738),(62,75264155635157148459876407),(63,1053921485226065969),(64,626472924181661078334303846458),(65,60150082125198666234387639804036079650),(66,626472924181629550938157547706),(67,131955288391738),(68,954865380886003743),(69,517946396431851542),(70,247724370334834713),(71,626472924181683600182006702266),(72,8080583733674698309770),(73,916152102484763146818283126834),(74,1441290435330703419),(76,16912957593),(77,1121523315506864242),(78,68727262249020),(79,4612095891077415190557),(80,5111761497231291000490481943011378),(81,134697892593714),(83,927828387811278876),(84,596758131850837812301245366386),(85,61481906586361469475084013708197158942),(86,968387729405649010),(87,13355924648405873598509),(89,132503030800430),(90,579425459553123513527223926822),(91,569518312129340214870402351126),(92,102266796490799),(93,8671010164365583343730),(94,8560329705972183662639),(95,8670987639222432776239),(96,1085496717980573742),(97,8707921672960638025775),(98,9335137998015013797935),(99,981896882577531018),(100,15503909071),(103,113811667730448),(104,1139543212648112304),(105,1666466566462398514),(107,416),(108,94906506713487256041439262),(110,1302574),(111,93698613920561149874987046),(114,175938840961259),(118,70730204065627244401082423),(121,76171477279255116050219122),(124,1044962122311319758),(125,47832715681823),(127,986406529451401363),(129,571990866923717503472026181663),(131,100066027593782),(133,247603725516224686323537100806),(134,1360219032015683619),(138,1441290435331309680),(141,1062978719373975691),(144,68727060521007),(146,157232243359766),(147,136905372786869),(149,1058472920454709362),(150,1121523314097201198),(161,16980517099),(163,1612415116274950179),(165,9298275986130812846194),(166,124804368777350),(168,14905419600110310195234),(170,50029859618835),(173,8855473083357954695207),(176,111829881547431942942285874),(183,47834259308566),(188,131953878859888),(189,63779392602162),(192,8670956121173276205203),(198,1121528813870399702),(201,891425031574052344718489354278),(202,1823976541990764550),(210,7583793199),(213,17780513774476179599319650408302002186),(215,8855491060922825105507),(217,113259965956112),(220,1751918947952836614),(222,136905372786802),(223,428),(226,62126366777373),(229,252563344724350982228952563718),(230,98967926169768),(231,139103993348269),(232,136355549880488),(234,65893319875754501448589363),(236,139104932438130),(237,14351814606019314769930),(241,33853944816845430664527916),(243,1360149213027319846),(244,1024059),(245,51509653890049695051188111275354030114),(247,76473450479709305011683358),(248,71032915284523648158122098),(251,11437499287489785290783),(263,3991996744684384869592982791661288652735299618),(266,134697892724818),(267,1540278906820018198),(268,708177872841491424612241301535),(273,83566574952471),(277,139104395083837),(280,138549068783646),(283,1049465171444646094),(286,837769598330101906),(288,38386042735230309766337391595998986354),(289,2028387053914156230609479690960902),(292,1121523862779265176),(295,3691397142),(296,9187577556224219463794),(303,420),(304,711652309847171095),(309,175934074740790),(313,16174530607),(315,132506587947122),(316,113260302147631),(318,1441290433048723515),(326,4612203994514123972650),(330,2080587798),(338,14362820694),(340,68723436568618),(344,63779392733266),(351,9335174026812368273522),(360,4611951758295274070038),(364,1058472916629209118),(373,48),(375,2621500),(376,131951999713310),(377,2621488),(382,925743),(388,68727060914224),(392,109412029908202684592807978),(394,12027664488512367419398),(396,11585118278274758623263),(400,1139547611097555058),(403,8121098287),(407,517946946456313882),(408,66528037625944),(411,481918149437308975),(412,2312442300355490579888528234397719),(414,139103993176252),(427,9187537018878160076914),(439,491568),(442,129207784546474),(446,3959816221),(456,3547423),(461,9187577553474702426318),(462,1139547611030405327),(463,413),(469,15089999657227509891106),(470,563013179299782678),(475,385041),(484,129208120270962),(486,925713),(487,120410684416114),(489,1499182),(490,1531950),(502,7505070978810781986970028349177906),(503,15705333875),(509,274752016553861145),(516,70730646661362233630933022),(540,202317723697200),(548,175929444237359),(555,136905641074802),(558,15436898419),(565,8634112156672665083962),(568,9335137998015014060238),(570,1080950781651591198),(571,138550948626493),(576,1058470170803470504),(582,1974484),(595,21475172369),(598,76171477279255118197964914),(600,59487983428382150590640564383324520527),(608,927827290380279867),(622,108202661326189092844003375),(624,1058473471284658290),(633,9335137998015349252265),(637,91277847448039477437923375),(640,432),(649,7505070978810781734718419558088734),(650,1040451375120064627),(653,1058466323318284403),(658,1080950781652107311),(661,981902930159935603),(667,986405980031524979),(671,129207314407563),(675,16980517037),(681,75264524642109967161540760),(701,21475319837),(713,131953878057007),(716,108203325485551235583762470),(719,4243233054552609906714),(725,14315123789751604543522),(732,12215099446),(733,3514655),(734,3547451),(738,139104396083314),(740,98967590625448),(742,483357),(743,3383583),(746,189),(748,93702598165046504173453352),(749,1139547611030405333),(750,14794739135668052885538),(751,311),(752,3187015),(756,247605539200129040543652315146),(758,9335169524304802873450),(759,1080977170870698031),(761,3547439),(767,3383607),(771,927843788423381039),(772,3547447),(773,3383611),(793,1288077325875011610),(809,136905372786872),(810,9335174029561348849864),(821,9298275992726473170974),(829,3416427),(861,21475860539),(869,1396163716932059167),(877,1139547610761756872),(949,9298280511173198815356),(971,13208413748962376736809),(1062,68727262117948),(1078,1139544862251368652),(1080,1058466323385409671),(1082,11142297321521979711530),(1083,21475762223),(1087,1441220604195102737),(1105,2580767),(1108,1134987379708313724),(1110,120410416455834),(1122,3383639),(1135,139104932995256),(1154,139103993151661),(1158,3449203),(1162,708163969013848120577982390350),(1183,1139543212648317098),(1192,9298140900131283918875),(1195,16980082805),(1198,16980476085),(1211,131951059410991),(1213,98967590600871),(1218,3449191),(1224,14228750535),(1234,1121530463741853896),(1249,113260302041135),(1254,129207314800841),(1256,129207314784410),(1258,16712106153),(1272,15503794342),(1274,16980541613),(1280,13356005721448725102666),(1287,1139539913509298381),(1288,13208413754460270772294),(1295,1121523315976626377),(1303,10551947485560669921311),(1315,136904701657257),(1321,1121528264047263861),(1324,14697521179),(1330,124806650757288),(1337,1085496717980950733),(1342,127008761258150),(1349,1974473),(1362,1121523315976560841),(1365,247606446115881703097323814922),(1368,175929981001745),(1380,11585046203638290464813),(1381,16980582641),(1386,14315123789751940145186),(1395,563016481593032763),(1421,1396179110363324454),(1424,128107534688406),(1441,1396179110363324438),(1447,9335174030106943537182),(1448,139104932765865),(1449,16980582581),(1450,1139544862318485692),(1460,1121523315976298665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x902065cb69006d 0x1cc01b40cd83ba 0x35608d803680e7 0x7c2071c4f3006d) (w 0x12c01b40e983ba 0xde02880368097 0x1c6a004ca650011 0xac17882bb0272)) (q (w 0x1d0c118814300a3 0x4cc36f40ef8006 0x3de06e80ee81eb 0x406097832702f1) (w 0x3bc1cf861b01ca 0x4bc23b410581ee 0x3bc087c02b0213 0x21dc07b40ef820a))) (q (q (w 0x3bc1cf861b105a 0x31422e85c4820b 0x44627f84b50bda 0x186c08886bb1069) (w 0x3bc3e580f7073e 0x34c11b40ef820a 0x14aa069c5770aea 0x283c2ed8305139a)) (q (w 0x5b4012410588ba 0x1f1c1e686330d96 0x18241c887430f86 0x11d2012c13f0a02) (w 0x1b2c38d8261026a 0x94113857b1686 0xe7c30d82eb01be 0x961bd85010c12)))) (q (q (q (w 0x44623384610a31 0x41401380dd0049 0x1d0a012c26301de 0x15c2044c7bb0112) (w 0x5ec29789a51642 0x2d0c04b84070752 0x3742ed8089044e 0x9407785010c12)) (q (w 0x2dc52c816e820b 0x14041c880b10c66 0x2de3e187bb061a 0x2dc089c0dd0e85) (w 0x98c0828027004a 0xbc409d8260804b 0x140430480fb1686 0x414013802501ba))) (q (q (w 0x96077806904c6 0x164c17e815b1635 0x140430480b784c6 0x960778069004a) (w 0x1e0c02d80610485 0x48400f82b90eb2 0x16e1cf861b0892 0xc602d80310ea5)) (q (w 0x1d0c043802d0f75 0xa52030c02500b7 0x7a43ac8951002a 0x117401284b500de) (w 0x1743f7401580c2 0x1d643c180fb905e 0x97c486811103d2 0x940308227002a))))) (q (q (q (q (w 0xbf42f7401581ba 0x186c17e8094820b 0x540128593073e 0x460088026802b) (w 0x140c088711151 0x1d642e687390022 0x16280839104c6 0x9c04b80ad0de9)) (q (w 0x254410c8295079a 0x98c0128759105e 0x462808391002a 0x186c01286bb0009) (w 0x3ea002c061073e 0x560f48783102e 0x8c40308025000a 0x42002c061004a))) (q (q (w 0x541cf861b0d76 0x8c40028061004a 0x43a002c02500c2 0x20ba002c005004a) (w 0x17c3f7401190ee 0x182c56440159042 0x228c18c402583c6 0xe4c002405f945e)) (q (w 0xad42a88b5480c3 0x34414f80b3039a 0x139c49f86db033a 0x2941d6409594e6) (w 0x2b63b580d2814b 0xe7c30d806104f9 0x2ce07780050642 0x1d6441080b1008d)))) (q (q (q (w 0x11e12f8985028e 0x1d6438c83fb05dd 0x2c6a068c39f0c36 0x1aec41080d382d2) (w 0x1404304839f0c36 0x1f0c26e87ba81f7 0x25604a8470822f 0x2062388a8b0101)) (q (w 0xbbc08cc1090e85 0x2041d286df00ae 0x18400287bb08ba 0x206077839f0c36) (w 0x2b4068810905dd 0x97c486839f0c36 0x18240fb40ad844e 0x43c3ac41098a02))) (q (q (w 0x2b401381090237 0x204113809503d2 0x18407785010b7a 0x98c002845d0182) (w 0x2b605882d0812b 0x117400280c501f5 0x1b7a040c0950102 0x3743a18057074a)) (q (w 0x15e00280610f76 0x113c12884570919 0x15c13b8027022e 0x14030825f130a) (w 0x15e040826301de 0x106405986bb008d 0x9c1cf861b0642 0x374131805704ee)))))) (q (q (q (q (q (w 0x11e07780050102 0x11c35d82190eb1 0x186c1c88277004e 0xc84131839f0a02) (w 0x20400280dd00ae 0x1aec00a404781de 0xe7c30d8277004e 0x2041908057008e)) (q (w 0x18400280ef04c6 0x3c0288742800b 0x7aa00ac0dd000a 0xae415b8185027e) (w 0x182401582eb1636 0x97c48681110a02 0x38c0f74047844e 0xdc401240578a8e))) (q (q (w 0x213430d83e1082a 0x1aec15e8ae7013a 0x1be402b87590cd6 0x1d5c27f84b5026e) (w 0x53c01c4025844e 0x6542f385eb0bb2 0x17fc30582690036 0xcbc30d80eb01ce)) (q (w 0x1c6c15d857b0116 0x1cec23484b5004a 0x140078743044e 0x20b200ac0dd002a) (w 0x404026401b85fa 0x6c002800f002a 0x43c0a18015802a 0x6e002800f0e86)))) (q (q (q (w 0x3c07286bb0235 0x6c1cf861b000a 0x2ec0664015802a 0x6e1e480210256) (w 0x6c00380e9005d 0x1400782d901ee 0x3ca00dc01504c6 0xf3c05e8159047a)) (q (w 0xa405484ad093e 0x3c16c80dd0792 0x5dc0e884e08043 0xd641828a7d0646) (w 0xf3c29f80bf0296 0x1c0148021095a 0x3c16c801b01ba 0x5413180050792))) (q (q (w 0x3c03e8084801f 0xcac0964015800a 0x3fc482814d14ca 0xd6406a895d0122) (w 0x1405c801509da 0x6e2278263001e 0x27d2010c469008d 0x9628a83050a9e)) (q (w 0x52017cb510609 0x14007808f089e 0xbe28a802e802b 0x243428c81d50561) (w 0xd74004403984be 0x291c5a9897b0902 0x1212004c08f039e 0x344bd8481018e))))) (q (q (q (q (w 0x1722006ca4716a6 0xdd4061895d0196 0x73c004800d09da 0x153c4f883048013) (w 0x12942bb89d5031e 0x6c07e82d6801b 0x3428d89d1067a 0x145a9800914ca)) (q (w 0x177c06f400d801e 0x9c4f8813102be 0xc1400a84a30492 0x27d4482854f06b2) (w 0x14007800d02ae 0x2d4c532400d84c6 0x6e2978038802b 0x113c01789d5004e))) (q (q (w 0x3c00682630012 0x175419e402f800a 0x3c0048015005e 0x6c4fa4015800a) (w 0x540128027089e 0x140078009001a 0xdcc482400984c6 0xc2004c0150012)) (q (w 0x98c12f890d0222 0x72a006c2270012 0x2314092821701e2 0x5c027861b0b9e) (w 0x4c046840f05e6 0x4dc36f87030412 0x11a4058801d0272 0x243e0876306f6)))) (q (q (q (w 0x9c00587bf0762 0x4e13180050192 0x1d6200ac7c70226 0x2c004880d0206) (w 0x1caa00bc015000a 0x17c056870b026e 0x4dc04f871a8037 0x6c3a586f90762)) (q (w 0x3240138017014a 0x89c13180050016 0x46200ac0dd002a 0x243e381a50026) (w 0x2c0064013802a 0x360098015000a 0x4bc23b81a50141 0x540098227001a))) (q (q (w 0x2c06480270012 0x2e1c98263000a 0x11c3dd802d0e85 0x2c004800508d2) (w 0x43a005c2630172 0x3e2004c00b0012 0xd5c1ac83050946 0xa404d806f148e)) (q (w 0x3c1e482bf000e 0x1e0048263000a 0x138401184571321 0xf24003849d04a2) (w 0x98c002800f0012 0x11445298518800b 0x1e12f890d044e 0x42a004c049103d))))))) (q (q (q (q (q (q (w 0x5b403b8201056e 0x2d0c175802b027e 0x44428086091636 0x7c12f890d044e) (w 0x206a005c39f0c36 0x35c33d87790106 0x97c48682270222 0xea410a886c801b)) (q (w 0x2d2007c431115a 0xa54013809704ca 0x14041c882630c66 0x3c0708113000a) (w 0x97c486846b0126 0x176c044400f800a 0x102009c7430006 0x1f1c00780130266))) (q (q (w 0xac1628aaa801f 0x1f341468a01007a 0x1f143e3801f001e 0x186c3e087c308d6) (w 0x1406b867b073e 0x1d441ce8002801f 0x11a009c0dd000a 0x5e009801588a2)) (q (w 0x543a8805d0fcd 0x97c48682270222 0x206a00dc005028a 0x15ec398401d835e) (w 0x7400d812f002a 0xe7c30d8093002e 0x89c002825f121a 0x7a40684015801e)))) (q (q (q (w 0x6e001866a802f 0x3c00a8099002d 0x1743f2400f81ba 0x51400e84510e9e) (w 0x97c48682270222 0x9c29589a4802b 0x8e28c81610a5e 0x14741da80350355)) (q (w 0x135c188825f121a 0x35c33d834b0972 0x87c01a85e8804b 0xd2c25c84d7004a) (w 0x19ec04387bb0622 0x11ac3e187c101ae 0x7c00787bf0f8a 0x141cf861b0f8e))) (q (q (w 0x1d2c09c80d8804b 0x1a014c00305e2 0x98c08480270a56 0x114401480230e96) (w 0x98c06e80470026 0x97c48685010b7a 0x1e0128227001e 0x6c0118059100d)) (q (w 0x243402384510a32 0x3c113807504be 0x94002800704c6 0x51c02e400781ba) (w 0x98c01383ed0a26 0x24341138111130a 0x4e403f401384be 0xe7c30d82f301da))))) (q (q (q (q (w 0x1b418a4023800a 0xcc4005816d066a 0x1a8c03585991422 0x26142d585dd0bc2) (w 0x7c08880d70cf6 0x114428e839f0c36 0xadc113825f121a 0xc443b340298572)) (q (w 0xfb2016c1410ede 0xa41f581610962 0x98c004802d0056 0x19ec12f890d130a) (w 0x26113800501ae 0xe6c1f6806d0015 0x147428c83a90a5e 0x19ec12f890d08a2))) (q (q (w 0x24023822701ae 0x9400385790046 0x2d0a004c005001e 0x1e5c177806d00e6) (w 0x1fa4006801d015e 0x2440d882305d6 0x18241cf861b0af2 0x19ec12f89850a02)) (q (w 0x1c012800501ae 0x14bc1cd801a8013 0x4c28e85190752 0x89c12f890d002a) (w 0x24007800700ea 0x45406e8025000a 0x1e1cf861b0012 0x1e2004c0030155)))) (q (q (q (w 0x2e11381a701a6 0x140430480b7000d 0x1c0008112800f 0x3629b86548003) (w 0x1404483030ca9 0xfbc50f80c901ba 0x3e0008007000a 0x62006c00d0f7d)) (q (w 0x2a9400683b102aa 0x1d8c23483ef06f6 0x87c100810a801b 0x18c36582eb0452) (w 0x18cc019800d0f76 0x18241c880070162 0x7c3e087630a02 0x141cf861b0f8e))) (q (q (w 0x3c0898263004e 0x1c23480470002 0x1c234804700b6 0x98c05c800181ba) (w 0x360a0810c800f 0x208a007c5930001 0x28c2c4401385fa 0xcc26881b900f6)) (q (w 0x79c2d5843902ce 0x1a3430d81fb003e 0x97c4868111073e 0x69c28085f3001a) (w 0xae415b82b50b3e 0x1cca006c227066e 0xcdc00682bb025e 0x1c00280010026)))))) (q (q (q (q (q (w 0x42003c00f044e 0x1c03a81a70552 0xe7c30d800f044e 0x44a000c0050002) (w 0x403480078006 0x1f1c09c8040801b 0x36006802b08ee 0x419380690f95)) (q (w 0x1f12007c00d0f8e 0x143e681fb0612 0x363e3800d001e 0x142007c11d0171) (w 0x1a4006800301ba 0x7a439c40018002 0x400685cd026e 0x3740068001002e))) (q (q (w 0x25dc09c87328003 0xac15d82f305fa 0x4006839f0c36 0xad44ab84088003) (w 0xc002802b0042 0x1e06e8007044e 0x4003822b0055 0x361d286d4800f)) (q (w 0x1d5c1cf861b1562 0x4600380010006 0x4cc369401381ea 0x44009857b025e) (w 0x1c1cf861b076e 0x6840f98874800f 0x456580068023 0x76c114824e800f)))) (q (q (q (w 0x19dc0c9816d032a 0xb1c1d581510b56 0xe7c30d82ef058a 0x20a009c25f130a) (w 0x186c35d80470f06 0x44406b867b073e 0x5612f890d044e 0xbbc17582c5041d)) (q (w 0x97c4c2839f0c36 0x1f0c3e681690022 0x1d8c3e087c508d6 0x14042f9800109fe) (w 0x4a00bc005000e 0x4e436f84a7009e 0x427f82ef08ee 0x1f043b1839f0c36))) (q (q (w 0xc2af80070f9a 0x1f0c002846b0e86 0x1c004401381ba 0x157c00a4009800a) (w 0x1d400084ff0012 0x1c12f890d0026 0x5a004c0dd000a 0x1400387cd00e2)) (q (w 0x2c01d40138012 0x18241cf861b0026 0x2400280070a02 0x88c02986de8013) (w 0xbbc23b81370272 0x1c1cf861b0012 0x7d419c400b8226 0xbac134826d058a))))) (q (q (q (q (w 0x18241cf861b05de 0x2c0b480110a02 0x1f043e287c30f9a 0x14042f980090ec6) (w 0x8c2004c005000e 0x1ce2005c0070006 0x173435d80d1026e 0x24003839f0c36)) (q (w 0x1943f7401181ba 0xadc112839315aa 0x13ec0b482ef04d2 0x7a43c188171042) (w 0xe7c30d80010076 0x1c28086090be6 0x260088009000a 0x2e001800b0e85))) (q (q (w 0x2e0058007021d 0x49c2a980db007d 0xfbc0c68653091a 0x1c004800b04c6) (w 0x2c0de8001000a 0x1d02000c0010012 0xc002c00107a6 0xdf410480ce800f)) (q (w 0x1e843d885b90e42 0x261c983d30002 0xe7c30d826b0f41 0x46172800b8002) (w 0xaec0d283930f61 0x43d085b90e42 0xbf400440138012 0x1541ca86ee802b)))) (q (q (q (w 0x2200ac0150012 0x261c98015009a 0x1ec42dc81c50e41 0xb9400940158f42) (w 0xf4c00540098012 0x2c00080148017 0x5600486068027 0x2c00bc0091385)) (q (w 0x19c26081a48033 0x5400c81390086 0x29a00cc00b0012 0x643a981a50576) (w 0xb940058009002a 0x5c00340138026 0x173438d40078272 0xe0018743000e))) (q (q (w 0xf4c00081070f41 0x240d94007826e 0x11dc1b781f900ce 0x4dc007828911be) (w 0x1e0098003000e 0x4c004804504ed 0x3e005800f00ce 0x16ec00482791229)) (q (w 0x1c0058067037e 0x14003c00f054a 0x3140418750800b 0x157c00984ff0af2) (w 0x1d3c3a6873b0e86 0x2622e80d70cf6 0x186c3ac887f0019 0x1d0c009839f0012)))))))) (q (q (w 0x1600280070006 0x1411881d9169d 0xc00980070e86 0x41e987a0800b) (w 0x41e9804a800f 0xf4c01b40098026 0x4c00080070012 0x4c001800504e6)) (q (w 0xe1ea80018022 0xa000c2e10001 0x9cc001400585fa 0x260018105000f) (w 0xc00283950a49 0x80070012 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  intro h7 h28 h32 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4125,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1197 32),(R Z2196 u59 59),Z3574⟩,⟨(R u65 Z440 65),(R u95 Z1384 95),(R Z2644 u123 123),Z3809⟩,⟨Z653,(R u98 Z1736 98),(R (R Z2880 u40 40) u55 55),Z3923⟩,⟨Z967,(R (R Z1979 u40 40) u55 55),(R Z3199 u61 61),Z4014⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1242,Z2291,Z3617⟩,⟨Z519,(R (R Z1470 u31 31) u61 61),Z2680,Z3841⟩,⟨Z737,Z1781,Z2947,Z3944⟩,⟨Z1027,(R u112 (R u104 Z2055 104) 112),(R u63 (R u32 Z3273 32) 63),Z4034⟩⟩,⟨⟨(R u65 Z227 65),Z1286,Z2349,Z3697⟩,⟨Z557,Z1510,Z2732,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z2991,Z3964⟩,⟨(R u18 Z1077 18),Z2094,Z3384,Z4057⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1334 82),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z618,(R u127 (R u95 Z1595 95) 127),Z2768,Z3904⟩,⟨Z922,Z1894,Z3083,Z3984⟩,⟨(R u7 Z1132 7),(R u34 Z2128 34),Z3495,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1202 32),(R (R Z2220 u108 108) u123 123),Z3579⟩,⟨(R u65 Z449 65),Z1430,Z2652,Z3817⟩,⟨Z660,Z1751,(R (R Z2884 u40 40) u55 55),Z3929⟩,⟨(R u18 Z982 18),(R u104 Z2040 104),(R (R Z3225 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,Z1251,(R Z2302 u61 61),Z3632⟩,⟨Z525,(R u95 Z1476 95),Z2690,Z3854⟩,⟨(R u95 (R u80 Z753 80) 95),Z1791,(R (R Z2960 u123 123) u125 125),Z3950⟩,⟨Z1043,Z2064,Z3321,Z4040⟩⟩,⟨⟨(R Z244 u71 71),(R u18 Z1297 18),(R u63 Z2399 63),Z3718⟩,⟨Z561,(R u32 Z1516 32),(R (R Z2748 u119 119) u125 125),Z3883⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,Z2997,Z3970⟩,⟨(R u18 Z1089 18),Z2102,Z3437,Z4062⟩⟩,⟨⟨(R u7 Z323 7),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2594,Z3784⟩,⟨Z625,(R (R u95 Z1600 95) u96 96),Z2782,Z3910⟩,⟨Z935,(R Z1903 u97 97),(R (R Z3093 u28 28) u59 59),Z3994⟩,⟨(R u95 Z1157 95),(R (R Z2166 u108 108) u110 110),Z3517,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4145,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1215,Z2233,Z3594⟩,⟨Z498,(R Z1442 u96 96),Z2656,Z3829⟩,⟨Z670,Z1765,Z2912,Z3935⟩,⟨(R u82 Z1000 82),(R u104 Z2044 104),(R (R Z3229 u110 110) u128 128),Z4024⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1265,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3641⟩,⟨Z531,(R u95 Z1487 95),(R Z2696 u114 114),Z3861⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z1796 u97 97),Z2966,Z3956⟩,⟨Z1058,Z2076,Z3327,Z4046⟩⟩,⟨⟨(R u7 Z304 7),(R u82 Z1316 82),Z2499,Z3724⟩,⟨Z574,Z1536,Z2753,Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,Z3004,Z3976⟩,⟨(R u82 Z1108 82),(R Z2112 u97 97),Z3462,Z4081⟩⟩,⟨⟨(R u1 Z411 1),(R u95 Z1368 95),(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨Z631,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2789,Z3915⟩,⟨Z940,(R u34 Z1922 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3998⟩,⟨Z1182,Z2177,Z3540,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1234 u96 96),Z2276,Z3613⟩,⟨Z513,Z1452,Z2670,Z3835⟩,⟨Z703,Z1770,(R (R Z2934 u59 59) u61 61),Z3939⟩,⟨(R u82 Z1011 82),(R u112 (R u104 Z2051 104) 112),(R u63 Z3266 63),Z4030⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2336,Z3670⟩,⟨Z548,(R u32 Z1502 32),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u112 (R u80 Z818 80) 112),(R u34 Z1813 34),Z2972,Z3960⟩,⟨Z1069,Z2088,Z3335,Z4051⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1325 82),Z2525,Z3737⟩,⟨(R u80 Z592 80),(R Z1549 u96 96),Z2761,Z3899⟩,⟨(R u82 Z907 82),Z1886,(R Z3015 u114 114),Z3980⟩,⟨(R u82 Z1120 82),Z2117,Z3467,Z4095⟩⟩,⟨⟨(R u1 Z423 1),Z1375,Z2636,Z3801⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),(R Z2800 u114 114),Z3919⟩,⟨Z961,(R u98 Z1950 98),Z3177,Z4009⟩,⟨(R u32 Z1190 32),(R Z2191 u59 59),Z3559,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4127,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1198,Z2211,Z3575⟩,⟨(R u65 Z443 65),(R Z1391 u123 123),(R (R Z2645 u119 119) u123 123),Z3810⟩,⟨Z654,(R u98 Z1739 98),(R Z2881 u55 55),Z3924⟩,⟨Z970,(R u104 Z1985 104),(R Z3200 u61 61),Z4015⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1245,(R Z2297 u61 61),Z3618⟩,⟨Z520,(R (R Z1471 u31 31) u61 61),Z2681,Z3847⟩,⟨(R u7 Z739 7),Z1782,Z2948,Z3945⟩,⟨Z1032,(R u104 Z2056 104),Z3317,Z4036⟩⟩,⟨⟨(R u65 Z237 65),Z1287,(R u63 Z2394 63),Z3703⟩,⟨Z558,(R u32 Z1512 32),Z2736,Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2992,Z3965⟩,⟨(R u18 Z1081 18),Z2096,Z3385,Z4059⟩⟩,⟨⟨(R u7 Z318 7),Z1341,(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z621,(R u127 (R u95 Z1597 95) 127),Z2776,Z3906⟩,⟨Z924,Z1898,Z3085,Z3985⟩,⟨(R u7 Z1135 7),(R u98 Z2151 98),Z3496,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1205,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3589⟩,⟨(R u65 Z450 65),Z1436,Z2653,Z3823⟩,⟨Z663,Z1752,(R u104 Z2897 104),Z3930⟩,⟨(R u18 Z983 18),(R u104 Z2041 104),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4020⟩⟩,⟨⟨⟨Z159,Z4162,Z159,Z159⟩,Z1254,Z2320,Z3633⟩,⟨Z528,Z1478,Z2691,Z3858⟩,⟨(R u95 (R u80 Z756 80) 95),Z1792,(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨Z1044,Z2065,Z3323,Z4042⟩⟩,⟨⟨Z281,(R u18 Z1305 18),(R u63 Z2401 63),Z3719⟩,⟨Z563,Z1525,(R (R Z2750 u119 119) u125 125),Z3884⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,Z2998,Z3971⟩,⟨(R u18 Z1095 18),Z2103,Z3439,Z4063⟩⟩,⟨⟨Z353,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2598,Z3786⟩,⟨Z626,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2783,Z3912⟩,⟨Z936,Z1905,(R (R Z3094 u28 28) u59 59),Z3995⟩,⟨(R u95 Z1160 95),Z2170,Z3524,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4147,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1218,Z2239,Z3595⟩,⟨(R Z509 u66 66),(R Z1443 u96 96),Z2657,Z3830⟩,⟨Z671,Z1766,Z2922,Z3936⟩,⟨(R u82 Z1007 82),(R u112 (R u104 Z2045 104) 112),(R u63 Z3235 63),Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4166,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1268,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3642⟩,⟨Z532,Z1490,(R Z2699 u114 114),Z3862⟩,⟨(R u112 (R u80 Z812 80) 112),Z1799,Z2968,Z3957⟩,⟨Z1059,Z2077,Z3328,Z4047⟩⟩,⟨⟨(R u7 Z305 7),(R u82 Z1319 82),Z2511,Z3726⟩,⟨(R (R Z586 u16 16) u28 28),Z1545,Z2755,Z3896⟩,⟨(R u82 Z902 82),Z1875,Z3007,Z3977⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3463,Z4083⟩⟩,⟨⟨(R u1 Z417 1),Z1369,(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨Z632,(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),Z2793,Z3916⟩,⟨Z950,(R u104 (R u98 Z1932 98) 104),(R (R Z3119 u123 123) u128 128),Z4005⟩,⟨(R u32 Z1184 32),Z2181,Z3543,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4154,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2277,Z3614⟩,⟨Z515,Z1453,Z2673,Z3837⟩,⟨(R Z722 u110 110),Z1777,(R (R Z2935 u59 59) u61 61),Z3940⟩,⟨(R u82 Z1012 82),(R u112 (R u104 Z2052 104) 112),(R u63 (R u32 Z3268 32) 63),Z4031⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2338,Z3682⟩,⟨Z551,(R u32 Z1503 32),(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u112 (R u80 Z821 80) 112),(R u104 (R u98 Z1826 98) 104),Z2975,Z3961⟩,⟨Z1070,Z2089,Z3337,Z4053⟩⟩,⟨⟨(R u7 Z314 7),(R u82 Z1328 82),(R (R Z2537 u97 97) u114 114),Z3739⟩,⟨(R u80 Z597 80),(R Z1550 u96 96),Z2762,Z3900⟩,⟨(R u82 Z910 82),Z1887,(R Z3016 u114 114),Z3981⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),Z3488,Z4097⟩⟩,⟨⟨(R u1 Z424 1),(R u95 Z1378 95),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),(R Z2802 u114 114),Z3920⟩,⟨Z962,Z1958,Z3194,Z4010⟩,⟨(R u32 Z1191 32),(R Z2193 u59 59),Z3560,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1199 32),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3577⟩,⟨(R u65 Z446 65),Z1424,(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨Z657,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2882 u40 40) u55 55),Z3926⟩,⟨(R u18 Z971 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z3201 u61 61),Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R Z2299 u61 61),Z3619⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),Z2682,Z3848⟩,⟨(R (R Z747 u16 16) u31 31),Z1789,Z2958,Z3947⟩,⟨Z1037,(R u112 (R u104 Z2057 104) 112),Z3318,Z4038⟩⟩,⟨⟨(R u65 Z238 65),Z1288,(R u63 Z2396 63),Z3706⟩,⟨Z559,(R u32 Z1513 32),Z2745,Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2994,Z3967⟩,⟨(R u18 Z1083 18),Z2097,Z3395,Z4060⟩⟩,⟨⟨(R u7 Z319 7),Z1355,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z622,(R u127 (R u95 Z1598 95) 127),Z2779,Z3907⟩,⟨Z926,(R Z1900 u97 97),Z3088,Z3986⟩,⟨(R u7 Z1141 7),(R u98 Z2152 98),Z3498,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨(R u65 Z452 65),Z1440,Z2654,Z3826⟩,⟨Z664,Z1763,(R u104 Z2901 104),Z3932⟩,⟨(R u82 Z997 82),(R u112 (R u104 Z2042 104) 112),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4022⟩⟩,⟨⟨⟨Z175,Z4163,Z175,Z175⟩,Z1259,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3635⟩,⟨Z529,(R u95 Z1484 95),Z2692,Z3859⟩,⟨(R u95 Z762 95),(R Z1794 u97 97),(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨Z1046,Z2070,Z3324,Z4044⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1308 18),(R u63 Z2402 63),Z3721⟩,⟨Z564,Z1533,(R Z2751 u125 125),Z3885⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,Z3001,Z3973⟩,⟨(R u82 Z1103 82),Z2106,Z3445,Z4064⟩⟩,⟨⟨(R u7 Z359 7),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z628,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2787,Z3913⟩,⟨Z937,(R u34 Z1910 34),(R (R Z3096 u28 28) u59 59),Z3996⟩,⟨(R u95 Z1166 95),Z2171,Z3536,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4149,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1224,Z2243,Z3596⟩,⟨(R Z510 u66 66),(R Z1445 u96 96),Z2664,Z3832⟩,⟨(R u80 Z698 80),Z1768,Z2932,Z3937⟩,⟨(R u82 Z1008 82),(R u112 (R u104 Z2046 104) 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4167,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1271,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z546,Z1500,Z2700,Z3864⟩,⟨(R u80 Z814 80),(R u34 Z1801 34),Z2969,Z3958⟩,⟨Z1064,Z2083,Z3331,Z4048⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1322 82),Z2512,Z3733⟩,⟨(R (R Z588 u16 16) u28 28),Z1546,Z2756,Z3897⟩,⟨(R u82 Z903 82),Z1880,Z3010,Z3978⟩,⟨(R u82 Z1113 82),(R Z2115 u97 97),Z3464,Z4091⟩⟩,⟨⟨(R u1 Z420 1),(R u95 Z1372 95),Z2623,Z3799⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),Z2794,Z3917⟩,⟨Z952,(R u98 Z1937 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4007⟩,⟨(R u32 Z1187 32),Z2183,Z3546,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,Z2283,Z3615⟩,⟨Z517,(R Z1468 u31 31),Z2678,Z3839⟩,⟨Z724,Z1778,(R (R Z2938 u59 59) u61 61),Z3941⟩,⟨Z1023,(R u104 Z2053 104),(R u63 Z3269 63),Z4032⟩⟩,⟨⟨(R u1 Z213 1),Z1282,Z2339,Z3684⟩,⟨Z554,(R u32 Z1504 32),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1828 98),Z2977,Z3962⟩,⟨Z1074,Z2091,Z3339,Z4054⟩⟩,⟨⟨(R u7 Z315 7),(R u82 Z1329 82),(R (R Z2538 u97 97) u114 114),Z3741⟩,⟨(R u80 Z603 80),(R u127 (R u95 Z1592 95) 127),Z2763,Z3901⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1892,(R Z3017 u114 114),Z3982⟩,⟨Z1129,(R u34 Z2122 34),Z3489,Z4101⟩⟩,⟨⟨(R u1 Z426 1),(R u95 Z1379 95),(R (R Z2642 u119 119) u123 123),Z3805⟩,⟨Z648,(R u34 (R Z1729 u2 2) 34),(R Z2805 u114 114),Z3921⟩,⟨Z963,(R u7 Z1973 7),Z3195,Z4011⟩,⟨Z1192,(R Z2194 u59 59),Z3564,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1200 32),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3578⟩,⟨(R u65 Z447 65),Z1429,Z2647,Z3816⟩,⟨Z659,Z1746,(R (R Z2883 u40 40) u55 55),Z3928⟩,⟨(R u18 Z974 18),(R u112 (R u104 Z2039 104) 112),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4017⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4160,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1248,(R Z2300 u61 61),Z3620⟩,⟨Z524,(R u95 Z1474 95),Z2683,Z3849⟩,⟨(R u80 Z751 80),Z1790,(R (R Z2959 u123 123) u125 125),Z3949⟩,⟨Z1038,(R u104 Z2060 104),Z3319,Z4039⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R u63 Z2398 63),Z3716⟩,⟨Z560,(R u32 Z1515 32),(R (R Z2747 u119 119) u125 125),Z3882⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,Z2995,Z3969⟩,⟨(R u18 Z1087 18),Z2100,Z3434,Z4061⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1362 u28 28) u31 31),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z624,(R u127 (R u95 Z1599 95) 127),Z2781,Z3908⟩,⟨Z934,(R Z1901 u97 97),(R Z3092 u59 59),Z3993⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3505,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1214,Z2232,Z3593⟩,⟨Z471,(R Z1441 u96 96),Z2655,Z3828⟩,⟨Z665,Z1764,(R (R Z2907 u119 119) u128 128),Z3934⟩,⟨(R u82 Z998 82),(R u104 Z2043 104),(R (R Z3228 u110 110) u125 125),Z4023⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4164,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1260,(R (R Z2324 u110 110) u111 111),Z3639⟩,⟨Z530,(R u95 Z1485 95),Z2693,Z3860⟩,⟨(R u112 (R u80 Z807 80) 112),(R Z1795 u97 97),Z2965,Z3955⟩,⟨Z1053,Z2074,Z3325,Z4045⟩⟩,⟨⟨(R u7 Z302 7),(R Z1311 u28 28),Z2488,Z3722⟩,⟨Z565,Z1535,(R (R Z2752 u119 119) u125 125),Z3886⟩,⟨(R u18 Z890 18),Z1868,Z3003,Z3975⟩,⟨(R u82 Z1107 82),Z2109,Z3460,Z4079⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨Z630,(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),Z2788,Z3914⟩,⟨Z938,(R u34 Z1911 34),Z3112,Z3997⟩,⟨(R (R Z1178 u71 71) u119 119),Z2175,Z3539,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4151,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1227,(R Z2249 u48 48),Z3602⟩,⟨Z512,Z1447,Z2665,Z3833⟩,⟨(R u80 Z700 80),Z1769,(R (R Z2933 u59 59) u61 61),Z3938⟩,⟨(R u82 Z1009 82),(R u104 Z2047 104),(R u63 Z3265 63),Z4029⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1274,Z2335,Z3651⟩,⟨Z547,(R u32 Z1501 32),Z2707,Z3866⟩,⟨(R u112 (R u80 Z816 80) 112),(R u34 Z1802 34),Z2971,Z3959⟩,⟨Z1065,Z2086,Z3333,Z4049⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1323 82),Z2513,Z3735⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1547 u96 96),Z2757,Z3898⟩,⟨(R u82 Z906 82),Z1881,(R Z3013 u114 114),Z3979⟩,⟨(R u82 Z1115 82),(R Z2116 u97 97),Z3465,Z4093⟩⟩,⟨⟨(R u1 Z421 1),(R u95 Z1373 95),Z2624,Z3800⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z2799,Z3918⟩,⟨Z953,(R u104 (R u98 Z1943 98) 104),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4008⟩,⟨Z1189,Z2185,Z3553,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1239,Z2289,Z3616⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),Z2679,Z3840⟩,⟨(R u7 Z735 7),Z1780,Z2946,Z3943⟩,⟨Z1025,(R u112 (R u104 Z2054 104) 112),(R u63 (R u32 Z3271 32) 63),Z4033⟩⟩,⟨⟨(R u65 Z226 65),Z1283,Z2348,Z3686⟩,⟨Z556,Z1507,(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 (R u98 Z1837 98) 104),Z2978,Z3963⟩,⟨Z1076,Z2093,Z3341,Z4055⟩⟩,⟨⟨(R u7 Z316 7),(R u82 Z1332 82),(R (R Z2539 u97 97) u114 114),Z3756⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1594 95) 127),Z2767,Z3902⟩,⟨Z917,Z1893,Z3071,Z3983⟩,⟨Z1130,(R u34 Z2125 34),Z3493,Z4103⟩⟩,⟨⟨(R u65 Z437 65),Z1381,(R Z2643 u119 119),Z3806⟩,⟨Z651,(R u98 Z1735 98),Z2859,Z3922⟩,⟨Z964,(R u7 Z1976 7),(R Z3198 u61 61),Z4013⟩,⟨(R u32 Z1196 32),(R Z2195 u59 59),Z3572,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
