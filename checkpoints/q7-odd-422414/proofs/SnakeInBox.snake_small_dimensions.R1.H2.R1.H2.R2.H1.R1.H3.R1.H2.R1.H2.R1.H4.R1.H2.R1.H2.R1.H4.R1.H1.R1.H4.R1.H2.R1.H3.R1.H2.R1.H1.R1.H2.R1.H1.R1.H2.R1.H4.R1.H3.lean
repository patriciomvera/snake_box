import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 113813011087502) (lf 3391851) (lf 1161964990027153414)) (node (lf 88521357615247) (lf 990912328639266970) (lf 1294403) (lf 88521357615247)) (node (lf 12684992683) (lf 129758144512170) (lf 138553095848026) (lf 12684992683)) (node (lf 139100906021021) (lf 3293443) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1171471) (lf 50033618231379) (lf 3506547) (lf 1171471)) (node (lf 123705863954589) (lf 123709890928797) (lf 13825851470) (lf 123705863954589)) (node (lf 97318323159184) (lf 202317387923504) (lf 97318323159184) (lf 97318323159184)) (node (lf 1876181) (lf 3326245) (lf 1876181) (lf 1876181))) (node (node (lf 7674638256168252833928) (lf 14564368595) (lf 3539325) (lf 7674638256168252833928)) (node (lf 127005338443943) (lf 128658297356515) (lf 1523779) (lf 127005338443943)) (node (lf 16443220149) (lf 68727329169461) (lf 16443220149) (lf 16443220149)) (node (lf 14564270279) (lf 3359055) (lf 14564270279) (lf 14564270279))) (node (node (lf 10671595675) (lf 118761685827734) (lf 16241279000) (lf 10671595675)) (node (lf 1400875) (lf 127558852591782) (lf 15435874371) (lf 1400875)) (node (lf 136901614297257) (lf 1121530463204868280) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315497035) (lf 3490139) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 1171597) (lf 6510223439) (lf 3178861) (lf 1171597)) (node (lf 87971601760398) (lf 1810525) (lf 1294437) (lf 87971601760398)) (node (lf 15906349229) (lf 1941613) (lf 133055940280416) (lf 15906349229)) (node (lf 466977) (lf 3482023) (lf 466977) (lf 466977))) (node (node (lf 11745239183) (lf 102158438020455122562727954) (lf 3424633) (lf 11745239183)) (node (lf 352291) (lf 1585320401323098144) (lf 1425509) (lf 352291)) (node (lf 133603213615283) (lf 1666395641519816754) (lf 133603213615283) (lf 133603213615283)) (node (lf 56630687948871) (lf 3350935) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1237015) (lf 14832836821) (lf 11678122000) (lf 1237015)) (node (lf 126455515512999) (lf 1876195) (lf 15033909344) (lf 126455515512999)) (node (lf 100617327796375) (lf 139104664576181) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638012041) (lf 3490127) (lf 15638012041) (lf 15638012041))) (node (node (lf 120409073885339) (lf 53332287348761) (lf 12215091228) (lf 120409073885339)) (node (lf 12550774955) (lf 7047274569) (lf 117661569302606) (lf 12550774955)) (node (lf 103916399648923) (lf 1711436585662906428) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906611405) (lf 3440993) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1400975) (lf 6510223377) (lf 3457393) (lf 1400975)) (node (lf 53328528777241) (lf 68725987057749) (lf 16241639538) (lf 53328528777241)) (node (lf 96768768688294) (lf 8389500973) (lf 15705350250) (lf 96768768688294)) (node (lf 680003) (lf 3522841) (lf 680003) (lf 680003))) (node (node (lf 13892837519) (lf 133605361377491) (lf 3187075) (lf 13892837519)) (node (lf 1876137) (lf 15101304993) (lf 16241770610) (lf 1876137)) (node (lf 133053390684339) (lf 133605898215603) (lf 133053390684339) (lf 133053390684339)) (node (lf 127007486189767) (lf 3473729) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 14362591383) (lf 1761367) (lf 10469212184) (lf 14362591383)) (node (lf 12416524455) (lf 1892455) (lf 15704997994) (lf 12416524455)) (node (lf 100617260679318) (lf 2039929) (lf 100617260679318) (lf 100617260679318)) (node (lf 129206509478091) (lf 3424599) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 14698373275) (lf 136903762043093) (lf 119857237147676) (lf 14698373275)) (node (lf 129205167055019) (lf 1117020815994978472) (lf 126458199326806) (lf 129205167055019)) (node (lf 103366643761306) (lf 16980484285) (lf 103366643761306) (lf 103366643761306)) (node (lf 1504246261309063182) (lf 3162467) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 1663147) (lf 123709085573265) (lf 3359091) (lf 1663147)) (node (lf 53328528744465) (lf 139103322218715) (lf 1523747) (lf 53328528744465)) (node (lf 1450033) (lf 1135037413930598604) (lf 136355683172466) (lf 1450033)) (node (lf 1679561) (lf 3522845) (lf 1679561) (lf 1679561))) (node (node (lf 26940249612303) (lf 133055538446547) (lf 3416479) (lf 26940249612303)) (node (lf 125356406571176) (lf 1859683) (lf 1491011) (lf 125356406571176)) (node (lf 16443154611) (lf 133605831098546) (lf 16443154611) (lf 16443154611)) (node (lf 126457663258823) (lf 3178821) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 84628054252200188107210760) (lf 1540278906820018198) (lf 548888) (lf 84628054252200188107210760)) (node (lf 15637815465) (lf 1612345298024710182) (lf 13825065027) (lf 15637815465)) (node (lf 3825541145) (lf 1693419987324829752) (lf 3825541145) (lf 3825541145)) (node (lf 15772278987) (lf 3359067) (lf 15772278987) (lf 15772278987))) (node (node (lf 121508719763613) (lf 1558296054712647706) (lf 1294371) (lf 121508719763613)) (node (lf 1417261) (lf 1630361895557480490) (lf 138552827412566) (lf 1417261)) (node (lf 103916399665309) (lf 2040033) (lf 103916399665309) (lf 103916399665309)) (node (lf 114912858267791) (lf 3424615) (lf 114912858267791) (lf 114912858267791))))) (node (node (node (node (lf 1543626759) (lf 1712209) (lf 3441003) (lf 1543626759)) (node (lf 88521357582479) (lf 120960977617050) (lf 13825720398) (lf 88521357582479)) (node (lf 15906218155) (lf 129758144315562) (lf 15369764960) (lf 15906218155)) (node (lf 1135011022027194524) (lf 3326211) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 43431850270727) (lf 63228026216531) (lf 3252619) (lf 43431850270727)) (node (lf 123705863954577) (lf 123709890863261) (lf 14362722390) (lf 123705863954577)) (node (lf 1466419) (lf 202317119488048) (lf 1466419) (lf 1466419)) (node (lf 125358554317000) (lf 3211559) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 5570224147) (lf 14832804051) (lf 3383707) (lf 5570224147)) (node (lf 127005875314855) (lf 133056343867619) (lf 13825949774) (lf 127005875314855)) (node (lf 101717107957927) (lf 136905641320661) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638012103) (lf 3408207) (lf 15638012103) (lf 15638012103))) (node (node (lf 102815008792731) (lf 118211594469526) (lf 16643981336) (lf 102815008792731)) (node (lf 163830185680930) (lf 127008761233574) (lf 15704342595) (lf 163830185680930)) (node (lf 101717040857256) (lf 2072701) (lf 101717040857256) (lf 101717040857256)) (node (lf 14832738507) (lf 3318163) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1269901) (lf 53331750412305) (lf 3375473) (lf 1269901)) (node (lf 87421510402190) (lf 68725987057755) (lf 1876126) (lf 87421510402190)) (node (lf 97318524510375) (lf 8389501035) (lf 136354475212896) (lf 97318524510375)) (node (lf 1441184869865881632) (lf 3547567) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 96217938927759) (lf 120410953392339) (lf 3449251) (lf 96217938927759)) (node (lf 10773348927599370633250) (lf 1585320401323032608) (lf 1876142) (lf 10773348927599370633250)) (node (lf 133603213631667) (lf 1666395641519685682) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834057990151) (lf 3375425) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 47830433718291) (lf 16443449557) (lf 12483428368) (lf 47830433718291)) (node (lf 1384489) (lf 1908965) (lf 1523813) (lf 1384489)) (node (lf 101167352135846) (lf 134706483601589) (lf 101167352135846) (lf 101167352135846)) (node (lf 1663051) (lf 3342675) (lf 1663051) (lf 1663051))) (node (node (lf 12550660251) (lf 66526426882073) (lf 12483526684) (lf 12550660251)) (node (lf 129205167038635) (lf 7047274537) (lf 119861129461846) (lf 129205167038635)) (node (lf 846779546229620890) (lf 1711436585126035516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15906480269) (lf 3473761) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 1663119) (lf 123709085573325) (lf 3482023) (lf 1663119)) (node (lf 2214830097) (lf 68725987057693) (lf 16644292728) (lf 2214830097)) (node (lf 96768768688270) (lf 110016824868412175078228012) (lf 16644874360) (lf 96768768688270)) (node (lf 811075) (lf 3244315) (lf 811075) (lf 811075))) (node (node (lf 13892968591) (lf 119861130461395) (lf 3219847) (lf 13892968591)) (node (lf 1482925) (lf 15101272225) (lf 16644423800) (lf 1482925)) (node (lf 1482805) (lf 134156727894226) (lf 1482805) (lf 1482805)) (node (lf 127008023060679) (lf 3506497) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14362787991) (lf 1540279456911474758) (lf 1294360) (lf 14362787991)) (node (lf 11342766217) (lf 1612345848116297798) (lf 16241868914) (lf 11342766217)) (node (lf 1515577) (lf 1693419988130267224) (lf 1515577) (lf 1515577)) (node (lf 129207314784459) (lf 3473751) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 1286173) (lf 136904298930391) (lf 123155772080156) (lf 1286173)) (node (lf 15772016811) (lf 1925227) (lf 128657222615126) (lf 15772016811)) (node (lf 102816283967642) (lf 139104664395965) (lf 102816283967642) (lf 102816283967642)) (node (lf 1504246261309030414) (lf 3309923) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 909820593553129612) (lf 123709085556881) (lf 3391859) (lf 909820593553129612)) (node (lf 6509830169) (lf 123709890977949) (lf 1491118) (lf 6509830169)) (node (lf 401425) (lf 1135037413527748780) (lf 401425) (lf 401425)) (node (lf 1745097) (lf 3178789) (lf 1745097) (lf 1745097))) (node (node (lf 114910844690577) (lf 1744981) (lf 3441021) (lf 114910844690577)) (node (lf 1368103) (lf 63229100089443) (lf 14362787926) (lf 1368103)) (node (lf 12685090997) (lf 2007157) (lf 12685090997) (lf 12685090997)) (node (lf 126458200129735) (lf 3293509) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 1269787) (lf 119311441748119) (lf 14362001432) (lf 1269787)) (node (lf 12416524425) (lf 127008828350631) (lf 14362001475) (lf 12416524425)) (node (lf 8120639529) (lf 16712114409) (lf 8120639529) (lf 8120639529)) (node (lf 15772377291) (lf 3391835) (lf 15772377291) (lf 15772377291))) (node (node (lf 8117288054694580748428) (lf 1558296054712582170) (lf 1425566) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 130307900334283) (lf 123159932829786) (lf 7315267629)) (node (lf 139100906021045) (lf 16913465568) (lf 139100906021045) (lf 139100906021045)) (node (lf 114363102478534) (lf 3457383) (lf 114363102478534) (lf 114363102478534))))) (node (node (node (node (lf 4765048839) (lf 5436465229) (lf 3457387) (lf 4765048839)) (node (lf 87971601793174) (lf 120960977551514) (lf 14631026778) (lf 87971601793174)) (node (lf 12685025453) (lf 1062978719843958954) (lf 126458870415456) (lf 12685025453)) (node (lf 499761) (lf 3350935) (lf 499761) (lf 499761))) (node (node (lf 148435143614470) (lf 50033618214931) (lf 3375481) (lf 148435143614470)) (node (lf 123156108116112) (lf 1843297) (lf 14631157850) (lf 123156108116112)) (node (lf 102816619602099) (lf 1990771) (lf 102816619602099) (lf 102816619602099)) (node (lf 1630279) (lf 3309863) (lf 1630279) (lf 1630279))) (node (node (lf 15944596496403) (lf 16443416787) (lf 9663873040) (lf 15944596496403)) (node (lf 127005875364007) (lf 133056612303075) (lf 14362820694) (lf 127005875364007)) (node (lf 101717107957911) (lf 136905641320629) (lf 101717107957911) (lf 101717107957911)) (node (lf 13490512009) (lf 3440975) (lf 13490512009) (lf 13490512009))) (node (node (lf 120407194837147) (lf 1777753) (lf 10604478492) (lf 120407194837147)) (node (lf 102816082665643) (lf 1908841) (lf 16643981379) (lf 102816082665643)) (node (lf 136351858458792) (lf 1711436585663037532) (lf 136351858458792) (lf 136351858458792)) (node (lf 15906480331) (lf 3375457) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1400973) (lf 5436465169) (lf 3408241) (lf 1400973)) (node (lf 1318945) (lf 53332555816989) (lf 15436333158) (lf 1318945)) (node (lf 96218744414351) (lf 7315742765) (lf 138553498501216) (lf 96218744414351)) (node (lf 581699) (lf 3383707) (lf 581699) (lf 581699))) (node (node (lf 113810124972175) (lf 133605092925651) (lf 3473785) (lf 113810124972175)) (node (lf 1417385) (lf 1585320401054597152) (lf 15436464230) (lf 1417385)) (node (lf 102266796671155) (lf 1666395090623021106) (lf 102266796671155) (lf 102266796671155)) (node (lf 56630151012359) (lf 3408193) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 47830433718279) (lf 16443482325) (lf 9664225296) (lf 47830433718279)) (node (lf 7046766601) (lf 1941733) (lf 1876154) (lf 7046766601)) (node (lf 101167352135830) (lf 9298262528114529304756) (lf 101167352135830) (lf 101167352135830)) (node (lf 58829979639883) (lf 3359063) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 14698143899) (lf 66526963769369) (lf 10469531676) (lf 14698143899)) (node (lf 15772000427) (lf 136904835915945) (lf 123159664394326) (lf 15772000427)) (node (lf 103366643826858) (lf 14020088509751603462204) (lf 103366643826858) (lf 103366643826858)) (node (lf 1695823) (lf 3490145) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1400987) (lf 114912858316945) (lf 3506545) (lf 1400987)) (node (lf 6509830173) (lf 123709890978005) (lf 16912728188) (lf 6509830173)) (node (lf 96768768655502) (lf 139104127639757) (lf 16913309820) (lf 96768768655502)) (node (lf 696397) (lf 3326235) (lf 696397) (lf 696397))) (node (node (lf 113811198828687) (lf 133055269994707) (lf 3375485) (lf 113811198828687)) (node (lf 1876141) (lf 15101206689) (lf 16912859260) (lf 1876141)) (node (lf 12416622771) (lf 134156727894194) (lf 12416622771) (lf 12416622771)) (node (lf 127008023109831) (lf 3522881) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 31338296188951) (lf 1540279456911474710) (lf 1425432) (lf 31338296188951)) (node (lf 15637749927) (lf 1612345848116297766) (lf 16644522104) (lf 15637749927)) (node (lf 3825639449) (lf 1693419988130267192) (lf 3825639449) (lf 3825639449)) (node (lf 14698520779) (lf 3490135) (lf 14698520779) (lf 14698520779))) (node (node (lf 33537319477275) (lf 1794139) (lf 15369207836) (lf 33537319477275)) (node (lf 15772115115) (lf 1630362445917470794) (lf 133055269191766) (lf 15772115115)) (node (lf 1548349) (lf 2072825) (lf 1548349) (lf 1548349)) (node (lf 1504245711217672206) (lf 3359079) (lf 1504245711217672206) (lf 1504245711217672206)))) (node (node (node (lf 11611021453) (lf 941365585509941392) (lf 3424627) (lf 11611021453)) (node (lf 6509830161) (lf 139103053766813) (lf 1523886) (lf 6509830161)) (node (lf 97318524526737) (lf 202317388120144) (lf 97318524526737) (lf 97318524526737)) (node (lf 1876169) (lf 3195173) (lf 1876169) (lf 1876169))) (node (node (lf 7674638247921714299016) (lf 7852433491) (lf 3473789) (lf 7674638247921714299016)) (node (lf 1324080283297005574) (lf 106994141370980030466244642) (lf 1876150) (lf 1324080283297005574)) (node (lf 16443187381) (lf 68727597867123) (lf 16443187381) (lf 16443187381)) (node (lf 7047028745) (lf 3342661) (lf 7047028745) (lf 7047028745))) (node (node (lf 50029725442067) (lf 118761685926086) (lf 15033171992) (lf 50029725442067)) (node (lf 15637881001) (lf 127558852821190) (lf 14630469699) (lf 15637881001)) (node (lf 8120639513) (lf 16712114361) (lf 8120639513) (lf 8120639513)) (node (lf 1679437) (lf 3440987) (lf 1679437) (lf 1679437))) (node (node (lf 8117414157133615939732) (lf 1558295504352788506) (lf 1491102) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 130307900334251) (lf 15369715802) (lf 7315365933)) (node (lf 103916399599773) (lf 3162371) (lf 103916399599773) (lf 103916399599773)) (node (lf 114363102478478) (lf 3506535) (lf 114363102478478) (lf 114363102478478))))) (node (node (node (node (lf 13423149193) (lf 5436465225) (lf 3506539) (lf 13423149193)) (node (lf 87971601793166) (lf 120410617757850) (lf 15033679968) (lf 87971601793166)) (node (lf 15906250925) (lf 129207784521898) (lf 128657893703776) (lf 15906250925)) (node (lf 466993) (lf 3449251) (lf 466993) (lf 466993))) (node (node (lf 10671497359) (lf 63227757748243) (lf 3408249) (lf 10671497359)) (node (lf 319523) (lf 1585320401323098192) (lf 15033811040) (lf 319523)) (node (lf 133602945179827) (lf 1666395641519816786) (lf 133602945179827) (lf 133602945179827)) (node (lf 56630687899719) (lf 3309867) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 14228553877) (lf 14295916693) (lf 10604380176) (lf 14228553877)) (node (lf 100067236446375) (lf 893029) (lf 14631256154) (lf 100067236446375)) (node (lf 101717107859607) (lf 139104664576213) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638077641) (lf 3457359) (lf 15638077641) (lf 15638077641))) (node (node (lf 12550643867) (lf 66526963769431) (lf 11678220316) (lf 12550643867)) (node (lf 129204361732267) (lf 8121032807) (lf 16912449603) (lf 129204361732267)) (node (lf 103916399648939) (lf 1711436585663037500) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906513101) (lf 3408225) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1269903) (lf 6510223433) (lf 3441009) (lf 1269903)) (node (lf 2214830105) (lf 68725718605853) (lf 15704768618) (lf 2214830105)) (node (lf 792729753094504590) (lf 8389501005) (lf 15436914790) (lf 792729753094504590)) (node (lf 614467) (lf 3244303) (lf 614467) (lf 614467))) (node (node (lf 11745353871) (lf 133605361361107) (lf 3506553) (lf 11745353871)) (node (lf 1482921) (lf 15101305049) (lf 15704899690) (lf 1482921)) (node (lf 133053122248883) (lf 134706483716275) (lf 133053122248883) (lf 133053122248883)) (node (lf 56630687883271) (lf 3440961) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 118209782210711) (lf 16443416725) (lf 123154966773776) (lf 118209782210711)) (node (lf 11879653543) (lf 2007269) (lf 15436562534) (lf 11879653543)) (node (lf 101167352037526) (lf 9298276040562678857908) (lf 101167352037526) (lf 101167352037526)) (node (lf 12175328519691929477186) (lf 3408215) (lf 12175328519691929477186) (lf 12175328519691929477186))) (node (node (lf 120409073901723) (lf 123709622509781) (lf 117658213859356) (lf 120409073901723)) (node (lf 12550791339) (lf 1049465172316979368) (lf 15369683030) (lf 12550791339)) (node (lf 103366643826842) (lf 16980549821) (lf 103366643826842) (lf 103366643826842)) (node (lf 1504246261309063238) (lf 3514795) (lf 1504246261309063238) (lf 1504246261309063238)))) (node (node (node (lf 1663131) (lf 123709085573321) (lf 3539313) (lf 1663131)) (node (lf 2214797329) (lf 123709890977997) (lf 1425443) (lf 2214797329)) (node (lf 96218677297294) (lf 130307900154029) (lf 133056342933606) (lf 96218677297294)) (node (lf 11953940565911115726914) (lf 3490077) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1187857) (lf 133055538430163) (lf 3391869) (lf 1187857)) (node (lf 1876149) (lf 1013430876934635680) (lf 1523894) (lf 1876149)) (node (lf 12685058227) (lf 134156727763122) (lf 12685058227) (lf 12685058227)) (node (lf 117661570236615) (lf 3547567) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 84628054252200188107210772) (lf 1540279456911376406) (lf 1523736) (lf 84628054252200188107210772)) (node (lf 12416589993) (lf 1612345848116068390) (lf 16912957564) (lf 12416589993)) (node (lf 8120639541) (lf 1693419988130136120) (lf 8120639541) (lf 8120639541)) (node (lf 14698537163) (lf 3539287) (lf 14698537163) (lf 14698537163))) (node (node (lf 85837127663781805736280084) (lf 1558296054712647754) (lf 138548935098396) (lf 85837127663781805736280084)) (node (lf 1053944579064430763) (lf 1630362445917470762) (lf 136353804124246) (lf 1053944579064430763)) (node (lf 8389107741) (lf 2072801) (lf 8389107741) (lf 8389107741)) (node (lf 114912858300615) (lf 3408231) (lf 114912858300615) (lf 114912858300615)))) (node (node (node (lf 11611119757) (lf 1728595) (lf 3473779) (lf 11611119757)) (node (lf 88521357631633) (lf 139103322218709) (lf 1425475) (lf 88521357631633)) (node (lf 97318524493969) (lf 202317388120112) (lf 97318524493969) (lf 97318524493969)) (node (lf 1745101) (lf 3309861) (lf 1745101) (lf 1745101))) (node (node (lf 7674638256168252850316) (lf 7852433429) (lf 3506557) (lf 7674638256168252850316)) (node (lf 100617059377319) (lf 133606435250403) (lf 16241836146) (lf 100617059377319)) (node (lf 12685058197) (lf 68727597867093) (lf 12685058197) (lf 12685058197)) (node (lf 14027399367) (lf 3342667) (lf 14027399367) (lf 14027399367))) (node (node (lf 155033018785810) (lf 118761685926038) (lf 1875992) (lf 155033018785810)) (node (lf 15637749897) (lf 127558852821158) (lf 15033172035) (lf 15637749897)) (node (lf 136901614297269) (lf 16712016057) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241755211) (lf 3473755) (lf 6241755211) (lf 6241755211))) (node (node (lf 8117414157133615939724) (lf 120960977617098) (lf 1523870) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 129758144512202) (lf 128657491050586) (lf 11879686315)) (node (lf 139100906021037) (lf 3227907) (lf 139100906021037) (lf 139100906021037)) (node (lf 114363102445710) (lf 3359083) (lf 114363102445710) (lf 114363102445710))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112228dc23104b9 0x8240f7451d8236 0x148610181fc8a3f 0x148e10081bf03f9) (w 0xfd2292c51d0645 0xb9c28545278886 0xe2c1da45298a0a 0xed621584288717)) (q (w 0x14ae214842b081d 0x10a4296c42b07d1 0xb9c1a9452f855a 0xe1c21483568a63) (w 0x14d629384248a67 0x14de173853105a6 0x5321fdc38907f5 0x9b422d453981a2))) (q (q (w 0x14f606a82f08a77 0x6ea29fc4430815 0x45a291c2010a46 0x9ac22e454181e2) (w 0x1516095816c8a87 0x52a2a3c0bb02a1 0x152606182e101ba 0x22a292c2e70a49)) (q (w 0x4f41a7454b809e 0x153e06282de8a9b 0x126a2a8c035010d 0xfbc1f64553805e) (w 0xf1e20983c68aab 0xeb21e4c3ef0791 0xf622abc4370872 0x156e1f285598886)))) (q (q (q (w 0xef22aec5590869 0xe161d08197070a 0xf421d0c2130345 0x110c1e6455f8856) (w 0xf122b1c4250ac3 0x3140a845658abe 0x15a62b083e48acf 0x21a2b5c439086d)) (q (w 0xd4089456d8062 0x15c627780b88adf 0x45a2b9c5150171 0x45a2bac0ef0066) (w 0x5c40b68143001e 0xbc043457781ca 0x15ee16783348af3 0x540b6457d8592))) (q (q (w 0x1bc045457f82de 0xc401784a08b03 0x1616017808a8b07 0x3c4181458780d6) (w 0x162e01a808a8b13 0xf022c6c2bf0601 0x16461f2858f8886 0x1656155859383e6)) (q (w 0xf3c1edc43907b5 0x6d60da81fe8b2f 0x95c16b83fb07a5 0x166e06282e08b33) (w 0x642cec0c5022d 0xcc0ff81fd0376 0x168607781168b3f 0x12d22bac57508fd))))) (q (q (q (q (w 0xb5a2d1c46702ee 0xaec24745a585ce 0xaec28345a78922 0xb2416783328a0f) (w 0x16ae07781128b53 0xe2420845ad8066 0x128c13384b28b5f 0x143414784fa8b63)) (q (w 0x424181447388e6 0x110c1ff450d8202 0x1076215841c87ff 0x10d220cc4430831) (w 0x16d617a85b387fe 0xd622dbc4190815 0xe1c21d45b9884a 0x5ba1c3c42906d2))) (q (q (w 0x109a2ddc1350276 0x26c22d44278ad6 0xdf6218837c8b7b 0xe6e05580010736) (w 0x10922dfc33d0925 0xfda2e0c3290832 0xb6420dc41b0872 0x16fc24a45c3865a)) (q (w 0x17162b5840c8b7f 0x22a22dc15d08b5 0xb2416145c78092 0x172600b83068587) (w 0x172e0088013060d 0xf022e6c2e706b1 0xe241d8453f8a7e 0x84419143898822)))) (q (q (q (w 0x173e20984048763 0x174608081050225 0x10022e9c0cf0225 0xb405244018872) (w 0x175e17283588bab 0x102a2ecc30b06d5 0x7040dc45db8ac2 0xa1a2eec26304be)) (q (w 0xc2c19045df8462 0xfe621583f88bc3 0x3222f1c2b30109 0x3c0fe45398a72) (w 0x179e14b81a28bcb 0x2222f4c03503f9 0x78c14145eb856a 0x17be05981208bdb))) (q (q (w 0x179a2f8c0ad02c9 0x9ac1ab45e7852a 0x2222fac33d0be7 0x3cc08b41f983f2) (w 0x16d62da836a8bef 0x80210bc2170741 0x34406443a1806a 0x17ee29c81508bf3)) (q (w 0xdaa2fec40f0645 0xee21c6c38d086a 0xdf60cb800106fa 0x17fe1b98141069d) (w 0x542300c027010d 0x4ac0b946038256 0xe161c280aa8c0b 0x181e01380a3010d)))))) (q (q (q (q (q (w 0x18261b981410305 0x6da160c2c90581 0x844156460b8382 0x183e1f784148c1b) (w 0xa1a308c24d0665 0x4ac19c45ed8bda 0x185616d82c28c27 0x185e0e381bf05c1)) (q (w 0x1866141801704fd 0xf6230dc06f02dd 0xf6613b838d871a 0x1a30ec30b05e9) (w 0xab20e2c0db038a 0xdf230fc2570ad2 0xf7a1bec2250442 0xbe413b84050826))) (q (q (w 0x5b2310c1cd080b 0xd62311c1390282 0x14be173826d0a5e 0x45a312c28b04f5) (w 0xddc0c145d38ba6 0x179600b85e48c4f 0x156e13c855b0551 0x18a622a815d06b1)) (q (w 0x1494307c60f07d9 0x1124108809d0c1a 0x18b609583348c57 0x83e174820f0639) (w 0x7ba317c34305e1 0xaa2318c2ad0b22 0x1812296c3d10a5a 0x9b4154463381ea)))) (q (q (q (w 0xfcc15e82d28c6b 0x12d40c0846687e7 0x115231bc28b051a 0xef40cb463984da) (w 0x15602a8454877b 0x115231dc09b08a9 0x2b4177463d84d6 0x5141b083750636)) (q (w 0xd0c138833704be 0xae41834271833e 0xc1c197814a8c7f 0x2b407680c902ca) (w 0x12ac1a583470636 0x13c23d40ed833e 0x190e095849c8c83 0x12ac13880ed066e))) (q (q (w 0x14dc081863e81db 0xd62138c4ab0636 0x12b417382d30a6a 0x1916018808a8c7f) (w 0x11ea076c0ed0935 0x804323c1ed0b06 0x126a076c0ed0376 0x192e13186498c82)) (q (w 0x126a326c26908a9 0xde4253464f8c86 0x194e32783368ca3 0xfbc1ea46558686) (w 0xcec1a382708caf 0x61c18f4271833e 0xb4c1fa84430816 0xae4256863f05ce))))) (q (q (q (q (w 0x6a418482710666 0x192c25186550966 0x12b407684a10372 0x128c32a84b30c7a) (w 0x3b607681b90c96 0xce2138c0710939 0x3b417d864b8c9e 0x14c4295831c81db)) (q (w 0x21a32cc4ad05ce 0xde4259465b8026 0xc7c0c283668cbb 0x10a4215840f0876) (w 0xcec25682e70a62 0xd1c25a83430966 0xfbc21f836a830b 0x1962207c2a907da))) (q (q (w 0x183c15346598412 0x5b424e465f863a 0xb7c0a480c68cc3 0xc6a331c2bf0c5e) (w 0x67c12f8663015a 0xd1c19c824b0956 0x198e07682bf0666 0xc1c16e81d9036d)) (q (w 0x2b4081862f0ccb 0x67c331831b057e 0xafc19983470956 0x6e412e40ed81da) (w 0x46401f844884bb 0xe60108039011a 0x18ca01fc1bb03f5 0x102317c49d0bca)))) (q (q (q (w 0x5840a5851d01a6 0x46425983450172 0xc74190808d05ce 0x18bc25082090556) (w 0x10e41f3840d0936 0xcdc19d8365086e 0xc5c0f383090c9e 0x12d414584ad03d6)) (q (w 0x12ac07681a3062a 0x34e016847a8083 0x126c331c0c90295 0xde42a6834f015e) (w 0x68c18a864f066e 0x10425384ab01da 0x52c05780c88083 0x10413f84a48ccf))) (q (q (w 0x3b40d181e903ca 0x3d409640418956 0xbb4096c2df0186 0xc1c09c80b9069e) (w 0x10415f83330672 0x68c0f28315062e 0x8ca020c4ab01da 0x9d41ae814d0c82)) (q (w 0x9fe0ba866081db 0x10e41f3863b0555 0xbf413f836b086e 0x82432180ed066a) (w 0xa2c24d862f0942 0x67c18a81e7096a 0x1982076c0410612 0x40c08483070662))))))) (q (q (q (q (q (q (w 0x12ac07683750636 0x18e432f40ed8082 0x126c31784a10412 0xc540f384b50516) (w 0x3b425982e70612 0x94a17ec4ad094e 0x8240d4831d0bb6 0x95402a82ac886f)) (q (w 0x10b41e983eb06b2 0x80c18e84110826 0x16c421b84a1007e 0xbf40d1822d0946) (w 0x12ac07684b305ce 0x12b4020821f0612 0x1f42334055894e 0x2340ba805b00ea))) (q (q (w 0x1f6327833480eb 0x68c17d80ed848a 0x15402084ab03ca 0xc8401c81f280ab) (w 0xf9420583c5055a 0xf341e884430856 0x87c326820904a6 0x7ac01f84a10352)) (q (w 0x68c25381e503ce 0x8c425184ab045e 0x12b40208055094a 0x1561bc80398612) (w 0x178a0f5c64703f9 0x96c23d849d00d6 0xbf60ae845485f7 0x9821e8c4250c51)))) (q (q (q (w 0x11ec02783eb8372 0x7ae0f582fb0936 0x65c1f884310771 0xb4c103833f057a) (w 0x10941fe831d0a62 0xf5422183ef0816 0x6a41738253079a 0x128c01f84a10c7a)) (q (w 0xc540f384b503d6 0x125c24f81dd03ca 0xc2417983250952 0x12cc01c8041043e) (w 0xfa01cc4ad00aa 0x1040d1822d03b2 0xf420f3c4ab0072 0x6a431e82530ac2))) (q (q (w 0x128c17381e70942 0xe425581a3045a 0x87c25680550966 0x190c0a641e78082) (w 0x7ae02481530936 0x95217dc3770969 0x10b431e835903d6 0xc74208841307a6)) (q (w 0x79c18482e70406 0xe40d1822d0946 0x12cc020821f0956 0xb4a01cc4ad00aa) (w 0x157c12a405585ce 0x72c18341e787d2 0xc561ba84b483d7 0xd140d183170171))))) (q (q (q (q (w 0x30c16f4317848a 0x49c19a433f85da 0x5414243b9868a 0x68c0f281e9060e) (w 0x129415f81e9845e 0xc5c19f849a87a3 0x12ac0208039057e 0x1f601c82bf00fa)) (q (w 0x12720f4c1e90949 0xf56183831781ea 0x68c0f2842d857e 0x199221bc0390956) (w 0x10e6056810305e2 0x2e416f8127018d 0xafc09640c785e2 0x6dc16e412d815e))) (q (q (w 0x82432f82e50a63 0x76421645db8942 0x8b42d883090bb6 0xafc03e8041086e) (w 0x234156442d8072 0x110c101807b07ca 0xf340fe8015001a 0xb8c0d282530022)) (q (w 0xafc183812d01aa 0x31e15f80c703b2 0x69420983d304a5 0x35418e82e30822) (w 0x82429882e505e2 0xa3423380c70942 0x16c419a8439085a 0x91c12282430946)))) (q (q (q (w 0xc242558437045a 0xe415f8041043e 0x14f417140c780fa 0x31c1e840d585ba) (w 0x31e25580390082 0x8b40d181e507a9 0x4b615f80410956 0x4b413a82330081)) (q (w 0xddc18d42dd8072 0x4b416e819f0872 0x12ac15f80c7094e 0x12ac0f4807d0072) (w 0xe601c82bf0082 0x4424d854b08f5 0x1060e88303002a 0x8440fe80d30891))) (q (q (w 0x192412f407d8406 0x10601c8040818f 0x6e423d804f04c5 0x12ac0d180410936) (w 0x34e13885ec8083 0xe40e883170605 0xba41f183f2825b 0xc000837d0702)) (q (w 0x7cc1298257044a 0x110c1fe83c1079a 0xa9c1f683e507de 0x128432682090352) (w 0x12a424b849f025a 0x12b40ee82f3064a 0x68a096c28b0946 0x4b425284ab01a6)))))) (q (q (q (q (q (w 0x34e02084ab0346 0x4b61a28127066d 0x34e18a80d30ca1 0xd3a0f4c3bb032d) (w 0x4e619983390272 0xcdc2a68667069d 0xd8c24d849d0256 0x17f216ec4ab01a6)) (q (w 0x10a4189842b01f6 0x10c41a986590812 0xaf419983f10676 0x12a424b849f0572) (w 0x12b417382f3064a 0x62415640fb8412 0x18fc1fa844307ca 0x82425682e705a6))) (q (q (w 0xfc10a862a8313 0x62201fc4ad03a2 0xfc25081a901f6 0x12cc0ee84ad0b62) (w 0xddc253403f8946 0x12d4020803f01f7 0x34c25581a305ba 0x1062c882aa807f)) (q (w 0x164c15640d383e2 0x7461f783e08313 0xa1a0eec655007d 0x6417f421580e2) (w 0x592169c301057b 0x2ec05e814b0196 0xfd41f182d5074a 0x6bc0cb84430776)))) (q (q (q (w 0x14dc1878425034e 0x1154135818506a6 0x193c19c82b90936 0x12a424b849f05ce) (w 0x12b40ee84b30476 0xd1c25a834b0676 0x1d41b440cb807e 0xf7421d82a90c4a)) (q (w 0x194a03ac28b07d2 0x194a065c4a30196 0x9bc06341858496 0x72c03e4197807e) (w 0x10ac1f48075054e 0x18e417e83570852 0x92c127824d04ba 0x129c14586530676))) (q (q (w 0x774259803f032e 0xd1c32940758196 0x1d601f8075096a 0xa0a03ec0a308f5) (w 0xfc329824d04e2 0x7ba01fc075094a 0xafc15e40758352 0xe401f80cb8b1a)) (q (w 0x65e0078088807f 0x95416a80490a8d 0x109422183cd07ea 0x1154135815d06b2) (w 0xde425982e70936 0x87c32783350572 0x12ac0d18245095a 0xd320d3c4a3007e))))) (q (q (q (q (w 0xb3c2a641af859e 0x92e167834e83bb 0xbc2127c2cb05dd 0xb3418d425d8596) (w 0xaf61668318854f 0x73a16ec24d0bfd 0x29c05e41cf831e 0x2f60c88228814f)) (q (w 0x17da054c0a901c5 0xe0400040e3805e 0xbbe1c180008453 0x2aa000c37f0001) (w 0xe7c05542f1873a 0xc4e1f783968157 0xe6218ac3b70721 0x10cc1784317876e))) (q (q (w 0x6211800085e3 0x7a2114c3e30451 0xea41ca41e987c6 0xbbe1d482ee8633) (w 0xb72162c2c90589 0x8b40d342dd859e 0x69e255803f0346 0x126c11986490bf5)) (q (w 0x9c4142431b8c9e 0x67c18d829703a6 0xcce01881fc83a7 0xfa1a3c2fd06a9) (w 0x32a01fc1a703a6 0x1d201cc03f0072 0xf6c1e1403f839a 0xe4160864a80eb)))) (q (q (q (w 0x68c01c82c101da 0xb742bf40cb8956 0xde418d813881db 0xe416084ab06ee) (w 0xa1209cc0cb033e 0x69e14b827103aa 0x7d2065c0cb0272 0x90c30841398aca)) (q (w 0xcd4122833883a7 0x9162cb827c83ab 0x168c15c81cd0b69 0xa5415081d3094a) (w 0x74e25a830b0512 0x168c14bc06302dd 0xcdc19d836702ea 0x193c23d849d087a))) (q (q (w 0x12d4185861d0b9e 0x193c0ea42dd895e 0x12940e682dd0572 0xddc25081d30c32) (w 0xe425784ab0346 0x284006807a8637 0x16c147817308ce 0x12740e8827d04ee)) (q (w 0xcc430e840708f6 0x9f610f84af0572 0x73413e81b701a9 0x8bc1168247094a) (w 0x74c25a83790956 0x12bc06583770942 0x12ac0d1831b0072 0x8b6126865283a7)))))))) (q (q (q (q (q (q (q (w 0xbdc1b380e104fd 0x102c20683ff0ad6 0x86428e8320849b 0x20c0a8427f8406) (w 0xadc0fd81fd05b6 0xb740e5824d04fe 0xce419b82b90676 0xc2c327847b0936)) (q (w 0x8b4041c4af096a 0x21a0c2c18506ee 0x72c0fe82b500d6 0x12740ea803104fa) (w 0xddc25a864f08f6 0x8bc25282470486 0x68c06581d3030a 0x9ea0c2c0390956))) (q (q (w 0x87c1ec41d38aba 0xa8c07685a3066e 0x3b61b181850512 0xbd40d282b901a9) (w 0x102c2c783ff03de 0x80c10d851d0642 0xc841c4818a83f7 0x14742d1815d041a)) (q (w 0x28c05084550892 0x3b40fd82b7011a 0x193c1b184ab039a 0x12741bc84b308f6) (w 0x12bc06581850616 0x78c19940ed8072 0xc40da41e38426 0x84c0f180830466)))) (q (q (q (w 0xe423d80ed0942 0x9d40c2819f0196 0x4fc023403986c6 0x178a023c07b00fe) (w 0xacc1198649032e 0x5042bf407b88f6 0x193c03d83370496 0x6140cf8379093a)) (q (w 0xe601c836304ea 0x1ee19085c506cd 0xbd201cc03905f5 0x69c252407f8802) (w 0xa0a01cc1850072 0x10741e24083843e 0x8c0d681f28197 0x1d603a82768047))) (q (q (w 0x32e19480cb03e1 0xda421d83b5068d 0xa8425a82890b46 0xa7c25a84b1067a) (w 0xb9c01c84ab0346 0x962076c4b3095a 0x35404281a50092 0xc9c02d82b908f6)) (q (w 0x4fe255822304f2 0x106409f80c70945 0xda421a85610ab2 0xcf414482b10b46) (w 0x12d401c84b10966 0x129415082430492 0x12ac0d1829f052a 0xc2416940c781da))))) (q (q (q (q (w 0x10d419383650572 0x9e41ee8559083a 0x73403f83c281db 0x12bc15d830b007e) (w 0xfe25284a105a6 0x1fe18581cd07b1 0x4fa063c379018d 0x10d42b085590832)) (q (w 0x6161e381f4827f 0x69e18e853f03dd 0x69a0d6c0a108f5 0xc24153810303d6) (w 0xb0c17381a905a6 0xda20d3c4a1095a 0xcf41478177027e 0x18c303413f8966))) (q (q (w 0x119c0dac49d08f6 0x8740d3813f03c7 0xe42588377096a 0x14920d3c2030966) (w 0xda4256843d0b5e 0xcf41478177027e 0x18c2b641eb8966 0xbfa0f8c49d08f6)) (q (w 0xd940e582b90612 0x10642b58277064e 0x7ee1d583ad0ab2 0x8640f581f108cd) (w 0xadc10181a703d7 0x12c41bb84b5018e 0xbf40c541a78072 0xa3c03e81fb0a3a)))) (q (q (q (w 0x2340d684670b46 0xddc25a833d034e 0xe425884b30446 0x87c02d80ec834f) (w 0x11ec324825f010a 0xcf410e81e3051e 0xe42588377096a 0x982076c0c7056e)) (q (w 0x78e23d864903f2 0x128c06382b701da 0x62a076c4b3034e 0x57410f828f03f6) (w 0x97c23385a30a3a 0x192405080a308aa 0x23425a833d08f6 0x69c251837701da))) (q (q (w 0x3b601c84b10966 0x6d4256813f08cd 0xe4258821d007e 0x80c1bb84b504ea) (w 0x12d401c84b103d6 0xfe251820306ee 0x78c04480270439 0xadc01f847b0c92)) (q (w 0xe415e82c5018e 0xdb201fc0ed06ee 0x14740c5828f0aae 0x28c0ae84670b46) (w 0x12d423d84550142 0xcf4185803f011a 0x3b42578377096a 0xfe01c84b10966)))))) (q (q (q (q (q (w 0x5340a880d50bf1 0x69409182b90936 0x94c19583270092 0x10942b0841904aa) (w 0x12d40ae833d06ae 0x115413284b306ee 0xfc13784a30446 0xe425884ab0346)) (q (w 0x3561c38356807f 0x3b619e828f02ee 0x11ec138865b0509 0xebc1358532827f) (w 0x168c115818b0946 0x574050833d0506 0x11ec28e84b504e2 0x1f422a808d06ee))) (q (q (w 0x68c01c84b1027e 0x129425980c70956 0x1b40434039807e 0xc441878384807f) (w 0xe61bc803880fb 0xd92063c4ab0171 0xd2419a413f8616 0x7cc00182ee834f)) (q (w 0x95c02180bd0796 0x4c14240bd84a6 0xb8c0e182de836b 0x79e0f382a883c7) (w 0x5cc0b88137025d 0x3d40338170825f 0x7c60d4825283d7 0x52a0fcc2350c31)))) (q (q (q (w 0x5fc06341fb8256 0x86629f83208427 0xe210dc2090555 0x7c210ec19b033e) (w 0x1554156422b8446 0x8be095816e845b 0x198a109c13b0425 0x18404342478256)) (q (w 0x9be3078320849b 0x7f2138c33d06d1 0x7640fe427d8396 0xa56120823684ff) (w 0xc8a14fc6570841 0x88c12a42a18c1e 0xade11182528547 0xaf613b859704b1))) (q (q (w 0x103a169c26b0965 0x9bc30642db8526 0xcf406a426f8422 0xb7613484a281ab) (w 0x2e217ac06b096d 0x44c2e88137019e 0x3bc0b88173022e 0xbd425e849b096e)) (q (w 0x3bc0b840cf8aa6 0xbee078817285eb 0x5ca17ec2bf060d 0x4dc0b9431b81ea) (w 0xcae25e80b8863b 0x156a193c33d064d 0x6040b84347851a 0xd2e067847c8693))))) (q (q (q (q (w 0x18c1a6c0a1010d 0xd4e01a81fe869f 0x8aa1b6c5610b71 0x8aa09cc1a90272) (w 0xb5a122c223048a 0x57417383590a6a 0x4a41a2833485af 0xd1606081108253)) (q (w 0x68e0d182490505 0xca2124c4250b99 0x17b40d1437d8836 0x68e131825f0382) (w 0x41409bc1370305 0xe060a4817286ff 0x1ac0454383822e 0xe2600a8116870f))) (q (q (w 0x17621c8c0ef025d 0x6408b43958b8a 0xe66017854a872f 0x2921cec0c5029d) (w 0xc241824037806e 0xe961278360873f 0xa121d4c2890bb1 0x90e10a82350486)) (q (w 0xd9a1cac3950bc1 0x70c0dd43ab884e 0x6ee0e081ba8387 0x11602e804500ed) (w 0x17618081e5060d 0x2e203bc20d0645 0x1bc0b941c1899a 0xc8e007811283cb)))) (q (q (q (w 0x5c21d6c06b02e1 0x2e407283af8646 0x122c05c43b78916 0x7340e985d88777) (w 0xf062e0835483a7 0xc2c17383ab06a9 0xcd40ea81dc86ab 0x82c0e680d283bb)) (q (w 0xf1e0f181b68757 0xc0c15c81cb0195 0x4ec0b640cb8602 0x35c06881108797) (w 0x3942e88170879b 0xa3414284a487a3 0x4d41e543d58512 0x35c068810e8797))) (q (q (w 0xa2c146847687b3 0xf7603584c8851b 0x135408e815f0381 0xd1c052826d007a) (w 0x11ac22b808d054a 0x2cc090832287c3 0xf74051837902ca 0x7140dc81bf07c2)) (q (w 0x18400a805b04c2 0x34400780890016 0x127406285dd043e 0x2e03684c7009e) (w 0x9941a382b307b9 0x87c23584c70016 0x1b4030805b0bba 0x13c0078089011a))))))) (q (q (q (q (q (q (w 0x292005c49d018a 0x1794191803b056a 0x18400a849d0016 0x2e027800f0112) (w 0x5400581170939 0xddc26b400b801e 0x2e00583988373 0x12720dfc2110a5d)) (q (w 0x2640df400b8016 0x112425684a70133 0x12da0dfc4b308aa 0x4ec0b5400b8016) (w 0x58e1ec8163026a 0x9dc0d2818507bd 0x716077800a830b 0x1ac017854b02c5))) (q (q (w 0x5ca0b1c00b038a 0x2c0a181c580d6 0x292159c1630936 0x584063817d06f2) (w 0x18dc06a43d98936 0x129425884a704da 0x54c2598455096a 0x356052818102ea)) (q (w 0x2b406a81ad0c4d 0x180c01383d902ca 0x5a40458085026a 0x126c02781510016) (w 0x2b431340d582c6 0x4d40d6837902ca 0x6d20d6c49b02a2 0x3540d680a500f2)))) (q (q (q (w 0x5a40458027010a 0x126c005804f02a2 0x1ac2a540d582c6 0xf660378170835b) (w 0x2c15980d50759 0xace00881ac81ab 0xf7602780110115 0x58c24d82b301a9)) (q (w 0x1d40fa400b8016 0x11c4149850080eb 0x440b840d5851a 0xa8a0b1c06b010e) (w 0xc2c137428d8a5a 0xace184858884df 0x123a06ac0d508e5 0xc2c24742b38566))) (q (q (w 0x3bc014811287bf 0x1784159832087c3 0x2b405983b68567 0xc8a1f1c109020e) (w 0xfb60b68173020a 0x176424a43ef8256 0x111a1f8c17502fe 0xfce08d847b07c2)) (q (w 0x3441e680110229 0x15940f743f581ae 0x26c229440984a6 0x103e0e6827a881b) (w 0xb7a208c0690505 0x88c15e441385da 0x135413584568837 0x99e13385428847))))) (q (q (q (q (w 0x99c23182690a15 0x109e29d84ec84cf 0x13da214c1c7049d 0x442133c267084e) (w 0x4c40a544278022 0x109e21381148263 0x88c151829f0659 0x70c21481fe853f)) (q (w 0x7fe01785aa8387 0x352214c1a90c3d 0x121a141c2890506 0x188a215c447013a) (w 0xb1c03e442d81e2 0x70e2e981c280fb 0x92e0ea824b0669 0x171a163c223068d))) (q (q (w 0x74c24743478042 0x10c600a832283a7 0x78e16f81e304b9 0x6a4173836d04ad) (w 0x10ce104842884bb 0xb0a21bc02f0499 0xe8c05344398662 0xc0402e82a6814f)) (q (w 0xe8e1e382e280bb 0x13e20ecc1d90a45 0xbe21e3c4f5067a 0x82c2144443839a) (w 0x11c6005814c88c7 0x772003c1c9000d 0xb2405c41c98256 0x11ce09280b883bb)))) (q (q (q (w 0xb9c19485b7063d 0x834065431f8576 0x32e22384910906 0x2fc1f0811d0775) (w 0xf860a6814f024a 0x3140cc842d0749 0x11ec1538183017e 0x11f41b183030a1a)) (q (w 0x5c40be8472874b 0x4940b5442d82e6 0x3bc23f447782f2 0xf2c1db44a988f6) (w 0x183c2f043b788fe 0x47422382110556 0xfcc0c544bd8232 0x5d41f884410716))) (q (q (w 0xf2c1dd84bd076e 0x12a41e6815308fe 0xede23d8487091e 0xcc241820901a5) (w 0xfbc161859d0042 0xf8c2c483010396 0x3c41e583cd0776 0x121c23f847d076e)) (q (w 0x4c2ce40d388f6 0x162418083ef0586 0xede23f80f107c6 0xcdc12d83a506f5) (w 0x1440bc82c3002e 0x5340b68173018a 0xeec23986230296 0x11f41db805d0916)))))) (q (q (q (q (q (w 0xd8c23d847f01e2 0x694108859480a3 0xcc17084470906 0xb0c06c811f0042) (w 0x2fc0fd8111022e 0x3c41db805d00a2 0x121c23f847d06c6 0x52a028c0d308f6)) (q (w 0x122c1dd847302be 0x45c007817081a7 0x44423f810501ca 0x84623f847b01ca) (w 0x5b2124c5610491 0xca41b3812302ea 0x100c1ff841d086a 0x5ca12dc2bb05ee))) (q (q (w 0x11ec072847f001e 0x1744088814308fe 0x4ec1dd80e5020a 0x11fa072c47b08fe) (w 0xd9e072847b0aee 0x11ec23f80ef02d9 0xf8e13582a2874b 0xe921f7c00f0b39)) (q (w 0x122c072836708e6 0x5fc1dd40e588fe 0x344254811086cf 0x11f4072847b01ae) (w 0x1054215822c81cb 0x4c10482b30052 0x120c21381170232 0x11ec243847f0aea)))) (q (q (q (w 0x9941ba849506f2 0x4ac09281ae845b 0x1441ef82da8567 0x119406a84530122) (w 0x5cc0ba807100ce 0xdd424a847f0afe 0x46c1374051890e 0xedc223842b091e)) (q (w 0x1440a4847307c2 0x11ec05f8379090e 0x39423f848b045a 0x9941ba849508fa) (w 0x246033847680a3 0x12442d3837d05a9 0x7a206ac1230256 0x83c30e836503be))) (q (q (w 0xe9c2d785cf086a 0xca4054841f0832 0x153c24685a704b6 0xacc24882c50476) (w 0xfb424381230256 0x1224240835b06f2 0x123c18580f908fe 0xdd424a847d076e)) (q (w 0xfb406a848c8153 0x84417280bb018a 0x14423f80a906c2 0x2a623e80e5076e) (w 0x111c205811b0761 0x169c16a83e10a4e 0x121c246812b0292 0xb9405d80c507da))))) (q (q (q (q (w 0xcec1b0821106f2 0x39423f83b70152 0x120a054c05108fa 0xa9c242830303a6) (w 0x1c400b85e50526 0x5d40cc81c700b6 0x15fc1278173090e 0x1254072836106f2)) (q (w 0x1194245847306ea 0x11fc23e83bb0122 0xeec06980c50c46 0x14423e847f0152) (w 0x1ec06583de8123 0x5c40cf8175054e 0x3c19d81af041a 0x47c2418361088e))) (q (q (w 0x84019811901b2 0xdd424a81170222 0x11fc0fd80ad00a2 0x2fc072814b0246) (w 0x11ec04880af08fa 0x12540bd836680a3 0x2a6033847e8123 0x162413c83090719)) (q (w 0xcd419b82c1043e 0x574047818a8197 0x9c4220838b08a6 0x46431180cb0922) (w 0xa3c1f683230776 0x16c0ba80510926 0x121400b80a908ca 0x2fc23f817300e2)))) (q (q (q (w 0x11f40a5847b018a 0x11ec05f809101ca 0x11f4072847f0296 0x43c01484468123) (w 0x114a054c1190236 0x105c1c5818b02ba 0xa4223809300ee 0x15d424180a9022e)) (q (w 0xb9c23e80bf08ca 0x24e0288493091a 0x16240f983090431 0x4c16281a5041a) (w 0x120c2a7859b088e 0xcc08c80d9023e 0x24c2ce83450042 0x5fc239847d08fe))) (q (q (w 0x4ac0ba848b0302 0x24e23f809108fa 0xc241858303091d 0xa4223820d00f6) (w 0xcc24180a90026 0x24c2df849502ea 0x244028812b0922 0xc7a03dc47f08fa)) (q (w 0x123408c848f0616 0x1ec2ce810f0a82 0x16fc24a81230926 0x24409584910126) (w 0x1ee028847f08fa 0x107c1fd82e705a9 0x12341db85a70652 0x2ec05f80c508e6))))))))) (q (q (q (q (q (q (q (q (w 0x122c04985bf00f6 0x124409180510926 0x11fc23e80910256 0xb9c249407b88f6) (w 0x1ec0b6409180a2 0x41c180409388fe 0x17240b840a980ba 0x29a065c07b08fe)) (q (w 0x154186800505e2 0x56c1fd831f05aa 0xf0420f818702ae 0x32c24785a70652) (w 0xb0c04880930246 0x124c244847905a2 0x1ec2a2849100a2 0x11f2002c47f08fa))) (q (q (w 0x3640f1409187de 0x5c4048847a8127 0x11fc03d8005091a 0x111c20583b0800b) (w 0x52416a83e10a4e 0x3c24381170176 0x169c191811906ee 0x123416182e70196)) (q (w 0x124c072847b0122 0x142df816d02e2 0x1ec02885450922 0x52a002c47f08fa) (w 0x12a40024051818a 0x4400c81fc800b 0x53c061847280f7 0x6a405e4091829a)))) (q (q (q (w 0x2f6027839c814f 0x32e1e583cd03b9 0x34e0af816103b9 0x177a06ac17b02dd) (w 0xdaa072c0150032 0x2e207cc30b02ee 0x8c40d141078a1e 0xc1c21c81728223)) (q (w 0x55e10a807101ea 0x56e0e4835d0c59 0x17c20b6c12b066d 0x4241d741878166) (w 0x3c4180805d0152 0x2a626284a300bb 0x3c418083710759 0x131405480050946))) (q (q (w 0x8ca054c2b909e6 0x92a0ccc16f00de 0x7540cc836f0282 0x12ec316812b0c26) (w 0x13d40d1c4c5000a 0x2a615c80a90576 0x66405f81050ae1 0x56c1a1814b03fe)) (q (w 0x4a4316812b0c26 0x17427982bb09ea 0x12ec00284c50946 0x2a615c80a906ea) (w 0x24a094c0c5084d 0x24e094854f018a 0x11cc017806b07a1 0x153c062835f0296))))) (q (q (q (q (w 0x12ec002833f0946 0x2a427882b909de 0x24c251415b898a 0x2a427882b90976) (w 0x3bc06540a982b6 0x32e06281fb030e 0x21a0adc12b0afd 0x3cc08941878056)) (q (w 0x55e0ed81568333 0xbea0d7c0610c01 0x14262812b00d6 0x38a0e3c4a30976) (w 0x12ec00281c9818a 0xb0c02e41d38946 0x128c26281c703a6 0x68c06582c080bb))) (q (q (w 0x32e25184bb098a 0x72c10185e909d1 0x155430e82ab0436 0x176421a843f07fe) (w 0x13cc25180050152 0x68e2de836300ba 0x4ac0e3c0ef02e5 0x13ac03484a30976)) (q (w 0xa4c23784c50516 0xcb409181c683a7 0x100c0e9841d09ea 0xa1410f81cb0c3a) (w 0x13ac23780690822 0x68c144828b0526 0x13cc25184c50152 0xd52054c36300ba)))) (q (q (q (w 0xf1c04984f108b6 0xde427b80cb058a 0x17427980a909da 0x1761b184bb0946) (w 0x712054c10d070d 0x128c00284c501de 0x131407784a28197 0x68e0178116821b)) (q (w 0x5fc1d641c5817e 0x32c08681c508e6 0x13bc25d80050946 0x18c17a40cb898a) (w 0x1314002817708de 0x32c27c805d02ea 0x304209405d8946 0x43602d808a8197))) (q (q (w 0x8ca0e2c11b00ed 0x69a0e9c33903aa 0x8404441a7824e 0x77e05f813083ab) (w 0x5bc0b981010305 0x6340c8825883c7 0x7f617682e083d3 0x2aa089c11d0225)) (q (w 0x2fc08a415982b2 0x8ac256420f823e 0x84625284a10962 0x85610482a10435) (w 0x352098c0c30261 0x17a06ac0b908e6 0x29a10cc0010726 0x170a053c58f0ac2)))))) (q (q (q (q (q (w 0xc02116c1a90576 0x3fc05c423b8212 0x115c13684d481ff 0x4c605781308497) (w 0x135426780990895 0x93e0eb83328133 0x96e22b82690989 0x115a136c03104fd)) (q (w 0x16a408840998132 0x212088c23100da 0x1a0cbc04f032e 0x13c238400781be) (w 0x6be04f81ae81bf 0x6b2137c0130485 0x40c05c40818102 0x9e615d829e8207))) (q (q (w 0x11aa13fc4230989 0x136a149c4c7051e 0xa2c14641e983d2 0xce01981d88543) (w 0x77a0ecc02f0359 0xa40cc41df815e 0xa940ae81be8053 0x26c22b419988aa)) (q (w 0x4ac29c8602837f 0xaae152837a854f 0x95403580830949 0x128c1c3804907c6) (w 0x18d40168289035a 0x8242b085550942 0xd642978425085e 0x115404d815d0332)))) (q (q (q (w 0x12b417384b108f6 0xdcc142402d8c72 0xb0400c862d03a6 0x1ac319816f02e6) (w 0x11ec016812b01be 0x5fc06a402d8556 0xbc1c1408382e2 0x666077858700d6)) (q (w 0xe5a016c02d000a 0x17a40d282d70176 0x80c10484c306a6 0x57404c852f0056) (w 0x127400284cf08ae 0xb412581bf005a 0x20c07480d4805b 0x441a480a48107))) (q (q (w 0x2660458085004e 0x356035806708c9 0xa1410f828903cd 0xb425941bf850e) (w 0xb40cc84928497 0xb601684d50496 0x8dc0cd824107d5 0x6412141998bba)) (q (w 0x76c121423787b2 0x112c02484628483 0x5c00785228497 0x27404d8444801f) (w 0x8dc1ee83d8813b 0xace09585488557 0x1612168c06d0c89 0x1c412142d580da))))) (q (q (q (q (w 0x1b40da808a8487 0x13c0cc41b5809e 0x3b60ae80ec85af 0xe52172c1d70485) (w 0x11aa178c1770236 0x113a17dc457011e 0x27604e845d012e 0xd2a186c1cd0c39)) (q (w 0x16cc07c431f832e 0xca610682f08647 0x97c130821f0309 0x7f606081fc830b) (w 0x9da12fc21f04b1 0x1a421643338396 0x5660aa815880d3 0x1f204cc06b0131))) (q (q (w 0x1ac18d407d847a 0x62610481888637 0xcd604585d50109 0x5b219dc06f0509) (w 0x5d41d44343843e 0xd262b185f2868b 0x43a14dc29b0305 0xcf41a4410f86fe)) (q (w 0x174c05c433d87c6 0x5c21a4c0ef07a2 0x64121435582fe 0x914010810c86b7) (w 0xd6c07b410d8272 0x20e03580828273 0x916269841b098d 0xc821adc22304b1)))) (q (q (q (w 0x39c08943218236 0x44e10482ac81cf 0x81610382050779 0x9a415685690545) (w 0x4360e6810c840f 0xa5a156c0d7084d 0x3d41d642978302 0xd7e104852e86bb)) (q (w 0xd9610181a50c3d 0x13ea1b3c5070a09 0xdc628484ed053e 0xc0a1adc1a906b5) (w 0x19c21640eb81d6 0x12b413c84a480cf 0x9e625884a3095e 0xb7622a82dd094d))) (q (q (w 0xd9e284836706e1 0x9e21b8c0310b41 0x1240a48371009e 0x19421b9c1230256) (w 0xdcc22a84a304d2 0xdce0a48371009e 0x7600f801d0149 0x29401e837f02e1)) (q (w 0x1e0358007010e 0x3a403582cb0859 0x7400d81f7000e 0x20c05c80e906f2) (w 0xb8c16f833f0596 0x494018808706e6 0x4ac162806b0292 0xe8c16e8278800f))))))) (q (q (q (q (q (q (w 0x1c0278049058a 0x1e091812b0292 0x1c00dc0ef0345 0xa32003c3790292) (w 0x129c16e809b0c6e 0xde400ec4550946 0x38c1ae84b1094a 0x524024812b000e)) (q (w 0x9a42194007809e 0x129c22a84a1095a 0xde402e81170746 0x9bc04382e5011a) (w 0x90411b82c502ce 0x4ac027806b000e 0x1e00281490092 0x7ca00fc0f10601))) (q (q (w 0x16ec05c41a3841a 0x3141d141f381a2 0x18c163846683ef 0x128c16e849d00b6) (w 0xb1e035849c84f3 0x642528521040d 0x124251823708aa 0x234018808b0a96)) (q (w 0x1274163816302e2 0xcd20b1c4a10962 0x26200ec01d0092 0x12c400e80998c92) (w 0x7624e8181054a 0x129424e809905c9 0x9e200ec2a5003a 0x1bc0b484a501be)))) (q (q (q (w 0x6042338095003a 0x128424e82a502c6 0xcda00ec0fb0962 0xf540f3821f06de) (w 0x22c02482dd0032 0x129c04a86050946 0xa5c23380df06ee 0x160c24e822f0256)) (q (w 0x7624e806b003a 0xa8204cc2c70009 0x9da0b1c4a705ba 0xa8c1e783db04fa) (w 0x87410b82230092 0x19720b4c28f0956 0x284233816904d6 0xc9417284a502c6))) (q (q (w 0x12422a84b5093a 0x21c046804f0946 0x187a0b1c49b0062 0xad40d284a705ba) (w 0x23403d82010406 0x58c25886050032 0x13c01884a3010e 0x191424d849d0092)) (q (w 0x126c250801d0132 0x1744090401d800a 0x106c269403182d6 0x48402e833907a2) (w 0x45c11982c10292 0x66c0d8856f0ba6 0x13c00b859f00f6 0x17a40e580350092))))) (q (q (q (q (w 0x26613a8353034a 0x9ec2ac843501f1 0x72c04c858b00b6 0x162a02dc2f30bd2) (w 0xe0426341218bca 0x5c03d824f022e 0x17a401a805b0242 0x9b412784fe802f)) (q (w 0x134404c858680b7 0x5e00b805b04da 0x13c01980f30b39 0xd42f58033806a) (w 0x112c17884d08133 0x174c0a480308243 0x16b403580ef06e2 0x26409080318b0e))) (q (q (w 0xd41a580170406 0xc200bc01d000a 0x69412f4031806a 0xa04024856100ba) (w 0xb4420583990742 0x46c2f0806d03ae 0xc422584d10526 0x141a5801d0406)) (q (w 0xc426340998512 0x141a58099049e 0x17ac02d4099803a 0xa3c04c82f30066) (w 0x1401a834b002e 0x11aa00bc073003a 0xd42a8824d00d6 0x284018846a80b7)))) (q (q (q (w 0xd2c00b800500b6 0xc40dc4017803a 0x74002834b002e 0x3bc1c08370802f) (w 0x74002834b00d6 0xe841b285e88063 0x134c15084d680b7 0xb0401681d306ea)) (q (w 0x45c2ce84c70292 0x96c02d801903ae 0x27401884c900ba 0xd2c024804f0066) (w 0x5c00e8005006a 0x294030858a8063 0x1401880350112 0x3a00bc017003a))) (q (q (w 0x452007c0150b3a 0x1674062807b0076 0xa0c31182448063 0xee41ba836100ba) (w 0x1414294859880b7 0x16c133802d09da 0x66c0ce82330172 0xd4c2cf81a50376)) (q (w 0x47401d80bb028e 0x75c2b781170386 0xb0429181cb0032 0x3c2a886070062) (w 0x1240278033035e 0x1792007c035041e 0x162c04484310076 0x1401a8017001e)))))) (q (q (q (q (q (w 0x12007c34b003a 0x3c261801d0b0e 0x160c2d084c2802f 0xe040078005003a) (w 0x130c00b806b01de 0x1400e834b001e 0x2e405f8426801f 0xc6003814e802f)) (q (w 0x7cc019c1dd0af5 0x34409586050202 0x5340a8822f0276 0xc40a540358256) (w 0xee16681028063 0x1272019c0330171 0x1d4007405b8426 0x1ee037824080eb))) (q (q (w 0x3a04cc3ab001d 0x97400741038852 0x476219800e822f 0xd22090c06b0555) (w 0xd44016414b80d6 0x1c6038826e82c7 0x6fa0a5c02f0295 0x5ec0ee41698092)) (q (w 0xddc281416b82fe 0x115c0ae84d482f7 0x11ac0bb84d68303 0xbfc01d830682ef) (w 0x44c2b481f08077 0x6c60058004833b 0x6e60d482bb00a9 0x11720ddc20d0641)))) (q (q (q (w 0xc120e1c451012a 0x98a0ebc1370212 0x4ac0e941dd852a 0x161c003817283a7) (w 0xc40ff810b01aa 0x14234846b08ce 0x119c0af814a81ab 0x35423a800508d2)) (q (w 0x2bc2f740d588d6 0x1ac0a581ff0c0e 0xdec002846b08ce 0x20a06ac0d508ea) (w 0x11ac233814b015e 0x35423a800508d2 0x42e200830c81ab 0xbd40a580ef0639))) (q (q (w 0x115407684b28297 0x9c425940ed88ce 0xa4c191844283cf 0x38407784d108d6) (w 0x3c13a802f0b3a 0x31407180050572 0x10120ffc34b000a 0x78c07081410686)) (q (w 0x140ad806b0c0a 0x12bc00781cd0256 0x1274258828f057e 0xd8c15c81ff08ce) (w 0x37c0e941ff8696 0x74e24e84b10256 0x80600781ed0745 0x6c405e4203818a))))) (q (q (q (q (w 0x84e06283a3040f 0x9d41a581ff03a6 0x7fe00781ed000a 0x84e00781ed0425) (w 0x128c111807f095d 0xd8c2d18467051e 0x3d411d847280ff 0x12ac061831b06ba)) (q (w 0x3c100807f042f 0x140ff8213093a 0x99413980ec80ff 0x73404c8185094e) (w 0x234233828f001e 0x12ba04cc005063e 0x9c2248099042e 0x13c0a781ad0042))) (q (q (w 0x84c24e807f0362 0x98203fc1ff000a 0x13c0a7861503ba 0x74419940998362) (w 0xcb41ae84210a1a 0x3b60a680910246 0x127400281430635 0xc2407580d2830b)) (q (w 0x17d41b581cb0966 0x744212843504ee 0x48c19684210832 0x54c22a818502a2) (w 0x168c16482b901da 0x88c1628467051e 0x1fc24e80990946 0x9d41b18005064a)))) (q (q (q (w 0xb4c14f40d383fe 0x115418d8123000e 0x26425180d30092 0xae40028275093a) (w 0x7fc192807f058a 0x1403f82c50392 0x1406781ff064a 0x266162821280ff)) (q (w 0x264095857d0295 0x34e062806301c6 0xc640d5820503dd 0x744207805f0432) (w 0x88411284070792 0x167407086210886 0x73410182b9005e 0x132c24c800f09a2))) (q (q (w 0x38c103805d0982 0x17e03980c501a6 0x156c025804d0431 0xaa2025c223051a) (w 0x129c16e85550136 0x44221834f080e 0x74c06f80e10572 0x9d4192864f0c0a)) (q (w 0x12740318455001e 0x3a4033404d895e 0x6c40278091015a 0x129c16e804a80cf) (w 0x12c404680a10097 0x127c0398035010a 0x12740318455092e 0x127c02540eb8946)))))))) (q (q (q (q (q (q (q (w 0x12e2518455092e 0xde4259815d0679 0x12e25184550096 0x12c25886330099) (w 0x1240d78449012e 0x18c22a806701d6 0x1402f84ab093a 0x12e1a5807f00e6)) (q (w 0x8741a78009008d 0x127425380630142 0x132405084368013 0xa24145800901a6) (w 0x1403f834b0096 0x12e0308004808f 0x6bc046825b0495 0x17400785790b0a))) (q (q (w 0xbc1a684c90732 0x1426784b70096 0xb41b3404b808e 0x52400380e304ce) (w 0x16140b980490246 0xbc077834f0c0a 0x5ca016c1d900c6 0xb41a5404d8152)) (q (w 0x11c00282750096 0x1d41a382bc805b 0x7d408583c28097 0x6a415d808b0042) (w 0x17e002800f039a 0x43a033c1a90835 0x1ac17a81730292 0xd8c002802f01de)))) (q (q (q (w 0x33c0028587005a 0xde40c04073800a 0x86c26440758316 0x10fc22585550146) (w 0x1400785d90652 0x5dc13a829308d6 0x234016836300e6 0xc440aa839a80ff)) (q (w 0x114011818b05d6 0x83408d80770376 0x1324051844b08ae 0x163c2d785550436) (w 0x10f421f838b062e 0x140078441086a 0x23426084cb0932 0xef41a080aa8153))) (q (q (w 0x62a055c2e905d6 0x71420b838b02b2 0x3c11482ef0156 0xf2402280230236) (w 0x8e007820d0626 0x46c01183b300e9 0x14051844b08ae 0x23426084cb0932)) (q (w 0xda41b58311061e 0x1f413b40238152 0x8540e582e905d6 0xa407981190606) (w 0x39c10781c10266 0xf942ac80a50056 0xc2401184c90436 0x3c054836b06d2))))) (q (q (q (q (w 0x12dc02384cf000a 0xa4c23584c10932 0xb41b1817704ea 0x1cc03f84d1011a) (w 0x1240ea81888047 0xaa41f2856104ae 0x9d4016829305f6 0x11c267805d0352)) (q (w 0x8c0cb825b001e 0xa603984b7000a 0x45c024802f0111 0x17426a827f0302) (w 0x133c25b8023032e 0xde40028073008e 0x8e03980290992 0x87c11185dd0945))) (q (q (w 0x12ba014c00f03da 0x128c0c1822d06ba 0x2ec0648199015a 0x5340a78123024a) (w 0x7b400282750052 0x1274256849b001e 0xe7c1b54029864a 0xf3c257856b01ea)) (q (w 0x12c12c81cb039a 0x192425181a90446 0x12b4002800f0092 0xa3c1b185a3093a) (w 0xc94161802308ce 0x75c1ae402d808e 0x17c0e584af0022 0x128c0d482230096)))) (q (q (q (w 0x22c01485fb0362 0x3c19282c3005a 0x11c256849b000a 0x119c1478363093a) (w 0x3d416040298046 0x126c25881d30c0a 0x9d4014802d893a 0x1ac0118047000a)) (q (w 0xa6011849d000a 0x3c0f682d70945 0x11601683250936 0x14144828b0011) (w 0x79a004c0290046 0x7ac18d8175000e 0xf3c0e6856b095e 0x126c024825900ce))) (q (q (w 0x88c00784ad0352 0xa4031802d008a 0x140238023093a 0x24075800904ea) (w 0xa4031804504a2 0x11c011849b093a 0x1da004c00504ea 0x9ac08b40238a7e)) (q (w 0x3bc258402982ba 0x12c2023c4d302e6 0x1182025c4d305ea 0x1c28b85190052) (w 0xbc045859d0092 0x59c25f81d909ea 0x11c269804b0962 0x1ac0024047800a)))))) (q (q (q (q (q (w 0x68a023c04709a6 0xd140b840238046 0xbdc0e580e1050a 0x70a025c30b0c3a) (w 0x117404e840d035e 0x19e036857880bf 0x135a039c1ed001d 0x8c402340758012)) (q (w 0x1f6093804680ef 0x11a03fc337008d 0xc94162409d857e 0x2ae19780468153) (w 0x8d2069c331008d 0xc9411c40e7864a 0x3b6095804681d7 0x11a079c3250585))) (q (q (w 0x18cc023410b8c9e 0x4963018046821f 0x11a093c12d008d 0xc940fc412b8a36) (w 0x52e1238046825b 0x11a0aac3250721 0x7ec02341598c5a 0x5b60b6804682cf)) (q (w 0x11a072c0e5008d 0xbf40234183834e 0x68e1928210830b 0x4c2088c111008d) (w 0xc940ef4131864a 0x1c61928070834f 0x4820ccc3250331 0xc941214121864a)))) (q (q (q (w 0x56e0ad80468357 0x11a03dc32500f5 0xc9409c41ad8c0a 0x6be11780468273) (w 0x11a019c033008d 0xc940974035806a 0x6ee1598046825f 0x262023c2a7008d)) (q (w 0xe640674099864a 0x2425240cf80d6 0x1d426341c1896a 0x70e12d84c880eb) (w 0x18c202fc09b00bd 0xac08a41c98412 0x175a015c0c1023e 0x8f40f840c1876a))) (q (q (w 0x47e2b08209014e 0x2a20aac06b02a9 0x1bc25241cb8a82 0x1242b0808b056e) (w 0x62430f83e50042 0x7404d82090226 0x9ac0d280fb039b 0x30c06e84b305c2)) (q (w 0x115424d84a302c2 0x37624d84ab0106 0x6941f480c105c1 0x7404d81cd0226) (w 0x3ec00ec15d04d6 0x20c06180310966 0x12ac25180dd08aa 0x38c05440c18936))))) (q (q (q (q (w 0x55406283750126 0x14c2c340c18182 0x14c062837080a7 0x3140e581f681bb) (w 0x14e06e802f00a6 0x11541a7801d094d 0x30c19f81370966 0x794038812f08e6)) (q (w 0x12ac054813907b2 0x14c0e0806f0946 0x14c0e0807b0182 0xa940bd401d8182) (w 0x4b414d82f480a7 0x17c134819c8153 0x153c083800f08be 0x56411185030596))) (q (q (w 0x7642b882c9059e 0x2c405b80b5099a 0x15ac025405f89fa 0xf941f3857307fe) (w 0x26c13482a906ea 0x58c144845f0a26 0x140c02f806f025a 0xaec0ec85710342)) (q (w 0x564166801f0a22 0x153c08384cd059e 0x2c405a82c90596 0x1bc054401f816e) (w 0xb3c0ac81a100a6 0x7c26682c903b2 0x2dc058832b018e 0x1452025c005016a)))) (q (q (q (w 0x12c27e800906ee 0xcac0638005003e 0x7e05a80b70162 0x2e2025c36d04a9) (w 0x7c0484053803e 0x1be00f85e680bf 0x20a034c01f00d1 0x7c07f4083803e)) (q (w 0x5e00f80168123 0xc9a00fc01f03e5 0x116204dc1910326 0x9ac22c40a984d2) (w 0x2d61bb84de8163 0x10205bc37509cd 0x11b428f8209012a 0xa2414c829d09be))) (q (q (w 0x139a020c18f031a 0x186205cc61d06ee 0x1dc09581b300de 0x1bc157861880df) (w 0x124092406f80ee 0x100c2af81e90982 0x24c04e84e30c3a 0x3141bb837909ce)) (q (w 0x64c0c7806f093e 0x100405c406f8972 0x63c0c6805507ee 0x187405b40938326) (w 0x24c1bc84e4816f 0x1be03784e109c6 0x3c407681e50009 0x127c25c806f0982))))))) (q (q (q (q (w 0x824054840880df 0x136c0c8818f031a 0x1bc26f800f0127 0xcfc0ed803a8173) (w 0x12e403b8127013a 0x27602784808077 0x2e425c80770bba 0x2dc27140c183da)) (q (w 0x2e40c980c10076 0x137c28f83c30802 0xee0c6818f00de 0x187427380410c31) (w 0x147c1e1840109c6 0x6340c7806f09be 0x10605c80770326 0x10407281db0309))) (q (q (w 0xec272805509c2 0x63428f83c507f2 0x1bc26f8193031e 0x44201dc00f0172) (w 0x4ec02f4041809e 0x2cc2b380f702b6 0x24273405580fa 0x12e2004c03b09ba)) (q (w 0x24c05a403b813a 0xee00780090076 0x534068816b02b5 0x56a037c12501da) (w 0x1bc0c1805302fe 0x3b40a680d10012 0x130425c803b024a 0x12e41cc849e8013)))) (q (q (q (w 0x27c0c3403b80c2 0x2a4204820b089a 0x1364260849f00c6 0x63401d84db00e6) (w 0xee26f8191031e 0x76426d80a90391 0x63400784c1093e 0x11b404a84b9031e)) (q (w 0xee00284df0076 0x108432b80b104a5 0x240c8818d0136 0x127c26081d909b6) (w 0x139427384b9000a 0x2601d837906ee 0xee24e80670009 0x542ce8117099d))) (q (q (w 0x2240c0827f0092 0x15e426a819700ba 0xbc002849d096e 0xdd400ac005093a) (w 0x112a030c03b00ea 0x714031c4c90146 0x23400282e7033a 0xf4c2d7822300c2)) (w 0x19e267800f0456 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(2,158),(3,1121499123834839191),(4,67),(5,14429921439),(7,78),(10,16644522144),(11,824257699667894444),(13,102816082608287),(14,8523359635189951357043),(15,842274846687944858),(17,3837278590188277342222),(20,544992185599336470),(21,1040427732532715665),(22,8486484154293343699058),(24,1121499123901980838),(25,810745801005662322),(26,842273745968218226),(27,123156108115985),(28,123708749971630),(29,14698365088),(31,120407261962382),(32,986406528176349298),(34,8486484154293343699030),(35,8486344547653704138866),(37,36573843362474465589395478),(38,56523849896095909200216214),(40,1040432681274720431),(41,12081004712),(42,70730683667476109621117042),(45,1139514621990125736),(46,1753174),(47,8523238036351483216022),(48,1523872),(49,837758052048044048),(51,69520097361635380436861015),(52,8080516178031825715357),(56,986405978688839795),(58,16913219770),(61,8670956120622178230387),(62,100617462112370),(63,134154512908402),(64,7932942225441545248923),(65,1139513522344231071),(72,98967926169768),(76,8634116658627052036211),(83,562165413741641321675455296180960576946210),(85,134705409581170),(94,8523364137141049614495),(99,98967724851368),(101,1121523315976298665),(103,118210050777247),(105,124808731189362),(106,1277980),(111,118209782366367),(113,129204361674911),(115,117661972979827),(117,119861130453107),(118,102816619585650),(121,15436898419),(124,1711436585058926621),(129,31133418919791602235080726),(133,12013912178),(134,3225274543752966592563240613109839),(135,1058448729051447410),(137,1585320401054588960),(139,4464575984983681204246),(142,3800466176732372926486),(143,562165912425278435820291222274780024029218),(144,8080520683831348682867),(148,127005875372207),(152,8523233532751855820915),(155,1135011021960085660),(156,70730241085226080816947315),(159,1711436585663029340),(165,69520134538887693346340978),(171,129208053096635),(172,1099002566443196530),(173,103366643867762),(177,126456119107681),(179,842274297670320242),(180,542278793643164370757634154528),(182,1098993770350174322),(187,138550948626493),(192,16644522041),(196,3579064710502268796942),(203,118209782218911),(204,8486484176836486152307),(206,31133418919791602369683488),(209,846820508149536202534379257943),(211,6863017558368448749683),(213,986405979695833203),(214,842273747041992818),(215,846779546565034098),(216,1761465),(218,990912328974655647),(220,108203325485547936780312655),(221,8523287577596651708530),(223,542278793642921171429886263318),(224,16913219758),(225,123159665131609),(226,202317119479825),(227,102816284008602),(228,3579064710502537543712),(231,1486246157188956235),(241,9298001285247925452954),(242,986391134678106271),(254,1121523314097250473),(256,127008761364646),(278,284758551601733291994249576486),(292,1544801199554494520),(301,117660227215449),(319,136353804664921),(342,101716571005094),(352,15705358563),(362,120408268595350),(365,37782916796574629366071325),(366,123159665033305),(375,1842008533760098310),(394,3547417),(397,129205167079583),(404,4612167954170353262609),(413,990912328102273183),(421,182),(426,1139513521673158810),(429,103367400792108542871592982),(431,36573806509514315025088537),(448,6899906535768877908119),(450,2028448957264014187371642338213922),(452,96218408771726),(453,3547457),(462,1040432681274695830),(465,1040455773099507878),(474,3449209),(506,12416573609),(531,11812593830),(654,11678122033),(659,3383655),(661,3088753),(677,968374535870169230),(688,3383639),(693,3416445),(704,986391133402873998),(707,102816082550934),(718,1040432130981970062),(722,1612355193964904486),(728,1117010367009792089),(733,102816753819802),(741,15772434575),(743,3481963),(762,113643639274792352479641625),(765,1035928531555958934),(772,1103503417425625244),(773,119311374598343),(779,127007620407462),(780,14765744338),(781,986391685037965471),(783,29319698144468883111936022),(811,3514711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1871702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x9d4037c37500e9 0x5da033c06709aa 0xf5c1c5818b06ee 0xd6429581c480e7) (w 0x3c26a818105ce 0x28c225837900ef 0x22603084cf000a 0xe3c03280370049)) (q (w 0x12400180010116 0x62408e82270042 0x131c04484c9033a 0x1400781a900ce) (w 0x133c030808d0932 0xb540cc40018012 0x1400781ed009e 0x9fa012c49d096e))) (q (q (w 0x9402e800106f2 0x9402e80010386 0x961bc84c88003 0xa441df813f039d) (w 0x29c2b582ef032a 0xf9c0218003023e 0x44c0e4810307ca 0x6a41048189033a)) (q (w 0x17412d8009001e 0x1d413a84d70932 0x1ba01bc3750007 0x12dc00080050082) (w 0x18404680368087 0x13240218001099e 0x40b184d48003 0x95a000c4b70992)))) (q (q (q (w 0x454024811900e6 0x9fc01781510352 0x6c40b2813500ba 0x133c046849d001e) (w 0x18400081810142 0x17201bc4b7000a 0x53c024804f0052 0x115c25b84cf006e)) (q (w 0x169201bc4d5000a 0x13c2938261034a 0x714132827f0816 0xdc05d82e700ee) (w 0x112c267800f09aa 0x400280610146 0x60008379096e 0x17412d801902d1))) (q (q (w 0x1b4020859d0116 0x2341bc84c9005e 0x424e800500c2 0x26201bc06f096e) (w 0x1401b804181c6 0x127425b8001018a 0x8fc0f08384806f 0xd5c07e81bd019a)) (q (w 0x16402b82f705f2 0xc542e784250316 0xf5c1e985610716 0x132c24c82550096) (w 0x46426884d5011a 0x9fc02e813301c2 0xae402a804900c2 0x7b41c4854b0746))))) (q (q (q (q (w 0x2440c08457001e 0x264213802f0b3a 0x1424e80c501c6 0x2401b84b70002) (w 0x2410f807e8013 0x24403e8051027a 0x38c213859d0132 0x1400080c5005e)) (q (w 0x1d2000c49d096e 0x642648377050e 0x16741c481a50c3e 0x9fc1708097041a) (w 0x12422b802f00ba 0x5c1ce80bd01b2 0x2b4057800f07ea 0xac22584b7017e))) (q (q (w 0x26000849d000a 0x2f430580ab06c1 0xbb40fe81a700a2 0x7b400480cb02c2) (w 0x127425b8005001e 0xc01240098002 0xdd403a803b011a 0x5840d3814f009e)) (q (w 0x12dc00080bf000a 0x45a001c4cf093a 0x13c0c0805d04fe 0x2fc002814f0092) (w 0x135424e84b70002 0x1dc0314017899e 0x1354002800f06be 0x9fc00a808d08ae)))) (q (q (q (w 0xc00b81530362 0x260048003899e 0x127400080bf0559 0x34c1004015896e) (w 0xc02880bd0262 0x405f8009002a 0x600284b7093a 0x23c25382dd037d)) (q (w 0x35401f82850562 0x128c04181790382 0x3a4019801908aa 0x14406180490022) (w 0x3b40b38035035a 0x14000806b035e 0xc2c2d882da8007 0x119c2538007011a))) (q (q (w 0x12bc2c08087096a 0x5d40f181290072 0x66c0cf807b0026 0x2cc0bf817d020a) (w 0x39c07581ab0242 0x140358003003a 0x5742fa40038002 0x10ec22a84b3076a)) (q (w 0x119c2c080f9000e 0x1a403884af0512 0x70425a807b0c32 0x2b400180e90106) (w 0x128c0008005003a 0x20c0f281c0800f 0x74056800701d2 0x102003c001000a)))))) (q (q (q (q (q (w 0x1e0028007018a 0x5041c080e900a5 0x534061815b00d6 0x1c0b680ed02ce) (w 0xe00080050006 0xa241818329095d 0xcec224810908ce 0x4c013812100d2)) (q (w 0x20c2a581c1096a 0x42c05680e90102 0x65c06f80cf00be 0x140078003009e) (w 0xa6405240038002 0x4840568079026e 0x11401380c9036a 0x53c02380810a96))) (q (q (w 0x13c0cb80df019e 0xc000800504a2 0x140388580800f 0x172c04540098002) (w 0x1294111822d095e 0x12b400384a30012 0x403580f3001e 0xc2fd8123000a)) (q (w 0x129409c81e48013 0xb641fe865706b6 0x52418d84af0576 0x32405680090092) (w 0x128c0d48001000a 0x3c00184ad000e 0xa422a40098176 0xc40a784b30092)))) (q (q (q (w 0x1c25180010012 0x1822003c003095a 0x564043828500f2 0x6b416080110032) (w 0x2b4035810f005a 0x4002814b02b6 0x161c001c0070006 0x2003c0050002)) (q (w 0x1c0a48003038e 0x6c002800100d6 0xe00280030002 0x14005837705b9) (w 0x1ac00040078006 0x2c02e4009800a 0x8a009c0050006 0x56007811b05ce))) (q (q (w 0x62a00bc0ef0001 0xe2c22480970a3a 0x95c30b83d7007a 0x36c0dd81a5036e) (w 0x1240ba805301ae 0x7401a81af0b76 0x2c0a9800f03da 0x11540098009000a)) (q (w 0x400680e90006 0x149c0dc400d802e 0x1241ac8035084a 0x4007802905ce) (w 0x9ac004800302a6 0x9ac00684ad0026 0x3d425784550026 0x14a006c0170002))))) (q (q (q (q (w 0x34259816102be 0x5c001800101d2 0x7b412481a2801b 0x4c0018153001e) (w 0x28c2244017895a 0x3c0c48015094e 0x3200ac08d000a 0x8400a400d8022)) (q (w 0x9ac00b8581010a 0x1406381610966 0x12b40d48455035a 0x5142dd800f0026) (w 0x4004800d02e6 0x55c0e040118006 0x340b8801102fe 0x432008c0090002))) (q (q (w 0x1c40e084a5000e 0xc0058001001e 0x22c2578013000a 0x2400081ad000a) (w 0x1e00884ad001a 0x702007c1730001 0x74045835500e2 0x2c0078145000e)) (q (w 0x2400681ad000a 0x161a003c0010006 0xc0028173028a 0x1c0048001001a) (w 0x50c0268004800f 0x40018007028e 0x16c0b7400b8012 0x50c06880090002)))) (q (w 0x360058003000e 0x70430d8101003d 0x50c005800f001a 0x140018009000e) (w 0x34b0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h69 h76 h95 h96 h97 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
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
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z2010 u111 111) u119 119),Z3803,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z752,(R Z2324 u111 111),(R Z3967 u15 15),Z752⟩,⟨(R u82 Z1107 82),(R (R Z2748 u119 119) u125 125),Z4132,(R u82 Z1107 82)⟩,⟨Z1536,Z3325,Z1536,Z1536⟩⟩,⟨⟨Z300,Z2065,Z3840,Z300⟩,⟨Z807,Z2368,(R Z4022 u23 23),Z807⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u98 Z1742 98),Z3496,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z405,(R u98 Z2145 98),Z3879,Z405⟩,⟨Z950,(R (R Z2537 u81 81) u97 97),(R Z4051 u29 29),Z950⟩,⟨(R u82 Z1332 82),Z2984,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1827 98),Z3680,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u69 Z646 69),(R (R Z2221 u111 111) u123 123),(R Z3937 u76 76),(R u69 Z646 69)⟩,⟨Z1023,(R (R Z2645 u119 119) u123 123),Z4091,Z1023⟩,⟨Z1429,(R Z3121 u123 123),Z1429,Z1429⟩,⟨(R u34 Z1911 34),Z3739,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u56 Z2019 56),Z3810,(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z775 u95 95) u111 111),Z2329,(R Z3973 u15 15),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2753,Z4138,(R u82 Z1120 82)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z3335,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩⟩,⟨⟨(R u69 Z329 69),Z2089,Z3860,(R u69 Z329 69)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2458 u47 47) u64 64),(R Z4026 u23 23),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1268,(R (R Z2934 u59 59) u61 61),Z1268,Z1268⟩,⟨Z1763,Z3613,Z1763,Z1763⟩⟩,⟨⟨Z512,(R u98 Z2154 98),(R Z3900 u23 23),Z512⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 (R u82 Z2577 82) 98),(R Z4056 u29 29),(R (R Z966 u67 67) u81 81)⟩,⟨Z1381,Z2998,Z1381,Z1381⟩,⟨(R u98 Z1841 98),Z3686,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z654,Z2230,(R Z3944 u27 27),Z654⟩,⟨(R u69 Z1057 69),(R u56 Z2653 56),Z4103,(R u69 Z1057 69)⟩,⟨Z1479,(R (R Z3200 u61 61) u64 64),Z1479,Z1479⟩,⟨(R u98 Z1948 98),Z3760,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u56 Z2031 56),Z3829,(R u69 (R u65 Z232 65) 69)⟩,⟨Z790,Z2341,(R Z3978 u15 15),Z790⟩,⟨(R (R Z1177 u95 95) u119 119),(R u56 Z2768 56),Z4144,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3439,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u69 Z341 69),Z2102,Z3866,(R u69 Z341 69)⟩,⟨(R u82 Z909 82),(R u128 Z2477 128),(R Z4031 u23 23),(R u82 Z909 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2958,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1778,Z3617,Z1778,Z1778⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z2170,(R Z3918 u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z998 82),Z2594,(R Z4060 u29 29),(R u82 Z998 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3071,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1881,Z3719,Z1881,Z1881⟩⟩,⟨⟨(R u69 Z664 69),Z2252,Z3951,(R u69 Z664 69)⟩,⟨Z1064,(R Z2699 u120 120),Z4118,Z1064⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 Z3218 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z1982 u47 47) u55 55),Z3765,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z2046,Z3833,(R u69 (R u65 Z239 65) 69)⟩,⟨Z795,Z2358,(R Z3985 u29 29),Z795⟩,⟨Z1182,(R Z2800 u120 120),Z4165,Z1182⟩,⟨(R u98 Z1735 98),Z3458,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z361,(R (R Z2116 u73 73) u97 97),Z3875,Z361⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2488,(R Z4036 u27 27),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1323 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3632,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z590,(R (R Z2196 u47 47) u59 59),(R Z3926 u76 76),Z590⟩,⟨(R u82 Z1009 82),(R (R Z2620 u55 55) u59 59),Z4079,(R u82 Z1009 82)⟩,⟨(R u32 Z1411 32),(R (R Z3096 u59 59) u64 64),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u69 Z1894 69),Z3733,(R u69 Z1894 69),(R u69 Z1894 69)⟩⟩,⟨⟨Z713,(R (R Z2299 u47 47) u61 61),(R Z3961 u15 15),Z713⟩,⟨Z1076,(R (R Z2726 u55 55) u61 61),Z4123,Z1076⟩,⟨Z1532,(R u128 (R u127 Z3296 127) 128),Z1532,Z1532⟩,⟨Z1991,Z3787,Z1991,Z1991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z2011,Z3805,(R u1 Z99 1)⟩,⟨Z755,(R (R Z2325 u111 111) u125 125),(R Z3969 u15 15),Z755⟩,⟨(R u82 Z1109 82),(R (R Z2750 u119 119) u125 125),Z4134,(R u82 Z1109 82)⟩,⟨(R Z1552 u96 96),Z3327,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨Z307,Z2076,Z3854,Z307⟩,⟨Z812,Z2370,(R Z4023 u23 23),Z812⟩,⟨Z1235,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1235,Z1235⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3500,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2148 98),Z3881,(R u1 Z421 1)⟩,⟨Z952,(R (R Z2538 u81 81) u97 97),(R Z4053 u29 29),Z952⟩,⟨Z1369,Z2994,Z1369,Z1369⟩,⟨(R u98 Z1828 98),Z3682,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z647,(R (R Z2222 u111 111) u123 123),(R Z3938 u76 76),Z647⟩,⟨(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R Z2646 u119 119) u123 123),Z4093,(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3177,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u98 Z1936 98),Z3756,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z2020,Z3826,(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z776 u95 95) u111 111),Z2332,(R Z3974 u15 15),(R (R Z776 u95 95) u111 111)⟩,⟨Z1156,(R u56 Z2755 56),Z4139,Z1156⟩,⟨(R (R u32 Z1632 32) u64 64),Z3339,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨Z334,Z2091,Z3861,Z334⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2459 u47 47) u64 64),(R Z4027 u23 23),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1274,(R (R Z2935 u59 59) u61 61),Z1274,Z1274⟩,⟨Z1764,Z3614,Z1764,Z1764⟩⟩,⟨⟨Z516,(R u98 Z2157 98),(R Z3902 u29 29),Z516⟩,⟨Z970,(R u98 (R u82 Z2583 82) 98),(R Z4057 u29 29),Z970⟩,⟨(R (R Z1389 u95 95) u123 123),Z3001,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1852,Z3706,Z1852,Z1852⟩⟩,⟨⟨(R u69 Z658 69),Z2233,(R Z3945 u29 29),(R u69 Z658 69)⟩,⟨Z1058,(R u56 Z2654 56),Z4114,Z1058⟩,⟨(R Z1494 u95 95),(R (R Z3201 u61 61) u64 64),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u98 Z1950 98),Z3761,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z2039,Z3830,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z791 32),Z2345,(R Z3979 u15 15),(R u32 Z791 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2778,Z4150,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3445,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z2112 u73 73) u97 97),Z3868,(R u69 Z342 69)⟩,⟨(R u82 Z910 82),(R u128 Z2480 128),(R Z4032 u23 23),(R u82 Z910 82)⟩,⟨Z1288,(R (R Z2959 u123 123) u125 125),Z1288,Z1288⟩,⟨Z1780,Z3618,Z1780,Z1780⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z2191 u47 47) u59 59),(R (R Z3919 u15 15) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z999 82),(R (R Z2615 u55 55) u59 59),(R Z4062 u29 29),(R u82 Z999 82)⟩,⟨Z1394,(R (R Z3092 u59 59) u64 64),Z1394,Z1394⟩,⟨Z1886,Z3721,Z1886,Z1886⟩⟩,⟨⟨Z671,Z2255,Z3952,Z671⟩,⟨(R u69 Z1065 69),Z2700,Z4119,(R u69 Z1065 69)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3222,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3773,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z2052,Z3835,(R u69 Z244 69)⟩,⟨(R u32 Z796 32),Z2359,(R (R Z4017 u23 23) u27 27),(R u32 Z796 32)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2805 u120 120),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u98 Z1736 98),Z3488,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z399,Z2117,Z3876,Z399⟩,⟨Z917,Z2499,(R Z4039 u27 27),Z917⟩,⟨(R u82 Z1325 82),Z2965,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3639,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨Z618,Z2200,(R Z3929 u76 76),Z618⟩,⟨(R u82 Z1010 82),Z2636,Z4081,(R u82 Z1010 82)⟩,⟨(R u32 Z1412 32),(R u128 Z3108 128),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u69 Z1898 69),Z3735,(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩,⟨⟨Z719,(R (R Z2300 u47 47) u61 61),(R (R Z3963 u15 15) u23 23),Z719⟩,⟨(R u18 Z1089 18),Z2732,Z4124,(R u18 Z1089 18)⟩,⟨Z1533,(R u128 (R (R Z3316 u96 96) u120 120) 128),Z1533,Z1533⟩,⟨(R (R Z2005 u111 111) u119 119),Z3789,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u56 Z2014 56),Z3806,(R u1 Z104 1)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2326 u111 111) u125 125),(R Z3971 u15 15),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R Z2751 u125 125),Z4135,(R u82 Z1113 82)⟩,⟨(R u32 (R u31 Z1608 31) 32),Z3328,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩⟩,⟨⟨(R (R (R Z321 u5 5) u15 15) u23 23),Z2077,Z3858,(R (R (R Z321 u5 5) u15 15) u23 23)⟩,⟨(R (R Z829 u76 76) u96 96),Z2435,(R Z4024 u23 23),(R (R Z829 u76 76) u96 96)⟩,⟨Z1262,Z2912,Z1262,Z1262⟩,⟨Z1746,Z3505,Z1746,Z1746⟩⟩,⟨⟨Z460,(R u98 Z2151 98),(R Z3895 u76 76),Z460⟩,⟨Z961,(R (R Z2539 u81 81) u97 97),(R Z4054 u29 29),Z961⟩,⟨Z1370,Z2995,Z1370,Z1370⟩,⟨(R u98 Z1829 98),Z3683,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z648,Z2223,(R Z3940 u15 15),Z648⟩,⟨Z1051,Z2647,Z4099,Z1051⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z3198 u61 61) u64 64),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u98 Z1937 98),Z3758,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u56 Z2021 56),Z3827,(R u69 (R u65 Z226 65) 69)⟩,⟨Z777,Z2333,(R Z3975 u15 15),Z777⟩,⟨Z1167,(R u56 Z2757 56),Z4140,Z1167⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3341,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z335,Z2093,Z3862,Z335⟩,⟨(R u82 Z906 82),(R (R Z2460 u47 47) u64 64),(R Z4028 u23 23),(R u82 Z906 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2938 u59 59) u61 61),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1765,Z3615,Z1765,Z1765⟩⟩,⟨⟨Z521,(R u98 Z2160 98),Z3904,Z521⟩,⟨(R u18 Z986 18),(R u98 (R u82 Z2586 82) 98),(R Z4058 u29 29),(R u18 Z986 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3016,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1866,Z3716,Z1866,Z1866⟩⟩,⟨⟨(R u69 Z659 69),Z2242,Z3947,(R u69 Z659 69)⟩,⟨(R u69 Z1059 69),Z2682,Z4115,(R u69 Z1059 69)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3203 u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z1958,Z3762,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z2041,Z3831,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u32 Z793 32),Z2356,(R Z3980 u15 15),(R u32 Z793 32)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2787,Z4152,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 Z1723 34),Z3449,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨Z346,(R (R Z2114 u73 73) u97 97),Z3873,Z346⟩,⟨(R u82 Z912 82),(R u128 Z2481 128),(R Z4033 u23 23),(R u82 Z912 82)⟩,⟨(R u82 Z1316 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1789,Z3619,Z1789,Z1789⟩⟩,⟨⟨Z571,(R (R Z2193 u47 47) u59 59),(R (R Z3922 u23 23) u76 76),Z571⟩,⟨(R u82 Z1000 82),(R (R Z2616 u55 55) u59 59),(R Z4063 u29 29),(R u82 Z1000 82)⟩,⟨(R u32 Z1406 32),(R (R Z3093 u59 59) u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u69 Z1887 69),Z3722,(R u69 Z1887 69),(R u69 Z1887 69)⟩⟩,⟨⟨Z674,Z2276,Z3954,Z674⟩,⟨(R u69 Z1069 69),(R (R Z2721 u55 55) u61 61),Z4121,(R u69 Z1069 69)⟩,⟨Z1500,(R u128 (R u127 Z3291 127) 128),Z1500,Z1500⟩,⟨(R (R Z1984 u47 47) u55 55),Z3784,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z2060 u120 120),Z3837,(R u69 Z276 69)⟩,⟨(R u32 Z797 32),Z2365,(R (R Z4018 u23 23) u29 29),(R u32 Z797 32)⟩,⟨Z1211,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1211,Z1211⟩,⟨(R u98 Z1737 98),Z3489,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z402,(R u34 Z2125 34),Z3877,Z402⟩,⟨(R (R Z938 u23 23) u27 27),Z2513,(R Z4043 u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1329 82),Z2966,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1815 34),Z3641,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z625,(R (R Z2217 u111 111) u123 123),(R Z3931 u76 76),Z625⟩,⟨(R u82 Z1011 82),(R (R Z2641 u119 119) u123 123),Z4083,(R u82 Z1011 82)⟩,⟨(R u32 Z1413 32),(R u128 Z3110 128),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z1905,Z3737,Z1905,Z1905⟩⟩,⟨⟨Z720,(R (R Z2302 u47 47) u61 61),(R (R Z3964 u15 15) u27 27),Z720⟩,⟨(R u18 Z1094 18),Z2733,Z4126,(R u18 Z1094 18)⟩,⟨Z1534,Z3317,Z1534,Z1534⟩,⟨(R (R Z2008 u111 111) u119 119),Z3791,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u56 Z2017 56),Z3808,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2328 u111 111) u125 125),(R Z3972 u15 15),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2752 u119 119) u125 125),Z4136,(R u82 Z1115 82)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3333,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩⟩,⟨⟨(R u69 Z328 69),Z2080,Z3859,(R u69 Z328 69)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2456 u47 47) u64 64),(R Z4025 u23 23),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1265,(R (R Z2933 u59 59) u61 61),Z1265,Z1265⟩,⟨Z1754,Z3524,Z1754,Z1754⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u98 Z2152 98),(R Z3897 u15 15),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 (R u18 Z2560 18) 34),(R Z4055 u29 29),(R (R Z964 u67 67) u81 81)⟩,⟨Z1375,Z2997,Z1375,Z1375⟩,⟨(R u98 Z1837 98),Z3684,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u69 Z652 69),Z2229,(R Z3943 u23 23),(R u69 Z652 69)⟩,⟨Z1053,(R u56 Z2652 56),Z4101,Z1053⟩,⟨Z1478,(R (R Z3199 u61 61) u64 64),Z1478,Z1478⟩,⟨(R u98 Z1943 98),Z3759,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u56 Z2028 56),Z3828,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z789 32),Z2339,(R Z3976 u15 15),(R u32 Z789 32)⟩,⟨(R Z1176 u95 95),(R u56 Z2767 56),Z4142,(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3385,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u69 Z340 69),Z2096,Z3863,(R u69 Z340 69)⟩,⟨(R u82 Z907 82),(R u128 Z2473 128),(R Z4029 u23 23),(R u82 Z907 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2947,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z1766,Z3616,Z1766,Z1766⟩⟩,⟨⟨Z557,(R u98 Z2163 98),Z3909,Z557⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2587 82) 98),(R Z4059 u29 29),(R u82 Z997 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3017,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z1877 u5 5),Z3718,(R Z1877 u5 5),(R Z1877 u5 5)⟩⟩,⟨⟨Z660,Z2250,Z3950,Z660⟩,⟨(R u69 Z1063 69),(R Z2696 u120 120),Z4117,(R u69 Z1063 69)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u128 Z3216 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3763,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z2042,Z3832,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z794 32),Z2357,(R Z3981 u23 23),(R u32 Z794 32)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2789,Z4155,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3456,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z353,(R (R Z2115 u73 73) u97 97),Z3874,Z353⟩,⟨(R u82 Z914 82),(R Z2483 u111 111),(R (R Z4034 u27 27) u29 29),(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3620,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z588,(R (R Z2195 u47 47) u59 59),(R (R Z3924 u29 29) u76 76),Z588⟩,⟨(R u82 Z1007 82),(R (R Z2619 u55 55) u59 59),(R Z4064 u29 29),(R u82 Z1007 82)⟩,⟨(R u32 Z1407 32),(R (R Z3094 u59 59) u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u69 Z1893 69),Z3724,(R u69 Z1893 69),(R u69 Z1893 69)⟩⟩,⟨⟨Z694,(R (R Z2297 u47 47) u61 61),Z3960,Z694⟩,⟨(R Z1071 u81 81),(R (R Z2722 u55 55) u61 61),Z4122,(R Z1071 u81 81)⟩,⟨(R u32 Z1516 32),(R u128 (R u127 Z3293 127) 128),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z1985,Z3786,Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z2064,Z3839,(R u69 Z281 69)⟩,⟨Z805,Z2367,(R Z4020 u23 23),Z805⟩,⟨Z1214,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z1214,Z1214⟩,⟨(R u98 Z1739 98),Z3495,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z403,(R u34 Z2137 34),Z3878,Z403⟩,⟨Z948,Z2525,(R Z4047 u27 27),Z948⟩,⟨(R u82 Z1331 82),Z2977,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1826 98),Z3670,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u15 15) u29 29),(R (R Z2219 u111 111) u123 123),(R Z3933 u76 76),(R (R (R Z639 u5 5) u15 15) u29 29)⟩,⟨(R u82 Z1012 82),(R (R Z2642 u119 119) u123 123),Z4085,(R u82 Z1012 82)⟩,⟨Z1424,(R u128 Z3115 128),Z1424,Z1424⟩,⟨(R u34 Z1910 34),Z3738,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z721,(R (R Z2323 u111 111) u125 125),(R (R Z3965 u15 15) u29 29),Z721⟩,⟨(R u82 Z1103 82),(R (R Z2747 u119 119) u125 125),Z4128,(R u82 Z1103 82)⟩,⟨Z1535,Z3321,Z1535,Z1535⟩,⟨(R (R Z2009 u111 111) u119 119),Z3801,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
