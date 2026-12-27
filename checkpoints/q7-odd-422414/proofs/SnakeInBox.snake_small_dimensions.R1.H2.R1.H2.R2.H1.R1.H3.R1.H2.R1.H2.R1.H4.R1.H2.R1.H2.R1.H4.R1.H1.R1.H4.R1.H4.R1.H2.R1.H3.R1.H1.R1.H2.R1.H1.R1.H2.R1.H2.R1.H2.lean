import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 11437260579116744491030) (lf 208914994659388) (lf 17314234378)) (node (lf 12282175639) (lf 178126521466952) (lf 3490127) (lf 12282175639)) (node (lf 18143888220177) (lf 114912858284177) (lf 102265185058846) (lf 18143888220177)) (node (lf 11879686315) (lf 1612345848116297766) (lf 11879686315) (lf 11879686315))) (node (node (lf 1812062219) (lf 12416639145) (lf 3547567) (lf 1812062219)) (node (lf 32437673631771) (lf 14027399367) (lf 3457387) (lf 32437673631771)) (node (lf 56628003282983) (lf 14564352199) (lf 1523770) (lf 56628003282983)) (node (lf 96768768688294) (lf 1925227) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 25840603750411) (lf 103366643826858) (lf 3244331) (lf 25840603750411)) (node (lf 1286173) (lf 119860593524939) (lf 3187075) (lf 1286173)) (node (lf 11879653543) (lf 12765570287955625000986) (lf 11879653543) (lf 11879653543)) (node (lf 32439284441139) (lf 893005) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 7674566190327676371080) (lf 12684992669) (lf 3211577) (lf 7674566190327676371080)) (node (lf 86441664369572614550798358) (lf 52232104534087) (lf 119856431841296) (lf 86441664369572614550798358)) (node (lf 10994520702001000833034) (lf 121510666338460) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7852171315) (lf 134156727894194) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 1237135) (lf 101167352037526) (lf 3162371) (lf 1237135)) (node (lf 1499287) (lf 14228750536) (lf 3490139) (lf 1499287)) (node (lf 10805829777) (lf 16309248211) (lf 126454441230366) (lf 10805829777)) (node (lf 15906250925) (lf 127558852821190) (lf 15906250925) (lf 15906250925))) (node (node (lf 15944059559947) (lf 833265998702641304) (lf 3473695) (lf 15944059559947)) (node (lf 32437673615379) (lf 15638077641) (lf 3457393) (lf 32437673615379)) (node (lf 11745435815) (lf 14497235142) (lf 126457662455886) (lf 11745435815)) (node (lf 1450033) (lf 1630362445917274154) (lf 1450033) (lf 1450033))) (node (node (lf 11745239183) (lf 102816283967642) (lf 3408175) (lf 11745239183)) (node (lf 121506572230805) (lf 6241787981) (lf 3416479) (lf 121506572230805)) (node (lf 11879653513) (lf 120410684874907) (lf 11879653513) (lf 11879653513)) (node (lf 63225878470707) (lf 202317388120144) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 5570256915) (lf 4228341791) (lf 3473723) (lf 5570256915)) (node (lf 88521357615255) (lf 12322848423588720590862) (lf 86871619387416) (lf 88521357615255)) (node (lf 129204361732267) (lf 6375989279) (lf 129204361732267) (lf 129204361732267)) (node (lf 12685058227) (lf 958579) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1630359) (lf 3825655861) (lf 3260675) (lf 1630359)) (node (lf 119307280490633) (lf 15503794375) (lf 3309923) (lf 119307280490633)) (node (lf 10805780625) (lf 14564368595) (lf 102266795671606) (lf 10805780625)) (node (lf 26941189349391) (lf 127008761233574) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 112711552966797) (lf 32439015923739) (lf 3277089) (lf 112711552966797)) (node (lf 50031738740763) (lf 1663051) (lf 3391859) (lf 50031738740763)) (node (lf 12282355879) (lf 1777753) (lf 126458467762266) (lf 12282355879)) (node (lf 3288670225) (lf 129758144512170) (lf 3288670225) (lf 3288670225))) (node (node (lf 13892968591) (lf 4094124061) (lf 3522863) (lf 13892968591)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 3408255) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 120410617757850) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 133602945179827) (lf 1990771) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 117110136316053) (lf 12685090977) (lf 3547567) (lf 117110136316053)) (node (lf 87971601793174) (lf 114363102445710) (lf 126454038577176) (lf 87971601793174)) (node (lf 128654538801323) (lf 194621209362531) (lf 128654538801323) (lf 128654538801323)) (node (lf 16443187381) (lf 16443408564) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11342651529) (lf 3825639449) (lf 3416479) (lf 11342651529)) (node (lf 7969714099905612644488) (lf 15503843527) (lf 3457383) (lf 7969714099905612644488)) (node (lf 1482925) (lf 14832836821) (lf 126456051843126) (lf 1482925)) (node (lf 11142112670088899641358) (lf 860233) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 43431850270731) (lf 11584834533905444192282) (lf 3260709) (lf 43431850270731)) (node (lf 120409073901723) (lf 120410416455883) (lf 3252619) (lf 120409073901723)) (node (lf 1035927981531660455) (lf 14564270233) (lf 128658296356966) (lf 1035927981531660455)) (node (lf 11879686289) (lf 1941613) (lf 11879686289) (lf 11879686289))) (node (node (lf 44531361898509) (lf 12685107373) (lf 3359031) (lf 44531361898509)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 3539327) (lf 8117414155484147122316)) (node (lf 58827831877675) (lf 6241820701) (lf 58827831877675) (lf 58827831877675)) (node (lf 133053122248883) (lf 1666395641519685682) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 30238650327059) (lf 1515697) (lf 3342663) (lf 30238650327059)) (node (lf 1318945) (lf 5436465225) (lf 119857237147676) (lf 1318945)) (node (lf 4094009387) (lf 16242229475) (lf 4094009387) (lf 4094009387)) (node (lf 30239992635415) (lf 206715166064696) (lf 30239992635415) (lf 30239992635415))))) (node (node (node (node (lf 1171593) (lf 101717107957927) (lf 208914457788476) (lf 1171593)) (node (lf 12282224791) (lf 1679561) (lf 3359067) (lf 12282224791)) (node (lf 1297054836503805968) (lf 1728595) (lf 113260301500446) (lf 1297054836503805968)) (node (lf 12684992683) (lf 1612345848116068390) (lf 12684992683) (lf 12684992683))) (node (node (lf 2885804043) (lf 12416639129) (lf 3383707) (lf 2885804043)) (node (lf 50029859676187) (lf 14564270279) (lf 3285391) (lf 50029859676187)) (node (lf 56628540153895) (lf 14564352151) (lf 126456320278586) (lf 56628540153895)) (node (lf 96768768688270) (lf 59930564976683) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 43432789794827) (lf 103366643826842) (lf 3309867) (lf 43432789794827)) (node (lf 51131384569883) (lf 128656686547147) (lf 3219847) (lf 51131384569883)) (node (lf 12416524455) (lf 12765570287955624935450) (lf 12416524455) (lf 12416524455)) (node (lf 63225610018867) (lf 892973) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 7674638256168252833928) (lf 851282596235411612) (lf 3359035) (lf 7674638256168252833928)) (node (lf 86441664369572614550798350) (lf 52232104534031) (lf 1179664) (lf 86441664369572614550798350)) (node (lf 10994736874783114616842) (lf 121510666272924) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 4094107701) (lf 134156727763122) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 1368207) (lf 100617260679318) (lf 3187075) (lf 1368207)) (node (lf 1253401) (lf 1630279) (lf 3318163) (lf 1253401)) (node (lf 88521223381137) (lf 133055538430163) (lf 128653464518686) (lf 88521223381137)) (node (lf 15906349229) (lf 127558852821158) (lf 15906349229) (lf 15906349229))) (node (node (lf 95118293082253) (lf 1531963) (lf 3490079) (lf 95118293082253)) (node (lf 50029859659795) (lf 15638143177) (lf 3482023) (lf 50029859659795)) (node (lf 127005338443943) (lf 14497235094) (lf 128656685744206) (lf 127005338443943)) (node (lf 3288719405) (lf 1630361895557480490) (lf 3288719405) (lf 3288719405))) (node (node (lf 13892722831) (lf 1548349) (lf 3440943) (lf 13892722831)) (node (lf 103914386137229) (lf 14027432139) (lf 3473789) (lf 103914386137229)) (node (lf 15637815465) (lf 120960977617098) (lf 15637815465) (lf 15637815465)) (node (lf 11289668611578937106450) (lf 202317388120112) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 1220629) (lf 4228309039) (lf 3506491) (lf 1220629)) (node (lf 88521357615247) (lf 114363102478534) (lf 113259898847256) (lf 88521357615247)) (node (lf 129205167038635) (lf 1859683) (lf 129205167038635) (lf 129205167038635)) (node (lf 12148170901) (lf 958549) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1630375) (lf 31339772715033) (lf 3293443) (lf 1630375)) (node (lf 119309428007061) (lf 1646791) (lf 3342691) (lf 119309428007061)) (node (lf 160532187676712) (lf 14832804051) (lf 113261912113206) (lf 160532187676712)) (node (lf 25841409253391) (lf 1908841) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 112161729937549) (lf 11584834534455804051498) (lf 3178789) (lf 112161729937549)) (node (lf 102815008792731) (lf 58829979639883) (lf 3424627) (lf 102815008792731)) (node (lf 127005875364007) (lf 5973385241) (lf 1884262) (lf 127005875364007)) (node (lf 11879702701) (lf 129758144315562) (lf 11879702701) (lf 11879702701))) (node (node (lf 113811198828687) (lf 4094074909) (lf 3277107) (lf 113811198828687)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3441023) (lf 8117288054694580748428)) (node (lf 1400875) (lf 1810525) (lf 1400875) (lf 1400875)) (node (lf 133603213615283) (lf 64329148424243) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 116560313417877) (lf 1548473) (lf 3293509) (lf 116560313417877)) (node (lf 87971601793166) (lf 113813011087502) (lf 86871887822876) (lf 87971601793166)) (node (lf 128655344107691) (lf 194621209395299) (lf 128655344107691) (lf 128655344107691)) (node (lf 12685058197) (lf 206715971502168) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 13490135177) (lf 3825541145) (lf 3449251) (lf 13490135177)) (node (lf 7969822190145161576596) (lf 1892551) (lf 3539303) (lf 7969822190145161576596)) (node (lf 12081004712) (lf 16443449557) (lf 128655075131446) (lf 12081004712)) (node (lf 11142112669538808283150) (lf 860201) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 25840603766799) (lf 103916399648939) (lf 3309861) (lf 25840603766799)) (node (lf 102265185861787) (lf 129206509478091) (lf 3375481) (lf 102265185861787)) (node (lf 3825541159) (lf 119311240331416) (lf 133056342933606) (lf 3825541159)) (node (lf 11879653521) (lf 893035) (lf 11879653521) (lf 11879653521))) (node (node (lf 82209907429036952849072140) (lf 12685107357) (lf 3408183) (lf 82209907429036952849072140)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 86871082516496) (lf 8117414157133615890572)) (node (lf 32438747488267) (lf 121510733455517) (lf 32438747488267) (lf 32438747488267)) (node (lf 133053390684339) (lf 1666395090623021106) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 10671562903) (lf 1515681) (lf 3244363) (lf 10671562903)) (node (lf 18144022470681) (lf 5436465169) (lf 1277980) (lf 18144022470681)) (node (lf 4094042157) (lf 16242262243) (lf 4094042157) (lf 4094042157)) (node (lf 11437260579666835947558) (lf 7852630077) (lf 11437260579666835947558) (lf 11437260579666835947558))))) (node (node (node (node (lf 1368201) (lf 101167352135846) (lf 778303) (lf 1368201)) (node (lf 1302679) (lf 1745097) (lf 3391835) (lf 1302679)) (node (lf 10805829789) (lf 14698586323) (lf 119857371365406) (lf 10805829789)) (node (lf 15906218155) (lf 1612345298024710182) (lf 15906218155) (lf 15906218155))) (node (node (lf 2885902347) (lf 12416622745) (lf 3490065) (lf 2885902347)) (node (lf 50029725442059) (lf 15638012103) (lf 3375473) (lf 50029725442059)) (node (lf 56628540203047) (lf 14564253847) (lf 119860592590926) (lf 56628540203047)) (node (lf 96768768655502) (lf 1630362445917470794) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 43433863667727) (lf 103366643761306) (lf 3375405) (lf 43433863667727)) (node (lf 121506840682651) (lf 128657491853515) (lf 3375485) (lf 121506840682651)) (node (lf 15637749927) (lf 12765570287405265141786) (lf 15637749927) (lf 15637749927)) (node (lf 63225878454323) (lf 130307900154029) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 5570224147) (lf 4228341815) (lf 3391803) (lf 5570224147)) (node (lf 86441664369572614550765582) (lf 52232104501263) (lf 126453501706256) (lf 86441664369572614550765582)) (node (lf 10994736881380184383498) (lf 6376087631) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 93091568025198314593337364) (lf 133605831098546) (lf 93091568025198314593337364) (lf 93091568025198314593337364)))) (node (node (node (lf 1630351) (lf 1515577) (lf 3195139) (lf 1630351)) (node (lf 48930482233367) (lf 179225630408775) (lf 3514795) (lf 48930482233367)) (node (lf 10805813401) (lf 5973385299) (lf 100067235512366) (lf 10805813401)) (node (lf 15906218125) (lf 1044962122311188646) (lf 15906218125) (lf 15906218125))) (node (node (lf 112710479126669) (lf 33539064487979) (lf 3522847) (lf 112710479126669)) (node (lf 32437673615371) (lf 14564270217) (lf 3539313) (lf 32437673615371)) (node (lf 12282306727) (lf 14497136790) (lf 133054732320846) (lf 12282306727)) (node (lf 3288719401) (lf 129207851638955) (lf 3288719401) (lf 3288719401))) (node (node (lf 11745353871) (lf 4094124085) (lf 3457327) (lf 11745353871)) (node (lf 121506572181645) (lf 14832738507) (lf 3359103) (lf 121506572181645)) (node (lf 15637881001) (lf 120960977617050) (lf 15637881001) (lf 15637881001)) (node (lf 11289920815357093109778) (lf 202317387923504) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 99516339658901) (lf 4228309023) (lf 3522875) (lf 99516339658901)) (node (lf 88521357582479) (lf 936862535504150670) (lf 119856968712216) (lf 88521357582479)) (node (lf 129205167055019) (lf 63229100089443) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443154611) (lf 958517) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 891803995751956616) (lf 3825655849) (lf 3326211) (lf 891803995751956616)) (node (lf 119309428007049) (lf 15503843527) (lf 3408231) (lf 119309428007049)) (node (lf 1417385) (lf 16443416787) (lf 119858981978166) (lf 1417385)) (node (lf 11142112670088899674150) (lf 860263) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 1171471) (lf 11584834534455804051482) (lf 3195173) (lf 1171471)) (node (lf 120407194837147) (lf 50033081278475) (lf 3473779) (lf 120407194837147)) (node (lf 15503581351) (lf 5973286937) (lf 1917034) (lf 15503581351)) (node (lf 11879702697) (lf 1062978719843958954) (lf 11879702697) (lf 11879702697))) (node (node (lf 927837191354318991) (lf 4094009373) (lf 3309875) (lf 927837191354318991)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3473791) (lf 8117414157133615939732)) (node (lf 32438747504683) (lf 6241869909) (lf 32438747504683) (lf 32438747504683)) (node (lf 133603213631667) (lf 1666395641519816786) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1237015) (lf 1548465) (lf 3342661) (lf 1237015)) (node (lf 87971601760398) (lf 1712209) (lf 102265050841116) (lf 87971601760398)) (node (lf 1417261) (lf 133606435250403) (lf 1417261) (lf 1417261)) (node (lf 16443220149) (lf 206715971502136) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 92919001391241) (lf 11511025036863824265240) (lf 3482023) (lf 92919001391241)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 3359083) (lf 7969822190145161576584)) (node (lf 1368103) (lf 16443482325) (lf 113262180548666) (lf 1368103)) (node (lf 97318524510375) (lf 15638249672) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 43432789811215) (lf 103916399583387) (lf 3326245) (lf 43432789811215)) (node (lf 119859250954395) (lf 129207314784459) (lf 3424633) (lf 119859250954395)) (node (lf 3825606697) (lf 1794139) (lf 3825606697) (lf 3825606697)) (node (lf 797232803100295312) (lf 7315742765) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 82209907429036952849072136) (lf 103916399599773) (lf 3424567) (lf 82209907429036952849072136)) (node (lf 1302559) (lf 1695823) (lf 100065222246416) (lf 1302559)) (node (lf 58827831894059) (lf 121510733389981) (lf 58827831894059) (lf 58827831894059)) (node (lf 1482805) (lf 133605898215603) (lf 1482805) (lf 1482805))) (node (node (lf 10671562903) (lf 1450145) (lf 3359055) (lf 10671562903)) (node (lf 18144022470673) (lf 5436448785) (lf 95668115193886) (lf 18144022470673)) (node (lf 7315234829) (lf 1892455) (lf 7315234829) (lf 7315234829)) (node (lf 11437260579666835947542) (lf 208914994790492) (lf 11437260579666835947542) (lf 11437260579666835947542))))) (node (node (node (node (lf 1630345) (lf 101167352135830) (lf 25636356158) (lf 1630345)) (node (lf 12282224791) (lf 1745101) (lf 3473755) (lf 12282224791)) (node (lf 10805829785) (lf 16309199059) (lf 1294366) (lf 10805829785)) (node (lf 11879686285) (lf 127008828350631) (lf 11879686285) (lf 11879686285))) (node (node (lf 5033517067) (lf 12416524441) (lf 3408159) (lf 5033517067)) (node (lf 50031738724379) (lf 14564335817) (lf 3408241) (lf 50031738724379)) (node (lf 1324114368627277863) (lf 14161600663) (lf 1687630) (lf 1324114368627277863)) (node (lf 96218677297294) (lf 1630362445917470762) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 10671497359) (lf 846779546229620890) (lf 3359023) (lf 10671497359)) (node (lf 103914386186389) (lf 1679437) (lf 3391869) (lf 103914386186389)) (node (lf 12416589993) (lf 121510733439179) (lf 12416589993) (lf 12416589993)) (node (lf 32439284424723) (lf 15906472108) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 3422773267) (lf 4228341807) (lf 3440955) (lf 3422773267)) (node (lf 86441664369572064459407374) (lf 12322848423588720623630) (lf 128652524994576) (lf 86441664369572064459407374)) (node (lf 102816082665643) (lf 6376087583) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416622771) (lf 2007157) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1368215) (lf 31339772813337) (lf 3227907) (lf 1368215)) (node (lf 101715094446217) (lf 13893181639) (lf 3162467) (lf 101715094446217)) (node (lf 10805813393) (lf 6241820755) (lf 1425454) (lf 10805813393)) (node (lf 1433647) (lf 127558852591782) (lf 1433647) (lf 1433647))) (node (node (lf 112711552868493) (lf 33539064422427) (lf 3178785) (lf 112711552868493)) (node (lf 50029859659787) (lf 15638012041) (lf 3359091) (lf 50029859659787)) (node (lf 127005875314855) (lf 14094483606) (lf 1785946) (lf 127005875314855)) (node (lf 3288719377) (lf 129758144512202) (lf 3288719377) (lf 3288719377))) (node (node (lf 13892837519) (lf 4094124077) (lf 3506479) (lf 13892837519)) (node (lf 121508719730837) (lf 15906480331) (lf 3383707) (lf 121508719730837)) (node (lf 15637749897) (lf 120960977551514) (lf 15637749897) (lf 15637749897)) (node (lf 102816619602099) (lf 202317119488048) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 117108525703317) (lf 4228243487) (lf 3350935) (lf 117108525703317)) (node (lf 87421577519247) (lf 114363102478478) (lf 1245208) (lf 87421577519247)) (node (lf 102266259734699) (lf 194620672491619) (lf 102266259734699) (lf 102266259734699)) (node (lf 12416622741) (lf 134706483601589) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 10268844169) (lf 3825655833) (lf 3350935) (lf 10268844169)) (node (lf 6789122479188201341064) (lf 1695943) (lf 3424615) (lf 6789122479188201341064)) (node (lf 1482921) (lf 14295916693) (lf 1490998) (lf 1482921)) (node (lf 11142112670088899674126) (lf 7047274537) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 25839664226315) (lf 11584834534455803985946) (lf 3227941) (lf 25839664226315)) (node (lf 120409073885339) (lf 12175256455500821782538) (lf 3539315) (lf 120409073885339)) (node (lf 15503646887) (lf 14564368537) (lf 1982578) (lf 15503646887)) (node (lf 11879702673) (lf 129207784521898) (lf 11879702673) (lf 11879702673))) (node (node (lf 1187857) (lf 12685107381) (lf 3424565) (lf 1187857)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 3506559) (lf 8117414157133615939724)) (node (lf 58827026571307) (lf 6241869853) (lf 58827026571307) (lf 58827026571307)) (node (lf 102266796671155) (lf 1666395641519816754) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 30238650343447) (lf 1548449) (lf 3211591) (lf 30238650343447)) (node (lf 87421510402190) (lf 5436465229) (lf 113260167282716) (lf 87421510402190)) (node (lf 3288703019) (lf 15705358563) (lf 3288703019) (lf 3288703019)) (node (lf 31339772796951) (lf 206715971371064) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 900812294652559497) (lf 12416639157) (lf 3514795) (lf 900812294652559497)) (node (lf 1269787) (lf 5973352521) (lf 3391851) (lf 1269787)) (node (lf 30239724216359) (lf 14832803989) (lf 119859250413626) (lf 30239724216359)) (node (lf 96218744414351) (lf 15638003880) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 43433863553039) (lf 102816351084699) (lf 3211559) (lf 43433863553039)) (node (lf 119859250970779) (lf 129207314800843) (lf 3449251) (lf 119859250970779)) (node (lf 7046766601) (lf 12765570287955625001034) (lf 7046766601) (lf 7046766601)) (node (lf 1466419) (lf 7315742765) (lf 1466419) (lf 1466419))) (node (node (lf 6493974569610265067656) (lf 12685058205) (lf 3522871) (lf 6493974569610265067656)) (node (lf 17044242358287) (lf 44535523139599) (lf 113259361976336) (lf 17044242358287)) (node (lf 58827026554891) (lf 121510666338508) (lf 58827026554891) (lf 58827026554891)) (node (lf 3825639475) (lf 134156727894226) (lf 3825639475) (lf 3825639475))) (node (node (lf 1253527) (lf 103366442483872) (lf 3457359) (lf 1253527)) (node (lf 18144022437905) (lf 114912858316945) (lf 100066161770526) (lf 18144022437905)) (node (lf 90673421238059478307651596) (lf 1612345848116297798) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 11437260579666835849238) (lf 208914994790460) (lf 11437260579666835849238) (lf 11437260579666835849238))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f627181af0a1d 0xbba29fc2a70511 0x112a2a0c2f30542 0xe542994543897e) (w 0x151e17f82ee8a8b 0x148225ec4bf0979 0xdd41c445498162 0x153619c82888a97)) (q (w 0xfca223c4cf088d 0x2c429143f3872a 0x135c203454f8a62 0x1546215841f09af) (w 0x1334203455381ca 0x155625d84238846 0x118a2abc4cf0975 0x122c21d4463899e))) (q (q (w 0x1566140811308e6 0x12622adc55507ed 0x155c22c4499883a 0x157615f834a8aaf) (w 0xfd22afc145073d 0xc241a545618aaa 0x159600482f08ac7 0xbc42b3c2cb0a7d)) (q (w 0x15ae26784a48ad3 0xc0414444cd899a 0x1084216430185fe 0x10962468424885b) (w 0x6522b6c16d034d 0x111c252456f824a 0x15ce03a82068ae3 0x38a2bac07f0659)))) (q (q (q (w 0x15a417945778162 0x14bc1b385068ad3 0x15ee0ae81968af3 0x3da2bec135071d) (w 0x7c41f8457f810e 0xfb412683fe8b03 0xa84153832c8b07 0x107422681988b0b)) (q (w 0x46a214c0e50852 0x1f40784587844a 0x162e03e80f48b13 0x162223fc4ab08fd) (w 0x1234240458d820e 0x163e20d845c8903 0x11aa241c4cf0905 0x1324232446b883e))) (q (q (w 0x12222c9c4270b23 0xa54175446b88d6 0x134e26984068b2b 0x15322c3c2270b0d) (w 0x1074226454d866e 0x116626784588b2f 0x101c22684ab09a9 0x11422ccc199089b)) (q (w 0x132426344518842 0x107e20f842a8b37 0x10f2215c1b30235 0xeca20bc113082e) (w 0xdd41d8443d82da 0x167e26484848b3b 0x11722d0c28f05e1 0x33c039445d8a86))))) (q (q (q (q (w 0xe0a067c1f3063e 0xdb42854383872a 0x168e1b685348a87 0x28c29745a58a6e) (w 0x9bc21445a789f6 0x95c0e782408853 0x107620e84a88b53 0x12a627d83570a5d)) (q (w 0x12722d5c3e907ed 0x16be25d85ad899e 0x16c6128815d046d 0x8a608a81190451) (w 0x16ce158830306a1 0x1272259c4bf0965 0x133c257449d8ad6 0x133e14b8014895f))) (q (q (w 0x16d628a81250a61 0x116a2dbc4af0949 0xbca22dc4b10992 0x12ec1fc45b9852e) (w 0xf3424e83a88b77 0x149c1b2852e893b 0x10cc26084088b7b 0x12c22dfc1130002)) (q (w 0x12bc25d44b18992 0x170e10b84ee8b83 0x102620584090001 0xf62205c59b094d) (w 0x155c1fc44a787d2 0x6040b9455783fe 0x171e10b84e88b8b 0x172620281c90471)))) (q (q (q (w 0x11b22e5c1250335 0x1d407b44218842 0x1736092838488db 0x3d2231c4630989) (w 0xee41d845cf809e 0x85c08384ee8ba3 0x175615f82f28ba7 0x116e0fd845b07b1)) (q (w 0x141a23ec56b08f9 0xafc2b5c52706d2 0x54c0d345d78af2 0x176e0b681a28bb3) (w 0x5260a08149099d 0x1282267c4050b95 0x11a623484a18956 0x8da255c1c90469))) (q (q (w 0x127a234c3a908d2 0x108411945cb8992 0x15c62b881968bbb 0xfe22efc04f0b79) (w 0xeec20143f98726 0xeac17083848bc3 0x106420d849f092e 0x5740cd84490896)) (q (w 0xd42170c40506da 0xeec1e644198612 0x125e25f84968837 0xcba24fc29505e5) (w 0x179600785e38026 0xcaa2f3c3190511 0xb341a645e98546 0x17b61a4832e8bd7)))))) (q (q (q (q (q (w 0x82a2f7c297065d 0x17041ec45f1837e 0xa222e0c3e907ee 0x12841d445f38626) (w 0x17de02982f28beb 0x17e60e081c70b7d 0x9122fdc1d50415 0xa1c1b145fd84b2)) (q (w 0xc24195436186c2 0x15d62a6857486c7 0xbaa18ec31d07bd 0x17a419745ff857e) (w 0x143401d84dc8bd3 0x17ae2f583508c03 0x156a213c4c9084d 0x167c268460387d2))) (q (q (w 0x181e203833f0c0b 0x182615482a1071d 0x382305c3bb0749 0x1212306c0b104d2) (w 0x2840704427884e 0xa54197448584d2 0x18462a8860c8c1f 0x1342309c4d1080d)) (q (w 0x131e20384c70992 0x11d414044d187fa 0x185600b809688eb 0x143230bc4c507fd) (w 0x1354203450d84da 0x8e421084d889ab 0x11c422f4619880e 0x101c0fe84d908bf)))) (q (q (q (w 0xca4008832a88e3 0xbbc00682ea8c37 0x187e00482f28c3b 0x8d2310c5ef052e) (w 0xc6430d462384a2 0x189e22f82008c4b 0xf7c1f281ed07e1 0x15562aa83f28c53)) (q (w 0x18ae102800f040d 0x101a316c3750c51 0xe541bf44cd899a 0x18be14c839086ff) (w 0x157e1c4855f0721 0x119623284c90c25 0x2c411c44c9846e 0x18ce05883428c63))) (q (q (w 0xd2a140c4730501 0xdac1ef434b857a 0x1226246848888e7 0x8d2160c2c1075d) (w 0x214197446588ca 0x13f628684fc891b 0x143620386050681 0xca2302c25b0485)) (q (w 0x4741c04635852a 0x18e601e80e28c6f 0x18322efc5df0af1 0x174c2b5460d86ce) (w 0x104e20980008c77 0x220ac4150001 0x103c000440d881a 0x62088000881f))))) (q (q (q (q (w 0x44a208c4330225 0x10dc0894433886a 0x10de21c8112886b 0x5fa089c43b0225) (w 0x115c0f2417f888a 0x101e26c840683cb 0x123a0f2c4bf03c9 0x130c20644398982)) (q (w 0x10ce2618432881b 0x10d2207c4b9081d 0x128c00044358972 0x10de25184368003) (w 0xa02209c48b0825 0x11bc20a42818916 0x10ee13385b0882b 0x1562222c0a70c45))) (q (q (w 0x60c0b8429f853e 0xf3222bc2490486 0x104c22a446f899a 0xc76189831c88ab) (w 0xc561f0831507c9 0xf8a239c30308e5 0xeec237448b8606 0x123e14d832e88df)) (q (w 0x128e26b841f01c1 0x100422283d30681 0x12e60c283c687a7 0x15ca25fc3af076e) (w 0x11c07a44c1837e 0xfcc2d7860a8987 0x3d226cc3e906da 0xf042ac457380ea)))) (q (q (q (w 0x13341e445af8786 0x16c615f84be899b 0xf4e1ab80a707a5 0x188e05183570681) (w 0x181a31ec00d065d 0x1f419546078566 0x19061dd83fc8c7f 0xd02321c30b0651)) (q (w 0xeba322c09f0606 0xc1c1ef464786ea 0xa441c746498636 0x3ce02380f28c97) (w 0x193614d807f065d 0xcb2327c089091d 0xc2430d46518516 0x19061f486408ca7))) (q (q (w 0x19561c882a50715 0xdd432382cd0581 0x191e14d832c8583 0x92412281e903b1) (w 0xbdc1e083c88caf 0xa1414886428cb3 0xd741ad82888cb7 0xedc16b84b886b7)) (q (w 0x214323435d875e 0x1976042832c8973 0x82c10481e703b5 0x20e04181370cbf) (w 0x5ba2b3c3110acd 0x19861d783b7078a 0x14fa331c0890c8d 0x90229fc31905a6))))))) (q (q (q (q (q (q (w 0x7404e466583b2 0x7540b582408ccf 0x19ae03b80e08cd3 0x17a336c2d30511) (w 0x754315466f8056 0xf4e12883d28ce3 0x5ba339c2950711 0x1594196416f830a)) (q (w 0xd6c1a74185852e 0x19de15f861c8ceb 0x157a33cc3e90801 0x48c1c0467b8556) (w 0xb342f34397872e 0x19fe17a81848cfb 0x75a2a3c2bb0a8d 0xb342f9468183d2))) (q (q (w 0x72e22981ca8be7 0xc2a229c6610b61 0x19ec1c446618622 0x1a0e16a82888cf7) (w 0xe7a342c36b0701 0x16ba343c2ab0296 0xca344c3ed07d6 0xdd42af42d185a2)) (q (w 0x1a2e0b682488abf 0x692346c00f0349 0x54c0d1468f836e 0xcb418885688d23) (w 0x16ba349c5ef052e 0x3d234ac3990736 0x21407b4697810a 0x2a405684148d33)))) (q (q (q (w 0x2ac05784128d37 0x9140f482488d3b 0x12602481a48d3f 0x17160d285c5034d) (w 0x902162c2cb0589 0x97c08d46a183a6 0xcb2352c2610d47 0x11cc30546a7801a)) (q (w 0x4ae09581a088e7 0x1aa612c82570235 0x1aae0d1800b0341 0x17fc1d785850d05) (w 0x17c62f885168d07 0x12bc0cc83db024a 0x101425684a508a2 0x10ec23185e08d5b))) (q (q (w 0x12c178443b84a2 0xc641a64463852e 0x4740cc46af8512 0x1ace14b856a8d63) (w 0x15aa35ac4970701 0x114435846b78c42 0x17fc29f83288d63 0x10d423d455d8aba)) (q (w 0xcb20f0c2b703c2 0x242b442b7801e 0xe4c08e8556886b 0xfe21c4c3890722) (w 0x179422c838f0976 0xdec1f181bf03fa 0xc6c27782170712 0x1d42ae8405066e))))) (q (q (q (q (w 0x18d404485170662 0x15ac3078579052a 0x183c14a8635086a 0x136429943898ad6) (w 0xcc42ae85350712 0x15e42b586b70562 0x10d21fcc5370652 0xcbc1bb83f90c92)) (q (w 0x15e42b5855d0652 0xca62b582970712 0xe260d282750485 0x4840af815703c1) (w 0x65c30583db07aa 0x11442d684af0332 0x169420d84ad094a 0xdf41bc86830a6a))) (q (q (w 0xc0c19e82dd080a 0xd419183090a6e 0xa9c14482c705ea 0x14f4287834905d6) (w 0xc142b480510096 0x15ac19483210af2 0x54c228819683c3 0xdec1e783b3095a)) (q (w 0x14cc1c783910726 0xb54287853d03c2 0xa24028800b0096 0xbac01a82f5054e) (w 0x15ac20283490ad2 0xc842bc83050612 0x175c1a741e18652 0xc8433d42a78af2)))) (q (q (q (w 0x1442b442c78652 0xc842bc83050ad6 0x1ab420d43938652 0x143c19185370606) (w 0xb1c29985a50a6a 0x15e4194830906f6 0xe4c29e81e1054e 0xbac15884d88727)) (q (w 0x2c025839305ea 0xc8419885370ad6 0xdec16385330a6a 0xa9c2bc83290612) (w 0x15ac2b4803503c2 0xca41908579060a 0x106c0ae857083c3 0x78430f832c854f))) (q (q (w 0x182a163c6b30ad6 0xc0c1ed84b50942 0x169429a82b10a6e 0xa3c15b86090a66) (w 0x15ac18282b90512 0x15e4194830903c2 0x5c2175c2c70bae 0x92412181830712)) (q (w 0xbac0df81c90a42 0x175c1a483090a6e 0x22428b8009056e 0xae4144828f065a) (w 0xb1c0f08329060a 0x7840c2856b0af2 0x18742b541858ad6 0x15e41948185068e)))))) (q (q (q (q (q (w 0xd1c004854083c3 0x61416982890b0a 0x7842bc8329060a 0x17ac35741858ad6) (w 0xa3e026818483c3 0x179415cc27d0349 0xa3c0c2808501ea 0x163c31d81fa858f)) (q (w 0x68c0a985c908ce 0x4c428b81c904fa 0xc2429b82b9023a 0x148404280f5058e) (w 0x16f4202809f0172 0xa3c34c8185051e 0x198419642c7830a 0xc86042818485d7))) (q (q (w 0xd441a783130cd9 0xbc2150c2a10653 0xd1e2fb82c5858a 0xe2617885670659) (w 0xe4e14b85ef0bee 0xb1a1fcc1070675 0xa3e0c2828f0726 0xa3a163c3bf07fd)) (q (w 0x1a5c0c2428f8642 0x10d618483e4877f 0xc241ef81ed07c9 0x7b40eb83e483db) (w 0x18ec2d541ed8612 0x11ee099820888b3 0xe4e02980850725 0x3d218dc31b07e1)))) (q (q (q (w 0x12b60c280850bbe 0x6fc0e4820b0a2d 0x1506147853c89b3 0x6142abc08501e1) (w 0xefc02385408abb 0x17242f84047830a 0x65c22485910472 0x143c202815d008e)) (q (w 0x148404f8035051e 0xc2429b800b0172 0x1574077800d065e 0x11e2568185077e) (w 0x5be1db816f075d 0x119c25983db06d6 0x145c0e48251046a 0x14dc02385350cbe))) (q (q (w 0xcbc18183490612 0x148427d800b001a 0x27c05c80b501de 0xa3c20283bf0aba) (w 0xbba023c185095a 0x822077c2f30542 0x42429e42a184f6 0xa3c023818505df)) (q (w 0x6140748692877f 0xc8407b40e9808e 0x652074c18501d2 0x7240fd432188a2) (w 0x127c1c4860e895b 0xa541c74389852a 0xaac152832c8a83 0xaac0a7801e854b))))) (q (q (q (q (w 0xa6c3238015071e 0x66408e81250a66 0x149c271803f080a 0x7e14780e90a1e) (w 0x151414d85ed0765 0x143c0a9815d0a6a 0x16f405c8521051e 0xbec1e683b9079e)) (q (w 0x11c0c2810909c6 0x8e21dcc3bf0a4e 0xa409f83b90bf2 0x1741e783cd02fa) (w 0x164421284a500b6 0x7c224844f088e 0x424271803f05f6 0x3e420283bf020e))) (q (q (w 0x27c147850f008e 0x13ec29380b90a42 0x3a42de80f7016a 0x172c24a401f830a) (w 0xb9417183850756 0xc2429b82e106da 0x143c2de811d0bca 0xa840234029851e)) (q (w 0x17601f819880b7 0xc241bc828f02dd 0x16f402d81370bca 0x14d40ae8028827f) (w 0x17942998349027e 0x7c28b805b026e 0xa3c28785210a4e 0x16f40c280f70172)))) (q (q (q (w 0x7e0c2808501d2 0x614128810509f5 0xfa41eb4029808e 0x101411984670966) (w 0xa4147850f02ba 0xa400584d88053 0x614023801f01da 0xf6a014c53306da)) (q (w 0x172c25883ab0b66 0x16e1b684cf0892 0x145c02d81530cad 0x11c00f80eb006a) (w 0x14dc147850f030a 0x9c4104405b8b7a 0x16c07582450016 0x61407680290a42))) (q (q (w 0x14dc299801f008e 0x19e41fd83f681d3 0xcb410683530662 0xac40068209069e) (w 0x66c1d583a7023a 0x12ec26280e902a6 0x12d425784510942 0x101402d83db096e)) (q (w 0xa3c28780eb006a 0x614076863d0606 0x14cc1b6801f008e 0x16f429b80290a42) (w 0x16c0df845680b7 0xa3c29b80290a42 0x614023801f01d6 0xd741a740298742)))))))) (q (q (q (q (q (q (q (w 0x112c25e845880b7 0x145c19880e9899e 0x2c006820b065a 0xd40df824902a6) (w 0x14cc147850f01d6 0x3b431e83090a6e 0x16f400f8047030a 0xd40748516827f)) (q (w 0x14dc299828f0a1e 0x614076863d0612 0xcc42de801f008e 0x82410685c081d3) (w 0x34196833101d2 0x14dc18181530016 0x614076863d0612 0x4fc2de801f008e))) (q (q (w 0x13142e883fe81d3 0xc0c1f483d9095e 0x92c09f83790a6e 0xa429a80e9048a) (w 0x16f4076863d0612 0x614023801f01d6 0xd3c16b83b48053 0x18ec22d40e9857a)) (q (w 0x11c20281250392 0x197a09fc28f0a1e 0xfa409f416f8016 0xa4290816f0a2e) (w 0xc2429b83030a66 0x11c0c280ed0c7a 0x1942014c5bd003e 0x341c8413f8662)))) (q (q (q (w 0xa440f0416f8016 0xfe20bec32f0656 0x2c182838f054a 0x3ac0be8647001a) (w 0x7c07680290b7a 0xe72014c047030a 0xcc41964047854a 0x7c027802881d7)) (q (w 0x441c8401f830a 0xa609285328023 0x9940e0824d0465 0x5f61dd83fe81db) (w 0x6161d882cf076d 0x78601f804509b5 0x784281803b09bd 0x8e617d83ce83c3))) (q (q (w 0x926137826b09fd 0x145a138c0450aa5 0xb403140298052 0xa8618483de851f) (w 0x110a15ec5dd080d 0x5860b082cf8826 0x3d2170c1b50855 0x13f2171c07b009a)) (q (w 0x11f417342498492 0x101417d82b30836 0xf8418a858085cb 0xed61ba8390873b) (w 0x6821dbc3750715 0x2621dcc1470286 0x99c290401b8036 0x9ec07a804d0a1e))))) (q (q (q (q (w 0xefe1328517010e 0xfe620b849306e1 0xbaa1dfc3bf0a41 0xb0a1fdc5e50026) (w 0x3da161c3510bd6 0x82a1a8c085009a 0x13434b44058262 0x18f2215c27b084b)) (q (w 0x145a175c00d05d6 0x14b2223c50f04d6 0x9ac287444987d2 0xc2c2fd84468897) (w 0x10ac197832d0622 0x2e407a800b001a 0xefc13d808501e2 0x113e1b68518877f))) (q (q (w 0x141a22cc425088d 0x119e28b845b84da 0xf9c245445988b2 0xacc17d849c88fb) (w 0x12561dd850a8917 0x69224ec16d0d55 0x12c60b784af826a 0x1a32024c1290091)) (q (w 0xb2414f44b58012 0xf240bd813d03c6 0x5ee1e583ff07fa 0xa7e08a81730771) (w 0xd0a1dcc3950795 0xeec26643fd8566 0x1336155839e896f 0x5741d344cf829a)))) (q (q (q (w 0xaac151854a89b3 0xf8418a83f08557 0xaa6154839e862b 0x812132c2650a2d) (w 0x4c410441db83b6 0x9a4283842b010e 0x996133850f04ca 0x99e07a800b0411)) (q (w 0x6921f8c0810411 0x19aa215c14b028a 0xd9c31944fd81f6 0x101604484048a5b) (w 0x18e22a5c3670c45 0xd9c2bb455d86d2 0x159e004863c86cf 0x181a134c26906cd))) (q (q (w 0x14c1a3436786ca 0xd1e1b6838080a7 0x46a077c2bf01dd 0x8222b5c221043e) (w 0x19541cf45718012 0x118410e438b8716 0xbec293421d8866 0x6141e3443389c6)) (q (w 0xe5429d41858762 0x4640b885a888c3 0x15de10d85588a77 0x46a2bcc1d50739) (w 0xe541fa41cf839e 0x169609481a08b0b 0x5b42d4c27d0d55 0x16b613e84588b57)))))) (q (q (q (q (q (w 0x102e2f0840b0835 0x16ce0dc81bb039d 0x3aa2dec0890411 0xa8c2f340eb801a) (w 0x15c2151c32b065e 0x6241d845718016 0x6bc26d45c1830a 0x16f609b85bc89b7)) (q (w 0x81c104812f039d 0x131e26386788b93 0x10061a0847d0801 0x135c2118489098a) (w 0x17460da812a88fb 0x144a0fec1c903f9 0x13e22ebc529024a 0x57423444f98142))) (q (q (w 0xacc297446984ca 0x2c427c45dd8a4e 0xce01980da89f3 0x13ca256c2650959) (w 0x138a279c0a70162 0x6fc31540ff81fe 0xc8619084068bbf 0xc242f582a30699)) (q (w 0x17b613284d48547 0xf1a232c26508c9 0x11429343c785b6 0x152e213854a8bdf) (w 0x354068802d06bd 0x17de13785068be3 0x15ec28d81250a71 0xeec26c45398332)))) (q (q (q (w 0x90410181a089b3 0x17fe17d846e8407 0x19c2303c1290349 0x4dc1f845798af2) (w 0x188e24883708c13 0x692319c4a1074d 0x102231cc5710262 0x18cc2f6463b815a)) (q (w 0xe8c1a146518776 0x167c20043a38806 0xd434844018b36 0x19ae01a81a48cbf) (w 0x1572255c2650955 0x47c0fd45518aa2 0x37c100466d842a 0x2a431d46798336))) (q (q (w 0x47c341c4110c77 0x8cc0768679049e 0x108422f84510c32 0x1022346c265080e) (w 0xdcc1c0469180f2 0x56c08f85f88d2f 0x57415e469982aa 0x6b434442bd84ca)) (q (w 0x104421c836e8d13 0x1abe02084128d5b 0x6260c081890765 0x822359c04504d1) (w 0x1ade072811d00ea 0x19e03384550399 0xbb20e6c051095d 0xf141d942ed8516))))) (q (q (q (q (w 0x11407243c582d6 0x12be092859888ab 0x101c03a86b10411 0x6fc23245998aa6) (w 0x1ae609781da8d63 0x18235dc1c908c9 0x74c12146bd85b2 0x14ae1dd852a8d7f)) (q (w 0x46a318c15d0c61 0x38c26d46c18302 0x1b0e228842d0332 0x138c219803f054d) (w 0x4640de46c58a4e 0x11428046c7822e 0x6bc26f46c98a3a 0x141c050855c89bf))) (q (q (w 0x3e4086810709f6 0x1b2e07e84fa8abb 0x9fa35bc6b70331 0x1b3e08786cd8372) (w 0x822334c2590cd1 0x192431445e38bc6 0x1b3e13086ce8da3 0x17c2369c387065d)) (q (w 0x4b410445f1817e 0x19ec196412d8112 0x183c14a83dd0dab 0x82c00586928daf) (w 0x12e02586928db3 0x15ae334856b0ce1 0x17ee04481370bf5 0xbc2334c2950da9)))) (q (q (q (w 0x3c1c546d58552 0x114e15f84528db7 0x9fa35cc1170d71 0x172236ec25b021e) (w 0xcc433146df8112 0x1b8e14a832c8dc3 0x14922ddc4230b75 0x38402286c90162)) (q (w 0x16ea364c5f701ca 0xa542b446e5872a 0x1ba60d581128dcf 0x9fc0de81810b81) (w 0x74408d41818d4a 0xfa40be41bd8c56 0x1bae1dd84d082fb 0x812376c2230c11))) (q (q (w 0x1b3c2d985c9001e 0x9fa2d9c25b04fe 0x1b322e4c25b021a 0x21c13346cd84b2) (w 0x1bbe04385e284cf 0xe32378c3e90aa9 0xc242b346f387ba 0x6360c683c68deb)) (q (w 0x8da11ac2650469 0x994119423784ca 0xf1e13284448467 0x13f2222c2650af5) (w 0x994153426d84da 0x12be13584ae854f 0x14e227ec2650c31 0xda4138453984ca))))))) (q (q (q (q (q (q (w 0x132613284c884e3 0xf4a2aec2650ab9 0xda42a843d384ca 0x154613286c486d3) (w 0x1b0a2bdc26f0cf1 0xdd41ef46198bee 0x19e6083858a87bf 0x19b20fec26503f9)) (q (w 0xd941fe466d84d6 0xff6132863086cb 0x15fa138c26f04e1 0x2e41fd45718ae2) (w 0x21c1048571010e 0xeec29a43fb84f6 0x14f401d86b68ae3 0x4442bfc18f09c6))) (q (q (w 0x1812318c0f90446 0x28429040b7816e 0x107c10380e303aa 0x1ade2a984d700ea) (w 0x15fa05dc0bb0699 0x135426b8597083e 0x14ba1a6c5f70a0e 0x12a426346c387a6)) (q (w 0x3ec24246c58a6e 0x1b1c12f827e8def 0x13ec08e81db0df3 0x15fc01d80fd0332) (w 0x3f60c784e30a7a 0xe6c1cc82fd0ab1 0xa9e17d82a683b7 0x14ba17ec18b0309)))) (q (q (q (w 0x4cc1c543c7878e 0x14dc37885328ab3 0x600081ca8aff 0x72e2dd860308c1) (w 0x118627186cb0a0d 0x14d22ccc03b0b31 0x108c262853702fa 0xefe1df85f682fb)) (q (w 0xf62365c0fb09f5 0x6fc18182390b6e 0x81c2f183e90a8a 0xbbc27185370a4e) (w 0x158211cc109010e 0xbbe29b83e90a8a 0x7541bb853b0629 0x14dc36184fa83ab))) (q (q (w 0xf3c34483c887b3 0x1a5a1e4c39507ea 0xa0420b84910242 0x19641fa83ed08ea) (w 0xccc20e84990976 0x5d42f68423066a 0x13bc2a285270dca 0x5ea090c5330236)) (q (w 0x86419a83330b5e 0x166428341758436 0x43c082853d09c6 0x51436d421b81f2) (w 0x516339862f0cd2 0x13ec290825102f9 0xa9e0d782a682fb 0x158a20bc2210d71))))) (q (q (q (q (w 0x11a41a984a90562 0x94405083bb0876 0x13ec29085070a6a 0x94405082348a77) (w 0x159c3308646846b 0x21c07880f50172 0x166622884448ac3 0xa6c26786f30415)) (q (w 0x3d42b38647026e 0x18a22d7c08704ce 0x2ee18480bb063a 0xf8429781bf07f9) (w 0x12f41fa83e70542 0x151420384d30842 0xddc29085350a0e 0x5ce0b981a08543))) (q (q (w 0x824145811d0705 0x2060408223065a 0x4440bac17509dd 0x13541a6859b083a) (w 0x15141f4857f0c26 0x3e42fb853705de 0xfec28783fd84f6 0xfec13d85bc87f7)) (q (w 0xbba1fdc27b0ce2 0x5d21dfc20d077e 0x125c20e80818102 0x134c26a83310b36) (w 0x17dc177857f0c26 0x15141f483bf04ce 0x143c0bac5330a6e 0x11841a645b787f6)))) (q (q (q (w 0x16f436686de8b7b 0x13bc07f834c8b7b 0x141c2de86ed0b66 0x83437083f68b67) (w 0x17dc26984bd0b66 0xfec29b83e90ac2 0x7521fbc50f0b6e 0xfdc2fd83f70ad6)) (q (w 0x5f4229823883ab 0x5d410d83fd07b2 0x135c2448379077e 0x184c2cd84070842) (w 0x754287852104ca 0x1bdc260823482eb 0x18c408784ef09f6 0x9ec0418507069a))) (q (q (w 0x107c2f6859701f2 0x994203842109ae 0x18aa0bec50f0a42 0xd6434a83f5041a) (w 0x131c1ff81bf038a 0xfa427d8251046a 0x184c2cd84070842 0x99429b84d3097a)) (q (w 0xe2429341c58a42 0x4740cc8035008a 0x9fc0d480890412 0x3f4367811b04be) (w 0x135c20f85ed0b2e 0x3f620b852104ca 0x3f410686e10ab5 0x5f40418507038a)))))) (q (q (q (q (q (w 0x99429b83e902ea 0x20e0ea850f0a42 0x1bbc0df8309078d 0x3f613d8087040e) (w 0x6fc03a86d90a4d 0x1adc11a8485008a 0x86c27d80fd0a0e 0x107c04180f904f6)) (q (w 0x994203842109ae 0x3f60ea850f0a42 0x3d410680eb0dc9 0x8d2043c08704ce) (w 0x101c21084fb0bbe 0x3ae283852104ca 0x3fc08e83f109dd 0x14f41a6803b0332))) (q (q (w 0x6f20bac50709c6 0x3ac0ba86cf025a 0x148413285ed0b2e 0xa2c1bf40eb8a1e) (w 0xf2433f8120825b 0x13bc19883350742 0x88c11086e50542 0x21c075820d043e)) (q (w 0x134c20e84bd01fa 0x148413285330bda 0x20c1e881d50a1e 0x8d42c986b2810f) (w 0x81c33481bf0a4e 0x13bc29780fb0112 0x13ec1ba86090176 0x16bc28385210a76)))) (q (q (q (w 0x143c043808301fa 0x14f42a840bb83aa 0x1b5c0e8811b0d9e 0x2241048207025e) (w 0x3ae290850f0a6a 0x74408d86cf0301 0x2241048207025e 0x3f405d80eb06ea)) (q (w 0x20e0ea80870106 0x4dc14d84cf071d 0x20e04380830cc6 0x21e13e827b0c71) (w 0x2ee102819d0481 0x80c075c1670235 0x87c13c822104e6 0x6d40e780ba81f7))) (q (q (w 0x18e205dc27f0366 0x20c04380bb04ea 0x202043c08301f6 0x15fc17783e90662) (w 0x131425285450a6e 0x99426984970846 0x20604385210a66 0x101431c81d105c1)) (q (w 0x11ea040c0830102 0x20604080830112 0x2ee10583dd0c9d 0x3ee25a86a70349) (w 0x14cc37283310262 0x20413c820d0106 0x21e043852104ca 0x5a41bd80890175))))) (q (q (q (q (w 0x21c09985590342 0x87c13c82210236 0xbb2040c0830102 0x2cc2ab408785ea) (w 0x2ee2e081a28113 0x26207ec31d06bd 0x17cc1ae4121862e 0xa9a097c31d0c52)) (q (w 0x2142614131807e 0x1ee03d85ce8267 0x1ca09bc0850b9d 0x5d604c809d03de) (w 0xcb20bec2d5075d 0xd020c0c00d0012 0x141a0dec01f0162 0x178207fc4ef01fe))) (q (q (w 0x13141d48365045e 0x135c21184a10912 0x7c1dd82650bda 0x994358847c838b) (w 0xa141af41cf803e 0x11340cd41d18506 0x3f20eac01f024a 0x3f6160837505ae)) (q (w 0x712101c0b1039d 0x29c0e741c58566 0x71429a41cf84a2 0x71629783530a4e) (w 0xd0404f81050aad 0x184c2cf861b0606 0x6f4283801f04ca 0xd841a9861b0606)))) (q (q (q (w 0x7c13286130b3e 0x80c28342058a5e 0x18f432280f08407 0x3c600f867900fa) (w 0x1844073803d0205 0x10dc20884310d22 0xc0c314836b072e 0x6f4126824f056a)) (q (w 0x141c10180b10a5a 0x167c20f849701e2 0x145c30984d709a6 0x99429785270a66) (w 0x43400f80810116 0x71407e80c10676 0xc641a9836103a2 0x1acc28340f1840a))) (q (q (w 0xa4c2ba40fd8a5e 0x7161b38534837b 0xd9c2e583e708e5 0x7c15986130dd6) (w 0x3ae0e980ea8407 0x90a102c07704e1 0x222075c24501d6 0x80c29a4089820a)) (q (w 0x81e14d857c8407 0x82614d81350721 0xf742b3420b86d6 0x53413f80c50486) (w 0xe3c1cf81b50856 0x96c14d81350412 0xd4c101421b8a42 0x1fc19d42038a4e))))))))) (q (q (q (q (q (q (q (q (w 0x87e30d832f0632 0x14842fd82490405 0x86c290808901e2 0x14bc078836103a2) (w 0x86e11385c88407 0x15e423381c50a4d 0xd4c290808906ee 0x18a4181836101e2)) (q (w 0x14bc1018377063a 0x3c60788520838b 0x10f2101c3130c49 0xd7a110c2d7059a) (w 0x3c40e282210406 0x1c19280968443 0xf8c10f833b0b02 0x3241a083030c36))) (q (q (w 0xd4c121809f018a 0x31600f820304b6 0x1840d481e1032d 0xcec003810d0436) (w 0x46c30d8567043e 0xf141d9815307ba 0xb4c1018089025e 0x74c16682d905ae)) (q (w 0x13542cf8597018a 0x224124850f0c26 0x744101835f003e 0x8841b080f1038a) (w 0x14bc00f82210106 0x20e00f850c80c3 0x392062c01f01c1 0x7c07140c9803e)))) (q (q (q (w 0x38e00f80e681c3 0xd02072c01f0685 0x7c19f40e7803e 0x4be00f834481e3) (w 0xba20e2c01f05cd 0x7c2a941d1803e 0x87e00f84288407 0x1212110c01f0c05)) (q (w 0x7c2384223803e 0x8e600f8422845f 0x101a124c01f0ab5 0x7c2694267803e) (w 0x9ee00f861284eb 0x1352142c01f09ad 0x7c27e4293803e 0xa9e00f84a28543))) (q (q (w 0x12da160c01f07a5 0x7c2aa42d5803e 0x9b600f826c85af 0x119216cc01f09a1) (w 0x7c2ff42e7803e 0xbb600f865085d3 0xaf2177c01f0745 0x7c23742bd803e)) (q (w 0xc7600f84008633 0xc8219dc01f0d19 0x7c2574321803e 0xd0600f84c8867f) (w 0x1aea1a1c01f0c31 0x7c0e54345803e 0xd3600f86e48397 0x1b121acc01f0dd5))))) (q (q (q (q (w 0x7c2dd435d803e 0xd8600f86c886bf 0x1842040c01f0101 0x7c22a4367803e) (w 0xdfe2448284803f 0x1782175c00905d5 0x284070439186a6 0xe8e2168266872f)) (q (w 0x166c13d40e381c6 0x34c04880628767 0xb1616282f281a7 0x4ba1c8c24b0721) (w 0xec07043bf884e 0x148c19f8510878f 0x107414943c98a72 0x73e1ab81ce87a7))) (q (q (w 0x9b218ec3570639 0x17d4149426d8146 0xfc612d824487b3 0xfde0b381b30d55) (w 0xfee1dd82390c2d 0x9021ecc2b307b1 0xbdc23a43fd82e2 0xa5c02942f785f2)) (q (w 0xb661f482d880a7 0x94e12982550821 0xa8212ac62704cd 0x152c13642a18392) (w 0xbe614e828c84db 0x1006132807706cd 0x179a0dec2830379 0xa0e04b809b055a)))) (q (q (q (w 0x87a156c0070659 0x1ad413a421f8076 0x101e2d18532880b 0x9a21d9c3b30bc1) (w 0x3fc10f42698746 0x87e06e84e30a7a 0x38a20bc2fb03a1 0x141a071c0dd08b6)) (q (w 0x145c22585270726 0x20423343938102 0xe4e1c980dd083b 0x1aaa211c03b0a0d) (w 0x1b4c1bb4427847a 0x9fa214c4350612 0x10c608881bb044e 0x15ba00fc26f003d))) (q (q (w 0x9941cb426f84d6 0x10d62458392872f 0xd82172c2e50725 0x9941b3436181ba) (w 0x75613581d486cf 0x7340a580510da9 0x123a0e6c2990afa 0xa6c33d426b8612)) (q (w 0xc0423142998972 0xa5437382b6886f 0xb1a225c62f02de 0x14f402e42c7849e) (w 0x73c27d405d89c6 0x1012226c5210a5e 0x10162998537080e 0x1452229c6cb09dd)))))) (q (q (q (q (q (w 0x8ba22ac4ed00ee 0x141c277821700ee 0x119e10b824888cb 0x140c29280b10a39) (w 0x1196232851688df 0x145c27784010a41 0x1aaa200c5070a5e 0x1dc153416982d2)) (q (w 0xf62238c51709de 0x14bc29385350ae2 0x11d62c2850888e7 0x141a23dc4330389) (w 0x2fc06a447d8bde 0xcd410c8576890b 0xcc41af42198666 0xcd61bf83648667))) (q (q (w 0x13d21afc2b30389 0x13e428f80a309e6 0xc1c19b832a8147 0xaac15b86548917) (w 0x146a155c3750522 0x110c0b242b7889e 0x110e12b86be82cb 0xd02227c2570d41)) (q (w 0xf3a247c2e70d32 0xfa423a43cf87a6 0xb440c683ae87a7 0xb4c166861c875f) (w 0x11d6368861a859b 0xe7a008c00f0021 0xd320a7c2af029e 0xbf41d842af8662)))) (q (q (q (w 0x9bc357862285fb 0xdc2222c15d088a 0x44c21c86af03aa 0x11140d581ad0822) (w 0x1b9a1b8c15d09b2 0x2042234439809e 0x3dc08280bc888b 0xde2223c08501ea)) (q (w 0x176c17080bb089e 0x1342b6813502da 0x11141328521083a 0x3c403480e48177) (w 0x129401c848302c2 0x106c172843502f2 0x15c427182b30816 0x11140c782650a6a))) (q (q (w 0xcf408284a90176 0xe4c16e81090866 0xe620e808108b2 0xea2072c0810b59) (w 0x11fc250835f0cbe 0xb740848433088a 0xe4c1dd82b301ca 0x3960408459083a)) (q (w 0x1a4052840904a5 0x132c1b280f10806 0xe40d880e5090e 0xacc1dd84e309f6) (w 0x42405d83930a6a 0x20422c81050952 0x145a01cc33d083a 0xcd429340698ba6))))) (q (q (q (q (w 0x18ec06240a58a6a 0x170424e40bb84ca 0x42407940e582da 0x3ce084813281e3) (w 0x4ba03dc10700f5 0x122405582a700ca 0x42c0694065850a 0x3c004856c8157)) (q (w 0xee41cd83f881a7 0x5041c7410b8796 0xe4412241618296 0xe9c1588153069e) (w 0xfea0d8c3bb0c16 0x5641d3424587d2 0x9441734253877a 0xb961da85368567))) (q (q (w 0xdc2173c15d0675 0x12840e481c1038e 0x99c14982e708a2 0xcf61f28536866b) (w 0x14da18ac3150a6d 0xe8c070434f87c2 0xad40974365808a 0xfbc1ef42b5815e)) (q (w 0x167429b43718c5a 0xc2618485368723 0x14da0e9c1d30a6d 0xdd429b43a387c6) (w 0xdee1e8837a86eb 0x7621dac3dd0a6d 0xf4418541d987a2 0xc1e18385368617)))) (q (q (q (w 0xde21dec4190a6d 0xf44321437987a2 0xf7e1e8865a87bb 0x14da1f0c55f0a6d) (w 0x7b429b43e38c92 0xf961e8865683db 0x14da1cec39d0a6d 0xd8c29b43ef8ca6)) (q (w 0xa8e151853686c7 0xd720e5c3d10395 0xf44175435d87a2 0x186030853685d7) (w 0x14da1fcc5630a6d 0x73c29b40eb81d6 0x100e1e88448839f 0x14da204c3d10cc9))) (q (q (w 0xc7429b43b7876e 0x102e1e88660863b 0x14da1e8c3d10809 0x113429b44058852) (w 0xaae15585368833 0x14da214c4430a6d 0x9ac29b4435889e 0x110e245853684d7)) (q (w 0x14da224c4750a6d 0xdc429b444d8dea 0x304160841886e3 0x166c2cf85910a42) (w 0x13ec297803904f6 0xe3c34381a48583 0x13409a829b0972 0x4c157865c8833))))))) (q (q (q (q (q (q (w 0x9942e9827d034a 0x145c1a880b90a42 0x3d420c85330102 0x9ea157c04d010a) (w 0x1774097859f0072 0x2e404f852f0a6a 0xe601c852e8833 0x2e432e840b0bc9)) (q (w 0xc0c20c444f8026 0x1aac11f844f067a 0x2e4029813506ee 0x21407a827d06a2) (w 0x21407a82b9009a 0x21407a85ab009a 0xe41ae4053809a 0xae61bf812e847f))) (q (q (w 0x8da19ec3090585 0x29c1ab825105de 0x8de0e4822e814f 0xbbe149836d0c65) (w 0xd1a06bc0bf01ad 0x14c20e4347872a 0xa1c18f828286a3 0xa1e0df83a28507)) (q (w 0xcfa18fc37501c9 0xf9c14343578076 0x3540f581d8850f 0xe4239435d8486) (w 0x6600c80968073 0xd5a1bfc3bb05dd 0x2c41df4357835e 0xefe29785210c1a)))) (q (q (q (w 0x87a20cc307086d 0x143c03a85070052 0xc9c00782e50832 0x100210fc08100fe) (w 0x87c069841901fe 0x39a10fc08100fe 0x28a073c4a90146 0xa9c04f824701b2)) (q (w 0xbf40c6811903b2 0x28e1bc83b1030a 0x44a06cc075077d 0x15ec0d681ab0386) (w 0x145c014826f0d3a 0xa9c228845f0a5e 0x364069850f04ce 0x14cc03a82dd0726))) (q (q (w 0xb741c980a302a6 0xf74189831700ea 0x2417982b10646 0x87c0408507064e) (w 0x27c1f840a38606 0x13bc13684fb054e 0xb741c98517077e 0x18bc1d6852f00ea)) (q (w 0x3c18185070146 0x1fc00482f30562 0xae2051c3270102 0x36612d80d5013e) (w 0x2c4255846b025d 0x36424285210496 0xac4283852f08a6 0x145c03f800905e6))))) (q (q (q (q (w 0xb741c980a301f2 0xc4c18b80810606 0xc8c193821f07ba 0x28c00485d48147) (w 0xc9c30f40a3864e 0xd5c1a384e681b3 0x44e0928275092e 0x44c07f86010405)) (q (w 0x1d4287853300fe 0x14d42ec83aa8227 0x18bc203827b0b96 0x44c16e839306f6) (w 0xac416e83930012 0xdec06c800f0c5e 0x44e18480810146 0xc9c08983010ac9))) (q (q (w 0xf942804113860a 0xf6c1d581c902a6 0x9ec2a184b30b96 0x13fc285850904ea) (w 0xd24007862f0226 0xc241bd80d90562 0x20418182dd0726 0x2416240d98146)) (q (w 0x2605180d9064e 0x22051c37b0289 0xcdc2b44009810a 0xc2c03040d9864a) (w 0x7442eb81988227 0xa14133848108a2 0x6fc20280bc825f 0x12b40fd84b508da)))) (q (q (q (w 0x99408e819f03fe 0x2f402681a4817b 0x9d42c781050d56 0x148413280810a2e) (w 0x4742b981fe817b 0x99413a858f0b8a 0x13404085170a42 0xabc297418d80a6)) (q (w 0x13140298521014e 0x99c11c84890842 0x63408284fb050a 0x67e29a82dd0726) (w 0x2f413281a905d1 0x42427185350a42 0x14c0cf8527031a 0x2f40408068817b))) (q (q (w 0x145c10b84ef05c6 0x14ca034c0bd0102 0xdec1f485850716 0xd407f8202817b) (w 0x6360d081a7036e 0x54c1d3836b069d 0x4742b880bd031a 0x12f42c785cb03fe)) (q (w 0x13bc03b827504f6 0x116c11281f103ce 0x14d403485070a2e 0xe7205ec20d0102) (w 0x59c1d3836b03ae 0x6cc04081a102a6 0xe9c1b58314833f 0x7ec0df86ab02a6)))))) (q (q (q (q (q (w 0x6cc106819f023a 0x172c13a858f0ae2 0x116c05e811b04f6 0x14d4040851700d2) (w 0x4742568520833f 0x1614299838b07ee 0x163c0cf837b07d2 0x2f408d8275097a)) (q (w 0x20428b806908b6 0x27c30240bd841a 0x116c10180e308a6 0x11940df866b033f) (w 0x141c277807708b6 0x51c03480810a2e 0xa7c05e8143044e 0x42c17640bd817a))) (q (q (w 0xfec13f822d0352 0xc541f381f5058e 0x13142c184a5069e 0xe6c199410b8472) (w 0x1d40fb85f9065a 0x68c1c3803501c6 0x76c27141478342 0x6a40db83cb0836)) (q (w 0x8c41fd83eb028e 0x9c0a9822d02b2 0xdac1bb860b074e 0x172c25285070216) (w 0x8e4262858304f6 0x14842b8851708b6 0x14d40348081017a 0x14cc0e68432804f)))) (q (q (q (w 0x6a40db83b90836 0x116c11c84a50217 0xdda0a3c0810a2e 0xc5408d81530256) (w 0x92c12f82610466 0x8d427d814704fe 0x99c2108507004e 0x14842b8851708b6)) (q (w 0x14d40348081017a 0x1a04085827e804f 0x8e42528571004e 0x1a422d8535017a) (w 0x1aa2013c0810a2e 0xb8413f823b0b4a 0xdac1c5410b83a6 0x10d40a9819d074e))) (q (q (w 0x6cc1dc811b0a66 0x6c2095c1a9036a 0xc54254836b084e 0x92c12b825b0766) (w 0x9c085812b04fe 0x8e426284a50ae2 0x116c05e827b0b96 0x14d4040851700d2)) (q (w 0x14cc0a28432804f 0x6a40db83b90836 0xdec122824b04fe 0x15c411c84a5004e) (w 0x145c22d8535017a 0x3aa013c0690102 0xb7c02480e1013e 0xac430e85270866))))) (q (q (q (q (w 0x172c1bf83a905ea 0x9ec0a982d5083e 0x16a42a28571050a 0x116c299827704fa) (w 0x1a428380810a2e 0x2f629a802701f2 0x172c1d3836b0961 0x16a42b8815304f6)) (q (w 0x20428b845b04fa 0x2f429a802700d2 0x138c01e847a817b 0x15c41d2403d8a4e) (w 0xef40f682b106d6 0x94a075c5350102 0x83c093841106da 0x7240fe82010426))) (q (q (w 0x2ec206843f01d6 0x14bc27d810d09de 0x88c04f80ad0152 0x20428b82a706ce) (w 0xa1420f852101f2 0x9ec2e582750b1e 0x72415940bb8a6a 0x29c29740eb8a42)) (q (w 0xe241bb80eb03da 0x13ec0508397006a 0x1d403b84ef021a 0x122421084c50176) (w 0xa141338239083e 0x14d407c80810a2e 0x145c22d818f0a42 0x9c05e85070102)))) (q (q (q (w 0x157427140a780d2 0x107c03b84ef0222 0x20428b82850176 0x2f405385270a42) (w 0x20428b845b031e 0x9e01380690a0e 0x44427d80a108e1 0x1a607c8081021e)) (q (w 0x2631a80090dc5 0x112a053c0750545 0x2ee1ba800907c6 0x7b2028c0510d25) (w 0x165205ec375063e 0xa22075c0090a7e 0x2bc070410b8522 0x5f433b40af8086))) (q (q (w 0xf82095c5b1057e 0xcba0a3c29b0556 0x191c14d867b076a 0x5f603a838882b3) (w 0x99429083510889 0x68e152864a833b 0x10220d8c19d0509 0x8e20e1c25d02d6)) (q (w 0x6740cc41db833a 0x65e0ce81968333 0x66a0cac19d0329 0x674062419b833a) (w 0x3260ce80c8818b 0x7fa070c19d01c1 0x6740fd41ff833a 0x8060ce820083f7)))))))) (q (q (q (q (q (q (q (w 0x882101c19d0405 0x674117420f833a 0x87e0ce82488427 0x9d2110c19d04cd) (w 0x67413d4223833a 0x8be0ce8292845b 0xb5a11cc19d054d 0x67418c423b833a)) (q (w 0x91e0ce8368848b 0x72a124c19d0641 0x6741a641cb833a 0x9760ce835884a7) (w 0xb62041c19d0105 0x6741ec4265833a 0x1760ce805c84cf 0x119a136c19d07a1))) (q (q (w 0x6742324275833a 0x9a60ce826884ef 0x29213dc19d08e1 0x6741e340a5833a) (w 0xa160ce83ce84fb 0xcd2032c19d00c9 0x6741b24291833a 0x4be0ce812e8527)) (q (w 0x8da14fc19d06fd 0x6741774237833a 0x9560ce8254854b 0x1a20c6c19d0319) (w 0x6740574069833a 0x88422f81fe815f 0xa9e16986bc833b 0x87e10f82870425)))) (q (q (q (w 0xf92143c4530a0d 0x4640e142ab8102 0x94c09f83828387 0xabe1ba839c827f) (w 0x8a604082290d9d 0x7c60f881e70745 0x14d20e6c1cd0a1d 0x51a098c5210262)) (q (w 0x14f419f42b385d6 0x143c09882b30a66 0x2d4223804d006a 0x138c04085170166) (w 0x3e409b85270266 0xae610b82368167 0x2ce07c80b30aad 0x40427180f90265))) (q (q (w 0x2ce27780b309f6 0x236107808d046d 0x17c2024c1b70091 0x7bc0f883070612) (w 0x8a408d825f04fe 0xae401381b7093a 0x1dc24e85210092 0xa1c2838027036e)) (q (w 0x20428b80f901fe 0x7fa024c0b309de 0xabc22f81018052 0x85c290808d0442) (w 0xe34014408d8a2e 0x7fc00782a9075a 0x1a4c23185b9052e 0x88401a847d08be))))) (q (q (q (q (w 0x90c120809f01c6 0x2cc2838077011a 0x13bc10b80490a1e 0x79c12f80810a2e) (w 0x1482007c2290236 0x3c29a83fd0522 0x46c12f827f03ce 0x20428b80f90452)) (q (w 0x2cc28380490a1e 0x2361ba8100801f 0x40613f86cf0d45 0xa440df83fd0a41) (w 0x141c287808104ee 0x79e08a82730a6a 0x148429a82910a0d 0x20428b81e70dba))) (q (q (w 0x3c024850f0166 0x117c046831483cf 0x88410b81bf0392 0x141c03b808104ee) (w 0x7be0148254811b 0x2cc024808d0a1d 0x45c040851709de 0x79c00786dd0a42)) (q (w 0x676014819c811b 0x7c60408237076e 0x67c014854108f9 0x9dc22f81bf03fe) (w 0x50c0f885210442 0x79c046820d029a 0x145c2838077001e 0x143c05984ef0102)))) (q (q (q (w 0xf7c1cf400f8092 0xa414d838f099a 0x88422f81ff023a 0x2dc0df8276811b) (w 0x141c03b8081011a 0x7fa046c4ef042e 0x14cc014826f08ba 0x10d40a98171028e)) (q (w 0x6a40408217011a 0x143c08d850700ee 0x2360dc81bb09de 0x2de28780810339) (w 0x2dc0a382910a69 0x141c2878521046e 0x2342838077042e 0x13bc0598049001e))) (q (q (w 0x2cc14380810a2e 0x1262068476801f 0x3e059800f01fd 0x18c165832905d5) (w 0xce42a6802d00be 0x1a44071402d803a 0x10bc15a80b1011b 0x40c29085270a5e)) (q (w 0xc0c28381b10912 0xd4016831b0746 0x17c17f82cb0652 0x32c05583390a9a) (w 0x25c063809d019e 0x89c10d81d700fe 0x45c0dd8431003a 0x3c06080570116)))))) (q (q (q (q (q (w 0xb607c80810a2e 0x15e08d802b01ad 0xac06d80930301 0x22e01686a48057) (w 0x9fc112802d0235 0x2ae00780f90116 0x6f4337835b0055 0x3c05580b3802e)) (q (w 0x22e07c808b04fe 0x121419583130be1 0x25429f828e8157 0x25624280ab0a9a) (w 0x334089830100c5 0x24c047832b00ae 0x9fc112809500de 0xb407c800f00fe))) (q (q (w 0x15e01686a50116 0x22e00b82eb0cdd 0x12c33780610055 0x1724045807f002e) (w 0x89408d80b304b6 0x3c02b85c904b6 0x46a015c02d01f2 0x1fc30a40578372)) (q (w 0x15c112806d0117 0x3c015802d01f2 0x5d4090832a8057 0x12a41e280a4805b) (w 0xb2c29782c10b4e 0xbc02f8063089a 0xb4198854d041e 0x3e403f80170096)))) (q (q (q (w 0x6e4007827f041a 0xac218811b01f2 0x39c297402d801e 0xb4283402f8612) (w 0x4fc03a81fe805b 0x1a0418a4057824a 0x18e03f809c80bf 0x18c19b80730115)) (q (w 0x3c11380f9003a 0xd12031c02b0236 0x96427d85210142 0xac040851700c6) (w 0x18e283802d0496 0x6dc013816904c5 0x15143428532811f 0x125c1c8805f012b))) (q (q (w 0xa4424782230a6a 0x20428b81830316 0x13ec29080a10496 0x18c047850f0a0e) (w 0xac131802b005a 0xac41fc405f805a 0x10ec23483530952 0x23e27d85350ae2)) (q (w 0x1fc2218073012d 0x3e40078227003a 0xac02f82590236 0x14ba00ec063005a) (w 0xd1418e83a30612 0x13ec29080a1045a 0x92c04085170a0e 0xbe181802e805b))))) (q (q (q (q (w 0xbc0c283710129 0xd04244849702a6 0x23c0d88223091e 0xb2017c5210232) (w 0x6dc13f81f503d2 0x145c07c802f0a1e 0x3c00e82250102 0x141c29082510142)) (q (w 0x9441a2802b09f6 0x13ec28385210142 0xae01580810a2e 0xb633686ad07ad) (w 0x65c01a838908f9 0xbe120807f02a6 0x143c01781eb0115 0x1702017c22108a2))) (q (q (w 0xa4137826d02a6 0xbc1bc85330a8a 0x143c0d4822108a2 0x51c0148248805f) (w 0x74c21a83fd02a6 0x6a40db850f005e 0x894015825704fe 0x145c07c801d0232)) (q (w 0x23200ec00f0102 0x55408f84110c76 0x11440cb819902b6 0x89437c402b8442) (w 0x3c00e846101f2 0xe2406c8008805f 0x44c003832e80bf 0x14404b828306b6)))) (q (q (q (w 0x9a003c07f037a 0x36c16d82d1087a 0x89401780070066 0x3e408c800f00da) (w 0xce00e846104be 0x17141fc8379075d 0x81c1688033017e 0x35406d80050006)) (q (w 0x6f40038097073e 0x1b412f802f00fe 0x3e408b8119044a 0x1600e8461001e) (w 0x1fc2c380190235 0x15341568098800f 0x36c03f80070062 0x74230800f01f2))) (q (q (w 0x9840034019800a 0x118400780f90032 0x6a00cc005003a 0xd6c00dc33900fe) (w 0x74230800f01f2 0x20c298402f8032 0xc04b820d04a6 0xcc404f835305e2)) (q (w 0x14fc03f8297065a 0x19f4075832f0606 0x6c03f8297065a 0x9940e185708037) (w 0x34405f801b00c2 0xbc1a98081030e 0x3e4002800704c2 0x3c00e84610032))))))) (q (q (q (q (q (q (w 0x191c2c285328037 0x83c0ed83310976 0xcb2018c06107d2 0x1fc14b82cd0a9a) (w 0xcc10680308067 0x9fc03f8019005e 0x1400382610036 0x7400780f908c2)) (q (w 0x6e03f800e8033 0x3c07c82ad0139 0x9340f2402f8036 0x88c10881c107da) (w 0xae28385210056 0x1541e482bb0311 0x66408e8015071e 0x4ba018c22108a2))) (q (q (w 0xa6c14b843303c2 0x143c040801d0516 0xd419f85328067 0x9040ac8139002a) (w 0x6c04085170812 0x143c36081a904c2 0x14230811b0366 0x15a40f04055803a)) (q (w 0xcc02a8031006a 0x153400d808100de 0xbc19c839f0122 0x9fc0d9850f0352) (w 0x6408d826101f2 0x3c00e8461000a 0x138c01d802a800b 0x14f404085170a0e)))) (q (q (q (w 0x63c00c801d00d6 0xd40a481e08057 0xa2c20b85268063 0x1204299838f0a82) (w 0xc427181b1067e 0x17240d4814b0282 0x20428b84610056 0x1400e800f0036)) (q (w 0xacc1d686748057 0x6840d2804702de 0x4a40b9846102a2 0x6d413f85c9018e) (w 0x1408a802b0a1e 0x3e401783390122 0x74230800f0032 0x74426f40058036))) (q (q (w 0x7840d8812f0902 0x20432382970866 0x24c196828b003a 0x6c0078019000a) (w 0x6404980fb0a1e 0x4c0028279001e 0x14049801b065a 0x882002c00f0032)) (q (w 0x4e29a85210b32 0x52c19f838f0a65 0x1cc063827f0352 0xd400385870236) (w 0x134287800d0016 0x162c2c6807d0886 0x149c014805c800f 0x204287822108a2))))) (q (q (q (q (w 0x1c08a839f071e 0x173c005800d037a 0x1f4099858b009a 0x1407c80810a2e) (w 0x7cc13f4007801e 0xc00cc6c7012e 0x1c1128133009a 0x1403e80f90b16)) (q (w 0x89400c4007801e 0x133c1c781ca8033 0x640398097041a 0xbac1988337016a) (w 0xc005800d0302 0x162c03e8133009a 0x3c00280f90b1a 0x102c1974003800e))) (q (q (w 0x4ec0ca4005865a 0xfdc2874007827a 0x3e0b3850e8017 0x5a200cc2090a1d) (w 0x1524297401b8366 0x10c05680e2803b 0x854093843f081a 0x117c0e481fd0402)) (q (w 0x1054249402b8442 0xc620a82f6805f 0x58a019c6910821 0xb9c2874043859e) (w 0x13634d8238808f 0x13602680790829 0xa2202ac0a50a5d 0x8e2030c3010b42)))) (q (q (q (w 0x9c2874063803a 0x51c06e80fd00d7 0x148429381b1083e 0xae054802a80db) (w 0x37411c836108de 0x9a037c1b1083e 0x1acc28781630742 0xd140bc81b1083e)) (q (w 0x9a4011840f0882 0x149c05882a100f2 0x1b41be806f0a5e 0x20428b406d8a42) (w 0x14d2036c06d00df 0x15341a58027008e 0x13ec19585e906b6 0x72425382350606))) (q (q (w 0xaa023c52100ea 0x10840238239003e 0x88413b841f0966 0x14840e481b10446) (w 0x1b41be80dd0102 0xcb4182810a803f 0x82c1eb402b8656 0x12cc28e81c90806)) (q (w 0x56c01740478446 0xb9c19d83d706de 0x88c25981c90806 0x1e4023850f005f) (w 0x11e00f851d06fa 0x103421f802f024d 0x80401080a9042a 0x11c10182390426)))))) (q (q (q (q (w 0x14740e482230b1e 0x9aa00fc37d003e 0xbe036801f00ea 0x20418480bd0585) (w 0x11e0368239013e 0x7c02382710a1d 0x20428b8527005e 0xdac1f483d4803f)) (q (w 0xc0c11184b30896 0x1d4004860f0622 0x18c023c01f005f 0xd42ea80a280db) (w 0x1b400f8203052a 0x170c10f4047808e 0x24198806f00fe 0x11c184860f00ea))) (q (q (w 0x9a42974047803e 0x18c03a8389006a 0x7e290801f008e 0x7a015c54d0055) (w 0x6ac2fc401f8006 0xa440374047835a 0x18e013850f0a6a 0x12b2036c01f0a65)) (q (w 0x18ec208820d0246 0x43c125824f04fe 0xf40768233036e 0x61415882bf02a6) (w 0x28427d809f00b6 0xde404085170392 0x163c0d884810036 0x6e11084210446)))) (q (q (q (w 0x1d403f83ad0319 0x3740f682a3077a 0xdcc1c0811d0102 0x6c2a2869b0926) (w 0x7c00e8223092e 0x1b404f80630742 0x8c0bc80428037 0x761a282a100f2)) (q (w 0xc241b5812d065d 0x1d4070801d03da 0x88c11c841f092e 0x20428b85330362) (w 0x18c0c783a1003e 0x7428b40238036 0x8e40d8841f01c2 0x18c04083a1031e))) (q (w 0xdcc31b401d8036 0x13427184930d1e 0x88c24b80af048e 0x6c420f80e1006a) (w 0x1ec0810a2e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520911015946),(1,33),(2,119860056211571),(3,1360118426701742121),(4,15503917263),(5,12550774830),(7,102815948431406),(8,15503999127),(9,1053944570607689742),(12,15503999022),(13,837765741918019611),(14,6862976988580621320223),(15,15503671327),(17,8080511670026701635615),(19,1917103),(20,126456051392551),(21,1040451924137287830),(22,503669412980869863688796451468990805827628),(23,127007485485079),(24,378346904221794314),(25,16624648679265192862998538),(28,128657491869738),(30,238216600493789800123997046803359087190042),(35,2176963526718067695626),(36,21944745994),(37,13892763793),(40,13892968598),(41,12550791327),(42,1053962173397303322),(43,13209264929289131188271),(46,11142617126025870827558),(47,127007485796494),(48,954876934147416206),(49,15703957535),(50,409868250168680467),(51,4206118886174890352650),(52,88520417304607),(53,1916974),(55,54),(61,13892837529),(64,183),(67,932356183070220359),(68,12550660253),(81,128658364293235),(83,120406858940439),(93,129208120107122),(98,1288047087694594070),(100,1288047087694561294),(105,129205167054999),(112,1288047087694594062),(114,129207784399023),(116,8670987648569556943002),(119,1058466322848104590),(120,10671571089),(121,1302673),(128,6789194545029247639697),(149,129207784661199),(152,1053944572688064529),(153,10738720913),(155,13892845727),(162,15503999183),(163,15772475506),(167,1908873),(176,127006882013353),(178,14905446625006609326090),(183,15503999119),(189,940945655312424625848357388345),(190,127007485706263),(191,124523344187269095199424524),(194,129207784276138),(203,1360113478899417102),(204,1360113478899384334),(205,1360112928808026126),(209,127007083249814),(216,428),(226,1504246261309063182),(230,15503843374),(231,62678270173213),(233,102816485367922),(234,463901001343385614),(236,100067639189619),(237,413),(240,927828394320977935),(246,1017933924792713330),(247,8486321959278500765718),(253,1396146674501828646),(255,1396146674501730326),(256,1396146124410372118),(257,17594266599438),(258,2914833287466285522969),(259,15571148975),(263,7718240312),(268,400862152103395353),(270,2103172047373022330904),(272,432),(273,420),(278,416),(279,424),(284,17594266632214),(285,7785472088),(287,119857237352508),(290,7181303856),(292,26391433527334),(297,6912933944),(302,7785504860),(306,7718404188),(307,486447589735653418),(311,11142297321521979711530),(312,355810211233259542),(314,63777580441625),(315,100066162573362),(317,819738697212878874),(318,10551749296938616569873),(320,222656742391880),(322,6979977264),(329,355810211233259546),(332,15503999135),(335,63229100089386),(336,517946396431958042),(338,517973337956999210),(339,8154384206473894936712),(341,102815746965619),(347,8634112154473641828406),(350,481918149437308975),(368,12081045679),(380,179226368655431),(382,129207784415402),(388,14698569842),(414,1053962723153625202),(415,463901001410535438),(417,1072103831903888079218748375054),(418,517946946456313882),(421,1058466873409683661),(427,463901001343295505),(430,544750443698991235197847158899),(431,12322906976431257542670),(433,120411019985010),(442,129208120270962),(444,15436898419),(445,15705333875),(449,196819494158374),(474,124808731189362),(489,13872987458213014601758),(498,842273197286178931),(503,14698610802),(504,102815746990234),(505,206715971493976),(513,113257550340174),(516,6936818044912748806259),(520,213308745809960),(521,27179237386),(522,27447672842),(527,3514655),(529,86864572850191),(530,11745362079),(532,102816485163122),(533,128104850071694),(534,3547423),(536,103365435662481),(537,13825605713),(538,102816485294194),(540,1040450825162973343),(545,117108257243250),(548,15168323698),(550,14698012786),(552,3547439),(554,8043600154838469697559),(555,1053945129088696474),(559,3547447),(574,113260301246479),(575,3481935),(576,3514703),(582,14094483615),(586,128653464543262),(587,3449191),(588,3481959),(591,127007486197902),(595,203417369329714),(596,14631010397),(598,11437499272096421175334),(601,3449203),(607,129207784538314),(614,15638143144),(621,711647909250457630),(661,128656685768782),(670,11678122033),(674,1884265),(675,1058459725644046478),(678,14564294809),(679,8486484160886587252763),(691,1720463),(696,1917037),(701,6288294709540321106910483858055195),(702,127558852591791),(706,206715971493944),(708,87971601793177),(710,10671571097),(711,3449143),(715,3481903),(723,119857236664347),(730,8486484158686758821927),(735,234211372563578890),(739,711652307833905182),(741,3416427),(742,13208332681418425950255),(744,127005338452137),(745,88521356812343),(747,8486430115490425069607),(750,119860592730187),(757,120410617782426),(766,102815948423322),(770,102816283861146),(771,96768768680078),(773,199018786078794),(775,127007687565462),(784,14094557386),(799,118761349963929),(800,208914927673436),(803,15503917206),(806,15503868057),(819,65288783422205408773849233),(822,1396146124410445865),(833,2176950012070290776091),(837,1058448728716075162),(840,1751930493697449994),(841,13892763790),(847,102816485294234),(853,11812593834),(855,1823983689688825871),(884,1819482840048721960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x151401e80510a4d 0x8e403a85330a5e 0xe8400f8023003a 0x80200dc01b00c6) (w 0x9fa00ec2710bae 0x44419f81a905fa 0x37c22a8153041a 0x8042bd84ad09c2)) (q (w 0x2c42a785b506ae 0x88c2c7850f0102 0x7c1bc822108a2 0x11c13740238392) (w 0x74294803d8462 0x80c138803501de 0x163c04f80ad014e 0x7611084510446))) (q (q (w 0x6b40fd82110d05 0x75419f823102aa 0x153c111858f01be 0x2c4040801f0b6a) (w 0x10c01e82008087 0x2c4056854f0b6a 0x1144111858f0102 0x40201ec01f0442)) (q (w 0x3a40d4854d0cce 0x37c27d8153067e 0x27c05080230af6 0x1a4110845100c6) (w 0xde4299835709c6 0x13bc03a84ad041a 0xa40e481ef00ee 0x88c2c780810a1e)))) (q (q (q (w 0x19b42084023803e 0x1040f181550d22 0x8c07083450542 0x107c0e484ad03de) (w 0xa4111858f0362 0x20400f801b0a1e 0x20400e803c8047 0x151c030401d803e)) (q (w 0x149c03a80350886 0xa4c11c80e104f6 0xd5c2718023003a 0x2040d8841f0a66) (w 0x7c00d850f00c6 0x148400180810a2e 0x1e4024828c8037 0x7fc0ef8066803b))) (q (q (w 0x7e01081250402 0x940bb841302c9 0x1e406f81d5067e 0x31400f80c88043) (w 0x141a00fc42d08be 0x141a011c01b026e 0x18fc27740258036 0xfd41818331042e)) (q (w 0x15141f484a70476 0x12cc29085330392 0x940ed82230976 0xf5c1b58298807b) (w 0x72411184b307d2 0xf400d85070a42 0xa14212853c807b 0x8c2a281330866))))) (q (q (q (q (w 0x5bc07a4043804a 0xf402183750022 0x4cc2714011804a 0x9c293850f0262) (w 0x44011801b0a0e 0x14ca008c0810a2e 0xd8a011c3310012 0xcc40e7852f010a)) (q (w 0x13ec290853304a6 0x6c28385d3020a 0x73c0f6852e804b 0x1484040802506ea) (w 0x6c283810509f6 0x16fa012c03d0022 0x47c0e081c702fe 0x92415e8059006e))) (q (q (w 0x5740ed8013048a 0x13ec2b882510a42 0x414287853d09c6 0x141c29080270212) (w 0x4400d80250a6a 0x4e0b6850e8023 0x143a00dc1350a1d 0x15f428740258252)) (q (w 0xde0d0850e804f 0x143a01ec1a70a1d 0x63c29e4043836a 0x126170850e808f) (w 0x143a026c42b0a1d 0x1aac28740518c0e 0x16e0c7845680b3 0x143a031c2070a1d)))) (q (q (q (w 0x63c02e40698d16 0x1b6072850e80bb 0x143a039c0d30a1d 0x1744287405380a6) (w 0x46008806e80fb 0xfe17d803f06bd 0x1a4a041c4390011 0x42027c04f010a)) (q (w 0xde4036408b8456 0x9401b408d8022 0x2c21a811b0086 0x9604680110026) (w 0xde29985710549 0x14d2012c02500d5 0x74c0084037806e 0x23612b80108087))) (q (q (w 0x42047c16b0021 0x2e400840138026 0x24e12d80108123 0x4204ac2430021) (w 0x8f4008400f801e 0x2661558010812f 0x19a04ec5fd0021 0x22400840678116)) (q (w 0x16e02d80108113 0x42050c4090021 0xfc4008406980d2 0x29e3028010814b) (w 0x42005c00b0021 0x10a400840a987ca 0x2b621a80108157 0x42000c08b0001)))))) (q (q (q (q (q (w 0x1cc008406d80da 0x2be34f801080e7 0x42058c35d0021 0x22c010401180a6) (w 0x7e045801e8043 0xddc029c3090891 0x2ce14f85188117 0x1a4a036c06d00d5)) (q (w 0x12402840b5806a 0x99a024c0ab0236 0x142c2818505092a 0x2ae059851a80a3) (w 0x92059c09d0235 0xdec03640b7839a 0x1a6034806a80db 0x159a035c01300d9))) (q (q (w 0x1ac00c8049076a 0x3e034800f004a 0x3c04e40198152 0x12403e811a8093) (w 0x3c00c80690086 0x134266400f804a 0x661f7844d00c6 0x1d407080350029)) (q (w 0x560d88239083e 0x14200cc0190049 0x18c14d814f002a 0x6400981530036) (w 0x2dc012800f013e 0xe7a007c00300d6 0x6c0d1802702c2 0x6c01e800d00e6)))) (q (q (q (w 0x1b4007802500b2 0x2b4005811a801b 0x3c006802500fa 0x169c02a400b8102) (w 0x2e008800a801b 0x29c04a824b047d 0x16c0ec83790256 0x752007c00b03b2)) (q (w 0x2c299851708fa 0x3e054800f02a6 0x46101802101c1 0x92400386af0dd1) (w 0x494117859703aa 0x6c420f80108027 0x80403c80128023 0x88c2c7812503f6))) (q (q (w 0xc3c16482808027 0xf2c13284910732 0x6ac1e1836f079a 0xfa4253802d07ae) (w 0x12cc2c781db094a 0x77400980158446 0x2540a981bf0a0e 0x2c007808d015e)) (q (w 0x54c05740138742 0xf0c10c821c8033 0x1c186817b0782 0xe5425385850476) (w 0x54c0df800787d2 0x77404680af012a 0x76c26284bb094a 0x88c259822f0b2e))))) (q (q (q (q (w 0x2c00780130a32 0x4c00c80368027 0x494124400f801e 0x8bc2cb81968027) (w 0x57c08f80328033 0x640cc820302ae 0x26a00dc22f0b2e 0x894088854d00e2)) (q (w 0x1394278854700c2 0xa7400e40218a52 0x2d4201823b0706 0x126403b8021024a) (w 0x1d413e8293045e 0x38402080350472 0x3c04f81b1083e 0x4003401d8016))) (q (q (w 0x12fc0a982b100ca 0x4ac2a381850a2a 0x7428c851309ba 0x9f407080350082) (w 0x3c04f83790526 0x6c420f81dd0232 0x76c26284bb094a 0x88c259822f0b2e)) (q (w 0xe0a000c5070016 0x11e420183f305f2 0x14cc09280b5082a 0x76c25d829300f2) (w 0x8e403a822f0932 0x6c420f80e10082 0x1e005800f013e 0xbf4050401d8a2e)))) (q (q (q (w 0x10c42e383d28043 0x23c009811b09b6 0x12ec2848153012e 0x7427f802103b6) (w 0x3c1bc800b0002 0x1e00385068003 0xf3415880870709 0xeec30581930322)) (q (w 0x125c0ed84a50156 0xadc11685cb0446 0x144c01a851b0a32 0x1c27f829301c2) (w 0x404f8221085a 0x8e2000c00b001e 0x7dc00a400782fa 0x191c198820f0422))) (q (q (w 0xe841be820300ea 0x3e28380010016 0x3e007847d0015 0xc0c0cd81f9094d) (w 0xac04c85eb02a6 0x88c259822108a2 0x1dc27780750016 0x7141aa80308027)) (q (w 0x1774297864102be 0x120400985350072 0x80c03c81db098a 0x6c420f80e1013e) (w 0x43405840138016 0xd4c061824b09ee 0x100c275826507fe 0x1dc04f80130a56))))))) (q (q (q (q (q (w 0x6c420f820301c2 0x423e81db098a 0x3e283800b001e 0x169a009c02f0405) (w 0x51424f83ad014a 0xd4003809f01de 0x28c000800f0026 0x145c2838001001e)) (q (w 0x12000c0030102 0x1604280910536 0x1144014805d0a4d 0x11c00c40078442) (w 0xd4054815301e2 0x4005808501ee 0x1c005400f8102 0x3cc040800f000a))) (q (q (w 0x6000804f0002 0x24419e4005828e 0xafc1848620801f 0x5603b84ee8027) (w 0x149c005820509dd 0x7628380810a2e 0x9d2010c0010175 0x9dc020806707da)) (q (w 0x20403b82030472 0x741be80230016 0x145c28384ef0002 0x4009401d8102) (w 0x14cc00a801e8027 0x74000800b0442 0x163c24b8056802b 0x13a42848223042e)))) (q (q (q (w 0x145c00e800b002a 0x3cc00340158102 0x13c00a401d8102 0x13bc10b8056803f) (w 0x1400f801c8047 0x138a00ec0150016 0x14bc29380f3007e 0x8bc23f8015001e)) (q (w 0x3e000800b0a6a 0xa5404183110919 0x2600a800f0012 0x163c00480230a65) (w 0x2c00e8223092e 0xfba004c00300de 0xc24326400f8002 0xd2a00ac0090002))) (q (q (w 0x113400b854d054e 0x4440008309001e 0x5404540178012 0x173200bc0170002) (w 0x27c14583430936 0xdac03f85eb065e 0x3c02981250a9a 0xc28b83090a66)) (q (w 0x5c0f080090002 0x3e04080150016 0x11400580110a65 0x141c1d0800b0a4e) (w 0xc04080050a2e 0x2c04080068023 0x12a4008800c800f 0x2ca006c507001e))))) (q (q (q (w 0xa4c0a9809f015a 0x24c21885270072 0x24000800b001a 0xc00780110a0e) (w 0x10cc0238244801b 0x3400580110a6a 0x41c0488588801b 0x32007c00d0012)) (q (w 0x1402a401181e6 0x27c044800f0952 0x1c00680090b1a 0x1fc30740058022) (w 0xc24009805306ee 0x600280090002 0x14004807f0095 0x6c1f6825c800f))) (q (q (w 0xd42838517008e 0x1c040800900be 0x8429a800b0952 0x662000c0050002) (w 0x11440d780290846 0x2c003822109c6 0x292000c0810002 0x107c0a980e1013e)) (w 0x11c0d8803b0032 0x1c005850709c6 0x1403d80030002 0x12)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h48 h55 h56 h59 h61 h67 h69 h95 h96 h107 h123 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R Z1367 u59 59),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u107 Z548 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3686,(R u107 Z548 107)⟩,⟨Z788,Z2044,Z3965,Z788⟩,⟨(R u82 Z1103 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1425 96),Z3339,(R u1 Z205 1)⟩,⟨Z621,(R u98 Z1826 98),Z3806,Z621⟩,⟨Z924,(R u107 Z2198 107),(R (R Z4056 u48 48) u112 112),Z924⟩,⟨(R (R Z1177 u95 95) u119 119),Z2700,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z314,(R (R Z1495 u95 95) u125 125),Z3521,Z314⟩,⟨Z671,(R (R Z1900 u69 69) u97 97),Z3866,Z671⟩,⟨(R u82 Z997 82),(R Z2299 u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1236,(R u62 (R u56 Z2767 56) 62),Z1236,Z1236⟩⟩,⟨⟨Z401,(R u96 Z1540 96),Z3582,Z401⟩,⟨Z747,Z1969,Z3908,Z747⟩,⟨(R Z1044 u17 17),(R (R Z2378 u112 112) u126 126),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u18 Z1297 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1392 u95 95) u123 123),Z3317,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u107 (R u67 Z558 67) 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3739,(R u107 (R u67 Z558 67) 107)⟩,⟨(R u96 Z811 96),(R u107 Z2102 107),Z3975,(R u96 Z811 96)⟩,⟨(R u82 Z1115 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z249,(R Z1444 u124 124),Z3464,Z249⟩,⟨Z630,(R u98 Z1837 98),Z3829,Z630⟩,⟨(R u67 Z949 67),(R (R (R u107 Z2217 107) u111 111) u123 123),Z4108,(R u67 Z949 67)⟩,⟨Z1182,(R (R Z2724 u55 55) u61 61),Z1182,Z1182⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1499 u95 95) u125 125),Z3538,(R u67 Z332 67)⟩,⟨Z704,(R u34 Z1916 34),Z3875,Z704⟩,⟨(R u82 Z1008 82),Z2320,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1248,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1248,Z1248⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1569 63),Z3594,(R u1 Z424 1)⟩,⟨Z751,(R Z1983 u55 55),Z3919,Z751⟩,⟨Z1053,(R u63 Z2402 63),Z1053,Z1053⟩,⟨(R u82 Z1319 82),(R u62 (R u60 Z2966 60) 62),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u60 Z1398 60),Z3323,(R u67 (R u65 Z129 65) 67)⟩,⟨Z606,(R u107 Z1780 107),Z3773,Z606⟩,⟨(R u96 Z820 96),(R u98 Z2145 98),Z4034,(R u96 Z820 96)⟩,⟨Z1132,(R (R Z2646 u119 119) u123 123),Z1132,Z1132⟩⟩,⟨⟨Z293,Z1464,Z3472,Z293⟩,⟨Z634,Z1852,Z3835,Z634⟩,⟨(R u67 Z960 67),Z2223,Z4127,(R u67 Z960 67)⟩,⟨(R u56 Z1201 56),(R (R Z2748 u119 119) u125 125),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R u67 Z345 67),(R u62 Z1510 62),Z3543,(R u67 Z345 67)⟩,⟨Z718,(R u98 Z1938 98),Z3882,Z718⟩,⟨Z1021,(R (R Z2328 u111 111) u125 125),Z1021,Z1021⟩,⟨Z1265,Z2912,Z1265,Z1265⟩⟩,⟨⟨Z501,(R u96 Z1644 96),Z3620,Z501⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3934,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u60 Z1410 60),Z3331,(R u67 Z175 67)⟩,⟨Z613,(R u67 Z1791 67),Z3789,Z613⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z4044,(R u82 Z910 82)⟩,⟨(R Z1154 u55 55),(R u60 (R u56 Z2664 56) 60),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z304,(R Z1473 u61 61),Z3493,Z304⟩,⟨Z660,Z1880,Z3854,Z660⟩,⟨(R Z965 u81 81),(R u107 Z2258 107),Z4153,(R Z965 u81 81)⟩,⟨(R u96 Z1222 96),Z2753,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z357,(R u96 Z1528 96),Z3572,Z357⟩,⟨Z722,(R u98 Z1949 98),Z3886,Z722⟩,⟨Z1032,(R u62 Z2348 62),Z1032,Z1032⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2935 u59 59) u61 61),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z524,(R u128 (R u96 Z1650 96) 128),Z3651,Z524⟩,⟨Z777,(R u56 Z2017 56),Z3951,Z777⟩,⟨(R u18 Z1081 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1355,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z1355,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1369,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u67 Z555 67),(R u98 Z1735 98),Z3733,(R u67 Z555 67)⟩,⟨(R (R Z803 u32 32) u48 48),Z2064,Z3969,(R (R Z803 u32 32) u48 48)⟩,⟨(R u82 Z1107 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1426 96),Z3341,(R u1 Z206 1)⟩,⟨Z622,(R u98 Z1827 98),Z3823,Z622⟩,⟨Z926,(R u107 Z2200 107),Z4059,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),Z2710,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z315,(R (R Z1496 u95 95) u125 125),Z3524,Z315⟩,⟨Z681,(R (R Z1901 u69 69) u97 97),Z3868,Z681⟩,⟨(R u82 Z998 82),(R Z2300 u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1239,(R u62 (R u56 Z2768 56) 62),Z1239,Z1239⟩⟩,⟨⟨Z405,(R Z1551 u126 126),Z3589,Z405⟩,⟨Z748,Z1973,(R (R Z3909 u48 48) u112 112),Z748⟩,⟨(R Z1046 u17 17),(R (R Z2379 u112 112) u126 126),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u18 Z1299 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1393 u95 95) u123 123),Z3318,(R u67 (R u65 Z126 65) 67)⟩,⟨Z565,Z1746,Z3756,Z565⟩,⟨Z814,(R (R Z2115 u73 73) u97 97),Z3976,Z814⟩,⟨(R u82 Z1120 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1447,Z3465,Z287⟩,⟨Z631,(R u98 Z1839 98),Z3830,Z631⟩,⟨Z950,(R (R (R u107 Z2219 107) u111 111) u123 123),Z4109,Z950⟩,⟨(R u56 Z1186 56),(R (R Z2726 u55 55) u61 61),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u67 Z333 67),Z1500,Z3539,(R u67 Z333 67)⟩,⟨Z714,(R u98 Z1932 98),Z3877,Z714⟩,⟨(R u82 Z1009 82),(R (R Z2323 u111 111) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1256 u17 17),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z459,(R u63 Z1571 63),Z3595,Z459⟩,⟨Z752,(R (R Z2005 u111 111) u119 119),Z3928,Z752⟩,⟨Z1058,Z2488,Z1058,Z1058⟩,⟨(R u82 Z1322 82),(R u62 (R u60 Z2977 60) 62),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1402,Z3325,(R u67 (R u65 Z130 65) 67)⟩,⟨Z607,(R u107 (R u67 Z1781 67) 107),Z3774,Z607⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2148 98),Z4038,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1141,Z2647,Z1141,Z1141⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1469 u61 61),Z3488,(R (R Z296 u66 66) u69 69)⟩,⟨Z647,Z1866,Z3837,Z647⟩,⟨Z961,(R u60 Z2239 60),(R (R Z4135 u48 48) u112 112),Z961⟩,⟨(R u96 Z1210 96),(R (R Z2750 u119 119) u125 125),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z346,(R u62 Z1519 62),Z3559,Z346⟩,⟨Z719,(R u98 Z1942 98),Z3883,Z719⟩,⟨Z1023,Z2329,Z1023,Z1023⟩,⟨Z1268,Z2922,Z1268,Z1268⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u128 (R u96 Z1645 96) 128),Z3639,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3940,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1331 82),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u60 Z1414 60),Z3333,(R u67 Z176 67)⟩,⟨Z614,(R u107 (R u67 Z1792 67) 107),Z3792,Z614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),Z4045,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1155 u55 55),(R u60 (R u56 Z2665 56) 60),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z308,Z1478,Z3495,Z308⟩,⟨(R (R Z665 u69 69) u73 73),Z1881,Z3858,(R (R Z665 u69 69) u73 73)⟩,⟨(R u18 Z972 18),(R (R Z2275 u112 112) u124 124),Z4155,(R u18 Z972 18)⟩,⟨(R u96 Z1225 96),(R u62 (R u56 Z2755 56) 62),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z377,(R u96 Z1529 96),Z3574,Z377⟩,⟨Z723,(R u98 Z1950 98),Z3897,Z723⟩,⟨Z1037,Z2362,Z1037,Z1037⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2938 u59 59) u61 61),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z543 67),(R u128 (R u96 Z1651 96) 128),Z3665,(R u67 Z543 67)⟩,⟨Z778,(R u56 Z2021 56),(R (R Z3952 u48 48) u112 112),Z778⟩,⟨(R u18 Z1087 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1363 u59 59),(R u62 Z3195 62),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1389 u95 95) u123 123),(R u63 Z3246 63),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u107 (R u67 Z556 67) 107),(R u98 Z1736 98),Z3735,(R u107 (R u67 Z556 67) 107)⟩,⟨(R u96 Z806 96),(R u107 Z2091 107),Z3971,(R u96 Z806 96)⟩,⟨(R u82 Z1109 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1432 96),Z3397,(R u1 Z211 1)⟩,⟨Z627,(R u98 Z1828 98),Z3826,Z627⟩,⟨Z935,(R u107 Z2205 107),Z4104,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2721 u55 55) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R (R Z1497 u95 95) u125 125),Z3527,Z320⟩,⟨Z701,(R (R Z1903 u69 69) u97 97),Z3873,Z701⟩,⟨(R u82 Z1000 82),(R Z2302 u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1242,Z2789,Z1242,Z1242⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1566 63),Z3591,(R u1 Z421 1)⟩,⟨Z749,Z1976,Z3912,Z749⟩,⟨(R Z1048 u17 17),(R u63 Z2396 63),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1311,(R (R Z2964 u123 123) u125 125),Z1311,Z1311⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1394,Z3319,(R u67 (R u65 Z127 65) 67)⟩,⟨Z572,(R (R (R Z1768 u3 3) u33 33) u43 43),Z3763,Z572⟩,⟨(R u96 Z815 96),(R u34 Z2119 34),Z4017,(R u96 Z815 96)⟩,⟨(R u82 Z1121 82),(R Z2644 u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z288,Z1452,Z3467,Z288⟩,⟨Z632,(R u98 Z1840 98),Z3832,Z632⟩,⟨(R u67 Z951 67),(R (R (R u107 Z2221 107) u111 111) u123 123),Z4111,(R u67 Z951 67)⟩,⟨(R u56 Z1189 56),Z2745,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u67 Z343 67),(R u62 Z1507 62),Z3540,(R u67 Z343 67)⟩,⟨Z715,(R u98 Z1936 98),Z3880,Z715⟩,⟨(R u82 Z1011 82),(R (R Z2325 u111 111) u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1260 u17 17),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z497,(R u63 Z1572 63),Z3596,Z497⟩,⟨Z755,(R Z2006 u111 111),Z3930,Z755⟩,⟨Z1064,Z2499,Z1064,Z1064⟩,⟨(R u82 Z1323 82),(R u62 (R u60 Z2978 60) 62),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u60 Z1403 60),Z3327,(R u67 Z139 67)⟩,⟨Z611,(R u107 Z1789 107),Z3786,Z611⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z4040,(R u82 Z906 82)⟩,⟨(R Z1151 u55 55),(R u60 (R u56 Z2652 56) 60),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨Z300,(R Z1470 u61 61),Z3489,Z300⟩,⟨Z648,Z1867,Z3839,Z648⟩,⟨(R u67 Z962 67),(R u60 Z2243 60),(R (R Z4136 u48 48) u112 112),(R u67 Z962 67)⟩,⟨(R u96 Z1213 96),(R Z2751 u125 125),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R Z350 u69 69),(R u62 Z1520 62),Z3560,(R Z350 u69 69)⟩,⟨Z720,(R u98 Z1943 98),Z3884,Z720⟩,⟨Z1025,(R u62 Z2335 62),Z1025,Z1025⟩,⟨Z1274,(R (R Z2933 u59 59) u61 61),Z1274,Z1274⟩⟩,⟨⟨Z512,(R u128 (R u96 Z1647 96) 128),Z3641,Z512⟩,⟨(R (R Z775 u95 95) u111 111),Z2011,Z3945,(R (R Z775 u95 95) u111 111)⟩,⟨Z1076,Z2525,Z1076,Z1076⟩,⟨(R u82 Z1332 82),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z184,(R Z1415 u32 32),Z3335,Z184⟩,⟨Z616,(R u34 Z1801 34),Z3801,Z616⟩,⟨Z917,(R u98 Z2160 98),Z4053,Z917⟩,⟨Z1156,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1156,Z1156⟩⟩,⟨⟨Z309,Z1481,Z3496,Z309⟩,⟨(R (R Z669 u69 69) u73 73),Z1886,Z3860,(R (R Z669 u69 69) u73 73)⟩,⟨(R u18 Z981 18),Z2276,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1231 u120 120),(R u56 Z2757 56),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z378,Z1534,Z3575,Z378⟩,⟨Z724,Z1958,Z3901,Z724⟩,⟨Z1038,Z2364,Z1038,Z1038⟩,⟨Z1288,Z2958,Z1288,Z1288⟩⟩,⟨⟨(R u107 Z545 107),(R u128 (R u96 Z1652 96) 128),Z3680,(R u107 Z545 107)⟩,⟨Z779,(R u56 Z2027 56),Z3963,Z779⟩,⟨(R u18 Z1095 18),Z2594,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z1364 u59 59),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1390 u95 95) u123 123),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u107 Z557 107),(R u98 Z1739 98),Z3738,(R u107 Z557 107)⟩,⟨(R u96 Z809 96),(R u107 Z2093 107),(R (R Z3972 u48 48) u112 112),(R u96 Z809 96)⟩,⟨(R u82 Z1114 82),Z2636,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1437 96),Z3462,(R u1 Z213 1)⟩,⟨Z628,(R u98 Z1836 98),Z3827,Z628⟩,⟨(R (R Z940 u3 3) u17 17),(R u107 Z2211 107),(R (R Z4105 u48 48) u112 112),(R (R Z940 u3 3) u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z331 67),(R Z1498 u125 125),Z3536,(R u67 Z331 67)⟩,⟨Z703,Z1905,Z3874,Z703⟩,⟨(R u82 Z1007 82),Z2307,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1247,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1247,Z1247⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1568 63),Z3593,(R u1 Z423 1)⟩,⟨Z750,(R Z1982 u55 55),Z3913,Z750⟩,⟨Z1051,(R u63 Z2398 63),Z1051,Z1051⟩,⟨(R u82 Z1316 82),Z2965,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1397,Z3321,(R u67 (R u65 Z128 65) 67)⟩,⟨Z605,(R u107 Z1777 107),Z3765,Z605⟩,⟨(R u96 Z817 96),(R u34 Z2122 34),(R (R Z4025 u48 48) u112 112),(R u96 Z817 96)⟩,⟨Z1129,(R (R Z2645 u119 119) u123 123),Z1129,Z1129⟩⟩,⟨⟨Z289,Z1455,Z3469,Z289⟩,⟨Z633,(R u98 Z1841 98),Z3833,Z633⟩,⟨Z952,(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R Z4124 u48 48) u112 112),Z952⟩,⟨(R u56 Z1192 56),(R (R Z2747 u119 119) u125 125),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u67 Z344 67),(R u62 Z1509 62),Z3542,(R u67 Z344 67)⟩,⟨Z716,(R u98 Z1937 98),Z3881,Z716⟩,⟨(R u82 Z1012 82),(R (R Z2326 u111 111) u125 125),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1262,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1262,Z1262⟩⟩,⟨⟨Z498,(R u63 Z1573 63),Z3613,Z498⟩,⟨Z761,(R (R Z2008 u111 111) u119 119),(R (R Z3931 u48 48) u112 112),Z761⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1328 82),Z3001,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u60 Z1404 60),Z3328,(R u67 Z172 67)⟩,⟨Z612,(R u107 (R u67 Z1790 67) 107),Z3787,Z612⟩,⟨(R u82 Z907 82),(R u98 Z2152 98),(R (R Z4041 u48 48) u112 112),(R u82 Z907 82)⟩,⟨(R Z1153 u55 55),(R u60 Z2656 60),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z303,(R Z1471 u61 61),Z3491,Z303⟩,⟨Z654,(R Z1874 u33 33),Z3841,Z654⟩,⟨(R u67 Z963 67),(R u107 Z2253 107),(R (R Z4138 u48 48) u112 112),(R u67 Z963 67)⟩,⟨(R u96 Z1216 96),(R (R Z2752 u119 119) u125 125),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z353,(R u96 Z1527 96),Z3566,Z353⟩,⟨Z721,(R u98 Z1948 98),Z3885,Z721⟩,⟨Z1027,(R u62 Z2339 62),Z1027,Z1027⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2934 u59 59) u61 61),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z518,(R u128 (R u96 Z1648 96) 128),Z3644,Z518⟩,⟨(R (R Z776 u95 95) u111 111),(R u56 Z2014 56),Z3949,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1344,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u96 Z1421 96),Z3337,(R Z193 u66 66)⟩,⟨Z618,(R u34 Z1810 34),Z3803,Z618⟩,⟨Z922,(R u98 Z2161 98),Z4055,Z922⟩,⟨Z1167,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1167,Z1167⟩⟩,⟨⟨Z310,Z1490,Z3500,Z310⟩,⟨(R (R Z670 u69 69) u73 73),Z1892,Z3861,(R (R Z670 u69 69) u73 73)⟩,⟨(R u18 Z986 18),(R Z2297 u61 61),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1235,(R u62 Z2762 62),Z1235,Z1235⟩⟩,⟨⟨Z400,(R u96 Z1538 96),Z3579,Z400⟩,⟨Z735,Z1962,Z3906,Z735⟩,⟨Z1039,(R (R Z2376 u112 112) u126 126),Z1039,Z1039⟩,⟨(R u18 Z1290 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R u96 (R Z1653 u95 95) 96),Z3684,(R u107 (R u67 Z547 67) 107)⟩,⟨Z782,Z2041,Z3964,Z782⟩,⟨Z1100,(R (R Z2615 u55 55) u59 59),Z1100,Z1100⟩,⟨(R Z1366 u59 59),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
