import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2208675 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469359644) (lf 90119) (lf 90119)) (lf 7046832169) (lf 62127843434513) (lf 136905641320661)) (node (node (lf 95117487743115) (lf 548922) (lf 95117487743115) (lf 95117487743115)) (lf 11879653521) (lf 66526426865689) (lf 3424519)) (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (lf 1414163272303001642) (lf 958565) (lf 3227973)) (node (lf 2214780943) (lf 15638012103) (lf 110016824868412175078228012) (lf 3359091))) (node (node (node (lf 4764917767) (lf 442403) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 123709085556881) (lf 13872528070710125199448)) (node (node (lf 5301723143) (lf 16107044931) (lf 5301723143) (lf 5301723143)) (lf 133602810945683) (lf 14698561690) (lf 3440927)) (node (lf 1253401) (lf 16980091053) (lf 66528037642343) (lf 3162451)) (node (lf 123705863938201) (lf 120410416455883) (lf 1974385) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 16107462768) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 12470512450370236071954) (lf 14020102025498824900668)) (node (node (lf 97316510998665) (lf 128657491050586) (lf 97316510998665) (lf 97316510998665)) (lf 16443154611) (lf 6510338139) (lf 3359023)) (node (lf 1946378251) (lf 811075) (lf 136905372803241) (lf 3473761)) (node (lf 1859747) (lf 7315497035) (lf 132506990739632) (lf 9664118800))) (node (node (node (lf 9597722763) (lf 16107044910) (lf 9597722763) (lf 9597722763)) (lf 25841409253391) (lf 6241853525) (lf 8657969249)) (node (node (lf 82814444134824463330082835) (lf 16643981413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1515577) (lf 15101198496) (lf 3178809)) (node (lf 1286173) (lf 13490512007) (lf 130307900334283) (lf 3391851)) (node (lf 30239724199943) (lf 12322848423588720590862) (lf 134156727894194) (lf 10200924184)))) (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 62127843385361) (lf 134706483601589)) (node (node (lf 112710479126669) (lf 827450) (lf 112710479126669) (lf 112710479126669)) (lf 1080961228892078224) (lf 12691900403601361141784) (lf 3326223)) (node (lf 954862087250813074) (lf 1548349) (lf 1612345848116297798) (lf 3162439)) (node (lf 1288081172622163982) (lf 15638012041) (lf 132507057873069) (lf 3539315))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 58827831861259) (lf 132505178546321) (lf 136905641238713)) (node (node (lf 113809185431687) (lf 119860592590926) (lf 113809185431687) (lf 113809185431687)) (lf 133052920774802) (lf 53332555817045) (lf 3178789)) (node (lf 101715094462613) (lf 1135011022027194524) (lf 66528037642313) (lf 3211609)) (node (lf 10805780625) (lf 120410282221707) (lf 70926084153393) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 133605361361107) (lf 16980541676)) (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058197) (lf 778331) (lf 3506479)) (node (lf 3959644179) (lf 1745097) (lf 1080992019110232232) (lf 3162467)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 1990771) (lf 119856431841296))) (node (node (node (lf 10403045515) (lf 475190) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 14295916693) (lf 3219847)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 66524279136297) (lf 1859683) (lf 3440955)) (node (lf 86322065875085) (lf 15503777927) (lf 1062978719843958954) (lf 3539307)) (node (lf 88858040197222780681601030) (lf 114912858267791) (lf 2007157) (lf 113259898847256)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 114912858316945) (lf 139104664330421)) (node (node (lf 1171471) (lf 16241279034) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 51133398212635) (lf 3424531)) (node (lf 1677910023) (lf 68723570860077) (lf 128108608643271) (lf 3162443)) (node (lf 2214830105) (lf 58829174317131) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 13355835527) (lf 14631067738) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 8855446076609906966672) (lf 136905574121656)) (node (node (lf 113259295359110) (lf 128656685744206) (lf 113259295359110) (lf 113259295359110)) (lf 7852171315) (lf 68725718605901) (lf 3309861)) (node (lf 6789122479188201341064) (lf 1515697) (lf 108807751488355205353373736) (lf 3490139)) (node (lf 1335331) (lf 129206509461643) (lf 13577380161132188991536) (lf 3473791))) (node (node (node (lf 1138699) (lf 475182) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 14698569875) (lf 139104597409980)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772796967) (lf 53332555800609) (lf 3277107)) (node (lf 6107389979) (lf 56630151028807) (lf 59930565173323) (lf 3408231)) (node (lf 1417385) (lf 14027432077) (lf 1666395641519816786) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 15033172022) (lf 13624369291) (lf 13624369291)) (lf 26941189333009) (lf 1720518) (lf 3293443)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 16711622837) (lf 106994141370980030466244642) (lf 3178813)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 68727060930667) (lf 3342701)) (node (lf 92370185240710) (lf 114363102445710) (lf 68727329415253) (lf 126454038577176)))) (node (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 132506252353743) (lf 1135043461982617780)) (node (node (lf 43433863553039) (lf 14630469699) (lf 43433863553039) (lf 43433863553039)) (lf 63225610002451) (lf 12765570287955624935450) (lf 3375389)) (node (lf 10256632912558071889926) (lf 11658900734476825231388) (lf 1044962122311188646) (lf 3408207)) (node (lf 6509830169) (lf 58829174300683) (lf 1135039063399416012) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 15436374118) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 63228026200147) (lf 70926889558077)) (node (node (lf 82209907429036952849072136) (lf 138552290541646) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93091568025198314593337364) (lf 68725987057741) (lf 3195179)) (node (lf 828750302635278472) (lf 103366442483872) (lf 136904835915977) (lf 3318163)) (node (lf 811043) (lf 1053962173263995018) (lf 132507057856721) (lf 85771570872336))) (node (node (node (lf 2885902347) (lf 15033172014) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 1744981) (lf 8658067569)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828646) (lf 106390194929471084095537184) (lf 3424567)) (node (lf 85772310036618) (lf 13893181639) (lf 1630362445917470794) (lf 3178857)) (node (lf 1368103) (lf 44535523139655) (lf 134706483716307) (lf 138548129792016))) (node (node (node (lf 15944059559947) (lf 16107044918) (lf 15944059559947) (lf 15944059559947)) (lf 11216124826914660876304) (lf 1622166) (lf 3482023)) (node (node (lf 15944596496403) (lf 136355548954736) (lf 15944596496403) (lf 15944596496403)) (lf 1116994424494424216) (lf 133056612294818) (lf 3350935)) (node (lf 846763051944411276) (lf 7047159881) (lf 59930564993069) (lf 3441009)) (node (lf 3825541159) (lf 62127843434573) (lf 112434528969722038816768052) (lf 136349643374616))))) (node (node (node (node (node (lf 155655) (lf 10469425180) (lf 155655) (lf 155655)) (lf 7046897705) (lf 62128917192781) (lf 136905641320629)) (node (node (lf 95118293049483) (lf 13825065018) (lf 95118293049483) (lf 95118293049483)) (lf 16174686377) (lf 66526963769417) (lf 3178761)) (node (lf 99516339658901) (lf 1414163272303001626) (lf 1892455) (lf 3260741)) (node (lf 1812127759) (lf 13490512009) (lf 110016824881924623227781164) (lf 3391859))) (node (node (node (lf 4765048839) (lf 1335350) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 132505178579089) (lf 13872528070710125199416)) (node (node (lf 5301985295) (lf 16241279043) (lf 5301985295) (lf 5301985295)) (lf 98968060313746) (lf 14698496154) (lf 3473695)) (node (lf 31338296188951) (lf 16980091037) (lf 62129454243913) (lf 3277139)) (node (lf 10805813393) (lf 129206509478091) (lf 70926084186217) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 16241279011) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 14698586323) (lf 14020102025498824769596)) (node (node (lf 114910844559501) (lf 131956025983066) (lf 114910844559501) (lf 114910844559501)) (lf 12685090997) (lf 6510338127) (lf 3408175)) (node (lf 3959660571) (lf 696393) (lf 132506789159081) (lf 3490145)) (node (lf 368681) (lf 6241787981) (lf 132506990543024) (lf 9664151568))) (node (node (node (lf 10403029131) (lf 16241279022) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417126) (lf 7852466261) (lf 3162371)) (node (node (lf 10134659219) (lf 16912449637) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 1843360) (lf 3309881)) (node (lf 51131384602653) (lf 15503843527) (lf 130307900334251) (lf 3441003)) (node (lf 56628540203047) (lf 12322848423038629232654) (lf 134156727763122) (lf 10200989720)))) (node (node (node (node (lf 1335431) (lf 119857237147676) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 62128917192721) (lf 139104933028053)) (node (node (lf 112711552966797) (lf 15435874362) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 1794139) (lf 3375377)) (node (lf 954862087519248530) (lf 33539064504349) (lf 1612345848116297766) (lf 3211591)) (node (lf 1288081172622131214) (lf 1044949476249747592) (lf 139104127639757) (lf 3277173))) (node (node (node (lf 13355786375) (lf 13825064995) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 132506252353681) (lf 16712106216)) (node (node (lf 79174434898054) (lf 123159127523406) (lf 79174434898054) (lf 79174434898054)) (lf 1482805) (lf 53332555817037) (lf 3195173)) (node (lf 101715631349911) (lf 1548473) (lf 66528037642281) (lf 3359067)) (node (lf 123705863905425) (lf 129206375243915) (lf 62129454063665) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 16912449571) (lf 110512261243017) (lf 110512261243017)) (lf 11611234445) (lf 120410819158163) (lf 139104597409980)) (node (node (lf 7674638247921714299016) (lf 15033213024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443220149) (lf 778319) (lf 3522863)) (node (lf 6107127827) (lf 1745101) (lf 1117020816129196200) (lf 3309923)) (node (lf 1384611) (lf 15906480331) (lf 64329148555347) (lf 123154966773776))) (node (node (node (lf 11476787339) (lf 548918) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 16443416725) (lf 3227907)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 63229100089443) (lf 3473723)) (node (lf 103914386186389) (lf 1035941177416278150) (lf 129758144315562) (lf 3178861)) (node (lf 88859811084653856798556166) (lf 114363102478534) (lf 68727597867123) (lf 119856968712216)))) (node (node (node (node (lf 89070240874630) (lf 128653330300956) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 123709085573321) (lf 1135043461982863540)) (node (node (lf 1140973575) (lf 16643981370) (lf 1140973575) (lf 1140973575)) (lf 63225475784723) (lf 50033349713947) (lf 3211543)) (node (lf 3691192343) (lf 68723570860061) (lf 127558852821190) (lf 3244363)) (node (lf 2214830097) (lf 58829040082955) (lf 139104396091565) (lf 3375481))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 94569476931722) (lf 8855446076609906933904) (lf 16712007864)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 68725718605853) (lf 3326245)) (node (lf 720660063086346376) (lf 1515681) (lf 136905372803303) (lf 3539291)) (node (lf 319523) (lf 129207314768011) (lf 13577312604388730732592) (lf 3506559))) (node (node (node (lf 1812062219) (lf 548910) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 16309182611) (lf 1056863)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 53332555735073) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 56630151012359) (lf 59930565173291) (lf 3424615)) (node (lf 1482921) (lf 15906480269) (lf 1666395641519816754) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 827446) (lf 13624500363) (lf 13624500363)) (lf 62125695688745) (lf 14094483606) (lf 3326211)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 12416524441) (lf 133606435250403) (lf 3244349)) (node (lf 720662262378037388) (lf 7047028807) (lf 62129722712109) (lf 3285391)) (node (lf 126455045701766) (lf 113813011087502) (lf 68727329415221) (lf 128653061865496)))) (node (node (node (node (lf 2617368583) (lf 138548935098396) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 123709085573265) (lf 2039929)) (node (node (lf 3154239499) (lf 15033172035) (lf 3154239499) (lf 3154239499)) (lf 63225878437907) (lf 12765570287405265141786) (lf 3391773)) (node (lf 10268893331) (lf 12685058205) (lf 127558852591782) (lf 3457359)) (node (lf 6509830161) (lf 99739700883462732043010058) (lf 1080994218401956012) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 15704342563) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 63227623530515) (lf 68727329366109)) (node (node (lf 79724190736521) (lf 123159932829786) (lf 79724190736521) (lf 79724190736521)) (lf 12416622771) (lf 53332555702301) (lf 3244331)) (node (lf 828750302635262088) (lf 581699) (lf 136904835915945) (lf 3375457)) (node (lf 1368227) (lf 1679437) (lf 132507057660081) (lf 9663963152))) (node (node (node (lf 5033385995) (lf 827438) (lf 5033385995) (lf 5033385995)) (lf 26941189349415) (lf 5973385299) (lf 8658067553)) (node (node (lf 3422773267) (lf 15704342629) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828630) (lf 106390194929471084095471648) (lf 3473719)) (node (lf 119857237680274) (lf 127007486189767) (lf 1630362445917470762) (lf 3211625)) (node (lf 30239724216359) (lf 44535523139599) (lf 134706483716275) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 16241279030) (lf 24740957921293) (lf 24740957921293)) (lf 11879686289) (lf 14094483606) (lf 3514795)) (node (node (lf 86321931657363) (lf 138554572243056) (lf 86321931657363) (lf 86321931657363)) (lf 33539064487963) (lf 827491) (lf 3547567)) (node (lf 846764701413179532) (lf 5973286921) (lf 68727060930637) (lf 3457393)) (node (lf 2751782921) (lf 53331750412361) (lf 112434676543674628493180980) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469457948) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766601) (lf 62127843418129) (lf 139104664576213)) (node (node (lf 112710479093899) (lf 14630469690) (lf 112710479093899) (lf 112710479093899)) (lf 132503030800529) (lf 53332287234073) (lf 3391755)) (node (lf 117108525703317) (lf 1414163272302936090) (lf 57731273482311) (lf 3293509)) (node (lf 1288047087359016974) (lf 15638077641) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 79187223900077411688054791) (lf 475171) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827831894059) (lf 132506252353737) (lf 13872528070710125068344)) (node (node (lf 81605370723237347941498886) (lf 16643981379) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 133052988022946) (lf 120410617757850) (lf 3490079)) (node (lf 84628054252200188107210760) (lf 139100905971869) (lf 62129454243881) (lf 3342675)) (node (lf 123705863938193) (lf 113813212455051) (lf 62129722695761) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 16241680498) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 16309199059) (lf 14020102025498287898684)) (node (node (lf 114910844559497) (lf 133055537627226) (lf 114910844559497) (lf 114910844559497)) (lf 12416622741) (lf 794719) (lf 3440943)) (node (lf 6107144219) (lf 11953940565911115726914) (lf 136904835670185) (lf 3514795)) (node (lf 434217) (lf 7315529805) (lf 132506722107568) (lf 9664225296))) (node (node (node (lf 11476770955) (lf 16643981358) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417102) (lf 7852499029) (lf 3187075)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 15101198496) (lf 3359035)) (node (lf 85835946946058649289785356) (lf 13893165191) (lf 129758144512202) (lf 3457387)) (node (lf 56628003266567) (lf 114912858300615) (lf 1099011914909499570) (lf 10201022488)))) (node (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 123709085573325) (lf 139104933028021)) (node (node (lf 918828891648401546) (lf 15704342586) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 51133398278219) (lf 3457297)) (node (lf 1237015) (lf 68723570860085) (lf 1612345848116068390) (lf 3293511)) (node (lf 1288081172219478030) (lf 1663051) (lf 139104127639725) (lf 3309941))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 90068884478223274941366282) (lf 8265082710607389065360) (lf 136905574121656)) (node (node (lf 113259362508938) (lf 13825253454) (lf 113259362508938) (lf 113259362508938)) (lf 3825639475) (lf 68725987057755) (lf 3227941)) (node (lf 101715094462601) (lf 1548465) (lf 108807456308923179341512744) (lf 3391835)) (node (lf 15100813465) (lf 129207314800843) (lf 70926083956785) (lf 3408255))) (node (node (node (lf 900812294115631238) (lf 16912769148) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 133604958691475) (lf 16980541628)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443154581) (lf 1843297) (lf 3178801)) (node (lf 3959644171) (lf 14228750536) (lf 1117024664621220008) (lf 3342691)) (node (lf 1417379) (lf 13758980237) (lf 64329148424243) (lf 9664503824))) (node (node (node (lf 13624270987) (lf 13825065014) (lf 13624270987) (lf 13624270987)) (lf 26941189365777) (lf 134154714497172) (lf 3260675)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 11511308765289616048152) (lf 106993846205060452603936802) (lf 3506491)) (node (lf 103914386186381) (lf 1646665) (lf 129207784521898) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 936862535504150670) (lf 66528306159701) (lf 123155503644696)))) (node (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 132505178595529) (lf 1117027414004367540)) (node (node (lf 3154255887) (lf 16912449594) (lf 3154255887) (lf 3154255887)) (lf 32439284424723) (lf 12765570287955625001034) (lf 3424537)) (node (lf 3691175955) (lf 11658617006051033448476) (lf 127558852821158) (lf 3342667)) (node (lf 6509830173) (lf 58829979639883) (lf 132507057627309) (lf 3408249))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (lf 128654404575394) (lf 8855446076609772716176) (lf 136905574121656)) (node (node (lf 44533509398537) (lf 133054732320846) (lf 44533509398537) (lf 44533509398537)) (lf 7852204085) (lf 68725987057749) (lf 3211559)) (node (lf 828750302635278484) (lf 1450145) (lf 132506789404873) (lf 3244381)) (node (lf 352291) (lf 981897982156300426) (lf 13577380161132188794928) (lf 3539327))) (node (node (node (lf 2885804043) (lf 13825065006) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 133605361344659) (lf 25636634718)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 31339772698647) (lf 53332287299617) (lf 3424565)) (node (lf 120407060603027) (lf 12027628456416746422278) (lf 59930564976683) (lf 3457383)) (node (lf 1482925) (lf 1062963875027697804) (lf 1666395641519685682) (lf 133050571571216))) (node (node (node (lf 7453250302387237781643) (lf 15435874358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688721) (lf 1720470) (lf 3350935)) (node (node (lf 14161436819) (lf 138554169589866) (lf 14161436819) (lf 14161436819)) (lf 16711622825) (lf 128658297348258) (lf 3277117)) (node (lf 846764701413228692) (lf 5973352521) (lf 68726792478797) (lf 3375473)) (node (lf 1384489) (lf 1712209) (lf 68727597867093) (lf 131951596797976)))) (node (node (node (node (lf 4764852231) (lf 376867) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 5301723147) (lf 15435874371) (lf 5301723147) (lf 5301723147)) (lf 92487031301390908245950482) (lf 120410684874907) (lf 3359007)) (node (lf 10268893319) (lf 16980091061) (lf 127008761233574) (lf 3490127)) (node (lf 88521223381137) (lf 99740291179273090748661770) (lf 1135037413930401964) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 15704809578) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 63228026183699) (lf 68727329235005)) (node (node (lf 97316511015053) (lf 14630559834) (lf 97316511015053) (lf 97316511015053)) (lf 12685058227) (lf 68725987057693) (lf 3309867)) (node (lf 1269787) (lf 614467) (lf 128108608430249) (lf 3408225)) (node (lf 1400995) (lf 5436448843) (lf 132506789224625) (lf 10939924496))) (node (node (node (lf 5033517067) (lf 15435874350) (lf 5033517067) (lf 5033517067)) (lf 26941189349391) (lf 6241820755) (lf 8658034801)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 1396146674501730326) (lf 106390194929471083827036192) (lf 3506487)) (node (lf 119857237680266) (lf 113812943986823) (lf 1630362445917274154) (lf 3309929)) (node (lf 56628003282983) (lf 12322848423588720623686) (lf 134706483585203) (lf 10200834072))) (node (node (node (lf 42333143965709) (lf 16643981366) (lf 42333143965709) (lf 42333143965709)) (lf 16174686381) (lf 66526963769429) (lf 3547567)) (node (node (lf 117108257235091) (lf 136355683172466) (lf 117108257235091) (lf 117108257235091)) (lf 33539064422427) (lf 860261) (lf 3178821)) (node (lf 2214813719) (lf 7047028745) (lf 68727060930605) (lf 3482023)) (node (lf 7046766631) (lf 62128917192783) (lf 112434676557187076642734132) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 62128917192777) (lf 139104664576181)) (node (node (lf 95118293082253) (lf 15033172026) (lf 95118293082253) (lf 95118293082253)) (lf 16174686353) (lf 66526963769369) (lf 3457291)) (node (lf 117110136348821) (lf 1414162721943142426) (lf 57731273252903) (lf 3342661)) (node (lf 1288081172622163990) (lf 14027399305) (lf 132507057873101) (lf 3506547))) (node (node (node (lf 9597689991) (lf 1335354) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 123709085524113) (lf 13872528070709319761976)) (node (node (lf 113809185431691) (lf 16912449603) (lf 113809185431691) (lf 113809185431691)) (lf 1089970077883973778) (lf 120410617757850) (lf 3522847)) (node (lf 84122774184073) (lf 139100905906333) (lf 66527500755017) (lf 3178841)) (node (lf 15100813469) (lf 129207314784459) (lf 62129722695729) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 14295916691) (lf 139104664527037)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443187381) (lf 6376087631) (lf 3457327)) (node (lf 50031738724379) (lf 1679561) (lf 1117024664621465768) (lf 3539297)) (node (lf 827433) (lf 7315628109) (lf 1085497268139327664) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 16912449582) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 16443416787) (lf 3195139)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 15101198496) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 127007486173319) (lf 129758144512170) (lf 3506539)) (node (lf 56628540137479) (lf 114912858300559) (lf 133605831098546) (lf 10201096216)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 12416589993) (lf 132505178595533) (lf 136905641074869)) (node (node (lf 918828892453707914) (lf 16107044922) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 51133398278171) (lf 3490065)) (node (lf 1677910035) (lf 33539064438813) (lf 1612345298024710182) (lf 3342663)) (node (lf 1318945) (lf 50033081294923) (lf 130307900154029) (lf 3342709))) (node (node (node (lf 11208351879) (lf 14630469667) (lf 11208351879) (lf 11208351879)) (lf 90068884532266470469812234) (lf 8855378520966094717072) (lf 16712106168)) (node (node (lf 113259362508934) (lf 126457662455886) (lf 113259362508934) (lf 113259362508934)) (lf 4094074931) (lf 53332555816989) (lf 3260709)) (node (lf 101715094446217) (lf 1548449) (lf 108807751456828358694338600) (lf 3440987)) (node (lf 15100813457) (lf 120410416439435) (lf 13577380161132188991568) (lf 3441023))) (node (node (node (lf 900812294652502150) (lf 442414) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 16309248211) (lf 16980476092)) (node (node (lf 7674638256168252850312) (lf 128657893703776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857885867424759956) (lf 53332555800657) (lf 3162419)) (node (lf 6107127819) (lf 1630279) (lf 1925227) (lf 3359079)) (node (lf 1482915) (lf 15906513101) (lf 63228563054643) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 14630469686) (lf 11476885643) (lf 11476885643)) (lf 62125695688749) (lf 14161600663) (lf 3285391)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 12416622745) (lf 106994141352965631956762658) (lf 3522875)) (node (lf 103914386137229) (lf 5436416071) (lf 1941613) (lf 3309933)) (node (lf 127004935774343) (lf 114363102478478) (lf 66528306159669) (lf 10201374744)))) (node (node (node (node (lf 2617319431) (lf 133051376877596) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 114912858284177) (lf 1135041812513849524)) (node (node (lf 5301739535) (lf 13825065027) (lf 5301739535) (lf 5301739535)) (lf 63225878470707) (lf 12765570287955625000986) (lf 3244315)) (node (lf 3691175943) (lf 11658900734477227950124) (lf 1044962122311188646) (lf 3359055)) (node (lf 2214797329) (lf 50033081278475) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1335397) (lf 13356032135) (lf 13356032135)) (lf 128654337392778) (lf 1728595) (lf 2072701)) (node (node (lf 82209907429036952849072140) (lf 136353267253326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852236853) (lf 53332555767837) (lf 3309863)) (node (lf 828746454143238280) (lf 12685090977) (lf 132506789404841) (lf 3342685)) (node (lf 417827) (lf 1053955576194228362) (lf 13577380161131920359472) (lf 83572547584016))) (node (node (node (lf 5033287691) (lf 14630469678) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 1089990970819895442) (lf 8658067577)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 30239992635415) (lf 106390194929471084095537232) (lf 3408183)) (node (lf 120407060603019) (lf 12027736542807803314182) (lf 58830516477995) (lf 3539303)) (node (lf 98967590600866) (lf 1695823) (lf 1666395090623021106) (lf 136349106503696))) (node (node (node (lf 1155085) (lf 15704342582) (lf 1155085) (lf 1155085)) (lf 62125695672337) (lf 14094483606) (lf 3449251)) (node (node (lf 1220629) (lf 133057014022256) (lf 1220629) (lf 1220629)) (lf 16711622809) (lf 133056343859362) (lf 3309885)) (node (lf 846764701413228684) (lf 7047094345) (lf 68726792478765) (lf 3408241)) (node (lf 3288670247) (lf 53331750412365) (lf 68727597867061) (lf 133051108442136)))) (node (node (node (node (lf 2617434119) (lf 1335342) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 132506252353741) (lf 66528305946681)) (node (node (lf 3154239495) (lf 15704342595) (lf 3154239495) (lf 3154239495)) (lf 92487031319405306755432466) (lf 14698561738) (lf 3408159)) (node (lf 83573018345606) (lf 12684992669) (lf 1908841) (lf 3539279)) (node (lf 10805813401) (lf 99740291233316286277107722) (lf 1135039063399170220) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 12470404363979179180050) (lf 14020102025498824900700)) (node (node (lf 114910844559503) (lf 126458467762266) (lf 114910844559503) (lf 114910844559503)) (lf 12148170901) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 1946378259) (lf 680003) (lf 136905372803273) (lf 3440993)) (node (lf 1466531) (lf 6241755211) (lf 132506990739664) (lf 9664053264))) (node (node (node (lf 80396297311661228071944203) (lf 15704342574) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189316623) (lf 7852433491) (lf 8658034785)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 1396146124410372118) (lf 1843408) (lf 3522871)) (node (lf 119857170497674) (lf 15503794375) (lf 1630361895557480490) (lf 3342697)) (node (lf 56628540153895) (lf 12322848423588720623630) (lf 134156727894226) (lf 10939990040))) (node (node (node (lf 86321394720907) (lf 16912449590) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 53332287332377) (lf 3383707)) (node (node (lf 99516339626131) (lf 138554706460786) (lf 99516339626131) (lf 99516339626131)) (lf 32439015923739) (lf 893029) (lf 3195205)) (node (lf 2214813711) (lf 14027399367) (lf 110016382146554406048989228) (lf 3539313)) (node (lf 3825606697) (lf 53331750412305) (lf 139104933028083) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2162481c44f08e1 0x1602482c7cb04ea 0x130c1ee490789fe 0xdfc1f7490987fa) (w 0xd3c238490b87e6 0x243e04a8264921b 0x1a72488c7ab0e9d 0x1e64362469d8f56)) (q (w 0x235248ac7531227 0x61a48bc8cd0a42 0x1ac055491982a2 0x247620883ee9237) (w 0x221a48fc7990f2d 0x13cc289492182a2 0x1b063d586c09247 0x13743cb87990e7d))) (q (q (w 0x1e5e29086208e7f 0x249645f81511115 0x62c493c69d0e75 0x19fc3d486549253) (w 0x24b63d587a89257 0x24c632a892f8e76 0x1eac372493389ba 0x1c1439c86b08dcb)) (q (w 0x1d5249ac3450392 0x24e628789378cf2 0x1e4a49dc0950f9d 0x24f632a892d925a) (w 0x153249fc3ad093d 0x113c24f4941841a 0x251601683f09287 0xd324a3c7ab0ee9)))) (q (q (q (w 0x1a9a4a4c411082e 0x25360c4894b8cfa 0x160438087910ed9 0x1d143474581868a) (w 0x253e0f182628d1f 0x1952360c6c10ee9 0x19f43da47b38f66 0x1a8a4a8c6a70caa)) (q (w 0x11e24a9c6c70efa 0x5440c44955823a 0x131426488ba92af 0x256e112826492b3) (w 0x22fa4aec3630f9d 0x1e74367495f86c6 0x1b3e0e4829d0d52 0x19024b0c2c70c31))) (q (q (w 0x258e32b85f7061a 0x1d3a4b2c37f08f1 0xd324a3c5af128e 0xdfc1b58967881e) (w 0x25ae4a9818892d3 0x25b60cc81130315 0x192a4b7c2bb0545 0x16fa4b8c249049a)) (q (w 0xc8c0bb49738b0a 0x25de0d684e292eb 0x12224bcc3231129 0x1e82334c6690e52) (w 0x1d143a1467f8cfe 0x1d0e3be871a8e53 0x1d1438e497b8f62 0x19de33b86d88e3b))))) (q (q (q (q (w 0x1caa4bec92709b5 0x25fe39d872b8f56 0x1b9a4c0c67b0dd9 0x261634f89838f4a) (w 0x4a4c0c9810e61 0x213400948319062 0x262641a8012930f 0xfaa413c8270025)) (q (w 0x1ebc32a498b86c6 0x263e1d084a2931b 0xb724c8c6790d8d 0x340ad499385c2) (w 0x10341a6415b82ba 0x2656145830282bb 0x1a9416e867b0db9 0x266633b86a0932f))) (q (q (w 0x266e2db867d0efd 0x1ec2411c8230025 0x1954363899d8efa 0x1b2a4cfc2670d8f) (w 0x1e943d149a18cfa 0x19ee33d86a49347 0x1abc14f866f0da1 0x1a9637e83448cdf)) (q (w 0x1aca368c84d03ad 0x128233ac1c90cea 0x17fc31746b381de 0x26962ff85e0909b) (w 0x1c5a4d3c4f30acd 0x26a639d87178f56 0x6124d5c7a50e59 0xd641f841859332)))) (q (q (q (w 0x22e420c88fa935b 0x26c62ff862a935f 0xf844d9c7430d45 0x196c32b88d4936b) (w 0x197433088d4936f 0x21c432f887c9373 0x1b6648986d89377 0x19a61a286690dfd)) (q (w 0xfc41f5806d0155 0x26f626588549227 0x231a4dfc3af093d 0x148428649c18992) (w 0x271626588b69387 0x4a4e3c81f0025 0x1314466482d905a 0x234c27588ce9393))) (q (q (w 0xafc08549cb898a 0x20d62628834939b 0x273e466865f11d5 0x274613389530315) (w 0x11d24b4c9690b89 0xe142a549d3888e 0x20424eac5c30b82 0x62a4ebc88b0286)) (q (w 0x197c47c49d992a2 0x1dea4dcc9b911a2 0x15ac27c49db8cf2 0x12cc45d49dd80e2) (w 0x15aa4efc80d11ae 0x167a4f0c24904aa 0xd2c21a49e3879e 0x89418249e58692)))))) (q (q (q (q (q (w 0x75417c49e78626 0x1e643c249e983a2 0x31a4f6c6e913d7 0x1e024f7c06500d6) (w 0x15bc2e049f18f56 0x27d61b283f093e7 0x22fa4fbc44308e5 0xd324fcc86f03c6)) (q (w 0x1e9436b49fb8886 0x19fc3c049fd8f06 0x1e061b283f28cff 0x1e524ffc3f507e1) (w 0x1e56311863f1346 0x198a500c6d904d1 0x143548a038f3a 0x8841138a058392))) (q (q (w 0x281e2f68624844f 0x1e0a504c4870c49 0x27f416d4a0b8f4a 0x8941344a0d8ba6) (w 0x19943318004941f 0x19964c187508cc7 0xfc23bbc9a30eed 0x17ac2ea4a11806a)) (q (w 0x28563d286c29427 0x89443246e78dce 0x10541a64a179126 0x286e14b83069433) (w 0x282233ec67d0ddd 0x70427b46ef85d6 0x282637287a089ef 0x19e436d4a1d8606)))) (q (q (q (w 0x287650e86428cf3 0x175250fc3ad07e5 0x1b42b649fd93fa 0x16142b34a2180d6) (w 0x131426588aa9447 0x289e4ac83ad144b 0x1932514c5e90c91 0x16143244a2b8612)) (q (w 0x28be26287ec945b 0x4a518c4c510e1 0x61416d4835906a 0x11ca0c2c2eb0226) (w 0x28543c14a338236 0x17442b78a288f07 0x28de2628858946b 0x1d9251cc4c5119d))) (q (q (w 0x28ee37587658efa 0x28f632782cb0c91 0xc0a33cc6790ea9 0x8942ae4a3f852e) (w 0x157451d83049483 0x290e3d287609477 0xa040634a458dae 0x29262dd859a948f)) (q (w 0x1d8a525c56f0c9d 0xc023b1c7850f32 0x1b0413247858cfa 0x29360ec85168d83) (w 0x16fa3b0ca150ec1 0x1e743904a158ade 0x1c42527c6fd0e43 0xe6c37e87118f3a))))) (q (q (q (q (w 0x17ac45c4a51868a 0x295620c84de94a7 0x193252bc3ad094d 0x9ac2da4a598c16) (w 0xe0c1c0821a94b7 0x297e2b8864494bb 0x298626f83e508f1 0x16d2531c44f094d)) (q (w 0x1e643a94a658ae2 0x29a61b183f294cf 0x11ca535c06907dd 0xfaa239c033006e) (w 0x3ac23a4a6d86b2 0x29c61d0834c94df 0x152a539c45108e1 0x29d62df85c30426))) (q (q (w 0x11ea53bc49d08e9 0x1b641314a7986ca 0xb1c30b46d985ba 0x11d253dc62b0c66) (w 0xf942384a7d81e6 0x28d651a855894ff 0x2a06286867905b9 0x147c541c5e90c55)) (q (w 0x2a1e28f8632950b 0x18ac31782170a91 0x2a2e0f885149513 0x278a0aec41302b9) (w 0x2a362b2856d049a 0x4a365c99b0d95 0x280c37e47df8fbe 0x281237ec345000a)))) (q (q (q (w 0x5c24cdc28d052a 0x4a501c083063e 0x10941a641cb8396 0x2a4628f862c951f) (w 0xfca549c40b09b9 0x113c23a4a9580e2 0x2a661d384a2952f 0x18ba54dc4490941)) (q (w 0x1f0254ec62b042e 0x72254fc84f012a 0x15842cd466f8cde 0x19242ef83cb04aa) (w 0x1e9434f4aa18c9a 0x195449686249547 0x1362552c5eb125b 0x26ac3d64aa79262))) (q (q (w 0x2aae32a84951553 0x2ab6260865b095a 0x2abe1c783970df9 0x2ac61c2837f0a35) (w 0x1922559c4f30bbd 0x1c41db4ab584aa 0x62a1dbc4a1093e 0x75a55bc2db1332)) (q (w 0x2a7432482c304aa 0x6942174ab98c5e 0xd2c1a484df09c6 0x157c17f85d69577) (w 0x2afe14185c0957b 0xff41ef89a909ad 0x2b0e2b885589583 0x2b160158383009d))))))) (q (q (q (q (q (q (w 0x14cc2e24ac7842a 0x1cb6551872c9593 0x1372547c41f151d 0xffc551c189124e) (w 0x50c0c34acb812e 0xd3422183b4959b 0x1edc0c987da959f 0x2b4e256849895a3)) (q (w 0x1e1a535c07114d5 0x2b5639885d10e8a 0xe7433986f90e29 0x162c2b24ad7800a) (w 0x148c20385ae95b3 0x2b76227885695b7 0x61c56fc99905b5 0x2b8e2c2886695c3))) (q (q (w 0x2a2415d858903ad 0x2182572c62f153a 0x2b8e32e865715c6 0x1372573c3fd0b5d) (w 0x6643f04ae987f6 0x2bb64a8891895d7 0x2a9a577c7ad0ca9 0x12b45534af1897a)) (q (w 0x1e8c3d287ac95e7 0x18fc57ac6550f5b 0x181443384ad15ef 0x1c1c1a24af98bd2) (w 0x2bee3d086408e0f 0x1d5257ec951030d 0x14842848655133a 0x18ba57fc861133b)))) (q (q (q (w 0x11d40768b0192de 0x2c1630085e31607 0x2be62b784c115f1 0x16bc583c3f509bd) (w 0x14243a787ab0eea 0x1484126856d09d2 0x216452a88610b3e 0x1814238834f15f2)) (q (w 0x1d3e42e834b0ade 0x207c15182bf08d9 0x178c15fc47501da 0x207c58288650e9e) (w 0x1ec432a474f90ae 0x2172582c77d15f3 0x251c2844aff95fe 0x2c262dc862a928f))) (q (q (w 0x2c2e29083fd128d 0x1eb632a87ad0c89 0x2c36151800d0465 0xc1c587c67d0f69) (w 0xdac2384b118caa 0x1d3e24f874f1627 0xdac07683b10025 0x179c58ac47108ea)) (q (w 0x1d3e3a78561103e 0x1ed436fc6fb0dbd 0x11d258bc65505b6 0xfaa58cc471006a) (w 0x188a58dc3ef0062 0x2c643a74b1d85c2 0x2c7e01683f28e9f 0xc0a53cca7906ca))))) (q (q (q (q (w 0x3b41514b218626 0x179c304881f08ea 0x1d3e3a784f30bbe 0x2b92591c6df05bd) (w 0x18042ef85e309e6 0x207c3a78ae310ca 0x2b9658c8b128e9f 0x177c589c5e915ed)) (q (w 0x2192592c8670cb2 0xfac1a78a89133a 0x267642e88610cb2 0x2a24432890d1615) (w 0x218432c899d10aa 0x249c0c4499d90ba 0x544205819b09b6 0x24400980a70f7e))) (q (q (w 0x130440f83ef1636 0x176c4ce4b0b90a2 0x178a4cec4e90982 0x15bc592899d1626) (w 0x218432c83cf0796 0x219c25684c10b0e 0x26763a7834d0b16 0x2162592c06b0465)) (q (w 0xf3c4ce8b2789be 0x1e5a4cec74f069a 0xf3c26f4b29927a 0x1422596c34d1657) (w 0x127c42b4b2f94ce 0xd341e5899d1663 0xb04586499d8e9e 0x13cc2ef85e70ada)))) (q (q (q (w 0xd341e5858f133a 0x2c4a3a7c81f0e9e 0x21842b78a890cc2 0x13042c58867095a) (w 0x2c36222834c933b 0x2c2a4cec74f133a 0x12b41e7866108a6 0x2c4e3a7858b10ce)) (q (w 0x16bc3bdcb050ef5 0x2c4c42a83fd160b 0x148433084c10ade 0x21644ce885d10ca) (w 0x26763a78b0d10c2 0x2674589c5871619 0x66c3df499d8e9e 0x26741e58b0c9667))) (q (q (w 0x26763a78add0e9e 0x2674596c4451659 0x1484284499d8e9e 0x14541048632966b) (w 0x2c042f04b378a76 0x207c59b81d70c06 0x75a580c34d0b1e 0x119c301834d0b1e)) (q (w 0x17fc55c864c9673 0x1c0638083449573 0x26742798b371671 0x2c0259cc81f0e9e) (w 0x1d3c07a899d09e6 0x13cc59c85e1088a 0x135a580c74f133a 0x2cee1fe8b399262)))))) (q (q (q (q (q (w 0x12b4260898b10aa 0x63c09a4b3d90ce 0x144c39e846f09b6 0x74c3d1854d0f4a) (w 0x258430c82cd0c7e 0x1ddc31f47a38bd2 0xda40f847778b5e 0x2cfe2a685130a2a)) (q (w 0x2cfc0e9881f0545 0x21541fe87a30bc2 0x121c229898b0fc2 0xf3c43384ad167a) (w 0x207c1a683cb0b16 0x2674279874f0ade 0x1304580886510c2 0x14723d1c74f088a))) (q (q (w 0x2b724a0c5131282 0x1d3a3d1c74f0f46 0x1e8e3d18859165a 0x1e8a580c5330c55) (w 0x18aa3d1c74f1626 0x161c299834d08ce 0x2ae4433865910c2 0x26743d18ae310ca)) (q (w 0x1f823a7c74f103e 0x1e8e42782eb035a 0x1d3c2b283a315c9 0x2ae62ff8648933b) (w 0x2ae443384ad1671 0x130403583ef07ea 0x18fa589c3a30ad6 0x142428f85a51506)))) (q (q (q (w 0x135c1fa83eb069e 0x1e6439d87a10ea6 0x19543d487af0f56 0x1304430885d095a) (w 0x17fc4b882329507 0x207c5898a8310ce 0x27624b8c3a30ad6 0x13541f78a838122)) (q (w 0x46c5754b1387ea 0x2cca596c81f0026 0x2cb40068b0b0822 0x1eac39d8b1309b6) (w 0x130425686550f52 0x2a223d4c10d0746 0x11d43d488670bfe 0x1d3c1d18a7912e2))) (q (q (w 0x1ea64ce84e910c2 0x1eae10e838d0ad5 0x1ea61a687a915c9 0x215c4b8c3a7093d) (w 0x137a3d4c34d0f52 0x2164572899d82ba 0x54418347a98f52 0x219a589c8511617)) (q (w 0x126259ec6591572 0x2cf43d44b3f82a2 0x14223d4c8610e9e 0x1ebc3cc8753121a) (w 0xe8c2b284e90caa 0x1d4e260874f069a 0x216443285210cba 0x178c0ea86188f5f))))) (q (q (q (q (w 0x1bc00980f10466 0x15ac3d788570942 0x1d3c40f83a314f2 0xd123d7c637069a) (w 0x1ebc57247058e0a 0x1ebe3d4886110ba 0x2cc45a0c4c90ca9 0x14243aa877d0f62)) (q (w 0x15941f584e9069e 0x148432e83a3081a 0x177a3aac85d10c2 0x2d0e2f48b3189d2) (w 0x177c2f382c10c31 0x24f649e8626968b 0x1d3c3d7875515c9 0x1d563d48865069a))) (q (q (w 0x1974572875310b1 0x21843d488650a42 0x184119475390ba 0x15ac4f083d507de) (w 0x193c57283a3081a 0xd343a7881f0ea6 0x25c442b875510ce 0x90c2c04753869a)) (q (w 0x170c1238b248b03 0xe8c207856b07de 0x143c0fe85308eab 0x1d5457241fd8a12) (w 0x207c3a7834d0ea6 0x11d408d87e08ea7 0x107c53a4755890e 0xf7c4d484da8f53)))) (q (q (q (w 0x54442847af812e 0x293e5278344964b 0x1efa581c81f1605 0x2d260cd8b47850e) (w 0x178a5a5c7450e61 0x2c0e3a986011606 0x1592587cb0f0ca9 0x218258acb19162a)) (q (w 0x176c58a4b4d9652 0x214258ac74f103e 0x1bec3538b4f9232 0x12b40cd84db0e8e) (w 0x29d41fa841d0f7e 0x11c4086834f15fe 0x2172353c86508ea 0x1d3c35346fb969a))) (q (q (w 0x1d4c30288671606 0x2b9458a85e709d2 0x127c1d68ae48d4f 0x2bfa353c6a710ae) (w 0xf9452a856509d2 0x137c2388ae5069e 0x21943a786a710b2 0x132442b46a79606)) (q (w 0x137c1f2849f162b 0x11c457284c510b2 0x87458946a78d4e 0x51c4284b138516) (w 0x2d46082846c969b 0x1a9c2f182bf0ea5 0x159403983b4857f 0x2c3c18146a78ace)))))))) (q (q (q (q (q (q (q (w 0x2d4e3028648961f 0x219a5aac65710ce 0x2d662568b578c92 0x2d6e274838d0ac9) (w 0x136a5aec10d08ed 0x24be2568b41125e 0x2c0c4328b55057d 0x125a15fc74f0ea6)) (q (w 0x17023a9c6551552 0x2c640094aa98a3e 0xed42508b0381e2 0x15345454b4180e6) (w 0x2d041b3823303a2 0x177c1a586011282 0x8ca545c0730bce 0x3c41514b418492))) (q (q (w 0x1cc40f83b50942 0x207c1a58a8b14aa 0x2a2e2ef85e70582 0xd345aac3c909bd) (w 0x269c27985651516 0x2a6a545c74f057e 0xed42f3881f1606 0x2b4a581c34b00e6)) (q (w 0x1bb43a2873102a2 0x1cc62608b1310a2 0x2c0c3a2c36308e1 0x1d3c2798565134e) (w 0x1cc44334b03857e 0xd341d388570c9e 0xe3454588591606 0x179c2b280731682)))) (q (q (q (w 0x1d3c15f89a709e6 0x14cc2df42bf903e 0x207e4bd86548e63 0xf824bdc0970311) (w 0x1df423c871b069e 0x19544ec87b1021a 0x26d40c4471b812e 0x197443247b1812e)) (q (w 0x25c3df49b5967a 0x273607389cc9517 0xa9a27ac1c109e9 0x6ec0f842a7837e) (w 0x7ce0dd81f283e3 0x8ca27cc1c109f1 0x6f411a4233837a 0xaa60df82a8846b))) (q (q (w 0xa8a152c1bf0549 0x6f411b42a3837e 0x25be0df896e846f 0x1e5a116c1b50459) (w 0x13f429647978cba 0x17ee28085fa8a5b 0xe7a1abc33b06ad 0xcf41ce439f867a)) (q (w 0xe6e19e839a873b 0x14ba117c1b5045d 0x13f4298452f89fa 0x17f628085fc8a63) (w 0xa7a2fcc5010bf1 0x6dc14e429f836e 0x7a60d981e8853b 0x15fa2c1c4ff0b05))))) (q (q (q (q (w 0xcfc21f457f89fe 0xcfe19f8440887f 0x7b2115c1b50455 0x6cc0f541ed8366) (w 0xd5619d835483d7 0x13b2220c1b909dd 0x6e427844ed8372 0x13c6262896c89df)) (q (w 0x1bba4b6c11b13a5 0x132448c46ef8cbe 0x274e2608ad29233 0x1b3a549c6611525) (w 0x198456046cf836e 0x2b4e19e8ad69583 0x89a4eec1c113b9 0xcf45574227836a))) (q (q (w 0x2b2e2658aca955f 0x1ec256bc4c115e5 0x131449747b18996 0x19c63388004925f) (w 0x12339c6730009 0x19ac00246678cce 0x1633680048cd7 0x17a012c6810049)) (q (w 0x1a1402f466d8d0e 0x38634880e080bf 0x722340c6a90391 0x1ab40e446858d56) (w 0x1a4635781c88d0f 0xae20e4c6b10391 0x1bfc1a242b98daa 0xd1638183448d53)))) (q (q (q (w 0x1a6a32ac7b50ca9 0x1e9402f469b8f4a 0x1a563cc869480bf 0x382012c7990049) (w 0x1e6415c40e18f32 0x1a363be868c8573 0x1d22336c77d0cd9 0x1e7438446ab8f3a)) (q (w 0x1abe3cf86b88d5b 0x1a12333c79f0ccd 0x1e7c35446858f3e 0x19ae3c8866a8d53) (w 0x1c02343c7910d0d 0x1dcc00246b18f22 0x1a463b98690800b 0x1c321a2c7730689))) (q (q (w 0x1ce433846b98e72 0x1b5639c87048ce3 0x1afa344c6f90d11 0x1be433946bf8df2) (w 0x6ee0dd80128ce7 0x4a0e7c1cf0025 0x6c400941c18382 0x6f60de80128363)) (q (w 0x4a0dfc1bf0025 0x20a400941cd839a 0x1bfe41b80128df3 0x4a380c8390025) (w 0x21040094703908a 0x1c263ff80128e0b 0x4a386c8490025 0x1ef40094739907a)))))) (q (q (q (q (q (w 0x2e00581d68027 0x75a007c00f03ad 0xd0422040118022 0x11061a084ec83af) (w 0x75a276c34109dd 0x13ec22041d789f6 0x13b627d84ec8883 0x2b02277c3cf1491)) (q (w 0x1bc4ee47498986 0x1df60cd8aca8ee7 0x24ba3c8c65b15ad 0x2c3415f47998cb6) (w 0x1e7e38d87be8f3b 0x138c1fa8421031e 0x103442a47a589be 0x1ed63ce87a509be))) (q (q (w 0x1ef61f7806b138d 0x1ed23ffc34f07d5 0xcd427347b58992 0x26d4430841f0b86) (w 0x215c3ce874f0f6a 0x18ba3dac2bf089e 0x15c45ab482992de 0x217c29085af0ade)) (q (w 0x152c2e248378f6a 0x20e62ce825303a2 0x11d241ec1471641 0x13d42ef484181da) (w 0x132449548458f6a 0x14842b885af0eea 0xfd45728a5510c2 0x219c43284df0cae)))) (q (q (q (w 0x217442286050c02 0x1ed442f8857069a 0x2126197864c908b 0x2112497c65710ce) (w 0x6fa422c34d088a 0x127c1db83af1632 0x112454d85e701e2 0x1ed427a834d108a)) (q (w 0x3c00581be908b 0x107c41b886093bb 0x2be44ed84df07ea 0x217442b88450992) (w 0x29260a38800906f 0x137a41bc83710c9 0x2b065448a9b883e 0x192241bc837108a))) (q (q (w 0x219c4308acb8b22 0x219256bc6570cba 0x211441b8ad71582 0x2b062c88a74906f) (w 0x1efc42a84c70e35 0x137c1fa8421081a 0x2114271818f10ae 0x2bce3bd85b495af)) (q (w 0x219c43085910f51 0x211443286570cba 0x2c0e08684748f53 0x219c32c8a9b10c1) (w 0x1ea642287a90bfe 0x2b5a54dc6710da5 0x271a3d4c8370f52 0x2d5424f4837874a))))) (q (q (q (q (w 0x1ea642287a9089e 0xf3c20f89b510c1 0x2b5e36f82da908b 0x2c362f084670bcd) (w 0x1804433865710c9 0x26cc0c44b138c0a 0x25c0a283e31643 0x6bc0d387bf1002)) (q (w 0x1b41dc4b3d831e 0x16725a0c3f107d6 0x2d7e2df85c504a6 0x2184561876515f1) (w 0x207c1ee4b6190be 0x215c1ca8471069e 0x137c1fa8855076e 0x1ea43a287b510be))) (q (q (w 0x2d8e12a859a903f 0x2d9e3248b658c9a 0x207e1a68445103d 0x131c22283b710ad) (w 0x11143a24b6990aa 0x1ed440f8b6916d7 0x250240fc34d0f52 0x18045804b69869e)) (q (w 0x2dbe1b389c696db 0xfd42158a8b07bd 0x2cc621b8b309517 0x15625b8c1a71001) (w 0x19cc3924b7389d2 0x4400589c696eb 0x10dc2f14b77801e 0x2c8659083de96f3)))) (q (q (q (w 0x138c0c78b25012e 0x103442a83950f7e 0x1ed442f83f50842 0x10045904b7b903e) (w 0xcbc3274b21812e 0x2dee5bd84de96fb 0x217c43085710f59 0x2c860cb8b208f5b)) (q (w 0x250a5bfc57110c1 0x15c45794b818792 0x2dec5c0885695e7 0xda44e34b7b903e) (w 0x137a5c1c47b1703 0x10dc2504b7b96f6 0x2e1e1e4849e970b 0x113c24f83a11379))) (q (q (w 0x207e40f8b7b162a 0x24be589892f09c5 0x21845b385991369 0x207c1a68b130f6a) (w 0x2db449788648b33 0x1ea440f834d0b32 0x166442284de8b33 0x64c3d847a9903e)) (q (w 0x207e21e8aae8f6b 0x211626384970932 0x190a497c34f07b9 0x15bc31f49b595ea) (w 0xbc417a8b769627 0x2e26175862296f7 0x190c41e85cd092d 0x2bbc3d089831356))))))) (q (q (q (q (q (q (w 0x2e2e0a383131256 0x1dda2e6c5cd0c85 0x15bc52d4b8d8ade 0x2e3e2b7856494b7) (w 0x2e4626f81af085d 0x2144089829715c1 0x6b43f0884f0f46 0x2dc42718b4d031e)) (q (w 0x1ea4431886509c6 0x15b4126859e8f47 0xf9427b8ae18aca 0x11e25a6c4710e8a) (w 0x90449a4b71821a 0x19044b185290a56 0x1dd43d085af0b6a 0x2e562f485d09727))) (q (q (w 0x6225cbc6d50eb9 0x1b44e34b9992a2 0x2c6407589c69737 0x12840388b9d88ea) (w 0x2e862218b9f893e 0xa5c4274ba3869a 0x271a5d3c851174b 0x2ea624e8a6b1636)) (q (w 0x1e8e3d18ba310ad 0x2eae3d9871d1515 0x1efc54589b312f5 0x2e8458a4a8b8856) (w 0x5d23d1c34d0f46 0x2ebe4008bad8646 0x2ec62be857b1269 0x21425d9c5710b5d)))) (q (q (q (w 0x2e2e40084b31716 0xd343d488631576 0x138c0c7871a9577 0x10ac3df83f510aa) (w 0x1c6e26f88571576 0x163455dc2c316ed 0x2a7431786490c9a 0x219a5dbc60b176b)) (q (w 0xd343d18bb70e36 0x138c5d58b908e37 0x217c26f8855072a 0x2e2a38dc8570e36) (w 0x218c4338b8b834e 0x2e2c4314b91976e 0x2e2e3d484e310ae 0x219c5d5c60b16cd))) (q (q (w 0x138c3d48b911716 0x1e8c38d8a5510ae 0x4f4251471b869a 0x2e8438d47a3871a) (w 0xe3424f471b869a 0x2b861d68ae09717 0x20f25c8c43708e9 0x44c14b8187130a)) (q (w 0x2e8c58a483d828a 0x12cc24b471b8e36 0x17ac5ab4bb9828a 0xb2c3274b578bd2) (w 0x2ef616586149777 0x42256acad50929 0x2efe0bd817701ca 0x16fa5e0c03108f5))))) (q (q (q (q (w 0x247c5e1c6210a3e 0x193a397c4950e5e 0x2d8a5dec649177a 0x18145ac864d0e9e) (w 0xff44318b39069a 0x1c2c1ab4b3990c2 0x14a400e86a916c7 0x1c74310890907be)) (q (w 0xff44c687b3123e 0x2184429885b0952 0x219437d85030776 0xcfa5e2c857072a) (w 0x1c3c39283570686 0x7402980dd0ce6 0x1cac48484950932 0x135c3a4873b0e2e))) (q (q (w 0x20744298395178a 0x215c59c886107fa 0x1d2643286fb0a06 0x15944a083ab1701) (w 0x1d3c15f84f308a6 0x219437d874910be 0x215442b8b3910c6 0x2ce619188008e93)) (q (w 0x1ca426b84af0c9a 0x2e0643083fd0f66 0xd3c5e2c43708e1 0x2f264848bc7892a) (w 0x21543a485e91701 0x8cc2b3474990ae 0x193c40085d9064e 0x1cba5c0c4af16b2)))) (q (q (q (w 0x160a397c38d0792 0x2f2e2af8559047e 0x16445e6c3230c9d 0x2f462578801179f) (w 0x2d642ef856f16e5 0x2f441a68605088a 0x13a430285de96e7 0x15bc2c88559069a)) (q (w 0x135c21b83f50b7e 0x188428f8b73092a 0x247c4d58a430e52 0xe544c68aef0f66) (w 0x2f4e191864c96e7 0x20045e8834d0c0a 0xc745bb4bd5895e 0x1cac5e383dc97af))) (q (q (w 0x1c5e26b873b0e2e 0x170c29b824f16ed 0x192c38b83f50b7e 0x2f1e527833e8e2f) (w 0x135c06e83fb07ee 0x2d2c39484950932 0x2f662b785590ece 0x15925b9cb7310c5)) (q (w 0x2d645c085d90756 0x2e062ec8a2c96b3 0x2d645c0872f0ac9 0xafc21b8445069a) (w 0x21945b9885f0e9e 0xaf438b472f90c6 0x13d41ca8bd90c96 0x177c2f1885f09d2)))))) (q (q (q (q (q (w 0xd3422c8445057e 0x1cbc2f48bd51596 0x2154429885b0e92 0x1c5e431886710ae) (w 0xd5a397c3951555 0xf7c4848749803a 0x8ec1824aab87fa 0x19340e488510612)) (q (w 0x207442d85e90bde 0x2b2c24685d09597 0x2aac1ca84910882 0x1aa436a870b0e96) (w 0x16d4290852b0a52 0x12ac429885b0b5e 0x195433e83fd0952 0x1ecc38e898d13d6))) (q (q (w 0x2f32565c92b0eea 0x21945658b598ade 0x1bf25b9c4af1002 0xf8c1fd80550142) (w 0x147c289834f07ba 0x126c21e85cb0c42 0x1574275885d164a 0x214c42d856f0ab2)) (q (w 0x153c27c8395103a 0x2f344004bd98b92 0x217a5eec4af17b7 0x1c745ee858517b2) (w 0x1ecc48f89ab1486 0x12ac432898d15de 0x21645b988610952 0x80c2964b7390aa)))) (q (q (q (w 0x2f6649686210a5b 0x263448f84eb0b96 0x1ac43ad876d1796 0xe5439784390d52) (w 0x170a5efcaef1486 0x217c5f0c585050e 0xfdc1ff87bf17be 0x1ca426b83f507f6)) (q (w 0x219c429885b0f66 0x2dcc4328b3b10c2 0x2dce433885510b2 0x217c1ca84eb0ab1) (w 0x1c5a5f1c56f0b0a 0x1c5e42b885916e6 0xf7c1ee84eb0e91 0x161442f83950ab2))) (q (q (w 0x2f742b78acb10c2 0x2bbc3d98a430e3a 0x133c354870b10ca 0x120c429885b0956) (w 0x1c3a5b9c86508fa 0x1645eec01d0ce6 0x24241ef8aab087a 0xe54397855d0932)) (q (w 0x1c745778a431356 0x2f725f2c3fd0f66 0xf7c555843d00a6 0xff424a84991212) (w 0xf84010818c97bb 0x10f42498aaf0142 0x1b543a584410ba2 0x14845f28bdd071e))))) (q (q (q (q (w 0x214c42d85af0c3a 0x252c23e8483103a 0x26ac4c689eb0caa 0x1dd43d9871d15de) (w 0x2f6a5f2c3fd1256 0x2f9e2b78bdb832a 0x1ca41fe84db17ca 0x2c9424c4be98f66)) (q (w 0x161442f839517d7 0xffc5a385c297db 0x2fbe26d8b4787ea 0x2fa44308bed17b6) (w 0x1ca457789ab10aa 0x215c42a8b730f66 0x5fc26d4b7390ca 0x1c74394849907be))) (q (q (w 0xe5457787b31356 0xff43a7885f17d3 0x1ca45ed84da97db 0xe3424a4bf18f66) (w 0x13cc21b8bf38aca 0x2fb45f84bf5857e 0x2faa5fbc85707fa 0x13a42ac87671696)) (q (w 0xe5430284450bbe 0x1d3c2c8885f069a 0x13545f74beb8ade 0x2fac3d98bf10e52) (w 0x21545fb886110aa 0x219c5b9886310ae 0x242428285ae97d7 0x1c743ba85591556)))) (q (q (q (w 0x2bbc3d9892b1486 0x15bc3a7885f072a 0x21845e68aab8906 0x12bc40084cf10c6) (w 0x216c25586a90e16 0x2fde241847d10a6 0x2d46302844516a1 0xd325fcc2190271)) (q (w 0x20045fb8b5117a2 0x2dcc4318beb095e 0x216438b84870fc2 0x219c42b885510ca) (w 0x2dce21b847a8e2f 0x135a5e8c6750ee1 0x2fae3d98729168e 0x2dda5fbcbf514e9))) (q (q (w 0x2ff61428bfb84fe 0x1d2255ecabd0935 0x1aa41ef83dd0e16 0x2f7a5ffc483099e) (w 0x2f7e26b83fb07ee 0x2bda600c9a30c7d 0x1d3c4318c038bd6 0x7fc3114c058ade)) (q (w 0x1102603c52b0b6e 0xacc2e986230a42 0x1d2c60381c9055e 0x190c2be857b0daa) (w 0x276c241847d0c7e 0x2cec4f5891f1346 0x17ac4c68aef15f2 0xb9416d4c0987fa))))))))) (q (q (q (q (q (q (q (q (w 0x2abc0e480d501b6 0x15f41a981f703d2 0x16bc2db8aff0a16 0x1ad43a5852109da) (w 0x125c35486d510ba 0x120c23e838f17ea 0x1b7c53389ab13b6 0x2bbc57c8b3b155a)) (q (w 0x30141fe8655131a 0x302443182bf086e 0x214c40e84ad10c2 0x356432885f10b6) (w 0x17ac60485710c7d 0x2abe57789a3095a 0x122c26683d70e2d 0x214c40e8865155e))) (q (q (w 0x2f142e84c0b90b6 0x187442e844106be 0x241c12185b70a42 0x1ac436a876d0e96) (w 0x241e1b6885310b6 0xff4483838f1791 0x1c745f4886508fa 0x2abc4c689eb1696)) (q (w 0x302c42d8853103a 0x2cec5f283fd0f66 0xe3e4328af913b6 0x17245de856f1595) (w 0x219c1c78c0b0692 0x214c40e8865155e 0x7dc0e4438f90b6 0x11c40778456920f)))) (q (q (q (w 0x2b2e1af8aaf88f2 0xd1c1a486a709ee 0x133443387170b0a 0xce428f8b1c97cb) (w 0x15bc1848b490b82 0x2f942f5863f0c86 0x268c4c6891f0b92 0x2fba58ec86515de)) (q (w 0x9142bf4be58b0a 0x17ac2bfc63f0c86 0x1ac43b68be510ce 0x216c58e84db07ee) (w 0x268c43083d710a6 0x219423e848315de 0x644224b1d90be 0x20040a28afd0312))) (q (q (w 0x136c1ff87bf033a 0x2f9640e885b031e 0x302e1af85350a25 0x53c1f180a10ce5) (w 0x20744298471069e 0x2d2c1ca84990e3a 0x1cbc21e84370f66 0x2c745f483f70e0e)) (q (w 0x11f424387e117ca 0x122c429885b0906 0x1ca45a5867b071e 0x2faa58ec8650f66) (w 0x28525f2c8670b0a 0x188431f8beb8a3e 0x263448f8be50bd6 0x135c1fa8aef1346))))) (q (q (q (q (w 0x7225f2c7b30e52 0x190c15982030aee 0x2a9436a86210c7e 0x1cbc5ef84390bd6) (w 0xfec1fb8be510be 0x247c4d18b1d09ae 0x1ecc4c68aef0e52 0x219440e885310b6)) (q (w 0x2b2a2bbc38f10c2 0xcc0f84acb8692 0x21746058716963b 0xf5c2c28be309f2) (w 0x219c2e4848b099a 0x1c5c1a48bbc97bf 0x2f7c43384cd07ae 0x2bbc52185c90916))) (q (q (w 0xe3c4308577095a 0x15de1af8512871f 0x148442e8bdf89e6 0x276c42f85af0a3e) (w 0x2f8e1fe8af917d2 0x125a5f2c56f17da 0x303621b8bed964a 0x13cc57f834f08e2)) (q (w 0x217c57789ab09d2 0x1a9c43083fd17d2 0x2fa442f8717068e 0xff424584cd07ae) (w 0xe3c431886117ca 0xd7c23c4be590ca 0x17dc1728622981f 0x16dc0fb81e90392)))) (q (q (q (w 0x2bfc29083530a16 0x299c40e885b10ba 0x2be44ed898d123e 0x13cc35341e990c2) (w 0x1ad43a584ed03d2 0x15f42bd86a90daa 0x3541a38be30ade 0x214c42d8be910be)) (q (w 0x11f4241848b07ae 0xff4432838f10c6 0x1a9a06acbe510c2 0xe5442f41e9868e) (w 0x52c391833e97c7 0x26ac1fb8499068a 0xe543978aef17d2 0x302a5f2c85310b6))) (q (q (w 0xbbc5bb4be989e6 0x63c5a4833905e6 0x304e06e833e9823 0x14241ec8aad13a6) (w 0x1b54391874b09da 0x304426d83f7068a 0x18fc322861d0612 0x299c4d589a30e52)) (q (w 0x216c4c68aef0f66 0x219c2c4856f10a6 0x1d3c5f4885d0b0a 0x121c3f08be510be) (w 0x3046431848308fa 0x11141a684231665 0x170260ac2bf17ee 0x2d2460bc5c3070a)))))) (q (q (q (q (q (w 0x26ac3948bef182a 0x217c4318aef0f66 0x3044241847d17ca 0x356432838f01aa) (w 0x11d25f2cbe90e9d 0x304c24a4bef888a 0x1d241ee4c1193a6 0xda44aa474987be)) (q (w 0x13cc0f48bf49827 0x35459d41e98916 0x306614385c4982b 0xf642848c1b8a3e) (w 0x1c8c3a58c1109da 0xffc1a286d50f7e 0x135c2fa83f507ee 0x26ac4d187290c7e))) (q (q (w 0x263457787b314ce 0x1d3c433885d06da 0x216c2a7858517ca 0x17d62b7886310a6) (w 0xd3431f859110cd 0x30462b7845908be 0x2174282817f07c5 0x117c60886211816)) (q (w 0x13a41fd83f7178e 0x12642ac84d701ba 0x290c4d1871d0e52 0x1ecc553891f1356) (w 0xe54397898d15de 0x216c2b785f510be 0xfd45fb45f590a6 0x1ecc4d5872909ae)))) (q (q (q (w 0x219406a85f515de 0x3054430838f10c6 0x1efc1438c1697ef 0x1ecc39484d707fe) (w 0x305443085f517ee 0x2fde432838f01aa 0xfdc5e3845f1785 0x135c06e83f507f6)) (q (w 0x247c4d587290932 0x1cbc4c68aef0f66 0x17d45fb885f072a 0xe3c432885310b6) (w 0x35660a886101aa 0x217a2fac4f31689 0x2ffc1af83951246 0x16bc28f852110ba))) (q (q (w 0x1ecc57c871d13b6 0x1aa438584cf1556 0x12ac429885b0906 0x2bf2555c56f0952) (w 0x126a247c48f01b2 0x154339848f0296 0x2ffc1ee83df06a6 0x26ac521871d0aba)) (q (w 0x217c1ca8aef0f66 0x15bc55588610b0a 0x13442568867103a 0x216c2418707099e) (w 0x123e25484ab10a6 0x2f32555c4f30ac9 0x219c2578801091e 0x21941c78863095a))))) (q (q (q (q (w 0x2f7c3a7448f81aa 0x1c2c3a4839510be 0x16bc28f85290d52 0x2174429885b0ade) (w 0xd1c5b48908968b 0x13cc2b286a7071a 0x2d143a48be307ae 0xff4245886510ba)) (q (w 0x216c354870b10c2 0xad42fd4b4590a6 0x14843cb8b698c4e 0xdb41a2878b168a) (w 0x247c38e89db0e2e 0x21844c687b315f2 0x21941eb885310b6 0x12a4255848b099a))) (q (q (w 0xe3c43180d5095a 0x11142ef4717891e 0x13a46058bd4968b 0x2f9442f83950ab2) (w 0x2f3425688670ade 0x12bc4008aef1486 0xe3c43184ad10ce 0x2d125e1c0d50e2e)) (q (w 0x2da43104b458c0a 0x2f562f48bd296d3 0xce25efc867125a 0x68c1438be38646) (w 0xffc3df8bdf05c2 0x1e2c5b4850507ba 0x2d141a6836d068a 0x217c27a83950ab2)))) (q (q (q (w 0x216c2b785850b22 0x12a4255886310a6 0x12b443384af1002 0x2bbc521898d123e) (w 0x2f3442e87b30e3a 0x200443287171786 0x3542568867095e 0xf7206ac48f071e)) (q (w 0x10b21a2c3c3077e 0xd2c2df85c117fa 0x188428f8bbd0692 0x193c32485e90596) (w 0x64339438f90ca 0x123e1f083dd00ae 0x1d6c4c6891f17b1 0x112415f47178d52))) (q (q (w 0x14b4312475b869a 0x2d2426e452d8c42 0x18962df85c107ea 0x15f42da82410c81) (w 0x11042e982ad0392 0x188429486d50e96 0x27ac2f58aa5180e 0x2bbc4d1898d123e)) (q (w 0xc525e1caf913b6 0x19045c982b30482 0x2dda18ac5eb154a 0x1cd425f4b93864a) (w 0x10dc2ef47358d62 0x174406f843e97b3 0x2fa415f4bdf8ba6 0xecc5ce4be5889e))))))) (q (q (q (q (q (q (w 0x15925f4c49f0942 0x146a5fbc587074e 0x5544e3836908e6 0x11ce24f84a10766) (w 0x2ff62c28ba11779 0x1894239858713f5 0x11440ab89c688e7 0x3a312c49f0946)) (q (w 0xda43124c118636 0xe3423984f90a26 0xfec28f837307ba 0x17ac38b862106da) (w 0x247c429885b0b92 0x1ecc394871d131a 0x2e72239c5030b42 0x305624f84a10752))) (q (q (w 0x218c2278be5076e 0x215c43283d708e6 0x200425a84b901aa 0x30643df4473897a) (w 0xe7a60cc3f507fe 0x30761f083dd00ae 0x30645ef850509d6 0x1ac435287130e42)) (q (w 0x17ac310851f0a4e 0x247c4f5885310b6 0x12e43d9871d131a 0x113c5cf4c19896a) (w 0x1c5c60c8860973f 0x214c42d83fb07fa 0x1c5e2f584b50972 0x21942398c1910b9)))) (q (q (q (w 0x35442b8b9f10c6 0x1bcc18a85b488e7 0x14a45e186b10ae2 0x1c5c23988610f2e) (w 0x2e7c43185eb0c42 0x216c25e84b9096a 0x215c432881d10a6 0x263448f892b01aa)) (q (w 0x2be44ed8aef1346 0x13741ed8188862b 0x128c39a813d032a 0x15642f6838d0722) (w 0x302c42e84eb0ba2 0x10dc221834d06da 0x164442f84f9076e 0x216c1c7856f0b0a))) (q (q (w 0x133443283d710a6 0x247c4f586551296 0x1ca45778a43131a 0x215c18a88670f66) (w 0x2f8a239c5c901aa 0xf1c379c5b504d6 0x14a40ca88010e6a 0x216c496862105c2)) (q (w 0x276c4c6891f10a6 0x13740c7886715f2 0x2ce238bc7b30e52 0x17a439ac64d032a) (w 0xff426e88670e2e 0x1bca38bc7b30e52 0x2ef440082e10ade 0x1c5c22c84b7140e))))) (q (q (q (q (w 0x21841fe84dd031e 0x247c43285c908e6 0x276c3d98729131a 0x35418a886715f2) (w 0x215c5cf8862862b 0x2cb408e8aea88e7 0x35418a84728de7 0x271c1af8954862b)) (q (w 0x11ce1d383b3069a 0x2ffc1c68c130c49 0x11f4429885b10ba 0x271a38bc4870fc2) (w 0x2fa44aa8a0788a2 0x4743124aeb8766 0x30741a7847915d6 0x133c38b84eb10be))) (q (q (w 0x214c42d86b10e26 0x121c3f0848308fa 0x12f440084b910ae 0x1ecc4f5871d17be) (w 0x17ac3528721131a 0x120c429885b0972 0x302c1a6471788fa 0x2ff45de84f90b22)) (q (w 0x30740008356965b 0x2ffc3858713073e 0x11f424186a90d62 0x25543124001899e) (w 0x12ec1a28801069e 0x2fa422884730002 0x1f84429885b0a9e 0x215c42e8ba1090e)))) (q (q (q (w 0xd1608681868003 0xa6c2eb85571621 0xd3c4288afd091e 0x10dc09e834508f2) (w 0x2ffc1c6849f0946 0x2074429885b0e0e 0x133c268847d0906 0x26344f586551296)) (q (w 0x8aa247c7b30e3a 0x175435781c90522 0x1c2c35c80550476 0x157421b861d0a56) (w 0x16bc2da83df0e92 0xeec1e383bf076e 0x2184000885f091e 0x216c42e8ba1165a))) (q (q (w 0x133c24183d7103a 0x2bbc521898d13d6 0x2be44ed87b30e3a 0x219418a871710ce) (w 0x606a88570b92 0x16bc2db83c70b01 0x8ca2abc521091f 0x15942b382490766)) (q (w 0x155c43085850c9e 0x2194429885b0a9e 0x160628184f710ce 0x1424357c34f08f1) (w 0x174409e861d068a 0xedc1c684370946 0x2ef42b785910ab2 0x13ac2e488651742)))))) (q (q (q (q (q (w 0xefc2ac46b990be 0x1ae442b4b39878e 0x27ac53386551296 0x1ae65778a43131a) (w 0x16bc2db8573120d 0x187428586b910c2 0x1a943908bdf0bde 0x217c2758b390daa)) (q (w 0x290c4ed80010b02 0x2bbc57c8a6713d6 0x172438b8867131a 0xf5c40e885310b6) (w 0x11f424180d510ae 0x219418a84cf09a2 0x35442b8b9f10c6 0xc5614383388003))) (q (q (w 0x24b432182e10612 0x16060c78aef1346 0x263448f8c1b0c41 0x3c43798b828d73) (w 0xedc24f84a10752 0x241e2278be50e2f 0x178c4838be909e9 0x17ac431844f0bbe)) (q (w 0x160655385810bd2 0xeda483cba11659 0x20021c7c38f0b22 0x2e9c2eb4b2d832a) (w 0x1724266838f086e 0x21745f0885f09d6 0x247c4f585c9120e 0xd7c238438f931a)))) (q (q (q (w 0x178c38b84f49673 0x1ae42f48be10bbe 0x219c1c78863089e 0xfd41ff87bf0b02) (w 0x1ecc553872909ae 0x21941eb8b3b10c2 0xe3e06a88570002 0x28722c0cb39057d)) (q (w 0x20044288313052e 0x213c253813d02ae 0x1d5458c89c70766 0x19fc5ef46b98bd6) (w 0x1dbc39084410afe 0x15fe36a86a50e96 0xe2c26d84291665 0x7c43c3804b0e52))) (q (q (w 0x13a44aa851b0ba2 0xd34605835f0a6a 0x110c2bf83bb07ee 0x216c2a786b9086e) (w 0x215c23e848310a6 0x17ac2d084870fc2 0x2d1c3a4457f8a06 0x1c2c3908bdf0aa2)) (q (w 0x15bc2ba86a90d4a 0x27ac4d1871d0c7e 0x217c4c68aef0f66 0x214c42d85030afe) (w 0x218c2f5847d0906 0x271c1b08aea8aff 0x1f8435c8451159e 0x15941d983a7090e))))) (q (q (q (q (w 0x17ac31f856f07ae 0x1ae65278bde8cff 0x19fc42f84eb0aea 0x2bbc4f589a30c7e) (w 0x15fc42e84f7131a 0x214c42d88630bd6 0x2e7c23e848310ae 0xe3c06a88570002)) (q (w 0x81c0f8457f90ca 0x2f7c06f8b748cff 0x18740f385d10ba6 0x213c284850f00a2) (w 0x11c458c834f138e 0x11f440e88530eaa 0xe442bc85588e2f 0x19cc33187070d02))) (q (q (w 0x271c14c81df00a2 0xd4c23c811d109e 0x17bc284850b069e 0x11442e885d70c3a) (w 0x214c42d8717086e 0x215c23e8483103a 0x217427584870fc2 0x27ac521890703bf)) (q (w 0x217c4c68aef14ce 0x21941c7886317fa 0x15fc43380d510ae 0x15e606a8857173e) (w 0x16bc1a6851f0aed 0x15fe2b2856f0b16 0x18742d7856f1779 0x11cc2bf84e90ba2)))) (q (q (q (w 0x2fa421b84510886 0x218c43284870fc2 0x242437986ae88e7 0x15bc2b2838d0766) (w 0x217427b85210b5e 0x153c604886708e6 0x215c40e885310b6 0x27ac432838f01aa)) (q (w 0x2be44ed871d131a 0x43d9872909b6 0x218c2bc886107fa 0xd3c5c5890888e7) (w 0x1894596474988e2 0xd3c1b48909071a 0x2c5c30f85d48f0f 0x11e40868ba7109e))) (q (q (w 0x215c3a484370f0e 0x26344f5838f01aa 0x1ecc39484db0e3a 0x15e4430886307fa) (w 0x217c0ef88650002 0xe3c06a886308e6 0x26344f58a6710ca 0x298a0efcaef1486)) (q (w 0x6541c6880102ae 0x11c4379834f1212 0x136c0ef844f08ea 0xff43d9871d0e52) (w 0x215c000857910c2 0xecc251400181aa 0x63c0ca8bae81ab 0xe0428a41df89ba)))))))) (q (q (q (q (q (q (q (w 0xd2430c438f8a3a 0x15e61b4847888e7 0x271a3c3c97d030d 0x1764353490792aa) (w 0x47408d89c692fb 0x178c09e8994943b 0x1aac0eb4b2d8942 0x2d1e2bd85ae9673)) (q (w 0x13a42e843f987f2 0x109420f871a96eb 0xdfc5574b8389be 0x4345c84b8b8692) (w 0x2f0e21b85d4975f 0x2f860008b8310b1 0xf7a5f1c38d0945 0x63c04b897b0f46))) (q (q (w 0x19ec000885909c6 0x218420087b30e3a 0x51442b47a397c2 0x20043df897b0f46) (w 0x138c0c781a7035e 0x1ecc33d800110b2 0x2bbc4d58bec8003 0x2f865958bbc8f47)) (q (w 0x4e409d80e30215 0x1e7e213879e97cb 0x18b25f4cbaf092d 0x24c426d4bfd8bd2) (w 0x3026107863297ff 0x1704306824f16ee 0x161451685330c9e 0x2ddc29f8abe9827)))) (q (q (q (w 0x18341d38249069a 0x193c2b285670c16 0x14ba60cc585145a 0x12d425c8c1b972e) (w 0x136c26e820106f2 0x276c39485af0b6a 0x7c260ecaf90f66 0xe3451a4037806e)) (q (w 0x28d625084a3086e 0xde28a80370a25 0xbdc3f04c1f966e 0x2c042338a7a9843) (w 0x2fec2164c238a66 0x30962e085bf041e 0xd2c307849f0ac2 0x29ec3198c230692))) (q (q (w 0xf5c2998c1f1602 0xe9c5d14c238002 0x14e42d7856f0aca 0x309e1fe8c1f0a3e) (w 0x18bc26d81991841 0x10dc2e885e90c76 0x147c28885af08e2 0x276c4c689eb0002)) (q (w 0xff43d9872915f2 0x2e8453d4c2189d2 0x218c0008c271842 0x218457c89db10ce) (w 0x1592610c8591846 0x14fc1a64c238b0e 0x2e84614ca7b184f 0x198a615c4f717ee))))) (q (q (q (q (w 0x213c35285d50532 0x137426d847f0c76 0x11e43f084370de6 0xd4404e8aeb08e2) (w 0x24241ef834f06a6 0x15bc2b2838d0766 0x29ec28f85af07f2 0x2074429885b1742)) (q (w 0x21841fe886710c6 0x308442e84f71856 0x27ac3a189db0e52 0x44c68af90f66) (w 0x8ca1fcc85710b2 0x15b42c78c2180de 0x14e42bb458f8aca 0x271c1af8a728aef))) (q (q (w 0x29ce1d383b3069a 0x30ae1a4853f14f5 0xc12616c5870b7d 0x83c5bb4c2f8286) (w 0x14e4019851a9863 0x29cc1a6857906d2 0x278455d4a73874e 0x17a4326862f153a)) (q (w 0x29cc2bf84e90ba2 0x2edc4318749086e 0x15fe609886107fa 0x29ce2c689e10c9d) (w 0x27ac3a189db0afd 0x15fe000898d15f2 0x2aee327858b0699 0x147c2828b950c55)))) (q (q (q (w 0x137426d847f091e 0x11e43f084370de6 0xd3c1a88aeb08e2 0x216c1c683b307ba) (w 0x123e1fe854f10a6 0x128c5398c210ad9 0x27ac31b848f0a0b 0x2be44ed8743131a)) (q (w 0x306443087b30e52 0x18ca247c00110ae 0x13dc2474a7385ee 0x2164431857f10ba) (w 0x2dda1fcc3f910ae 0x123e60b820f04fa 0x29ca2bfc533183d 0x16bc3f08aeb8a3e))) (q (q (w 0x24ac60e87750332 0x140c30d885310b6 0x281e5038470972b 0x2e5260cc2011835) (w 0x219c2bf886107fa 0x5542504c1b8002 0xea44e38451183b 0x15c460d4c338c4a)) (q (w 0x4433857f10c2 0x30d661988009837 0x306e42f84f91835 0xd2c61bc467076d) (w 0x198a61cca7b0c56 0x276457e80db013a 0x6540038c349877 0x17c43528c3b0de6)))))) (q (q (q (q (q (w 0x4342e885d70776 0x2e8423c8437069a 0xd3c1a9835108e2 0x30ac61c851f0a12) (w 0xf5c40e885310b6 0x299c27588670002 0x306c42e898d13d6 0x30d642f886310b2)) (q (w 0x8ac2f982910ba5 0x207442d86bf0cea 0x12d42f8863e8457 0x8ec292822b0e0e) (w 0x2b6c2ad85af0b6a 0xff42b883990722 0x214c42d886116c2 0x24ac3d0877509d6))) (q (q (w 0x2bbc521898d13d6 0x306c42e8c3510be 0x216442b886310ce 0x2a14284422b87f2) (w 0x11e421b834f0ba2 0x4f457e810d08ea 0x27ac5338001146a 0x13ac5778a43131a)) (q (w 0xc8c17b83388723 0x6645a488010fc2 0x21741c8818f032a 0x21422bfc0010afe) (w 0x154c1938801185e 0x183418485d116ee 0x15bc324864f0bd2 0x307c28f853b0b5e)))) (q (q (q (w 0x24ac3ba8749086e 0x26344f587b30e3a 0x21841fe8aef1306 0x217c27c822b0afe) (w 0x2164431885707f2 0x296c19c45538002 0x1f8419182f70c9e 0x63c0ca81991002)) (q (w 0xff42a9885d0722 0x24ac3ba857f10c2 0x217c27c885910c6 0x215c115800107f2) (w 0xe461d38ad88457 0x147c29f85af10c1 0xd241c28a7a87f3 0x15fe3d2822a8aa7))) (q (q (w 0x63c2bf879f0e35 0x8ac26f83f509c6 0x26344f585d08457 0xd2c5898c248aff) (w 0x29ec31985e90c1e 0x17c643385331602 0x17a44e98b5b0ba5 0x21443178151052e)) (q (w 0x15bc3f0884f05ee 0xff426d8b950332 0xf5c56585f110c2 0x2d2c49587a10e76) (w 0x12b44c689eb0f66 0x122c431885910ce 0x2b922f8c0010456 0x12b41eb8c2b181a))))) (q (q (q (q (w 0x1ecc5a5800110ce 0xe345c745f38456 0x54428f89d30b5e 0x1f8417b88510c66) (w 0x21841fe84db0332 0x2d2c2f884f70be6 0x24ac3d9873b0eea 0x8ac42c8867095a)) (q (w 0x2fa40c345f18002 0x1afe28f850c8be7 0x276c31f8a850b5d 0x1d2639e89a30e82) (w 0x2dda3cfc2cb0c2d 0xc9c3274a5b966e 0x304c0004a858b1a 0x193454e8b929627))) (q (q (w 0x2e3e5bd863296b7 0x2d6c3068b770a76 0x2e4e2578801150a 0xd3428f860b0c55) (w 0x2fc42b7858b0b5e 0x24ac3ba848b1596 0xff4000822b1726 0x21642f88b1310c2)) (q (w 0x150460485c09627 0xbd43194b938b0a 0x15bc2d7851f172b 0x4e25f4cb9310c2) (w 0x2fa45e64c09808e 0x2ddc5c9886107fa 0x20045428b5b0c1a 0x17c40008859095e)))) (q (q (q (w 0x2d6e115892b0eea 0x28b4123860d16ed 0x1a9c2b383c90b86 0x2e4e2c28b930aca) (w 0x16342d7851f171d 0xff45f84be98ade 0x3036542880097e3 0x21841fe8be917e1)) (q (w 0xf5c24584f71726 0x8ac495877516b6 0x442c85f11626 0xd241a5871a8be3) (w 0x2d5428885649627 0x2abc1c0871b1656 0x2c4c53d822b0916 0x185a5adc5f10002))) (q (q (w 0x2e4e544854903a6 0x2abc1c08b8316b6 0x4115848b14f6 0x1c6a5adc5f11626) (w 0x122c55783810f4a 0x1e962f88b130456 0x193a5c1ca8f12e5 0x1c6c2c584e3066e)) (q (w 0x1c6c5c584de8e37 0x4319822b0916 0x17c62f88b5b0f4a 0xff42b885cb0eed) (w 0x1cbc1ca886116c2 0x217c431822b095a 0x1642ba86fc8b97 0x157c2ac835306a2))))))) (q (q (q (q (w 0x14cc42e84eb0a12 0x299c52189d30b96 0x2bbc21c843d1696 0x216c39787b3131a) (w 0x218c000881d10a6 0x8ac256885f072a 0x309443045cb8a3e 0x183c31f856f0ae2)) (q (w 0x18cc1a4834b0bd2 0x24ac3d08a7b0c56 0x12b442f800107ae 0x216443385cb0456) (w 0xc9c5bb45cb8be2 0x2004327871b864a 0xdc45ee4777895e 0x16bc2b787771676))) (q (q (w 0x14ec43083fd1212 0x207442985030a66 0x172c42c83950002 0x1c7449587750a3e) (w 0x17c442f87b31696 0x19ca3d2c8630456 0x214455e8229087a 0x216c25584a90e0e)) (q (w 0x2d6e2af881d10a6 0xd445ad8bc50e5d 0x13ac284834f06a6 0x27ac52187a510ba) (w 0x26345778b4b14ce 0x217c1ca88630f66 0x147c42c822b0be2 0x296e2c98a5a8f4b)))) (q (q (q (w 0x16d42d783731831 0x296c43083fd1212 0x186c429885b0ade 0xfd44974a5b8a06) (w 0x1462497c5bf0a26 0x24241a787770412 0x183452d892f10c2 0x12a4255862b0c66)) (q (w 0x17a45d285d28a33 0x13ac3bbc8510c56 0x1c744f5851910ba 0x24ac3d9898d0eea) (w 0x217c1ca84f910c6 0x172c42c822b0be2 0x193a28cc7a50002 0x24bc43049098b2e))) (q (w 0xd341dd8a5b1792 0x1c745a584391596 0x24ac3d9872f0eea 0xe5427c88630916) (w 0x216411585f110be 0x18ac306860b0a32 0x172e2e580010f4a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116963082640941102),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(18,127242025229758921382625287),(27,127558852821160),(47,126033247002113479417102347),(106,129207314366603),(112,127242468005662085500534803),(173,14631010459),(174,123709286916303),(194,36572035410388215885144078),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(235,194621209362531),(239,58491163645496289358411018971757805614),(244,57494040027610030316928079015860461614),(245,10847144907794660253702),(246,10847144912192706764806),(248,11275657350),(249,15436406918),(254,7302553858654636807934968194465862),(275,2170465435547780508135207559380998),(277,8928800644110813356078),(278,10994736874783114616842),(279,10994736881380184383498),(281,11544125578),(282,15704883371),(283,15704875146),(334,11289920813158069854226),(335,11289920815357093109778),(337,12081062034),(338,16241819827),(339,133052988022930),(340,16241811602),(348,127243722429311588778786836),(351,1094503916161794094),(394,1085470876638642321),(415,1522279351851835410),(418,1288112512864354330),(426,1468216364308684806),(427,1468229558448218118),(455,127008761258150),(456,1139539913509396685),(461,12175256455500821782538),(462,12175328513094859710474),(463,12175328519691929477130),(475,1053962723422486732),(508,911199133143398925241626001454),(543,1522266157712302098),(544,194620672491619),(569,1135043461982527668),(583,8892393603553398521902),(630,194621209395299),(631,1067481768574460076),(632,1288082823433101326),(634,15705358563),(635,16242229475),(636,16242262243),(642,1139539913509396682),(652,73148276804542522540548142),(662,7627077366491404415415201427030088),(663,13282196222757367775272),(664,13282196226605859799080),(681,1135044011537080521),(683,33615965075103633936962293803352315611877976113218),(699,136904701657289),(700,15503376519),(703,4722888963654916227154),(704,1094503917571162158),(705,13429788193594314162220),(711,1058470171004977307),(716,1094498418201002030),(741,73148535491323810466619438),(742,940873120095320660024565923891),(760,8929282547962908106798),(761,104582635357664534090481690),(762,76171477315286115515269330),(764,13724918087124272185396),(765,13724936101522781667380),(766,13724936103172250435636),(786,986399379605733422),(810,28992077918),(817,14351864145614343323654),(818,2941243),(819,14499438098204019736582),(820,297135835857880420980431011864),(821,14647012050793696149510),(822,128451098641342737766514699),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,2941239),(829,3514655),(830,3547451),(831,11879637126),(832,14315123789751604543522),(834,14499591230488700059682),(835,14647165183078376472610),(836,3350799),(838,3481873),(839,3514641),(840,14794739135668052885538),(842,3449113),(845,3416349),(846,3383583),(850,14315123807345938333762),(851,8707921672962785788108),(852,14499591248083033849922),(853,3187043),(854,3187015),(855,1228871),(856,14647165200672710262850),(857,120406859243667),(860,61479147849322818512665291973406031938),(863,1612416766616059942),(864,1661854653933240334),(867,20335034462),(869,11179303431549678649392),(871,282280554095039643588122443794),(872,1135006073687965820),(874,14942313105852063088706),(876,16926990832651539952484374),(879,3547447),(882,3383611),(883,2580783),(887,13872496542762679066649),(889,680119416545198113),(892,80273610948675),(893,594280736814521855331665641518),(894,2028448957264014187361744988487686),(895,80273610948709),(896,1035908187906162790),(897,1089951383434608754),(898,1080944184179867760),(899,15052993570294320398402),(900,702641815480746012),(902,1116972981198831736),(904,3187019),(907,503677390255405933927882500026281633718318),(909,1139514620849135662),(910,3514703),(912,3187027),(916,3514721),(917,3383643),(918,2842911),(919,38689574254288856049926223),(920,1121528814205984976),(922,1139544852653260833),(924,1053922586415644778),(927,113945981302062516168949792),(929,3481935),(930,15503868111),(932,874060928090678979697629167696),(935,1094505017351143470),(937,4722789871818260496410),(938,7748294606630198911022),(941,8966176086145489240110),(944,2973999),(945,3039595),(946,3481963),(953,1090000867430719627),(955,13651712138403350593582),(957,24764219486),(958,4722803380417313587217),(960,113813010628743),(961,3039535),(962,1950091627960090666),(963,316941969976585266137389023254),(968,563003285842886688),(970,316950433453554850310979813432),(971,13872496542763753201752),(972,563003285842821152),(974,1094503915759140910),(975,1135041812513849533),(977,4722789871818260496430),(978,73148609278300105304825902),(980,133605763907630),(981,129758143275051),(982,594281945740359472264587477038),(983,2596388618048186500223332623056913),(984,2951834874649145196561),(985,28723642462),(986,2951834874648943869969),(990,62871780481828375611097134),(1007,684627416971264024),(1023,114363102478407),(1039,19109680905699008494701080303833989126),(1041,80273610948662),(1043,80273610948666),(1044,136905573687442),(1046,927821796849270862),(1048,981864992377716826),(1050,1008886590141939807),(1051,7637875396049594531886),(1052,5111781311226231937892173995409608),(1054,2535585955078608774564450685657113),(1056,14094327955),(1058,470969905499487010437540806338517494087686),(1060,16980541601),(1062,139104933011640),(1153,16309248198),(1154,1008885488952279089),(1155,891796848657907758),(1156,139101979771053),(1157,113813011112078),(1158,1720391),(1159,1360113478899417105),(1160,3383655),(1161,936862535235272838),(1162,2941231),(1163,9150621011627119288416),(1164,1288079525166710806),(1165,94017909022854),(1166,932357836364718222),(1167,3449209),(1168,123151745507355),(1169,1094503917638443206),(1170,126458467762203),(1171,2892063),(1172,1589822347655954446),(1173,27717009502),(1174,4722911482202540408888),(1176,23690477662),(1177,4722803383716452892704),(1178,2028448957264014187371642338213922),(1179,3481959),(1180,1914086473058533414),(1181,1035907085977903119),(1182,4722911475605470642232),(1183,129207314825423),(1184,9150666051479267770566),(1185,16309248202),(1186,936862535235330183),(1187,316946806196426614562297086022),(1188,116562259992721),(1189,3547423),(1190,1950110317845626894),(1191,11142297321521979711530),(1192,19261292638),(1193,2482463),(1194,13288808583),(1195,10551960998558575099918),(1196,15034171487),(1197,11142315338119512449038),(1198,932354533937168400),(1199,981898531575742554),(1200,1135043461982617785),(1201,14020088512500382261301),(1202,14027399318),(1203,1085484072456282312),(1204,72846340956976084891861126),(1205,1364642366287462414),(1206,14295441555),(1207,12416606354),(1208,129207314825421),(1209,1139543212648366288),(1210,1139498677192310924),(1211,1843353),(1212,103914385932346),(1213,10551960991959693344785),(1214,606664070201299591987203784908),(1215,2892123),(1216,2842939),(1217,3416379),(1218,2580767),(1219,1134987379708313724),(1220,1008886590141939808),(1221,127007553347786),(1222,28186771550),(1223,120410416455834),(1224,3481903),(1225,1396217593001721878),(1226,1414228693312036890),(1227,1292563883072208918),(1228,2547999),(1229,16616688732438838669006218255830958086),(1230,15101231311),(1231,4722789847626051534862),(1232,3547439),(1233,3416445),(1234,1139547611231699122),(1235,1094504467595583658),(1236,2892111),(1237,3416411),(1238,114363102470286),(1239,9298172437973059895374),(1240,139104933011688),(1241,2744607),(1242,4722929496601049923644),(1243,136354475286653),(1244,136355549806721),(1245,136354475286582),(1246,13825204270),(1247,120410617798795),(1248,136354072559711),(1249,13208413754460270542886),(1250,136353267253343),(1251,80273610948654),(1252,126458870415455),(1253,8929278097140443013215),(1254,116560246309013),(1255,1117019166458519654),(1256,28411527860064937077555214),(1257,12765709902292852490266),(1258,9150670557827942449320),(1259,126454307012635),(1260,576512431497592846),(1261,3481969),(1262,810746350761476242),(1263,9298167939323382202461),(1264,129206173802669),(1265,1135039063399211180),(1266,1080987070167130256),(1267,94905289007684416478355482),(1268,136351858401432),(1269,3449203),(1270,3039547),(1271,6494024117452704669832),(1272,3383667),(1273,132506721845357),(1274,114363101986951),(1275,120410819051670),(1276,1035947767102824487),(1277,120410684883144),(1278,1400683263504826418),(1279,113812742193233),(1280,1400645325454360590),(1281,6383294111765882896523),(1282,2028404384168011861222355525255174),(1283,986397179307409454),(1284,3121467),(1285,3416435),(1286,35063091961344752762634262),(1287,11142315338119445266446),(1288,936862532081139847),(1289,13651153631026661179442),(1290,132506722107501),(1291,136347495784491),(1292,1085484072456282316),(1293,11585073224686030372890),(1294,84122774093870),(1295,1058466322848465038),(1296,129207784038539),(1297,1139543212648317098),(1298,15034073183),(1299,129207650312287),(1300,16980476021),(1301,16980541501),(1302,139104597450987),(1303,123155503636504),(1304,15033163830),(1305,115462009725075),(1306,916185046192895401651203825762),(1307,15033163822),(1308,128657893703775),(1309,32644945066126123295129626),(1310,16980476085),(1311,11585073225236054728730),(1312,13355929156954310008879),(1313,3416427),(1314,2974007),(1315,6235720152578331345032),(1316,702611573608661019),(1317,16980082797),(1318,1044962122311188519),(1319,12507342888122402275394),(1320,2028463814962558657141726528421898),(1321,9298086821201158496334),(1322,16175079631),(1323,1058466323049865370),(1324,139104932765884),(1326,7416487435123968778406),(1327,114852675792884724251983932),(1328,123708951322774),(1329,133605361270938),(1330,111225898334040836727767088),(1331,3449191),(1332,127007486197902),(1333,114363102093451),(1334,114363102478537),(1335,14094131347),(1336,986404880519880904),(1337,16712007833),(1338,9150670557827942711496),(1339,120410147610774),(1340,115462614106247),(1341,1135044011537268948),(1342,10403102867),(1343,115462748365003),(1344,31435871654542306642804758),(1345,644085121766653974),(1346,139103992914077),(1347,16711614569),(1348,1121530463741853896),(1349,4888617850667573411870279519698970),(1350,9298240006267967512778),(1351,132506252378321),(1352,136905573728361),(1353,106389641527148872540094481),(1354,932353984919879819),(1355,16309248150),(1356,129207314784410),(1357,11326598117525976858630),(1358,16712106153),(1359,9664118799),(1360,9335151513212882141387),(1361,316941969976567251738879541262),(1362,38690238458685344117882936),(1363,4722803383716721393696),(1364,132506990280809),(1365,1094504467595583690),(1366,563003285842837578),(1367,133055538430150),(1368,127007620407462),(1369,1099011915513651410),(1370,139104597024941),(1371,28411823044005510519111694),(1372,139104933011692),(1373,1139539912569716924),(1374,503678057627796674783938580335646133010491),(1375,132506990739625),(1376,76473708761179823231574216),(1377,13356005721448725102666),(1378,109412682498185),(1379,109413823348873),(1380,1121528813870252208),(1381,133056410894537),(1382,10551960980964577091606),(1383,7785453852792479875210),(1384,702645114417455128),(1385,262466865186225991416331452422),(1386,287236849347507371761057022026),(1387,1950089428668399638),(1388,1139539913509281994),(1389,111225898279994892151955529),(1390,133604823482414),(1391,1292563883072307222),(1392,76171182131347190535807180),(1393,1067482312961105966),(1394,126457931743432),(1395,111225898279994892219064399),(1396,871548476862227118711013711904),(1397,16711360617),(1398,4722789871266356789270),(1399,27918336094),(1400,38690238350587407785787421),(1401,38690238422652149052342320),(1402,25569525854),(1403,4722929496601989464156),(1404,28455207006),(1405,15200693646216236204092),(1406,576512431497625622),(1407,594280736814521845436060844078),(1408,136905574195431),(1409,1720343),(1410,4722875449008146071632),(1411,1843281),(1412,1121530463809020113),(1413,1414180314733232170),(1414,133605831123122),(1415,4722789854223926706202),(1416,4722789853673566847002),(1417,123709353361454),(1418,14630510638),(1419,4722789852024635015190),(1420,1720455),(1421,114363102478471),(1422,11275657367),(1423,932356186828890247),(1424,34155622747824185818685457),(1425,1950088878576943126),(1426,6107283483),(1427,13959430190),(1428,38690090862213657397018712),(1429,15906644173),(1430,94909679945351480543248443),(1431,1896072624640639046),(1432,134156726853715),(1433,79171347136545),(1434,13208413754460270772294),(1435,136904701657257),(1436,213862662848611),(1437,38689795628729639025442895),(1438,557121680411058369388050169902),(1439,12765570287955624935483),(1440,8634058125577939419334),(1441,133604756594787),(1442,139104530219221),(1443,111225898334040836526440525),(1444,1085464823485284385),(1445,3514715),(1446,623994928667413960369993539788),(1447,10551960998557702684694),(1448,1139544310682984601),(1449,139104530301141),(1450,15101173963),(1451,1062916040365596718),(1452,16979828845),(1453,276899940508696327518024208211173748053474071068131334),(1454,14094483479),(1455,9298244509318241714380),(1456,594281945740359474463745065006),(1457,1765467133854670854),(1458,9335151511563413569740),(1459,1139544862251368652),(1460,7627107077052457967525339046019156),(1461,133606166667471),(1462,1121529914053157077),(1463,8523328116587884527662),(1464,1622039),(1465,13288783955),(1466,1666456664482406482),(1467,98967590600750),(1468,134156727500883),(1469,136901614207022),(1470,16980476065),(1471,1080932637361397806),(1472,9335147008513407738067),(1473,9335137998015416770772),(1474,14698102867),(1475,120410617815245),(1476,113643749955257345633607705),(1477,133055538405577),(1478,586822268859706416549325406288),(1479,136904768323630),(1480,1228883),(1481,623997044361407792909817381064),(1482,16712007849),(1483,13318999627365622546498),(1484,576512431497625614),(1485,914310998302703662),(1486,115459123920942),(1487,16309248046),(1488,14698586158),(1489,120410215088174),(1491,7717937198),(1492,66196474086762585095553070),(1493,9335174029561348923596),(1494,1139498677192310932),(1495,679959),(1496,20771479616325677961960456857401491490),(1497,111225898334040836727963728),(1498,1139547611298881582),(1499,1139547610694721582),(1500,12765709900643585114141),(1501,139104664518837),(1502,1139547061408858324),(1503,64080005226082965445083276),(1504,115458788417671),(1505,1666447868389384242),(1506,1622099),(1507,282280555201983913344918634514),(1509,901329760961728956335557017674),(1510,16980476061),(1511,139104395829405),(1512,13466573562360965169186),(1513,16980541597),(1514,16979828853),(1515,1139514621117661230),(1516,134156727894099),(1517,1139540454606749729),(1519,111838108835827811588194388),(1520,9335169527060629192909),(1521,14698102859),(1522,64079857652130375701569672),(1523,1139470635618385953),(1525,132505110683753),(1526,12765570287955625001006),(1527,16309198998),(1529,856725842479827993193997885522),(1530,57494040027610030316901057418096238638),(1531,1085496717980950733),(1532,8597011493599558443158),(1533,8892141388778985103406),(1534,136904768422005),(1535,4722803383716721328160),(1536,15385161086953331720284),(1537,38690238458685345057456220),(1538,4807512968334923929435509707472942),(1539,931042135440921994812029796393),(1540,6789163015433339715729),(1541,132506655146185),(1542,1139539909951209500),(1543,15503794326),(1544,851274898848587915),(1546,120410617782318),(1547,132506990485680),(1550,120410617389203),(1551,136904768807138),(1552,11544125595),(1553,1085496717980836042),(1555,1121528814004502732),(1556,9298280542513911201996),(1557,1135044011537342665),(1558,1085496718383513805),(1560,833264898989719598),(1561,986401028873175086),(1563,9039958558841304105164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208675,get4 s2208675 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208675 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a42e982ff10a1 0x290c24c855f0c56 0x26345778b4b13d6 0x172c42e84eb0f66) (w 0x218c00087a50a32 0x8ac2f8885f072a 0x2abc1a78b3c8a33 0x217c1ca848b09c6)) (q (w 0x1464589822b0be2 0x146621c881e8457 0x12bc400871b0c99 0x17c62578c0c8b97) (w 0x30b2328c71b0ca1 0xe0423b47a5951e 0x15bc3254477857e 0xb0c1908b76903f))) (q (q (w 0x17e41a1852e925f 0x296e08981868687 0x2eca59ec3cb093d 0xfd450a4ba587fa) (w 0x1cec3d084d70c7e 0x2c042f4892b095a 0x459d88610a66 0x7a250ac859095a)) (q (w 0x2e942d7885f0ade 0x21843ba8b4b07fa 0x147c299892b0f66 0x12b4115800107ae) (w 0xdc41ee4bb390b2 0x116c06e8bc707f6 0xe54397857513a6 0x18fc2b781e910be)))) (q (q (q (w 0x1c745a5862b0bd2 0x216c49587b30f42 0x8ac2e483d710a6 0x285442c84ad0002) (w 0x2f6439741e99766 0x213a50ac85f09ea 0x11dc145810d162e 0x11de11582e10bc6)) (q (w 0x92c42881771491 0x2dec09e856b13c2 0x125c24a838d0497 0x63c23b84371493) (w 0xfe426d885f0ade 0x21842a483fd174a 0x1dd439d8859095a 0x7a43d98b4b1256))) (q (q (w 0x2a74317851f10ce 0x63c12543f98002 0x13a428483d909b6 0x125c24a838d0aca) (w 0x285415f874f086e 0x8ac31783f90a7e 0x1cec42c84ad0002 0x299c3d98b4b1256)) (q (w 0x219c0f4885d131a 0x63c19c424b8a3e 0xff42db84db04d6 0x17645f943f98612) (w 0x285615f8477886e 0x217c397843715c9 0xfe4430853f142a 0x18a431f86430ade))))) (q (q (q (q (w 0x8ac1eb824b0bd2 0x1cec42c84ad0002 0x2d2c49587a10eea 0x219c28f81e90f66) (w 0x1ecc5a5847683d3 0x18fc2b8885f0ade 0x12b449587a10bd2 0x2c5a125c22b10b2)) (q (w 0x116c5e380df01b2 0x92c15f836d1492 0x136c42f818f109e 0xff459d85710af6) (w 0x2d2c2e4885310b6 0x15bc31982e10f66 0x7a431585e90c7e 0x12b4000873b0456))) (q (q (w 0x219c49587a110b2 0x12b42478a1481bf 0x92e11580010c06 0xf7422d8371178d) (w 0x83c5fd436d89ae 0xfd41ff85c70f7e 0x15d44e980dd06da 0x92c42f83950e5e)) (q (w 0x18fc2b780df10c2 0x18ac31985e90c06 0x1e8438e8b4b03d2 0x216c49587b30e76) (w 0x411585c910a6 0x37e42c8867095a 0x37c0f4cb9f10ad 0x21c06340df8456)))) (q (q (q (w 0x17142c48c308497 0x24bc40f436d8b7e 0x24ac1eec7750b5e 0x18bc54e885907fa) (w 0x8ac2ff862b0a3e 0x192a1fcc00101be 0x2dec49784778b26 0x2a741fc8861091f)) (q (w 0x8ac06f85ff0c5e 0xe1426f40df8002 0x8ac06f87a907f3 0xf5c4be84708aeb) (w 0x13cc2bb45c7868e 0x15bc2e387a8903f 0x17a449587a10c7e 0x137a2e3c0df0456))) (q (q (w 0x15c442f85c706fe 0x17a449587a10c7e 0x8ac3d485750c56 0x2e7c433800101be) (w 0x6bc27345758456 0x25f62798c1e8b8f 0x18cc301836d16bd 0x2184547853f0c56)) (q (w 0x1ea41a38b130aea 0x15d600080df0456 0x200450ac1a709c5 0x15d443388570966) (w 0x15d61158b9f01be 0x15d42ff83f90c55 0x411580df0f52 0x37e1c687fe8003)))))) (q (q (q (q (q (w 0x2942115c3630a25 0x2440c443f980ba 0xfbc04889568aeb 0xe340a889d28fff) (w 0x1cec4a5872b0ffe 0x442a84d90e8e 0x292612682328fff 0x13dc2b6856500d6)) (q (w 0x2e42528c3ef1316 0xe341d88aad0de6 0x13ac2844ba594a2 0x2f261a7885d1767) (w 0x11c25eec3eb1316 0x2f2621b87451792 0x2fa65ee838d155a 0x17ca3ffc7ff10a1))) (q (q (w 0x217c5d28bf1964a 0x147c000885517d2 0x299c3d98b4b0cf6 0x18ba5f4c863131a) (w 0x2dec5bb8bf38c1e 0x251423c4bfb84fa 0x2fa4433494586ca 0x2c5c2e7850897d3)) (q (w 0xe3442785a5155a 0x217c2b28ba50f32 0xb842df88610ae2 0x1d1427b885d0c66) (w 0x11c41a7800110aa 0x29ec2338475021a 0x18fc2b7898d14ce 0x17a4431892b0f42)))) (q (q (q (w 0x173e4338be90c56 0xd345d2c60b1511 0x13dc2b2858b0b0a 0x2fa61f5898b06b2) (w 0x11c41ac8bb70699 0xe341d18495086e 0x2f2424a4c0d97d2 0x174a5e4cbdd071a)) (q (w 0x17a442e84eb174e 0x2f2428f862b0456 0x2154606885f09f2 0x1ecc5a585cf0002) (w 0x218c4c689eb14ce 0x2e961a48ba48b9f 0xfca5d3c1e7109d 0x28741c68c0d814e))) (q (q (w 0x2abc23c89e5155a 0x1d141b18533086e 0xd32609c48b10b2 0x2d345448c1988ce) (w 0x66c3df841d0822 0x1cec26d800110aa 0x29ca5a6c3f51256 0x1f845c58b4d1826)) (q (w 0x24ac39d84db0332 0x216424585cf07ea 0x2d36433800110aa 0x116435687270911) (w 0xd3c1b88aaf06aa 0x122628585090046 0x147c609885d09d6 0x122c30d886310aa))))) (q (q (q (q (w 0x299c5a6885f0fc2 0x219c53984d7131a 0x1cec26d81990fc2 0x449585cf07ea) (w 0x2edc557472790b2 0xf9456c4b4d86c6 0x2b665c58aaf069a 0x123e3178a9d091d)) (q (w 0x13dc56c860b174a 0x2c7428e4b8b969a 0xd8c115853b08f2 0x13ac57584889827) (w 0x217c27c8c1310ba 0x1f8430d88631716 0x136c39388550332 0x263439d8a6709ae))) (q (q (w 0x122c2e783f51256 0x271a244c8590002 0x246a2e7c0a9014e 0xe341f98569005a) (w 0x11c423c8437092a 0x1c9c1f285648e4f 0x136c39d872b1717 0x306e1fa800110aa)) (q (w 0x306c39e856f1801 0xe72600c3f509b6 0x17f2388c6a50e22 0xac62e885d70562) (w 0x192a60dc60b0699 0x24a426d4c258b1a 0x2442e787bf0336 0xeb41f583f307ea)))) (q (q (q (w 0x30b6086800110aa 0x11e461684f91825 0x21543a2836308a2 0x119c49f4c138002) (w 0x2eae5d5834c985f 0x122442b8c1310b1 0xfbc03582329827 0xf3c2a98ba29863)) (q (w 0x15b41268c310a0a 0x2dfa5d1c3ad0aca 0x17a41a5863f16be 0x219c42f862b14f6) (w 0xebc1a78a0696ff 0x25142758bdd0a12 0xd6460a834c940f 0x182c2e8843708e2))) (q (q (w 0x147c3158b7f0bd2 0x218c42f84eb140e 0x14414c867296ff 0x1bcc38785d7109e) (w 0x11c423c8355086e 0x142c1a783710046 0x2f7640e88530a12 0x135c5ee851f0eed)) (q (w 0x1bcc553477789b6 0x1ddc1fa8b7e982b 0x1cec3d08a6713d6 0x217c275892b131a) (w 0x215c00088551746 0x304c42e84f710c6 0xfc2244c8590912 0xd8c4c589451736))))))) (q (q (q (q (q (q (w 0x2dfe3a284510eef 0xd8c3bb80ef08f1 0x442a87778e8a 0x244086818a9747) (w 0xd342c58bbc9827 0x15845ab8ad49863 0x13a42e783f3071a 0x2abc4a089e5088e)) (q (w 0x1d141b18acb086e 0x2e8c42b886310ca 0x2b56244800110aa 0x29460008a5110a9) (w 0x10dc23a87551829 0xe341d88495138e 0x442a894514a2 0x11e2528c7b31696))) (q (q (w 0xf941d88b578de6 0x136c2d7856f0aca 0x442a8a5107ea 0x2be44ed87b30e52) (w 0x2b5442e84f70a42 0x1224432885910c2 0x2dd43934a5190ae 0x26346028b4b13d6)) (q (w 0x17ac00088550f66 0x10742338a2d10ce 0x2b2c3bb8aaf086e 0x442a83630e8a) (w 0x2aba393c86310ae 0xfba56ac34906b2 0xec42b68b7580d6 0x1d5437987fe982b)))) (q (q (q (w 0x30544e3844708ea 0x161c2c2834d10ce 0x2154432894514ea 0x30023aac4f70002) (w 0x16145c547ff8bd6 0x1cec39587ff10ce 0x10743df819b09b6 0x13dc56a875507ea)) (q (w 0x442a88650e4e 0x2164528886310ae 0x30142b247278912 0x2dfc1f584f706b2) (w 0x1d560008855075a 0x1d1423c84511859 0x1ffe000885506c6 0x13dc2908b8d0ac9))) (q (q (w 0x1d541fa87ff10ba 0xeb443288630bd6 0x1d56430800110aa 0x219c3ff84f70a09) (w 0x442a83ad0eaa 0x1d56393848910b2 0x219a3ffc7ff10b1 0x15942b785851806)) (q (w 0x122443287ff09ee 0x215439383ad10c6 0x2792393c7550002 0x1d1455784470b9e) (w 0x28743f0475586c6 0x308a3ffc48708f2 0x25144e34a518746 0x3cc5d44b7f982a))))) (q (q (q (q (w 0xeb449f84a31717 0x1cac0cd8bf0971b 0x135c3a3873b1296 0x1efc1fa885710b2) (w 0x12241b18941083a 0x13e41158ba3070a 0x2e8e00088550e4e 0x2ea63ff800703e1)) (q (w 0x103c1a684430e89 0x2e8c3bb83851282 0x8ac28e820d1752 0x1224432885906c6) (w 0x442a872709f2 0x2fc62f586429747 0x1aa4011870b06a9 0x101c20185ed0a16))) (q (q (w 0x218457f86fb0a42 0x2174000885310b6 0x2dca600c98d14ce 0xe3403684950de6) (w 0x17125b9c3eb07e2 0xd3c284851f1692 0x301642e8b731807 0x215455384d71802)) (q (w 0x24ac39d84eb0002 0x263453387b31696 0x2f22611c86510ba 0x442a88610a42) (w 0x263453387b31696 0x30b642b886310ba 0x10dc249834508e9 0x18742b785d10ab2)))) (q (q (q (w 0x30b46028bc914ea 0x215442b8c2315aa 0x2d2c33d84eb0002 0x26344f58a670f66) (w 0x219442e8aef1486 0xebc5ab449390c6 0x30046018b5787d6 0x442a8aa709ae)) (q (w 0x299c495873b09d6 0x2f26432885d131a 0x10dc2e8861d140d 0x124c2458bc90e2e) (w 0x299c275800110aa 0x219442e898d13d6 0x1074599449390c6 0x136c5ee852110c2))) (q (q (w 0x215424983f509ae 0x24ac39d84eb0002 0x21744c689eb14ce 0x156a249c86310ca) (w 0x7242b985b10476 0x189c28586d503f2 0x101c20185ed0bde 0x216c43086fb0a42)) (q (w 0x1dd4275881d10a6 0x2634533892b0f26 0x15ce42e8aef1486 0x1c2a249c49310bd) (w 0x2e8c24947178d52 0x122624488590e4e 0x188a249c32117ad 0x1d3c5fa472785a2)))))) (q (q (q (q (q (w 0x281e2c08add103e 0x173c5d1c38d07dd 0x10dc2298aad1793 0x2f5e5b98359057e) (w 0x113c5eec359057d 0x2d2c5eb885716ae 0x215443384890f66 0x1efc1fa84d90002)) (q (w 0x216449884d70816 0x11341a64bf590c2 0xd9c1ad89c7057e 0x300e1ae89c69803) (w 0x301628f826b0b61 0x2b0e5618b310929 0x19d43af878f0685 0x16bc2da82010482))) (q (q (w 0xfd43bb4343856e 0x216c28183431663 0x1d044ed85c9103a 0x1cf44d1863f0c8a) (w 0x1e342fc43438ae2 0x2e8c56147418daa 0x113c22988570b9e 0x290c31f85e90bbe)) (q (w 0x1ecc57787a11696 0x21543bb84f51256 0x218442f85710002 0x135c1fa840b0f7e) (w 0x21644338bf51262 0x2aaa561c8610912 0x2d143a7834d0746 0x2ed25fac4f3103e)))) (q (q (q (w 0x1cac5f64bb58bfe 0x1d1421b8add0e76 0x105c5b5834c95bb 0x66c3bb87bf0822) (w 0x173c12b80c896d7 0x24bc1c484530c96 0x2a7454485df16f6 0x1efc27a862f0c56)) (q (w 0x63c1fa840b0eee 0x215449884d909ae 0x2ed42ff88610002 0x216424488651586) (w 0xe845b28ab8925f 0x2cc426b4ac38bfe 0x216400088551262 0x2fb6227893e96cb))) (q (q (w 0x2504229838516fd 0xd8c27985811246 0x65460e88008b03 0x125a5bfc5cf08aa) (w 0x2bfc0a884e917b2 0x17a45a58b73069e 0xfd442886fb0f66 0x215449884d909ae)) (q (w 0x2bfa0f4c1e90002 0x7a25a1c6fb1686 0x122442c892f16ca 0xd0c503885e83d3) (w 0x218439d872b10ca 0xd0e000885510ce 0x1ddc1fa8b6b09b5 0x442a8343125f))))) (q (q (q (q (w 0x281e5c884968687 0x1d0615b84630e81 0x271c5b2c3b107dd 0x25143df8b6b8b9e) (w 0x177a5b9c3f50816 0x18fa5ecc4450c02 0x11c23a0c6450e82 0x25245eb4bdd97ba)) (q (w 0x11145b984db1666 0x1ecc5a58bdd08a6 0x442a8bed10ae 0x219c430848910b2) (w 0x2f5e556885696e7 0x105c1f8835d16d5 0x10443ad4c238b9e 0xeb42e78c2307de))) (q (q (w 0x24c64988b728eb7 0x1e2c29282410d21 0x100c2fc85af0b6a 0x18fc3a08463056e) (w 0x1eb43ba87a115b6 0x24c442f85711256 0x216c433834310ba 0x172442c881d10a6)) (q (w 0xd0e0f488610912 0x17e64328489176a 0x442a8add125d 0x215a3c5c48910b2) (w 0xfb41c68ac3092a 0x2d2c20587bf0b9e 0x215449587b307ba 0x10dc2ff88610002)))) (q (q (q (w 0xe142ef85e101ea 0x1e2c54484f50702 0x18ac54e851f0bf2 0x21941a185ff0c5e) (w 0x215a1a1c48910b2 0x1d1448184370f46 0xf76000885506c6 0xd54010801d0315)) (q (w 0x72438581f70a1a 0x9042fb86d50d52 0x16c431f84d50806 0x1e8433d8a670b5e) (w 0x1ecc4c687ad0eea 0x24c442f85711256 0x2074429885b10ce 0x1484000847d0906))) (q (q (w 0x12240f483dd10ba 0x17e61a1886110b2 0xd34354c3a31239 0x16ba3c5cc230b9e) (w 0x217429084db17ce 0x24ac3ba873b10c2 0x62c0f380a48f47 0xd3c42780510a1a)) (q (w 0x11d4238810d143a 0x114c5e48494814b 0x1c1c34480a5086e 0x135420584030f7e) (w 0x214c42d87a307ea 0x120c23e885d0a42 0x1ecc5a5867b10c2 0x121c3f0898d14ce)))))))) (q (q (q (q (q (q (q (w 0x215c1ee800110aa 0x7a41a185f9173e 0x16fa052c48910b2 0xe8c1f541e78796) (w 0xd0e2078a1883d3 0x2c043a285d90455 0x14fc5af43dd8a66 0x1ef22fcc34d082a)) (q (w 0xd342b5840f128a 0x2f7422984450e9e 0x1e8e20a8a6c8d13 0x1cac24a838d0d12) (w 0x1efc0cd84d90e76 0x10dc22284530f16 0x21645f68bdd10ae 0x1eb622984748f17))) (q (q (w 0x1ef605385cf0de6 0xe9437987ad138d 0x17e4379c7bd07de 0x25140cd8bd90f7e) (w 0x24ac39d84d707ea 0xf743c584f5154e 0x2154052848910b2 0x14cc4be478b8002)) (q (w 0x18cc301836c923b 0xec4344436d8c56 0x25141b689c70a7e 0x11141a18bdd08a6) (w 0x113c5eb492f97ba 0x142423a8551086e 0xfac1f7834f1826 0x34c22d8bc68aa3)))) (q (q (q (w 0xe9442b89c7092a 0x147c2a8838d0742 0xdd43a0856f0b7e 0x1724429885b09b6) (w 0x24ac3d0873b128a 0x299c3d98b4b0cf6 0x217c1ee885d131a 0x442a8865125e)) (q (w 0x1bcc3df40d38776 0x21544a280d30336 0x2f642fc40d38002 0x13d443380d30aa3) (w 0x215443283dd125e 0x103c2a840d38002 0xf7449784f501a6 0x1e2c432800110aa))) (q (q (w 0x294432848910b2 0x83e10785c481a7 0xf762ff8b091571 0x2ddc2e1824f0c95) (w 0x17841a682bb0b22 0x18bc49784f5168a 0x18ac29f8b01153a 0x219406983dd0bfe)) (q (w 0x442a80a50912 0x271c017851c81a7 0x1ddc222834287bb 0xd645a045518e8a) (w 0x1e723a0c3470de7 0xfaa344c6890746 0xd644a283f11736 0x2f742298689082a))))) (q (q (q (q (w 0x1441dd86fc8d13 0x271c1a6801f022a 0x3d422282d905b6 0x17842ef884f0516) (w 0x15bc31f85e90c3e 0x2074429885b14ea 0x268c4c686770c36 0x11f41fa894515de)) (q (w 0x13d426c84db0906 0x1544344892b0e76 0x20e21ddc00110aa 0x187e53a83ef0796) (w 0x66c3df841d0f7a 0x1a242a8861b0776 0xeee433800110aa 0x10541ac89031681))) (q (q (w 0x215434483bb068e 0xf741f843bb8002 0x30541a68c01089a 0xf7615f84f314a2) (w 0x2d7a344c2bd0545 0x14dc55f41e783ce 0x1264396818c8f17 0xeec42c47bd82a2)) (q (w 0xeee06980a50912 0x215c41ccb250ae9 0x252c609847b089e 0x1b43ff84d90e8e) (w 0x442a83f107d6 0x13d45a2834c925f 0x29d43a789318b22 0x442a892f06c6)))) (q (q (q (w 0x1d1427a492f8c36 0xd343ce8445168a 0x442a892f081e 0x16141ee8a748f3b) (w 0x173c2298a3287bb 0x24c453a492f87e2 0x10741ee892f06c6 0x6640cd87e10f7e)) (q (w 0x442a861b0f3a 0x252c609847887bb 0x1b43ff84d90e8e 0x10541ac83f107d6) (w 0x1e76000885507ba 0xa1c497c585182d 0xd1c1f88b7f1682 0x66c3df8359082a))) (q (q (w 0x34c1dd83dd0f3a 0x21640008855014a 0x103c2fc40a58912 0xeee36a878c81a7) (w 0x276c2ad8adb07f1 0x2bbc57c8b611486 0x4429885b09d6 0xf7642f88610ae2)) (q (w 0x2d7a1fcc5330455 0xd3c1d085090a3e 0x1cfa244c3f107de 0x2ea239fc62107ea) (w 0xd8c115851d0a6e 0x13dc2c78ae08f3b 0xd941f9802d0af2 0x163e1d684a30c4a)))))) (q (q (q (q (q (w 0xe140198c330699 0x2e843bb84790a3a 0xf7442e83630456 0x12e425a858f09f2) (w 0x12b442b84bd1002 0x215442c80a510ce 0x27ea312c8630002 0x2e3449f840f082a)) (q (w 0x216405284ad10ae 0x1cfa498c00110aa 0x147c43287770bd6 0x17e239fc22b07f2) (w 0x128c25083a10886 0x12240488189027a 0x2f7c1bb8a4e92fb 0x25f443285eb0c42))) (q (q (w 0x282c53384dd07ea 0x263439d87930cf6 0x13ac49587b315de 0x214c42d873f10ba) (w 0x12b442b84b9096a 0x217c4338859014a 0x219239fc00110aa 0x34a1fcc3f90f3a)) (q (w 0x1ae2069c97d1742 0x34c43285eb0906 0x263433d8a0b14ce 0x217427587b315de) (w 0x214c42d873f07f2 0x12b442b84b9096a 0x442a8859014a 0x24c427c885f10ce)))) (q (q (q (w 0x34e43388630c4a 0x34a1fcc2290abd 0x219c2568857173e 0x3072069c859014a) (w 0x4345a7445588aa 0xd8c3a3894b08f2 0x1896000885510ae 0xd8c23c80ef0e89)) (q (w 0x189459884dc8d73 0x189642c800110aa 0x170439fc2070a35 0x1614327871b0a6e) (w 0x2dac2e789f48e8f 0x1bec2f4846c8f3b 0x111c0808bb710ca 0xfc41d18359069a))) (q (q (w 0x34c3ce883907de 0x215405284af1002 0xfd43d9867b0002 0x1cec54987bf09ba) (w 0x40642c88611256 0x169428580230a11 0xac4246855916b6 0x217431b84eb0ae6)) (q (w 0x282c52187b31696 0x1e344c68a6715de 0x216c43084070daa 0x216425584a910a6) (w 0x40442f4447814a 0x24ac39d84dd088e 0x8ca080c85901a6 0x17c42b285670762))))) (q (q (q (q (w 0x8c33944478b0a 0x142c2848771087a 0x147c2c18abd0452 0x157c2df823f10a2) (w 0x2d041c685910ab2 0x18dc40e885307d6 0x13ac2d088570956 0x15d41f7422990be)) (q (w 0x15bc2ac838d0922 0xd3c284851f0b7e 0x299c26e83f50452 0x19ec5a58a431416) (w 0x1ecc577898d0e76 0x111c42f84eb1256 0x189442e84f70202 0x34c42c885710c6))) (q (q (w 0x4060008855014a 0xfcc43283b10ffd 0x2abc3a38755176e 0x15ce42c83630eee) (w 0x17c626784830aad 0xd3456c83a317d1 0x17c44328bb715aa 0x111c430892b0eea)) (q (w 0x153c2b9885d09ee 0x12a431b885310b6 0x216442b84af1002 0x15ce0008855014a) (w 0x144c23c820d1639 0x2d6a2f8c3630a3a 0x17a42e8848d174e 0x219428f83790c56)))) (q (q (q (w 0x216457f85090a1e 0x1ecc5a584eb014a 0x299c5778a0b1486 0xac23a3c85d131a) (w 0x8c2858521178a 0x1b54356878d06aa 0x1d1c1a783710d4a 0x18dc429885b10c2)) (q (w 0x29425484ab01a6 0x282c275800110b2 0x21744c68a6715de 0x2a7458486508563) (w 0x24c5ad46518c16 0x4341a284910316 0x1944432848308f2 0x103c20a87bf069a))) (q (q (w 0x12bc4008229083a 0x24e42f84eb10ae 0x18742e8848d1795 0x1b543ae876f03fa) (w 0x24c1a7850906f2 0x282c53382b10b42 0x263433d8b4b1486 0x217427587b315de)) (q (w 0x15cc42f84f90be2 0x2154429885b0202 0x12ac06986370002 0x29442b88630952) (w 0x1e4c310409390b2 0x271c01685788203 0x114425183f300d2 0x21541b1893f075a))))))) (q (q (q (q (q (q (w 0x1a41f941fd8002 0xcc1d0898f138e 0x2e8435c8479069a 0x8ac28e8777070a) (w 0x24c1b181fd09f2 0x15d20fec00110aa 0xeb42824229827a 0x34c049800110aa)) (q (w 0x2e72158c1fd09ee 0x2e721a2cb8b14d6 0xf3c1a6448d937e 0x17a41bf86490a0b) (w 0x10dc24e85d107e6 0x8a41a28ba1091a 0x34c2758a43146a 0x1ecc33d8aef1416))) (q (q (w 0x7f442e82b110be 0x442a809310c6 0x7f65fa85808127 0x102c4308b81088d) (w 0x2f74229879d0f7e 0x2d0c432422987ea 0xfc4550834f0bfe 0x442a883907de)) (q (w 0x13741fa80d30126 0x8a426e42b190b2 0x442a892b0e76 0x34c0498859014a) (w 0x150c20a89728453 0x193c2ec871b057e 0x20042238585145a 0x8a442b42bf895e)))) (q (q (q (w 0xd9441b834c8453 0xfbc5a2845306b2 0x24c158883907e2 0xfd4000885501a6) (w 0x29d2158c85909ba 0x1d041a685911572 0xac41a2c4f5168a 0x19ec39484dd07ea)) (q (w 0x215431284f50f66 0x216406980930002 0x2192114c8570452 0xac62f485ff0df6) (w 0x7c432481d10b35 0xe14558822b0bb2 0xf241dc834d000e 0x2a0c1f94447888a))) (q (q (w 0x1d1423c810d088e 0x24c0fe83630eee 0x7f6000885501a6 0x111e2ff8a9d0b95) (w 0x2154049855103f9 0x2d642d741fd8002 0x2184290892b0eea 0x133c257880101a6)) (q (w 0x1236052885910ba 0x123415f83430689 0x121c0fe87e116a2 0x442a844710ca) (w 0x12bc400809301a6 0x8a442c80a510ae 0x34c5cf809281a7 0x263c5c5849e8127))))) (q (q (q (q (w 0xd741f840d38742 0x4f4587885083fb 0x954145859b131e 0x192432685e10612) (w 0x8aa114c00110aa 0x24ac3ba85af0a3e 0xd8c5ab42bf8ae2 0x24c05284ad10ae)) (q (w 0xd16000885510b2 0xd761a6844b1839 0xafa1a2c34510cd 0x134c2c7885f09f2) (w 0x215c25e88010126 0x215442c80a5095a 0xafe43088670002 0x173c2ac815517c5))) (q (q (w 0x290c2e184890ade 0x26345778b4914ce 0x217c42e83dd09d6 0x12e425a8b8d068a) (w 0x20040cd87bf10c6 0x219c2568857097a 0x215442c8093014a 0x163c1ee43458002)) (q (w 0xd1420e82bf10ba 0x442a819b0f7e 0x215c25c84b50126 0x219c25e8801095a) (w 0xafe4318859014a 0xfbc1f883af16dd 0x26fc1f28906868b 0x105c1a68449093e)))) (q (q (q (w 0x173c59943dd8822 0xebc1b289c6888f 0x115422383ef07e2 0x215c25e8801057e) (w 0x24c0528867095a 0x111e000885510b2 0x6643f083dd0f7d 0x200415f84550126)) (q (w 0x215c0008855097a 0x29442c8867095a 0x2164049819b088e 0x5ec03f815e857f) (w 0x1f84082832302ea 0x1c6a1eec18f0332 0x111e06680c90422 0x112e535807f02ee))) (q (q (w 0xf2c1e684470c9d 0xd944e3896d069a 0xfbc1f8844b06b2 0x3ac05d8132888f) (w 0x3ec19181df02f6 0x6643f084470b9e 0x200426984d1031e 0x24c15f80a5095e)) (q (w 0x1ca4000885510b2 0x25b41ee41df8f66 0xd3404981990fc2 0x20040ef8411082e) (w 0x29415f8859095e 0x2ccc000885510ae 0x166a0efc8590126 0x1924326874f064e)))))) (q (q (q (q (q (w 0x104420b834d0c0a 0xd6c1ae834487bb 0x554601435d87e2 0x290c4328a351756) (w 0x26345778aff13d6 0xd3c1ae885d09d6 0x34c1f8844b10be 0x2154049818f171a)) (q (w 0x111e15f81df0002 0x5ec61782570b35 0x63c1918bdb0e6a 0x6643f0834d020a) (w 0x21542238411082e 0x24c15f81df0002 0x3ec5d6444790b2 0x111c244c5cf02aa))) (q (q (w 0x6643f082bf031e 0x215442c81df0126 0xac411444478002 0xf741a2875b09ea) (w 0x111c431845516fe 0x2004000885509a2 0x24c15f81df032a 0x1562052c859014a)) (q (w 0x299c521850917d6 0x2174275898d15de 0xfc41ae838d069e 0x21545c6885f07de) (w 0x63c24442298002 0x65440081990fc2 0xfc5a480ce8563 0x8a44318455138e)))) (q (q (q (w 0x107406982b10896 0x6643f0818f014a 0x654400800110aa 0x216404982bf03be) (w 0x24e04988591666 0x5c2052c11b0265 0x2c4c4ce40d38636 0x6049800110aa)) (q (w 0xd1c29f836d0bf1 0x77e1ac84708127 0x306a114c60d0c5d 0x124c327864d0b22) (w 0x18d2158c53f0a82 0xa0c5bd8b770c1a 0xac42df85c50b26 0x218432f8865057f))) (q (q (w 0xd1632d88670cc2 0xd763278abf0925 0x124c5bb860d0c95 0xdb62e08abf04fa) (w 0xac41b68593171d 0x218432f88650563 0x216432d88670cc2 0xf7600084df06db)) (q (w 0xd4c1a889ab1089 0x5144bd87b10d3e 0x63c0d388010966 0x138c1a8c81d10b6) (w 0x215442b853310ba 0x2194547845907ea 0x218c21587bf0cae 0xf74212841f0b32))))) (q (q (q (q (w 0x219c32c886106da 0x13e460f44478002 0x17041a8858910ba 0xbd45bd8bfb09c6) (w 0x116432c88610c66 0x218c000865710ca 0x10942cc87bf088e 0xfd4547841f0856)) (q (w 0x219c32c886107ba 0x41b6885510ae 0x111e199863286a3 0x6bc2178b2b16f9) (w 0x44c55b444b89c6 0xe1422384e28913 0x2194225c3dd0896 0x41b688610cba))) (q (q (w 0x181c326448d86a2 0x182c2dc86488aa3 0x1c743b34573951e 0x182c2b9862a8aeb) (w 0x14dc27b4573951e 0x193c353835d0926 0x2a2c1ca885f15c6 0x21940d38801028a)) (q (w 0x1ea4271818f0ae6 0x12341ee841f084a 0xdb442a885706a2 0x19f418243518002) (w 0xdb62c98b7a86bb 0x10541a6860b091d 0x219c15f8425881e 0x198432d886510c2)))) (q (q (q (w 0xafe1a880010cbe 0x215c428883d109d 0x20040d687e1031e 0x218420c84e7034e) (w 0x443383510cb2 0x24a246c2bf10b2 0x123443187a90692 0x195c43088650832)) (q (w 0xd4400088670cb2 0x2c9a049c2bf10b2 0xcc08f448d857e 0xd8c27c84790a3a) (w 0x16645d28b4d0d72 0x19744328413081a 0x106443081ad02ba 0x24c2718001091a))) (q (q (w 0x24e15f885906a2 0x218415fcba1151d 0x196c32c835190b2 0xf74049800110ce) (w 0x198443082b1091b 0x1232158c8590002 0xac415f82b10896 0xd42158c3dd0126)) (q (w 0xac4432865f0cba 0x24e049800107ba 0xd14430842510cd 0x2c9c158c6610cb6) (w 0x219c5db8baa857f 0x104c20c88610cb2 0x216415f840d02ba 0x295443042b18562))))))))) (q (q (q (q (q (q (q (q (w 0x219432f865d10b2 0x600080930562 0x232049c4e90a15 0x51c24b42b1879a) (w 0xcc07781ba857f 0xd461b28478868b 0xf7643783ad10ed 0x15b2212c56b10ed)) (q (w 0x14ac5d8444b89e6 0xe54437448d8a52 0x5240a68672891f 0x52c0a786708927) (w 0x2b1c10c86328b03 0x3c411458f958a 0xbc33f45998022 0x166600585988b97))) (q (q (w 0x1df22e7c3a31315 0xaf432645f982a2 0x128c079849e8c4b 0x19462c385c28c6b) (w 0xf7a33fc3c90771 0xeec5b446ad9352 0xc7c18d85988777 0x5dc072817a8df7)) (q (w 0x93c129864e81cb 0x187630e863e8e37 0x18fe0758a6b1045 0x1cd617782f30b31) (w 0x1d064ac845114dd 0xfba3a3c10d15ad 0x282452f474f8156 0xfc23aac31313ce)))) (q (q (q (w 0x174a3adc3650152 0x2e4c53d475d852e 0xd341e78c148ecf 0x15941b28359106a) (w 0x16d23b7ca27144a 0xd1423c47718ade 0x19e4287477788e2 0x1d04250467985ba)) (q (w 0x11c41b2883512b2 0x256451289bf144a 0x1e761128a368e83 0x259a365c6cb04cd) (w 0x1b023d4c3eb0f46 0x128a360ca65044a 0xb43dfc83500d2 0x11443ffc47907e6))) (q (q (w 0x200651289590e82 0x251c28f8a7b122d 0x110c32986370ae2 0x13144ac8741089e) (w 0x1e74182481d9392 0xc242e887890cfa 0x10dc324864f0bd2 0x25643a0844f11a6)) (q (w 0x221c40e88d7098a 0x28e44e584a3027a 0xd8c4e484f70ede 0xf3c4688801069e) (w 0x114451283f5081e 0x1d04221834d089e 0xfba3b7c4c512b2 0x28943b789450f7e))))) (q (q (q (q (w 0x1dbe4ac874108a2 0x28943b783590ffd 0x1dbe4ac874108a2 0xb84175863311a9) (w 0x175c3c486df05b6 0x234c21b8887052e 0x114441a8955145e 0xe1423c8a31021a)) (q (w 0x1ddc55889c91396 0x110c1d0834d06b2 0x113c2628a25075e 0x1dbc51389590e82) (w 0x1dbc1d78835128a 0x25643a08451144a 0x1dbe1e4842c8e83 0xa8a3cec0ed037d))) (q (q (w 0x179c2ef87bf8582 0x19fe33f83f08fff 0x179a400c44f0bcd 0x207622785df0582) (w 0x179a41ac23d1409 0x2076227881d0546 0x144c28e820d03e1 0x20e61b18478906f)) (q (w 0x233a41ec6e70609 0x18ca422c887044a 0x1b9c1804851870a 0x15b452485648dcf) (w 0x215e14b882690ab 0x143a42dc3630a39 0xd7c1a6485d869e 0x21961b1883690bf)))) (q (q (q (w 0x7760f281dd1409 0x1f0a433c9ed0ba9 0x15bc2b5490784ea 0xcec38b83549263) (w 0x256650585d48e2f 0xb624b3c9a104c5 0x13ec502497d852e 0xd8c28d499d8682)) (q (w 0x27261c08478938f 0x1d424e5c1e30881 0xcdc31747519486 0x1b9e3738268866f) (w 0xbe01780310a39 0x1bca4fac0f508e9 0x2332379c34712ca 0xe041f849fb83c6))) (q (q (w 0x145220ac41516be 0xc341804a198a66 0x1ec5024a1d851a 0x13ac2e9407b80f2) (w 0x177c07a8828940b 0x28962ff88298bc2 0x289e2b383cb0ad9 0x28be05180950f8d)) (q (w 0x27624dec9bd0001 0x27ec4384a318146 0xff435684dc93f7 0x50c40446ad8cc2) (w 0x50c40a4a359106 0x16242b34a37911e 0x29261fe83de9473 0x18c2527c66115cd)))))) (q (q (q (q (q (w 0x1e1432a4631870a 0x3c00587028f0b 0x3c005882694cb 0xf3c2ce4a6d8022) (w 0x1472537c5c10b8a 0x13cc28a4a8389e6 0x184e32786129517 0x2a861ff840b1165)) (q (w 0x2ade25684af1035 0x1faa55ec58913a9 0x152a561c8c7090e 0x2a3c2e24ac79392) (w 0x221c257880495af 0xbc417a800a95b3 0x202c25e88c895bb 0x294c45a4ae1956e))) (q (q (w 0x2b8e275887494a7 0x31c06783d1011d 0x2bfe2f48b7895cf 0x47a4efcae113bd) (w 0xd32570c4751632 0x128a210c421084e 0x139a213c3b302ae 0x5c01e4b0987ea)) (q (w 0xd1c219401786f6 0xd2c216437b8862 0x10ce1fe84da8863 0xce2589c0490265) (w 0xd3258ec209040e 0x2eec5164b25961a 0x14cc2e04b278b0a 0x1ecc38e83de9663)))) (q (q (q (w 0x562599c4c7072a 0x27ac2eb4b4380e2 0x2d3654784de9693 0x18ba5a7c5411729) (w 0x2d663068b5785e2 0xd325adc3950931 0x15c458244298852 0x8942ad4b058cb2)) (q (w 0x2da607a884096c3 0x1d025b5c4f31449 0x14d41a64b6f89be 0x1c40af4b738b0e) (w 0x235c32f890096f3 0x24e457c49b7936e 0xe142a6493989d6 0x177407a82a696f7))) (q (q (w 0xd2c21742a78582 0xe5447a45dd8692 0xa9e153847496ff 0x276c2db848d0b69) (w 0x47409c4b8195f2 0xf4c0464b8b8086 0x5d40bd864f00c6 0x10642158a2e971b)) (q (w 0x177c07687be971f 0x1efe586844508ea 0x29ba20ac3470829 0x64452d4b938a82) (w 0x3c008873894b7 0x2e5617a82f115ba 0x2e6e23883810c65 0x132283c50704cd))))) (q (q (q (q (w 0x30409d4b9d8706 0x1dd452585b4973f 0x18fa525c3fd1256 0x4d409d8029018a) (w 0x31619c8b9f02e2 0x18fe141827d0b31 0x32443683cd07dd 0x213c04880a3153e)) (q (w 0x2e9e2c5864e9743 0x21b41408ac507e1 0x2440518a9f1742 0x21b25d0c84f066a) (w 0x15aa5d4c87907fa 0x2ec643b8bad843a 0x21b25dac1431005 0x213c0518a9f0822))) (q (q (w 0x8741128424976f 0x16dc3bf89a104ca 0xf241e788710cc2 0x213c5db83f509c6) (w 0x166413d8434884b 0x10941a6860f09c6 0x9ac1c285bd10f2 0x147c3178869066a)) (q (w 0x109619886330426 0x16dc0a1894d0efd 0x5ec0cd840b1006 0x9ec1288a9f0f82) (w 0x9ac307846b0b32 0x5dc40144358cc2 0x6245ddc13d0286 0x9442db877f1296)))) (q (q (q (w 0x1f04144819b0816 0x21e4330826b153e 0x159c60a823284a3 0xff42b8886d10ee) (w 0x24ac3ba85b70b62 0x180c43f859f09ee 0x21e433085990c1a 0x94613d8250978f)) (q (w 0x10d41a68539178e 0x21a4196826b10f2 0x18cc109851f0c5e 0x139c43887410662) (w 0xd3221ac335084a 0x10d431f853f0c1e 0x10d619886330c5e 0x88c10f814903b9))) (q (q (w 0x19ec13282670312 0x196c57c87b31322 0x183443a819b10fe 0x14cc54f87c10556) (w 0x208443582870c7e 0x183e427826b10e6 0x4f40a181751005 0x2b344014bc78312)) (q (w 0x21b409a80c5021a 0xcb45e380a31742 0xa241668435109e 0x21c4307821303aa) (w 0xcd421284e70e82 0x21a4198862f0c66 0x21b42e788769793 0x16dc2d883fd0ae2))))))) (q (q (q (q (q (q (w 0x173e33086a313b6 0x21b409e80a30319 0x4d40628171021a 0x66440187e30112) (w 0x21fc2e78bc9032a 0x75430682cd0512 0x152428f832d04d6 0x21e41098435068e)) (q (w 0x139c3a088710c1e 0x18bc3198335084a 0x31642788690662 0x183c06282510b31) (w 0x1094273874110e2 0x18bc319851f0426 0x21a41968331066a 0x62403b8bba818b))) (q (q (w 0x1de347867b016e 0x1f0420580b78f66 0x1662128c65d153e 0x942212c27b0502) (w 0x109431f887904d6 0x10d6271887084a3 0x21a4196833504a2 0x15aa128c0c510fa)) (q (w 0x10d22e7c3c9079e 0xcd4128860f8336 0x1d02128c4250f82 0xa4026463f89c6) (w 0x2f2e081813a9793 0x21b25ebc0a310d9 0x213c04880a307de 0x21e414387c097b3)))) (q (q (q (w 0x2f6e26d843307fe 0x3dc14585e9059d 0x268c0b383030c86 0x2f76189869b1306) (w 0x24405189ad10d9 0x2e7c5e44be78312 0x40c5e5817b026a 0x2c6c3a74be983a6)) (q (w 0x41c5388b788e9f 0x1d3c158817b01ca 0x1f043be886d14d6 0x4f4272887103aa) (w 0xd345d08b988563 0x1f8c09e8199020e 0x31427289bb10e2 0x29c619a863f04a2))) (q (q (w 0x624383809b0ce5 0xf0c203810f0222 0x2a9c4998afd1296 0xd3422c81990caa) (w 0x21e4538817b0112 0x21ac09e82b1050e 0x26ec42788731042 0x9445f487e3090e)) (q (w 0x21c4198832d0c7e 0x31443e833509ca 0x21bc2fc886c8223 0x214251874f0f82) (w 0x41c1a683cd0112 0x121c088817502ee 0xcb41988be90fc6 0x18fc128887d10d2))))) (q (q (q (q (w 0xcd427289bb10e2 0x17cc1ee4107818a 0x1cac5ec886d13ce 0x1a640c48bdb0dca) (w 0x2f740b3869f0e7a 0x193443f84bd0626 0xcb419880f7059a 0x26ec31f8251109e)) (q (w 0x6544348143018a 0x44619a84e510e2 0x43424381350fc5 0x1a7c39e818709b2) (w 0x6540a184bd17ba 0x1ecc33d8bc68563 0x18441a683cb17b2 0xac443f864f0c9a))) (q (q (w 0x41c40181950222 0x21f4434832d0662 0x26ec438863f04a2 0x41e062833509ca) (w 0x50c0838be7109d 0x18fc2728871032a 0x18fc4a88869066a 0x31419a84e51376)) (q (w 0x28c1fe8aa28563 0x121c0cc89ad10da 0x2f45cf88790fc6 0x4f4031808d050e) (w 0xac4401817502f6 0x21f4427832d0662 0x21c431f825103aa 0x31419a84e51376)))) (q (q (q (w 0x1372158c107068e 0xa1c39d887907fa 0x1df40c487c10d3a 0x2445cc43c38146) (w 0x213c1e1886d135a 0x21f424381071376 0x40c3f18199018a 0x18fc12881111006)) (q (w 0xcd427288710562 0x21b405186ac8787 0xa1c05e887903fa 0xe3403381cf011a) (w 0x5440bb886f0946 0x121c0cc83c3027a 0x200c08180ff0fc6 0x41c1a382b10222))) (q (q (w 0x213c19684e510e2 0x754062887d10d2 0x3fe19a863f04a2 0x15bc112838d1761) (w 0x1d0c2da826507be 0xd32083c9db1322 0x278c1e7864d0c22 0x41c57c411183aa)) (q (w 0x9ac14388790cba 0x18fc062887d10d2 0x28c07f83f5066a 0xcd43074107909e) (w 0xf4406a808c83fb 0x4f40a88bbb10de 0x1b2206ac63f1732 0x21dc112826500ee)))))) (q (q (q (q (q (w 0x21fc32b81fd01aa 0x1f0414485bb0c9e 0xcb413580a3020e 0x31443e8869109e) (w 0x18fc12881d503a6 0x1de07f83f5066a 0x7f420c89bb016d 0xcb413587c10512)) (q (w 0x7540e980c510d2 0xfd419a863f04a2 0x2de03b886d01fe 0x193c22c8b8110fd) (w 0x21e4088834d1376 0x105c20d841101ab 0x208443580b7050e 0x21f4196826b10e6))) (q (q (w 0x18fc12882ab018a 0x21b407f83f5066a 0x106c06a40b780ee 0x2a7c5db8287082e) (w 0xfd403b886d016e 0x18fc12882ab01fe 0xcd419680c510fa 0x9ac439882110d6)) (q (w 0x152c1c4813a80ef 0x31612984ee816f 0x2cfa00bc1fb002d 0x444ee40d58992) (w 0x41e32b8bf081ff 0x2ee20fdc65914bd 0x132c4bd41fd8992 0xac6264895684a3)))) (q (q (q (w 0x10ca1e1c1b91339 0xcf438843dd8cc2 0x10ce32c87548823 0x2e4a25ec1d11579) (w 0x197459444ef83a2 0x17ce32b8aa48b77 0x301a2fcc6611675 0x13f4246463f8cba)) (q (w 0x7760d981dc891b 0x292a34cc6590e91 0x1c05746ad8986 0x198456d40ad815a) (w 0x1b962618a48815f 0x1ef21eec4c307b9 0x130c2fc47118992 0x1cbe263872e8bf3))) (q (q (w 0x1b0239ec4cb1641 0x19742ab46c18cb2 0x1ab633086ac8aaf 0x1d2646b81951035) (w 0x1d3e58686190bc1 0x5623aac02d1781 0x142a3bec0070012 0xeb425147bd89d6)) (q (w 0x16761a3859c909f 0x152a4a8c51f14dd 0xe3c2a6454b8b3a 0x1cc119459d8a2a) (w 0x156a4abc5670aca 0x22aa4bdc6811672 0x167a4cec7cb0802 0x23f24eec567144e))))) (q (q (q (q (w 0x23ca524c8e90a42 0x1c32525c8e50a42 0x297e005800f0022 0x157a3b8c9db0ee1) (w 0x17a42f24a71872a 0x2a8e23384748bcb 0x23a027c389009d 0x184c23b4aa587a6)) (q (w 0x17ac53246138b26 0x3c008870d130e 0x440e04abd8016 0x6ea56dc00b001e) (w 0x119c30b41bb8022 0x2c8629086228c2f 0x19ca594c44f1631 0x18ba0a0c141027e))) (q (q (w 0x94c2b34b398c16 0x152c5374b3b93ba 0x195c57a81068a97 0x125c57f864295eb) (w 0x24ac5a587a115ff 0x14ec3194b3f8f66 0xbd43164b7985ea 0x2e4e14b82da9703)) (q (w 0x18b45c082f115b5 0x1ecc38e83e29703 0x2e7e26487ea9733 0x1fca5d0c4cb0fd1) (w 0x443ef4bb18ada 0x19325dbc00b001e 0x219c1834ab5956a 0x128c24f813d086e)))) (q (q (q (w 0x3c005873890cf 0x2c0de4bb98022 0x2c4164bbb8022 0x21b25e0c011001e) (w 0x17025e3c8af03c6 0x18ca5ecc62d0c8e 0x16443274bdb8a82 0x182c5f3c34d17bb)) (q (w 0x164459c834c97d3 0x18cc29f8be90c96 0x2fae0a1880a97d3 0x174a5f6c1890562) (w 0xa5c2758b610ec6 0x2fc629980368ec7 0x1e0e2e9878304c5 0x2fd62e9851f17f9))) (q (q (w 0x78c49b89eb0a16 0x1c0437586e909d6 0xa5c1128bf10602 0xc245118bb916ee) (w 0x269453281bd14da 0x3c0058adb01fe 0x2fa418e83210022 0x2fa418e83210b32)) (q (w 0x30064f586a097f7 0x22ea51dc2251475 0x2faa601c8ab072a 0x15045ec4beb82a2) (w 0x2f665f48bfb0506 0xb62325c6290c95 0x29160f18b61148a 0x19325f4c32b17b1)))))))) (q (q (q (q (q (q (w 0x2fa65f48bd90c52 0x29121b6c36d17b1 0x29b4522c29709d6 0x2fa41b680370e02) (w 0x2c5dc89a50e06 0x2b6c00780ff0022 0x15bc2c285930b32 0x2f6417a82f105c2)) (q (w 0xf0422f8b9686db 0x174c1b982010a62 0x142c287855f0bae 0x13ac1128a4504c6) (w 0x1b6c3b289371322 0xa5c16c86d71416 0x288c5ca4a4583c6 0x26945328a6d148a))) (q (q (w 0x6f437f86f90e02 0xb8430d85a1037e 0xbc417a8adb0b32 0xbd4178800b17b2) (w 0xbc417a800f17b2 0xbd4178801117b2 0xbd456d8bf117b2 0xbc45bb8bd905e2)) (q (w 0x11da37ccbd905ea 0x9f45ec85c10c52 0xdb61b686f90642 0x21da23bc1e31501) (w 0x262237cc869044a 0x2a0600780110016 0x5ec0ba80630119 0x2dde32f8932811b)))) (q (q (q (w 0x1f2a5cac1451009 0x4a5cbc1970332 0x2c3804bd9801e 0x29925f4c00f0022) (w 0x78c4e84a658022 0x1f0c4458113012a 0xe342ae4bfb8fca 0x1952609c56f180f)) (q (w 0x10742e2496792ce 0x307e1bf8902983b 0x24a2611c44f0941 0x2be2494c3dd0146) (w 0x15441a4c2d8cb2 0x296a131c26704c6 0x1e7423a48358286 0xf4e1e9859e9867))) (q (q (w 0x14040fc82b50391 0x46c08e81bc986b 0x30ee05188aa9873 0x256c43b81e311c9) (w 0x15c45b04c3d84ce 0x310600682a2987f 0x310e12b82530199 0x31160a880950311)) (q (w 0x2d1a623c4b50da9 0x12d43834b478806 0x120c5744c498972 0x311e25c8c4695d3) (w 0x7aa625c74b03ad 0x187426b401f803e 0xba417286748c3b 0x14840f1850a989b))))) (q (q (q (q (w 0x314604883f0989f 0x156a5d1c0911745 0xeb431a4c538eca 0x315e103803698ab) (w 0x2c6a62cc3af0689 0xebc1f74b1b875a 0x116c19f4c5b814e 0x31760a68662867f)) (q (w 0x30b262fc5330c59 0xfc2630c57118a6 0x318e20c85c50a22 0x1952632c42b0b85) (w 0x147c4f9435d86ba 0x161c1d1856a93e7 0x161c1d3856a98cf 0x31ae20d84e698d3))) (q (q (w 0x2bfe4d189ab15fd 0x31b618289850319 0x198a5abc60316ad 0x12b43c34c6f822e) (w 0x1e1e32d84c502a2 0x17f2638c4af057d 0x17a45e145fd88be 0x31ce2ff864c9787)) (q (w 0x142c28783730a61 0x31d62b78b608a63 0xb6263bc2871839 0xb7a63cc2e903b6) (w 0x317263dc2690306 0x76c3408c5d8292 0x287463d831103c2 0x1b7c4d08b110602)))) (q (q (q (w 0x31ba50ec6550cfa 0x13b42984c6f822a 0x7840ed899a98fb 0x135a63fc21f0446) (w 0x8943c24c818906 0x1a0435584408f0b 0x321621584e69907 0x11042e985fd0bad)) (q (w 0x1a0433a86ab0f1e 0x11042f785d28bfb 0x19c23c7c74b0392 0x1932643c09f0136) (w 0xddc2974c898c0a 0x90412285b50b62 0x14be2c285c286ef 0x2bfa2d8c95304c9))) (q (q (w 0x128a645c4ad02a2 0x322a646c56d00de 0x15aa4cac151132a 0x309a645c24704a6) (w 0x309e2e185c50b2a 0x309c214c4230851 0x32461128300991f 0x188c31384630bf5)) (q (w 0x17ee5e8858288c7 0xac2313c38d07d9 0xec05c4bd18146 0x324e2a1834c8077) (w 0x290264ac85109bd 0x2e8c2ae4a41872a 0x325e0d584e29747 0x20f6112883d12b5)))))) (q (q (q (q (q (w 0x206a64cc08702f5 0x2a6c14f4c9b8bd6 0x240425688c6853f 0x32761a7851a9537) (w 0x54e335869702a5 0x1a5e0c5895304d1 0xa7e0db80db053d 0x190a0bcc06502f1)) (q (w 0x2543dc4c9f895a 0xe261c4804c9943 0x2a843e383fd0fa5 0x328e32c88d09543) (w 0x17124dac4ad1369 0xa1620e8541050a 0x2eea652c0a30315 0x5043834bbb801e))) (q (q (w 0x1dee3bd85b68283 0x1f224cfc1e3133d 0x2732653c7d9095a 0x12dc38349cd88d6) (w 0xa2c58744b78976 0x32a629986328977 0x1262655c21d04d1 0x2bbc5ff89ab077a)) (q (w 0x21c0bb4cad8956 0x32c602380c6995f 0x2f66005801117b1 0x32ce003800902bd) (w 0x5ca65ac15110d1 0xc9c6574cb78112 0x32ee08181309973 0xc96081832502e9)))) (q (q (q (w 0x32f60ab81551059 0x46250bca1711e5 0x40c09a41198d26 0x280650082de8d27) (w 0x2c3a65fc07f0191 0x300c4674cc1852e 0x330e02381309807 0x125a640c3fb1901)) (q (w 0x22ca28cc4990a32 0x1c22662c8b10ae2 0x331e007800b0022 0x3c00580110e09) (w 0x237445089349993 0x9545374935907e 0x12b44604ccb8b82 0xfd40664ccd91ea))) (q (q (w 0x33464e98318999f 0x2c2a316c6030c59 0xe0c09c4b0b844a 0x91e1238bba99a7) (w 0x6544024cd58426 0x33660f187bc99af 0x23ca66dc3210c25 0x337647a88ef06da)) (q (w 0x31164468c450fa1 0x2b6a66fc27d15b5 0x14ec670c321063a 0x6540cd87b899c7) (w 0x339e0f8859c99cb 0x2064674c14313cd 0x1f0a675c8931202 0x196c47d4ced8336))))) (q (q (q (w 0x8944774cef8cc2 0x7541444cf1911e 0x28c4414cf383a6 0x1b9e11286e699eb) (w 0x1f1a483c907111d 0x94267bc8b304ea 0x6545664cf98286 0x2ed65da886899f7)) (q (w 0x1ee267ec1931019 0x9d467fc7c30286 0x31144604d01946e 0x340e0cd8786988b) (w 0x44007800b1061 0x6640ca87da9a0b 0x34262c2878a9a0f 0x342e46381511125))) (q (w 0x2aaa243c4871125 0x1f0a686c44b049a 0x121c3f24d0f812a 0x9ec1438cc8890f) (w 0x1a23 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770094),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,1188999232510689289),(15,10847144907794660253719),(18,127242025229758921382625287),(23,127008760782983),(27,127558852821160),(29,673463562581079987266189926414),(39,1049431082355728518),(47,126033247002113479417102347),(59,1450038),(61,16616688715103144019930474951534026758),(70,61662153550824910076674192),(73,1612413468148555814),(82,720660062952120456),(86,13825605775),(87,13577312604388663763017),(91,614088687900872197106937569428),(98,130307833077937),(105,6678442016945235722380),(106,1558296054712582203),(111,114363101438023),(112,127242468005662085500534803),(114,846764701413171340),(127,98968060395688),(128,15200693644017212915800),(131,14020088512500852293692),(136,8855504623404659998901),(140,14462490561363849658374),(160,2028448957264014187361745726824454),(169,1825580289944514897476308764278790),(173,14631010459),(174,123709286916303),(188,6936745973573070520459),(194,36572035410388215885144078),(216,80273610948643),(221,6641602578041531351174),(222,94018043199622),(223,98416089710726),(224,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(235,194621209362531),(238,2089335797133173826439968242941962),(239,14094557385),(243,9298244509318241714379),(244,1058460275534569670),(245,10847144907794660253702),(246,10847144912192706764806),(248,11275657350),(249,15436406918),(253,14020088508102268911676),(254,1558314196654506013),(263,1085495067505270953),(275,2170465435547780508135207559380998),(276,139104932528309),(277,127558852821199),(278,10994736874783114616842),(279,10994736881380184383498),(281,11544125578),(282,15704883371),(283,15704875146),(291,98967926169768),(293,53199119357155448965939336),(296,1288072926284955665),(305,3367548648892260790728930442054176270729756678),(322,1121528812259319953),(334,11289920813158069854226),(335,282270278373146871828672757766),(337,12081062034),(338,16241819827),(339,16443138198),(340,16241811602),(344,1288079525166710798),(348,127243722429311588778786836),(351,104575551798932480008347677),(394,1085470876638642321),(402,9334867740801054752921),(411,136905573769377),(415,1522279352187379730),(417,132505379938511),(418,116009685147786),(424,13892763783),(426,1468216364308684806),(427,1468229558448218118),(430,4722789854223926640666),(438,16980582641),(443,7464818089662154145019176805572648),(445,1080987069898670224),(452,1049431081818857606),(455,127008761258150),(456,1139539913509396685),(461,12175256455500821782538),(462,12175328513094859710474),(463,12175328519691929477130),(475,1053962723422486732),(477,4192714342501109059612010883309064809450373186),(481,29922832695026112912244742),(489,1135039063398908045),(494,12987016787981905813536),(508,13355924648406880313355),(520,262473514573395310948597170186),(522,9298244509316563935374),(528,123709286916241),(530,98967925956662),(531,129207314391179),(532,132505379938449),(536,8265100726655300206736),(537,309519165923766777377276010522),(538,10738204726),(543,1522266157712302098),(544,194620672491619),(547,16712007841),(549,1094503917571096746),(554,133605360902291),(561,7627107077052457967525339045756980),(569,1135043461982527668),(571,31435871654542306642878486),(579,1116976276981882938),(580,28411823044005510519136270),(582,2535600816102142132265419658395682),(583,981843547941068854),(585,15089733922307694616582),(603,123314123386407213708361757),(605,6604510890821396422682),(606,9150670557278186635437),(630,194621209395299),(631,9298280541963685331113),(632,1288082823433101326),(634,15705358563),(635,16242229475),(636,16242262243),(642,130306356682952),(643,91277773661069779199713294),(652,470969905499491962500187657180306317983750),(662,7627077366491404415415201427030088),(663,1139543212648169648),(664,891425031574052344718489354278),(677,5111781311226231937892171847663784),(680,139104529907893),(681,1135044011537080521),(683,4103505916690493054526937070523963172245274690),(697,1139547611097473233),(698,2974031),(699,136904701657289),(700,15503376519),(703,4722888963654916227154),(704,14942272563556993163270),(705,13429788193594314162220),(711,136902553567369),(716,98967590600758),(718,9150666051479267508390),(728,1292559484488859662),(733,4464634545523806421080),(739,15101198481),(741,11879637135),(742,940873120095320660024565923891),(743,129206643695786),(750,1080981022584717456),(754,1094498968359288949),(760,15503999183),(761,4612231017210527285304),(762,76171477315286115515269330),(764,508960090381549647),(765,2515296122368525333366585419956258),(766,4125806661722910743014263376384913609589063714),(775,87964554371089),(777,76473708765689468830515373),(779,1135041812513841332),(782,517287686348098951613963343134660257087568),(783,5111781311226121239401238533570702),(786,139104596959411),(787,936862535235256395),(790,1121529913448792245),(792,1121530461661241528),(794,14698496147),(799,113652604392412726822567977),(805,9335174027362258354361),(808,1085496716772876464),(810,28992077918),(817,14351864145614343323654),(818,2941243),(819,14499438098204019736582),(820,297135835857880420980431011864),(821,14647012050793696149510),(822,128451098641342737766514699),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,31133455732197912253612054),(829,3514655),(830,3547451),(831,70730204160228680669446282),(832,14315123789751604543522),(834,14499591230488700059682),(835,14647165183078376472610),(836,12685041810),(838,3481873),(839,3514641),(840,14794739135668052885538),(841,6789217058629136621718),(842,3449113),(843,28411490944058791521599502),(844,106696890622551815101317200),(845,3416349),(846,3383583),(850,14315123807345938333762),(851,8707921672962785788108),(852,1058459725644046478),(853,3187043),(854,9334899240155895947312),(855,1228871),(856,14647165200672710262850),(857,120406859243667),(860,15503843475),(863,1612416766616059942),(864,309519165923712734181814820878),(867,20335034462),(869,316946806048744545341571121166),(871,282280554095039643588122443794),(872,1135006073687965820),(874,14942313105852063088706),(876,16926990832651539952484374),(879,3547447),(882,12322934001327489499150),(883,32340979549720044529565710),(887,13872496542762679066649),(889,1053962173465305238),(892,128646484713515),(893,103915124400182),(894,2028448957264014187361744988487686),(895,80273610948709),(896,1035908187906162790),(897,1089951383434608754),(898,1080944184179867760),(899,15052993570294320398402),(900,702641815480746012),(902,1116972981198831736),(904,3394610777814538043406),(907,30226244894692669781499910),(909,16979992749),(910,3514703),(912,3187027),(915,930969599633468175430514532391),(916,3514721),(917,3383643),(918,2842911),(919,4722848418613416312911),(920,1121528814205984976),(922,101716369547318),(924,1053922586415644778),(926,4169319985712596197393),(927,1044962120431968425),(928,1835103),(929,3481935),(930,15503868111),(931,1950141655537868850),(932,1135030261869674529),(935,9298276039463032750258),(936,2974055),(937,4722789871818260496410),(938,14094033031),(941,114363102011527),(942,13651113095330338922551),(944,2973999),(945,287236849716500806075570118703),(946,3481963),(947,76171514204273412018962632),(951,8265082710607321956496),(952,15680799886141133815856),(953,1090000867430719627),(955,13288923274),(957,4722875446808451612720),(958,10470252679),(960,113813010628743),(961,287236849347309189185243791398),(962,38689574254271261716135983),(963,37782510941179011878092822),(965,132506990731433),(967,549957784193497929607120731413282958934050),(968,563003285842886688),(970,316950433453554850310979813432),(971,13872496542763753201752),(972,563003285842821152),(974,98416425255046),(975,1135041812513849533),(977,132505044336841),(978,8892389116998885998797),(980,1085484072322023622),(981,129758143275051),(982,16308682899),(983,2596388618048186500223332623056913),(984,2951834874649145196561),(985,28723642462),(986,2951834874648943869969),(990,13208386729564038815782),(991,16309305557),(1007,684627416971264024),(1023,133605831098514),(1024,133605831172274),(1038,133605831172242),(1039,1121529913650503881),(1041,80273610948662),(1043,80273610948666),(1044,136905574211810),(1046,927821796849270862),(1048,981864992377716826),(1050,10551960980966120595481),(1051,127008761233542),(1052,15503843478),(1054,32340979549718945017839630),(1056,14094327955),(1058,1053965464549842987),(1060,16980541601),(1062,139104933011640),(1063,129207314800794),(1064,136903225057464),(1066,129207784521866),(1067,5387070839946763231283),(1069,127008761307302),(1070,1612398074918617126),(1071,127007821758663),(1074,127008761307270),(1075,66196141630987508627423274),(1153,16309248198),(1154,1008885488952279089),(1155,1080943079298834479),(1156,139101979771053),(1157,113813011112078),(1158,1720391),(1159,1360113478899417105),(1160,3383655),(1161,936862535235272838),(1162,2941231),(1163,9150621011627119288416),(1164,1288079525166710806),(1165,94017909022854),(1166,1121529914053189863),(1167,3449209),(1168,123151745507355),(1169,1094503917638443206),(1170,126458467762203),(1171,2892063),(1172,279803768798023857341666164758),(1173,27717009502),(1174,4722911482202540408888),(1175,1139543212648112304),(1176,129206173646957),(1177,4722803383716452892704),(1178,594245071879327059109264850984),(1179,3481959),(1180,38689869460746878073749542),(1181,1035907085977903119),(1182,4722911475605470642232),(1183,129207314825423),(1184,9150666051479267770566),(1185,16309248202),(1186,13960339591),(1187,316946806196426614562297086022),(1188,116562259992721),(1189,3547423),(1190,1950110317845626894),(1191,11142297321521979711530),(1192,9298244509314483322985),(1193,2482463),(1194,13288808583),(1195,129758144512172),(1196,1878064824006098994),(1197,11142315338119512449038),(1198,932354533937168400),(1199,981898531575742554),(1200,1135043461982617785),(1201,14020088512500382261301),(1202,14027399318),(1203,4722789847626051567654),(1204,72846340956976084891861126),(1205,1364642366287462414),(1206,14295441555),(1207,12416606354),(1208,129207314825421),(1209,1139543212648366288),(1210,1139498677192310924),(1211,1843353),(1212,103914385932346),(1213,492747810991224017340240771176099479879714),(1214,11437499272096421175334),(1215,2892123),(1216,2842939),(1217,3416379),(1218,2580767),(1219,1134987379708313724),(1220,1008886590141939808),(1221,127007553347786),(1222,28186771550),(1223,120410416455834),(1224,3481903),(1225,1396217593001721878),(1226,69292378558581835830669463462978486331),(1227,1292563883072208918),(1228,2547999),(1229,16616688732438838669006218255830958086),(1230,8265069165717538734161),(1231,38689426680315922522431502),(1232,3547439),(1233,3416445),(1234,1139547611231699122),(1235,1094504467595583658),(1236,2892111),(1237,3416411),(1238,114363102470286),(1239,9298172437973059895374),(1240,139104933011688),(1241,2744607),(1242,38690238436157450376405052),(1243,138555109933185),(1244,136355549806721),(1245,136354475286582),(1246,1687598),(1247,120410617798795),(1248,136354072559711),(1249,13208413754460270542886),(1250,136353267253343),(1251,127558852665510),(1252,15638012054),(1253,13060772240176380764199),(1254,134702188167317),(1255,1117019166458519654),(1256,28411527860064937077555214),(1257,12765709902292852490266),(1258,9150670557827942449320),(1259,126454307012635),(1260,576512431497592846),(1261,3481969),(1262,9298240006267967209642),(1263,1135030266030686301),(1264,129206173802669),(1265,1135039063399211180),(1266,1080987070167130256),(1267,94905289007684416478355482),(1268,136351858401432),(1269,3449203),(1270,3039547),(1271,6494024117452704669832),(1272,3383667),(1273,132502963200105),(1274,12013715603),(1275,120410819051670),(1276,1035947767102824487),(1277,1035951066040360999),(1278,1400683263504826418),(1279,113812742193233),(1280,16624574905800796888285198),(1281,6383294111765882896523),(1282,13651113095330943262770),(1283,12765822490634336559130),(1284,3121467),(1285,3416435),(1286,35063091961344752762634262),(1287,11142315338119445266446),(1288,936862532081139847),(1289,13651153631026661179442),(1290,1843357),(1291,136355146301483),(1292,1121528813870399654),(1293,11585073224686030372890),(1294,174245343079428345645767602044337928880162),(1295,1058466322848465038),(1296,129207784038539),(1297,1139543212648317098),(1298,139104933011682),(1299,129207784546474),(1300,16980476021),(1301,16980541501),(1302,139104597450987),(1303,113259361722383),(1304,4722789864668481716246),(1305,115462009725075),(1306,113260167282715),(1307,131951865233435),(1308,1085496717980573866),(1309,32644945066126123295170586),(1310,16980476085),(1311,11585073225236054728730),(1312,109411771653779054783848495),(1313,3416427),(1314,163354646046384696539016463816118745096239),(1315,6235720152578331345032),(1316,9150675058121249792105),(1317,9150639029324163661929),(1318,1044962122311188519),(1319,13577312604388730871887),(1320,1085496717980852429),(1321,9298248997517256466510),(1322,16175079631),(1323,1058466323049865370),(1324,139104932765884),(1325,10551960978765352484889),(1326,7416487435123968778406),(1327,1116991675178483832),(1328,123708951322774),(1329,133605361270938),(1330,1089970077414260850),(1331,3449191),(1332,127007486197902),(1333,114363102093451),(1334,98967590600762),(1335,9298244509318241452204),(1336,13355924648408021327914),(1337,16712007833),(1338,9150670557827942711496),(1339,120410147610774),(1340,115462614106247),(1341,1135044011537268948),(1342,10403102867),(1343,115462748365003),(1344,1008905284121591904),(1345,1094503917571063974),(1346,139103992914077),(1347,16711614569),(1348,1121530463741853896),(1349,1094503917638443174),(1350,9298240006267967512778),(1351,132506252378321),(1352,136905573728361),(1353,106389641527148872540094481),(1354,932353984919879819),(1355,16309248150),(1356,129207314784410),(1357,9298276025712023183453),(1358,16712106153),(1359,9664118799),(1360,1080977169931051089),(1361,16443416726),(1362,1067447680156934282),(1363,4722803383716721393696),(1364,132506990280809),(1365,1094504467595583690),(1366,563003285842837578),(1367,133055538430150),(1368,127007620407462),(1369,1099011915513651410),(1370,16980541613),(1371,1134992874514653275),(1372,139104933011692),(1373,1139539912569716924),(1374,76171477310752275358351477),(1375,132506990739625),(1376,76473708761179823231574216),(1377,9150566928848098377817),(1378,109412682498185),(1379,1117020816128934038),(1380,1121528813870252208),(1381,133056410894537),(1382,10551960980964577091606),(1383,7785453852792479875210),(1384,702645114417455128),(1385,262466865186225991416331452422),(1386,133055538389193),(1387,1085495068646342832),(1388,1008892084679827514),(1389,124806650757288),(1390,136901614207111),(1391,1292563883072307222),(1392,14094106770),(1393,1035891143395270710),(1394,126457931743432),(1395,435806883542358030672054009992),(1396,871548477747684348346489184288),(1397,16711360617),(1398,4722789871266356789270),(1399,27918336094),(1400,38690238350587407785787421),(1401,38690238422652149052342320),(1402,4612231017210527318076),(1403,4722929496601989464156),(1404,28455207006),(1405,15200693646216236204092),(1406,576512431497625622),(1407,69290938346567771454956415572857290778),(1408,136905574195431),(1409,1720343),(1410,4612194984016132948048),(1411,1843281),(1412,15100805201),(1413,11585037213481465954351),(1414,133605831123122),(1415,4722789854223926706202),(1416,4722789853673566847002),(1417,7416311777694326096017),(1418,14630510638),(1419,4722789852024635015190),(1420,1720455),(1421,1058466322915647623),(1422,103365435777184),(1423,932356186828890247),(1424,113643749955257346237980728),(1425,1950088878576943126),(1426,1094498967956816050),(1427,139104396075189),(1428,16309248135),(1429,15906644173),(1430,94909679945351480543248443),(1431,1896072624640639046),(1432,1121528814205984944),(1433,4722848418062922276878),(1434,13208413754460270772294),(1435,136904701657257),(1436,139104932765880),(1437,9298240006267967250602),(1438,130306826453197),(1439,4929066279031579845472555744329754),(1440,8634058125577939419334),(1441,111610900471954),(1442,139104530219221),(1443,111225898334040836526579789),(1444,1896078671618916402),(1445,3514715),(1446,16175079636),(1447,16712081577),(1448,1139544310682984601),(1449,139104530301141),(1450,15101173963),(1451,16712097973),(1452,16980582581),(1453,104576031423286146071388186),(1454,14094483479),(1455,9298244509318241714380),(1456,13355929156955920621615),(1457,1765467133854670854),(1458,1058460275534053515),(1459,1139544862251368652),(1460,1466515),(1461,1139547611231772903),(1462,1121529914053157077),(1463,1704031),(1464,1622039),(1465,8892398125847945208020),(1466,936862535503929483),(1467,4464548966684519170080),(1468,16711999657),(1469,1117024664621293736),(1470,16980476065),(1471,9298212923638247186507),(1472,1121530463204958380),(1473,9335137998015416770772),(1474,14698102867),(1475,120410617815245),(1476,113643749955257345633607705),(1477,828755250907390087),(1478,76471494841104117466824848),(1479,1085491219280551951),(1480,1228883),(1481,11437499272096421175318),(1482,85768014348315),(1483,123154966257689),(1484,4722789864670293966862),(1485,136903292166328),(1486,896308694488260742),(1487,119856968753176),(1488,113259898986520),(1489,109415461452963107158966287),(1490,1139547611030405333),(1491,139103993176252),(1492,1080977166776803382),(1493,9335174029561348849864),(1494,129758144315435),(1495,679959),(1496,8338838141910135947288),(1497,13208386729564038815814),(1498,10469425179),(1499,810742502202212376),(1500,1053941280395296874),(1501,98967590625448),(1502,1139547061408858324),(1503,64080005226082965445083276),(1504,927840490828922958),(1505,1666466566462398514),(1506,1622099),(1507,1035941169227751463),(1508,900812294585450633),(1509,6789217058629136621704),(1510,16980476061),(1511,139104395829405),(1512,10551947481162623344672),(1513,16980541597),(1514,16979828853),(1515,113253321924623),(1516,810742502202146832),(1517,136905372401833),(1518,139104395829436),(1519,111838108835827811588194388),(1520,9335169527060629192909),(1521,14698102859),(1522,64079857652130375701569672),(1523,1139543211104600252),(1524,1035926881885814886),(1525,119857236893723),(1526,86446239585475346231984142),(1527,16309198998),(1528,1121528813870399656),(1529,136903493353653),(1530,111834825621627466419028018),(1531,1085496717980950733),(1532,8597011493599558443158),(1533,4665330586136624708362962993537056),(1534,136904768422005),(1535,4722803383716721328160),(1536,3039519),(1537,8634085152673193787467),(1538,13577853074278777233516),(1539,1630414672786972714),(1540,6789163015433339715729),(1541,132506655146185),(1542,932356186828841099),(1543,15503794326),(1544,851274898848587915),(1545,1630433370859986986),(1546,1058470171206344843),(1547,132506990485680),(1548,134704336044232),(1549,1139547611365736648),(1550,1085495067438088337),(1551,133605361328329),(1552,11544125595),(1553,16309248154),(1554,1139544861915447469),(1555,9187564032779745624237),(1556,9298280542513911201996),(1557,1135044011537342665),(1558,233104854622302),(1559,1103511116020621519),(1560,9335169527061300281544),(1561,115460734533766),(1562,14905496164052754554914),(1563,9039958558841304105164),(1564,94018513068170),(1565,1008919572671488015),(1566,91282533492991351870316558),(1567,109412398870107956040917039),(1568,12081062027),(1569,8744693534779314937998),(1570,708172432675113965813150113824),(1571,122408351372412926619615298),(1572,123315045737123898500644930),(1573,222109000056931),(1574,123617129618052973334986786),(1575,108203325476538538166509615),(1576,114363102445583),(1577,1914089222441812010),(1578,129207314800787),(1579,1044962122311016615),(1580,8080624277619236724887),(1581,986402681496150155),(1582,14351864159359312551942),(1583,1121530463808970936),(1584,4612194984015730294826),(1585,72846304049984285953097870),(1586,1085497267669303441),(1587,1085496716705767594),(1588,1085496717511073962),(1589,123708950970513),(1590,28411970635968100255842318),(1591,14351864157160289263626),(1592,104575662488404121520398365),(1593,139104933011644),(1594,13356510121307851415599),(1595,132506722099345),(1596,11437526291494759424041),(1597,767614100285683728870908674075),(1598,59822521789457141373682874577469112358),(1599,2028404386284037923464322595741730),(1600,871548477747684348347361648713),(1601,262474119626695491017844785186),(1602,132506251952273),(1603,14942159963120948363279),(1604,139104530112700),(1605,129206173704365),(1606,1058470171944501387),(1607,9187564032777598115985),(1608,11585037196439035723823),(1609,1085495617529675945),(1610,136904298799288),(1611,15100747921),(1612,6936754982421794029713),(1613,9297861641219789971484),(1614,127558852329543),(1615,114852675792886372848328764),(1616,702640709861343247),(1617,1080987064529297504),(1618,10551960991960700026902),(1619,9298140877039728304144),(1620,136905372786872),(1621,1360181098864492558),(1622,38689205319406831163146266),(1623,6936754982421794078865),(1624,53198971783200660266270860),(1625,14631002247),(1626,6107349019),(1627,7563885732483294199953),(1628,9334831712004035788945),(1629,55617266144289887205113992),(1630,8080601732130087682126),(1631,62870046285209169762017416),(1632,38689869402176441069002778),(1633,55616823422429918951276689),(1634,8855491110951476633678),(1635,810742502202245148),(1636,1080962878159519856),(1637,9298244509318241558704),(1638,9298212975316300472413),(1639,6493974569610265067601),(1640,57495520299320238845096499909224529946),(1641,7416487435122894905494),(1642,128105185681579),(1643,85768417001505),(1644,108203104088588605979025455),(1645,9335169527061702672557),(1646,1053910490579599466),(1647,1085492316847087784),(1648,139103456174248),(1649,9335174025712857014461),(1650,85771571437601),(1651,9150666051479267508358),(1652,11585118287070851620893),(1653,94909975115740017377239087),(1654,79171347234849),(1655,138554572284001),(1656,1080992560945946667),(1657,131953543487632),(1658,113253590360079),(1659,8855364976073895190575),(1660,10551893426970166534161),(1661,10551974511006724628502),(1662,1008892084880678929),(1663,85771570864144),(1664,8855139796090580492315),(1665,37782510941179011878010897),(1666,981883686357368922),(1667,85772108308513),(1668,1139543212648358057),(1669,136354072559643),(1670,1094503917571096749),(1671,79168729899023),(1672,810745250981224560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208675 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344e0cd81990f6d 0x345645480990f91 0x1f2468a827504cd 0x33143224d159186) (w 0x9ec19c4d179172 0xc6c5324d198346 0x34761d688549a37 0x347e18f831b1a09)) (q (w 0x2bf2690c0ff1349 0xeea691ca31146a 0x75466d43bb88ca 0x336e2c2895688cb) (w 0x15aa692c3fd1265 0xc7c68c4d2793c6 0x22540a888c89a33 0x1f240a887c29a53))) (q (q (w 0x34ae0c58187012a 0x23ca608c31f1821 0xffc3ea4ceb99d6 0x89447a4d2d916a) (w 0xec46064d2f912a 0x2b2c62c898a981b 0x8ac4a08b7b0e8a 0x2aba5bdc59d06c6)) (q (w 0x31661b1874508ce 0x6ee007800b0375 0x28c67a81511151 0x3092698c18b030e) (w 0x148449e4c258642 0x18542cb8c369a67 0x221261bc64d0c9e 0xe2c1a64ad995b2)))) (q (q (q (w 0x2a8e55186149a6b 0x29ba69bc1a302e9 0x7441418a6f8a6e 0x100c20383ba9a73) (w 0x2ddc55385bb0f26 0xce21ddc5211256 0x22125bbc19f1822 0x1dea69dc805028a)) (q (w 0x2464405477b8a42 0x15c457b4d3d959a 0x35060de856c9a7f 0x1c124b5c96b04c9) (w 0x34ce380870d1a66 0x350e3eb8099116d 0x2a92027c219009d 0x95c1e94aa584ae))) (q (q (w 0x30d60d98c3487a7 0x31c2688c2811a21 0x131467d4c718982 0x11961b68464898b) (w 0x2ba25a3c659168d 0x197c6404ae98986 0x184e0ea86129903 0x138a63fc1b718fd)) (q (w 0x13fc2fd4cfb833a 0x24a626189288bf7 0x266a0e1c1c306ed 0x196c4da4377836e) (w 0x26d62658a309337 0x1872518c4c71731 0x13044ca461d8cbe 0x2ba632f8ae8932b))))) (q (q (q (q (w 0x327a261c4c31901 0x131c5ad4b998cb6 0x32063028b6696b7 0x323a579c65915e5) (w 0x13044cd427f84fe 0x131e26385188983 0x10c228cc65b1329 0x9345dd44318692)) (q (w 0x26562b888ce849b 0x185426f8c2f0bb9 0xc4c41e499b8c9a 0x33c413a87d0907b) (w 0x65c3dc4c8f844a 0x35160c8881a993f 0x2a026a3c1911029 0x6445664d498636))) (q (q (w 0x353618d83389a97 0x2b465688191193d 0x327e3d9867b17d9 0x27526a7c25513b9) (w 0x33f43e5454b8a96 0x102436a4ce599ca 0x33f66a387f48813 0x8e28580230e2d)) (q (w 0x2dc26a3c1911019 0x1c3c1aa4b71869e 0x101620284089aa3 0x216c41c820d16f5) (w 0x50c181420d8456 0x9d43ea44098626 0x224467488f096f7 0xc0f64ce9902e)))) (q (q (q (w 0x6dc34286cf0d6a 0x13ec27f8b608007 0x90415781f70006 0x256c585830504d2) (w 0x260c5218991044a 0x2f440a8869f0d46 0x66c54940038146 0x7de140833883db)) (q (w 0x22a2342c1bd13b9 0x2d92367c88315da 0x6740984a93814e 0x11142f14b6581f6) (w 0x35560ce81709aa7 0x4343d98b4b140d 0x1cc5ba4a0795fa 0x2b06560834c96eb))) (q (q (w 0x336c51182490c25 0x6fc511874e8c27 0x6fe0e081bd039e 0xfac1a383cb14e9) (w 0xdbc2864b419682 0x288c1248cda9aaf 0x189616086249ab3 0x316a6adc2cd1545)) (q (w 0x2cac3274c5b883a 0x1d045a6834d0ece 0x132426588a88ecf 0x21541b384f69abb) (w 0xd9e00383ad143e 0x22ca6afc4cb115d 0x132445f4d618996 0x359626488c89ac7)))))) (q (q (q (q (q (w 0x22e26b3c4cb1059 0x13244184d698996 0x35b626488c29ad7 0xfc26b7c6051aa5) (w 0x18045444d7180da 0x35d65f7815c9ae7 0x230253fca7f093d 0x13243e44d778992)) (q (w 0x75412a8c369af3 0xedc2218bbd0b36 0xea424f4be197c2 0x35ee26588b4986f) (w 0x2b926bec4cb1161 0x13244624d7f8886 0x2e940ae8b6e9b03 0x9d46bc4d838e82))) (q (q (w 0x1dc42b54d799ada 0x36162a9842e8ee3 0x14846c3c6af0a19 0xdae1c0836a9b13) (w 0x1ae43bb81c110b5 0xfc4036838186c6 0x33dc41e88829b17 0x35f42658a351012)) (q (w 0x220a41ecd69145e 0x30dc1db4d8d8996 0x20242048882986f 0x364626587c69b1f) (w 0x364e1db83b3093d 0x21b26cac44302b9 0x2e1c1db44cb8996 0x69c41e89bc970f)))) (q (q (q (w 0x110c2108a8f0c6e 0x1d0241ec741170e 0x27b451f49bd97c2 0x4f42f483090baa) (w 0x2cac25186490c9e 0x1d042bb834d0792 0x4f451f4577852e 0xf243b384a30612)) (q (w 0xb845c94767868e 0xd344b28851021a 0x1e2436f867d0ece 0x15dc6af84eb0bae) (w 0x138c41e8d69137a 0x35f42658d7b052e 0x110c547843709f2 0x36345b78741170e))) (q (q (w 0x364c0758d668aef 0x2c6423a87678942 0x1d0420f8a8f0886 0x11d44b88766907b) (w 0x2eb443347679632 0x219e3a083c91656 0x1d0417581ad1741 0x1d1c4b249718996)) (q (w 0x219c509834d0f12 0x25c46c685eb052e 0x138c2658d7b138a 0x15dc3b38443086e) (w 0x5623a3c74116de 0x2a642b5806f034e 0x1d1c6c283c91656 0x1d9c22884430842))))) (q (q (q (q (w 0x2dbc3a084e3107a 0x320a3a3c6370aee 0x13f429085ef0372 0x17542eb820104ee) (w 0x276c50585b50b5e 0x4345c986db0dae 0x30c44b8856f12ca 0xfd432989c5177a)) (q (w 0x10846c884e30a9e 0x35ec26582970e82 0x2cac514886684ef 0x17a44fe45ef8e82) (w 0x43431582e11726 0xd344b2838510a2 0x35ec14b82770bde 0x10dc41e8d610996))) (q (q (w 0x1d1c6b487670886 0x9de6c6857716de 0x365413b8a7f16dd 0x9de13b874116de) (w 0x28121c2c4c910dd 0x27c448f850b0e4e 0x16bc3ba87791222 0x15c46b1852109d6)) (q (w 0xfd420c8d6d041a 0x194c6bb84f916de 0x17ac1c28d5d0e82 0x132e13b8d811382) (w 0x47a264c4c91109 0x1ae43a0802d035a 0x15de6ae836308f2 0x146c5cf851f1711)))) (q (q (q (w 0x194c6b5877712aa 0x357435c8363070a 0x29a42bb84e28bdf 0x27c43c985ef0762) (w 0x1d1427484370ba2 0x27046c08741041a 0x2e7a2bbc2771aba 0xe143a082eb035a)) (q (w 0x16dc6bc8b148ba3 0x1744311879b13b6 0x358c290865309c6 0x132c1fa841b0aee) (w 0x27046c08d650bd6 0x1d045b784191ada 0x47a265c2771aba 0x11e431780330256))) (q (q (w 0xd8c62c86b910b6 0x78c58a412b9aba 0x147c31982e10cf2 0x11c4086834f128e) (w 0x2a24275846708ea 0x13e42b8812b1ac6 0xe146c086531aee 0x35b41fa85531aca)) (q (w 0x15de6ae874102ba 0x357462c83330c5d 0x1b6c10e87708bdf 0x78c6bc82dd0db2) (w 0x358c6b683850ca6 0x11c41f28a8c8cf3 0x17bc27b8a8908ce 0x138c52a815d0aee))))))) (q (q (q (q (q (q (w 0x1d0426584df0aa6 0x2cd2265c2771aba 0x188c3c98911121a 0x194c5b385e908ce) (w 0x103427185d102ba 0x36046bb84eb0996 0x13e41068d630a42 0x2dbc20c8d6d1382)) (q (w 0x83613b8d5d0e82 0x138c106812b1b05 0x357427c8b6f0832 0x4ae13b87410996) (w 0x132c2718c591091 0x83613b8d5d0e82 0xa5c2f48a2b0601 0x19f448f84c90c46))) (q (q (w 0x8742d7877f0ef2 0x194c2b2856d0ade 0x17441fa83851b02 0x358c29084f709c6) (w 0x10646b689c1041a 0x1d04265812b16de 0x2122095c2771aba 0x4ac1f2847108ce)) (q (w 0x132c5b784e302ba 0x4ae13b8d5d0e82 0x138c09585ef1b05 0x35742658b6f0832) (w 0x2e1a095c74104ee 0x4ac2278b6f14fe 0x113c49f8766841b 0x1792106c20d0256)))) (q (q (q (w 0x194c16d86230516 0x13262e884e284ef 0x1de436f891f04ee 0x270429085af0efe) (w 0x358c27a8d730ae2 0x320408687451aca 0x5746ba8d6d088a 0xfd420c8413081a)) (q (w 0x1d043298d7716de 0x4ac10683851aba 0x35cc26489c084ef 0x104c0ae84450e8a) (w 0x4ac6ae8b6f0832 0x2c521c2c20d0e82 0x1d141f283850cf2 0x35d4222810d08e2))) (q (q (w 0xfd420c841b02ba 0x8346ae827716de 0xd32095c7410256 0x9f45dd420d983e) (w 0xd2c22483b684ef 0x7040e68684870b 0x104e42f890287cb 0x21dc40189e710d1)) (q (w 0x145410384ee8993 0x2b92103cbf10a66 0x31ca265cb6d088a 0x11c22bbc5ff066e) (w 0x3a408445d186fe 0x17be5c28a128bcb 0x15aa2a9c553159d 0x161435343d387a6))))) (q (q (q (q (w 0x197432b88fa8ca7 0xc401684788cf3 0x195c32c88f88063 0x276404b87c88d0b) (w 0x4ac367812b15da 0x4ac0a884968d9f 0x1c9e48c872d0db3 0x1d066898b970fd9)) (q (w 0x2cfa3a3c12b154d 0x51e0a3812b0976 0x2c0225dc42b0b8d 0x1b1c13445c78c06) (w 0x281a363c12b03c6 0x51a3b3c1510256 0x3b44b741478626 0x14664c185188ee3))) (q (q (w 0x1dde31585110bbd 0x234233cc6791201 0x2640094779932a 0x1e262b88a408eff) (w 0x1e6e45483fd1185 0x255241ecbd11175 0x4ac495484986c2 0x1ffc07685e690cf)) (q (w 0x265c0c3491188ea 0x3ec052492b8256 0x24fe4c28306814b 0x251e45b865d1165) (w 0x2556479865d11dd 0x25c6455865f116d 0x2656540865f14bd 0x89450b865f119d)))) (q (q (q (w 0x22ea4dec12b0002 0x239a4e0c8c70cbe 0x1f5a4e2c8eb0cba 0x2e024f3c65d0802) (w 0x19e24f6c4f50a76 0x78c3e046798d0a 0xffc3d749f18f9e 0x21064208ae08f5f)) (q (w 0x1eba4fec1d114dd 0x196c45c47af8256 0x33142ad4a059156 0x235a503c8b91162) (w 0x66c3d747798ef2 0x28a627488548f5f 0x28ae47381e310f1 0x29be6778ca311ad))) (q (q (w 0x2632546c12902e1 0x265c652498d8256 0x1da24cbc1130256 0x4ac3a94aa79296) (w 0x9de14182768ea7 0x348258ac5ff1539 0x294c45b4b3595b6 0xc0c504810694a7)) (q (w 0x61e0958186820f 0x13720c5c12b0315 0x4ac26c44dd8256 0x626095818889b3) (w 0x12620c6c12b0319 0x4ac24b44998256 0x12560958494892f 0x135a26dc12b09b5)))))) (q (q (q (q (q (w 0x4ac24d44d78256 0xf7e09583de8937 0xf8a1f0c12b07c1 0x4ac4ec43e38256) (w 0x274609589d093b3 0x2b322f9c12b0be5 0x4ac58b4a098256 0x24b6095892c959b)) (q (w 0x2bba32ac12b0ca9 0x4ac3d94aef8256 0x2be60958af88f67 0x2bf2588c12b1621) (w 0x4ac0004afd8256 0x24ce09589328003 0x2c1215fc12b057d 0x4ac49c4b058256))) (q (q (w 0x15fe095857e9273 0x16ea58bc12b17fd 0x4ac52d45bb8256 0x2bde0958af694b7) (w 0x2fea5b3c12b17d9 0x4ac57a4b6f8256 0x2c3e0958b0e95eb 0x20d259fc12b167d)) (q (w 0x4ac61648358256 0x2e260958c60970f 0x2bca3c2c12b0f09 0x4ac57f4af38256) (w 0x28760958a1c95ff 0x18725cfc12b18d9 0x4ac4b3461d8256 0x267e095899e92cf)))) (q (q (q (w 0xd725d0c12b1959 0x4ac4a6435d8256 0x12260958488929b 0xeea5d6c12b1981) (w 0x4ac62243bb8256 0x25ae095896a977b 0x1a5a5f0c12b1a7d 0x4ac64f46978256)) (q (w 0x2fc60958d3297db 0x34aa5fdc12b1a79 0x4ac6a54bff8256 0x24f6095893c985b) (w 0x34c2618c12b1a45 0x4ac5784c458256 0x31860958d2495e3 0x2bb23bdc12b0ef5))) (q (q (w 0x4ac6524aed8256 0x4ae09581ec98db 0x196c47b836d11fd 0x78c4e841ed8cc2) (w 0x15ce2b984de9903 0x1eaa5f9c2f117e5 0x33a418283df0b12 0x1a7c35189830e86)) (q (w 0xc4c0c981430312 0x2fcc431889114ca 0xfd45478817169e 0x15cc47f8a55116a) (w 0x137c50a842b0faa 0x137c21587d5012e 0x21a22b9ca55116a 0x78c50047ab96de))))) (q (q (q (q (w 0x309e13e8c2696df 0x320e2c48c8b0b85 0x2d341a48a550995 0x162427a44cb8ae6) (w 0x29542338ae48ae7 0xdb4615862f169a 0x138a645c4cb0b92 0x32a46454c9f8666)) (q (w 0x24645ca4c8b993e 0x25c0c54b95830e 0x328e0188380993f 0x136a5b8cb7107c1) (w 0x1fc0b94927924e 0x32b65d7849a994b 0x330623f84850e0d 0x3302662c34f07c1))) (q (q (w 0x32741f04ce98926 0x33be05383f0993b 0x128c22183cb0699 0x4f408688c508ea) (w 0x344e0c4818b0562 0x1dd426d83c70b69 0x30621e3c4030e76 0x3066319862f0a7e)) (q (w 0x992690c0a307c1 0x12ac26d45558aaa 0x102c05c4d2387ee 0x34964d983e08173) (w 0x6222a4c9c90a91 0x43c33949c98286 0x312402d86729a57 0x62a698c4db07be)))) (q (q (q (w 0x34ce04a85b18b62 0x2b2269ec08104b1 0x2cc2129c73104a6 0x291c53247318b12) (w 0x5b618f831b02da 0x31c68c828114c9 0x291e09381290206 0xa04532831b02f5)) (q (w 0x34fe3fb8a4704f6 0x31c023812d16ed 0x1fdc03f80691a7e 0xbbc5324d3f8faa) (w 0x3576140813b1a97 0x357e52380c704f6 0x205c0b480871ab9 0x352e1798d4a9abb))) (q (q (w 0x357c0438d5d0672 0x1c0c016802902da 0x1f543fb80eb1a7e 0x46c381416d902e) (w 0x205c03f811d1a7f 0x29941408cb09abb 0x291c0b8831f0636 0x1e22523c8171aba)) (q (w 0x2e1c47888c50eca 0x218c45a856b0946 0x1ac03688f713c6 0x4143818429014e) (w 0xb4068813b01c6 0x18469f478991fe 0xc8c53280470f12 0xb419c88910636)))))))) (q (q (q (q (q (q (q (w 0x40c06947899a96 0x1e2405e828114ca 0xc7c5468d18817b 0x5b452380bd010e) (w 0x6543fb87d5102e 0x2f60c781990336 0x5da069c9650699 0x29920b6c087063e)) (q (w 0x5b46a581031812 0x5c40238d1a8f13 0x5b46a587890262 0x5bc0fb8a648f13) (w 0x29920fbcd4b0206 0x4c402380c11a9a 0x5b46a5878903ee 0x6543ea881702db))) (q (q (w 0x7de05e818f0336 0x31c03480310e05 0x34640bd812f01f6 0x1e2613d8087063e) (w 0xc6c0b58cc314c9 0x1a4c53248639a96 0x352c43183390502 0x6543ea88170f12)) (q (w 0x7dc05e818f0336 0x2f40cc87f6817b 0x7de09e818c817b 0x6343c4c94b0ca9) (w 0x2a360c784e290c7 0xb7205ec0bd11a6 0x31fc1334cb198fe 0x32fe0538cbe9987)))) (q (q (q (w 0x2c422a6c1d30a99 0x26a41f04d1b844a 0x243a4d4c3fd09ba 0x7b447e490f84ea) (w 0x90433a41ed8cbe 0x19fe33f83f29a7f 0x2b026a6c5850c9d 0xd2c20f87a50a6e)) (q (w 0x324c5c147a5868e 0x3576161864c9707 0x126a200c4010f69 0x24dc5d9472d8e5a) (w 0x25364a6871e8f6b 0x2ece04b8d25193d 0xfbc06580671549 0x26664cc8b92954b))) (q (q (w 0x1e0e0f182970f05 0x8fe122823f0609 0x916032807307a9 0x1e0a692c9b307bd) (w 0xd3c5264d5f89d6 0xf7c4d98250949b 0x4f44a683de9367 0x253624f84a1071a)) (q (w 0xac26b0c2970911 0xf7a6b1c1510e5a 0x1a8c3a184df07ea 0x6226b2c3950312) (w 0x267c4344d67812a 0xc1261ecc3d1116 0x2e544424d69930a 0xf243534b9597f6))))) (q (q (q (q (w 0x12cc0a34bfb8aca 0x35ae32c88b8828f 0x2bba259c4b315fd 0x28c0c6495992b2) (w 0x35de20e85c29adb 0x17123d7c3950f5d 0x108c0684d798a6e 0xbc43164d7b8112)) (q (w 0x35f63b28af88c5b 0x15c432c886715f5 0x360612f82dc95f7 0x1b2c102837d0079) (w 0x1b24347840b0172 0xf6330827504ce 0x5e09580170171 0x137c326860b02b9))) (q (q (w 0x4ae0d784e28173 0xfc20d0c1a109c5 0xf7a102c5170b96 0xdfc592437d871a) (w 0x126a28bc92309e6 0x33e440145cb872a 0x63c0d781a70f82 0x9a464789068d1f)) (q (w 0x15c37e492384ce 0xafc06a80d908b6 0x62400c8b4b1742 0x50c57e87b30cf6) (w 0xafe58b874706ea 0x2bda4d9c0971365 0x2544304b258bd6 0xfd427381af0fa6)))) (q (q (q (w 0x2c2658488d09b07 0xdd424083bd1269 0x2d41bb81250cda 0x2e7c2d88695061e) (w 0x31fc35086a300f6 0x2824146829503b6 0x44c0c2892b03c2 0x21844478a3705d6)) (q (w 0x237441f88a110f2 0x2d0c250407b902a 0x1ec47c40b5893e 0x1f4c0d3818f1b06) (w 0x2c240d687f5035e 0x2c1c468407b91a2 0x12061e085fa824b 0x223a336cd7d0abd))) (q (q (w 0x195234ac8c302a2 0xa5c58848619646 0x2c1e4c28408926b 0x632584c297106a) (w 0x10262048143130a 0x119c3cc8a7f1189 0x234c5d28a8911fe 0xfd420b841b1292)) (q (w 0x5446564985817a 0x6a40274a7f9232 0x32e60e80cb019a 0xd941f78067050e) (w 0x29fc4624b1187e2 0x25b402780ce94ff 0x95c047834d0346 0x17146bb80cb0796)))))) (q (q (q (q (q (w 0xd941f78703050e 0x13e58883f106b2 0x234c33084af0ecd 0x2f40d181af102e) (w 0x9ac3308966811f 0x23c27380cd11a6 0x2314112887b03c6 0x30541d7806711e2)) (q (w 0x444884f707de 0x23dc1f8836311d2 0xcc4067408f809e 0x25b431984470b1e) (w 0xe8453f40cb869a 0x143447e851f0196 0x26ac533894b1386 0xe34577898d0caa))) (q (q (w 0x23c3818891069e 0x23dc43d81e306ca 0x2f41f78359009e 0xfc41b188e90002) (w 0x198426f88d2811f 0x13e02788f7011e 0x404a8275133d 0x137c469866110f6)) (q (w 0xd8c474804f0faa 0x9242b3408f87e2 0x95c32740cb8c9e 0x54442788c4819b) (w 0x10740274257827a 0xe863c482b0809f 0x6222c7c10d1071 0x13dc30947678f12)))) (q (q (q (w 0x23fc689864e8c27 0xe3c6488a1d0612 0x23a413481d905ae 0x1b1c4d0894b0cfa) (w 0x237c45189b50caa 0x89405180bd1086 0x15723c4c54f09f2 0x193c1bb856f0732)) (q (w 0xc2418781db03c2 0x2644182830704d2 0x1a7c35189831486 0x285440b81430312) (w 0x28c05e88df1146 0x1e240f688d3044a 0x23f253fc87b0002 0x196432b88f70996))) (q (q (w 0x2c4453f88fe9623 0x21ec3c481ed11a6 0xccc64a47898002 0x2e9c2174a7f89c6) (w 0x138c26f832f035e 0x23dc32e88fd14fe 0xcbc2714b2387ae 0x2c8c2c2864f1687)) (q (w 0x50c0c4867b0f66 0x28c05e8a15102e 0x2c8e3c488f10002 0x11e41a68d4b19a5) (w 0x205c2218a85033e 0x4f40a18a9908ea 0x1fdc5e88189118a 0x195408681131296))))) (q (q (q (q (w 0x2c8c46981ed136a 0x4051887b017a 0x34c23c4c78911e2 0x34b469084dd06e2) (w 0x50c40b819f02da 0x1c743fb8189027a 0x45408b873b1296 0x19543d9810d0226)) (q (w 0x228c32d89b510ce 0x21ec05e884311be 0x23fc00080a307ae 0x25dc3fb4a858f12) (w 0x234c58889b50226 0x2f43c488ff150a 0x1f523c4c00110f6 0x6243fb8095192e))) (q (q (w 0x224405e8143106a 0x19544a5800110f6 0x2a1450a8816950b 0x170c63a88f0950b) (w 0x75c4b5826b1a9a 0x1a041bb86ab0136 0x31fc1828309061e 0xa340f181db03c2)) (q (w 0x23f417582db05ba 0x237c451836d0832 0x44c00080bd1086 0x1a7c52189830286) (w 0x1fdc41a86a10cee 0x21ec3c488b512ee 0x2e2591ca15102e 0x57430584e3066e)))) (q (q (q (w 0x23dc32e88fd09be 0x2a1458888ff1646 0x2e64488789116a 0x214419bc3cf1835) (w 0xcbc199864f0c9a 0x193c19b864c90a3 0x43409c87f6866f 0x299426288350432)) (q (w 0xc8418e8633102e 0x2a1643d832b0646 0x15bc20b8b7b0b69 0x2144542864f066e) (w 0x1dd43c488b507ea 0x432a894b10ce 0x44c6c0433783da 0x18cc3fb82e109e2))) (q (q (w 0x16bc2da851f14e6 0x105e00081ed10f6 0x299427880911885 0x214617b82f50fee) (w 0x214419c8c050c65 0x21ec20b840b0faa 0x205a428c56f03da 0x6a40d187f7106a)) (q (w 0x105c428840b0faa 0x193c326856f0c1a 0xcbc542440b90f6 0x252c43387750816) (w 0xcdc0f686550dbe 0xeec1b88354866f 0x292438781e30a1a 0x26c41c867311d2))))))) (q (q (q (q (q (q (w 0x43408a81170312 0x237c45184c50286 0x252c45a80bd1086 0x23f44c68a670caa) (w 0x2a8c4b2811086e3 0x2f457e810d011e 0x205c191864d0c9e 0x23dc43d833706e2)) (q (w 0x22d405c88d303da 0x23fc44880010f12 0x4f4523816c8223 0x24404a87d50222) (w 0x17a437787f7033e 0x219c3c983230c9a 0xcdc1b8881711fa 0x234c0f688f711fe))) (q (q (w 0x21ec00087890172 0x356c0ba41119122 0x27640c4810d027a 0x1bbc3fb819f0222) (w 0x205c191864d0bd2 0x23fc19b88fd06e2 0x22443c4887b017a 0x19544a588670f26)) (q (w 0x234c0f6800111ee 0x5c01e41118172 0x67c0b687d504ea 0x31743fb88170d06) (w 0x43408b813d0286 0x228c4ec818909e2 0x1a2c43d80bd1086 0x19544a588670e76)))) (q (q (q (w 0x301a00bc1ed0002 0x23c425182250ae2 0x4f40a88257118a 0xfd458284ec807b) (w 0x29243a581e30a16 0x321c474808f130a 0xf457e81150b1e 0x5c04880950faa)) (q (w 0x26345218a670222 0x210c45188f715de 0x22d4000887b017a 0x234c0f688910f12) (w 0x13c3ea40178172 0x22d40008091012a 0xf600b88910f12 0x128c1d789450e05))) (q (q (w 0x11d422184510686 0x54446289d9021a 0xf43b380bd027a 0x2e446981ed002e) (w 0x224405e8789116a 0xf61d68c8c802f 0x11e2027c0eb0d65 0x44c576408f998a)) (q (w 0x2f605186e48173 0x25ca088c19d1625 0x11b20b6c52f0426 0x2544b541ed8886) (w 0xcde56a834c84af 0xf8a1b8c53d0715 0x2544e8440b8146 0x10602080c8882f))))) (q (q (q (q (w 0x22e2064c1a901a1 0x572236c8d70dca 0x119c22b44f1974a 0x14f610c8be48a5f) (w 0x15aa2c7c52f0c5d 0x267446846838756 0x80c1e1468b9542 0x22544e4881a8d67)) (q (w 0x1c0e25687ae8ddf 0x1f2c4828741082d 0x26f432f88868f13 0xdb450247af942e) (w 0xf241f847d592e2 0x2c1c50447f787e6 0x210e0d78c6a902f 0x2146664865d14bd))) (q (q (w 0x1b4243dcd6b1165 0x1f5a448ca5f0cae 0x95a451c7cb0cbe 0x195c45b42578286) (w 0xd0c6b887a8916b 0x234e6498ad6918b 0x1a5a46fc4430941 0x11242f148e9843a)) (q (w 0x33bc48948f18c0a 0xa04179833891ef 0x26fc61b48fd8352 0x25c64df8d9291ff) (w 0x31aa1e3c661078d 0xd246b949738356 0x23de00388f6930b 0x2f824cec87b1a2d)))) (q (q (q (w 0x196c57849bd8cb2 0x1dee32e877a937f 0x26a22a9c3c90aa5 0x195c59249a98cc2) (w 0x29263308c60948f 0x299617982ef0015 0xfba542c9490eb5 0x11c2485c90b0a0a)) (q (w 0x1d841344aa18bb2 0x279c03d4ad58aba 0x20640a1889280f7 0x1f4a4f3ca370cba) (w 0x1f5a51bc7d70cba 0x154256bc7d90cae 0x195c44a4551863a 0x197440a4af19126))) (q (q (w 0x19744494b079032 0x196440a4b11911e 0x1b42514b139036 0x1dc42f14b2380d2) (w 0x1dde3008776964b 0x2dee6838d470fd9 0x16fa5f0c62501fd 0x161c5fd85c319aa)) (q (w 0x44c4374c05944e 0x44c5664c078fd6 0x306e3f688d505d6 0x57c0ad806302f5) (w 0x4d40d4804c82b7 0x5444414137826e 0x5442e54c1d9152 0x306e60d88708b97)))))) (q (q (q (q (q (w 0x30de5f58d6916cd 0x21c43f680b9110d 0x31041194c439176 0x2d9c69d81889883) (w 0x3186089869696cf 0x2322635c06902bd 0x196c6014b7f96fe 0x300e53787d516fe)) (q (w 0x21c43f6811315f9 0x23ec5bf846c98eb 0x66c3cc446d9172 0x2c5a5bfc8a90f8e) (w 0xf7a646c19b07fe 0x54445d4c9182fe 0xafe25782be9927 0x10b2257cc050ca5))) (q (q (w 0x17142c8842906fe 0x95455c4c958b82 0x15d41ef4ab998e6 0x2d9608d8b648aeb) (w 0x7f2656c4ad1171 0x56c0ba41fd886e 0x32b665688a882b7 0x9362b2824d0ad9)) (q (w 0x19ba662c34f0a19 0xff4447466f9112 0x13cc59b824c99a7 0x20a63018828849b) (w 0x1e7407581c10bcd 0x2c641d984750942 0xd323cec943089e 0xfec6244cd58c02)))) (q (q (q (w 0x1e8a26cc4d909ba 0x1e8e1ac83431ae2 0x1e52689c03f0495 0x17142e1851f0ade) (w 0x28bc28383e08f2b 0x345e1ca83de8a0f 0x34b609c82c50265 0x5160a281511009)) (q (w 0xd725f5cbeb1a75 0xa0c6bc4d31844a 0x351e1a78d209a77 0x2d4e2c28b531705) (w 0x23e25c1ccb510dd 0x322c5894cb584ea 0x25146c5898a9a97 0x8e01185089317))) (q (q (w 0x3572284c2eb1005 0x14243ed4d5b858e 0x30ae2e48c2a8a13 0xef61de83c50ab1) (w 0x156610181f90a15 0x2b22065c58d0195 0x2cd26aecb31079e 0x31cc4268b150586)) (q (w 0x11146198b0c962b 0x30165fb8c049867 0x222a66fcd3919bd 0x21da6b5c88d09d6) (w 0x8944a74ae395c6 0x35ce35e822e9ae3 0x2c526bec44f0ea9 0xd4c37e4b159572))))) (q (q (q (q (w 0x10f421c8a7100b2 0x2d6c1f183bd06de 0xe5468b872f09d6 0x2d2c57c87650e86) (w 0x148466c43538f66 0x2c3c63f835c86df 0xe2610c8388877b 0x215221cc0950fa5)) (q (w 0x69427146fd8746 0x1cbe0168a10834b 0x5da508c3431681 0x2dd42b54a718116) (w 0x196c66e4b418762 0x324424c4b5b8cbe 0x145410b859c9923 0x135c2d28a4699bb))) (q (q (w 0x20126c0c8670e76 0x190415986750622 0x80c3fe880f0b4a 0x16d41598d3e8b4b) (w 0xab43c74d3f8c82 0x34fc2b8857d091a 0x14a46248c470b4a 0x203c2dd86210406)) (q (w 0x12d42f588070ffa 0x219c3d087930eea 0x80e32e898d13d6 0x15f4294cc4d1005) (w 0x133c624863f1a7e 0x1e4c3d082030906 0x1ff440788670eea 0x80e2f5865d100e)))) (q (q (q (w 0x203c40283110a51 0x17cc40c45298ffa 0xb6c06c843e8b4b 0x19d415788031426) (w 0x110457d8af30482 0x263436f89eb17be 0x188c590852b0caa 0x1d2c39088670f26)) (q (w 0x133c6248c470d4a 0x12e410185a50906 0x1ff44078ab7096a 0x17ac31b865d100e) (w 0x1e3a101c80d1032 0x2c84295848d055e 0x15f42f5865d0c46 0x15ec38386d50a52))) (q (q (w 0x263457a8a4713d6 0x197440387fd101e 0x219c3c985eb137a 0x206432e847d0906) (w 0x402246c203101a 0x80c24688671b02 0x20642f5865d101a 0x2022101c9770203)) (q (w 0xb7464f81d9138e 0x63c0d787b90226 0x195436f87b30cf6 0x188c28f8b211022) (w 0x17ac32e88670f26 0x80c28487db09c6 0x40640181011032 0x312a101cd4f0acd))))))))) (q (q (q (q (q (q (q (q (w 0x8944ad894f190e 0x321c36381d6891b 0x9cc34081c90d56 0x89461f848d04de) (w 0x12d66718b80891b 0x142641b846f0ffd 0xd341bf8aa11815 0x26c41a6881f16be)) (q (w 0x14cc6ae8b6d1602 0x6ec56d8a188a53 0x15ee62b85148a57 0x262a2d2c7f70699) (w 0x2c9431745f386c6 0x18fe222860108ea 0x320c1194721869a 0x1ee62078c670746))) (q (q (w 0x83e2a0820f0c65 0x16922a0c5d115c9 0x25fc24a45a586c6 0xc6c18f8010892b) (w 0xd343bb84708ba3 0x11c428889108eef 0x207e1b584788fef 0x2b7a4bfc1131a65)) (q (w 0x26c60898a5b05d6 0x95a4dec1931acd 0x272435189911986 0x291e01e8d1c9433) (w 0x2be44ec87651745 0x2a860898c6c94b7 0x126a55bcbe30dc9 0x2d2c0a58afd01b2)))) (q (q (q (w 0xe344e94adf8f66 0x295e2288a5695e7 0x1cfa580cd2b1981 0x5440c6473f8426) (w 0xa4c21d85d69643 0x1dac3b686630d62 0x8042d385830bf6 0xdcc02b801d0486)) (q (w 0x26843de826912ce 0x282c57c89370caa 0x13ac33683c115de 0xa4e2278b2c80af) (w 0xa4c00b443b8bd2 0x10ee21d80168527 0x1fa43ed8cf90f6d 0x295450a818f035e))) (q (q (w 0x195c32a894b09c6 0x160e3f287f90ff6 0x137c5a684450a81 0xd243d145a794aa) (w 0x160e64585828d63 0x1f7a3b5c4190be5 0x11d458c8971009e 0x3b4151404f8886)) (q (w 0x35bc222862508ea 0x1e8e2c1876d969a 0x1fcc6b281510fc9 0x138c0c787eb0ca6) (w 0x25c1a587a309ee 0x1fa426f842b0f6e 0x194e2c18b4d14aa 0x25c32984431299))))) (q (q (q (q (w 0x1fa41fa84e3031e 0x137c21587b714aa 0xd246bf4653969a 0x2d3420f804e8f47) (w 0x16145be404f89be 0x51404b8d650fe6 0x1fa4271818f142a 0x10ac3db87eb0ed6)) (q (w 0x160c329804f09be 0x51622b8ae0809f 0x327a0fec1fd0fd5 0x7f22c1c09716e2) (w 0xd3c4d584711206 0x50c12887b10d3e 0x6bc3ed87fb0f6e 0x138c50a8577031e))) (q (q (w 0x7f61fa87e90fca 0x3bc251877d023d 0xe3423c8471155e 0x50c3d889b3069e) (w 0x6bc3ed87b70bba 0x1fa42718a15031e 0x1f940fe83f5009e 0xc4c58741fd89be)) (q (w 0x1fec00b82970cb2 0x1f8c3fa84f1130a 0x28543ed814302ba 0x1f9402781fd09be) (w 0xb8433b8b9284a3 0x2e542c780170d42 0x1d140868443088a 0x63c12886b91072)))) (q (q (q (w 0x137c0ae84e3142a 0x7f63f287e303fa 0x110c0c78aed0fd5 0x20e43a284e3021a) (w 0x1fd432e87e502ba 0x5760fe87f9009e 0x946027812b0bb9 0x1edc271818f0b05)) (q (w 0x252c38e82510842 0x1fe432e86550f66 0x5743f483f503fa 0x20aec04f0fea) (w 0x138c0d787b704ea 0x148443387750b6e 0x19741fa815d0fe2 0x7f43fc804f0fea))) (q (q (w 0x2a0c00b404f89be 0x12a425586a482bb 0x9461128a1c83fb 0xecc03a821d1439) (w 0x1f9c3f782510fe6 0x2d244c643b38fba 0x1fcc1d98a2109d2 0x25d43fd865b04a2)) (q (w 0x11d400b8437052e 0x1fc0ab811f152e 0x1f9c3ee8007001a 0x1f943f087e30fde) (w 0x1f7c52b80b08767 0xcb466744218062 0x38c1c6817107be 0x38e2288475094e)))))) (q (q (q (q (q (w 0x2a642a98041159d 0x175c3fc84e910aa 0x1f7c57084371426 0x213c3f480a301c6) (w 0x1f8c3f282970842 0x1063f087fb002e 0x13a456e8c1913b9 0x10dc50985d70ff2)) (q (w 0x1f943f182970ff6 0x1282071c00915c2 0x22407187df08a2 0x1c741d98041010e) (w 0x8744c689eb0f66 0x1fbc00b8297143a 0x1f743f387e50fc2 0x1063f187fb0cb6))) (q (q (w 0x1fa40518b0310c5 0x38e3f0875506ce 0x10dc24e8a290bad 0x4f40aa87df01c6) (w 0xa5c4c689eb0082 0xecc3f287e3002e 0x1b1a020c7fb0cb6 0x28c16f886305fe)) (q (w 0x287c23d87e9021a 0x1fc40f1850f069e 0x35f440e84e909e6 0x113c3f287e30012) (w 0x2be449b86550dbe 0x38c22a87de81c7 0x1f8402087fb0cb6 0xe344a140418766)))) (q (q (q (w 0x5c40084e90abe 0x9443b2828b052e 0x1232071c22515f2 0x1d9414b828d052a) (w 0x195457c82511342 0x1086400801686cf 0x10432d80e30fe5 0x1fbc3f387dd0ff6)) (q (w 0x1063f287e10fc6 0x250c09e8935002d 0x1d942ae838d0946 0xdb43fa40e395f2) (w 0x114632f86610ff2 0x1fa2071c22501c5 0x2154523838d017a 0x1c744f585d309d2))) (q (q (w 0xa5c3f087b3131a 0x16143fa879d002e 0x17a422880e30fe6 0xc8c327864d0ade) (w 0x2dec3a083b30082 0x1f8c3f687e10fca 0x11443fd4041831e 0x146400b40bd8cb6)) (q (w 0xece02787ec81c7 0x25e3e0809710d9 0x433089fb0f11 0x21e45158a0088a3) (w 0x114600084510872 0x115643c866110e1 0x235205ec0bd0fd9 0xb3a23dc7d70336))))) (q (q (q (q (w 0x89412b42cf85e2 0x200c3e0887710d2 0x50c687448d8002 0x27646508afd13b2) (w 0x33c43308844893b 0x12a600087af06da 0x25445888430fa1 0x32c44d844ab8146)) (q (w 0x5a28cc14305d6 0x34bc2fe8553909a 0x1a7c50581e30c36 0x1a0462e8261031a) (w 0x7840da821f03b6 0x89444f88db18fe 0x132a2bbc0010df2 0x18e44678cf10ba6))) (q (q (w 0xc0c2bb865b0cb2 0x63434f89831416 0x1a043a68c5d0882 0x98410f81b50cea) (w 0x31fc0f181e103b6 0x1be4112889f11b6 0x19845ad44cb8002 0x15dc64588ce8aef)) (q (w 0x19dc28c45dd91de 0x204c41a81130d42 0x227c46d8877034e 0x233c2718577119e) (w 0x25dc3f945198aee 0x22342ee8a170a32 0x132a28cc577119e 0x274424482e105c6)))) (q (q (q (w 0x323c25581131432 0x6bc3f988130fa2 0x21dc0c781ad034e 0x2554446889f11b6) (w 0x15dc46785190b42 0x12ae2bb88cf09c6 0x12a4443865b1a5d 0x138c254c4ab044a)) (q (w 0x146645a88b88997 0x17763ec86590fa5 0x78414c828f044d 0x194e16e82db03b6) (w 0x1ae643f865910f1 0x1d56540865b0da1 0x1df646e865911c5 0x23ec47682751901))) (q (q (w 0x197443e4789812a 0xec36a479d90f2 0x59c03e845d080a 0x4fc070831702ca) (w 0x1a4411386f501f2 0x6d424482e30392 0x1a8432c8221044a 0x1a6c4e881e103b6)) (q (w 0x62c351868d0d3e 0x5a01dc0950226 0xb44329807d962a 0x274435086770076) (w 0x34bc08980950316 0x1f9440287c3120e 0x6b40d381af0cb2 0x22042548cf11622))))))) (q (q (q (q (q (q (w 0x12ac11286f91112 0x29b201dc4cb031e 0x164c2c8860511a6 0xcbc2a8864f0c9a) (w 0x19dc3298017066a 0x254175818b0d42 0x1f943e18a1715e2 0x12a40d681af1916)) (q (w 0x12ac11288891102 0xee01d84cb031e 0x4fe466865b11d9 0x5963fd86570ff1) (w 0x1f2a0b3c9b7035a 0x1f92168c7d90cb6 0xec08984a9035a 0x12ac11284cb10d2))) (q (q (w 0xc5e2bb88ce8077 0x10164a7891519b1 0x12a6438865b10fd 0x18ba255ca910809) (w 0x26dc3aa82f10582 0xa0c5f0827d0506 0xcd427144cb84fa 0x21f2265c4cb0aef)) (q (w 0x44c329c87f0cae 0x322c0b38ad71a66 0x1a46271868d831e 0x29ba34dcb690545) (w 0x44c02745778aee 0x1b1433b82db0dab 0x15da37ac09504ca 0x95c51b45778996)))) (q (q (q (w 0x63c0d381af160e 0x95e0c982568f5f 0x31cc3d8c4e31371 0xcd432682c1054a) (w 0x23e2152c4cb0aee 0x9d404a87f5030a 0x6bc3d789e7146e 0x138c0c781ad034e)) (q (w 0x2d9a0c2cb110f3a 0x1a6a19acbeb127e 0x12243fa44cb8c4a 0x15de37a809504ea) (w 0x194a312c68f10d1 0x2b5c0b380950912 0x177234dc1af031e 0x1a6c64586b90aee))) (q (q (w 0x15de0c781ad035e 0x11dc2ae834f0c4d 0x2b2428f856f027e 0x107463b8d770eca) (w 0xb6c50282d10db6 0x44c04880a3012a 0x12a44db8a6f0912 0x2e5c69b8b7a88ef)) (q (w 0x3c407380bd08ee 0xec170896f05ee 0x132c4db83170516 0x176c27c40e7854a) (w 0x18ba078c20718be 0x4fc5b7810d054e 0xa2c01d80e701e2 0x132c25489b714de))))) (q (q (q (q (w 0x14343a8855c81cf 0x4fc1a7838d03c6 0xfc41f7856f0a3e 0x10746bb8c771592) (w 0x28c04a8a0505a2 0x26dc25480e70122 0xa9401d8a6f062e 0x105430f40e78996)) (q (w 0x2e3c64580a30a32 0xbdc56240f18122 0x33c19c83f1042a 0x21ec2ee81af0836) (w 0x24433c80a3012a 0x146463185f0854f 0x2e3c0788ac90146 0xaa2078c091054e))) (q (q (w 0xcd41db838501ea 0x10645478a8d142a 0xa2c57884df083e 0x102447d40f59916) (w 0x1b542d88275120e 0x69c0d78d4b0bba 0x1ae433c818f035a 0x25bc3b889f4854f)) (q (w 0x3c407a82a70672 0xec15284cb01ce 0x2da434440e78516 0x196447340e781ce) (w 0x64c4b540f591da 0x9543aa42a5812a 0xb4414382851aee 0x26dc0518095140a)))) (q (q (q (w 0x221c32f8892850b 0x221c32d88948553 0xe16165862e866b 0x14cc103862d09f1) (w 0x19f463d83068813 0x156a20ac9a10dbe 0x1d5c3b487bd13e6 0x13ac19a8297082a)) (q (w 0x78c18b803b002e 0x200460144158952 0xd0c04a8a0507be 0x9fc61382d107ea) (w 0x2c3427786030eaa 0x13d44db80e70bc2 0x254168441f8a06 0x26843aa826904fe))) (q (q (w 0x2c34277871f0c06 0x39c01d841f0bc2 0x13d425481e3136e 0x203220ac4150a06) (w 0x274223bc81b0cb6 0x132e05e87410226 0x17a43018d5f002d 0x11dc2658103059e)) (q (w 0x1d5404a833504ae 0xa0c143827d05a2 0xec0f1841504d6 0x12a44db831701ce) (w 0x337c29484f8859f 0x1d5220ac2070812 0x1a5c5bd831f09de 0x4fc16781e3050a)))))) (q (q (q (q (q (w 0x44c01d89b7082a 0x20d2265c4a9017a 0xcd423b81431ad2 0x16c618484a90636) (w 0x132c34b82870e81 0x2f408985b1050a 0x105409f82cf03c6 0x132e01d89b70952)) (q (w 0xb3c26582f70709 0xe164db8415027e 0x332c00b851f0f79 0x1b14533832d083e) (w 0xa1413486c90e3a 0x4fc0f182cf070a 0x12a418b89b7082a 0x25463042858076))) (q (q (w 0x59c3298ad703c6 0x138c167c18f1916 0x23aa1c2c03b050a 0xa1220ac8ed0cae) (w 0x138c142441f9916 0x50c0898b9e8997 0x59c40c85b1812a 0xec32b84cb034e)) (q (w 0x2bc456b86530612 0x206a265c285083e 0x194c0d381670b62 0x64c6b489c88b63) (w 0x206c2edc0950286 0xc7c448461f95e2 0x34e4265861f0636 0xe1420f8ad7082a)))) (q (q (q (w 0xa1425d83090076 0x238c4bd88f4870b 0x2bc467582970cae 0x107e0db86530076) (w 0x1e420f848100bd 0x15dc1bb82fb055e 0x238c45385b11036 0x290c675865705d6)) (q (w 0x6cc0f0869f1306 0x9c408986970316 0xb3c3298af104da 0x322c0b3868d15ae) (w 0xec0c781a7035e 0xe1414280f10b42 0x1a4202fc28509c6 0xec02f828704d6))) (q (q (w 0x10641f7405f850a 0x3c62f3801680f3 0x220c14b876d002d 0x1fa451782eb0912) (w 0x138c0c781ad035e 0x17c1b688b710da 0x1844326416794aa 0x16444ca834d063a)) (q (w 0x2652142c36d0b26 0x193c2e18a3d049e 0x13e4102424f86da 0x14d41ad85510b8a) (w 0x93c2c98285132a 0x5a102c36d1a76 0x15bc2a8855b09d6 0xa0c13e824f132a))))) (q (q (q (q (w 0x37c56a424f86da 0x170c28f856f0a1a 0x290c533824f0b8a 0x78c13486c30d8a) (w 0xc5c01d8205139e 0x1f5402f836d1376 0x28f44ca40df82ce 0x15bc2328abf049f)) (q (w 0x13ac66c855b0a3e 0x290c5338b45002e 0x78c13486c30d8a 0xc5c01d84f5139e) (w 0xdb445180951376 0x93a167c16700be 0x2e32127c36d0f16 0x33943a08323020a))) (q (q (w 0x16e4115435b831e 0xb3c27c8465049e 0x228c04a80df0686 0x59c3ea805f06da) (w 0xc8c1ad8c368457 0x23c43268ab50612 0xd0c11586050552 0x254073803b01be)) (q (w 0x1f5402f836d1146 0x8144e7422b82ce 0x193400b85e90ec6 0x10744dd83170aa2) (w 0xa1c6bb82a90ade 0xc741b681670faa 0x2a92102c22b00be 0x37c04880cf0346)))) (q (q (q (w 0x164c10289950432 0xa1c63b8d77083a 0x1f5402f836d0456 0x199418040df82ce) (w 0x26520b3c2970f7a 0x31da102c321063a 0x59c154422b8a3e 0x273c32781e30612)) (q (w 0x26ec55f878b0a3e 0x298c4e0416786da 0xf7c68b813d071a 0x1b244c1871d060a) (w 0x228c04c82690d86 0x26ec0f183f50852 0x170c0b38017161a 0x273c32783090552))) (q (q (w 0x39c01d878b09ea 0xc5c06f805f06da 0x20044e041678506 0x28c56a824f872a) (w 0xc5c06f80e70076 0x26ec0f181670ade 0x140c27a805f06da 0xd6e2ba855c859f)) (q (w 0xe544e088f10419 0x39c01d80a306b6 0x16442b7831701be 0x273c6bc83f502ce) (w 0xa0c02f836d059e 0x1b9c52683e0841b 0x14dc6bc83f50146 0x1d942ad84eb139e)))))))) (q (q (q (q (q (q (q (w 0xa5c18086eb0e86 0xdb44dd83090552 0x7dc25242a98506 0x252c05e84670226) (w 0x10c438f88fd0c9a 0xf5c1a78c9507c2 0xb3e141836d1376 0x13ac13487610ab5)) (q (w 0xb3c4e0438583c6 0xdb41ad838d072a 0x14dc6bc851307ea 0xaa40518385139e) (w 0x15bc106801709f2 0x37c01d828302ce 0x17c1b689bb062e 0x814142864e82cf))) (q (q (w 0x302c4e7420d86da 0x26ec2e4838509f2 0xdb418b803b041a 0x5a154c05f02ce) (w 0x270410682a9183e 0xec1fa835b072a 0x59c1b6831701be 0x93c00b420d80be)) (q (w 0x273c0f1838515aa 0x37c073803b09ea 0x17c1b689bb062e 0x156c2748c0a849f) (w 0x9ac13286c31486 0xc5c01d85350b8a 0x2f9a127c24f041a 0xb3e1b68205161a)))) (q (q (q (w 0x99413582850b85 0x13a42ad87691342 0x93c1548017059e 0xc5c073803b041a) (w 0x193a106c05f02ce 0x15bc1b68205840a 0x59c06f80a3041a 0x154402f416780be)) (q (w 0x2b6c5868b4c841b 0x39c3278593041a 0x137a106c05f02ce 0x2fa401b824f8b72) (w 0x16645dc80a3070a 0x5c0b380df0076 0x164c2b7820d09f2 0x18445a6420d80be))) (q (q (w 0x83402f81670c9a 0xa161438c64841b 0x836106864f00bd 0x2f640898c97176d) (w 0x28c0a185db173e 0xc746638a6d0b32 0x83418483230642 0x59c06f805f0076)) (q (w 0x78c69d888a841b 0xe541ad8ad507ea 0x2234434888519ea 0x83406f83d70076) (w 0xb3e550804e8553 0x123a1adcb4302cd 0x1574233838d093e 0x193c326856f169a))))) (q (q (q (q (w 0x138c312869f1486 0x59c06f803b10ee 0xaa21c2c35b00be 0xedc00b8beb1436) (w 0x260c32684670c0a 0x2f74469869f0ade 0xa0c1eb82cf0c9e 0x138c0d381ad031e)) (q (w 0x37c0b3820d06b6 0x17e1c2803b00be 0x2d842af83930bf5 0x78c0f081d70ce2) (w 0x198444340df852a 0x19844064167911e 0x1964447420d902a 0x69c58986ef1392))) (q (q (w 0x19ec14aca6f031e 0x17c01d82690d92 0xb3e1bb83008553 0xd6e66486611501) (w 0x9944f882751455 0xe1602f803b04d2 0xec0d785db146d 0x17721c9c05f1372)) (q (w 0x198421c43b7812a 0x12aa20fc0950f96 0x29143c182e10bd2 0x157c2ad833d0b46) (w 0x101436184fd1486 0x101630d894f09d6 0x10c6466866111cd 0x63c3d584051275)))) (q (q (q (w 0xd34484835a88cb 0x76428a838f0a76 0x68c20f84510d2e 0x17c5ac803b14b2) (w 0x50c49f438f831e 0x44c1c7820d106a 0xa5c27c803b0242 0xe3e02f8167002e)) (q (w 0x107c0a1893f1391 0x2f40cf81a9041a 0xa5c01d818f071e 0xe3e02f8167002e) (w 0x15ec29d871b06b5 0xec13584050862 0x59c00b84f916b2 0x3344ba440580be))) (q (q (w 0x20d4183820d027a 0x1b7436b867b1306 0xd6c05e81131726 0xce417082f505ee) (w 0x5c14b838f080a 0x17c0b38b590076 0x2cac5d540cd98e6 0x3341c7c64f14fe)) (q (w 0x17c1c740cd80be 0x1232066c0cd062e 0x1f0413a81610326 0x200a1c7c05f10f2) (w 0x1154095838f142a 0xe3a066c0cd00be 0x17c22a88030256 0x33da1c7c0cd0646)))))) (q (q (q (q (q (w 0xe14132851d1a8e 0x1bac0ec89910e86 0x13e414b83010dce 0x101602f803b002e) (w 0x26942ff89ed1669 0x9942d6812488a3 0x264402f8a2f080a 0x5c14b83010dd6)) (q (w 0x33643e741258076 0x10e404a84650b52 0x138c4bb85f1070a 0x1bac4c88937024a) (w 0x17c01d82970602 0x13e400b838f0612 0x334190831d08a2 0x1f92092c4cd01ce))) (q (q (w 0x241c0c9897f12ee 0x17c01d88050f86 0x1016066838f0646 0x49440985db0fa1) (w 0xc8c184803b080a 0x107c1c24125819a 0x1bac4c88b3700be 0x59c1ad82970602)) (q (w 0x114400b84f9024a 0xc2402f80e70076 0xe3c066831d0642 0x13ac5fa8cd8824b) (w 0x24dc4f58b370862 0xa5c18086eb0dd2 0xbd4228801709f2 0xec18b816706b6)))) (q (q (q (w 0xc84184805f01ce 0x3361c780cd063a 0x336066812b0249 0x2c4401d87af09c5) (w 0x39e066805f1372 0x4961c289531379 0xc5e066805f0f61 0x28dc58380950249)) (q (w 0xbec18b81af034e 0x2c4401d8503030a 0x496066805f1372 0x75c2af84810ab5) (w 0x1a7c3408a430d56 0x26f4185883f11ba 0x28dc6808b0704ea 0x18dc01d81af034e))) (q (q (w 0x26e40fa8b1112aa 0x138c12080cd00be 0x17c06681251372 0x69c1c98b06824b) (w 0x26e40738125062e 0x39e066805f1622 0x122413486ab01bd 0x26440e4868105d6)) (q (w 0x228447c87f51486 0x1a7c351883f11ba 0x26f4185827104ea 0xe4c4f38095054a) (w 0x6bc0d38a37160e 0x8e418b818f035a 0x26e431b803b10a2 0x33458889550f3a))))) (q (q (q (q (w 0x39c02f80170aa2 0x26e464b804e81bf 0x26f451b805f019a 0xc1c376867b106a) (w 0x2c4414b803b13ce 0x334583879d01be 0x28544dc40df80be 0xc8418e885081cf)) (q (w 0x33407380de824b 0xc4c2ed40cd80be 0x34cc487890711f6 0xa9c35182d71322) (w 0x63c35c803b052a 0xaa40d38b130bba 0x17c53781af076e 0x138c537403b819a))) (q (q (w 0xee01d805f019a 0x17e44786591129 0x13ec2e98c011069 0xd32066c2970a02) (w 0x14e455d40df94fe 0xccc1978b39088e 0x61601d84e301cf 0x2aac274875d002d)) (q (w 0x75e5958b550aca 0x119c26f87451b09 0x17a40eb8721069a 0x111c02f862f0a72) (w 0x282c64581af0666 0xedc089818b0d3e 0x6bc0c7803b030a 0x61602784e31916)))) (q (q (q (w 0x14c4276829700bd 0xab433a874d0ebe 0x19dc53382df05ba 0x1a8441f827104da) (w 0x78c0c5865913a2 0xedc07a81130f12 0xec2a7877d0bba 0x3d648387aa80bf)) (q (w 0x291c60a86fd066d 0x13dc1998b3909e2 0x13c02f803b162a 0x138c0c781af1916) (w 0xdaa0ebc1850c36 0x2abc0a284470012 0x17c58a83331672 0x63c645804f030a))) (q (q (w 0x138c0d781d70c36 0x241c880de8013 0xccc59c8b1509ee 0x186c01d818500be) (w 0x138c64581af031e 0x24c42d94009809e 0x10041ec8507071a 0x13dc523886d0e7a)) (q (w 0x95c10e81430076 0x21d443487c104ea 0x3e421e80e080bf 0x37e0a1810f0536) (w 0x38618582910605 0x77402f80df10dd 0x87c439886b0a06 0x99c43482570446))))))) (q (q (w 0x5c54f87c104ea 0x17c073887480bf 0x1d0c58a801701c2 0x1a8c4c189db1322) (w 0x27240a1869f0d42 0x1ae44018a9f10d2 0x63c01d800910f2 0x138c64581a7035e)) (w 0x9809e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,2312459644815663563120083932143648),(2,14794586003383372562438),(4,1121520012474982447),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,1982578),(15,10847144907794660253719),(17,7261360160768999016160686343028808),(18,127242025229758921382625287),(23,127008760782983),(24,1171591),(27,127558852821160),(29,15704530991),(30,1058470171944542347),(32,1008926723255050264),(39,15100739608),(43,11693395901397533929811390012770551132068507861026),(59,1450038),(60,1085491219147604110),(61,74962255901851660701016143),(62,16980582514),(70,61662153550824910076674192),(71,1504284744283185166),(73,1612413468148555814),(75,113259361779727),(82,720662262310920328),(86,13825605775),(87,13577312604388663763017),(90,120410617381010),(91,614088687900872197106937569428),(92,4722776342875020197913),(94,123155503915032),(98,130307833077937),(100,7674638252319962136712),(101,139103993348269),(102,4243206032954845536281),(105,116562259968150),(106,1558296054712582203),(112,11585073224685896048666),(113,126035128894307208792604731),(114,846764701413171340),(120,124258908258418),(122,72544035363777968966328352),(127,98968060395688),(128,9150287690829002579996),(131,309521584070553912365539541018),(136,7416298266895443984529),(140,14462490561363849658374),(146,9335169525958701285505),(149,1843345),(155,60453080139239443955613830),(159,1135033564968001638),(160,2028448957264014187361745726824454),(163,8965694149300729634845),(169,1825580289944514897476308764278790),(173,8043627180838777684114),(174,1058472919313989746),(178,1135043455740813336),(179,131956428775482),(182,1139543212648169641),(188,6936745973573070520459),(195,157232310468630),(196,157232310468622),(197,157232310435854),(198,157231907782670),(208,15100780697),(210,15100780689),(216,80273610948643),(221,98967590600871),(222,94018043199622),(223,74962367019223544285446278),(224,124804368777350),(225,911232676960712175905661231149),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(239,14094557385),(243,9298244509318241714379),(244,1058460275534569670),(245,10847144907794660253702),(246,134155117174932),(248,11275657350),(249,15436406918),(251,157240564826126),(253,14020088508102268911676),(254,117269494288334069109948482),(257,9298240006267967348906),(258,9335169523762026840193),(259,9298280541963685781730),(262,1080987066341269532),(263,136905372598441),(275,2170465435547780508135207559380998),(276,139104932528309),(277,132505043869801),(278,10994736874783114616842),(279,10994736881380184383498),(281,11544125578),(282,15704883371),(283,15704875146),(287,1414190210337841178),(290,1062963875027443851),(291,98967926169768),(293,53199119357155448965939336),(294,9187573052624927801524),(295,132507057856737),(296,21270183498708504413061611276277768226),(297,1121528813870252205),(305,3367548648892260790728930442054176270729756678),(315,132503232192683),(319,1121528812594897041),(322,132506990682257),(329,11585654277002850959419),(334,11289920813158069854226),(335,282270278373146871828672757766),(337,12081062034),(344,1288079525166710798),(348,127243722429311588778786836),(351,2596396046595079620666413895909405),(359,427411269541433626037819477481425268195334),(360,1135030261064409104),(394,1085470876638642321),(402,9334867740801054752921),(410,138553498542138),(415,1522279352187379730),(417,132505379938511),(418,116009685147786),(424,13892763783),(425,174243681686432774924282416076835116040206),(426,1468216364308684806),(427,1468229558448218118),(429,8855446060664706367617),(430,576493741612023834),(435,21270183513565901759080624585122897954),(438,16980582641),(439,886401642377635721902182293551),(440,8523332621290513440904),(443,2028404386284037923462673126735878),(445,1080987069898670224),(446,1504313881341321230),(448,127007485673606),(452,128102769434758),(461,12175256455500821782538),(462,12175328513094859710474),(463,12175328519691929477130),(464,576510784042172430),(473,10201333784),(477,174245177351909006016041879820547385737248),(478,2596396037224760788993072257359898),(481,29922832695026112912244742),(483,15200626076826045120544),(489,9298240006266356580493),(494,12987016787981905813536),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(498,9298240006262598221958),(508,13355924648406880313355),(516,9298280541963685781685),(517,1504245711217672239),(520,262473514573395310948597170186),(521,1094501717742616780),(522,1135043460975304806),(523,1771099121151471960081),(527,8855446040870610395151),(528,124259512238194),(530,98967925956662),(531,129207314391179),(532,132505379938449),(536,1080990369439555686),(537,309519165923766777377276010522),(538,10738204726),(540,1080943082922696719),(541,11585541630937073680443),(543,1522266157712302098),(544,194620672491619),(549,1094503917571096746),(554,131956428775478),(561,7627107077052457967525339045756980),(566,6774948801943641015287354764525582),(569,1135043461982527668),(571,1135030261869715484),(573,1117015862554853409),(579,1116976276981882938),(580,2066283061724913541134),(585,15089733922307694616582),(586,1589821252104241226),(587,1558296054712647706),(588,1558296054712582170),(589,1558295504352788506),(590,5756032739715620012054),(596,138553498542134),(599,76473450479738995181469876),(601,8458366497383761163933457907425306),(602,76473745668179320563540140),(603,123314123386407213708361757),(605,16175079569),(606,9150670557278186635437),(608,563013731606028348),(609,12987052816778924777545),(610,1288082823701569558),(611,57491443542417847953778846112267059206),(612,94909310618605151255388186),(619,12987084341976316444752),(620,67797767510161627584789409332214644768),(621,12987084341976316379168),(622,12987084341976047943712),(630,194621209395299),(631,9298280541963685331113),(634,15705358563),(635,16242229475),(636,16242262243),(642,130306356682952),(644,8966158075591713243270),(651,73450914556265487023046834),(652,1135043459364692046),(660,1121529914053157040),(661,9187564043223227007144),(662,7627077366491404415415201427030088),(663,1103514964244193426),(664,891425031574052344718489354278),(670,576944138164639343426764243097),(672,126457931768014),(676,1080992019109970070),(677,623996742093032377854448730280),(678,1117024664621220021),(680,16980533429),(681,139104932528242),(682,91277921253038966408863758),(683,4103505916690493054526937070523963172245274690),(684,1612345298024603689),(697,1085497817761079469),(700,15503376519),(703,576524531696156754),(704,14942272563556993163270),(705,12323713114717175414801),(711,9187568539678109270162),(716,98967590600758),(718,9150666051479267508390),(722,1040448076048302222),(723,133606837895393),(733,544999334170386520),(739,1121529914053157045),(741,12765628834200420999227),(742,940873120095320660024565923891),(743,129206643695786),(744,103915124400275),(754,954879131560116373),(759,111833718681880553656836146),(761,15503851727),(762,76171477315286115515269330),(764,508960090381549647),(766,4125806661722910743014263376384913609589063714),(775,87964554371089),(777,9335169527061703123174),(779,1135041812513841332),(782,7708187196958688130282974519984208),(792,1121530461661241528),(794,14698496147),(799,16712098005),(805,9335174027362258354361),(808,1085496716772876464),(809,138555109154870),(810,3539072),(817,14351864145614343323654),(819,14499438098204019736582),(820,297135835857880420980431011864),(821,14647012050793696149510),(822,576519582752784426),(823,282267860300142206238763270162),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,138555110064257),(829,3514655),(830,3547451),(831,8634058125027579117706),(832,14315123789751604543522),(833,1062978718434410635),(834,136355549028477),(835,14647165183078376472610),(836,12685041810),(837,1080987069696835665),(838,5111763975227174353631102317748266),(839,10552551008594010005558),(841,6789217058629136621718),(842,131956025983003),(843,1734183115005916004366),(844,106696890622551815101317200),(845,623996741502407749189553766447),(846,3383583),(850,14315123807345938333762),(851,8707921672962785788108),(852,1058459725644046478),(853,3187043),(854,9334899240155895947312),(855,1228871),(856,132505044328587),(857,259997331267128355574866067462),(863,1612416766616059942),(864,309519165923712734181814820878),(867,4722830383870988599310),(869,316946806048744545341571121166),(871,65894057876144377401966614),(872,1135006073687965820),(874,123705259122711),(876,1558296054712647739),(879,3547447),(882,12322934001327489499150),(889,1053962173465305238),(892,128646484713515),(893,103915124400182),(895,80273610948709),(896,1035908187906162790),(897,38690238395625053528645649),(898,1080944184179867760),(899,15052993570294320398402),(900,702641815480746012),(902,1116972981198831736),(904,3394610777814538043406),(907,30226244894692669781499910),(910,3514703),(912,136905506783432),(915,3394610782212584636438),(916,3514721),(917,3383643),(918,1292583126337929242),(919,114363102060679),(920,9187564045425672847533),(922,101716369547318),(924,1053922586415644778),(927,127006882013353),(928,123155504037921),(929,3481935),(930,15503868111),(931,576514084792107040),(932,1135030261869674529),(935,9298276039463032750258),(937,576511335945879578),(938,9298167918433735606401),(941,114363102011527),(946,3481963),(947,70370891874318),(949,132506655137999),(951,8265082710607321956496),(952,12416606359),(953,1090000867430719627),(955,9187573050424495276232),(956,9298240005718076661856),(957,544997684231667760),(959,44131105699797614385815567),(960,113813010628743),(962,4722848401019082522671),(963,37782510941179011878092822),(965,132506990731433),(967,549957784193497929607120731413282958934050),(968,563003285842886688),(970,4888575750733854282908680588066872),(971,13872496542763753201752),(972,563003285842821152),(973,8855419053355559501905),(974,136355549028406),(975,1135041812513849533),(977,126458535780558),(978,76473708761182573151494313),(980,1085484072322023622),(982,16308682899),(984,136355549282433),(985,3506304),(986,15680250435441118732358),(988,1085496716705767562),(990,13208386729564038815782),(991,16309305557),(1002,1085490669324083278),(1019,133606301032658),(1023,133605831098514),(1035,4611951758295341178902),(1038,133605831172242),(1039,1049465170840174726),(1041,80273610948662),(1043,80273610948666),(1044,136905506963637),(1046,927821796849270862),(1048,981864992377716826),(1050,1288061932712206361),(1051,127008761233542),(1052,15503843478),(1054,708169410360348741612343779360),(1056,14094327960),(1057,15101190289),(1060,13490135175),(1062,139104933011640),(1063,129207314800794),(1064,9150666023438097121409),(1066,129207784521866),(1067,5387070839946763231283),(1069,127008761307302),(1070,1612398074918617126),(1071,127007821758663),(1072,576490992228941846),(1073,70370489188366),(1074,127008761307270),(1075,3383424),(1096,9298276004824792498305),(1105,1117015862554927120),(1122,1085484072321990795),(1135,14698586266),(1140,6308998163284021657614),(1147,114363102445707),(1150,103365435662481),(1151,128657559011467),(1153,16309248198),(1154,1008885488952279089),(1155,1080943079298834479),(1157,1067469673812541582),(1158,1720391),(1159,1360149213027319825),(1160,16309305554),(1161,936862535235272838),(1163,9150621011627119288416),(1164,1288079525166710806),(1165,94017909022854),(1166,1121529914053189863),(1167,3449209),(1168,123151745507355),(1169,91282754871981364071415822),(1170,126458467762203),(1171,10589007612394074669088),(1172,34155733486838173420224534),(1173,2066283055127843782678),(1174,576527280542253112),(1175,1139543212648112304),(1177,576514084523606048),(1178,4722884429266077171738),(1179,3481959),(1180,4722884455657577693222),(1182,576527279736946744),(1184,9150666051479267770566),(1185,16309248202),(1186,13960339591),(1187,1117024662808698958),(1188,116562259992721),(1189,3547423),(1190,8080619704192298385422),(1191,11142297321521979711530),(1192,9298244509314483322985),(1195,129758144512172),(1196,576524531696025650),(1197,11142315338119512449038),(1198,932354533937168400),(1199,981898531575742554),(1200,1135043461982617785),(1201,14020088512500382261301),(1202,14027399318),(1203,576487143736950822),(1204,72846340956976084891861126),(1206,14295441555),(1207,12416606354),(1208,120410617774219),(1209,123708950913169),(1211,1843353),(1212,103914385932346),(1214,11437499272096421175334),(1216,2842939),(1217,3416379),(1219,1134987379708313724),(1220,1008886590141939808),(1221,127007553347782),(1222,3440768),(1223,120410416455834),(1224,3481903),(1225,1396217593001721878),(1227,23878351220449002249256985),(1228,10588949044705781800982),(1229,42041866003515193329132112970132127888),(1230,940910601039015841510602686524),(1231,4722830383871055749134),(1232,3547439),(1233,3416445),(1234,1139547611231699122),(1235,1094504467595583658),(1236,34155733468823776454246414),(1237,3416411),(1238,114363102470286),(1239,9298172437973059895374),(1240,4464359791306953932825),(1242,576504186167099414),(1243,138555109933185),(1244,136355549806721),(1245,136354475286582),(1247,563003285641101341),(1249,13208413754460270542886),(1250,1117024664419311718),(1251,127558852665510),(1252,1288061931168702478),(1253,13060772240176380764199),(1254,134702188167317),(1255,1117019166458519654),(1256,1771099121151471960078),(1257,12765709902292852490266),(1258,9150670557827942449320),(1259,126454307012635),(1260,70370891841550),(1263,1135030266030686301),(1264,129206173802669),(1265,1135039063399211180),(1266,1080987070167130256),(1267,1117024659453255707),(1268,136351858401432),(1269,3449203),(1271,6494024117452704669832),(1272,1035907082286850064),(1275,120410819051670),(1276,1035947767102824487),(1277,1035951066040360999),(1278,9298244509318174343337),(1279,113812742193233),(1280,16624574905800796888285198),(1281,6383294111765882896523),(1283,896344759624742151614636867626),(1284,1288061931168702486),(1285,3416435),(1286,35063091961344752762634262),(1287,11142315338119445266446),(1288,614091105900292572029103235270),(1289,13651153631026661179442),(1290,1843357),(1294,21270183481367067735327128900281384994),(1295,1058466322848465038),(1296,129207784038539),(1297,1139543212648317098),(1298,139104933011682),(1299,129207784546474),(1301,1080990361922691111),(1302,139104597450987),(1303,113259361722383),(1304,4722776353871411855374),(1305,115462009725075),(1306,113260167282715),(1307,1117024658647949328),(1308,1085496717980573866),(1309,32644945066126123295170586),(1311,11585073225236054728730),(1312,109411771653779054783848495),(1313,3416427),(1315,129207784661199),(1316,508960090113040416),(1317,9150639029324163661929),(1319,13577312604388730871887),(1320,1085496717980852429),(1321,9298276038911934242894),(1322,16175079631),(1325,515045622976736181873918869526),(1326,7416487435123968778406),(1327,1116991675178483832),(1328,123708951322774),(1329,133605361270938),(1330,101716369547399),(1331,3449191),(1332,127007486197902),(1333,114363102093451),(1334,98967590600762),(1335,138554573062273),(1336,7564011842069356322970),(1337,16712007833),(1338,9150670557827942711496),(1339,120410147610774),(1340,115462614106247),(1341,1135044011537268948),(1342,10403102867),(1344,1008905284121591904),(1345,1094503917571063974),(1346,116562125267079),(1347,16711614569),(1348,1121530463741853896),(1349,1094503917638443174),(1350,1843233),(1351,132506252378321),(1353,1058460275534078091),(1354,932353984919879819),(1355,16309248150),(1357,9298276025712023183453),(1358,16712106153),(1359,9664118799),(1360,10551893424772149936153),(1361,1117027414004105366),(1363,2973983),(1364,132506990280809),(1365,1094504467595583690),(1366,563003285842837578),(1367,133055538430150),(1368,127007620407462),(1369,1099011915513651410),(1371,100953386305342292403806222),(1372,139104933011629),(1373,1139539912569716924),(1374,76171477310752275358351477),(1375,132506990739625),(1376,76473708761179823500034248),(1377,9150566928848098377817),(1379,1117020816128934038),(1381,133056410894537),(1382,576491542320398358),(1384,85772108693537),(1385,262466865186225991416331452422),(1387,1135043455203942416),(1388,1008926173768163386),(1389,124806650757288),(1391,576510785048805395),(1393,1053968764360220726),(1394,126457931743432),(1395,435806883542358030672054009992),(1396,12987052816778052313120),(1397,16711360617),(1398,576510784042172438),(1399,3408000),(1400,138555109154874),(1401,12766061198457352970266),(1402,563016481593065532),(1403,576529479565672540),(1404,3473536),(1405,563013732679901244),(1406,70370891874326),(1407,8458366497383761163934009743867930),(1408,16617317561419301641822431885672923142),(1409,1720343),(1410,563012083009781840),(1411,1117024659453255708),(1412,4612203964823819755545),(1413,11585037213481465954351),(1415,576493741612089370),(1416,136355549028410),(1419,576514084792041504),(1420,1720455),(1421,1058466322915647623),(1422,103365435777184),(1423,932356186828890247),(1424,1288079525166628878),(1425,14698012811),(1427,139104396075189),(1428,16309248135),(1431,1896072624640639046),(1432,1121528814205984944),(1433,4722848418062922276878),(1434,9335174031206992150696),(1435,136904701657257),(1437,9298240006267967250602),(1438,130306826453197),(1439,601692661014597148005957599258),(1440,1062978718636040331),(1442,139104530219221),(1443,13577366650333038387277),(1444,1896078671618916402),(1445,3514715),(1447,16712081577),(1448,1139544310682984601),(1449,76473524293741836055969961),(1451,16712097973),(1452,16980582581),(1454,14094483479),(1456,13355929156955920621615),(1457,1765467133854670854),(1458,6789108968389117878408),(1459,1288149350664634382),(1461,1139547611231772903),(1463,31131869222130632009891854),(1465,8892398125847945208020),(1466,114363102224523),(1467,6789194545029046280331),(1468,16711999657),(1469,123155772538913),(1471,65894057876142730685055054),(1473,14630174747),(1474,14698102867),(1475,28455182449),(1476,563012083009732650),(1477,828755250907390087),(1480,1228883),(1481,11437499272096421175318),(1482,1288149350664634390),(1483,123154966257689),(1484,14020088509750865256508),(1485,136903292166328),(1486,896308694488260742),(1488,4722803382066446860314),(1490,1139547611030405333),(1491,139103993176252),(1492,1080977166776803382),(1494,4722884429816101527578),(1495,679959),(1496,8338838141910135947288),(1497,2951834874649145163793),(1498,10469425179),(1499,810742502202212376),(1500,1053941280395296874),(1501,98967590625448),(1502,86446830160536372779540512),(1503,64080005226082965445083276),(1504,927840490828922958),(1505,1666466566462398514),(1506,1622099),(1507,1035941169227751463),(1508,900812294585450633),(1509,6789217058629136621704),(1510,16980476061),(1511,139104395829405),(1512,10551947481162623344672),(1513,16980541597),(1514,16979828853),(1515,113253321924623),(1516,810742502202146832),(1517,136905372401833),(1521,14698102859),(1522,64079857652130375701569672),(1524,1035926881885814886),(1525,14631010331),(1526,8043483048051938164750),(1527,16309198998),(1528,5030631862443092946351995080081464),(1529,16711852213),(1531,1085496717980950733),(1532,8597011493599558443158),(1533,8707921672962785812686),(1534,136904768422005),(1535,10552519474048621871126),(1538,8892389113699075989684),(1539,119856968712215),(1540,6789163015433339715729),(1542,1058459725174284427),(1543,15503794326),(1544,103915124400267),(1545,1630433370859986986),(1547,132506990485680),(1548,1121528812528042168),(1549,9150593950447943024690),(1550,119860592492571),(1552,11544125595),(1553,16309248154),(1554,139104597401773),(1555,1121528812595183789),(1556,9298280542513911201996),(1557,1135044011469906035),(1558,1288061930967343126),(1559,1103511116020621519),(1560,7600761190282103619606),(1561,1094498968560287878),(1562,1819518574713471015),(1564,94018513068170),(1565,1008919572671488015),(1566,91282533493029285021474830),(1568,98968060395691),(1569,8265123213312120324128),(1570,10552519508133482332182),(1572,123315045737123898500644930),(1573,222109000056931),(1574,123617129618052973334986786),(1575,108203325476538538166509615),(1576,114363102445583),(1577,1914089222441812010),(1578,129207314800787),(1580,1103514965116666063),(1581,1085487920612253835),(1582,14351864159359312551942),(1587,1085496716705767594),(1588,1085496717511073962),(1589,119857170497679),(1590,1288072927291637782),(1591,14351864157160289263626),(1592,12765583798204147130397),(1593,139104933011644),(1594,8264825962540426330138),(1595,132506722099345),(1596,11437526291494759424041),(1597,767614100285683728870908674075),(1598,59822521789457141373682874577469112358),(1602,132506251952273),(1603,14942159963120948363279),(1604,139104530112700),(1606,576514084792033297),(1608,856755455886031752880697458721),(1609,1008926169741352987),(1611,15100747921),(1612,6936754982421794029713),(1613,9297861641219789971484),(1614,100953866267494516076961806),(1615,1288072926284922897),(1617,127007485714570),(1618,5903665253400882323595),(1619,9298140877039728304144),(1620,136905372786872),(1621,1360181098864492558),(1622,9298140911124588765262),(1623,6936754982421794078865),(1625,14631002247),(1626,9150665990444492906513),(1627,7563885732483294199953),(1628,9334831712004035788945),(1629,55617266144289887205113992),(1630,8080601732130087682126),(1631,62871780292669494613074056),(1634,1612398074985766950),(1635,810742502202245148),(1637,9298244509318241558704),(1638,9298212975316300472413),(1640,57495520299320238845096499909224529946),(1641,1080917242319331386),(1642,1121531013698781384),(1643,85768417001505),(1644,108203104088588605979025455),(1645,1139543212648317100),(1646,9150666051479267647654),(1647,76171219020334487643259057),(1648,139103456174248),(1650,123155772473377),(1651,9150666051479267508358),(1652,16617317561419301641935026824428068870),(1654,79171347234849),(1655,936862535235281035),(1657,131953543487632),(1658,113253590360079),(1659,8855364976073895190575),(1661,123705595469969),(1662,1080949682677350433),(1663,85771570864144),(1665,37782510941179011878010897),(1666,981883686357368922),(1667,85772108308513),(1668,1139543212648358057),(1669,136354072559643),(1670,1094503917571096749),(1671,79168729899023),(1672,98967925956720),(1673,435807185773817442327222927495),(1674,747788327321254800621033611302),(1675,12322906976431257542670),(1676,101166680875153),(1677,4722848400468722704410),(1679,981888633891168346),(1680,1504246261309030447),(1681,106390194929469433955590176),(1682,1292577078822649870),(1683,76171182131337843545833642),(1684,138553095847963),(1686,815239503753166984),(1687,1135035757279698987),(1688,4722848401019082498074),(1690,8560244127685135614088),(1691,846763051944411281),(1692,1135039612953878697),(1693,132506654998697),(1694,71333560125763489681776779),(1696,8670987639219748421766),(1697,9150512881256066572303),(1698,1134992876326101017),(1699,1504311682318065711),(1700,8264992619920727711840),(1702,139104396075196),(1704,1837511533753065478),(1705,134156727787698),(1706,56825306493165181198278796),(1707,13208337187767570735142),(1708,1139543212648317117),(1709,16980058293),(1712,34758794281953104350093326),(1713,3357676757270472687630),(1715,1288055334098911249),(1717,1053968764360220730),(1718,1288072927291588630),(1719,139104530112690),(1720,91277847448039477437923375),(1721,14905446625006609326090),(1722,1094498418536603798),(1723,1085497266461343889),(1724,1085494517749383337),(1725,72845344589573134576918664),(1731,1612371136950886438),(1732,13208544363248182157350),(1735,11585483105583132950578),(1738,1013430326843285711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2208675 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e0898197082d 0x19e4135828715ae 0x354c00b40df8ca6 0xb7c15e82cb052e) (w 0x1a8417086770672 0x2b5c0cb8aa1132e 0x10642158a8f0a32 0x2bc408980df09ce)) (q (w 0x2433c81650ca6 0x5c22585a681cf 0xe3402e822f052e 0xfd420c851907be) (w 0x87432986790a9e 0x63c0c586a30e86 0x10541a78a8280bb 0xe428581f1004a))) (q (q (w 0xddc00b84ed002a 0x147c5788223052e 0x1aec3a6805d0b8a 0x229447086870cea) (w 0x299c16f82dd05d6 0x1a5c35081b50cee 0x37c0c5827104da 0x2b5c02f80950226)) (q (w 0x594073818f035e 0xec2a786790ca6 0x32d2012c2ab0012 0x44c495805f05d6) (w 0x35343ce89e7146e 0xce40c781af034e 0xb1c32640398076 0x1fd202ec31d0072)))) (q (q (q (w 0x1fe46a680df8cba 0xc74004803b00ba 0x39e593803a80bb 0x4ac67940f9804a) (w 0x96012805d01f2 0x1763298d6115e1 0x59432982eb032e 0x3e6004828515ae)) (q (w 0x13cc4ab410f802e 0x78c20a810f028b 0xec0ea80090ca6 0x26bc34684e6821f) (w 0x43c04c826104be 0x1684004828515ae 0x26bc273410f8cae 0x2646428ad6830b))) (q (q (w 0x6162d08009030a 0x97c0c281af0d19 0x17400b418584c2 0xec2c385b90a2e) (w 0x63c34d84df0516 0xbac0f1841509c6 0x43c00481650ca6 0x39c0128657030a)) (q (w 0x20645848af080bb 0x194c0b284e3034e 0x2402e80e71202 0x5c1278a8a821f) (w 0x10540ec803b021e 0x24012865303c6 0xb5440b410f81ce 0x63c0d3869b1032))))) (q (q (q (q (w 0x13920c2c9010ca6 0xb8418d83390b7a 0x25458484891032 0x194c14b8009032e) (w 0x614004890102ca 0x51400b8af1052e 0x75432981e3082a 0x2401d828515ae)) (q (w 0x19c406e8302834f 0x87c11186390392 0x282c13285d70ba6 0x1c7c38c89a10cfa) (w 0x2bc414b84e9193a 0xaac01b8653002e 0x7840ed81b303b2 0x51447088a51202))) (q (q (w 0x75432981e3082a 0x14641fa85c104d6 0x69c2df84191a86 0x43c142802501ce) (w 0x17602e80090076 0x87c06689b10bf9 0x1a7c4c18a0b060e 0x2c1c4f381911412)) (q (w 0x44c00b8297142a 0x2714588859d09e6 0x1e7402781db03c6 0x7640d9805d0d0a) (w 0x242a782ab004a 0x163432740258076 0x49401d802510a2 0x2b6c66d404f8012)))) (q (q (q (w 0xc846a6405d8076 0x9401d804f00ba 0x3e40c28268809f 0x15ac00b821d052e) (w 0x1d0c1ef838d1a1a 0x63c55086a31322 0x12f40b286530672 0x2641fa82f915e2)) (q (w 0x9f42e184190a32 0x22442c4828515ae 0x13c33c803b004a 0x3494550405d8012) (w 0x194c4f08ad1071a 0x9f42e183f502ca 0x26433c803b0b12 0x146402e831f15ae))) (q (q (w 0x162414285c30832 0x13c33c889104fa 0x96004803b004a 0x13e471865711c1) (w 0x1aac3af829718f9 0xbac340867515e2 0xb7c13681b505c6 0x78c02f869705ba)) (q (w 0x19e42d0803b0a9e 0x1a845338677009e 0x25432981130316 0x7bc08f404f832e) (w 0x11e4238851b01de 0xfd428c8bb3069e 0x10546bc85370ed6 0x2b5c0898197009e)))))) (q (q (q (q (q (w 0x194c0b282830976 0x940fa80090cf2 0x2ac42e7842e809f 0x47c00381ef0466) (w 0x74423c847101de 0x764104803880bb 0xe60048025009e 0xd8c4a3807b1765)) (q (w 0x193202fc0b3069e 0x137c4cd805d18b2 0x74c266805f1506 0x24012804f1a12) (w 0x65c01c80b30076 0x37c3fc40398226 0xe40958a3680bb 0x13c684879d00ba))) (q (q (w 0xe6004803b004a 0x1cfc568811300bd 0x28dc02e84cd142a 0x2401c82810f3a) (w 0xec012804f1a12 0xe419787b08073 0x940278d090012 0x16a428540398076)) (q (w 0x27c35589d109da 0x88c10f83770d02 0xa5c0f1803b0a9e 0x26c137837680bf) (w 0x17c134894f013e 0x23e445288e1108e 0x264417182eb05be 0x1a8c495867714ce)))) (q (q (q (w 0x20d40c881430d42 0x1e740898b1103c6 0x17c50a8b0680bf 0x244e2802503ea) (w 0x2d4c309405f8072 0x17c02e407b8f4a 0x94027803900f6 0x264bb803b0012)) (q (w 0x7545ab84f712ad 0xf2466a84f6804b 0xce412489e11472 0x943aa827d0b86) (w 0xec1b6862f0012 0xd3201ccca9169e 0x161c027c75517e6 0x2d3c29f80390b12))) (q (q (w 0xe601d800906da 0x191c1ad82130671 0x24537803b0b1a 0xc8c29e835a80bb) (w 0x182c02e864f0642 0x18bc01c8a6f0c1a 0xe617b800914e6 0x16341a6854506b5)) (q (w 0x8742748567144e 0x260c50583070ba6 0x272400b869f052e 0x8a4426860b0286) (w 0x29bc0b3841f041a 0x63c01d800908aa 0x29cc01c819f0352 0x17617b862f0bd2))))) (q (q (q (q (w 0x8745138a39009d 0x2644285826909d2 0x78c35086a314ce 0x11dc09f80951392) (w 0x14fc254833505a2 0x1741b68b4f1952 0x6a40cf8a730a3e 0x2417b8039031e)) (q (w 0x306407840398076 0xb84145829709d2 0x78c49582df0a16 0x2cc42e0813f0a3e) (w 0x2dec01d827d0b12 0x1a8453386770286 0x44c19a8477185a 0xe405e836d0952))) (q (q (w 0x2fcc614404f8012 0x1f5202ec36d16ae 0x25405182d1083a 0x24c51c405f8012) (w 0x2dbc36d821d126e 0x1ee0f1803b05be 0x11a4224833302b5 0x18042f1862f089a)) (q (w 0x1ec1458297002e 0xd3409f851f00be 0x2cc42e185c1063e 0x9f42c4804f182e) (w 0x2d3c01d805d0eaa 0xdb42548113066a 0x13e0048039017a 0x17c5cb88e90ad5)))) (q (q (q (w 0x1d54613827f0792 0x2d3c28181e3004a 0x2f41b684a90226 0x161c1a580090072) (w 0x29ea02ec03b009e 0x17409f891d0a66 0xec1b6804f0696 0x13a4506404f8012)) (q (w 0x18cc01b85e905c2 0x192a02ecb790c56 0xc845d3405f8656 0x162c02f822906b6) (w 0x59c14b805d16f2 0x29bc01d8b6b002e 0x115401c80bd0226 0xd6a02fc009009e))) (q (q (w 0xd343058bf3184a 0xa5c02e805f0a72 0xec5b58b79002e 0x1154089816714de) (w 0x2401c80bd009e 0x2a74178835a80bb 0x29bc01d8c250c5e 0x2f142ea405f8012)) (q (w 0x13a41a78a25002e 0x24dc505850b0a1a 0x44c16f86db0dae 0x10c40f18039017a) (w 0x17c2f4845500ba 0x147c004804f14de 0xbd4065835a8073 0x13dc14b80390c66))))))) (q (q (q (q (q (q (w 0x17c30685ff002e 0x1154537816700ba 0xe6004803b009e 0x13e0c783150e81) (w 0x2c8202ec2871aed 0x3424102405f8146 0x26e401d89b70b0a 0x26e203dc0090072)) (q (w 0x2401c89b71a9a 0x26e401d8d590076 0x24e0048039136e 0x1dbc04c8cab0ad5) (w 0x10a41a188a30faa 0x1d5c4d08a2d0c0a 0x2afc497851f0a16 0x1614670828302da))) (q (q (w 0x78c4dc803b136e 0x2401c89bb139e 0x1ec04984f709d2 0xe44dc89b71a9a) (w 0x26000803b0012 0x244798b33118d 0xee3d680168073 0x2c3c3a987a10b99)) (q (w 0x14aa03dc00910ce 0x3242049c2530b8e 0x28c3b34099872a 0xf4404640bd8012) (w 0x33616282c302f6 0x40c1c38bc90269 0x280206ec1d31796 0x37e0da81b70366)))) (q (q (q (w 0x2aca073ca4b11dd 0x327a07cc5f50c12 0x43e00483ff124e 0x2182092c77f1059) (w 0x2449a829704c2 0x5964d38016827f 0x1fa20b3c4f31051 0x5b608681130d26)) (q (w 0x1d7c34081c30601 0x31740fc81e304c2 0x4fc5c982df0926 0x22b441588b302da) (w 0xaac051809f112e 0x2f5c14b82f10c36 0x19dc67a88670eea 0x2432a867d131a))) (q (q (w 0x363c11488b882db 0x28c5eb8cf5052e 0xbc432a867d02da 0xf1c0a0416d8012) (w 0x219c57e847f090a 0x22e20a0c009137e 0x1fa4089814116b2 0x22b441588b31012)) (q (w 0x30ec051809f112e 0x63c0d181af0352 0x9ac1438bd702da 0x1afc3194141802e) (w 0x5060a08a2e82db 0x5a0c2c44f002d 0x180c00b41a78542 0x75e30380168387))))) (q (q (q (q (w 0x5a0eec5e1002d 0x178c00b41ef8bbe 0x8362798016840b 0x13e2114c5c90c29) (w 0x176400b422f8b92 0x94e2e48456849f 0x5a12bc00909b9 0x24310425f8bfe)) (q (w 0x9fe004862284db 0x5a142c445002d 0x242da429588a6 0xa8600485ae8537) (w 0x1902152c0090c89 0x2426d42a78012 0xb0e00484d68553 0x16da168c0090c85))) (q (q (w 0x244ec42d58012 0xc1e2e4877285c7 0x13da18aca63002d 0x243a343178b92) (w 0xcce0048acc865f 0x2aba19ac5f5002d 0x2d1400b43378b92 0xd8e004886686b7)) (q (w 0x14b21b5c0091259 0x2d4400b43858012 0xe460048654871f 0x2bba1c9c0091319) (w 0x243d943b78012 0x10060048af887b3 0x5a202c00915f9 0x172456544159556)))) (q (q (q (w 0x10ae4818016883f 0x24ca218c81d002d 0x17243cf443d8012 0x111e0048938888b) (w 0x5a224c0090afd 0x1d3c00b444b934a 0x113e5948016889b 0x2af2228c009162d)) (q (w 0x1efc00b44538b92 0x115e0048af688ab 0x2c3a232c7ff002d 0x2cfc00b44678012) (w 0x308c00b44778012 0x120654b801688ff 0x1e12242c0091461 0x31cc00b44898012))) (q (q (w 0x2457f8016891b 0x127e5b58016891f 0x2872231c00908c5 0x244b344a58012) (w 0x12ae004899e8953 0x2e8225dc0091369 0x241ae44bd8012 0x132e0048bac86bb)) (q (w 0x2a8a1ddc0090775 0x245f644d78b92 0x1376559801689b7 0x24f2272c00917e1) (w 0x2461844f18012 0x13de6b7801689e7 0x5a27cc00915d9 0x35d400b41bf837e)))))) (q (q (q (q (q (w 0x144e00486c68a0f 0x5a28cc911002d 0x104c00b452d9286 0x14d600487528827) (w 0x51e00b8009028d 0x294a29cc0090d9d 0x24365453b8b92 0x14fe0048d228a7b)) (q (w 0x5a2aec0091879 0x172430b457596ae 0x145e28b80168aef 0x2e22bdc0091269) (w 0x2a2c00b40b98012 0x1636004866c8aff 0x218a15fc009057d 0x17242c745918012))) (q (q (w 0x5c00484b28b1f 0x167600489588967 0x5a297c5c90a5d 0x2438145a39572) (w 0x16a659a80168b4f 0x5a126c24d002d 0x20a400b45518aa2 0x16be00487948b5b)) (q (w 0x306a2d8c0091a35 0x241d045b38012 0x136600484d88743 0x31d22dac0091885) (w 0x289400b45b78012 0x16fe64480168b73 0xef22e3c0091a61 0x241a943bd8012)))) (q (q (q (w 0x17360048c8c86a7 0x5a2e7c777002d 0x18fc00b45098a12 0x176e61980168bb3) (w 0x5a2eecbef002d 0x1fdc00b45298a52 0x17860048a5a8bbf 0x15a2f1c00915bd)) (q (w 0x1c8400b40578012 0x94600482508bcf 0x12721b3c00906cd 0x51400b40098012) (w 0x24e0498016828b 0x5a07cc0f9002d 0x17240a0401782ce 0x59e51789228283))) (q (q (w 0x314a0bcc06f02f1 0x100224ec40109d6 0xd3c460895f0f6a 0x2234223888a8b93) (w 0x3940af81768be3 0x2354638881882bf 0x6b60d686d48beb 0x21a22fdc5210f79)) (q (w 0x17f6446888b19b2 0x204a2ffc2970665 0xa5c2d84601832a 0xc8c64c87348c07) (w 0x1ca426184c68c0b 0x1f02261c3d91696 0x1dc19c44c7992e 0x6643f182f700ef))))) (q (q (q (q (w 0x128c260886e8c0f 0x414064834d0792 0x15142f4816b02de 0x11c3198a9d0276) (w 0x200c19186fb10fe 0xbdc19c8309032a 0x4a44b24545831e 0xce41e78605069a)) (q (w 0x15441c784250c9e 0x11ac11446098646 0x1dc32682ef0c0a 0x1f0419186090c0e) (w 0x6640cd88030fc6 0x63c5468871032a 0x131e26388708c0f 0x322304c1950326))) (q (q (w 0x109409780870c0e 0x1dc17786050e6a 0x200a03bc18f0646 0x10d203bc0770c12) (w 0x63c03b87e30332 0x1f040c7860e80ef 0x1f8a03bc077086b 0x6440ca8193098e)) (q (w 0x63c09d41919006 0x131c0818424898f 0x6440c780cf0c0b 0x63c0b783388c0f) (w 0x30c0c7813b0322 0x30c30280c68187 0x30e0c8818f0c0e 0x18160c7802d0271)))) (q (q (q (w 0x12b40a88af508ed 0x208c03684a310de 0x21a4344887d0c0a 0xce42a2830902d6) (w 0x2fc03b887f01f6 0x64467d88710186 0xb441140bf831e 0x4ea23bc06901d6)) (q (w 0x34205fc18f017e 0xb4411807f084a 0x3ec08180bf031e 0x4e40618191098e) (w 0x21c39a40bf831e 0x5c2061c0bf0322 0x109437d80c708ee 0x6440c782ef05e6))) (q (q (w 0x11de06180bf0252 0x34b42128031018d 0x131e0c784770186 0x208c0348a7101a5) (w 0x1bec06880c7098e 0x3ec1798735084a 0x11dc0998d2d020a 0x6440c780bf0186)) (q (w 0x11c37d8190817f 0x109419c40c3817e 0x6440c78103025e 0x30439a8338884b) (w 0x30c212817b010e 0x10d40c8818f017e 0x2a340cc8870817f 0xb8a05fc0bf0fc6)))))))) (q (q (q (q (q (q (q (w 0xe8443440c18122 0x252c1c840c3817e 0x109631d84508323 0x193a21ac13d0995) (w 0x12aa23bc3210b26 0x24dc20044c7812a 0x164e2fa88c68a8b 0xb622fac73b0551)) (q (w 0x21ba00fc2db003e 0x33a16dc8690742 0xfc09d46058162 0xbbc179800e8c0f) (w 0x26240ca87088c13 0x26240cd80128c17 0x183e58e81f08c1b 0x22ea308c13f0b21))) (q (q (w 0x99a309c80b032a 0x31bc34081db04e6 0x88c30886158302 0x15ec4d0830f0616) (w 0x50c42c83910996 0x232c44d88d1110e 0xc2e03b81951066 0xacc18c824104c9)) (q (w 0x30d42e9461785fa 0xc04244821f0882 0x19c43a586f70c2e 0x5fc0a481e303c2) (w 0x184419982df029a 0x19f436f89a1052e 0x185e1c989eb0722 0xadc4be89cb0ba5)))) (q (q (q (w 0x19c430a874b0566 0x132c2bd821f0446 0x45c08a817d0b62 0x268436f89eb0c2e) (w 0xade14b83910726 0x201c40288150002 0x18dc18587fd101e 0x3a4078407780ee)) (q (w 0x11ac16689cd0216 0x108407684808217 0x3ac24040ed8862 0x1c4227882301d7) (w 0xc2e0c2852d0942 0xb7c218c6df0721 0x10e0218130889f 0x9fa235ca9b11a9))) (q (q (w 0xeda30bc91f0a3e 0x7ee0fd861f9346 0x1002310c5710939 0x9d426346238e86) (w 0x24408681f6898f 0x1896170858e83ef 0xfb224ac4950551 0x1cb2053c0a71292)) (q (w 0x1f0c5ff83ed82a2 0x25417146278f92 0xfb61f689188c57 0x5ca316cc5105c5) (w 0x221a31cc06700e2 0x329231dc8bb07da 0x33643e8463f833a 0x105a320c7c10f9e))))) (q (q (q (q (w 0xe3424a441784ea 0xd439783f307ea 0x16a42a34035805a 0x1241c589871446) (w 0x73c1c6834d155a 0x6f40e581c1039a 0x7a408f89891062 0x2a142f98cef07d6)) (q (w 0x11bc07784371292 0xf9c69a4049850a 0x6fc2b68a270a8e 0x6fe0de81cb0382) (w 0x28aa0f4cb21120d 0x1f2224ac2670536 0x12540f482e30336 0xe443ba867b1342))) (q (q (w 0x15ac2b7836307b2 0x27e40cd8416892b 0x125220bc7c91186 0x1ac1f5800107ea) (w 0xa140df83b1118a 0x83441b41bf8122 0xe1c282856a87d7 0x2ac489891b0762)) (q (w 0x27ec482853c870f 0xfd40df88d1122e 0x2ac4898387118a 0xa14077810d0002) (w 0x11bc08e83eb0092 0xbdc31841bf8122 0x15ac12783cf069a 0x244c48d83b11442)))) (q (q (q (w 0x11bc0df82850156 0x209a0dfc11d0092 0xec4418860d09f2 0x43408e81bf07e6) (w 0x6fe024846f01de 0x3d42da84f9082d 0x12b401a40f58e82 0x43407a8000806b)) (q (w 0xd0c019815d0092 0x47c4a2828508de 0x2252024c0ef037e 0x2e4a07acd63006a) (w 0x21bc4428ac30c4a 0x19dc39d825701ea 0x189c350869d012a 0xfd40868bff0c76))) (q (q (w 0xb41f9838d128a 0x3bc08f874108de 0x27945168001086e 0x3bc297811f128a) (w 0x3d62378049066e 0x125a0dfc19f02e5 0x221a12bc9df17d6 0x28fa1c3c2a90e4e)) (q (w 0x21c431d88870922 0x34a451f8894879f 0xe1c1e784ad10fe 0x95c0cf815b0612) (w 0xfd44c189ab0e76 0x2ffc489869f0d3a 0xcdc2348001086e 0xec406083f2870f)))))) (q (q (q (q (q (w 0x6fa1c3c3871062 0xec41f9806900c2 0x244a1e7cce50c1a 0xf3c1c38a2d13ca) (w 0x14bc08680f5023a 0x12419b846901de 0x27fc15040f588de 0x15bc29087750122)) (q (w 0x159c386836305c6 0x7045168ba50e0a 0x12b43938826870f 0x20c45f48387130e) (w 0x7340e783811312 0x43408e8c390396 0xcdc077852f086e 0x22121c0c46f0092))) (q (q (w 0x20bc45e87eb19d2 0x34a401a84b91132 0x4342028451087a 0xfd4086863b002a) (w 0xfcc1c680f50eb6 0xe0408f846f005a 0x192201ac43701de 0xe1e5d2885b0ac2)) (q (w 0xf3e45d8ac30879 0x43421e83ed090d 0xb41e783f3071a 0xe3401a83870c76) (w 0xb41fa841d07e6 0x4341c0811f0eb6 0xcdc077852f086e 0xd1407a846f0092)))) (q (q (q (w 0xcb41918ae6806b 0xa40168c250c9a 0x182a014c18f023e 0xa6014811d17a6) (w 0xfc441380910e21 0xf942b6841d071a 0x20c44c384ad0382 0x43408e8c391312)) (q (w 0x11bc07a80350052 0xa607780490a5e 0x132a1c0c1990fc9 0x6643f5438782a2) (w 0xe1c184815a879f 0xe041e78d07031e 0x2fc077802908d2 0x1242378337006a))) (q (q (w 0x28fc4c0849a870f 0x56c443830902a2 0xe341c388bb16f6 0xa408f802d07e6) (w 0x10dc01a818f017e 0x12419b846901de 0x11bc07a8c0d08de 0xd65918a1e8053)) (q (w 0xd40de81c10ad9 0xa450f83ad005a 0x175a014c46f01de 0x208c38084eb10ae) (w 0x3bc21b802d0e72 0x1c042638012806b 0xfca009c8230e0a 0x216c1c989eb006a))))) (q (q (q (q (w 0xa40c2822f068a 0x2ff43eb404988de 0x13ac2fd851f0892 0x299c26387d10c82) (w 0x62a07ac1e30726 0x1f4c46884390336 0x78c4c980f4870f 0x18aa07ac3910dbe)) (q (w 0xf3e3e788cd0336 0x2fc1f5ca9f05c5 0x19ec1c383cf01ea 0x29c000886507b2) (w 0x4343d48049000e 0x8bc221846f086e 0xfaa024c029030a 0xe1c08e80f50e82))) (q (q (w 0x4340008013079e 0xf6433d80ef086e 0x1241d7834510b6 0x4e0c28029045e) (w 0x1cbc1f8860d0181 0x3bc08680130686 0x1241d7844308de 0x27ac01a83f08027)) (q (w 0x11bc00989490726 0xebc1a2885b0886 0x614014822f0092 0x328c55885a48027) (w 0xd6237898b068a 0x7ca024c9910801 0xa4117803310ca 0x2ffc31f8b94814f)))) (q (q (q (w 0x18e403083f28183 0x4fc56c40f582e6 0x2fac309818d092e 0x3040c780bf01ea) (w 0x3040348a948183 0x41ec867b1696 0x10dc0868007023e 0x11bc19b846901de)) (q (w 0xa5c5a440c18026 0x1c0441384eb0726 0xee458f88230e72 0xd2c07784370182) (w 0x216c009846f066e 0x29e014822f014e 0xf6433d8bff0001 0x23ec697890e8183))) (q (q (w 0x4fe086862c81eb 0x4fc14289490181 0x11bc0538013021a 0x1f441b387d88183) (w 0x1f0c3e287cd0f76 0x233c3608886827f 0x66c04a80f504ea 0x31419c40f5827e)) (q (w 0xc8c0ad864f0252 0x19ec07a8386818b 0x41c889a107b2 0xfd44a48ce5018a) (w 0x23140148013021a 0x47c23780a7050a 0x2fc0c780ef000e 0x31623788f70182))))))) (q (q (q (q (q (q (w 0x3d63e186d90f91 0x4fe306811d0e81 0x4fc17180910cfd 0x4c23780ef021a) (w 0xfc2009c0c50052 0xa14009894908de 0x8944134013814e 0xb439c87010a26)) (q (w 0x3bc00080130122 0xa1406280350052 0x4e06080bf014e 0xfca014cd9507e1) (w 0xa41f8840d0772 0x47c4b980aa8053 0x11bc0778029005a 0x6ac05540298026))) (q (q (w 0x4c016811f09ce 0xf9c2b6403581de 0xb40de81c1006a 0x22014c02901de) (w 0x4271818f142a 0x43401483f10836 0x47a014c01308de 0x3bc014800712ee)) (q (w 0x164c44940138026 0xb634c82a88053 0x129a01ac10902f1 0x77a053c3af02ae) (w 0x4c23840ab8026 0x17f40a885908183 0x9ac2e2851f0b92 0xe4453389a10aba)))) (q (q (q (w 0x24418b8a210726 0x4140df40c587d2 0x319c084c34d01df 0x184062851909ea) (w 0x1d14053806b00d2 0x2324590889480c3 0xd8c33d87a1054e 0x340c476406b87b2)) (q (w 0x233445f888b0f9e 0x78c54f80c2818b 0xe4c533850f13f2 0x14641c784e9018a) (w 0x33b444340c38002 0x2fc0f182df052e 0xf6433d83cf17fe 0x30c09fc3930cee))) (q (q (w 0xfbc1fa8343083a 0x29c0008a1500c2 0x1842030c34f0e8a 0x21d445f888b02a2) (w 0x223c4e188928187 0xb7c28f829714e6 0x21a20b9c1e30a1a 0x5cc05f886f09f2)) (q (w 0xe4c53386770186 0x1d141a78001021a 0x1c08f8013014e 0xc6c07786188187) (w 0x3be34482050646 0x15ac048856f00d5 0x1e1c43f417380ea 0x2fc438886f10d2))))) (q (q (q (q (w 0x314597839282f3 0x5cc5ba89ef07ea 0x3bc539851f0432 0x27840078309033e) (w 0x8142f483230636 0x1941e940ef8d12 0x29ac0378d2680cb 0xcb4191806501de)) (q (w 0x4140bd40ef93c2 0x1a4037856b1216 0x13d4032817700ca 0x19600987450a32) (w 0x3bc032838f1575 0x30c28c84e909ea 0x28540cf810d00c2 0x4c05380ab0e8a))) (q (q (w 0x1c08f80c1069e 0x1464061847080c3 0x1d1403083b109ea 0x1ac408440658026) (w 0x1c41d2806700ca 0x186003811f00c2 0xf82032ca2f0b21 0x1941ec8c1d0e3a)) (q (w 0xd3c0008067945e 0x2140df407188e2 0x138409f8000814f 0x67c086846f0a36) (w 0x11b2038c10d00e2 0x1c743bc83e116fe 0x451783d900d6 0x11c410685e9069e)))) (q (q (q (w 0x146410284e115ca 0xd340cf8071050a 0x18408680a7085e 0x25c2038c007023e) (w 0x137c34580710886 0xce415183090646 0x82c108834d085e 0x74c02580470432)) (q (w 0x4b403080a7033e 0xa22038c007023e 0x30440b8808300fe 0x67c096807116ee) (w 0x1822038c007023e 0x67c038813b1406 0x5da038c007023e 0x99a053c19f0106))) (q (q (w 0x1c744d083e1178e 0xd7c055c3d90722 0x1a2c1a6838b069e 0x5dc271808506f6) (w 0x23f41098001145e 0xce413580a7001e 0x49c0948061033e 0x47c03881050206)) (q (w 0xd3c05540a7800e 0x30613582130716 0x1904515825b121d 0x109c21581670aba) (w 0x26841c98a67145e 0x7a468a40c38722 0x5e406284ab03c6 0xe4433d89a10186)))))) (q (q (q (q (q (w 0x297410d851f07b2 0x1c08681f30182 0x45178c110646 0x67c271868b06f6) (w 0x3041af83708183 0x67c271837b1822 0xea411a80748183 0x2dfc45540c3884e)) (q (w 0xf6438e846d07be 0x2b411a8075071a 0x3be3458001145e 0x158c4a0834f00cd) (w 0x3bc1d5807507aa 0xdec056800116f2 0x17c68a40678d16 0x241c67b867b1342))) (q (q (w 0x12ac0f183d90722 0x30c0bc8067018a 0x138c34580c1069a 0x43400080ad145e) (w 0x304418f8323033e 0x414093812900c2 0x29c0b78007023e 0xbfc337406780e2)) (q (w 0x99c17280db0476 0x37c16e82df04d2 0x13fc167888c80eb 0xa84582825b04de) (w 0x78410d851f05aa 0xf7c19e807503b2 0x164460e86950072 0x1dd44d0867d08da)))) (q (q (q (w 0xd8c1c8871d0cee 0xc240fa83d90726 0x267201cc32302f2 0x1e841f088ab195a) (w 0xf641b1834f0e3a 0xc8c1848039066e 0x2bec461403987ea 0x1de416884c1199a)) (q (w 0x1c7403587a108da 0x18bc1ec85e906c6 0x128c000856b0072 0x138c048806d13c6) (w 0xa044f780c70192 0xc7c608816f00ce 0x41405383090646 0x4340388129024e))) (q (q (w 0x1c08f819f00a2 0x194000403980c2 0x182409d804700cb 0x67c18f8c1102d6) (w 0x2fc1714067827a 0x4f447e806480d7 0x1b6086859080cb 0x45178039027a)) (q (w 0xcc4063407180c2 0x40c0ad4075825a 0x1c403a8d19001e 0x1940318069033e) (w 0x18401c815700ce 0xe60868007023e 0x86c142804b0699 0x19628b81f30a82))))) (q (q (q (q (w 0x12e02580470859 0x7cc1a68427083d 0x12c09d821b020a 0x332c2e2858700ca) (w 0xc8c0d08007157e 0x67c17982830672 0x2b94234813a8097 0x144c0624065869a)) (q (w 0x15ac1fa821d00d6 0x161c1d5842707aa 0x55c0614067810a 0x19c27a844d027e) (w 0x2146bd80ad145e 0x14dc2a1821900ca 0xce41918bdb0096 0x74417982830546))) (q (q (w 0x684000819f03a6 0x1c0268bca80cb 0x19c1a3808c80cf 0xa1c13e800f0206) (w 0x19e608819f16ee 0x1a40638a2f00d9 0x9f40418171027a 0x19c094812d0c12)) (q (w 0xe400080651822 0x1c08f819f00c2 0x10840ad4039821a 0xb844b788270bfe) (w 0x67c19588230382 0x4a401c810d023a 0x19621882dc80c3 0x2752033c11d0399)))) (q (q (q (w 0xa1c6bd406b8ae6 0x161c2a5406d8346 0x2944602407193aa 0x27542ca807080eb) (w 0xce417b8bbe80e3 0x9dc5dd831f0116 0x962c3834b004a 0x2fa400581250955)) (q (w 0x57a042c5990022 0xa1c00080850636 0xf242e18c2704d6 0x15ac1e683ab0746) (w 0xd2c5a7802518d2 0x30840bb40258b0e 0x15ac1e881d50636 0x161c1a38a750792))) (q (q (w 0x3401c881e810b 0x17040e88233000e 0x15ac042827713aa 0x9453a83430792) (w 0x1e2c3834b068e 0xa1c00081250909 0xe8c1e48bc10b86 0x14742b4834f071a)) (q (w 0x2b6c0058c691062 0x2eec00781bb0022 0x15e2012c5870f16 0x2efc11881cd00c2) (w 0x22c19c825901ca 0xd2c012827d063e 0x332012c587000e 0x7542e183390846))))))))) (q (q (q (q (q (q (q (q (w 0xc1c11940858636 0x16f40bb80370ad6 0x161c3c583c907a2 0x57a046c31b03aa) (w 0x8cc634856b079a 0x91434140a78b0e 0xc6c0ea8587014e 0x2140ea8145011a)) (q (w 0x1e2c38007004a 0xc7c0bb806f046d 0x8dc0068034804b 0x165412c8025033e) (w 0x337c56d831f0116 0x13d41a58bcf1a72 0x1be0a184ca806b 0x6a440681430b6d))) (q (q (w 0x337a042c18f0346 0x2361038b310812 0x29e3a280131071 0x102a056c15502e9) (w 0xcec05388970c46 0x143a060c853067a 0x227442981e30a8a 0x3061a0833b0182)) (q (w 0x21aa061c10d0901 0x74c01b40c18182 0x62201bc2a3041a 0x170a062c09d029e) (w 0x44c20240c98852 0x18d40ac40cd8fda 0xa540de40db8946 0x3be1d6831481bf)))) (q (q (q (w 0x65c46b81a50fb1 0xd32084cd450332 0x15e406f411f981e 0x162c20a83ab08ea) (w 0x8341ad811f144e 0xa542ed833481bf 0xda092c20d001a 0x339a01bc2a30a9a)) (q (w 0xd1c01b844d03a6 0x8342328285023e 0x47a01bc579024a 0x161c01b411f8bba) (w 0x6f40398415023e 0x47c5138579024a 0x16b41264037841a 0xdc106811f0756))) (q (q (w 0x744620403781be 0x3c42bf81a703e2 0xdc0de82950bbe 0x83408f8a270af2) (w 0x2f402c8c6e806f 0x1e8c22240738182 0xb62b8802c81bf 0x137208fc4f501d9)) (q (w 0x333207cc0f903ae 0x17a40ee412780fa 0x31463781fc828b 0x10f4197867b07f6) (w 0x2d8a0b3c0c107b2 0xf7c1f1866707f6 0xf64171871d022e 0x2c9c257416f8182))))) (q (q (q (q (w 0x5ce4a48a9282e3 0x15e4019836902b9 0x234464b87d28067 0x205467e81950326) (w 0x126024895a832f 0x20d0c11b08e9 0x30411341a7817a 0x6f6060866a8357)) (q (w 0x19c2002c0c10009 0x30433941bf8182 0x766060855683af 0x1c1a0efc0c10d49) (w 0x30433141e98182 0x81e060866683e7 0x124a105c0c10b01 0x30413142138182))) (q (q (w 0x86e0608c488433 0x321a113c0c10949 0x30463742318182 0x8de0608376846b) (w 0x12da122c0c118b9 0x3040a9424d8182 0x98e060829e82a7 0x19a213ac0c10775)) (q (w 0x30415f42778182 0xa7e06084d88513 0xd4a15fc0c10779 0x3041b342d58182) (w 0x15e0608056860f 0x7f2167c0c1059d 0x30458041fd8182 0x9460608250862b)))) (q (q (q (w 0xada196c0c10c29 0x3401c40c18182 0xe60cd810e801b 0x128a087c1950511) (w 0x1a742fa4289875e 0xf418b852c856f 0x111c3e7403d875e 0x19ec6b387d113e2)) (q (w 0x33941a780ed07b2 0xebc62d83f300f2 0xa240348157027a 0x1e6000803d09ea) (w 0x2a7c3e886030f85 0xf6433d81891ace 0x4f407683358002 0xcde01e84f50512))) (q (q (w 0x193a19dc03d023d 0xc1443f856f0612 0x1be4264886916c2 0x55c09e8ae310ee) (w 0xedc52183910cfa 0xc16000803d0512 0x75c2918d51088d 0x222c41285fd03c6)) (q (w 0x23ca19ec603111e 0x23f463c85490c66 0x97417083090432 0x25f414b84cb01c2) (w 0x204c3f981e30af6 0x20ec46d88e5111a 0xc1408a8113067a 0x299c08681890032)))))) (q (q (q (q (q (w 0x19ec4d086df0cfa 0xf641c88393080a 0x1441eb83370676 0x1e40008157027a) (w 0xb7a00cc289007a 0x27c0f1833d0532 0x18442c8888b111a 0xe4c53383910dbe)) (q (w 0x9bc070832c8433 0x20ec46d888d1026 0x45c0c0833d0aba 0x19f45338219022a) (w 0xcec1c883931342 0x1e400c80bf032e 0x402883d7007a 0x29a41448157027a))) (q (q (w 0x661d7828900d2 0x70400c8c551a81 0x355a01ec6350032 0x8bc01740798a4e) (w 0x1b445328cba805f 0x224063828104f6 0x1d240cd87d9007e 0x138c0c0c18f11ae)) (q (w 0x63c4c38849069a 0xec08487fb0bba 0xec0188986832f 0xa1c3284197832e) (w 0xff404741c18846 0x66c3ec81c111f6 0x10043a180a311ae 0x392047c18f09c6)))) (q (q (q (w 0x7064c380470ba2 0x1fec0c78181018e 0x66c3ec80890332 0x20c0c74911ae) (w 0xdbc47d408f811e 0x9c017806d11da 0x1d240c080010162 0x299c47a819b0fb2)) (q (w 0x235c43f808f0726 0x65c48088b9151a 0xf7c2aa829a804f 0x23ec00083fd0146) (w 0x1d0c013826b050e 0xd8c20089a10eea 0x22e404788f50722 0x2a3446b819b0fb2))) (q (q (w 0x40608894804f 0x212c471828711f6 0x2a40e0402f90fe 0x2524017818101a2) (w 0x6541a58197031e 0x6643fd87490112 0x2a3446b819b0fb2 0x4d41668576805f)) (q (w 0x9c17b84750c5e 0x235c0cc87fb005e 0x9e0cb818f151a 0x3a41a68361130d) (w 0x25b44c3402f820a 0x444099834d0056 0x1d2423c8475005e 0x63c2718027031e))))) (q (q (q (q (w 0x235a013c1090ff6 0x64c0cd881b142a 0x1ee2013c0270fb2 0xbe20785871682) (w 0xa92036c39907f1 0x1fa2047c311047e 0x1a02054c8b705d6 0x36408b82e903e6)) (q (w 0x13c44b1808f072e 0x54406a805f0db2 0x170c1c0851f0ade 0x1edc14380010b8a) (w 0x1e8416183f507fe 0x19ec5a587290cfa 0x1fd41ec839106c6 0x1fe43ee87ef0bf2))) (q (q (w 0x1fec3f584ad017e 0x2c6c1d6803c811f 0x3660cd87d2807b 0x426043832702f5) (w 0x1272088c3fd1299 0xadc158405780ae 0x8d40fe4181895a 0x19ec39480c515d2)) (q (w 0x64e256884b11c6 0x11420cbc13d0a69 0x1c741fb83df077e 0x81c08c41c187b2) (w 0x77c23e832e8233 0x59c23e81de8433 0xf6433d80c5046a 0xa2608984ba845f)))) (q (q (q (w 0xa5c4be812305bd 0x17645df41238dbe 0xc34111832c8563 0xe44265857b1342) (w 0xade05f80c10c22 0xc5c6bb8bfb0b85 0xadc3fa87310b12 0x1f940a886030fe6)) (q (w 0x2fc11c827b0002 0x5843f587dd0fde 0xbc418d804e8587 0x132a166cb4f176e) (w 0x2fc06082b70622 0xa0417a8338856f 0xc460a882b6860b 0xb343fa80010fca))) (q (q (w 0x1fac3ee87ef0586 0x15d4161c1610e82 0x13340cc80411a0e 0x1fec07183b6859b) (w 0xc9e18483230fca 0x63c1668bb7060a 0x341c16187410fd6 0xb3626681990082)) (q (w 0x75418f80870561 0x1040c782c3059a 0x66468384cd0e82 0xb0e4f48d1883ab) (w 0x1fac14083270671 0x1e5c22f8534859b 0x100c00e871702fe 0x1e426a84d307fa))))))) (q (q (q (q (q (q (w 0x14843bd850d0956 0x299c1b1879303c6 0x10543f9401d8726 0xa6c68b838d0ade) (w 0x1fa405183fd0dca 0x1c7400e87f1014e 0x1fbc1b183d90eea 0xce4000826b0fd6)) (q (w 0x2edc18d804f0fea 0x10405f87f9059a 0x1d040ea82c3031e 0x1e60cc84cd1a0e) (w 0x8cc1da824f1761 0x22403f84751482 0x19345df810d0ade 0x1fa402f8d5b0c9e))) (q (q (w 0x42df82c30fd6 0x164202fc7e50646 0x72c04882951606 0x252410a8cbf019e) (w 0x8ce21b8534842b 0x2a1410a8d5b05f1 0x100433d876500be 0x1f940a8833107b2)) (q (w 0x1fac0c783230b7e 0x341c26687410082 0x17e03c819903aa 0xaee16382bb0409) (w 0x1fc4163c4e9189d 0x31dc4e384550fea 0xaec5db8217042a 0xe3421b8a790c1e)))) (q (q (q (w 0x54406a86d90662 0x1d0468382c30fca 0x17c3fd84ad00f2 0x426680410fd6) (w 0xe4c53383d91696 0x6640ea87f9031e 0x10dc0cb40d5817e 0x65e16282bb02ea)) (q (w 0x179429a813d02e9 0x81210ac437050a 0x8544208ae508e6 0x2edc10b82090afe) (w 0x2d2c04c87f3032e 0x23c1ec84d50e3a 0xb0c0c780d50fd2 0x1e43a08d0703aa))) (q (q (w 0x1fac02f87fb095a 0xcac26681990082 0x12b4083405f80f2 0x1f943fd8151052e) (w 0x17fa03cc3090646 0x1f743f784c3022e 0x2047c1510ff2 0xc441c04099856e)) (q (w 0x1fbc02787f50002 0x1e40b084cd0fba 0x262027c0bf1a0e 0x341c0b087dd0fde) (w 0x1043f5815100be 0x1fa204cc199099a 0x17ac04785af083a 0x1fcc6a687fb095a))))) (q (q (q (q (w 0x1fd414380010c06 0x1e43a081510132 0x13c17080bf1a0e 0x1fac0ea87f900be) (w 0xe040cc84cd0082 0x7cc28086808083 0xa5c10f82230ba6 0x8da027c3c3036a)) (q (w 0xc0c1ae821f0446 0xb7202fc3910cfa 0x6140ad407993f6 0x221c2ff82bb052a) (w 0x83403c408f858a 0xe440ee86df00f3 0x23c19c40998bfe 0xb0c1758a810636))) (q (q (w 0x23e1d9811311aa 0x35619c8d191a91 0x2a0404385ff0561 0x35417082f10656) (w 0x44c0c78887011e 0x23e05f80410766 0x99412182fb059d 0x30ec2ad8d6d00da)) (q (w 0x14544e384e91156 0x1d9416e89fb03c2 0x19ec4d086df0cfa 0x16cc1ec83910802) (w 0x44c4658887044a 0xbd400088cf0766 0x7d417082170412 0x11344fe84f480db)))) (q (q (q (w 0x16cc183828b11a2 0x233c0e988cb1066 0xc1c468410791ae 0x232c41980bf09de) (w 0x41a0cbc8d7119e 0xc8c0cb85b3052e 0x63c0368339110e 0x23c0008041017e)) (q (w 0x1b7c03c844c80db 0xe44175828b052e 0x1e608988d50b66 0x7742b785e9054d) (w 0x2a1c285410792ae 0x13a410688cd13f6 0xe4c3d08a67020e 0xa2c14b88d706c6))) (q (q (w 0x27ec227410783a2 0x1e40838b79032f 0x1041d981130002 0xc8c18481d3017e) (w 0x104443818f0672 0x19203cc06d011e 0x17fc2bf806593f6 0xb8410b8209110e)) (q (w 0x44c047806d00f2 0x402083b3017e 0x194000406d834a 0x154418388d680cb) (w 0x1940198079919e 0x221c2ff88cb1066 0x2a04143800111a2 0x1a02047c27b0502)))))) (q (q (q (q (q (w 0xadc1138245043e 0x41e05f80c1052e 0xbac17388d50aea 0x20cc0b08015011e) (w 0xaac08988d11196 0x9ec0d288871502 0x403682870502 0x5605f80410766)) (q (w 0x41c1c881e10245 0xbac17388d50aea 0x232c41983b3017e 0x221c155800111a2) (w 0x20cc03c408f8082 0x1e644388d11196 0x3e401b846f02b9 0x17fc2ba806500f2))) (q (q (w 0x221c00a81f1011e 0x9ec0d28a810226 0x58403682870502 0x402083b3017e) (w 0x545468b7a802b 0x106103870a802b 0x63c00a84e30e81 0x206c0808814802b)) (q (w 0x47400681ca80cb 0x1e611a859080db 0xbcc5b2806d0271 0x23e0c78015008e) (w 0x31c067808901a5 0x56c082812f0252 0x42400840c78672 0xd6405840cf81f6)))) (q (q (q (w 0x5dc044807f069a 0x4a40188c6b08f2 0x33c0ad80c7020a 0x2c6191833905de) (w 0x5dc17780870da1 0xc7c36840cf8672 0x46c01340d38636 0x31a013cc6b00d2)) (q (w 0x1b44013808701ca 0x34c19c80cf05de 0x63c00a808f0162 0x39403480c6804f) (w 0x1a6043817702be 0x347c19c82ef1a0a 0x2a0418f8068819f 0x33c25680d505de))) (q (q (w 0x63c00a8a8d004e 0xc41254027811e 0x1a65408989007e 0x1392018c0310399) (w 0x4bc068842919ba 0x33e170817b020a 0x4cc086899903ed 0x3b406780bb02d2)) (q (w 0x2b6c5328a6d0376 0xbbc17b82e10062 0x2ee0ab81550672 0x1ce40308a7710a9) (w 0x29b407680010c06 0xbbc05f8adb14ca 0x55c0aa813d002a 0x33c68981cc819f))))) (q (q (q (q (w 0x55c03484d10176 0x23c05f8a8d02aa 0x63c19c82ef004e 0xd643024069802a) (w 0x29941a6847906fe 0x1fc082812f0252 0x5dc69b8089010e 0x63c00a833900d2)) (q (w 0xa5c229859c80d3 0x1fe21b85770c5e 0xcac03f84350941 0xc7c56d8a6d01da) (w 0x1a418483230636 0x9e04780bf004e 0x30bc1f2852b01bd 0x18bc12884450e72))) (q (q (w 0x1bfc14b82f70002 0x297a034c00b0362 0x29b4076806915ea 0x30442e880d315b6) (w 0xc24191831b063e 0x9c04780bf002a 0xccc5d7859c80d3 0x1fe53682970bd6)) (q (w 0x1b44326806109ad 0x2b6c52f80ed00fe 0xbdc170808f017e 0x63c034833905de) (w 0xc4125407f802a 0x5da018c1cd007e 0x1fc043803102ae 0xc60c78069002a)))) (q (q (q (w 0x1a401880fb0159 0x3552018c18f002a 0x3ec008808714fa 0x32bc56d403f8236) (w 0x2c4063844d18d6 0x56c082847504a6 0xbbc01f896f05ee 0xfc03080698672)) (q (w 0x63c00a833905de 0x1ea01fc031011e 0x4c416407b82a2 0x40c680a308ca) (w 0x43403d848f0d3e 0x29b40a8800b15b6 0x28fc0a28b9880f7 0x1ccc395867d0f42))) (q (q (w 0x29b40a88adb0db2 0x2a0403d8b9100ff 0x174468f868901a6 0xc8c18d831f1822) (w 0x9c018803f0612 0x9e0478a8d017e 0xc6081811b0269 0xc40e7800d0269)) (q (w 0xc617781030c0e 0xc1c31b8b3b0e71 0x58405f80ed0182 0x1bfc56d824714da) (w 0x2c008800f0362 0x54411980f0807f 0x3fc56d86d1095a 0x21943568bc080f7)))))))) (q (q (q (q (q (w 0x16a452f801d17d2 0x34140a882b700f6 0x2a0437f81b1007e 0x2b6c007800b0022) (w 0x5840188a6d1a22 0x63c05f8015151a 0x9ec143826b011e 0x3c2008c0270002)) (q (w 0x12b415b807f086e 0x1bfc0d88d0502a2 0x2b6c0058a81007e 0x1a240698a6d1a22) (w 0xc8c18d8c110ba2 0x9ec00080110612 0x2fc0478027050e 0x2a02008c161151a))) (q (q (w 0x81200eccc7032a 0x119c1458297052a 0x50c31b83130c32 0x11dc03b803a804f) (w 0x25b408d802711ae 0x9ec19c82f7017e 0x6544438015031e 0xdfc2cb834c804f)) (q (w 0x2044f780d104b2 0x11d423881cd025a 0x171c467403b9632 0x14d412781630196) (w 0x10dc0c286130c9a 0x11dc03b84f70076 0x221c0a18001002a 0x9ec19c896f032a)))) (q (q (q (w 0x61405a403f831e 0x119c14b81471176 0x9c01f87490626 0x2fc0ca88870286) (w 0x2a3400888fd003a 0x27bc69e4027802a 0x187409680670ade 0x9fc2ee84d509a2)) (q (w 0x8142f4896106d6 0x1cec31b82e1031e 0xfe1b187a10f26 0xfa03dcb031725) (w 0x2fc03d81a112de 0x9ec19c82f705c2 0xe4436f8015031e 0x326c14b859c807f))) (q (q (w 0x61412b861280f7 0xfc21b807b00ff 0x2fc31b83d91696 0xce417b8819101a) (w 0x740c7880504f6 0x44546801511fa 0x13441b5403f804e 0x2fac29a85e900f7)) (q (w 0x10dc0c286130c9a 0x1dc427b803a8103 0x1dc04084750236 0xb8401f881b08ee) (w 0xce417b8819101a 0x23f400e818f04f6 0x9c0088a8d002a 0x362408682dc804f))))) (q (q (q (q (w 0x3f4344403b83c6 0xfe5f2813b09ee 0xc5a040c329008e 0xca2043ccdb1a12) (w 0x2a34008802700ee 0x23e30088ce8113 0x23c3018cd7110d 0x3f423480b517d6)) (q (w 0xca40438be50276 0x11c17980890002 0x5405f818f003a 0x21e0138a8d0022) (w 0x203c14b82510001 0x2fc0ca8cd70ffa 0x203403788868113 0x2fc047808900df))) (q (q (w 0x1c741be89e08113 0x202426583d902fe 0xfd4037819519ae 0xc246bb80890b86) (w 0x1d2412a827b017e 0x21c1908011151a 0x2d45f540ad804e 0x11142bb82b712da)) (q (w 0x205417b862f0002 0x335c3fe880f00ca 0xc840088015032a 0x1bc0568027010e) (w 0xc240088a8d017e 0x20400e406f804e 0x63c00a801100de 0x2060138a8d0656)))) (q (q (q (w 0x28ec4ef838d0a59 0x203404787790866 0x179a043c74911a2 0x6141d389171736) (w 0x51c49b88bb0a16 0x13a446689fb170e 0x21c4f0820302ca 0xc8412482550e92)) (q (w 0x50c000832b0102 0x4440688d1110e 0x1bc0138309151a 0x13a4486850e8103) (w 0x38c30980ed030a 0x2e1c1db81e3126e 0x2fc0b288110002 0x277a056c195102a))) (q (q (w 0x7ec57d867d0876 0x1d24056808f0722 0x2a34190824904aa 0x65440a8cd70612) (w 0x11c179803e811f 0x23c00ec01d0652 0x4400a818f0102 0xfe0378027151a)) (q (w 0x1154238851115c9 0x305c2e18429050a 0x9c12a8d770b82 0x7401f828700de) (w 0x540c7802700de 0xeca8d0022 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,2312459644815663563120083932143648),(2,1805962143481282566),(3,1085496716571181213),(4,702640709861376022),(5,98967590600839),(6,10537328779),(7,98967590600843),(8,10537279521),(9,14161666199),(10,1245217),(11,1121525515335147634),(12,14698537099),(14,12080783393),(15,767611684168065468537604784168),(17,7261360160768999016160686343028808),(18,8633855443250588131468),(20,104581233990652157318070354),(22,616531922665428433212449357856),(23,132506923425997),(24,815239504021627025),(25,129208119517298),(26,8892384610649137119389),(27,129208119640178),(28,436899746691596305),(29,886458764343973439813024407599),(30,129207314809039),(32,1472695771055865862),(33,55616823422429918951276679),(36,481917598943272974),(37,596757224233951233014787940491),(39,4125794401421121043079227024865435404541706246),(43,20605366676720917908702815054700265506),(46,132506990534801),(47,247606143921333798935885725702),(48,833252252995215506),(50,9298276037809067155484),(51,779206858309255306),(52,4422030812249770345118575258419345),(53,74962293182703257513205928),(54,761194658957287570),(56,76171477306276165736333480),(57,963141228878316783730038145047),(58,1085496717980836020),(59,9335133488363374272545),(60,14351814606018979151882),(61,4464634536727041998881),(62,16980582514),(63,856730677777210562181012799521),(66,1008894836948598843),(67,2810220604971565139490182783530922013354106906),(68,70730425291431097663979553),(70,9298280541963820024039),(73,9187564043225106022514),(75,113259361779727),(76,40546220792347730606979562415950520342),(82,720662262310920328),(83,1892559),(84,9150512885651294593079),(85,69520835046726002199093262),(87,13577312604388663763017),(88,626463552829582023043606323345),(91,614088687900872197106937569428),(92,409860005374984217),(94,43433863675930),(95,442401),(96,20605366691575290173057595742850654236),(97,14697775127),(98,1288079526508888075),(99,4422030812249475183700397530423438),(100,1085497266796888209),(102,8264825944945488822298),(106,554652754681563242751472050272),(108,1080943082923106337),(109,120410080510090),(110,63173163291923003515019408),(112,11585073224685896048666),(113,126035128894307208792604731),(115,9150666053128802877545),(117,120406926319730),(118,15168397426),(119,1058466322848104562),(120,124258908258418),(122,12766128762896788373520),(124,9150643533480057020530),(133,1103506163989913714),(135,3689785713937504026653),(136,66196436765371994835517454),(140,16321753051493542756696070),(143,128658297282674),(146,76171477279255113835266162),(147,75264266329084560239501405),(149,1843345),(155,60453080139239443955613830),(159,69521499751050090746601494),(160,75263233144817881511747599),(163,563012631691485213),(169,222846737750257574251306500102),(173,8043627180838777684114),(179,2028481148239097785172451578347543),(182,13208990254245236752422),(183,16949624535606124955602605064518221834),(184,9335137998015014060238),(185,1058462474557333643),(188,9298167939318281584662),(192,37782510941179011878092814),(194,14698569842),(195,157232310468630),(196,157232310468622),(197,157232310435854),(200,287),(201,71284962740797043295105438308400103447),(203,69521499201562003577888790),(210,15100780689),(211,5301862426),(213,264949393471234821048244518918),(214,123705863102487),(221,98967590600871),(222,1787947744971800582),(223,1823976541990764550),(224,436892599731879950),(225,136905640812658),(228,14905419600110310195234),(231,99515601338502),(235,1841990940500246534),(236,500916249596007452945182747866694723174472),(238,134155586650226),(239,1747451636638908488),(243,9298244509318241714379),(244,1837523629186318408),(245,10847144907794660253702),(246,134155117174932),(247,134155586912370),(249,1751918947952836614),(254,14315123814493904920648),(257,9298240006267967348906),(258,134154512908402),(259,1769933346462318598),(261,1824007879146037254),(262,129208120270962),(263,136905372598441),(265,1842004685469474822),(268,960678044181284150342656262176),(269,15053106169082507141192),(275,309515235143798960622326333474),(276,1117027411990839411),(277,132505043869801),(278,10994736874783114616842),(279,164713282907300588285135744695686408699927),(280,1823983689890152463),(282,1751930493898776586),(283,247605841542286926641138581510),(287,1414190210337841178),(290,1751932692922064902),(294,15052993577442286829597),(296,309517352276634317415055220770),(297,981901281160478835),(303,139104933027954),(305,34456525915544701768908806),(310,1693419988130267224),(314,2515318406800869481699318296150048),(315,36271464338120168576712728),(319,1693419988130267192),(322,14295916658),(324,355814610286411801),(329,11585654277002850959419),(330,14161174642),(333,1657386792527724592),(334,11289920813158069854226),(335,1010265462141132823407404638240),(336,1657386792527921232),(337,12081062034),(338,1711436585126035516),(339,1711436585663037500),(340,1585320401323032608),(347,2332756909094143012550364593618970),(348,127243722429311588778786836),(351,30225359365397192252907546),(355,108207236222316459504099375),(360,1711436585662906428),(362,2332742054721878788405404268511246),(365,119850391568398),(369,2147663886),(386,1121499672650973329),(387,309519165923802806174831992866),(389,14697775158),(394,2028481147634191950828891317288966),(395,15436898419),(402,9334867740801054752921),(407,53332488683552),(409,30790016974870),(410,1053921485359677466),(415,1522279352187379730),(417,132505379938511),(424,13892763783),(426,1468216364308684806),(427,1468229558448218118),(429,139103389261938),(433,413),(437,66528238829624),(438,16980582641),(450,931039717331005828323848421448),(452,128102769434758),(456,432),(457,420),(461,12175256455500821782538),(462,12175328513094859710474),(463,12175328519691929477130),(464,50031738748942),(473,10201333784),(475,416),(481,29922832695026112912244742),(483,15200626076826045120544),(492,428),(494,12987016787981905813536),(496,1504246261309030414),(514,2147696662),(517,1504245711217672239),(520,262473514573395310948597170186),(521,1040451924674576498),(527,127008224387187),(530,4612212999513684181024),(532,132505379938449),(542,53332220182560),(543,1522266157712302098),(544,194620672491619),(549,1139547610090455154),(550,9298276030114096889970),(552,53332488618016),(555,68727262249052),(561,931043344219167655751412285492),(563,32989308665882),(565,9298276029017134923869),(571,16980517037),(573,1117015862554853409),(575,14698102898),(576,14698070130),(580,481918149437308975),(582,139104932561010),(588,1558296054712582170),(590,517973337956999210),(591,1139547610694869106),(596,26391433527334),(597,463901001410535438),(601,1032495794575179479080858001434),(602,76473745668179320563540140),(605,43433863675926),(606,436899196801646618),(610,1288082823701569558),(611,508963386433069073),(613,517946946456313882),(621,981870484633419790),(630,194621209395299),(633,927827288299667478),(634,15705358563),(636,50031738748950),(643,1013424829016227954),(644,8523413658592525467762),(649,463901001343385614),(652,15168323698),(660,1121528813869990002),(662,14698496114),(664,891425031574052344718489354278),(666,50583642456090),(668,8043708236829399711766),(669,9298276019114752237646),(671,12986944727088460570656),(676,1080992019109970070),(680,16980025458),(681,139104932528242),(684,1612345298024603689),(686,11142887389280432676878),(698,16711590002),(699,1135041810433212531),(700,15503376519),(701,517946396431958042),(703,1058473471284396146),(705,12323713114717175414801),(710,58830449360938),(711,9187460449436949430387),(712,1745010702),(718,63779392602162),(721,139104932438130),(723,4612167956919938048017),(727,596749969571990183645884940344),(728,481917599077490714),(732,139104932872306),(733,544999334170386520),(735,139102516641906),(739,481918149437284378),(741,12765628834200420999227),(742,53332488609809),(743,9187518995683692052594),(744,103915124400275),(750,14295416946),(752,62871780058454819286024214),(753,50032745381907),(759,111833718681880553656836146),(760,8634112117636982063142),(765,108203325485551235583762470),(766,108207494967626950399967279),(768,1053928081825996833),(769,4243233054552609906714),(772,101716369547403),(774,8264798949741574537249),(777,1008926173768138785),(779,1896143544348737592),(783,381),(784,4612203994514123972650),(827,3449143),(829,3514655),(830,3547451),(832,14315123789751604543522),(837,1080987069696835665),(839,10552551008594010005558),(842,131956025983003),(851,8707921672962785788108),(852,1058459725644046478),(853,3187043),(855,1228871),(857,259997331267128355574866067462),(863,1612416766616059942),(874,123705259122711),(876,1558296054712647739),(879,3547447),(889,1053962173465305238),(892,128646484713515),(910,3514703),(916,3514721),(924,1053922586415644778),(929,3481935),(932,1135030261869674529),(960,113813010628743),(967,549957784193497929607120731413282958934050),(968,563003285842886688),(972,563003285842821152),(973,8855419053355559501905),(980,1085484072322023622),(990,13208386729564038815782),(1043,80273610948666),(1051,127008761233542),(1054,708169410360348741612343779360),(1057,15101190289),(1060,13490135175),(1063,129207314800794),(1070,1612398074918617126),(1071,127007821758663),(1135,14698586266),(1150,103365435662481),(1151,128657559011467),(1154,1008885488952279089),(1159,1360149213027319825),(1164,1288079525166710806),(1168,123151745507355),(1170,126458467762203),(1172,34155733486838173420224534),(1186,13960339591),(1188,116562259992721),(1189,3547423),(1190,8080619704192298385422),(1191,11142297321521979711530),(1192,9298244509314483322985),(1195,129758144512172),(1197,11142315338119512449038),(1198,932354533937168400),(1202,14027399318),(1204,72846340956976084891861126),(1206,14295441555),(1211,1843353),(1212,103914385932346),(1214,11437499272096421175334),(1223,120410416455834),(1232,3547439),(1236,34155733468823776454246414),(1238,114363102470286),(1249,13208413754460270542886),(1252,1288061931168702478),(1257,12765709902292852490266),(1259,126454307012635),(1263,1135030266030686301),(1269,3449203),(1275,120410819051670),(1276,1035947767102824487),(1277,1035951066040360999),(1283,896344759624742151614636867626),(1284,1288061931168702486),(1285,3416435),(1287,11142315338119445266446),(1288,614091105900292572029103235270),(1289,13651153631026661179442),(1290,1843357),(1301,1080990361922691111),(1303,113259361722383),(1305,115462009725075),(1306,113260167282715),(1313,3416427),(1315,129207784661199),(1316,508960090113040416),(1319,13577312604388730871887),(1322,16175079631),(1328,123708951322774),(1330,101716369547399),(1331,3449191),(1334,98967590600762),(1337,16712007833),(1344,1008905284121591904),(1346,116562125267079),(1348,1121530463741853896),(1350,1843233),(1359,9664118799),(1363,2973983),(1364,132506990280809),(1366,563003285842837578),(1371,100953386305342292403806222),(1376,76473708761179823500034248),(1379,1117020816128934038),(1384,85772108693537),(1385,262466865186225991416331452422),(1389,124806650757288),(1393,1053968764360220726),(1396,12987052816778052313120),(1397,16711360617),(1401,12766061198457352970266),(1402,563016481593065532),(1413,11585037213481465954351),(1420,1720455),(1435,136904701657257),(1438,130306826453197),(1443,13577366650333038387277),(1445,3514715),(1454,14094483479),(1456,13355929156955920621615),(1459,1288149350664634382),(1465,8892398125847945208020),(1468,16711999657),(1471,65894057876142730685055054),(1473,14630174747),(1474,14698102867),(1476,563012083009732650),(1477,828755250907390087),(1481,11437499272096421175318),(1482,1288149350664634390),(1486,896308694488260742),(1490,1139547611030405333),(1492,1080977166776803382),(1495,679959),(1498,10469425179),(1500,1053941280395296874),(1502,86446830160536372779540512),(1504,927840490828922958),(1505,1666466566462398514),(1507,1035941169227751463),(1510,16980476061),(1512,10551947481162623344672),(1514,16979828853),(1515,113253321924623),(1516,810742502202146832),(1517,136905372401833),(1521,14698102859),(1525,14631010331),(1529,16711852213),(1531,1085496717980950733),(1532,8597011493599558443158),(1535,10552519474048621871126),(1539,119856968712215),(1540,6789163015433339715729),(1543,15503794326),(1544,103915124400267),(1545,1630433370859986986),(1547,132506990485680),(1550,119860592492571),(1557,1135044011469906035),(1565,1008919572671488015),(1570,10552519508133482332182),(1573,222109000056931),(1574,123617129618052973334986786),(1590,1288072927291637782),(1595,132506722099345),(1596,11437526291494759424041),(1597,767614100285683728870908674075),(1602,132506251952273),(1609,1008926169741352987),(1615,1288072926284922897),(1619,9298140877039728304144),(1620,136905372786872),(1625,14631002247),(1627,7563885732483294199953),(1628,9334831712004035788945),(1630,8080601732130087682126),(1634,1612398074985766950),(1638,9298212975316300472413),(1640,57495520299320238845096499909224529946),(1641,1080917242319331386),(1643,85768417001505),(1650,123155772473377),(1658,113253590360079),(1659,8855364976073895190575),(1663,85771570864144),(1666,981883686357368922),(1669,136354072559643),(1671,79168729899023),(1675,12322906976431257542670),(1676,101166680875153),(1680,1504246261309030447),(1684,138553095847963),(1693,132506654998697),(1699,1504311682318065711),(1702,139104396075196),(1708,1139543212648317117),(1715,1288055334098911249),(1717,1053968764360220730),(1720,91277847448039477437923375),(1721,14905446625006609326090),(1723,1085497266461343889),(1731,1612371136950886438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2208675 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c2b7861f0549 0x61414289df0852 0x2dcc0444027840a 0x10a42e185c5016e) (w 0xaf43a4862f004e 0x74c18482cb0592 0xce418e8a8d0022 0x63c00a82ef050e)) (q (w 0x7b44ef403f803a 0x23540ca8818808f 0x9c01f804715ea 0xb2415e87490c5e) (w 0xce4184831d0596 0x2a34008818f050e 0x9e00a801d05de 0xedc0c280e30c25))) (q (q (w 0x65466b8065040a 0x61445d403f8e92 0xedc26584b3040a 0xfc40688870286) (w 0x2a343a48309017e 0x11e0ca8814807f 0xb2c15e862f007d 0x440c78339063a)) (q (w 0x9c00a801d05de 0x11e02388d0807f 0x2042037c43700fd 0x3e40f7807f858e) (w 0x2d2c533860100de 0x20641ec8393060e 0x11c05f862f00ca 0x1ff466b8001004e)))) (q (q (q (w 0x741778195101e 0x445468749002a 0x3e403f80f08103 0x2d2c533860100de) (w 0x20641ec8393060e 0x335c02380bf00ca 0x1d240ca880f0ffa 0x4f45c28bea80cb)) (q (w 0x70c14b82b70b3a 0x2042f482c100ca 0x2a340138047017e 0x203c3fe8cd70002) (w 0x11e00e8011032a 0x11c032c0770aa1 0x2a340088027003a 0x1e0407581ce808f))) (q (q (w 0x30ec00c83ad01de 0x268413388bb0122 0x21c1c882bf028e 0x1943a483130996) (w 0x232c40688870286 0x9ac00e80bf008e 0x45468011004e 0x91403c4011807e)) (q (w 0x87c0ed81e10d02 0x268413282670446 0x1f2c04a801d8722 0x2fc41988cb110e) (w 0xce4000826b0556 0x33940c782ef0636 0x9e00a8a8d0022 0x1f343dd801d0f85))))) (q (q (q (q (w 0xfe15580bf0336 0x251408d800d039d 0x40c17780dd026a 0x9c01f8001145e) (w 0xc6c19c826b0002 0xbbc546801119ca 0x2a013c18f002a 0xfe08e8a650086)) (q (w 0x5408d800d0c19 0x10e546801119ca 0xbcc09882110671 0x2945ce8a32808f) (w 0x10c30680f3008e 0x5d40bd80631966 0x446728015031e 0xbcc09a4047951a))) (q (q (w 0xc7c01f80430ba2 0x2a340088ce5008e 0x18e0c78015004e 0x17c04a81170b21) (w 0x4d202fc8870f96 0x10c031860d0c12 0x3394023831f007e 0x540138a8d0022)) (q (w 0x5543064047831e 0x4d2031cce502ae 0xc7c01f80430656 0x446728015031e) (w 0xd32032c027151a 0x4cc022802b13ee 0x18c08e803f0116 0x11c032817502f6)))) (q (q (q (w 0x446728015031e 0xd3201fc027151a 0xbcc2bc884900e2 0x2a022c11d0672) (w 0x11418f832b1716 0xfc0828027031e 0x2a340088ce5002a 0x1e9a023c6370c36)) (q (w 0x3044168804b0c2e 0x9412c404b8612 0x25941a680070b2a 0x12c19c86090106) (w 0xd0c02380430c1a 0x63c15181050b5e 0x339400a803f01f6 0x960138a8d0022))) (q (q (w 0x9f45ec819b1501 0x3c30640478506 0x2644a8400b8016 0x17c3c9817d04fe) (w 0x221c46580bf06c6 0x7d417983390612 0x11c15180010016 0x41430c80fb031e)) (q (w 0x446728015007e 0x3e013861b151a 0xde411a84b103bd 0x55c13f85911176) (w 0x5dc3c98461027a 0x144041836306d6 0x3c18f80450c1a 0x20cc46587cb012a)))))) (q (q (q (q (q (w 0x4140c7802500f6 0x11c000803f01f6 0x2a340088ce5004e 0x18dc05f861b002a) (w 0xa4c649805e801f 0xe4400e867d04e2 0x1f2c04a88871066 0x66c65340258002)) (q (w 0x18f40128205030a 0xfc07d82a3017e 0x2a340088ce5002a 0x1162808637004e) (w 0x305c1a680070069 0x11e42ca885e800f 0xbcc0308adb00d6 0x15bc15283090672))) (q (q (w 0xd8c3d0844d000e 0x63c02382a3020a 0x339400a803f01f6 0x186c0138a8d0022) (w 0x17dc003c0450c6e 0x18dc30c800f0bd6 0x339400a803f020a 0x9c30d8a8d0022)) (q (w 0x18642f58006801f 0x186c00a803f020a 0x9c31b800f05ca 0x2fc546801119ca) (w 0x15bc554826c800f 0x1c16882a709a2 0xc241b187930f42 0x11c00782e10672)))) (q (q (q (w 0x63c5468011004e 0x5f412d82de800f 0x17c00e82270dbe 0x221c46588330722) (w 0x9414b87cb012a 0xc2400388cb110e 0xb8417482e50672 0x41431b8619001e)) (q (w 0x11c000818f007e 0x2a340088ce5004e 0x1e05f861b002a 0x11dc19c82f30015) (w 0x11c672818f0646 0x235c0cd87d8801f 0xce418f800a804b 0x1c23d82f717b6))) (q (q (w 0x63c023800f004a 0x5401f80fb004e 0x1e546801119ca 0x29cc17b806d17f1) (w 0x11e40158388801f 0x3403340358272 0x29cc007800b006a 0x3ec013818f05ee)) (q (w 0x446728015007e 0x474021400f951a 0x329c07a4043802a 0x11e1d484a2808b) (w 0xf645a5819b0089 0x17c000404b8c6e 0x221c45d81511196 0xc240b580470096))))) (q (q (q (q (w 0x1340fa82110672 0x11e421b8383069a 0x4e405f810508ea 0x3ec306818f0086) (w 0x446728015007e 0xac23c4047951a 0x540c78139008e 0xc3415c402b8086)) (q (w 0xe4c172828d0bee 0x20cc4658887003a 0x33da00ec7cb012a 0xf64055871d07c2) (w 0x15e41b2868b145e 0xd3c0088a8d000e 0x2dfa023c04308f2 0x28bc1f08177197a))) (q (q (w 0x66c4ae404b8d16 0x1b7c533803b0096 0xf641c883930e3a 0x36423d8ce5031e) (w 0x11c3068083069e 0x10c00780bf08f2 0x4003832b05c2 0x3ec01582f30016)) (q (w 0x33940138015007e 0x72005ca8d0022 0x11ec07b8001120a 0x2c46880bf001e) (w 0xfc5468011000e 0xdc06088868017 0x10c6728161017e 0x1c46888cb1066)))) (q (q (q (w 0x2a34008800b0002 0x233c0248886802b 0x1f2c0008905012a 0x233426387ca803b) (w 0x4405f801d002a 0x4546800711a2 0x761b18774802b 0xa6c690895d19ed)) (q (w 0x3d426884d30b76 0x11d423c8437069e 0x1dd438e8b4b0902 0x15bc2f4836307b2) (w 0x3c23d864f0c9a 0x1f343e180c10086 0x66c3dd800701b2 0x5400080bf02c2))) (q (q (w 0x2c0128ce50646 0x32da003ca8d0022 0x25b423a834d01e6 0x9fa005c11b01f6) (w 0x109410d857d189a 0x39c24181d90542 0x1c46d883b11e6 0x3e23088ef11ca)) (q (w 0x60446081851299 0x223400380010146 0x32a445888ef07fa 0xbdc2a988f5014e) (w 0x116c36c888c8023 0xdd41e28b4b04ee 0x1e443cc83d908ae 0x49c090800711b6))))))) (q (q (q (q (q (q (w 0x4427a80ed1182 0x17a430d855311ea 0x14d2008c2f70c5e 0x204a00ac405175e) (w 0x46c5048739001a 0x11d4012cb19021a 0x223414b859d086e 0x17a400883d90cf6)) (q (w 0x21dc00382f70c5e 0x46c00687388023 0x23d2006c4751632 0x10dc509859d17aa) (w 0xa5c1db8a0b001a 0x8b2013c877111a 0x6fc34086bd18f2 0x38402a830f046a))) (q (q (w 0x45c08a857b0996 0xa5c26289c90286 0xac01388128057 0x1c46d883b111a) (w 0x19f436f894b10ee 0x9e00888f30722 0x3332015c4370b39 0xee003832f01da)) (q (w 0x204c0488323018d 0xa1c14a810f0742 0x2ef428c88c10352 0x236c41d888d01da) (w 0x19ec0138001000e 0x5201fc4f507b2 0x3b44608ccd02a2 0x9c003803f111a)))) (q (q (q (w 0x3c1ee403f89ea 0x1aac276802307fa 0x2d1c241847d03be 0x1c46d88f50076) (w 0x23bc27a88f310ee 0x1e4c3ba873b01ce 0x23941c98a6706c6 0x54267800e8047)) (q (w 0x1dd43c9863704ea 0x23040a883630046 0xfc477888d01da 0x1c46d84f511ca) (w 0x9c00888f310ee 0x13e429f822e801f 0x562011c3630e76 0x11fc47f800d0236))) (q (q (w 0x8c46081850902 0x20ec24180a71162 0x23cc43b800711b6 0x223400780270022) (w 0x292405388b0801b 0x360078007001a 0xfe23b85511771 0x79c202851116b9)) (q (w 0x61423f852d027a 0x34ec01f803b199a 0x1c21e832f07ea 0x120201dc00f004e) (w 0x8c4608185004a 0xec24180a71162 0xf6433d800d11de 0x21dc00388db1076))))) (q (q (q (q (w 0x3c013801111e6 0x284109400d911a 0x1c05c888c801f 0x230443b800d0fe6) (w 0xb841a7816c8023 0x43400982dd08e2 0xa5c08982de8027 0xe4436f888d01da)) (q (w 0x13d447281e30022 0x343f98877014e 0xd2420940118002 0x21dc00382888047) (w 0x44458800d0fe6 0x52c202400d8002 0x16402d858c8023 0x9e1068170804b))) (q (q (w 0x1ada01dc00d119d 0x22ea01fc1eb037e 0x5342c840439242 0x7ac35a8207013a) (w 0xa5c5c982df05d2 0x239a023c3910dbe 0x10f2024c8af1492 0x6cc134404b880e)) (q (w 0xad4153404d836a 0x16e0eb874c80a3 0x43c437405f89da 0x21cc41088691006) (w 0x11441ed849880c3 0x186030887080c7 0x8ba032c10d006d 0x2224449886915d2)))) (q (q (q (w 0x19e1ec87290a7e 0x11ac256819310fd 0x19ec0c4840500c6 0x19c443406387b2) (w 0xa7411886d280d7 0x1be15780d700db 0x2c129846902b5 0x2e0ce8475083e)) (q (w 0xe82038c1a5145d 0x6945f540778122 0xfdc25c82a880f3 0x252c38e858280f7) (w 0x1fe1ff839107b2 0x20627e84ff149d 0x2ba40f4847d053d 0x45c0c5407b80f6))) (q (q (w 0xb8c00784048107 0x45c08a81d6801f 0x1c4279400f801e 0x1c61ec867b0316) (w 0x1a02043c0971391 0x2260a88245117a 0x18a045c09d0311 0x18e1ec8b4b02a2)) (q (w 0x17ac15382fb0bdd 0x26b41a6408f827a 0xd6456040979292 0x13d41ad83431422) (w 0xd642ee834c8133 0x26604c8479005e 0x1aa404ec5dd012d 0x2ae08687cf014b)))))) (q (q (q (q (q (w 0x2352056c0c30809 0xfba05ac8f90222 0x5205bc50714c2 0x16240dd4015895a) (w 0x15fc03a86a7166e 0x5e2998017041a 0x12fa03ac20f0125 0x202049c7370382)) (q (w 0x334c441401d803a 0x20e05080828103 0x28603e80151171 0x2043cc807d1129) (w 0xcfc55640b9910a 0x1c8c03e88950f22 0x178c0628083000a 0x22341ec83950cf6))) (q (q (w 0x16412888310d2 0xd32011c3470045 0xc5c5fb88df1856 0x2fe6ac8d4c8177) (w 0x102a060c6af0815 0x118404940c7871a 0x32e0d684e28127 0x2067ca151729)) (q (w 0x34643b80038006 0xfe0fc81b3007d 0x32c038c0710001 0x19ec34784e281a7) (w 0x34c436886907b2 0x12342d184b481a7 0x223a06cc25f0b72 0x9ec2948081005a)))) (q (q (q (w 0xb62ba8b7914da 0xea06ecc450001 0x220c01c87c3005a 0x36444a8885095a) (w 0x201cc0d3110e 0xe400b888f1252 0x225444284ad1106 0x5e069888701b2)) (q (w 0xec2d3802d0f85 0x2254256801700ca 0x34c44388851106 0x19ec06e401781b2) (w 0x1444085402d87b2 0x29cc09b862f1a32 0x341403f804505ee 0x10dc2e588bb180e))) (q (q (w 0x2de423a857908f2 0x303c1ec8b4b0aea 0x12b436c4039821a 0x10dc45488ab1172) (w 0x19401d84750072 0xf645a5802d021a 0x5e06980d9002e 0x201cc4bb0001)) (q (w 0x84c0454045907a 0x22f4464807b001e 0x1cec03188c7105e 0x18e1ec867b06c6) (w 0xc8c0d188fd0161 0x2d9c60387c904d6 0x40518bd112b6 0x114006807f00c6))))) (q (q (q (q (w 0xf6433d811700ca 0x312a022c3911342 0x15bc0008b610462 0x202445c83230c9e) (w 0x22c408783a1002a 0x22b4455882b183a 0x34c28180451152 0x290c08a8065002e)) (q (w 0x220a022c02d076e 0x114412888500d6 0x5e00b80d3005a 0x5e41fa80751751) (w 0x127c068404590e2 0x21bc4368503008a 0x140c001404590d2 0xdc09285088007))) (q (q (w 0x20da031c20d0066 0x9c5d480011a8e 0x34019820d00c6 0x1a8c3a180450006) (w 0x21b443788711232 0xdc068400390d2 0x21a4436886f0a06 0x34c00b8003021a)) (q (w 0x1fec0a880148007 0x18bc17b8c070fda 0x11d421b85d50bd2 0x36086839313d6) (w 0xf6433d8bd10001 0x11e46a38000802f 0x1c7400b88bb0f36 0x341b6810d07b2)))) (q (q (q (w 0xd2013c2970226 0x2024184819f0016 0x43c26582f70c66 0x22ac4158c1d0fd2) (w 0x44c01388a9115a 0xc069802d021a 0x4dc074858e8017 0xbdc5bc84750af2)) (q (w 0x43408987e5181e 0xc00588830072 0x20bc00d80468017 0xb7c6858c1d0292) (w 0xb8c20284f9188a 0xe4c33b83d90cf6 0x180c00f4027852e 0xc640e282e50f1e))) (q (q (w 0x22b4455810f002a 0x1bc435a8017116e 0x15411a8207037e 0x15ec26581b5047a) (w 0x19dc28181510742 0x45414b839313d6 0x26a41c24017822e 0x7a41ab847d0bda)) (q (w 0x704109870f0ebe 0x2ba400080a3017a 0x20bc45e88bb1152 0x9c08b8017118e) (w 0x1e4c39d80d30a06 0xe005800306c6 0x440f981fd0431 0x14fc04180c500d6)))))))) (q (q (q (q (q (q (q (w 0x221c442888315d2 0xc44488251126 0xf6439d867b0016 0x21b2001c0d306c6) (w 0xe0018b83034e 0x29241ee8461097d 0x90413c801d060e 0x1224507895b03b6)) (q (w 0x1cdc366816f073e 0x84c122814d0e2a 0x13405e81c11392 0x102a005c0010146) (w 0x4f423c834f17c6 0xf6438e8001017a 0x4601c8003021a 0x174c220822300b5))) (q (q (w 0x22e429d8251044e 0x27ac14b882b115a 0x8c43c740178726 0x15ec0c48603043e) (w 0x31e44f583d90cf6 0x7614b83930cee 0x67c32683250451 0x4f451a88df0646)) (q (w 0x1fa40008017003a 0x140c08a81170226 0x220c45688b70006 0x2f0200ec0111056) (w 0x28bc19188fd064a 0x1ad411c81eb002e 0x7cc103819f0d02 0xba417280a90036)))) (q (q (q (w 0x14c09e8149146a 0xb8c202833305be 0xa5c1c98677003a 0x22dc45688831056) (w 0x30c00bc5030022 0x4f423f401d8006 0xc00b801d080a 0x18bc5e18474802f)) (q (w 0x1fb414b801d85ee 0xa5c005401f910e 0xd8c39d848b0a06 0x19ec04183911342) (w 0x351a005c07f07b2 0x32a423c80010102 0x7c00587e505ee 0x34c08681150226))) (q (q (w 0x27ac1ec871d0006 0xb7a005c0170726 0xa5c5c98149007e 0x2e0058038803f) (w 0x434089801d0fd1 0x2f0200ec883052e 0xc2419c83050282 0x98468c81a30602)) (q (w 0xb8400d801f145e 0x2e4c16f8053146a 0xa5c00e82e3080a 0x27ac33e800b1106) (w 0x140c1c983910cee 0x30c001400b802e 0x405182e30016 0x61c5538a068037))))) (q (q (q (q (w 0xec09e808d044a 0x13a410684a1167a 0x3b403e80230b9e 0x30c4418001030a) (w 0x34c00b800b0036 0x4443640038006 0x21ba001c0a70006 0x1c001400b89f2)) (q (w 0x1be45c4887e8007 0x46571887710f2 0x78c46c825111d9 0xa5c3018c7b0366) (w 0xe4c33b82250022 0x36a008c3911342 0x157c2b7838d179a 0x89443a8ae3093a))) (q (q (w 0xc00883b71486 0x32e42cd40178032 0x20444878bcd0f9e 0x50c51581e3131e) (w 0xa5c3018c7b027a 0xe4c33b8225002e 0xc00883911342 0x5e00b803a8033)) (q (w 0x204448781a30f9d 0x31ec0a18a2b03c6 0x6400b82970c06 0xe4c33b803b044a) (w 0x5e00183911342 0x27242b78bcd1005 0x89443a8bd7093a 0xf7405180928033)))) (q (q (q (w 0x78c5e3800f0092 0x5340d989fb1456 0xa5c3018c7b0286 0x1cec11280170032) (w 0x19dc1ec867b06c6 0x18dc1c889a10726 0x122c001803b0022 0xc640df86f6801f)) (q (w 0x27c04d80d70522 0x13e458585c7047e 0x2e0c16d849d02c2 0x21d4410806110de) (w 0x1c1c8867d044a 0x27e463d40178006 0x5c14b86031616 0x4431b8007001e))) (q (q (w 0xe4433b89a10cfa 0xec11280030726 0x236418388ec801f 0x2f3460984a28023) (w 0x9cc1378236802f 0x6e001811e8033 0x171a00fc001001e 0xb6c27c85b100de)) (q (w 0xec5c1886f1042 0x8e00f8001001e 0x34a441788bd060d 0x142a013c1510d2a) (w 0x4400c84fd09f6 0x12a40db839314ce 0x544614011844a 0x26c00888d111f6)))))) (q (q (q (q (q (w 0x16c40c4811705ae 0xf6433d8027080a 0x31ec04f80188023 0x35c40f18513117a) (w 0x24940a8814d0d2a 0x26841c98677044a 0x80411b40278722 0x584014846309fa)) (q (w 0x1e3421b82410632 0x112c07884a90dee 0xb5c169809b0462 0x45c0db828b051a) (w 0x16c42e38189022a 0x4431b8027080a 0xf643c9867b1696 0xc27a802306c6))) (q (q (w 0x4007803b044a 0x10fa007c007003e 0x462eb85d308be 0x7e45f801511d9) (w 0x3614b81130019 0x22aa011c30b1705 0xe7c0604027909e 0x1340e082130e2a)) (q (w 0x4340c18117003a 0xe4c4f583d90e3a 0xa60a683911342 0xb625d8bc705bd) (w 0xad445b802b0169 0x87c0ff83c305ca 0x78c28984ab12fa 0x1d3439280110882)))) (q (q (q (w 0x60c02682130052 0x27ac2a7814d0292 0x45c24583911342 0x3c18b8a47005a) (w 0x41c98677052e 0x50445b40298006 0x1a0413d8c791782 0x23f417082b30672)) (q (w 0x87c11a897d0352 0x1fa43e3809b0612 0x15ec41588ad178e 0x2f46b381890996) (w 0x291c01681130052 0xf6433d8001001e 0xc18b83930cee 0xc8c1014029852e))) (q (q (w 0x6a4255826b0672 0x60c603821d05c2 0xb7c63d897d0f92 0x1a545f589f9098e) (w 0x19dc0008151124a 0xc5c1c889a10726 0x18ca015c2970006 0x186c17681f50a92)) (q (w 0xb84089810d0006 0x22dc63c86808067 0xe746684035915a 0x238446383c7021e) (w 0x31e4027403791f2 0x1c4c1598033006e 0x6f44be86e10de2 0x87c130825d03e6))))) (q (q (q (q (w 0x45408b809b036a 0x10140c484cb0af6 0xa5c014802b017a 0xd8c000800f0a9e) (w 0x19dc1ec8b4b0cf6 0x253a014c39313d6 0x22cc00cc2ff0032 0x213c01688af115a)) (q (w 0x30c17184bb013e 0xe4c33b813d029a 0x2b401bc3911342 0x142c5758d0a807f) (w 0xb6404484ed05ca 0xbfc10f82730e9a 0x301c28984ab0426 0x299c33b8183022e))) (q (q (w 0xc4fc89250726 0x62022c151105e 0x11417182df013e 0x249434a89f9117a) (w 0xe4c33b8151029a 0x6600183911342 0x17a022c0a11151 0x148445b40478372)) (q (w 0x22cc5e380450a16 0x2f41c98a67115e 0x11e40f1885c808b 0x11c02280ab0093) (w 0x45408b80910136 0x359c2028189021a 0x153c014803f0032 0xf6433d8001001e)))) (q (q (q (w 0xa6001839314ce 0x12ac1358c0901a9 0x2140a18183101a 0x233446884c70f96) (w 0xecc086897d05c2 0x27ec14b81970226 0xc1c986770002 0x1a0463c88d4807f)) (q (w 0x87c11a86e30066 0x15ec04d82310566 0x45401f81890996 0x19ec14b897d032e) (w 0x232c1c9867707b2 0x401489fb1066 0xdc00c40338006 0x29200cc54f0006))) (q (q (w 0x624455810d0122 0xcc00c80bd080a 0x233446884c70f96 0x3c1ec867b0052) (w 0x2ada014c0030002 0x2e0c523886d17ae 0x2a22019c001027a 0x2fcc23a8ba50aee)) (q (w 0x120c02540378692 0x10442f181d6807f 0xdc43e803f03d2 0x21bc25e809708b2) (w 0x27c04d86a9148e 0x21b43e0810d0122 0x2f46b384050312 0xf6433d871d0066))))))) (q (q (q (q (q (q (w 0xc000854f062e 0xce43c882110e6 0x1aa419185bf012d 0x21b40488a9f10fe) (w 0x2f403083a1002a 0xc2c43788710002 0x21c40198023008b 0x3e0038029001e)) (q (w 0x275c128801711d9 0x6cc4fc81e311b2 0xa5c09e815118f6 0xe4c33b82250c06) (w 0xedc52183911342 0x144c45f40298006 0x2ffa019c1830186 0x13d40a8803301da))) (q (q (w 0xc1ec867b044a 0x25a2025c0010052 0x9ac2ee834f0d7e 0x434254847906a2) (w 0x101416b87cf0f8e 0x12c2d880bd1ace 0x299c1ec867b044a 0x401480030726)) (q (w 0x31b40768c1c8097 0x54401983d90cf6 0x13e00182250052 0x10746bb856f0bc1) (w 0x8940a88033009e 0x13e14380290006 0x15608780150631 0x80402a8d87117d)))) (q (q (q (w 0x1bc41208279038e 0x8d425480ed0d9a 0xa3416b810d0136 0x171c2028189036e) (w 0x12c059804f0b62 0xe4c33d8a670052 0xc27a85a107b2 0x2a7a025c001044a)) (q (w 0x283c3de8bd70456 0xc5408c404f8002 0xe6c43f84bb053e 0x84c4018715002e) (w 0x5440a681491706 0x2084439813d0286 0x12741e083630e76 0xedc521822510ea))) (q (q (w 0x17443640178006 0x79400b80bd066a 0x15bc53389a1009e 0x12741c983910b1a) (w 0x21d4000822515c6 0x8a00bc0030096 0x622027c0170096 0x19ec06b82af00da)) (q (w 0xf642d885c7080a 0x12c4108017009e 0x5e007803b0002 0x10fc22d845d065d) (w 0x7fc0e482b50b3a 0x144c255897d043e 0x4427d844103c6 0x84c0df874d0e4a))))) (q (q (q (q (w 0xa5c08b8183009a 0x19dc0a4814d02a2 0xe444d0839313d6 0xb7c52389f88023) (w 0x19dc0088001005a 0x42a781510726 0x72008c297062e 0xe4c00689eb148e)) (q (w 0xc5c05f8011017a 0xc00780170002 0x1434359850e801b 0x291c23c801f069e) (w 0x9844be82b3006a 0x88c10f8189046a 0x19ec33b8a67036a 0xf641c9857b0996))) (q (q (w 0x405e8297062e 0x3408b8115021a 0x440078317017e 0x442028003002e) (w 0x14c2006c003002e 0xb642ac81c905ca 0x1d641c9867714ce 0x6fc02382ff043e)) (q (w 0x22fc45e8033046a 0x53406189f9105e 0x4608b811502a2 0xe4c5338049003d) (w 0x4341b68481003b 0x19ec0c4809b008e 0x45c000800307b2 0x32200fc54f022a)))) (q (q (q (w 0x26451782870bba 0x7c240801d0b0a 0x19ec0c4809b008e 0x454086854f07b2) (w 0x760008003022e 0x153c2d080030022 0x8ac28540118002 0x249460e89f90f92)) (q (w 0x27c04a804708fe 0xc1c982e314ce 0x52409e84bb0a9e 0x440008151029a) (w 0x10140078017001a 0x3400780170022 0x840638564801b 0x1ec04782130ade))) (q (q (w 0x4405d887c8023 0x2e0c523886d0976 0x1cec4108873027a 0x2fc43f83630f42) (w 0x27ac1ec871d062e 0xfba008c0010726 0x291c20e886f15e6 0x62443687c10122)) (q (w 0x2d2c00880bd1ace 0x2fc1ec887f0cf6 0x8c008c001062e 0x5c001800f001a) (w 0x340088044803f 0x7c00b8003001e 0xec0148000801b 0x15bc028401190e2)))))) (q (q (q (q (q (w 0x25f40ff85670d02 0x12ac10e82fd043e 0x8d411387a10cee 0x235c1b183931876) (w 0x2fc523819713f6 0x232c0a680430002 0xc18b88cd1066 0x340088871052e)) (q (w 0x23f406a4017801e 0x1f2c170819f050e 0xc4c6b3897d101a 0x33433d86770612) (w 0x235c1ec839308ce 0x5c00080bf13f6 0x3c18b82970022 0x46001800d10e2))) (q (q (w 0x34008801b0085 0x425d8026802f 0x4f402180c3002e 0xce200bc011001a) (w 0x31dc0ee8ac70c52 0x1f2c13588fd010a 0x35c4455828b0612 0x2f42d885c71ace)) (q (w 0x433d89a1021a 0xf641c880cd080a 0x21c400784f50076 0x44001800d119a) (w 0x24404e401b802e 0xbc6b381890f96 0x1014455867b021a 0x6c00080bd07b2)))) (q (q (q (w 0x3c0068011002e 0x2e4033400d800e 0x3e44288251106 0x45c08a804106a9) (w 0x5e31080568023 0x27c14c828f0355 0xe4c33b82e305be 0x44c53987e48037)) (q (w 0x149444980170036 0x17f42f885fb0a3e 0x299c44688251112 0x222c43481e30726) (w 0x4428640178006 0x15c43cc80af0b56 0x25e447e80688037 0x53c255826b0036))) (q (q (w 0x221c412818317d6 0x299c1b18775111a 0x6a408681e30726 0x131c3e181130fca) (w 0x21a407688851116 0x3400b800309ea 0x270c2dc88928037 0x5444a8479069e)) (q (w 0x221400783d70036 0x13d4443810d01da 0x222c0f1839314ce 0x400b88690006) (w 0x98a00ac00d111e 0x27c04d801b855a 0x101417182df05ba 0x78c00b8015003f))))) (q (q (q (q (w 0x19dc434888b0002 0x3444780030726 0xd3c3d44015800e 0xd3428f83cb0a1a) (w 0xd0c37985c50b86 0x220c0028066802f 0x13d40768885104a 0xa1c687855c800b)) (q (w 0xc1c889a104d6 0x3b42ee80168043 0x13d4443810d000a 0x21a40f1839314ce) (w 0x5401080031116 0x222c0f1801f001a 0x341c9867710d2 0x6c16e40058006))) (q (q (w 0x160028000802f 0x31dc008814f0669 0x6e434882507ae 0x59c16a84cf1a2d) (w 0x222400d888319ea 0x1c744468887104a 0xdcc28f801507b2 0x222c43481e30be2)) (q (w 0x141c98a670bfa 0xcd200dc00d0006 0xf5c63b8011004a 0x147c6b5888d104a) (w 0x21a40f185f106e6 0xe4c53385fd1116 0x9342e640118006 0x54c0eb86cd04f2)))) (q (q (q (w 0x9411080730402 0x33d405e85130956 0xdcc00d80111106 0x22240f185fd0be2) (w 0x2234443888b104a 0x542d0839314ce 0x45c00180051ad6 0x40068869022a)) (q (w 0x147c63b87c28023 0xc2fe8cf5012a 0x1400882e30002 0x54006839314ce) (w 0x2a144134005800e 0x61414a800f02e6 0x222c26387c308ea 0x43443485dd111e))) (q (q (w 0x3400288870002 0x5c16f400f8006 0x402981e3013e 0x3c20282e30023) (w 0xc44583930cee 0x35ca007c00d10d2 0x221402c823b0416 0x60c06185130956)) (q (w 0x209408b8001003a 0x221c43480031116 0x3c002854f001a 0xb8c33b8010801f) (w 0xc4458393080a 0x1c007800d10d2 0x8ec0df8d72801f 0x60c28984ab00b2))))))))) (q (q (q (q (q (w 0x77a008c115022e 0xdc25e8893007e 0x291c04b888508b2 0x26c67a86a9046a) (w 0x1f0c00881890122 0x222c4128889098e 0xc5c002854f110e 0xf6433d888f001e)) (q (w 0x34434810d0006 0x4c01b40158002 0x23f40188a6c8027 0x68c4ab859f0646) (w 0x4c04b40179a32 0x5c3f282eb1126 0x4fc16e86a905c2 0x213c5ca800103c6))) (q (q (w 0xc5c00288691116 0x19dc1ec867b001e 0x24409e839314ce 0x3400a840505c6) (w 0x33d400040138006 0x3400a82e30026 0x26c5694013800e 0x22540c484bd13a6)) (q (w 0x291c05f8011110a 0x222c41283d70002 0xc5c002854f110e 0x2d2c33d8013001e) (w 0x45408b800307b2 0x2f2007c00d10d2 0x220c008c0010022 0xc4458825001e)))) (q (q (q (w 0x142a7800d10d2 0x147c66283f0800b 0x2543e18c77083a 0x24400081e319ea) (w 0xe4c533800505c6 0x3443480031116 0x32c002c0070026 0x33a007c869001b)) (q (w 0x3c202813d109e 0x3e1ec867b000a 0x222c412854f0021 0x220c01c88690006) (w 0x210c54f400f801e 0x1012008ca1509b6 0x291c008802b001a 0x3c0028003062e))) (q (q (w 0x3c00c84048007 0xc2c008c0010006 0x2da009c0030186 0x434006886f00ee) (w 0x4c001800f000a 0xc008800a8007 0x21a001c00f0026 0x3450a88030256)) (q (w 0xf6433d800f000a 0x1c4002400b8006 0x101403c85388023 0xc00580108027) (w 0x2e20c803c8007 0x1f9444182890001 0x14005897710d2 0x64434740158006))))) (q (q (q (w 0x25dc36a84e310da 0xc00580150022 0x2954001400b800a 0x32c0094003800a) (w 0x3c001800b000a 0x2c5c181a6801f 0x1c007800310da 0x2e50a80048007)) (q (w 0x1f02007c4e30009 0x3443c86f9121e 0x2c00781af0012 0xc00283911342) (w 0x2954001c0070002 0x2ed40c44007800a 0x42798a2f0daa 0x19ec0018977190a))) (q (q (w 0x2c002800707b2 0x28d464f8cfe8003 0x261ec867b080a 0x6b4434868f10d9) (w 0x19ec00081af0012 0x2c002800707b2 0x63c6428ad08003 0xc4bb800b0002)) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h95 h96 h97 h107 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2208675 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3943 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),Z2021,Z2994⟩,⟨⟨Z276,(R Z4051 u93 93),Z276,Z276⟩,(R u96 Z1225 96),Z2239,Z3343⟩,⟨⟨Z492,Z4167,Z492,Z492⟩,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3635⟩,⟨(R u15 Z729 15),(R u98 Z1828 98),Z2778,Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3983 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z2052,(R Z3092 u59 59)⟩,⟨⟨(R u15 Z318 15),Z4095,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1271,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3463⟩,⟨Z565,(R u96 Z1541 96),Z2652,Z3697⟩,⟨Z816,Z1880,Z2859,Z3873⟩⟩,⟨⟨⟨Z174,Z4010,Z174,Z174⟩,(R u18 Z1087 18),(R Z2088 u43 43),(R Z3199 u61 61)⟩,⟨⟨Z391,Z4128,Z391,Z391⟩,(R u82 Z1323 82),(R u63 Z2385 63),Z3536⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1669 1) 34),Z2691,Z3761⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4030 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1141,(R u34 Z2128 34),(R u63 Z3272 63)⟩,⟨⟨Z429,Z4149,Z429,Z429⟩,Z1394,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3581⟩,⟨Z671,(R u107 Z1781 107),Z2732,Z3803⟩,⟨Z934,(R Z1983 u55 55),(R (R Z2960 u123 123) u125 125),(R Z3922 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),Z2030,Z3001⟩,⟨⟨Z288,(R Z4057 u93 93),Z288,Z288⟩,(R Z1231 u87 87),(R Z2247 u43 43),Z3390⟩,⟨(R Z509 u66 66),Z1500,(R (R Z2615 u55 55) u59 59),Z3642⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1841 98),Z2783,Z3841⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1043,Z2056,Z3112⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,(R (R Z1287 u91 91) u93 93),Z2330,Z3488⟩,⟨Z594,(R Z1551 u93 93),Z2664,Z3726⟩,⟨(R u96 Z820 96),Z1887,Z2877,Z3880⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,(R u82 Z1107 82),Z2096,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,(R u82 Z1331 82),(R u63 (R u15 Z2398 15) 63),Z3542⟩,⟨(R u15 Z630 15),(R u98 Z1736 98),(R Z2696 u114 114),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2912,Z3908⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4034 u91 91) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3320⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1403,Z2488,Z3593⟩,⟨Z702,(R u107 Z1792 107),(R Z2749 u119 119),Z3809⟩,⟨Z938,Z1991,Z2965,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),Z2041,Z3010⟩,⟨⟨Z300,(R Z4062 u93 93),Z300,Z300⟩,Z1242,Z2285,Z3405⟩,⟨(R u15 Z517 15),Z1509,Z2623,Z3661⟩,⟨(R u15 Z778 15),Z1855,Z2793,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,Z2061,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4109,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u18 Z1297 18),Z2337,Z3495⟩,⟨Z612,(R u96 (R u95 Z1637 95) 96),Z2673,Z3739⟩,⟨Z830,Z1894,(R Z2881 u55 55),Z3884⟩⟩,⟨⟨⟨Z194,(R (R Z4018 u87 87) u93 93),Z194,Z194⟩,(R u82 Z1114 82),(R u107 Z2103 107),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,Z1343,Z2448,Z3559⟩,⟨(R u15 Z634 15),Z1752,Z2706,Z3786⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4041 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1188,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3325⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1433 96),Z2513,Z3598⟩,⟨Z718,(R u34 Z1801 34),Z2755,Z3817⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2009 u111 111) u119 119),Z2971,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z2045,(R Z3017 u114 114)⟩,⟨⟨Z310,Z4083,Z310,Z310⟩,Z1251,(R Z2300 u61 61),Z3451⟩,⟨(R Z536 u43 43),(R Z1526 u32 32),(R Z2644 u123 123),Z3682⟩,⟨(R u15 Z784 15),Z1868,(R Z2800 u114 114),Z3861⟩⟩,⟨⟨⟨Z146,Z4006,Z146,Z146⟩,Z1076,Z2070,Z3190⟩,⟨⟨Z378,Z4113,Z378,Z378⟩,Z1311,Z2343,Z3519⟩,⟨(R Z616 u108 108),(R (R u96 Z1658 96) u128 128),Z2681,Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1903 u97 97),Z2897,Z3896⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4025 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,Z2117,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1363 u31 31) u59 59),Z2458,Z3575⟩,⟨(R (R Z665 u79 79) u93 93),(R u107 Z1777 107),(R (R Z2721 u55 55) u61 61),Z3793⟩,⟨Z917,Z1959,Z2946,Z3917⟩⟩,⟨⟨⟨Z249,(R Z4046 u91 91),Z249,Z249⟩,(R Z1208 u32 32),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3335⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,(R Z1444 u91 91),(R (R Z2539 u97 97) u114 114),Z3613⟩,⟨(R Z722 u110 110),(R u34 Z1813 34),Z2763,Z3828⟩,⟨(R u18 Z972 18),Z2014,Z2989,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3944 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z985 18),Z2025,Z2995⟩,⟨⟨Z281,(R Z4053 u93 93),Z281,Z281⟩,(R u96 Z1226 96),Z2240,Z3351⟩,⟨Z497,(R (R Z1470 u31 31) u61 61),Z2594,Z3637⟩,⟨(R u15 Z735 15),(R u98 Z1829 98),Z2779,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,Z2053,(R Z3093 u59 59)⟩,⟨⟨(R u15 Z320 15),Z4097,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1282 u91 91) u93 93),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3464⟩,⟨Z571,(R u96 Z1542 96),Z2653,Z3703⟩,⟨(R u96 Z817 96),Z1881,Z2870,Z3874⟩⟩,⟨⟨⟨Z175,Z4011,Z175,Z175⟩,(R u18 Z1089 18),(R u107 Z2091 107),(R Z3200 u61 61)⟩,⟨⟨Z395,Z4129,Z395,Z395⟩,(R u82 Z1325 82),(R u63 Z2390 63),Z3538⟩,⟨(R u15 Z621 15),(R u34 Z1720 34),Z2692,Z3762⟩,⟨(R u18 Z890 18),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4031 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3317⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3586⟩,⟨Z687,(R u107 Z1789 107),Z2733,Z3805⟩,⟨Z935,(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3923 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),Z2031,Z3003⟩,⟨⟨Z293,(R Z4059 u93 93),Z293,Z293⟩,Z1235,Z2276,Z3392⟩,⟨(R Z510 u66 66),Z1506,(R (R Z2616 u55 55) u59 59),Z3644⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1850 u108 108),Z2787,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,Z2057,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4105,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1288,Z2331,Z3489⟩,⟨Z597,(R u96 (R u95 Z1633 95) 96),Z2665,Z3733⟩,⟨Z821,Z1888,Z2878,Z3881⟩⟩,⟨⟨⟨Z187,Z4015,Z187,Z187⟩,(R u82 Z1108 82),Z2097,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,(R u82 Z1332 82),(R u63 (R u15 Z2402 15) 63),Z3543⟩,⟨(R u15 Z631 15),(R u98 Z1739 98),(R Z2697 u114 114),Z3773⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z2920,Z3909⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4036 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u98 Z2163 98),Z3321⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1404,Z2499,Z3594⟩,⟨Z703,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3810⟩,⟨Z940,(R (R Z2005 u111 111) u119 119),Z2966,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3956,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),Z2042,(R Z3013 u114 114)⟩,⟨⟨(R u15 Z305 15),(R Z4063 u93 93),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1245,Z2294,Z3424⟩,⟨(R u15 Z518 15),Z1510,(R (R Z2641 u119 119) u123 123),Z3665⟩,⟨(R u15 Z779 15),Z1862,Z2794,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1070 u87 87) u93 93),Z2062,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,(R u18 Z1299 18),Z2339,Z3496⟩,⟨(R Z613 u108 108),(R u96 (R u95 Z1638 95) 96),Z2678,Z3741⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,(R Z2882 u55 55),Z3885⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4020 u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u107 Z2106 107),(R u63 Z3235 63)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1344,Z2450,Z3560⟩,⟨Z643,Z1765,Z2707,Z3787⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4042 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1189,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3327⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1437 96),Z2525,Z3601⟩,⟨(R Z719 u110 110),(R u34 Z1802 34),Z2757,Z3823⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z2010 u111 111) u119 119),Z2972,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3960,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,Z2046,Z3071⟩,⟨⟨(R u15 Z314 15),Z4085,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1254,(R Z2302 u61 61),Z3452⟩,⟨(R u107 Z542 107),(R u96 Z1538 96),(R (R Z2645 u119 119) u123 123),Z3684⟩,⟨(R u15 Z786 15),Z1874,(R Z2802 u114 114),Z3862⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,(R u18 Z1077 18),Z2074,Z3194⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,(R u82 Z1316 82),Z2344,Z3521⟩,⟨(R Z617 u108 108),(R u34 (R u1 Z1663 1) 34),Z2682,Z3758⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z2901,Z3898⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4026 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1130,(R u34 Z2119 34),(R u63 Z3267 63)⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1364 u31 31) u59 59),Z2459,Z3577⟩,⟨(R (R Z667 u79 79) u93 93),Z1778,(R (R Z2722 u55 55) u61 61),Z3794⟩,⟨Z922,Z1962,Z2947,Z3918⟩⟩,⟨⟨⟨Z261,(R Z4047 u91 91),Z261,Z261⟩,(R u96 Z1222 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3337⟩,⟨⟨Z486,Z4164,Z486,Z486⟩,Z1453,(R u34 (R u18 Z2551 18) 34),Z3620⟩,⟨(R Z723 u110 110),(R u34 Z1814 34),Z2767,Z3829⟩,⟨(R u18 Z973 18),Z2016,Z2990,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3945 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z986 18),Z2027,Z2997⟩,⟨⟨Z282,(R Z4055 u93 93),Z282,Z282⟩,Z1227,Z2241,Z3363⟩,⟨Z498,(R (R Z1471 u31 31) u61 61),Z2597,Z3639⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1837 98),Z2781,Z3837⟩⟩,⟨⟨⟨Z113,(R Z3985 u93 93),Z113,Z113⟩,Z1038,Z2054,(R Z3094 u59 59)⟩,⟨⟨Z323,Z4099,Z323,Z323⟩,(R (R Z1283 u91 91) u93 93),(R (R Z2327 u110 110) u125 125),Z3465⟩,⟨Z590,Z1545,Z2654,Z3706⟩,⟨Z818,Z1882,Z2871,Z3875⟩⟩,⟨⟨⟨Z176,Z4012,Z176,Z176⟩,(R u18 Z1094 18),(R u107 Z2093 107),(R Z3201 u61 61)⟩,⟨⟨Z398,Z4130,Z398,Z398⟩,(R u82 Z1328 82),(R u63 (R u15 Z2392 15) 63),Z3539⟩,⟨(R u15 Z622 15),(R u34 (R Z1729 u2 2) 34),Z2693,Z3763⟩,⟨(R u18 Z891 18),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z3904⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4032 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3318⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3589⟩,⟨Z692,(R u107 Z1790 107),(R (R Z2747 u119 119) u125 125),Z3806⟩,⟨Z936,Z1985,(R Z2962 u123 123),(R Z3924 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3952,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),Z2039,Z3004⟩,⟨⟨(R Z296 u66 66),(R Z4060 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,Z2281,Z3395⟩,⟨Z512,Z1507,(R (R Z2619 u55 55) u59 59),Z3649⟩,⟨(R (R u15 Z750 15) u31 31),Z1852,Z2788,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1046,Z2059,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4106,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u18 Z1290 18),Z2332,Z3491⟩,⟨Z599,(R u96 (R u95 Z1634 95) 96),Z2670,Z3735⟩,⟨(R u96 Z822 96),Z1892,Z2879,Z3882⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4016,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),Z2100,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R u82 Z1334 82),Z2435,Z3545⟩,⟨(R u15 Z632 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3774⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z2922,Z3910⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4038 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1185,(R (R Z2166 u108 108) u110 110),Z3323⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1420 u32 32),Z2511,Z3595⟩,⟨Z705,Z1799,(R (R Z2752 u119 119) u125 125),Z3813⟩,⟨Z941,(R Z2006 u111 111),Z2968,Z3931⟩⟩⟩,⟨⟨⟨⟨Z88,Z3957,Z88,Z88⟩,(R u82 Z1010 82),Z2043,(R Z3015 u114 114)⟩,⟨⟨(R u15 Z308 15),(R Z4064 u93 93),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1247,(R Z2297 u61 61),Z3434⟩,⟨(R u15 Z524 15),(R Z1521 u32 32),(R (R Z2642 u119 119) u123 123),Z3670⟩,⟨(R u15 Z781 15),Z1866,Z2795,Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1071 u87 87) u93 93),Z2063,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z372,Z4111,Z372,Z372⟩,(R u18 Z1303 18),Z2341,Z3500⟩,⟨(R Z614 u108 108),(R u96 (R u95 Z1640 95) 96),Z2679,Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u97 97),(R Z2883 u55 55),Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4022 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1349,Z2453,Z3566⟩,⟨Z651,(R Z1768 u43 43),Z2710,Z3789⟩,⟨(R u82 Z910 82),(R Z1955 u110 110),(R (R Z2935 u59 59) u61 61),Z3915⟩⟩,⟨⟨⟨Z244,(R Z4044 u91 91),Z244,Z244⟩,Z1192,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3328⟩,⟨⟨(R u65 Z452 65),Z4161,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1438 96),(R (R Z2537 u97 97) u114 114),Z3602⟩,⟨(R Z720 u110 110),(R u34 Z1810 34),Z2761,Z3826⟩,⟨Z970,Z2011,Z2977,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3981 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z2047,Z3085⟩,⟨⟨(R u15 Z315 15),Z4091,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1259,Z2320,Z3460⟩,⟨(R u107 Z547 107),(R u96 Z1539 96),(R (R Z2646 u119 119) u123 123),Z3686⟩,⟨Z814,Z1875,(R Z2804 u114 114),Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4008,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),Z2083,Z3196⟩,⟨⟨Z382,Z4125,Z382,Z382⟩,(R u82 Z1319 82),Z2345,Z3524⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2683,Z3759⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),Z2904,Z3899⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4028 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1132,(R u34 Z2122 34),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1366 u31 31) u59 59),Z2460,Z3578⟩,⟨(R (R Z668 u79 79) u93 93),Z1779,(R (R Z2724 u55 55) u61 61),Z3799⟩,⟨Z924,(R Z1979 u55 55),Z2948,Z3920⟩⟩,⟨⟨⟨Z262,(R Z4048 u91 91),Z262,Z262⟩,(R u96 Z1223 96),Z2235,Z3339⟩,⟨⟨Z489,Z4165,Z489,Z489⟩,Z1455,(R u34 (R u18 Z2557 18) 34),Z3632⟩,⟨(R u15 Z725 15),(R u34 Z1815 34),Z2768,Z3830⟩,⟨(R u18 Z974 18),Z2019,Z2991,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),Z2028,Z2998⟩,⟨⟨Z287,(R Z4056 u93 93),Z287,Z287⟩,(R u96 Z1228 96),Z2242,Z3366⟩,⟨Z504,(R (R Z1473 u31 31) u61 61),Z2604,Z3641⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1838 98),Z2782,Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3986 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,Z2055,(R Z3096 u59 59)⟩,⟨⟨Z330,Z4101,Z330,Z330⟩,(R Z1286 u93 93),(R (R Z2328 u111 111) u125 125),Z3467⟩,⟨Z593,Z1546,Z2655,Z3725⟩,⟨(R u96 Z819 96),Z1886,Z2872,Z3876⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,(R u82 Z1103 82),(R u107 Z2094 107),Z3221⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,(R u82 Z1329 82),(R u63 Z2396 63),Z3540⟩,⟨Z628,(R u98 Z1735 98),(R Z2695 u114 114),Z3764⟩,⟨(R u18 Z893 18),(R u34 Z1922 34),(R Z2911 u128 128),Z3906⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4033 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3319⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1402,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3591⟩,⟨Z694,Z1791,(R (R Z2748 u119 119) u125 125),Z3808⟩,⟨Z937,Z1988,(R (R Z2964 u123 123) u125 125),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1007 82),Z2040,Z3007⟩,⟨⟨(R Z298 u66 66),(R Z4061 u93 93),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,Z2283,Z3397⟩,⟨(R u15 Z513 15),Z1508,(R (R Z2620 u55 55) u59 59),Z3651⟩,⟨Z777,Z1854,Z2789,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1048,Z2060,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4108,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u18 Z1293 18),Z2333,Z3493⟩,⟨Z605,(R u96 (R u95 Z1635 95) 96),Z2671,Z3737⟩,⟨(R u96 Z823 96),Z1893,(R Z2880 u55 55),Z3883⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4017 u87 87) u91 91),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),(R u107 Z2102 107),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,Z1337,Z2446,Z3553⟩,⟨(R u15 Z633 15),Z1746,Z2700,Z3784⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z2932,Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4040 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1186,(R u107 Z2211 107),Z3324⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1432 96),Z2512,Z3596⟩,⟨Z714,(R u34 Z1800 34),Z2753,Z3816⟩,⟨Z953,(R (R Z2008 u111 111) u119 119),Z2969,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),Z2044,(R Z3016 u114 114)⟩,⟨⟨(R u15 Z309 15),Z4079,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1248,(R Z2299 u61 61),Z3445⟩,⟨(R u15 Z529 15),(R Z1522 u32 32),(R Z2643 u119 119),Z3680⟩,⟨(R u15 Z782 15),Z1867,Z2799,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1075 u87 87) u93 93),Z2064,Z3177⟩,⟨⟨Z377,Z4112,Z377,Z377⟩,(R u18 Z1306 18),Z2342,Z3505⟩,⟨(R Z615 u108 108),(R u96 Z1644 96),Z2680,Z3749⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1901 u97 97),(R Z2884 u55 55),Z3895⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4024 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R Z2115 u97 97),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1355,Z2456,Z3574⟩,⟨Z653,(R Z1770 u43 43),Z2719,Z3792⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1958,(R (R Z2938 u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨Z247,(R Z4045 u91 91),Z247,Z247⟩,Z1198,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3333⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,(R u96 Z1439 96),(R (R Z2538 u97 97) u114 114),Z3603⟩,⟨(R Z721 u110 110),(R u34 Z1811 34),Z2762,Z3827⟩,⟨(R u18 Z971 18),Z2013,Z2978,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3982 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z2051,Z3087⟩,⟨⟨(R u15 Z317 15),Z4093,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1260,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3462⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 Z1540 96),Z2647,Z3688⟩,⟨(R u96 Z815 96),Z1877,(R Z2805 u114 114),Z3868⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,(R u18 Z1083 18),(R Z2086 u43 43),(R Z3198 u61 61)⟩,⟨⟨Z389,Z4127,Z389,Z389⟩,(R u82 Z1322 82),Z2354,Z3525⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1668 1) 34),Z2690,Z3760⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),(R Z3900 u87 87)⟩⟩,⟨⟨⟨Z218,(R Z4029 u87 87),Z218,Z218⟩,Z1135,(R u34 Z2125 34),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3579⟩,⟨(R (R Z670 u79 79) u93 93),(R u107 Z1780 107),(R (R Z2726 u55 55) u61 61),Z3800⟩,⟨Z926,(R Z1982 u55 55),(R (R Z2959 u123 123) u125 125),Z3921⟩⟩,⟨⟨⟨Z275,(R Z4049 u91 91),Z275,Z275⟩,Z1224,Z2236,Z3341⟩,⟨⟨Z491,Z4166,Z491,Z491⟩,Z1464,(R u34 (R u18 Z2560 18) 34),Z3633⟩,⟨(R u15 Z726 15),(R u98 Z1826 98),Z2776,Z3832⟩,⟨(R u18 Z981 18),Z2020,Z2992,Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
