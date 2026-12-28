import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2241822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342595) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 51133398278219) (lf 3490077)) (node (lf 5570453523) (lf 100617260679318) (lf 893029) (lf 3490135)) (node (lf 50031738740763) (lf 11806492703664302850080) (lf 131957302051020) (lf 3539327)) (node (lf 2214846481) (lf 7583965201) (lf 16980582645) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 6241869909) (lf 3457321)) (node (lf 47830836387863) (lf 12953526425) (lf 130857387704486) (lf 3162467)) (node (lf 120409073901723) (lf 696397) (lf 16040911023) (lf 136349106503696)) (node (lf 88521223381137) (lf 63227757748243) (lf 68726792364093) (lf 15436464230))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 12550856883) (lf 121510733389981) (lf 3277113)) (node (lf 118207768879239) (lf 103366643826842) (lf 136355549880520) (lf 3285391)) (node (lf 121506840682645) (lf 598025) (lf 132507057856689) (lf 136349643374616)) (node (lf 10846928731713944436742) (lf 1744981) (lf 1949918) (lf 133053121708086))) (node (node (lf 82209907429036952849072140) (lf 2007229) (lf 14967038111) (lf 3195205)) (node (lf 84122774184073) (lf 12685107357) (lf 130857723322538) (lf 3375481)) (node (lf 122606352326807) (lf 7315628109) (lf 134156727894194) (lf 11678236702)) (node (lf 1400875) (lf 122060220809366) (lf 3293443) (lf 13087801408)))) (node (node (node (node (lf 1204363) (lf 16241279043) (lf 1204363) (lf 1204363)) (lf 7315234829) (lf 12765570287955625000986) (lf 3440927)) (node (lf 12013723795) (lf 66524816023607) (lf 61029942616103) (lf 3359067)) (node (lf 87421711769739) (lf 869298094524989600) (lf 7584211051) (lf 11678122000)) (node (lf 35736342732817) (lf 16174948553) (lf 8121131113) (lf 14630469667))) (node (node (node (lf 84122371432583) (lf 128657491050586) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 68725718605909) (lf 3326251)) (node (lf 30238650327047) (lf 1531963) (lf 62129454243881) (lf 3424615)) (node (lf 8043618172539877081226) (lf 1679561) (lf 62129856946225) (lf 11678187544)) (node (lf 725166411895472272) (lf 120410953392339) (lf 14020102025498287898684) (lf 16644423800))) (node (node (node (lf 93468824273035) (lf 133057014022256) (lf 93468824273035) (lf 93468824273035)) (lf 16308986035) (lf 995415378645057692) (lf 3506491)) (node (lf 118209782145171) (lf 35738222026797) (lf 61030211084331) (lf 3457393)) (node (lf 8117414157133615939732) (lf 127557309112456) (lf 1085498367919587504) (lf 100066027552796)) (node (lf 127005338427527) (lf 696341) (lf 8658067521) (lf 12482797626))) (node (node (lf 114910844559497) (lf 31339772796951) (lf 6241787937) (lf 3342661)) (node (lf 828750302635278484) (lf 16980123837) (lf 68727060930667) (lf 3219847)) (node (lf 122056529404058) (lf 15906480269) (lf 68727597867123) (lf 10603749406)) (node (lf 10994736873683535806474) (lf 712789) (lf 3482023) (lf 128655746220096)))) (node (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 1071953480082866342) (lf 121510733439131) (lf 3195173)) (node (lf 14161436819) (lf 66524816023577) (lf 13208364209916567142438) (lf 3539291)) (node (lf 120407060603027) (lf 106115221553312) (lf 16175194347) (lf 9664225296)) (node (lf 4362346521) (lf 132505178546321) (lf 16712106216) (lf 12215238710))) (node (node (node (lf 1138699) (lf 138553095848026) (lf 1138699) (lf 1138699)) (lf 131954281685136) (lf 8389369933) (lf 3309875)) (node (lf 84023517546404981246148614) (lf 32439015923739) (lf 108807751456828358694338600) (lf 3359083)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 62129722499121) (lf 10201096216)) (node (lf 352291) (lf 133605361377491) (lf 139104597278908) (lf 12214362166))) (node (node (node (lf 112159850864778) (lf 138554706460786) (lf 112159850864778) (lf 112159850864778)) (lf 133602945163411) (lf 778271) (lf 3375425)) (node (lf 118209782145159) (lf 68723570860077) (lf 13355938164705535475786) (lf 3391859)) (node (lf 18144022454295) (lf 12175328511995280900106) (lf 64329148424243) (lf 117658213859356)) (node (lf 126456052375686) (lf 14295916693) (lf 1056881) (lf 12483076154))) (node (node (lf 936845489248239752) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 1269787) (lf 35738222010417) (lf 68727060930605) (lf 3506557)) (node (lf 18144022470681) (lf 15973728464) (lf 13724936101522781798484) (lf 10604027934)) (node (lf 129205167022219) (lf 8120885273) (lf 3178761) (lf 138551351017536)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 122060556427418) (lf 3326245)) (node (lf 10537345173) (lf 16711622839) (lf 130857454854370) (lf 3473761)) (node (lf 102815008776339) (lf 680003) (lf 16040943847) (lf 126453501706256)) (node (lf 106113677910173) (lf 63227757764691) (lf 136905574121656) (lf 1597614))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 68725718491165) (lf 3424567)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 136904835915977) (lf 3309933)) (node (lf 121506840682651) (lf 598087) (lf 111225898279995991730552880) (lf 10201374744)) (node (lf 1315106069726691362) (lf 8043744303020015894674) (lf 1056863) (lf 12214640694))) (node (node (lf 1215980696489771014) (lf 1466517) (lf 14967070935) (lf 3506497)) (node (lf 7896026205551422750854) (lf 11658900734477227884572) (lf 130307900334251) (lf 3277173)) (node (lf 10551960966121102983190) (lf 7315497035) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 3825606697) (lf 5839151127) (lf 3187075) (lf 133053390143546))) (node (node (lf 1543675923) (lf 100617327796375) (lf 133056343859394) (lf 3277139)) (node (lf 32437673615379) (lf 11806208974138999439392) (lf 139104396091627) (lf 3408255)) (node (lf 18144022437905) (lf 7583965261) (lf 16712114419) (lf 133051511095326)) (node (lf 3288703019) (lf 598041) (lf 3178773) (lf 14631329882))))) (node (node (node (node (node (lf 1138823) (lf 15705071722) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 51133398278171) (lf 3522845)) (node (lf 10134659219) (lf 1515577) (lf 958565) (lf 3539287)) (node (lf 50031738707987) (lf 106115557171377) (lf 138554371817676) (lf 83572547584016)) (node (lf 4362346527) (lf 12396716465226405969936) (lf 16712114389) (lf 12482723875))) (node (node (node (lf 91269532549255) (lf 138552827412566) (lf 91269532549255) (lf 91269532549255)) (lf 62126769446929) (lf 6241869901) (lf 3162411)) (node (lf 47832447000599) (lf 16711688377) (lf 1908841) (lf 3195235)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 1958063) (lf 138548129792016)) (node (lf 106113677893785) (lf 63228026183699) (lf 14020102025498824900700) (lf 15704899690))) (node (node (node (lf 10403029131) (lf 133056611369066) (lf 10403029131) (lf 10403029131)) (lf 12282388627) (lf 139103053766813) (lf 3359035)) (node (lf 118209782161559) (lf 103366643761306) (lf 1925227) (lf 3309935)) (node (lf 103914654638221) (lf 15638077641) (lf 132507057660081) (lf 138548666662936)) (node (lf 10847144904496058220550) (lf 696403) (lf 8658067577) (lf 136351656640566))) (node (node (lf 82209907429036952849055752) (lf 1098981675520901268) (lf 1826975) (lf 3227973)) (node (lf 101715631349911) (lf 16980091067) (lf 129758144512170) (lf 3424633)) (node (lf 87971601793174) (lf 14832771277) (lf 134156727763122) (lf 100066161770526)) (node (lf 58827831877675) (lf 14430126230) (lf 3326211) (lf 117660629778496)))) (node (node (node (node (lf 1597579) (lf 16241942642) (lf 1597579) (lf 1597579)) (lf 97318524510375) (lf 12765570287955624935450) (lf 3490079)) (node (lf 14161207443) (lf 31339772715033) (lf 61029808365639) (lf 3391835)) (node (lf 102815008792731) (lf 106115490054320) (lf 7584211047) (lf 100065222246416)) (node (lf 2214830097) (lf 14027399313) (lf 8121131065) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849681) (lf 68725718605853) (lf 3244337)) (node (lf 47830836371463) (lf 33539064487979) (lf 66527500755017) (lf 3457383)) (node (lf 1286173) (lf 1745097) (lf 62129856913457) (lf 100065759117336)) (node (lf 864779649745649808) (lf 133605092925651) (lf 139104664527069) (lf 16912859260))) (node (node (node (lf 1155085) (lf 136355548954736) (lf 1155085) (lf 1155085)) (lf 16308920467) (lf 1826911) (lf 3522875)) (node (lf 100615985488007) (lf 35738222026781) (lf 59930565173323) (lf 3482023)) (node (lf 8117414155484147122316) (lf 58829979623499) (lf 1085498367919390896) (lf 102265050841116)) (node (lf 127005875298439) (lf 7852433429) (lf 8658034801) (lf 13087752250))) (node (node (lf 114910844690577) (lf 30239992635415) (lf 12987084340327048937504) (lf 3162439)) (node (lf 828746454143238280) (lf 139101174472861) (lf 62129722712141) (lf 3375485)) (node (lf 122056529404054) (lf 15973728464) (lf 68727329415253) (lf 13087522846)) (node (lf 102816082649227) (lf 712777) (lf 3514795) (lf 131954281152576)))) (node (node (node (node (lf 1543626759) (lf 16913031292) (lf 1543626759) (lf 1543626759)) (lf 130853696299178) (lf 122610245066907) (lf 3227941)) (node (lf 1220629) (lf 11511308769138242289688) (lf 13208364209366475784230) (lf 3318163)) (node (lf 102814874558603) (lf 1597507) (lf 16175194343) (lf 13087408144)) (node (lf 4362346513) (lf 1080978823225868432) (lf 136905574121656) (lf 12483674170))) (node (node (node (lf 1006739467) (lf 16241279077) (lf 1006739467) (lf 1006739467)) (lf 1466419) (lf 6241755165) (lf 3326259)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 108807751488355205353373736) (lf 3391851)) (node (lf 85837127663781805736280076) (lf 12027664485213765386246) (lf 111225898279995991999184976) (lf 13087473688)) (node (lf 417827) (lf 120410953375891) (lf 139104060407996) (lf 13087719478))) (node (node (node (lf 112160656171146) (lf 138555109113976) (lf 112160656171146) (lf 112160656171146)) (lf 133603213598867) (lf 6376087639) (lf 3408193)) (node (lf 7895918115861830975622) (lf 68723570860061) (lf 13355938164705535475754) (lf 3424627)) (node (lf 18144022454287) (lf 1679437) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 3288670247) (lf 16443482325) (lf 8657969217) (lf 126456320278586))) (node (node (lf 936845490254913676) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3342667)) (node (lf 32437673631771) (lf 35738222010401) (lf 68726792233005) (lf 3539325)) (node (lf 18144022470673) (lf 15973728464) (lf 13724936103172250566740) (lf 126454441230366)) (node (lf 102266259726474) (lf 991317) (lf 3211535) (lf 14362001475)))) (node (node (node (node (lf 4765048839) (lf 128657222615126) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 120960977617050) (lf 3162407)) (node (lf 117108525703317) (lf 106115288719513) (lf 1071984270166999206) (lf 3490145)) (node (lf 120407194820755) (lf 811075) (lf 1958123) (lf 128652524994576)) (node (lf 88521357598865) (lf 63228026200147) (lf 2072701) (lf 14362722390))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 11289668611578869858322) (lf 139103053766869) (lf 3506487)) (node (lf 100615985504407) (lf 103916399648939) (lf 136905372803273) (lf 3342701)) (node (lf 86322065875085) (lf 7047028807) (lf 111225898279994892218925104) (lf 128653061865496)) (node (lf 1368103) (lf 8929188018558074372242) (lf 909407) (lf 126456051843126))) (node (node (lf 1187857) (lf 2007219) (lf 1827035) (lf 3522881)) (node (lf 1253401) (lf 12953559227) (lf 130857723322594) (lf 3309941)) (node (lf 10551960966121102983182) (lf 5167996941) (lf 134706483716307) (lf 136349911810076)) (node (lf 7046832169) (lf 5839052823) (lf 3195139) (lf 136351925076026))) (node (node (lf 3422740499) (lf 101167352135846) (lf 133056612294850) (lf 3342675)) (node (lf 50029859659795) (lf 11806492703664571351088) (lf 132507057873101) (lf 3441023)) (node (lf 35736342749209) (lf 5436448785) (lf 16980549875) (lf 136350046027806)) (node (lf 4094009387) (lf 991257) (lf 3277077) (lf 1597541))))) (node (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 51133398212635) (lf 3359007)) (node (lf 14161191059) (lf 35737953558569) (lf 1892455) (lf 3211609)) (node (lf 50031738707979) (lf 106115557105825) (lf 138554573168844) (lf 85771570872336)) (node (lf 35736342732825) (lf 16174948557) (lf 16980549845) (lf 1597475))) (node (node (node (lf 40134926016521) (lf 14630559834) (lf 40134926016521) (lf 40134926016521)) (lf 11216124826914660876304) (lf 8389369947) (lf 3244331)) (node (lf 30238650327059) (lf 16711622809) (lf 66528037642343) (lf 3309923)) (node (lf 120409073868939) (lf 1646787) (lf 1974385) (lf 85772107743256)) (node (lf 106113677893777) (lf 102157552558725185994768402) (lf 14020102025498824900668) (lf 16107552880))) (node (node (node (lf 11476770955) (lf 136355146301546) (lf 11476770955) (lf 11476770955)) (lf 16308953267) (lf 139103053717661) (lf 3391803)) (node (lf 100615985488019) (lf 102816283967642) (lf 61030211084387) (lf 3375473)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 132506789224625) (lf 86871887822876)) (node (lf 100617059360903) (lf 761941) (lf 8658067569) (lf 138550679928886))) (node (node (lf 97316510998665) (lf 1499191) (lf 761937) (lf 3260741)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 130857656139946) (lf 3449251)) (node (lf 999887088878043286) (lf 15906513101) (lf 133605831098546) (lf 102265185058846)) (node (lf 58827831861259) (lf 14899929238) (lf 3350935) (lf 119859653066816)))) (node (node (node (node (lf 1597587) (lf 16643981379) (lf 1597587) (lf 1597587)) (lf 131403519221931) (lf 12765570287405265141786) (lf 3522847)) (node (lf 12013756563) (lf 66524279136281) (lf 13208364209916567371846) (lf 3440987)) (node (lf 120407194837147) (lf 106115490054304) (lf 7449960551) (lf 102264245534736)) (node (lf 4362346525) (lf 16174948497) (lf 8121032761) (lf 16241279011))) (node (node (node (lf 109960827576454) (lf 133055537627226) (lf 109960827576454) (lf 109960827576454)) (lf 132504104607889) (lf 8389369941) (lf 3162419)) (node (lf 47832447049751) (lf 33539064487963) (lf 66527500754985) (lf 3309929)) (node (lf 51131384569883) (lf 1745101) (lf 62129856716849) (lf 102264782405656)) (node (lf 864779649611399312) (lf 133605361361107) (lf 139104597410012) (lf 102266795671606))) (node (node (node (lf 42333143965709) (lf 138554572243056) (lf 42333143965709) (lf 42333143965709)) (lf 102816619585683) (lf 778331) (lf 3277117)) (node (lf 118208171532423) (lf 68723839311931) (lf 61030076801067) (lf 3506545)) (node (lf 8117414157133615890572) (lf 58829979607051) (lf 1085498367650955440) (lf 105563585773596)) (node (lf 100067236438150) (lf 14832804051) (lf 1056889) (lf 117660227125306))) (node (node (lf 792721505079361672) (lf 11437233557518980268054) (lf 1859683) (lf 3211591)) (node (lf 828750302635278472) (lf 16980091037) (lf 68726792478797) (lf 3391869)) (node (lf 122056462254230) (lf 1818832) (lf 68727597867093) (lf 117658348077086)) (node (lf 129205167055019) (lf 991319) (lf 3547567) (lf 133053792796736)))) (node (node (node (node (lf 2617368583) (lf 119861129461846) (lf 2617368583) (lf 2617368583)) (lf 130853696299174) (lf 122060556427474) (lf 3260709)) (node (lf 1243039678253408274) (lf 12953526455) (lf 131407277777123) (lf 3375457)) (node (lf 120407060603019) (lf 581699) (lf 1974511) (lf 117657408552976)) (node (lf 88521357631641) (lf 1728595) (lf 16712106168) (lf 12886327360))) (node (node (node (lf 2885787659) (lf 16643981413) (lf 2885787659) (lf 2885787659)) (lf 32439284424723) (lf 8389369885) (lf 3359031)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 136905372803303) (lf 3457387)) (node (lf 85837127663781805736230924) (lf 12027736542807803314182) (lf 111225898279995991999184944) (lf 117657945423896)) (node (lf 811043) (lf 133605092909203) (lf 1139544861982818492) (lf 117659958689846))) (node (node (lf 17043571204107) (lf 1515699) (lf 6376087583) (lf 3440961)) (node (lf 7896026205551489900690) (lf 68723839311917) (lf 13355938164705535279146) (lf 3506547)) (node (lf 52229017165847) (lf 5436448843) (lf 1666395641519816754) (lf 128653330300956)) (node (lf 3825541159) (lf 1761367) (lf 1056833) (lf 128655343566906))) (node (node (lf 936845490254913672) (lf 1396146124410372118) (lf 133606435250403) (lf 3211601)) (node (lf 50029859676187) (lf 35738221944865) (lf 110016382146554406048989228) (lf 3359103)) (node (lf 35736342749213) (lf 1949918) (lf 139104933028083) (lf 128653464518686)) (node (lf 128655344099466) (lf 696345) (lf 3244303) (lf 14362894422)))) (node (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 62126769446957) (lf 122060489244826) (lf 3211559)) (node (lf 1237015) (lf 136902151184567) (lf 1071984270166999206) (lf 3514795)) (node (lf 102815008776331) (lf 1728707) (lf 16040943791) (lf 131951059927056)) (node (lf 106113677910169) (lf 63228026216531) (lf 68727329366109) (lf 14631157850))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 11289920813158002606098) (lf 121510733455517) (lf 3522871)) (node (lf 118208171548823) (lf 102816351084699) (lf 131957033582792) (lf 3162479)) (node (lf 121506572230805) (lf 663625) (lf 132507192074417) (lf 131951596797976)) (node (lf 56628540153895) (lf 8929206032956583854226) (lf 210015311741022) (lf 128655075131446))) (node (node (lf 44531361898509) (lf 1548473) (lf 14967070879) (lf 3547567)) (node (lf 1677910037) (lf 106115557187741) (lf 1071986469458690218) (lf 3342709)) (node (lf 10551960966121102950414) (lf 7315529805) (lf 133605898215603) (lf 138548935098396)) (node (lf 3825541129) (lf 12617996332616565440534) (lf 3227907) (lf 138550948364346))) (node (node (lf 5570224147) (lf 101167352135830) (lf 827491) (lf 3408215)) (node (lf 32437673615371) (lf 11806492703664571351072) (lf 139104127639757) (lf 3473791)) (node (lf 2214846489) (lf 7583965257) (lf 16443662549) (lf 138549069316126)) (node (lf 3020251149) (lf 12691900401952093700120) (lf 3293463) (lf 15435874371))))) (node (node (node (node (node (lf 1597575) (lf 16107724912) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 12765570287955625001034) (lf 3408159)) (node (lf 10403111059) (lf 35737953558553) (lf 61029942616163) (lf 3293529)) (node (lf 87421711769747) (lf 106115288670369) (lf 1957999) (lf 86871082516496)) (node (lf 2214830105) (lf 14027432081) (lf 2039929) (lf 14362001443))) (node (node (node (lf 9740205152083657170950) (lf 126458467762266) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751783057) (lf 6241869853) (lf 3309867)) (node (lf 47830836371475) (lf 136902151184537) (lf 62129454243913) (lf 3342691)) (node (lf 8043492070650799079562) (lf 1679555) (lf 62129856946257) (lf 86871619387416)) (node (lf 106113677861009) (lf 102158438002440724053245970) (lf 14020102025498824769596) (lf 16241770610))) (node (node (node (lf 11476885643) (lf 138554169589866) (lf 11476885643) (lf 11476885643)) (lf 12550824083) (lf 139103053652125) (lf 3440955)) (node (lf 118208171532435) (lf 1548349) (lf 61030211084363) (lf 3408241)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 1085498367919587536) (lf 11678220316)) (node (lf 127005875364007) (lf 958549) (lf 1056893) (lf 105565599039546))) (node (node (lf 114910844559501) (lf 31339772796967) (lf 761889) (lf 3293509)) (node (lf 720660063086346376) (lf 12953559197) (lf 1941613) (lf 3187075)) (node (lf 999887088878043286) (lf 15906611405) (lf 2007157) (lf 105563719991326)) (node (lf 10994520700901422022666) (lf 122060220809366) (lf 3449251) (lf 126456722931776)))) (node (node (node (node (lf 106662426919046) (lf 16644595832) (lf 106662426919046) (lf 106662426919046)) (lf 96768768688294) (lf 122610379350227) (lf 3178789)) (node (lf 14161240211) (lf 66524816023593) (lf 13208364209916567371814) (lf 3490139)) (node (lf 102814874558611) (lf 106115489988768) (lf 1648379043718709350) (lf 105562780467216)) (node (lf 2214797329) (lf 132505178579089) (lf 13872528070710125199416) (lf 16643981347))) (node (node (node (lf 109961364447366) (lf 136354072559706) (lf 109961364447366) (lf 109961364447366)) (lf 131953275027600) (lf 6241820701) (lf 3277107)) (node (lf 47832446984199) (lf 33539064422427) (lf 66528037642281) (lf 3342697)) (node (lf 85837127537679366701088780) (lf 116561924391106) (lf 62129722695761) (lf 105563317338136)) (node (lf 319523) (lf 133604958691475) (lf 139104597409980) (lf 105565330604086))) (node (node (node (lf 86321394720907) (lf 136355683172466) (lf 86321394720907) (lf 86321394720907)) (lf 133603213631667) (lf 778327) (lf 3350935)) (node (lf 118209782210711) (lf 33539064438813) (lf 61030076604459) (lf 3359091)) (node (lf 1302559) (lf 12175256454401242972170) (lf 1990771) (lf 10469531676)) (node (lf 126456052433063) (lf 16443416787) (lf 8658034753) (lf 119859250413626))) (node (node (lf 936836693155217544) (lf 1396146674501828646) (lf 63229100089443) (lf 3342663)) (node (lf 828750302635262088) (lf 1581121) (lf 68727060930637) (lf 3416479)) (node (lf 1318945) (lf 1949904) (lf 13724918087124272316500) (lf 119857371365406)) (node (lf 129204361715851) (lf 712729) (lf 3383707) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 14362124374) (lf 4764852231) (lf 4764852231)) (lf 130853629149350) (lf 999920078253867162) (lf 3309861)) (node (lf 86321931657363) (lf 12416639129) (lf 128108608643239) (lf 3408225)) (node (lf 120409073885339) (lf 614467) (lf 16175194287) (lf 119856431841296)) (node (lf 88521357631633) (lf 50033618231379) (lf 16712007864) (lf 1425475))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 68725718556701) (lf 3408183)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 132506789404873) (lf 3244397)) (node (lf 103914654638235) (lf 1646665) (lf 111225898279995991998988336) (lf 119856968712216)) (node (lf 368681) (lf 133605361344659) (lf 1056879) (lf 119858981978166))) (node (node (lf 17043571204103) (lf 1548467) (lf 6376054815) (lf 3473729)) (node (lf 7896026205551489900678) (lf 68723839311901) (lf 13355938164155175485482) (lf 3539315)) (node (lf 17044242358287) (lf 6241755211) (lf 1666395641519685682) (lf 131951865233436)) (node (lf 7046766631) (lf 5839151175) (lf 3162371) (lf 131953878499386))) (node (node (lf 1204243) (lf 101717107859607) (lf 128658297348290) (lf 3162451)) (node (lf 50031738724379) (lf 35737953509409) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 2214846493) (lf 1712209) (lf 136905641320661) (lf 131951999451166)) (node (lf 1053944579064422538) (lf 991305) (lf 3375377) (lf 14630469699)))) (node (node (node (node (lf 11208302727) (lf 133055269191766) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 1810525) (lf 3309863)) (node (lf 30238650343447) (lf 136901614297241) (lf 130857454854310) (lf 3539297)) (node (lf 120407194820747) (lf 1859779) (lf 1958119) (lf 133050571571216)) (node (lf 106113677910161) (lf 50033618214931) (lf 68727329366077) (lf 1425509))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 11289920815357025861650) (lf 139103053766861) (lf 3211577)) (node (lf 100615582834823) (lf 103366643826858) (lf 136355080093896) (lf 3211631)) (node (lf 121506572230797) (lf 860233) (lf 132507057856721) (lf 133051108442136)) (node (lf 56628540137479) (lf 8929206034056095482002) (lf 1958111) (lf 131953610063926))) (node (node (lf 44533509398541) (lf 2007225) (lf 1827031) (lf 3178821)) (node (lf 88520954929301) (lf 139101174472891) (lf 1071986469458690218) (lf 3252619)) (node (lf 88521357615255) (lf 5436448781) (lf 134156727894226) (lf 10603487262)) (node (lf 89464347826477860678582280) (lf 14899929298) (lf 3260675) (lf 12885450816))) (node (node (lf 3422773267) (lf 101167352037526) (lf 860261) (lf 3424599)) (node (lf 50029859659787) (lf 11806492703664571285536) (lf 139104396091597) (lf 3506559)) (node (lf 35736342749201) (lf 5436416017) (lf 139104933028053) (lf 1425443)) (node (lf 7315234859) (lf 1794139) (lf 3391773) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5242ac3b107bd 0xddc1b848578446 0x1e8428587a490b3 0x181637b860490b7) (w 0x1bdc328485d8ca2 0x2186080815890bf 0x1dec3ed844d0306 0x17b432d4863905e)) (q (w 0x1b8e37286e28cb7 0xc04432c58f0caa 0x21a6111830090cf 0x1a52435c4750931) (w 0x1bd42de486d8c0a 0x1bdc370486f8bde 0x1a5437b86f490e3 0x190e37b864290e7))) (q (q (w 0xe0438c48758d2a 0xe0438347199072 0x17a435548778eee 0x163a43dc49310f3) (w 0x21c431a487d8dc2 0x21fe18f84da90e3 0x1052440c28304f9 0x1bdc36248838762)) (q (w 0xe2c19748858dea 0x17b43064887870e 0x222e36f86b69113 0x198a446c4f70c26) (w 0x13de19184f71116 0x9fa331c1ed042d 0x1d5a445c0bf038a 0x136a447c82b084e)))) (q (q (q (w 0x1bfc2de489188ea 0x16f42f687008dff 0x2b4430460d8c1a 0x1d92449c44f0306) (w 0x9f244ac76103da 0x6ec1404897813a 0x2e40b548998926 0x142428688389137)) (q (w 0x227e080815a913b 0xc042c6c58d0a71 0x3a450c6510d8a 0x1b9c31648a384a6) (w 0x18b60dc823d0c1e 0x9ba452c0cf02d9 0xb3417d48a78512 0x22ae32186509153))) (q (q (w 0x60c16682fd0566 0x13e42a348ad8b8e 0x22c60e3849a915f 0x136a459c5750ac5) (w 0x1bbc34b48b589f2 0x2f40b548b78dda 0x1e6c05e81669173 0x2f43da48bb8ec2)) (q (w 0x3a45ec1670176 0x1a7434d48bf8fea 0x230e23586591183 0x11aa2f3c5e70c71) (w 0x1bbc329463990da 0x114c3b7486d8dda 0x43c089800e918b 0x1a2637b8688918f))))) (q (q (q (q (w 0x17ac32448c98d2a 0x191637786449197 0x232c34748cd8c0e 0x233e3fc800e9197) (w 0xbfa468c6890dd5 0x204c00748d39186 0x235e3f0800e91ab 0x16f246cc7cb001d)) (q (w 0x148c3ca46fb8df6 0x18d637b863491b7 0x1942438c87104e5 0x237e13988dd8c6a) (w 0x18ea470c2330569 0x238e30582730bd6 0x19fe30486e50cfd 0x3a472c5e70c11))) (q (q (w 0x1b2c37e48e78f66 0x1ed4144882091d3 0x71c14048eb8fc6 0x10fe21f832e91db) (w 0x1f0a477c3ed0ef5 0x1bb2478c7b507da 0x17ac30548f38dde 0x18fc37486108c17)) (q (w 0x1a6c235463f8372 0xb6c3e645eb8bd6 0x23de32f832291eb 0x17960dc85e50c31) (w 0x85a30cc3230cd2 0x2cc0b348f983d6 0x15d42ca48fb8232 0x23fe2bc859491fb)))) (q (q (q (w 0x24061608047057d 0x5b2481c1ed09c1 0x148c2e0490588c6 0x2426114830a920f) (w 0x18da446c88d0371 0x1bbc345490b8c8a 0x2132487c67d121b 0x2132488c83f096a)) (q (w 0x1642489c7ab0452 0x12d440c49158aea 0x17343f74917903a 0x9842ca49198baa) (w 0x247612b827a9237 0x247e3ff850b100d 0x1db248ec1c71239 0x115440a48c5918a))) (q (q (w 0x1dd2462c8c508ae 0x127a490c7770a12 0x85a491c1c70a42 0x148c1b94925838e) (w 0x24a61ce8826924f 0x24ae16682cb0eb9 0x16f417f885f0de9 0x1d6416587d890bf)) (q (w 0x1d1c16b87aa925b 0x24c618f84a0925f 0x3a47cc5bf11f1 0x11bc3ba49338f32) (w 0x84a49bc779126b 0xd0c25f493983d6 0x210249dc54b0a92 0x57249ec50d0a16)))))) (q (q (q (q (q (w 0x1734425493f8c1a 0x90415f49418ba2 0x2d4126827c9287 0x17a62f486c8849b) (w 0x1b263d285090f45 0x25163cd83ed0f51 0xd261c484b70691 0xe4a4a3c3650a09)) (q (w 0x1ac24a4c32b065a 0x1b9436946b18dee 0x252e022806c8da7 0xbf24a6c6f70d9d) (w 0x8cc15f494f90da 0x334063800e92a3 0x15241c2850292a7 0x97416049558a9a))) (q (q (w 0x194417e495784aa 0x256e45582b492b3 0x1b9c2eb495d85fa 0x6e4000860f12bf) (w 0x1b4637786d092c3 0x17be2f786cf0aa9 0x2367c6510466 0x9d22ecc5d90bae)) (q (w 0x1062485c2b31216 0x22ac15b4963883e 0x25961c4832e9157 0x13722f6c5ed0c95) (w 0x78410b464b89f2 0xb2c4ae49678376 0x7b4109495d8b72 0x159c16385b092d3)))) (q (q (q (w 0x25b61c0853892d7 0x1d9a4b7c4f90b59 0xa2440749718512 0x8dc2ac49738fc2) (w 0x25de023816892eb 0x10fa4bcc95302d5 0x2374138443b8876 0x1d824bdc2fd087f)) (q (w 0x1b2c35a497d88a2 0x16cc13085ac8d6b 0x260611b82b492ff 0x16ca359c6ef0d65) (w 0x17b4159498389ce 0x261e25b8546930b 0x19de32f86e70ced 0x19c24c4c323074a))) (q (q (w 0xd3c32f898b8dce 0x86410a434f8646 0x1276251849c931b 0x16c2434c5b910d1) (w 0x13a42d4498f85be 0x264e28d83749323 0x236e22588db06e9 0x10724cac02102d9)) (q (w 0x13a429b43b18762 0x1aa637286a8932f 0xdaa372c51f06e9 0xb4c3a649998a3e) (w 0x21c6438858e9337 0x84a4bbc9770425 0x12fc2a3499d808e 0x164412f8596933f))))) (q (q (q (q (w 0x268e25185969343 0x85a25ec4bd0b21 0x1ccc00749a583de 0xc4412e830e934f) (w 0x197a117c22f1353 0x257e191800112be 0x26ae12a82570619 0x26b6290851d08ed)) (q (w 0x1d424d7c5230f35 0x1fc24d8c81501ee 0x1b324d9c5c70baa 0xf4c2af46cd8d3a) (w 0x26de28d836a936b 0x237613888dd0601 0x26e622b80a102b1 0x9f24ddc24f0ac9))) (q (q (w 0x1bbc30349bd8486 0x27060e384a0937f 0x101c4e1c90d0df1 0x11342e384250b7a) (w 0x271e46682b6938b 0xbf24e4c25d0b29 0xb024e5c5c905ae 0xac42ac49cd8242)) (q (w 0x13a426842b189ae 0x12d42a649cf8a12 0x274e0d1830c93a3 0x2184345c9bf0d15) (w 0xe0a4dfc1010816 0x41a880570a12 0x1ba42eb86710cea 0xc8c32f86610dce)))) (q (q (q (w 0x257a2ebc3550076 0xafa32fc39f072e 0x562338c25b04c2 0x117c1f349d581e6) (w 0x275e212840a87cf 0x1a3c2a9869d0da9 0x178c327867293b3 0x5aa4edc00106a2)) (q (w 0x1b3434d49dd8336 0x129c1be85328d37 0x1b360868168894f 0x5644efc8e504e1) (w 0x278e12a859493c3 0x158a4f2c37706dd 0x279e2bb89e393c6 0x61c3b081090e8d))) (q (q (w 0xbac18649e982fa 0x27b60be872893d7 0x1e724f7c6f90b79 0xb943a349f188b6) (w 0x109421387ab13e7 0x27de22f894493eb 0x1bb637686ef0df1 0x27e62d186f98b7a)) (q (w 0x274a334c6690645 0x279c4fb49fb85d6 0x16f447486aa93fb 0x1e9442d84a5091a) (w 0x23a643685a88d57 0x264a4ffc37708d5 0x14fc2c849fd93fa 0x1a0634e86809403))))))) (q (q (q (q (q (q (w 0x1bb62de86ed0b51 0xae4501c5ed0e01 0xa841884a058b7a 0x18f632e863c940f) (w 0x28262de82710e02 0xad2505c50706e9 0x67c0b54a0d85a6 0xcbc1b289b6941f)) (q (w 0xdba508c79913fa 0x284e1b2836f8b7e 0x28443cc89fd065e 0x284628885c093fb) (w 0x56250ac1810ec1 0x22142de4a17815a 0x286622f8992910b 0x168c4a285670979))) (q (q (w 0x16f437a86f70dd6 0x139c22d879d084a 0x174442d89930896 0x13f43d58a190f4a) (w 0xf3c25e89449437 0x1e6450c8a1b065e 0x12942464a1b93fa 0x1ca41168a06943b)) (q (w 0x6040be87950e12 0x1ca2116c16f0306 0x16541528a1f87de 0xcbc1d5879b079e) (w 0x27f43cc8a1b09f6 0x13ec19783ab128a 0x286e4fe87991436 0x2662510c2a30b29)))) (q (q (q (w 0x1412511c32f06ca 0x289e1dc8a25865a 0xf344e4c9c90b61 0x28a627e8575065e) (w 0x289450d87991445 0x288e3cc89fd1452 0x1584048845f144d 0x288c50d84750af2)) (q (w 0x1e644fe8a2907fe 0x289e12a8560944b 0x288e5118a2513e1 0x288c512c4c10931) (w 0x288e50d851908ea 0x1702514c4b50b21 0x28a44a24a2b8a32 0x13ec19783ab079e))) (q (q (w 0x286c4fe87991446 0x27f62ba85ac8757 0x2dc4f6c9ed0ec1 0x254e3cc800f12a6) (w 0x286e153891b13a5 0x60c39487470f2a 0x11ac511c17d02ee 0x16f437a86f70d2a)) (q (w 0x216c4f286f5884a 0x1e942e884630ec2 0x102a37bc5bf0896 0x1bdc4c949e58202) (w 0xdba37bc99313e2 0x1bdc3d589fd06c6 0x1e6419783ab1326 0x199e33383228def))))) (q (q (q (q (w 0x15924f8c4550b79 0x13da4fec55f04b6 0x27dc4c944f7840a 0x75c25946f78dee) (w 0x25e24fbc48d0926 0x22ec3b087470212 0x1e640b78183031a 0xe144cf497987aa)) (q (w 0x278e2bc89e2933f 0x40407a89f30f25 0xeac4f1899e93e7 0x1bdc2888799065e) (w 0x19de33b83228def 0x1072347c69d0d1d 0x280c2de499f824a 0x1bde4f386f693c7))) (q (q (w 0x5aa355c6ab0f41 0x278c15a49e78176 0x1bde37b894493c7 0x10944f8887308d5) (w 0x27c6163830a90e7 0x1bde4c9845f0ded 0x270e2de89c30811 0x42c501c2dd0581)) (q (w 0x28be25a8546945b 0x28c623a851909b5 0x9ea37bc3ab0dee 0x1702519c27d0042) (w 0xa742ca4a3588c6 0x11e618f8478853b 0xef21dcc31d0771 0xc741dd43bd863a)))) (q (q (q (w 0xefe18e83be8777 0x249a1d8c4590761 0x117c4cc492788c6 0x28de23189069333) (w 0x15c20f4c1b103d1 0xc5c1a845718906 0x12c623f84b086a3 0x15ca259c47f0965)) (q (w 0x120c2b745738906 0x8fe0d9823e8adf 0x8ea11ec1b30479 0x6bc0e0423b8366) (w 0x13d624084f48383 0xe9a1d2c3190749 0x6c40f343a78632 0x6be0d781c283cf))) (q (q (w 0xcca0e1c3150669 0x6d42384333862a 0x11c60da8472866b 0x2652239c5231271) (w 0x1154430499588c6 0x275e22689d690c3 0x2472316c1b30c59 0xc5c4ed43038606)) (q (w 0x197e18c865e923b 0x2282439c45110e5 0x5e443048a18b9e 0x17862f0800093b7) (w 0x22f1c5e30001 0x177400045db8bb6 0x62ef80008bbb 0x6e22efc60f0371)))))) (q (q (q (q (q (w 0x184c0dc460f8c22 0x184e30a81b88c23 0x77a0dcc6170371 0x198419141df8c42) (w 0xc8e33283228c2b 0x143a30bc6bf0a1d 0x1af428746218d86 0x198638085bc8a1f)) (q (w 0x17fa2dec6fd0b79 0x1b2c0ef45ff8dde 0x180634e860083bf 0x1a82301c65d0c05) (w 0x1b9c335465d8dce 0x186e373861a8ccb 0x143a311c6e70c45 0x1ba4351450f8dce))) (q (q (w 0x176e37485da8cd7 0x1852307c6e90c1d 0x1b7c2ee46158dd2 0x184636f86108bbb) (w 0x184a000c6c10001 0x1b0419146138d82 0x17f634985fc8647 0x1782343c6930d0d)) (q (w 0x1a4c33345e18d26 0x18a632786288ccf 0x178a319c64f0c65 0xc6c19a45e38c9e) (w 0x11c618d8470866b 0x11c219ac47d0669 0xc7c23b447188fa 0x1a4e18f800e8c9f)))) (q (q (q (w 0x3a34ec785001d 0x1fec00746a18626 0x1af628e89a48d47 0x3a35fc76b001d) (w 0x202c00746c18ffe 0x1b2e403800e8d87 0x3a36fc80f001d 0x1c4c00746e79006)) (q (w 0x1bbe2e488a88dd3 0x26fa37ec457142d 0x171c439470188aa 0x1e1632282b48e27) (w 0xbf23fdc0f71419 0x14542e048738596 0x26fe28a83709153 0x12ae25584ad0c31))) (q (q (w 0x14da256c86f0ca1 0x17843184a0d910a 0x1e163c286068c63 0x26d250bc0f50df9) (w 0xf3c2b249b5879a 0x144c2e04a398ac2 0x28f628185469477 0x1b244e786b50b79)) (q (w 0x178a4e7c7a30f4a 0x28fe0ae80ab014e 0x28a2520c2d50bc9 0x4240b44a438aee) (w 0x291e47482fe948b 0x16a2524c0910771 0x12b41804a4b858e 0x293e150830c949b))))) (q (q (q (q (w 0x1bb2528c3950ac5 0x1e8c3d286c909d2 0x944062827c8ddb 0x294e119888084a3) (w 0x15342738219148d 0x16ca523c4b50a8e 0xa0c4f84a5585be 0x28362748a0c93e3)) (q (w 0x295e37f860b02b1 0x1d8252cc65b05f9 0x12b417e4a5b82d2 0x278611b89e094bb) (w 0x16c252fc1590ec1 0x141426d4a6185ca 0x225e119889694c7 0x11b4532c5670aa5))) (q (q (w 0x29a633386ac94cf 0x29ae27a86670d71 0x1e821d4c3a90829 0x22142994a6d8dca) (w 0x29be2748532910b 0x2722538c25d0b61 0x19bc0e14a738afe 0x159c2ca4a758bc6)) (q (w 0x3d4215840894ef 0x29ee13085b294f3 0x151a4ecc9d9080d 0x19dc1d34a7d8946) (w 0x107c4fa85b294ff 0x118405e83e093eb 0x1114223832e9503 0xac6158840c9507)))) (q (q (q (w 0x168a542c1910e51 0x25e43944a8789d2 0x2a261ca83de92f3 0xf941ef808b0779) (w 0x169c10384f4877b 0x1adc27a4a8b8b46 0x2a3625b84988d6f 0x1022547c25b0581)) (q (w 0x2a040788a91872a 0x73245dc7611176 0x6444bc4a938186 0x2a56175879492f3) (w 0x2a5e2a583430a91 0x21aa54cc3010f29 0x25e43ca486b8a32 0x2a6e23a89fc92f3))) (q (q (w 0x6e254ec57b0ac1 0xeb437b4a9f851e 0xc32550c799065e 0x5bc0c6879505d2) (w 0x154c04083a49547 0x13ec26d40818aaa 0xecc08a8932954b 0xece22c84150832)) (q (w 0x2a8c3ca82a10e51 0x22ba551c18d030e 0x3044f648af8a22 0x297a4a9c953019a) (w 0x13da4f6c09d017a 0x1294299853906c2 0x220e22c888289ef 0x1ae633386b91515)))))))) (q (q (q (q (q (q (q (w 0x136a040c6770101 0x11641ef467788f2 0x2a1a553c79d1517 0x49420c4a878ad2) (w 0xeac19485049553 0xb0a555c5191122 0x562556c2c504ae 0x194418046398c72)) (q (w 0x2ac608982c2955f 0x2dc4994ab383e2 0x23c1dd4ab58182 0x12643d04ab78832) (w 0x2aee166885e9573 0x1e8a55ec58b0b4d 0x13bc2994abf89d2 0x2b0619583bc89df))) (q (q (w 0x11aa561c24f04f5 0x4343a34ac5886a 0x110421e832e958f 0x136c1b38504887b) (w 0xa0c2b385928883 0x196c47982fd0b4e 0xddc235869f0d2e 0x18940f44505948e)) (q (w 0x12d42824a478c22 0x2b260b78a5a8a0b 0x12c22f5c5eb0dfd 0x10b421884b194d2) (w 0x14dc23581db067e 0x1bfc2f488c10a66 0x65c0b44a698b7a 0x11ac45b85a89597)))) (q (q (q (w 0x9fa566c43505a6 0x1262567c28104aa 0xa0c2ca4ad1896a 0x1e5256ac2fd15a7) (w 0x12ec1974ad7854e 0x2b6e25c849895b3 0xc4256ec2370f25 0x299c2c84adf854e)) (q (w 0x2ade55b841494cf 0x128c570c5810b21 0x2b96153859695c7 0x14cc39487950946) (w 0x29a4362817d0306 0x161c3cb879f10de 0xb3417e4a69890a 0xcfc0ed84b095cf))) (q (q (w 0x105a0edc5330a6e 0xb3417f41118222 0x160414c85928963 0x2bae17185b095d3) (w 0x14c42d44aed8b02 0x177c31181e68a63 0x1bec369855283cf 0x2bbe14c85948c47)) (q (w 0x2bc617082410581 0x2992579c5811451 0x2b8c2994af5866a 0x2a143ca4ae389ce) (w 0x7941d185e2950b 0x27d433487930562 0x1e5c3cf84230842 0x134427384d70efe))))) (q (q (q (q (w 0x2740678a5e8563 0xe8e17685b4819f 0x169a4fac57915dd 0xb34282494f929e) (w 0x16c4176874694bf 0x56257bc41f084e 0xa7c2ca4af9813e 0x287e14f8a1e95f7)) (q (w 0x2bf62bc82490ac5 0x2a1615182a51509 0x5a257fc6cd0ec1 0x1d1c3b0811708ba) (w 0x2c060b7818d0306 0x29262af8a490ac1 0x1d1a196c32d156d 0x12d43d04b038216))) (q (q (w 0x2c163d1850d0d92 0x61c3b08ac71591 0x147c24c4ac782fa 0x27a44a9816a960f) (w 0x5bc0be87611592 0xd3e020834e93d3 0xdc255cc50d1571 0x2c1455c4ac98a0e)) (q (w 0x159c2d34ab98a0e 0x2c260e98618960b 0x14cc1aa81fb0ad6 0x134c2d18535094e) (w 0x11bc27489cf091e 0x1e8c3d087a50dda 0xdac28d851f0a2a 0x1b1437586a90d66)))) (q (q (q (w 0x1e7c43786fb13de 0x128c3d3877f0f2e 0x2c362c185949617 0x26843d58ac91615) (w 0x2c2e2bf84bc9593 0x2c2a587c44514e5 0x6fc3c84b0b8656 0x145458583bc9623)) (q (w 0x2b241ff836b0a3e 0x1e8c23d8ab89593 0x25e657289789573 0xf543d586f51175) (w 0x1ca40b786ff0d1e 0x21bc34a846b13d2 0x29ca37acac906ee 0x22ee1ef83bd079a))) (q (q (w 0x1bd24bcc4a312f1 0x1bd650583ff1176 0xd4245dc7991571 0x16524c5c8f71316) (w 0x1eac2d18567150a 0x136c2518a6693d3 0x19da533cae30a66 0x299c3d28af309f2)) (q (w 0xd641aa846b13d2 0x1e5c3cf84c31316 0x27a601f87a7073a 0x128c25a8a6f0f49) (w 0xcc42464a678932 0x1fc2c885d90946 0x11bc2a985590ace 0x15ce2b9855294df)))))) (q (q (q (q (q (w 0xe24539c57f065d 0x76c3d283851452 0x299c3d585730996 0xdac1bb8a6f0f42) (w 0xd2c47b83230db2 0x1e644f487a308f6 0x161c3bf87970f3e 0x1b1434a83e907d6)) (q (w 0x1b4c354886f0dd6 0x101c204803f0df6 0x1e9c1ce86ff0d1e 0x27a653788f683b7) (w 0x147c3d187a10696 0x102401f81db0a36 0x1a3c35486d3080e 0x1bfc37d83eb07d2))) (q (q (w 0xe743bf87970f3e 0x60c52d41db8f4e 0x159c2ca82a70f2a 0x1d8252dc16f0aa6) (w 0x60c0c687931606 0xa9c3c88795046e 0x296c2b38595143e 0x2a6252dc5530ab2)) (q (w 0x2bd2542c283054e 0x1e9430b8a290cd6 0xcd42b94617890a 0xc8c33386d90d4a) (w 0x2a6615285948cd7 0x2b262d18ab98ace 0xfbc4c5872906b2 0x102401f83eb07d2)))) (q (q (q (w 0x1a5c34488f3080e 0xe743cb879f0d2a 0x282c0ed4ae38f56 0x17920edc6f50f36) (w 0xbf418082d5043e 0xe0c14182a70f2a 0x18542b386750b2a 0x1e5c3cf86b90cd2)) (q (w 0xd7456446b98efe 0x1bd6261846b0d72 0x2b5a4ffc9ff06d5 0x159c2f285950442) (w 0x14d42d186690402 0x1e9437684e906f2 0x1ca424c84a3096a 0x1e7c1f583e907de))) (q (q (w 0x299c375877f0f2e 0x1e8c437851f0d8a 0xc411c85e294cf 0x254c33785590f22) (w 0xf9419983950186 0x123c19c801b07be 0x1e6c3bf8797091a 0x2b1c39489790cdf)) (q (w 0xdb24a9c79b08d6 0x1b4c4a9897986ee 0x21bc37d86950d52 0x264c3d188bb08de) (w 0x2b7245dc7a70f3a 0x1e542aa87911602 0x165c5728567143e 0xf5c24684a30b22))))) (q (q (q (q (w 0x11ac563872914b6 0x1aa4369836d06ee 0x11bc43786fb0d2a 0x22ec4c987a30a1a) (w 0x76c3ce86e50f42 0x98416041db8f4e 0x2ad439448bb84b6 0x2a924a9c3fb07ca)) (q (w 0xc5494a1f8a36 0xfec4a983e50e52 0x296e2b485a692a7 0xf3c3b089f30b61) (w 0xf7c05e89ed079a 0x19bc3d583bd07ca 0x11bc3d284a5150e 0x1bfc305886f0dd6))) (q (q (w 0x143437d86d30d52 0x1e741ea87a70f42 0x1ea44df83fb0e52 0x19b41bc861493e7) (w 0x11ac28a83330f4a 0x123c337836b0036 0xe542a98589091a 0xfcc1fd8aa70e52)) (q (w 0x1e7c4f983ff07ee 0x21bc34a846f0f2e 0x143437d86d30d52 0xf543d387a90f42) (w 0x1c245408a1493e7 0x1e942a9838d072a 0x1ca433784a50b12 0x27cc1bb846b07f6)))) (q (q (q (w 0x21bc34a846f07aa 0x143437d86d30d52 0x25143d387a90f42 0x76c4c986e50f46) (w 0x19be195844883b7 0x27ce10e82210bc9 0x1d1a50ac0ad02b9 0x86429a4a81952a)) (q (w 0x15ba543c30b0946 0xdc2549c6670db6 0xf1c549438b8716 0x2a9e2d18379154b) (w 0xe2a552caa50b45 0xe1c550438b8a36 0xe1e28d838b06e2 0x1b6425482010c25))) (q (q (w 0xde42b785330a6e 0x129c2d18aa5078e 0x21bc37686c50dd6 0x216c4c987a309d2) (w 0x1e7c3d586e50f42 0x76c2a7877f0f2e 0xd0c1b6438b8f4a 0x15d42c886e5097a)) (q (w 0xe2e0ed87a90716 0x1aac247801b0665 0xf7c1ca84070996 0x14cc27586150cda) (w 0x1e8425287970f3e 0x1a3c43786c50f4a 0x216c37d86a90dfe 0x264c3d183ed12f2))))))) (q (q (q (q (q (q (w 0x161c4a283f707e6 0x251442a879d0dca 0x76e0ed838b0b0e 0x25921c5c38d06e1) (w 0xdae1b584bd870a 0xcbc1c484bb1479 0x15e42c844eb8a2a 0x1bb62bc8a288db3)) (q (w 0x76a42ac07f0bb1 0x2b443041db9152 0x8f611e82b892cb 0x18b24bcc199061d) (w 0x3fc4c54a3d843e 0x11aa56bc409156b 0xdbc1bb894515c6 0x1e6c3d3845b0f3a))) (q (q (w 0x2b7626181db08be 0x102447b8a6f0f41 0x1aa41bc834d14ce 0xfac1f4868f0da2) (w 0x27bc37d8713138a 0x1e8c23d86c90dfe 0x1e5c3cf879915ba 0xe7423187610efe)) (q (w 0x1e9c3d289450f36 0x117c22d879d0f56 0x117c4a28a2303b6 0x288e0ed84630ec2) (w 0x268211dc62f0475 0xd5435c462f896a 0x1c4c4e286510dd6 0x139c56446b990de)))) (q (q (q (w 0x299e34b88f309b6 0x3fc537c3551239 0x56c20380ab014e 0x2b26302868902ba) (w 0x149432886eb0de9 0x102407d85d68deb 0x1a242ebcac9080e 0x11e4533846b0dea)) (q (w 0x1ca435c879f0c5e 0x16fc1f583e907de 0x149426187970efe 0x1e9c22f879b073a) (w 0x1d8422d879d0f56 0x1ae651181db08c6 0x102237ac5bf15a1 0x1aa41a5834d13d2))) (q (q (w 0x1bec4e2868f0da2 0x1e8428686ff13de 0x11ec1f583e90dea 0x1e7c3cc86b90f46) (w 0xe743d5877f0f2e 0x1e6c22d879d0f4e 0x251451181db08be 0x288c11681db08be)) (q (w 0x8b60ed84630ec2 0x12341eb8ad7080d 0x199c29786a508e2 0x23cc3548379154a) (w 0x27bc37d8713121a 0xfa455587a110b6 0x1e5c3cf84c307d6 0x118c3b0845f0f36))))) (q (q (q (q (w 0x153c22d879d0f56 0x2a9a238c5870f4a 0xfac43787130dd6 0x11c43d186c909d2) (w 0x1e6c3cb879f0b0e 0x1eac231876108be 0x1e942a7845b0f3a 0x1b62238c45f128a)) (q (w 0x292a297c6f70976 0x262c3c982c106b2 0x3c407f81010aba 0xe54203840914ce) (w 0x1a5c297868911e6 0x130c3cb879f0d2a 0x1a242eb886e86b3 0x10241aa8ab48a5f))) (q (q (w 0x287c197455d880e 0x2a142ca85770ab6 0x152c10c852f0ca2 0x12ec37b83ab072a) (w 0xd6423583770db2 0xfac1f483ef0e52 0x1e5c3cf87990986 0x13aa1acc7ab0efe)) (q (w 0x1bb43d043ab870a 0x197a275c7a30a1a 0x168c13a84ed037e 0x26ec2b382330f22) (w 0x4043c9855f0aca 0xf6449f8a57006e 0x1bac3bf879f072a 0x13b637d85e710de)))) (q (q (q (w 0x1ab42f1833113ed 0x2a9433386690996 0x10241a5834d01f6 0x1e8423b84ed080e) (w 0x1bac34786a90dda 0x13ac43786ff0df6 0xd643d183eb07d2 0x1e5c3cf87990b0e)) (q (w 0x117c3cd85bf0efe 0x1e743d584630ec2 0x11c4292854f08b6 0x117c4a281db045a) (w 0x149c2d4422d83b6 0x1ca40b78a4e86b3 0x11c60c1879502fa 0x1e543a38a1b1289))) (q (q (w 0x5f40c181770e52 0x118c3b0845f045a 0x12e42c8422d83b6 0xd4c587832f0b02) (w 0x142c07a866b0e8e 0x2534437840910b6 0x1e5c3cf87990d12 0x130c2c387a50b36)) (q (w 0x27bc285866a88ef 0x1574346890d0da6 0x11dc34a846b06f2 0x1e7c26183eb07d2) (w 0x1e941ce859b0f2e 0x5c1ee44778b0e 0x19a451f85e302ae 0x10241bc834d01f6)))))) (q (q (q (q (q (w 0x1a04347846b080e 0xfac1f486950c16 0x1e8c364886f0dfe 0xe743bf87970f3e) (w 0x11dc4a244cb8f4a 0x19da23bc79b0996 0x1e9c4a6886f0c2e 0x29cc2ca44cb8986)) (q (w 0x86423c8a85143e 0x22bc2a584b50976 0x194434a846b06ee 0x13e429287990996) (w 0xe741f78729128a 0x1b6a265c79b0f4e 0x101c2b9834b0cce 0x1bfc4f7868f0da2))) (q (q (w 0x1bd43d0846f0a1a 0xfb44a283eb07d2 0x11dc26587a308f6 0x1e7c3cc87a7073a) (w 0x117c3cd85bf0f2e 0x116c3ce84630ec2 0xa5c13e44778b36 0x15d454c87288997)) (q (w 0x13ae3cd894507de 0x76c116847708be 0x5dc540847088ef 0x1d8411684770306) (w 0xd3a0edc1db08c6 0x1acc2f484d3094e 0x11bc4f785bd139e 0x13a436487970f3e)))) (q (q (q (w 0xdd2116c7a30f4a 0x12d4583434f88b6 0x13b622d837288ef 0x264a297c9530941) (w 0x10943ce855b88b6 0x841d9455d83b6 0x1e8428f83e50942 0x1e642ad847b045a)) (q (w 0x1d1c218842d083e 0x10943ce845b086a 0xece3d381db0f56 0x1e842328a691289) (w 0x1e8c364822d09d2 0x10b43d283b30ab6 0x76c212879d0862 0x13b21d9c7ab0f4e))) (q (q (w 0x14bc3d445d78a2a 0xeaa23bc51508ee 0x116c3cc85d70752 0x15a41fb80808753) (w 0x27bc36883a90f52 0x11dc3d0846f0a1a 0x107c3cb879f0f36 0x1e7422d8431085a)) (q (w 0x1e8c3d581db084a 0x295c01b88548753 0xf6c1988559127e 0x1b4435489f707ae) (w 0x11bc28689ef0df6 0x199c3568ad10f42 0xfb44a283eb11ee 0x1e8c23d83a907aa))))) (q (q (q (q (w 0xecc29285150aba 0x1dfc3cb879f0f32 0x1e9c0ed8431085a 0x6540b443a98f56) (w 0x1d8408684188757 0x10d43a3841f0752 0x1eac212879d08b6 0x107c44143a983b6)) (q (w 0x10943ce83a90767 0x1062297c1db0f56 0xedc088455d88b6 0x175e22d86e48223) (w 0x29a230bc45b06d9 0x1e9455586c9157e 0x4343b086ed0f56 0x1e7421a87470aba))) (q (q (w 0x76c20f87ab084a 0x178c01c823c8cbf 0x191405680a702b6 0x1bfc4f78a570c16) (w 0xe24550423d8c66 0x14343d189b7070a 0x1d84008823d10b6 0x45408687931266)) (q (w 0x1e842ae80f1022e 0x25141f586690cbe 0x14bc3cd811108ca 0x1d1c22d83a90a9e) (w 0x10d421684310f3a 0x1e5c3cf87ab084a 0x4460ed841f0efe 0xdd211ec45f0dc9)))) (q (q (q (w 0x22c1ef43a988be 0xf9a297c45f07ca 0x16521f3c08f010e 0x289401081cd04ee) (w 0x11dc1de83e5079e 0x147c1ef8ac10942 0x33c588427788be 0x100420183e10562)) (q (w 0x16442b38553072a 0x124c3d484a3067e 0x4440ed86ab091a 0x1a3c305846f08be) (w 0x27bc36886b30dfe 0x1e8428686fb0d52 0x12945448572819f 0x1b6c199801b091e))) (q (q (w 0xce447b86670cca 0x1e5c3cf87a5019e 0x108421181110b36 0x11bc3cd845f03b6) (w 0x1bec35489ef0da2 0xe8a067c7a10a1a 0xac2199c57f1402 0x1d84202815d00ae)) (q (w 0xf9404e80bd13da 0x1ea41fb83fb0e52 0xe24384832f0666 0x1e644df838d070a) (w 0x1e742138747083e 0x1e8c237850d08be 0x1a3c35986d1019e 0x143437f89ef0c16))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c23d82770f42 0x4443cc879b1432 0x33e0ed879d0f4e 0xcba13bc4ff12fd) (w 0x160457b42b18b0a 0x33c1ea894503b6 0x175c067c1110f3a 0xe8e28f8ada8667)) (q (w 0x2ada1dec34f019d 0x14021f0c9451616 0x154c2b385ad06ca 0xf845458617072a) (w 0x1e8c23789ef0da2 0xef4283851b0a2a 0x33c22d83330f42 0x4440ed841f0f4e))) (q (q (w 0x33c2bd8af6819f 0xcce3ce81db0222 0xccc06783b303b5 0x33e08880cf09d6) (w 0x1e72088c18115fd 0x1eac0ed8425069e 0x145411687a08667 0x1e9c199851b0a3e)) (q (w 0x1eac218842d084a 0x5bc088422d83b6 0x86456f87a88223 0x1b142998537094a) (w 0x13a40c1879510de 0x1b343d087a50ec2 0xccc283851f0a2a 0x44438483870f46)))) (q (q (q (w 0x116c5638729045a 0x109421a879d0e8e 0x33c234816f0f56 0x2a54238411183b6) (w 0xdd423187610306 0x76c3ce84270e8e 0x8b61a780cf0222 0xc34199c25f0b61)) (q (w 0x226c49942eb85d6 0x1d8456581070212 0x1e540c881830e52 0x2a8c3a3816f05d6) (w 0x64c117879485d7 0x16fc28a82eb0e12 0x33c0b78111045a 0xb02067c1db083e))) (q (q (w 0x243c1ee41119146 0x232c15b41db880e 0x8be2c08594845b 0x1662175c5810b61) (w 0x16ba1b2c2a30b02 0xc2a1c3c2e90b02 0xba41c385410546 0x15ec2d8436586ca)) (q (w 0xece2bd85ae870f 0x164a1dec5ed056d 0x17343d443e18546 0x100e2e880ce8803) (w 0x10163d585c7019d 0x10141b285d50f29 0x100406784030f4a 0xb6c18540cf819e))))) (q (q (q (q (w 0x100e13085928803 0x298a202c1e109a5 0x1174366447188ea 0x13ae48d830c88ef) (w 0x14e22aec0f70811 0x169a2b9c5e90946 0x118445c459994ee 0x84045800e8c2f)) (q (w 0x197e0f784e08c67 0x80c1af83c90c31 0xf26099813103b2 0xb12332c10711cd) (w 0x230c258466b83da 0x11d42724677884a 0x1ae60f082128d57 0x14244cb46c9856e))) (q (q (w 0x199608486648d9b 0x178a36cc8e90961 0x12c236dc0f901fa 0x122372c2cd1156) (w 0x7b4161404983de 0x1bd623c84e48ddb 0x158a37bc507069d 0x74410b471384ae)) (q (w 0x1e6612b85b08ec3 0x85a3d0c03b1239 0x23c20a485583ea 0x10942d1485b8832) (w 0x220e12482be8b47 0xb02451c2e7149d 0x43c0a448af84a6 0xb9c18648b985ca)))) (q (q (q (w 0x23a62ea86fe9187 0x9244a2c5790ac1 0x25fe0cf831092a7 0x265e161808d057d) (w 0x56a4ddc52106e9 0x85a4dfc0f508aa 0x62c3a249c58376 0xdd4291897c939f)) (q (w 0x8dc2aa497d8896 0x27b6225841493d3 0xf7e1ef863307c9 0x25ea319c8ab05fd) (w 0x25f24bdc5b9050e 0xa1c46e49f7946e 0x286646f830091bb 0xbf250dc089001d))) (q (q (w 0x16e4165828711be 0x23762dc88dc91bf 0x9fa511c5170425 0xa1c50c4a25838e) (w 0x7360e684a09497 0x237a3cec9f70f39 0x62417f48df830a 0x11343ce4a638596)) (q (w 0x299e16d82c28f3b 0x5aa534c3810e29 0x1e6a539c97d0896 0x5a2540c44f13ee) (w 0x3342258933023e 0x27dc4be8a731502 0x31c3cd4a738f3a 0x112c539811b02ca)))))) (q (q (q (q (q (w 0x113c3ce89f712fa 0x113e1ca85588237 0x16c42d783670891 0x25f40af83e494e7) (w 0x155a0afc44b0236 0x299c3c943e5846e 0x134c2d481e105a6 0x1b1436386b111e6)) (q (w 0x14cc25189a08d63 0xec43d3846f0d62 0x6b44c987a309d2 0x16ec2dc844b0256) (w 0x25f405e811b13ee 0x14da358c38100b6 0x17842f481b909e2 0x8e40df81bd0cae))) (q (q (w 0xa1c52588690f4e 0x236c42b83b111ba 0x1dfc49981990062 0x16e43cf87970e8e) (w 0xe04358816f0b76 0x31c04e811b13ee 0x1e8a358c97d019a 0x23cc4c882c503e2)) (q (w 0x8cc11b86530f26 0xa1c4bd87a71396 0x236c3a3892f0762 0x1c24499819f032e) (w 0x5bc4fb85b90d62 0x334063809d0236 0x2f44fb872912fa 0x112c0b6896312fa)))) (q (q (q (w 0x46e3ce897d02be 0x1ea21d8c9f70f55 0x46e1d8811b13ee 0x2f408d83fb0e51) (w 0x27dc4be844b02da 0x27dc3c8411b82be 0x112c0af88a50236 0x1b442ab411b92fa)) (q (w 0xfec57087a88763 0x27dc394843b0686 0x10641b6897d017a 0x2c08d844b02be) (w 0x31c06689330f3a 0x9ba063c97d13ee 0x31c0b640cd846e 0x31e0af897d0896))) (q (q (w 0x31c22589f714d9 0xc6c23e8960818f 0x170428a87a48237 0x31e22589f7018e) (w 0x2a020afc6d10ab1 0x32c50d40c7818e 0xeea065c27f04f6 0x11bc2aa43bb879a)) (q (w 0x145425d85468d63 0x1c260e484a08d8f 0x1c3e3b381810e1d 0x1d1e16689850cc1) (w 0x1dfe38f82270fd9 0x1e4e273841f14a9 0x226a3cec5230425 0x97c2b0479f88c6))))) (q (q (q (q (w 0x1e9628e89028f47 0x8523d4c5170421 0x47446b47ab8a2e 0x97415f411d8232) (w 0x21a61e683b890af 0x1d7242bc25510ad 0x85a3aec425084e 0x148c10a48a58a46)) (q (w 0x23764d6856091b7 0x240e41783fb0e6d 0xa02497c4270e95 0x10d44184963838a) (w 0x16ba3aec75d0ea6 0x11bc3dd497d8aea 0x264e16d830c930b 0x7b41b3c3670a01))) (q (q (w 0x215c4d6c5b10b5e 0x14743314a4b84be 0x299e0f684e48cc7 0x158a528c56714a1) (w 0x1dd2457c8af011e 0xd9c2d84a6d89d2 0x2a0612f83678b5e 0x292e16d8a4b0619)) (q (w 0x852542c41110d1 0xb6c1874a898392 0x2a5601082149517 0x9ec50d8aa18b7e) (w 0x10ec2244aa384fe 0xd8e1e98a8306c6 0x9ea08ac1150831 0x11c16043d38416)))) (q (q (q (w 0x10ee12d82610ce2 0x39a553c4a50a69 0xb7c1854aab8056 0x13e453d896e956b) (w 0x261e289898694f7 0xd8e2d783630b65 0x152625a85130a91 0x2ade2c082e30b5d)) (q (w 0x153255fc5150a99 0x13e42d74ac1897a 0x2b2612e8592958f 0x16d256bc38d0351) (w 0x49a564c5811592 0xafc1608047115e 0x2b761c8832e95b7 0x2212570c1c70429))) (q (q (w 0x16c2442c5c509d2 0x10943b74ae385da 0x13ec25b832e95eb 0x1304194847095ef) (w 0x15e4238c57b15ee 0x73412285611472 0x1dac00181ef1462 0x28c643584750a32)) (q (w 0x7cc04881c90d7d 0x15e44a9855f0ac2 0x1afc0e481f295ef 0x157c2b080910492) (w 0x2442be84708123 0x1464250876b15ee 0x2244518886b08ea 0x146423a84e50a32))))))) (q (q (q (q (q (q (w 0x7ce1b7836c8123 0xdb62e385cd10a5 0x6442ea82871499 0x11bc43d85bc88e3) (w 0x21ae1ce81da8afb 0x1d021a1c3430981 0x1cd243dc3ed07de 0x21ec410889187f6)) (q (w 0x28c612d827a90f7 0x1cfa57bc3ef0e75 0x11744834aff87de 0x2c0e29183a89603) (w 0x2b12583c51d0b81 0x68c38387450702 0x84a562c16f034e 0xda40284b0b83de))) (q (q (w 0x2be60b88af8961f 0x21ea588c2950615 0x7ac50d4b138b2e 0x19ca58ac2c10586) (w 0xb7418646738c52 0x64c3834b17854e 0x260c29b4b198306 0x2640774983883e)) (q (w 0x8cc2b382629637 0x4c415a85a70126 0xb4c2ff864511e6 0xb2c0c688d28127) (w 0x2cc05c88e691a7 0x11ee18f847a963b 0x1c3a517c513145d 0x68c451470f9632)))) (q (q (q (w 0x22461f688909147 0x2c7258bc1a3162d 0x17242584b1d8176 0x279622a89e48963) (w 0x1b32565c4631595 0xe2436346cd8b8a 0x296e2e18a5a8d8f 0x27724c8c5c51321)) (q (w 0x147c25049dd8172 0x258e0688962963f 0x29e2253c50b094d 0x115444f4a7988aa) (w 0x285622b8a14913f 0x46a474c45111d1 0x1474585411b836a 0x29fe18c8a7e9643))) (q (q (w 0x26da549c4831525 0xc5c4c549b788b6 0x1d8629187609317 0x19da4a7c5c9129d) (w 0x114c0ed4677889a 0x11fe23f84aa83b7 0x15f2255c5091109 0x115c51f457d8a1a)) (q (w 0x22162e88ac488af 0x141227bc50b09ed 0x1406b45058a26 0x174425340d581aa) (w 0x94e12988ae81af 0x2b32253c5c90dc9 0x175433b46e58b8e 0x22be2e48aba8cef))))) (q (q (q (q (w 0x21aa3a3c5c90e8d 0x674442445388a6 0x13de2e584f690d7 0x1412442c5d514bd) (w 0xb2c42f45058baa 0x17742fa8058947f 0x17d60e28ace8bbb 0x253a492c5211249)) (q (w 0x81c30c4a5f85ae 0x2aee291834e8c33 0x702562c377124d 0xca4281401b8036) (w 0x140e28b85c08383 0x852062c0c51379 0x95c13e4acd8376 0x145c0e3893a9647))) (q (q (w 0x7060e084be964b 0x170225fc51d09bd 0xddc4db445d88ba 0x11de0cc847689bf) (w 0xc324f5c19913d5 0x7ca593c2e9052a 0x7140074b2986ee 0x129442740cb8196)) (q (w 0x139c2704b2b9076 0x2cbe23d84a0965b 0x2cc640f85691045 0x25a2599c245165d) (w 0xb6c4844b358a2e 0x234646885a6966f 0x14a59cc53f03e5 0x21c160405386d2)))) (q (q (q (w 0x2cf6061827c9677 0x154a59fc24f0f45 0x11e42714b41873a 0x146c26e44e38a32) (w 0x21342b488489687 0x1d64215882c968b 0x2d26105830a968f 0x6c402081fb03cd)) (q (w 0x1936309864c83cf 0x2d2e0f6851d0425 0x7ca5a6c1c908f1 0x116c20e4b4f928e) (w 0x2d4628e86f4883b 0xc3a271c4e309c1 0x8413e4b53834a 0x19a2127c24f1586))) (q (q (w 0xa6413d4ac393e6 0x2a5435f4b558482 0x2d660e2821496af 0x9ea5adc4e50a01) (w 0x7044aa4b5d8482 0x2d7e0e3827a8383 0x2d862e186f914b5 0x29462048a510b4d)) (q (w 0x1bfc437868f0dd6 0x1de4048877496c7 0x2d9611b82708123 0x1ca25b3c2e30581) (w 0x16e450c47298a46 0xbfc4368a5a8b73 0x2da6121827a9433 0x164a5b5c0f30ea5)))))) (q (q (q (q (q (w 0x4045b54b6d8a82 0x2dbe288864a96d7 0x8425b8c2df0b5d 0x1cd25b9c1bb03c2) (w 0x17aa5bac0ad013e 0xfec39f4b778b9a 0x62c0c3870296f3 0x524021805096f7)) (q (w 0x7d41094043829a 0x4043a240518006 0x3d43a54b7d81ee 0x73c02881d096ff) (w 0x1cac05087b4839f 0xe3455f4b7596ea 0x2e0e2e285bc9703 0x2be25c2c0ad04e5))) (q (q (w 0x5ec17e4b8781e6 0xf40f44b89850e 0x3a5c5c2b3056a 0x246205bc0b70182) (w 0x3a060c9b30b02 0x84130843b1676 0x96c12f827b04fa 0x2e363458a789367)) (q (w 0x16c21f2c39d07c9 0x208c40a87510886 0x29361448a4c971f 0x27f25c8c227061d) (w 0x102a4fec31f063a 0x36c448422d845a 0x1ed45ba89e09727 0x199c1bd846a93c3)))) (q (q (q (w 0x169c37881b91182 0x1bc60c983f707e6 0x22fa5cac42d0ccd 0x2e660b48b978212) (w 0x14e429a83790c31 0xde427b846a8c33 0x13de1f983f70cd2 0x13ba5cdc2270f35)) (q (w 0x27cc36e44ef86f2 0x15c62c783f30ae2 0x21bc37585310bd5 0x11a623489908a63) (w 0x1bac32882cd0962 0x19a25cec6c50d9a 0x2a4a5cfc431085a 0x17ac4fc8379078e))) (q (q (w 0x1b1406b89f3173e 0xf1e274850b10de 0x20525d0c1ef1435 0x10c45ca4ba3884a) (w 0x72c05f827e972b 0x2e9e0dd84a0974b 0xb025d4c8eb05f9 0x6dc0d74bab848e)) (q (w 0x8dc06680191716 0x6de321863516ca 0x139230cc3f30c31 0x105440a4bad83de) (w 0x2ebe08788be882b 0x14d25d8c04f0289 0x27a25d9c58f0b3e 0x20624f4c81f1662))))) (q (q (q (q (w 0x21b417d4bb588ea 0x14dc2d0846a976f 0x287400d848e9773 0x2b34247401b894a) (w 0x177c30d81ae943b 0x21e450e41af8032 0x2eee35c84d2943b 0x11aa5dec6b509a5)) (q (w 0x14245064bbf884a 0x2f0621a8750941b 0x2f0e16382dd1322 0x2af21b5c3ad06d5) (w 0xe0a5e2c86f0dd6 0x2f144ac4383843e 0x25340404bc590de 0xfcc1fb84250862))) (q (q (w 0x20617e894f0ca2 0x2f1e4608ac508d5 0xd5419e820514d5 0x102423585a90786) (w 0x190c34788c10dd6 0x129c15b822d0c92 0xb342e484250202 0xe9a5e4c18308a2)) (q (w 0x27cc33d84090786 0x60c2128bc9094e 0xadc324868f08a2 0x20525e5c2cd0202) (w 0x1fcc5e48bcd869e 0x1fd446e81e1102e 0x3f42ec4bcf8fc6 0x88411a82b70bbe)))) (q (q (q (w 0x22bc3a385ed043a 0x11d440c850b0cc2 0x17243c388170fe6 0x15840c18451059a) (w 0x7845e787e30f6a 0x2f3e45f80111036 0x4045e8c45b1029 0x2f5632182b717a7)) (q (w 0x25625ebc4b50b25 0x1f8c0c188eb17aa 0xb342e485c10b2a 0x1f343fa88dd0fc6) (w 0x98412e81e10eda 0xadc0808bcc92b3 0x23ac17e86510c86 0x23aa5ecc7e30306))) (q (q (w 0x1f8c4568bdb8b2a 0x1ed440f823717bb 0x1f34130825d12b2 0x2f324acc1e10eda) (w 0x1fcc45682351796 0x14740f08787102e 0x2145e74bcb9036 0x1f8c5e5828304c6)) (q (w 0x206c2b1854f03de 0x540ae40858f6a 0xadc36d80a904e6 0x2e7c30286350c86) (w 0xbf44a783f70ca2 0x205c3f9882111d6 0xb342e487b50f0e 0x5763f1818308a2)))))))) (q (q (q (q (q (q (q (w 0x2142b38bcb8af2 0x184435b408583c2 0x81429484310d6f 0xbfc2b385a50b4e) (w 0xa1432886eb17ba 0x22b43a386430506 0x21440f82370566 0x1e1c40b84510306)) (q (w 0x1f8c16685c90f6a 0x2f62042c76d03c2 0x1f8c0f082cd0b92 0x207448b8954979f) (w 0x2ef45c14bd9890a 0x20725dec50909d2 0x11445e78bbd1452 0xef43304bcf83c2))) (q (q (w 0x11b45e7876c877b 0x127a5e7c4c30c9e 0x23745e74bdd8416 0x256404287f50ac2) (w 0x7845e548dd8f9a 0x23743e6876d0ace 0x11440c18a5c91bb 0x554262866094bb)) (q (w 0x2cc45b282fd0b4a 0x166c41088eb13d2 0x207c3f182cd0b92 0x27dc3a341558f6a) (w 0x126a4fbc1e10a1a 0x148448b8bd90416 0x31c3a34bcb9032 0x2f3e3e681e10a12)))) (q (q (q (w 0x130c2cd89f71795 0x19443758155179e 0x190c2f685e70da6 0x11ec11b82b30c8e) (w 0x21426188dd103e 0xb343da81e112b2 0x2163b687cd0fc6 0x55640a845b06d5)) (q (w 0x16a42b384250ac6 0x23cc27084e70b4a 0x1fd40c182fd0ca6 0x14741b5c2cd0b92) (w 0x142c52e48dd8eda 0x207427284751032 0xb342e488eb11ba 0x237628e876d0fc6))) (q (q (w 0x2064285836b1039 0x256627d84e086d7 0x16542cb857715b1 0x20741b5828312b2) (w 0xdae40c87f50a16 0x27de16685c914b9 0xdae3b6851d06d6 0xdae1b5828311fd)) (q (w 0x206a56cc9f70ed9 0x1f8c46e86ab06d6 0x1a9a1b5c81b0a3a 0x27a400c83350db6) (w 0x25344538b65056a 0x1e1c3f986350c86 0x207c11b82cd0b36 0xd842948a6a8d57))))) (q (q (q (q (w 0x169410283c5067e 0x1bac377858f14b6 0x2cc435586510dc2 0x205c3f9882111d6) (w 0x1f8c16685c90b36 0x6da355c7b5103e 0xf42f0861f0c4e 0x2d9415a8019014a)) (q (w 0x194431a864304de 0x17240c188ad05fa 0x1e1c3f98237059a 0x206c37a8485103e) (w 0x6de25a85968033 0x2054236844f0839 0xad4078810109ca 0x1692227c643129a))) (q (q (w 0x1bac17f852914ee 0x6dc40e844f0ca2 0xa0c16685c90306 0x1bd424286ab0032) (w 0x207c11b881b0fc6 0x27dc3f140198f6a 0x18945c5444f8eda 0x17b445781f90c22)) (q (w 0x31c33087470306 0xb342e48787102e 0x6422782850c3f 0x207c11b876d0fc6) (w 0x206c28e836b0f6a 0x16745ea89fe8033 0x141c16685c90992 0x5521b5c1830b76)))) (q (q (q (w 0x158c1b585a9084a 0xb342e487f50ace 0x556284881d0a0e 0x17242d284c902b9) (w 0x23040aa87e3059a 0xbf4329865911e6 0x1f8c16685c90306 0x3c41d6841682bb)) (q (w 0x132451782b7097a 0x16921b5c45b09ce 0x109440a836b02aa 0x17243fa8505083e) (w 0x20640c185bb059a 0x190c284881d0a1a 0x19640ae88f31182 0x172417e86510ca6))) (q (q (w 0x5563f18183059a 0xa0c475857917ad 0x143440e881902aa 0x251447541558a12) (w 0x130c3f1864f15b2 0x20520aec76d02aa 0x12f21b5c42509da 0x1fd4282836b1486)) (q (w 0x1b742b7436b8306 0x14c44f985a5085a 0x1bac1b5881d09d2 0x1e1c40b886f115e) (w 0x14842a782cd0b92 0x106a1b5c183018e 0x125c10b43ad81e2 0x23ac144836a882f)))))) (q (q (q (q (q (w 0x1ed40aa815d15b2 0x55600c876d0fc6 0x184c2b586790749 0x3e408085550ab2) (w 0x1d1c4f186d103c6 0x57616685c913de 0x11bc4fb8285018e 0x1e1c40b88190a1a)) (q (w 0x207c11b876d0fc6 0x15ac1d2441b8f6a 0x1b6c2aa85590cf6 0x29405484cd0202) (w 0x25345b282b3056a 0xbf432886350c86 0xe9611b82cd0b92 0x23ac28284251799))) (q (q (w 0x142440e8183074a 0xb343c387f30b76 0x14843da881f0fc6 0x19440a882fc874b) (w 0x54643789e31412 0x2a413a8015127d 0x7940f180f90236 0x278c0ae81830c7a)) (q (w 0x205c06386610e8e 0x8dc16685c90f0e 0xe94227828502bb 0x640aa881f0836) (w 0x1f343f187b5010a 0x10a41d340198eda 0x178c205840d0cf6 0x2940548039099e)))) (q (q (q (w 0x1a24430889f056e 0x21608086050c86 0x2054462810113c5 0xeac4d841558eda) (w 0x2f1c32441e381e2 0x205421281e3056a 0x28dc00c41e388c6 0x2cc08381628033)) (q (w 0x159451c83b883cb 0xe9e23189ba874b 0x9d21d5c2190425 0xec537441b8376) (w 0x227c23580a50152 0x192430588c110c2 0x84c0f082b7045a 0x142c40e8229084a))) (q (q (w 0x16dc3c388190a1a 0x10a608085bb0a0e 0xe542b388d10811 0x16ec2db85650ac2) (w 0xddc24b854c885b 0x1a54114846b042a 0x206c2848085103a 0x1fcc212842d08ea)) (q (w 0x141c2db854f0f0e 0x205421481010b76 0x1f34505845b0eda 0x2a92042c0190f6a) (w 0xfd41bd88f314d6 0x18e4303889107f2 0x1c5439a8b7513b6 0x109418781a50346))))) (q (q (q (q (w 0x1434285881d0452 0x16dc40b87f31032 0x274a214c1010b76 0x22244308b750f46) (w 0x15941ca84090d22 0x125c4aa45058202 0x207411482150a63 0x141423a881b0a12)) (q (w 0x16ec283859b084a 0x1db42a788150852 0xb443a88a0b08b6 0x1f3404282c705a6) (w 0x228c5ba40858032 0xf0c19e8a928a0b 0x10242d3846b06aa 0x171c2128b628ad7))) (q (q (w 0x2434528456f8202 0x1414430461391e6 0x1d442e3860d0a0b 0x2054462856f05a6) (w 0x2e540dc456f8eda 0x15ba254c4a90c1b 0x643e680851576 0x15be2f686c8810b)) (q (w 0xec1aa84c71239 0x11ac2d480a50152 0x1bac430889f13ae 0x190c305868f1182) (w 0x16ec2db82b50c92 0x262a312c4250202 0x133c1aa839b067a 0x275c204846b0082)))) (q (q (q (w 0x191448686950572 0x1d4428286070c0a 0x205c212862505a6 0x16dc3da82370f0e) (w 0x189e3e681010b76 0x189c33cc6f71029 0x156c40d4627903e 0x8a440e867b8a12)) (q (w 0x19a431481e88d57 0xf14218833f09e2 0x1b3429c85370566 0x3f42f485ed0bd6) (w 0x278c5c186610702 0x171440b87f3018e 0x8a4113881d0e2a 0x1db431382370432))) (q (q (w 0x10c63e6881f0f6a 0x2dd413a81bb041d 0x1d4415988a303c2 0x1984079863d0bda) (w 0x8dc06385c713c6 0x189c21887b5103e 0x2ee2218c7cd0eda 0x1bfc1c085e91182)) (q (w 0x1c542e280c71706 0x8641148227103a 0x31c2e38a0889e3 0x2dd4278830b0506) (w 0xb1c16987511146 0x8dc3b686270862 0x10c63e687b5103e 0x8540f081bb1215))))))) (q (q (q (q (q (q (w 0xb9c18744f18426 0x6404284308c4f 0x1d444518734810b 0x1bbe0bb817d0dbb) (w 0x1d4237bc16f1351 0x5cc36e47a39146 0x5ce113871502f2 0x5bc00c876d1352)) (q (w 0xe9c40c4019810a 0x15e451040858a16 0x22b601088548dbb 0x23462e28381177d) (w 0x31c1c084350bd5 0x28dc00c48dd8b8a 0x10d456285ea8033 0x66406387510b8e))) (q (q (w 0x1e1c31286789217 0xb3400c82330f6a 0x2e2233cc7cd0fc6 0x1cd45ba8287087e) (w 0x60c3f149458f6a 0x176233cc76d0cf2 0x15c49f49b18152 0x86c2ef85d90152)) (q (w 0x274e2e488af043e 0x8924edcb730565 0xdac3158819078e 0x3f430f861113a6) (w 0x23ac144828501f2 0x1d1c52e89e303f2 0x1e1c40b87f3115e 0x1f8c16685c90f6a)))) (q (q (q (w 0x6411984510a9e 0x60c3b686790f9a 0x187a07ec76d0fc6 0x207c227828502ba) (w 0x1ed43b6867901fa 0x1f343f180190466 0xcf44af40fd946e 0xcc1e580790026)) (q (w 0x56423585a706be 0x1bac099813102b6 0x190c300860b1182 0x3cc21a82b50c92) (w 0x1e62e3845105a6 0x189440a86ab09e1 0x1d444518b750f6a 0x205c3c386ef00f2))) (q (q (w 0x18820aec5070fe6 0xe045528667098e 0xfd4448848511e6 0x181c31c8355067a) (w 0x141421287010852 0x205c3f988150202 0x1cd437785c708a2 0x8963b688a316ea)) (q (w 0x1c541afc22716a5 0xb44505845b044a 0x1e43a8815d058e 0x1fcc40b87870dde) (w 0x5520aec54f0eda 0x171c0ae890708b6 0x1f3400c823301fa 0x89c0d2862682ab))))) (q (q (q (q (w 0x15c07c8960834b 0x24fc52b828b006e 0x109431c40f99412 0x8962e384510202) (w 0x1c540aa82d101f1 0x11443da815d034a 0x228c5ba87350b8e 0x8cc37780790ea2)) (q (w 0x205c3c387cd0032 0x10c43b680fd0fe6 0x3e63b680fd0dde 0x24220aac2550619) (w 0x20740aec25704aa 0x3e407e8019010a 0x3e448580fc810b 0x3f400c89ab010a))) (q (q (w 0x2140b789aa810b 0x1b2200cc01901fa 0x73a042c5070c86 0x208c27c82150692) (w 0x208a07cc5070032 0x293441040fd85da 0x15ec04c8263054a 0x208c3da80fd0432)) (q (w 0x6963f185d50032 0x208a0e7c01901f9 0x158a145c019070e 0x40432886891522) (w 0x110c14188150602 0x2642d88263083e 0x8642dd85b70af6 0x11d454e434985da)))) (q (q (q (w 0xd142a6436b9032 0x3e628380f9068e 0x2074280850b06d5 0x16bc541844701f2) (w 0xd24176857b0b62 0x6441187cd0fea 0x110c46281a481f3 0x208c176857b0b62)) (q (w 0x23ac52e41a58032 0x2b021a2c7e30ba6 0x74428b87f5096e 0x2a5c27c821500a2) (w 0x145c14584451506 0xd1e00c88230fea 0x2ddc1f983791585 0x25f41a4c821149a))) (q (q (w 0x1ed43c388170fe6 0xd221b5c7e30ba6 0x1fcc04c8263054a 0x174c3da8787102e) (w 0x231419b836b0b56 0xa2c20f84431506 0x6940e78347103a 0x6441187f501f2)) (q (w 0x6aa07cc76d0fc6 0x16c02c41a58456 0x4cc02e88d280b3 0xb2c17f86530bfe) (w 0x1742138bcc80bb 0x176c2f980590e2a 0xadc05280a90072 0x181432189d502b6)))))) (q (q (q (q (w 0x141c2dd82ff0ca2 0xb2c3c387f30b6e 0x28fa02cc21901e6 0x16410c80c70baa) (w 0x3e43a887e30f6a 0x23aa02cc7cd0eda 0x194417e828311fa 0x1f8c2db808500bb)) (q (w 0xd1e2b786608517 0x1f343a880f30596 0x1f8c2ea80c70a2e 0xb2c079828b0eda) (w 0x208c3b687e30ea2 0x8521a4c7cd0032 0x2a641a2436b892e 0x1f8c3e687510596))) (q (q (w 0x15ec4114345903a 0x3cc14583450032 0x1db43f187510596 0xd243e680191046) (w 0x158a02cc0f900b2 0xfec41040f9881e 0x110c07e85b10aea 0x19443028861102a)) (q (w 0xa1c41185d50602 0xbb41c3428b8432 0xa2e14587b4868b 0x16e415b852312cd) (w 0x1944302864315f2 0x1d4416580f305f2 0xa1c3b682190516 0xfd453f428b8f6a)))) (q (q (q (w 0x179c2048271046a 0x181c3048355121a 0x40443087010c72 0x110c5418815066e) (w 0x205c2bd85b1083e 0x73c2a787cd0fea 0x6441180c70baa 0x1f8c39a828716ea)) (q (w 0x6ec46d41cf8f6a 0x295c1568a08846b 0x1640e7876c8693 0x7840dd87a8839f) (w 0x174c15b8273103a 0x19142f386511712 0xa1c30386090c0a 0x2be411a88de878f))) (q (q (w 0x1d4416580f3078e 0x1cd45ba828b039e 0x643da87cd00b2 0x1d202cc76d0fc6) (w 0x12b45c441cf8056 0x1cd41438b750692 0x109c2ae42358f6a 0x142c5da881a8517)) (q (w 0x13342aa43498a12 0x16c453d85671036 0x205433d881d05da 0x21bc15a82b30202) (w 0xbfc3288643129a 0x8dc3f180c70baa 0x1db410c87b5103e 0x78f)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(12,7896044233145682206806),(13,7261830583424573318330537975660584),(33,66498447197151379519078544),(36,1058442130035409035),(40,8781704123664945242247),(41,130302598029450),(44,40379641283047197948538549767498285088),(46,560827382450228715811446524575740594716704),(60,2535548808413768843689140559274013),(64,11693407059938073237973644290207612500511570722848),(66,124828084917315369762775066),(72,1040418382992457758),(73,69289822828894851084498636427669774362),(91,968380582781444234),(96,16443244673),(98,101167351980179),(99,95),(101,58639691477383589835980938),(102,11437499272096421175334),(103,1425502),(106,963870386419859607),(107,1657386792527913033),(124,9003105605290091569330),(126,963874234643218518),(136,73449401725068866288173190),(138,999920078253432971),(141,3652653506969536118790),(142,7084391984856363483200),(168,21269879230367430294302808580429332511),(170,106115490013344),(174,132504104624303),(175,1878064273109434418),(185,64684652589828459817345055),(210,72844864978739064361697436),(215,30831297947168162319712279),(219,136905372786872),(220,1819509227992186914),(224,623996742093050396105141698736),(225,1468229558448218118),(230,8781690634856698331270),(231,7674750854956036858001),(237,27808651550416138681237526),(239,128452205509049651562856456),(241,19915346226593873391800119586113588284934031032352),(242,720663362091032723),(243,3689686618252960423976),(244,1342130966025822218),(249,208),(274,37782289530698984778358806),(278,232760536037143348928926007322),(279,16980582584),(282,291311949104470637214796601996037079695391),(285,1801471740409700370),(286,1892567),(287,1378164162030886930),(294,842274297670213779),(295,1094477526137757831),(296,1094475876803010707),(297,1099011912359174291),(315,139104395952333),(325,12765570287405265018909),(334,136905573802167),(344,1139545409590984898),(373,139104932823228),(385,8523265060698026549423),(401,14794739153262386675778),(406,8929224051753676882125),(409,139102986404025),(410,194620672491619),(417,136355549880529),(418,139104530170013),(419,4827649293458153484826746420682778),(420,8966140054593583571030),(423,1949915),(424,1486246156249423882),(428,940873120095311663271275798588),(431,869298093920854161),(433,9335115465721481019580),(434,139104932995265),(435,1139544862251368636),(437,8781699644807752057007),(438,16913465473),(439,1827024),(449,831929559311439607448511848489),(451,139104530170044),(453,132507124875409),(465,136904701657289),(466,8966135553199758000274),(467,15503581343),(468,1949911),(469,130853629149233),(470,120960977616923),(472,1878064824006098994),(473,139104530301116),(476,981902380739747986),(477,1089992620221554834),(478,38689684934735703973380122),(479,1089990970954113170),(483,23112693329947968233482294162825043083863433633824),(484,25942769225120824250132077078459047057749014978586),(489,6789226075725338370219),(495,999917327796723850),(496,136905574121665),(498,111829918476942290041921591),(499,14429675667),(512,106115422945456),(513,136904768463032),(514,13356212885382383886434),(522,8191345278306900197462),(523,8781699644807752048810),(525,1396207697397170198),(526,14698561690),(534,4929185136386924063723004409380890),(541,16443203723),(542,995415927595483293),(543,1445686270402904086),(544,9298240007917839073501),(553,34760011924705551143452694),(555,8296213655892576140887563882840074),(558,15973703839),(564,114852565058373786186252321),(568,4058707070318893465625),(569,102816149790859),(571,120409476554909),(572,16242229475),(573,16242262243),(575,299613227610234533880162254882),(590,1071983720075149417),(595,37781330205425513064038426),(596,20771479606423064932432514880444399650),(597,4612194984016132948048),(600,11806479192865622065184),(601,13282196226605859799080),(606,132505379938498),(607,1062978719843737770),(613,100617260572822),(623,15772377169),(625,133056746578090),(629,136902151176352),(630,15973703888),(631,111225898334040836929290317),(632,589312657892534728750939914262),(634,13429734148749316948012),(635,37272395568193396836784327515205064855266374729760),(641,16175055023),(647,1751961835148230758),(663,1761427),(664,623994626362167588364314083495),(676,1121528814205984944),(685,1925339),(686,104575551798932480008347677),(693,2329656651393637714486823581032965034058924739303737393178),(695,130875001416192439620165658),(696,4192714342501109059614731114031183063595491362),(697,128456965093315580556607536),(702,38689869460746878073749542),(710,911162559004888583533459087408),(716,114857140170671187523502140),(721,14020102025498824900699),(734,233105055924318),(747,1892571),(748,14351864145614343323654),(749,14499438098204019736582),(750,19948530483311984024567814),(751,1747451633954258978),(752,14942159955973048975366),(753,15089733908562725388294),(754,1842027226129039394),(755,3449143),(756,3481969),(757,4722861930511877144608),(758,3547451),(759,1860050425496748082),(762,100617059221639),(766,3318039),(767,3416349),(768,3514653),(769,3547421),(770,3383583),(773,3514655),(774,309515236398254127624132821026),(775,1769969632091111458),(777,69290938346567771454956415572857290778),(778,14499591248083033849922),(779,118208238706841),(780,33615965071018916245063065847079259733759040487458),(781,3186983),(785,38689906390267671071146066),(788,3350827),(790,34458075451054093767082002),(791,16712081639),(792,11326598117525976858630),(793,316932297315501115712523730970),(794,3383607),(796,316941063208379509286795165718),(798,3547447),(799,1409681661901471778),(801,3383611),(802,3416379),(805,9335137999664885547178),(806,1427696060410953762),(807,15705358563),(813,3547457),(814,3187043),(815,1071986469458272395),(816,237503102435422),(817,129205167055014),(818,6715331001493094449206),(819,14942313105852063088706),(820,15052993570294320398402),(821,1058448728716075162),(823,995415378108162204),(824,16443203754),(825,2711851),(827,37782289530702285125320736),(831,2810143),(832,3514711),(835,3318105),(836,3383643),(837,2842911),(839,3514715),(841,124804368777350),(845,3023201),(846,80273610948643),(848,80273610948675),(849,80273610948709),(852,3449191),(856,13651113095330943262770),(857,3416427),(858,3481963),(859,277331515939669825595971534882),(860,130853696299051),(862,129204361674891),(863,711649014735487006),(864,1035908187906162790),(865,1089951383434608754),(867,136905372827849),(869,1080944184179867760),(870,13577366650333239574576),(871,1445753894462185570),(872,3416435),(873,3449203),(876,2596457946921626782605488307961888),(877,123615100291544634567647238),(878,16712097985),(879,1116972981198831736),(881,3449209),(882,37782916783059432370339869),(883,1053922586415644778),(884,657604719695413264),(886,1058449279075868826),(888,95792390635012693473055892609716452448357478442483729),(890,1090001967479832746),(891,12953452577),(892,209465555927134),(893,230906032668766),(894,10551929453568162258970),(895,235304079179870),(896,27808651491856696322809878),(900,1071983720075223175),(903,105563720646689),(905,134156727763133),(908,1080990364070625361),(916,16040263704),(942,138553096110173),(944,1035927981598785670),(959,8929021365024385925136),(962,1292566082363998234),(969,1139516821147066461),(972,139104597278899),(974,11812593834),(975,87971601784967),(976,32039338462675541940101126),(977,963876433397727260),(978,129758144192687),(981,132502963740838),(1021,11585118278274758623261),(1066,8781704123664878059658),(1067,12550873258),(1068,15973728337),(1069,122060556427411),(1070,2629919),(1071,38689684934738452819607584),(1072,10551947470165694996502),(1073,708176663915671796788658446358),(1074,11843386222602074521656),(1075,316949224343213728106459562016),(1076,995415378779332754),(1077,871568124268244830591187140638),(1078,3121473),(1079,227057741971550),(1080,316949224343213723158590046230),(1081,96718788228419618752167965),(1082,2892091),(1083,1080950781651853342),(1084,3481959),(1085,16644751512),(1086,15200693644017212915768),(1087,130857723322563),(1088,100617260548153),(1089,133603280773290),(1090,41377110018849265374736329099866234912),(1091,116562259886225),(1092,3547423),(1093,828762948495417479),(1094,307042076882518952193550516258),(1095,1080983767806247005),(1096,14362542201),(1097,86441553801716306798895135),(1098,1058439931279917086),(1099,101167351095319),(1100,886420383052296136777274245190),(1101,999887088878035079),(1102,131956831281259),(1103,10551947470165694996494),(1104,1020099166546656289651610222624),(1105,12953297049),(1106,11745444006),(1107,11437526296992653131814),(1108,1974494),(1109,1445688469694529562),(1110,71939720181062680058085511),(1111,37782990570027480871469088),(1112,8781695141208057634991),(1113,1139547611231568050),(1114,1139543212849717474),(1115,3121505),(1116,76472675500278829288685715),(1117,16443203738),(1118,67101286662872519668318262),(1119,963850593868234838),(1120,3514721),(1121,106115221422237),(1123,873801142584434822),(1124,2892123),(1125,2842939),(1126,2580767),(1127,981864992377716826),(1128,106390084321064235808587793),(1130,1134987379708313724),(1131,864771402066083904),(1132,837749804301860922),(1134,4612194985660568018961),(1136,1414228693312036890),(1137,1292563883072208918),(1138,2547999),(1139,819735405792378934),(1140,235302870851615),(1141,9150548936445525671993),(1142,1040432131183337622),(1143,136350045757470),(1144,136353804632118),(1145,3416445),(1146,963876435813646394),(1147,14315123807345938333762),(1148,1004405532986228875),(1149,8191196629828960985235),(1150,139104933011640),(1151,16712097976),(1152,103366643826827),(1153,136354072821850),(1154,10671571094),(1155,1818799),(1156,1085473625686343855),(1158,3416411),(1159,2842967),(1160,9298280537558256320614),(1161,1135013220848730224),(1162,139104933011688),(1163,9187528005075795230806),(1164,16644571265),(1165,16711655608),(1166,32039338462675541940060166),(1167,131956831969391),(1168,1080992564033478686),(1169,127558852468911),(1170,127005875364010),(1171,13960077471),(1172,8486484121853924925523),(1173,1134992872366907451),(1174,8929061886975671803965),(1175,837755298839748666),(1176,130857387450534),(1177,95667310641286),(1178,8633787858466026315806),(1179,8929278060856559296542),(1180,1071959527463968907),(1181,9150670558927857172656),(1182,131957099716711),(1183,38689684934720308931379214),(1184,16644964481),(1185,103366643867818),(1186,4340886311299661248328859449180191),(1187,138554573168849),(1188,131955691233424),(1189,6494024117452704669832),(1190,3383667),(1191,37783211921949166198521888),(1192,103366643761203),(1193,136905506963643),(1194,9298244511517399384240),(1195,12550873242),(1196,1085498367852257450),(1197,1445688469694595098),(1198,235228254685759019721720832026),(1199,2028448957264014187361744988487686),(1201,968374537145409671),(1202,86441553801713007995387935),(1203,130853628108839),(1204,1071985916481241263),(1205,139102985822269),(1206,111225898279995991730290705),(1207,1139544862318485724),(1208,7084261359569871495198),(1209,1116999922856960055),(1210,13651108582383788974135),(1211,71939277414168915359293579),(1212,869298093987979421),(1213,235228254722648004269512531990),(1215,869295894964723857),(1216,11585073225236054728730),(1217,7464553188627929515769365560688688),(1218,8486321992267675230262),(1219,1085497268072218825),(1220,2028463815567242959403672777801746),(1221,32040223946946570214768650),(1222,130853629116465),(1223,1139544860908855483),(1224,14020088508102268911676),(1225,106115422945440),(1226,91819892490375),(1227,103366643761299),(1228,15503909072),(1229,7084252354570109820987),(1230,1071953480082743435),(1231,999919527893885067),(1232,2040040),(1233,16711614569),(1234,1071985915675852939),(1235,684627416971264024),(1236,12953452704),(1238,76473561182700542774075563),(1239,16040771670),(1240,963137299869344482792256454666),(1241,134703195054263),(1242,133605831188693),(1243,15772377296),(1244,10551929440923711389721),(1245,15503966383),(1246,101167351906451),(1247,10551947455322220896270),(1248,1071983720075288751),(1249,38689684934753298307235866),(1250,130853629149223),(1251,1292566082363932698),(1252,139104933019868),(1253,11806479192865420607517),(1254,986391685037965471),(1255,711654505246343185),(1256,9187564047074940551344),(1258,86441664356061815668711446),(1259,1558314196654440474),(1260,287236849347507371761057022026),(1261,777498282251527959942405701671),(1262,999886538719502471),(1263,1292563883072307222),(1264,291311949104438445937776634143054097539098),(1265,38689684934735703973445658),(1266,12765561280205473407007),(1267,999899733328912537),(1269,1139516820946149533),(1270,120960977616991),(1271,228707009413214),(1272,106114683740217),(1273,15089945614032249954338),(1274,16712097975),(1276,38690238436164598141534300),(1277,1139516820946133145),(1278,1990851),(1280,1121530463809020113),(1281,869297544366366874),(1282,38689684934735153613586458),(1283,106114684551321),(1284,38689684934733504681754646),(1285,1818735),(1286,38690238422652149052342320),(1287,999905230819868817),(1288,16175161566),(1289,15906627789),(1290,10551929453568162258958),(1291,86441553801710807428620317),(1292,2596457950851484368180362550312992),(1293,873796744135131270),(1294,1052320970972882408460822306914),(1295,132506923581645),(1296,16712106177),(1297,132502963740842),(1298,1040432681274695830),(1299,134156727894201),(1300,136905574195431),(1301,15772475614),(1302,869297544366383261),(1304,134702523932838),(1305,101167352135815),(1306,1949855),(1307,1433759),(1308,133605831123122),(1309,16175128798),(1310,2312442302471184551193173175713809),(1311,316945898985377404948469514269),(1312,123617277192009961460531234),(1314,999887088878067851),(1315,32040223766784440828968970),(1316,9003105606939157643476),(1317,9335133471323024908448),(1318,316949224121807763225604128800),(1319,106115489857689),(1321,100615380738099),(1322,1139540462862344379),(1323,38689684934720308931411990),(1324,15975456864322930016288),(1325,14020088512500852293692),(1326,4722861914566810861599),(1327,37783211921949165929889821),(1328,1139544860908806301),(1329,96718788228419618215272465),(1330,1666466560019808338),(1331,1071985919098577071),(1332,963849492678492241),(1333,2271899778577775247328590166507564),(1334,8633787863964255625246),(1336,139104597278905),(1337,9335151499467107565724),(1338,252561531298705554139634548742),(1340,12765709898993713274909),(1341,139104396075228),(1342,1085498367919390825),(1344,1139542662825083065),(1345,1139532215182966941),(1346,995413179554291858),(1347,7464503672539729304130971700674668),(1348,1071983716719779975),(1349,106115422879904),(1350,1085498367583994057),(1351,134702792401050),(1354,1071953480082710663),(1355,1085498367919333552),(1356,16712106137),(1357,133606435250386),(1358,139104530219186),(1359,122105972343539085047332898),(1360,1004399485672153223),(1361,552179897212756986745675104394),(1362,517250467903357363642553964616032482558018),(1363,911162559004888583535338512432),(1364,999920078253678731),(1365,7416311777694326096017),(1366,12550750362),(1367,15200693613226860347424),(1368,846779545692643467),(1369,1058449279075721355),(1370,1139516821147680944),(1371,139104932954299),(1372,16711360629),(1373,1794223),(1374,114852675792889121291599929),(1375,132506722107568),(1378,11745353809),(1379,1139544862318485692),(1380,1139547610761986268),(1381,87421711761553),(1382,130853696299047),(1383,12282282134),(1384,1121528814340202722),(1385,16712106041),(1386,96723253146667723518345248),(1387,8892271984371414827160),(1389,604188189458434358556730048668),(1390,8892285521561663324305),(1391,1121502421899804825),(1392,1071983717189550255),(1393,139104597278877),(1394,136904768495769),(1395,96718788498638895130804256),(1396,139104932921527),(1397,139104597278907),(1398,139104932823227),(1399,16712106167),(1400,102816619405466),(1401,139104932995303),(1402,981871588574732318),(1403,128653061865559),(1404,86441664338046867269173273),(1405,136905573720217),(1406,136905506832571),(1407,133051108442199),(1408,14698274975),(1409,1761455),(1410,14020628948305098539068),(1411,15772401839),(1412,2028448957264014187369993070764066),(1413,1071985915743035531),(1414,16711852216),(1415,130301792723082),(1416,106115490046128),(1417,127557711626392),(1418,58639839069350577686372486),(1419,1121502422637977753),(1420,86871082803233),(1421,828750302903738504),(1422,716156463526002742),(1423,15503999142),(1424,129204428857483),(1425,103916198355094),(1426,74962293209700666021634215),(1427,139101174423712),(1428,81),(1429,9150675058121249792105),(1430,130857655681133),(1431,1090001967412732070),(1432,9298249001915302977622),(1433,8781704148404426662054),(1434,1085496715363352751),(1435,1085473625619234991),(1436,16175177961),(1437,846779546229465235),(1438,968375087236792473),(1439,1094498966815842487),(1440,13651113095330339184727),(1441,129758144512170),(1442,9298249016208954138736),(1443,8929206002164486258781),(1444,7121289990348647784615),(1445,129205167063215),(1446,1089995916138832007),(1447,16913400045),(1448,1090000317876396202),(1450,136901748514982),(1451,589312657892976132098064728094),(1452,1071957328440713351),(1453,8855509142399195119786),(1454,102816686727334),(1455,1040432681274720431),(1456,37783396492997436017180732),(1458,11437499272096421175318),(1459,139100771729562),(1460,101167352037523),(1461,981870484633411611),(1462,9187577559523492561073),(1463,1139543212648317098),(1464,1139544861982597307),(1466,963870386016215063),(1467,4464607513479943421984),(1468,133051108499570),(1469,83572547657757),(1470,711654509138894875),(1471,6862891406993494630427),(1472,132506721845393),(1473,1909594969066029150),(1474,11437373169657520111647),(1475,86441664356074460052430873),(1476,96718788228420168440864793),(1478,10588994098295986184221),(1479,73752371049700833052246044),(1480,869298093920878737),(1481,14362288153),(1482,14942425704639981224002),(1483,64683398121148463931506774),(1484,549710060877732486965328134230),(1485,963876435008823382),(1486,124523971615290818510151728),(1487,15053106169082238533698),(1488,71031550045300615363616902),(1489,981902374900310102),(1490,1040432681274515591),(1491,130857387704359),(1492,53174150398874712499093032052686553120),(1493,103366643630227),(1494,1071985919098478731),(1495,64684431138816591129526358),(1496,56825417187140972093513867),(1497,511845826933355506030479646992453834571824),(1499,14056995480657136648240),(1501,896340526022924493823801122914),(1502,4612194984015730294826),(1504,963856090553622614),(1505,7707845546062093411765189583134806),(1506,2596457950851299909761668452155424),(1508,20771459326488434332805146145638924319),(1512,122609908531286),(1513,8228211674477676978203),(1515,1121530463808970936),(1517,73752371067748223084576825),(1518,8781695141204769235115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2241822,get4 s2241822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2241822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2e16385b11045 0x6ba214c61b0bbd 0x229c5b2848903ae 0x205c41088eb0b1e) (w 0x1ed440f82370f0e 0x159c2c087e30592 0x18d437183cb035f 0x175441186510caa)) (q (w 0xbac47541d78fc6 0x86441181d70602 0x75e3f185d5058e 0x29405480390bb1) (w 0x404430889f140a 0xf2e2c08b8e85d7 0xc0414285df05d6 0x2934305865b1042))) (q (q (w 0x17540eb88e90cc2 0x1e1c40b87f3018e 0x1ed440f82371046 0xb2416382190256) (w 0x208c1e3876d0fc6 0xbb41e588ea83af 0x78410881bb019a 0x190c04282b30202)) (q (w 0x207c11b88230c6a 0x216283812b0f6a 0x2b8a175c50d1031 0xbf447583c78b02) (w 0x208c3e680850ca2 0x2162db87e30032 0x334141809904c5 0x141c3e682150376)))) (q (q (q (w 0x195431a86e3035e 0x207c00c88230ca2 0xb1c2db87cd0f6a 0x12dc1c4854c819b) (w 0x1614286832f1032 0x1fd427f84f91036 0xcd42f741af8a0e 0x27cc2c786a70dc2)) (q (w 0x208447583010a56 0x16dc3f18787102e 0x20742c0850b0a12 0x8dc00c8823035e) (w 0x159c3e687b5103e 0x208c06685b10b66 0x33604282c70032 0x1f8c0a8858111d5))) (q (q (w 0x1ed440f82370eda 0x173c2c0882082a3 0x31c5718151035f 0x1f3400c88230fc6) (w 0x40435c8a0482a3 0x170429088188797 0xf2c20a443188de 0x1056218881b0a3a)) (q (w 0x10542df83cb17a1 0x1b442aa8557072a 0x8dc2d8856713de 0x6bc16387b5103e) (w 0x1f8c00c88230b62 0x3340a882c70f9a 0x643e680c703ae 0x208a066c0590eda))))) (q (q (q (q (w 0xa0c4758019045e 0x190c32885b705fa 0x1ed440f8237056a 0x1f8c3a882cb01e6) (w 0x31c4f741af8f9a 0x3cc15a86450797 0x1ed440f82370eda 0x175420ac7e30596)) (q (w 0x1f8c0668751035e 0x3363e680590eda 0x3cc3a8834503ad 0xbfc3288643056a) (w 0x1db43f188230432 0x276c45341d78b6e 0xbf432886350c86 0x1ed43e6882111d6))) (q (q (w 0x141c2db82330fc6 0x10c42ba8ae28863 0x21600c8823010a 0x3cc15a864300b9) (w 0x75c0428751035e 0x6441187cd0b6e 0x334119876d0fc6 0x208c07e838680bb)) (q (w 0x3f607982b4810b 0x1740a880190109 0x23ac4ae89e2810b 0x1e620a8c0f30fc6) (w 0x1d4420a81510aea 0x8cc3b68823010a 0x1f3400c80cd00ba 0x16c202ec7e30baa)))) (q (q (q (w 0x174163808584b6 0x17600c8823019a 0x8cc11b8059103d 0x2512066c7b50f9a) (w 0x10fc17c41518b6e 0xa1c3b68b750432 0x8d20d7c7b50e6a 0x1cd43da8b7512f6)) (q (w 0x145c278415182a2 0x6bc0a885d3103a 0x5463da876d16ea 0xb1c411808500b1) (w 0x33402e87e302a2 0x278202cc7cd0032 0x218440a85bb075a 0x155c1ca863b0c16))) (q (q (w 0x2d9431b86d10ace 0x2163e687b516ea 0x1db443089ed1029 0x6bc2ea8a08835f) (w 0x159c2ab8395010a 0x18dc30586d10b62 0x16440f8b650c76 0x2dd41438151058e)) (q (w 0x1ed43e6805d0e6a 0x1db43f180191046 0xd544af4059819a 0x2a401d805d8786) (w 0x2794204846b014a 0x1a3c4608861113e 0x175415a86490c16 0x2a0c40a83370202)))))) (q (q (q (q (q (w 0x205c3f980c70886 0x107c3b687f50f0e 0x546079895a810b 0x17620d7c5d505fd) (w 0x56c05280a90066 0x80c2ef80f313aa 0x1924300860b0266 0xbfc17e8285056a)) (q (w 0x1ed43c388170fe6 0x1754079841f0fc6 0x1ed4042875102a2 0xce063876d0fc6) (w 0x294054803900b9 0xae44f2840908d6 0x1a24460815902b6 0x194432c86050c86))) (q (q (w 0x232c4f2405d8202 0x176401c803b0572 0x5640ad80a50152 0xe6c1fe40398202) (w 0xe4303890d0812 0x6e434388fd103e 0x23ac14482850bbe 0x1e1c40b87f30506)) (q (w 0x40419b80db0f6a 0xe440e740858fc6 0x88438a881d0342 0x1fcc01c85df043e) (w 0xe610c8787102e 0x6e44f986750705 0xd5433386690c2a 0x2794204846b0786)))) (q (q (q (w 0x181c302890d0d2a 0x17404283010072 0x205419b81010baa 0xb2c3a884431506) (w 0x205c3f980330592 0x1f8c3da87f50f0e 0xce063841f0eda 0x9b416483c31611)) (q (w 0x2e2418083550812 0x17431c890d0bce 0x1c042ea86070c12 0x205419b810110c2) (w 0x205c3f984431506 0xa1c20f87f50f0e 0x3cc3c28b868073 0x2dd401c87510596))) (q (q (w 0x16406380330e6a 0x208c3da87cd019a 0x60c3b687e30032 0x2e62019c7e30eda) (w 0xe60ca81e51136 0x21ba019ca370065 0x190c4c040598a1a 0x228c43d405d8ca2)) (q (w 0xc340ce887a810b 0x33617485b104be 0x208c17483330615 0x152a0a8c0330032) (w 0x46a0e7ca9706c6 0x154167811b895e 0x56c4c085550a76 0x22242f6894d0bd2))))) (q (q (q (q (w 0x1a5434c80a50152 0x109c23586390d3e 0x1d44079845b102a 0x3341c0876d010a) (w 0x89c38a82190896 0x2084114881d0b96 0x5bc2d984e70ace 0x207c11b825f061a)) (q (w 0x1ed417485b10af6 0x208c019890702a2 0x1db2066c7cd0032 0x254097415188c6) (w 0x142448e8321009a 0x20542fc89e516ee 0x2a402a845b0bb2 0x3cc4ea815b014a))) (q (q (w 0x1d4444486030d12 0x36c451869f0d2a 0x1fcc0b9887b08d6 0x107c22587b50f0e) (w 0x20741c088210b96 0x54411387150452 0x2a6150830a80ab 0x33402a887b05d2)) (q (w 0x644118033120e 0x160451040558f9a 0x208c0198055019b 0xa8c18640198032) (w 0x1562ad8ba28067 0x28a2097c9170b2d 0x152427385a50ace 0x5ce40c85c9103a)))) (q (q (q (w 0x2b2c4ee8107172d 0x64c3a887350e2a 0x75e231818d0322 0x8d6330865b15a9) (w 0x123c249833b0965 0x29605289b084db 0x152a00cc0190f35 0xbe627c82cf8a22)) (q (w 0x184a190cb750ed9 0x2f44199c4250202 0x2f4c15a43378f9a 0x190c32983370466) (w 0x196c3308a0b0ca2 0x1754166818305fa 0x249219bc7cd018e 0x784253438383c2))) (q (q (w 0x282c5e243878432 0x1cd401c8751031a 0x31c40a842507f6 0x2c043e682cd0baa) (w 0x1cd40b789e68723 0x1db41c88820875b 0xcdc3b68463066e 0xcd219bc8230f36)) (q (w 0x163c35284c5090e 0x23cc3718b950b4a 0x204329865507ee 0x60c52e82fd129e) (w 0xeb44a740818baa 0x643e682cd07f6 0xe4401c8bc08723 0x207c040876d08c6))))))) (q (q (q (q (q (q (w 0x1fcc40b87cd059a 0x208c19b8b3110f6 0xe1c10a40819042 0xcca19bc1c7124a) (w 0x86417f8653048a 0x1fcc5e481e10426 0xb342ea80c7102e 0xe1e00c81830f9a)) (q (w 0x289449280bf1741 0xd24285842d1032 0xb343fa84c3070e 0x1f3408084250032) (w 0x143419b8818870f 0x205408083871036 0x643b681830f9a 0x2f4219bc45b0b7e))) (q (q (w 0x241c19b8bc5084a 0x1f3416685d5018e 0x208414887350506 0x208c3cd876d0306) (w 0x5bc0f143378102 0x118c0b6816b023e 0x175406387f50196 0x9f411987cd059a)) (q (w 0x22f2065c0190176 0x20543a8810d032a 0x1e6a08fc425086a 0x6419b82510196) (w 0xa4439a82831046 0x15ba065c8210102 0x296c50c86f30432 0xb342ea84250202)))) (q (q (q (w 0xfdc5cf416d8306 0x1bac2d282050bca 0x17545b0886f115e 0x5b45e841e3859a) (w 0x208440f87cd1416 0x60c0f1879b0a0e 0x31c3c388170fe6 0x5b640f88210f9a)) (q (w 0x286438a821b0de1 0x75c0b5811f0336 0x1e1c40b87f308c6 0xb342ea80c704ca) (w 0x1db400c80bb0f9a 0x32c40f8b3102da 0x204148828f0e6a 0xcca040c8231042))) (q (q (w 0x190c065c10111c2 0x279208fc6510ca6 0x1a4434f86f30ad6 0x47c25882190ade) (w 0x116c40a84250202 0x31c3f98523120e 0x1f3441182cd0baa 0x60c2a780810b0e)) (q (w 0x185434283fc823f 0x47e08f876c82db 0x1e6a0f1c38f15b9 0x118c508411f823e) (w 0xacc03f862c8437 0x28d408f4251856e 0x247208fc79b0a46 0xd74020805700f6))))) (q (q (q (q (w 0x21844f285a9056a 0x40433b8bc9113e 0x23cc2ad8815084a 0x194c30286430d12) (w 0x8ac17f87150ca2 0x1e1c40b87f30432 0x1f3441182cd0baa 0x2052199c4c30a4a)) (q (w 0x2cb42d443378ab6 0x2f242b781e10de6 0x156c40a84250202 0xb342ea88170fe6) (w 0x2c1411a435d8986 0xccc1ae42358baa 0x14943cd87cd1046 0x194402c812e8667))) (q (q (w 0x31c10c82ff0532 0x1f3441182cd0baa 0xd7629280190102 0x194c479805902e5) (w 0xb342ea80c70ca2 0xcec5ca86ac80b3 0x14342be848f04da 0x1aa411a8acd08de)) (q (w 0x143443786fb0dd6 0x12c414181d9025e 0x206c1ae805905fa 0x31c40b87f30666) (w 0x1f3441182cd0baa 0x47c40f80810b0e 0x1db202cc5250f36 0x1663cd8059146e)))) (q (q (q (w 0x4be00c82990101 0x5ce40a809d10c1 0x142c40c855b144a 0x21bc11ac0190f9a) (w 0xbfc32883338c0a 0x208c16685d5018e 0x1542d4433b8f9a 0x40419b40558a52)) (q (w 0xb342ea80c7068e 0x1bac02a82190f36 0x31c097833b0666 0x1f3441182cd0baa) (w 0x15602c881d0f36 0x19da199c2990031 0x117440a87cd158a 0x142c37c433b9046))) (q (q (w 0x71c2b388190b4e 0xcec10c82150b2a 0x117440a8425025e 0x175406380550eda) (w 0x2043e68823059a 0x16440e879b0032 0x31c4378b9c80ab 0x206c28487cd0baa)) (q (w 0x16440e882300aa 0x20642378bbc8103 0x85410981c703c2 0x15440d80810432) (w 0x643cd8059103a 0x47c40f8823018e 0x1db202ac9af0fc6 0x15402cc18303ae)))))) (q (q (q (q (q (w 0xa5c39a40558fc6 0x20641080191726 0x190c43088970569 0x40417f86510c0a) (w 0x13e416383b2823f 0x2c945908aa2825f 0x15ec07c881483af 0x1f34097811f048a)) (q (w 0x3e653d80191422 0x643e6811f066d 0x82c325411f8baa 0x96c5af827b08f2) (w 0x3e408f82c70b5e 0x284427c81d70432 0x3e600c85d50fea 0x20640e38b3304f5))) (q (q (w 0x20407c881b0a1a 0x16ba07cc76d0032 0xc02097c25f04ba 0xb243288667153e) (w 0x21bc1bd837f07e6 0x29ec20f8b77023e 0x75c10c822b0e2a 0x205c3f98a1109f2)) (q (w 0x31c3e687f50f0e 0x47e41080190baa 0x91454e8b5f0c9d 0x110c0b9827c83af) (w 0x1f342d785b304b6 0x15c05841738032 0x156452b815b00fa 0x11bc26982ab055e)))) (q (q (q (w 0x139c2a088b11032 0x1984444801904ca 0x1f344f786d10d66 0x1562058c22b0e2a) (w 0x2c40b942ab88de 0xb2414781b90bfa 0x217c1808751058e 0x1e1c40b8219147e)) (q (w 0x1984444886f0ca2 0x139c5dd40b18f9a 0x11bc4f786b31276 0x36c0588ae11032) (w 0x75c40f847b10f6 0x31c040811f1036 0x1db441080190baa 0x1f8c51b881d01f2))) (q (q (w 0xccc11740b180aa 0x2c602a80b101f3 0x194437085710601 0x179427b411f8baa) (w 0x22fa0b9c221043a 0x10a400d42af816a 0xc042378221043a 0x1bec328811f0d52)) (q (w 0x205c40c84a510de 0x175400c82650f0e 0xae208fc5091042 0x40430386450706) (w 0x1db440a8233046a 0x2064231855b16be 0x8d600c87cd0a16 0x2a9c1bc828f1119))))) (q (q (q (q (w 0x1b1445082c90602 0x1754437885f0ca2 0x130c3e68787102e 0x1b1434a81728667) (w 0x205c3f985d510de 0x206441084c30f0e 0x5ce41088190666 0x205423188610ed9)) (q (w 0x1984450888909be 0x8642ea80c710de 0x5cc5128ae1013a 0x31c3e685c1046a) (w 0x166c41080190f36 0x22841be861882e7 0x1fcc10c823590be 0x21bc3628787102e))) (q (q (w 0x8d2199c5d50a12 0x175443786c5094a 0x11bc35c8250846b 0xbc4307861d0036) (w 0x9943c38817043a 0x17b414780190f36 0x142437d86a90cc2 0x8d42ea87cd018e)) (q (w 0x47c252828f0666 0x1e1c40b87f31032 0x1424410859b018e 0x27040eb847a8037) (w 0x5cc40d801b0032 0x2c402a87e30102 0x6e02a80f90f36 0x135a02ac1bb0921)))) (q (q (q (w 0x20623789ef0d66 0x26bc3f180590035 0x95c12e827a8037 0x2c614b8b1a80b3) (w 0x3e644e893d106d 0x20ba08fc631047d 0x52a0b9c853084a 0x7ac55841d7961e)) (q (w 0xc5418c83dc846b 0x6ec10a80ce847f 0x1fc08f42518432 0x116c38b407f8366) (w 0x87e10f8300823f 0xcce05689df0df9 0x169a16cc64d05b1 0x14244154337884a))) (q (q (w 0xd1e1ce884e8677 0xf545ba80a30e4d 0xdfe2c08a9886bb 0xe0e34783d90811) (w 0x7c62df81f109c1 0xe0e37f838314ad 0xe1e39184250e2d 0x2a3a1c7caf50ef9)) (q (w 0x10bc334439185c2 0x90426543ad8866 0xe0e080838287ab 0x1eda1fec10114ad) (w 0x126220ac815015a 0xe442ca4429863e 0x24341aa840a885b 0x10be21189ef0bd6)))))))) (q (q (q (q (q (q (q (w 0xa405f81cb0045 0x72e0898bae8047 0x49a218c37700dd 0x4a2219c003000a) (w 0x1eb221fc003000a 0x107c53d44478202 0xa5c1228b3c889f 0x121e04c80e888bb)) (q (w 0x122622d84630edd 0x1afa247c0b9117d 0xa9447f4491816a 0x12ce12482c0895b) (w 0x1316005800d0d81 0x133611b839d0ab1 0x137e42384251051 0x138608181050bc1))) (q (q (w 0x257a278c63f0525 0x5dc3a643998732 0x3fc1a6840c89ef 0x141e08988d68a0b) (w 0x14ae0bb81810e09 0x15822abc2e906cd 0x21322b5c25704c2 0x293a2b7c5d10b8e)) (q (w 0x273c383457585b6 0x5dc4ea452b8a56 0x28cc05a800e8b73 0x1bac4c845bb84fa) (w 0x17862bd83668ba7 0x17be0c1817d0e5d 0x17ce0c181910e4d 0x17e60be81770e49)))) (q (q (q (w 0x17e439381870e89 0x17f614c822e8bf3 0x183e39a818f0e29 0x2dec392818f0e09) (w 0x184e22f87cc8c23 0x18563a183fb10a5 0x116643d84591205 0x18663a183ef1045)) (q (w 0x186e0c0818f0e4d 0x186c383817d0e05 0x208459885a68c37 0x117c3f145a79046) (w 0x1f7408088308c3b 0x214c03c875a8c3f 0x1f6c406878f106a 0xdf41fa86688c43))) (q (q (w 0x2d44de43f586f2 0x1d6c0bb86208c4b 0x1c742748aa68c4f 0x1ac2315c7230e36) (w 0x18c64248841168a 0x1d4a31dc3810d99 0x27e231fc9d510c2 0xeec4cf464b89d2)) (q (w 0x1c6436643bb9552 0x1cf41f7881c8c9b 0x19de57b881a8ceb 0x19e639683ef0f99) (w 0x19ee39283ef0ea1 0xd72225c44b019d 0x1484458435d84ca 0x1a1e28d89588d0b))))) (q (q (q (q (w 0x792145c44d0515 0x16fc5ac41e5832a 0x16e622885b88d4f 0x291222ac4550a09) (w 0x22459d4505832e 0x13be2e284ee8d57 0x2a9a356c52115c1 0x113446846b18b96)) (q (w 0x1b262408a6a8d73 0x18e2240c4810d6d 0x175452e445188a2 0x1e60bb80788c73) (w 0x202315c93d0c55 0x113406540818a1a 0x11360ce86168197 0xcda30bc50b0d61))) (q (q (w 0x173c52643378b8e 0x1ade2e28a0c8d63 0x32a377c5131109 0x18c441c40cb8b8e) (w 0x12f453e46319096 0x16c413b82b08de3 0xac611f87f284ef 0xf4e12083d3057d)) (q (w 0x71c379c5210941 0x1c0e1f687cc8df3 0x299a000c0010475 0x143441d423b8a3a) (w 0x143441f47059086 0xbac40d4723908e 0x7060e0893a85d7 0x1cf60e38521165d)))) (q (q (q (w 0x208a3a1c2951185 0x14343e9474787da 0x143441447858faa 0xe041c347a9904e) (w 0xdc628e8370870f 0x2c42423c2d301f9 0x142c3e9484d85d2 0x241c06748858fae)) (q (w 0xf6e1ed848c911b 0x123642583ed1039 0x20ba44bc7030fb5 0x2dac3b7489d884e) (w 0x25b431548a196fa 0x193441b462b894a 0x3a315c62b107e 0x17cc3b3464d8d7a))) (q (q (w 0x142c36045ef8bde 0x66c47d46bd8d96 0x22c60d08bb08337 0x5dc3a6810f0a0d) (w 0xaba08ec11d0ece 0x2ec24842af8186 0x13de27b87668923 0x512283c51d1759)) (q (w 0x60c3a241458342 0x1dca27bc4f7031a 0x1afa45ec7e70306 0x47408788c58306) (w 0x231446b411d89ee 0x6cc0da8558918b 0x1f9c28687e8836b 0xaae1ce82aa91a3)))))) (q (q (q (q (q (w 0x234e360850d0dcd 0x1e6210fc28f043d 0x21d415b479984b6 0x1dcc286877490eb) (w 0x234047856491b7 0x13dc089811c91bf 0xe2e28b838a823b 0xad21ccc3a10731)) (q (w 0x196432482fd14a6 0x22ae4558a628743 0x2152127cb3f049d 0x23a60e288e18a46) (w 0x2c7a1ddc0090775 0xf7e29783df0d26 0x9cc190c35d0641 0x208c16b899086bb))) (q (q (w 0x23ee3a8881b103a 0x102247ec1eb0ec1 0x1a2c47fc0c70202 0x60c3f4490390c2) (w 0x245e0c187e49217 0x1dba48ec1930e35 0x242c3ba4917922e 0xce17380329217)) (q (w 0x1d3439781710ecd 0x1d360bd872482e3 0x31c07b82d30459 0x1fa40c8873a845b) (w 0x18e44798abc927b 0x16624a2c0c713de 0x191406545998506 0x253e53687768197)))) (q (q (q (w 0x8523a6c1750e99 0x238c0ac49598456 0x144454b48e3818e 0xca4337495b89f2) (w 0x17442ea87ea8653 0x1c9c0c287448cdf 0x15820b8c1710e9a 0x8d408841858576)) (q (w 0xaee087800e8223 0x1c222b0c10f0d25 0xaec088474d8a42 0x44c2b04111846a) (w 0x15860f5800e8577 0x1dea1d5c3ab0601 0x60c3b1495d8306 0x25b606389c292c3))) (q (q (w 0xb7c4bdc2a11211 0x258c064800e92fb 0x18843bd499f8502 0x56606381588c43) (w 0x102a0adc0c702b5 0x31c204440b818e 0x101e06384068813 0xf72235c0c708d5)) (q (w 0x31c20643dd818e 0x24fe063893e881b 0x28224d5c0c713a9 0x31c43749af818e) (w 0x1986063866090df 0x1bfa37dc0c70df5 0x31c2de46ff818e 0x26c606389d88b7b))))) (q (q (q (q (w 0x295a4dec0c71409 0x31c37749c1818e 0x1b9606386e48ddf 0x22ba067c0c7019d) (w 0x31c2ae48af818e 0x12ae06384aa8abb 0x188a2bec0c70af9 0x31c2384623818e)) (q (w 0x17ae06385ea88e3 0x21aa4e1c0c715f1 0x31c4fc486b818e 0x1ac606386b0939f) (w 0x2e0a4e9c0c716ed 0x31c35b49d5818e 0x217e063885e8d6f 0xe0a040c0c70101))) (q (q (w 0x31c1284383818e 0x10be063842e84a3 0x8fa1dec0c70779 0x31c325423f818e) (w 0x18fe063863e8c97 0x2232158c0c70561 0x31c1fe488d818e 0x90442b827c818f)) (q (w 0x27662df821287fb 0x171c424836510a1 0x9f43e049db8ba2 0x2dd4190876293bf) (w 0x8b6215822c8643 0x157233fc67f07b9 0x243420449e19196 0x21845bf49e38c0e)))) (q (q (q (w 0x28c42ca49e782b2 0xcba4f6c29913d3 0xd8429b45838b06 0xde434a86c508d6) (w 0x536541814c86c3 0x27be001800901a5 0x59a4e8c51313a1 0x20b20cbc10b032e)) (q (w 0x41c36149f788b6 0x2cc361416782ce 0x222433049f98172 0x281627e84e293ff) (w 0x213a504c4630ef1 0x282e57f83ed06fe 0x276e2e689db109d 0xc0417e81d31481))) (q (q (w 0xa06120828083a7 0x25b2506c0d111ad 0x2e9c13a4a19873a 0x1872510c5bf0bce) (w 0x2464152872f07de 0x246406085950baa 0x18761ce840c8183 0x165248cc5811391)) (q (w 0x6a4e4c581025e 0x1a2c2064a2995da 0x145406083748d17 0x8dc3eb40c18cde) (w 0x28be07889048cdf 0x28c625a85130851 0x7fe10381ff056d 0x28fe401851110fd))))))) (q (q (q (q (q (q (w 0x1022521c86f155d 0xe743114a4d873a 0x28043fa87f90ace 0x11bc1ba845f08b6) (w 0x200c46989151016 0x1ffc4e484f90a7e 0x304003800b001a 0x280409748038a2a)) (q (w 0x15fe25e857f0b2a 0x15fa48ac9e70f9d 0x18fc48a457f9006 0x7cc579857e8c7f) (w 0x13e443f83628aff 0x21fe42b85949007 0xd461a8867303d1 0x10340fd804106ae))) (q (q (w 0x1a3c15c82b511fe 0x156436b86d50bda 0x5ec4dc40418202 0xd5e34083dc83f7) (w 0x17621d8c3b10795 0x984389467381f6 0xb6c1e9830a8daf 0x1c4e07a89c287a7)) (q (w 0x2d3248ac2dd06bd 0x169a4dcc6630492 0x125c2c988eb176e 0x1f8c0608479038e) (w 0xb8c411842b09ca 0x147416388570ce2 0xaa447a821903da 0x164e0f6851d042e)))) (q (q (q (w 0x262247aca590cc1 0x10dc21c833f0472 0x169c2c785550aa6 0x205c40f8b310b26) (w 0x253441188210fe6 0x1b8c32988f30ca2 0x16dc16382fb0caa 0x10d452f44378432)) (q (w 0x164e21a88228873 0x11fc0de802503bd 0x13410484810d92 0x15b42c985a90266) (w 0x10dc23a88190872 0x195c0c485ff11e6 0xbec3a888230ca6 0x3c416382e105c6))) (q (q (w 0x130c0f6866b057e 0x14942db87f30f0e 0x8a43f1821908da 0x96410822b0e2a) (w 0x2afc0c4c37708d5 0xa403a41bd8b6e 0x22fc0e58baa83bf 0x14140cd88be8413)) (q (w 0x26a20cdc44b13ba 0x1f8a17dc16f1736 0x2c5221bc2fb031a 0x42c0b180b905c2) (w 0x60c39a876d0336 0x1f8c21b87510322 0x5bc3fa82fb0036 0x1f8c0c587a285f7))))) (q (q (q (q (w 0xbec30787150326 0x10de451801a85f7 0x56404e809901cd 0x77a23fc0f105f6) (w 0x290414283010432 0xddc19e83550cd2 0x10242d4846b0786 0x3ba282c4250816)) (q (w 0x107c2d8809904be 0x8640ef837708d6 0x15b6060802905f6 0x15b418082831635) (w 0x194434a85051046 0x181c302890d11e6 0x1e1c40b84e708fe 0x3c43b682fb0fe6))) (q (q (w 0xe41708117102a 0x10dc0e580290f6a 0x114223fc7e30182 0x11aa282c09d0862) (w 0xc0432c88c10862 0x109428280ed0506 0x4ec09e85b31046 0x45c40a80f105f6)) (q (w 0x56209ec1cb0052 0xa0c04e830110ba 0xbec09e80ef01ce 0x1db40e5802901e2) (w 0x30421b803905c2 0x208a09ec47f0fc6 0x114409f84250b66 0x77c04e837700da)))) (q (q (q (w 0x4f410c809901ce 0x1db417d80c108fe 0xb8408b881501e2 0x10dc0e580290072) (w 0x123c0b140399146 0x42c0cd823503ca 0x255c58d406d8342 0x270209fc019027b)) (q (w 0x2074284813f01e2 0x84331822b1036 0x1db417d80291542 0x6845c880c100da) (w 0x1b604e801905c2 0x1fd403681cb1629 0x39a036c01905c2 0x26403682090052))) (q (q (w 0x6417081a1046a 0x640d0813c80db 0x68403680390052 0x1b611a82088073) (w 0x1e6c00c82e10072 0x4f612e84028073 0x139c2748ab71045 0x58e35a85bc827f)) (q (w 0x78441185c509a6 0x15e429282bf06ce 0x4fc1a4846d0492 0x644a984751036) (w 0x86420282108337 0x16f442f80cf0d6a 0x3043f18495092e 0x66c16382db027a)))))) (q (q (q (q (q (w 0xd2423a881b027e 0xbec00c895308da 0x10942c4864a827f 0x13a429a85d7102a) (w 0x14242e585bd0bd2 0x2ea43f1419b9036 0x1484544811083cb 0x23ac4e580cf0ea2)) (q (w 0x6417d87f50fc6 0x1d42108c219027e 0x21617d88dd010a 0x21438a81a710f5) (w 0x198432d8211061e 0x86409f88210b96 0xb1c5e181e4810b 0x196c375819b010a))) (q (q (w 0x6417d866110de 0x142409f88210b96 0x1782042c8231036 0x1494042801905be) (w 0x18e416385e08337 0x1494042881b0a12 0x4fc0cd88eb0fc6 0xe9c3cd40858eda)) (q (w 0x104c1dc4085810a 0xb042b28a39011e 0x28ac09fc2490ad6 0x21600c808508ea) (w 0x1f8a0cdc13f0031 0xb1c16d80c110be 0x7b417d8249057e 0x142c10c81e58032)))) (q (q (q (w 0x2140cd864f1032 0x66c32781ed0426 0x2162df80850032 0x11aa0cdc3f508d5) (w 0x3c44ab42118702 0x7b428e83aa8693 0x207c0428906874f 0x142443743f58f36)) (q (w 0x1652202c81b0807 0x1014209c1ed0ce2 0xa0c06080190f36 0x104c3cd443191d6) (w 0x104e47582830032 0x169417889a30a69 0x142427485950ace 0xa0c06084131036))) (q (q (w 0x1bac36287e311d6 0xcb2209c8230862 0x241c3cd432d88b6 0x10de213881508b6) (w 0x25b407a81510b81 0x112451441518a12 0x54440d81ed140a 0xf041e184ed102a)) (q (w 0xdf41bc852302da 0x205c21b846b06ee 0x3043cd82fb0fe6 0xa2414388eb0a9e) (w 0x10c434a87e30f6a 0x1d4400c841307ea 0xe044d1853a82a3 0x88c17f82d9040e))))) (q (q (q (q (w 0x54409580390e2a 0x194436284130b36 0xa1c14287350862 0x1e1c40b828311d6) (w 0x6415487b505f6 0x25420a8c7e30182 0x18d4202826f03da 0x80411082d882db)) (q (w 0x194417e8301040f 0x205c09582e502da 0x166c15482fb0f0e 0xdf41cd86668257) (w 0x109c217846b0812 0x206216cc3cb121a 0xec04085231512 0x22fc3b6815b014a))) (q (q (w 0x1fcc3c381230242 0x2052052c0f105f6 0x11c0f080a505b2 0x8cc16082bf01e2) (w 0x179c305826f04e6 0x177c28486fb0dfe 0x864110881b0372 0xc041d382c70402)) (q (w 0x205c328869505fa 0x1d4417d87f30f0e 0x1f8c1fa81510256 0x643da879b0182) (w 0x294171816c814b 0x30400c879b0f6a 0x72445240a582a2 0x297c2a884088257)))) (q (q (q (w 0x4ac0e587510856 0x19ac078855b102a 0x9bc28582331032 0x194431a868910de) (w 0x5b617d81ed074e 0x2741908463032d 0x1d4438a82730072 0x19844e582230c7a)) (q (w 0x101428486511486 0x294411816d1036 0x3043f183f502a2 0x643cd87b505f6) (w 0x228c5168320814b 0xb7c4e641518032 0x10d42138823102a 0x844507871482db))) (q (q (w 0x5b623182fb02da 0x2f0c38a81a71721 0x65e28482fb11ba 0xe0410887930a6d) (w 0x86411387150397 0x65c41182a1156a 0x5443a8816d0642 0x9bc1398233013a)) (q (w 0x1e6c3da82fb0032 0x17a437d85e7014a 0x142437f88c10b7a 0x5b620286eb1036) (w 0x16041c0858d1041 0xd9c10c82270e2a 0x142429282df156a 0x1b32100c2831036))))))))) (q (q (q (q (q (q (q (q (w 0xc2c10c822714d2 0x206c10088231786 0x17a4375816d0506 0x643cd85bd080a) (w 0x174440d8509014a 0x5b40428b0682db 0x2d3c0f840858f36 0x265c583812b117e)) (q (w 0x139423c81ed0a4a 0x21416d81ed0a3a 0x29400c879b02da 0x8064a481f283e3) (w 0x72445f812514e6 0x4e410982270cc6 0x1bb44cb82bf02aa 0x1bd429281ed0a3a))) (q (q (w 0xafc12d81f10f32 0x7b428e808505b6 0x643cd80a502da 0x64331879a810b) (w 0x1782052c0850376 0x1d42092c0a50a4a 0x54419086eb032e 0x208c2e289c110de)) (q (w 0x643cd82fb024a 0x1db4052881b0a12 0x49607880190492 0x295440a832d0a01) (w 0x1c54108841f084e 0x65c4118a4b034e 0x1bac19088a30ea2 0x174420289c10d2a)))) (q (q (q (w 0x149417d876d024a 0x206c28480190f36 0x1e6c51b80f1014a 0x5462c08366824b) (w 0x55600c81250965 0x2a1a0b6c25b06cd 0x2064290849b12ae 0x208c27484d308de)) (q (w 0x16f436286b502da 0x207c23d85d1080a 0xb0416181e102aa 0x643cd8525024a) (w 0x206c28480850376 0x29600c82db014a 0x1d44411843511f5 0x1c5401c82e3024b))) (q (q (w 0xbfc14382230e6a 0xbec00c82c705fa 0x130c3f185250f6a 0x29406086eb0ca2) (w 0x1494261815082ab 0xeb41bc89d282db 0xfdc0dc85e50cce 0x1ac4110821d07e6)) (q (w 0x1fcc3c388171042 0x2943f187b505f6 0x5b60aa850902da 0xa1c238820705f9) (w 0x5b43a880390e6a 0x1ed417d8787102e 0x1f8c06080190552 0x166c3288509014a))))) (q (q (q (q (w 0xe044c1821082db 0xbec0b687150446 0x142405287e30182 0x5560aa86c50d2a) (w 0x18320b6c2230c75 0x88410e819b07f2 0x1cd4143847103a6 0x4940b687150072)) (q (w 0x1e1c40b81551046 0x14943da82fb0fe6 0x2943f180c1010a 0x1a5432885090986) (w 0x130c20286eb0d8a 0x1c5201cc0a50182 0x198c40d40a58422 0x1e6c04281bb0072))) (q (q (w 0x150424d40398032 0x49628b8085842a 0x2ce417d84270379 0x1d4440a81250416) (w 0x2d9c4cb82090246 0xb8c0028009048e 0x8cc0f582be824b 0x6ec0e488a7117e)) (q (w 0x1ac41718125010a 0x163a042c51705f6 0x16bc2b385850de2 0x1b8c28b87f505c6) (w 0x196446080850caa 0xa2418086510c6a 0x19c42d7408585f6 0x21440e412585c6)))) (q (q (q (w 0x2163da80190072 0xbec0aac2eb0d61 0x65e0f68b6e82db 0x65c3da808502d9) (w 0x21600c8039103a 0x1f8c0cdc97d1121 0x6401c881d010a 0xe40cd881c810b)) (q (w 0xb8c1b1419b8032 0x126425b81f30a7e 0xe440e85170fea 0x139c0e741bd8032) (w 0xeac16381e109a6 0x16f432886b505fa 0x2064175846f10de 0x66c3f188eb037a))) (q (q (w 0x161c2e680850432 0x145c40f82fb0fea 0xe440e81971036 0x139c55b40858032) (w 0x145c10981e109a6 0x3042de86b50032 0x66e01c881d06ca 0x160455b828316d9)) (q (w 0x19440cd82190602 0x2064175846f10de 0x30440d82fb0032 0xe440e83650fc6) (w 0x65c042882115a2 0x207428b8019103e 0x145c24c40858072 0xe440e8821096a)))))) (q (q (q (q (q (w 0x207428b84e48337 0x6f600c81ed0072 0x1d42036c2e100d9 0x23ac095806d0872) (w 0x207417d82290fc6 0x84c2c380190072 0x208c01c881d0a2e 0xe4511881c83a7)) (q (w 0x1b8c24e858e83e3 0x1f8c47583010caa 0xbec10c82290416 0x161c01c881d0a2e) (w 0x21944e542078b86 0x161c17d87e311d6 0xc8447142098b86 0xb6c48482830542))) (q (q (w 0x20543b680f50412 0x8540dd85d7146e 0x1ed417d806d0ea2 0x145c54484a31046) (w 0x255400c8039103a 0x1b601c881d0a2e 0x161c475886f10f9 0x74c103806c8413)) (q (w 0x208c0cd8b31037a 0x7b40e0406d810a 0x66e11485870a2e 0x640cd82291445) (w 0x8220cdc039103a 0x7b417589550946 0xe440e85170032 0x145c10988230b86)))) (q (q (q (w 0x20520dec039103a 0x139c2ad88f30b46 0xc040f684dd0ca6 0x23ac0de821902da) (w 0x161c2e1819b0fc6 0x145c00c87b505f6 0x2144118039103a 0x19c45b6416d80da)) (q (w 0x66e28b84dd10ae 0x1554357826704d9 0x21e436982851482 0x16f437d8a4310be) (w 0x205c40d82eb08de 0x6f640c82fb0f0e 0x8640de81ed0335 0x28720dec821103a))) (q (q (w 0x255423785bd0946 0x7c40f6881b05d6 0x1ed406087e3037a 0x207428b8019103e) (w 0x206404288230072 0x10020dec16d00da 0x81e11481d38546 0x640b68821037a)) (q (w 0x620b6c039103a 0x6f601c881d040e 0x16742a583770bd5 0x16f435a84d309ce) (w 0x7b440d82eb08de 0xbec00c81f103c2 0x206401c881d0a2e 0x15a441081bd0182))))) (q (q (q (q (w 0x167c26941f19046 0x11bc2de885f0d6a 0x7840f6881b05d6 0x134a104c81905f6) (w 0xa142cf84d103ce 0x16f4521885f0d6a 0x66c40d82eb08de 0x1f8c0f882190412)) (q (w 0x15a441081bd0182 0x208c036881902da 0x1ed417d8817010a 0xe440e80190552) (w 0x1b3c012406d903e 0x1f8c47586b10602 0x1ed417d82190452 0x642368039103a))) (q (q (w 0x2cc42e182131042 0x2f5c410881f1046 0x145c23c88570ce2 0x11ec0f68039103a) (w 0x492042c01900da 0x11ec0f6808509f2 0xe440e801900da 0x864251886680db)) (q (w 0x1e6a042c54b0a8e 0x94c542406d80da 0x4965b3898f0ac6 0x9242598a850ac5) (w 0x15ec2d8816d84a6 0x64171801900da 0x104404783b88337 0xb6c00c41bd879a)))) (q (q (q (w 0x16a4263840a83cf 0x1d743b680f503e3 0x26ec2eb8463102a 0x1a2443788f305d6) (w 0x208c26186510ca6 0x193c0c242098ea2 0x23ac10c8bd70426 0x82417e82ff0506)) (q (w 0x1b417d84c305c2 0x20740cd88230b8e 0x6406782c70072 0x1e920c2c1e70fc6) (w 0xe440e82130a82 0x33c0c2881b03da 0xe440e85150032 0xdac09f418584c2))) (q (q (w 0x84c0f681c11376 0x66c03680cf0a2e 0x79e00c8039103a 0x145c4b4864f12a5) (w 0x20740f384b5019e 0x79e00c806d0072 0x87615f81ed0c9d 0x1e6c110c24912a6)) (q (w 0x61400c806d096a 0x1022111c039103a 0x26ec22d8815084a 0x158c1ca886f05d6) (w 0x7b432885670d12 0x23ac15f8301010a 0x8a412480f10fc6 0x88c41080cf0966))))))) (q (q (q (q (q (q (w 0x8642a085450a7a 0x1b417d818503ce 0x20740cd88230b8e 0xafa0c2c0190072) (w 0x92428b818517ba 0x640368039103a 0xb8410482fe83cf 0x11d440d81e7058e)) (q (w 0x1b417d89bb027e 0x8640cd88230b8e 0x207411487e30032 0x4f401241e78072) (w 0x6143da856b03ca 0x1b4104881b0492 0x86416382ff17b6 0x66c41185c70fc6))) (q (q (w 0x64170826105f6 0xe440e822904ba 0x7b40aa8820804b 0x79c01282bf0442) (w 0xbec11482490fc6 0x1b401c881d0f6a 0x963cd82190032 0x61459a851712a9)) (q (w 0x9401c881d0336 0xf9200cc0190f36 0x18f40568b650b16 0x9634686d30d22) (w 0x1f41e1803b12bd 0x1a3c217855d13ca 0x1bfc305815b0026 0x17ac19e80f31382)))) (q (q (q (w 0xfa41f586688027 0x171c21a85ea8073 0x1f616588aa80db 0x19601580650299) (w 0x1d5c3f589150895 0x6040bb81830e3a 0x5360ba8872827b 0x44e08781130d95)) (q (w 0x1bfa0aac0c10795 0x58c26b41858a12 0x20ac08087d682c7 0x79611b89bc8337) (w 0x211a0f3cb8d0e25 0xa541e94209919a 0x88e11e881e8443 0xa0c14481b7109d))) (q (q (w 0x99e056822284a7 0x210a136c9070f4d 0x2dbc42442858806 0x20ec23c87050a16) (w 0xcb60d08aaa85b3 0xaba1b5c9270f4d 0x7b433842af817e 0x143427c8a3e86f3)) (q (w 0xdf6360891f11a6 0xcde17f886d066d 0x24ca1cdc1ed097d 0x28cc13e89010d56) (w 0xa5411082db0482 0x117c052881c8443 0x3e443783ed0d2a 0x89c105847909ba))))) (q (q (q (q (w 0x5bc13d8b5f1212 0x2c9c097884d04b6 0x16bc2e685bf0af6 0xea2052c5b3083e) (w 0x103c52443ab8b7e 0x2921d6c9b50abe 0x34443d40a585d2 0x193414a827f017e)) (q (w 0x242412d855716d2 0x34614a827b05d2 0xdf430b886f0d89 0x2c49884c5100e) (w 0x16fc5b480d1000e 0xa5448484e70b9a 0x213410c80a505d2 0xc7c1938b5a81a3))) (q (q (w 0x16ac0eb43278b7e 0x6a4043808304c6 0x90c062862504fa 0x284c0524083801e) (w 0x16c42bd8b50818b 0x50406f81a883af 0x5840eb85ab04c6 0x11e428340df84fa)) (q (w 0x31428080df048a 0x82c1938083038e 0x89c06881c51212 0xba45938295109a) (w 0x5643bd4083814a 0x5bc04e8161014b 0x20f4285886e818b 0x1a5444480c5144a)))) (q (q (q (w 0x212c39082110d3e 0x5bc48482271282 0x20c5938295109a 0x2224285866081a3) (w 0x9f45af80c5107a 0x2c9c068841f0f32 0xa54484884b1282 0x1d6a062c08305d2)) (q (w 0x40407b877b13d6 0x88414a87db018a 0x116c41740c58106 0x20e04180c501a3) (w 0x68c062c45f10f5 0xe5c4c540df8e86 0x240c286833d06f6 0x20f41c184510e02))) (q (q (w 0x2d7c0188821013a 0xa6c2dd845f04fa 0x53c31381a90466 0x3dc212880f106a) (w 0x214c06880df0eb6 0x8843ed808306da 0x1dea0a0c72102de 0x3120a0c14108c6)) (q (w 0x1d020a0c141034e 0x9f4098829b01ba 0x240c348809d0c06 0x208206ec0f70516) (w 0xc3459e86d7068e 0x37406283950536 0x10943bd86210466 0x1f6c3ad885305a6)))))) (q (q (q (q (q (w 0x2c8c18640c58442 0x21ec14d80dd8176 0x25fa062c0c508c2 0x1c843bd829b044e) (w 0x61c0c581770e82 0x37c3ad8141018a 0x14aa062c08301a2 0x89c12b84cb0176)) (q (w 0x5bc14d830d0622 0x2e4412e897e81a3 0x34430885f9044e 0x33c0b7874302de) (w 0x205c009875081a3 0xf0c4c540df8eda 0x240c286833d06aa 0x27440c84510e02))) (q (q (w 0x1e4119827d16be 0x1e1c3a8803101be 0x22fc3b688170fe6 0x132a018cb7d052a) (w 0x67406e407984ae 0xfb401840dd852a 0x37e12284ca8063 0x117c06e80310e8d)) (q (w 0xdb4451888b0c4a 0xc614a8083018a 0xc4062845f1121 0x1852018c0cf01a2) (w 0xc4212875d1146 0xc6067808307fe 0x31401883ed0c25 0x227a018c221019e)))) (q (q (q (w 0x18ac31840d193fe 0x16f437d85e90da6 0x89c10584e501f2 0x20c06289410432) (w 0x9142ca8b1108f2 0x8cc0ae825b04ae 0x16fc13f827d144a 0xe0408f4083852a)) (q (w 0x20aa06ec4a50a72 0x17a406e811f88b6 0x142c08f40dd8b7a 0x116c41340dd81ba) (w 0xc44a080dd023f 0x89c1148219018a 0x2c4c2b989d481bb 0x4c62b786190cea))) (q (q (w 0x1a244518a790e95 0x1ae41f786950e5a 0x1c343b287cd073a 0x1f5c3ec87dd0f9e) (w 0x1d7445181308283 0x1c1a098c56f0bd6 0xe1c38b87150706 0x15bc28581310702)) (q (w 0xe7421289028263 0x1ddc424881d03af 0x50409889131056 0xa5411089f50432) (w 0x89c1148161013a 0x116c22f816f0106 0x89408f413181ba 0x1f4c41f87190ee6))))) (q (q (q (q (w 0x89c06e85fd0262 0x58404e82210452 0x2f4208fc16f0106 0x1654062803107da) (w 0xa5408f830b04c2 0xa740188458818b 0xc2c13080c50186 0xc60418295023e)) (q (w 0xa74041c34303e5 0x2d7c12d82291246 0xc614a80310d5a 0x984181859501b9) (w 0xa540188311061a 0x10941c14031819e 0x316443806e8187 0x249206eca31100d))) (q (q (w 0x89c4bb411f83de 0x4c62918463033e 0x23c2018c0311119 0x8244d5414182a2) (w 0x826078814682c3 0x33a110c1c5019d 0xd942bf42618a46 0xa564ed80c084ff)) (q (w 0xeb214dc0bf0921 0xa5c312429d8756 0xc362e48ae68607 0x302193c5211511) (w 0x174410843438546 0xd1e003837c8423 0xd821bec45b0775 0x173c10f43618ba2)))) (q (q (q (w 0xe1e22f83de843f 0xe620d8c1b1148d 0x175419b43978632 0xe662e58bb2866f) (w 0x2121d5c5d51289 0x2c1a340858b9e 0xeb655d80ce868f 0x4921ddca37019d)) (q (w 0x1d8a092c57b05be 0x2c0c06743c192e2 0x16fc1b484da8787 0xf3604f88e286d3) (w 0x9d21e9c38f0bd5 0x4f43bb407f80fe 0xf7e4ae87ee827b 0x2b6a009c4270025))) (q (q (w 0x1f721f9c24905b6 0xfd6495874b05ae 0x14aa1d5c2cd0755 0xfe630d83f79146) (w 0x286a200c2cd0db1 0x28945af81c7134a 0x101643a846a8807 0xa5c181888b001d)) (q (w 0x1f62db807c8823 0x1dca209cb4710a1 0x62215c7bb015a 0x15200dc01b0062) (w 0x7e40d840558946 0xf615a82b3007a 0x4d20d8c33d0791 0x17ec2f280950406)))))))) (q (q (q (q (q (q (w 0x39a04ac3230cd2 0x4d617280970d56 0x55447984671321 0x5563bb87751242) (w 0x7e60b7830f0bdd 0x7e416d82e102e1 0x5c411385ee82e3 0x7e61138a8a82e3)) (q (w 0x1392101c16f09ee 0x265c15f86bf1372 0xaa444a851d1566 0xbcc23486b68567) (w 0x39404e827105ee 0x1bec01488f30bce 0x9543b186bf0796 0x5bc1198241048e))) (q (q (w 0xad604c87670182 0x148c49b87090ee5 0x11ec1e586b309a6 0xe7c08d42f78eea) (w 0xbd416a83990eda 0xf040aa8b0312da 0x254c3bd824f071e 0x134c26a846d069a)) (q (w 0x21bc35985e90dc2 0x1d9c06083cb0b7a 0x1ddc3ba816f03f2 0xacc3be894f1242) (w 0x443b7820305c2 0x45c08786bf05ee 0xafc16081e101e2 0x1ddc490894f056a)))) (q (q (q (w 0x1df40b781f90182 0xb8411a82b30eea 0x77a008c1710406 0x8ac3b588c7071a) (w 0x91c5ab80e88237 0x8ac08d82c112ae 0x5bc04c80110a2e 0x80c170823502e2)) (q (w 0x26454080ee8023 0x8433140e985c2 0x215c35f80e50237 0x3a41548895132e) (w 0x8d43b5822b00ca 0x3ba032c09905c2 0x97c5b388c70052 0xd9c3b5809904b6))) (q (q (w 0x2dc06c40e99696 0xcb405881df026a 0x111454181e30056 0x77a058c0990ed6) (w 0x22e42c286bf03c6 0x19407480b114c2 0xb8411a876b0132 0x5bc0b882030022)) (q (w 0x1f5c28487d48023 0x216144808480cb 0x1f3c07a8b7d0e95 0x278c0ac40b196d6) (w 0x2d944f88980816f 0x18242f386070c8a 0x26044b583e481d3 0x1eda09ac6d10c8a))))) (q (q (q (q (w 0x28543a44155888e 0x2b43e141df937e 0x2104155883883c7 0x7e640e88491056) (w 0x29c2101c29f1749 0x11d446f424f84be 0xad62e389ce8567 0xb563ea846f0fa5)) (q (w 0x112a17ac9850f79 0x220a17bc5bf0426 0x2e40b2432d85b6 0x10441f7872e8173) (w 0x1f8c01887e1019e 0x40420643998062 0x207c0fd873e873f 0x2d0440b41fb8ef2))) (q (q (w 0x120c23e88251066 0x88611082808783 0x886110802116a9 0x1c001841110f5) (w 0x1dea110c221019e 0x27a20bdc74102f6 0xa060678299038a 0x33c1e4c00311d1)) (q (w 0x10de28d865e8863 0x11aa21cc00311f9 0x17d2222c5a90a4e 0x22dc2354447817e) (w 0x171c294852d0b52 0x116612283a48893 0xc82230c2db12f5 0x11a60788159047a)))) (q (q (q (w 0x269c473809f04e5 0x179c10a81bb0392 0x11a608784690c12 0x11a2238c3270d7d) (w 0x70408784710506 0x57450182350a2e 0xb74484803108c2 0x14bc00c415d8b36)) (q (w 0x6a2234c3ed05bb 0x28dc0b7846102ba 0x11a44d3415d840e 0xe7416e420787f6) (w 0x1dec36f884f03ce 0x81c3a087c30eb6 0x70412f832707e6 0x67c48a80310546))) (q (q (w 0x5740d385171272 0x2cdc2cd83ff1352 0x52c022821282bb 0x8ec3d3419f933a) (w 0x81e0f6812a83cf 0x1e9a16ec2670f81 0xa344274469946e 0x11f6056881e88e3)) (q (w 0x20b20b3c9f902cd 0x15c4358447f8ab6 0x20cc3c684a50512 0x30443786e10fda) (w 0x1e3417885708907 0xab4138448f9066 0x198431e809f1382 0x226c5228166813f)))))) (q (q (q (q (q (w 0xbfc3f64167832a 0x576114815c8923 0x35224ac4730f4d 0x125e3d38b0308d2) (w 0x270224cc2a50b2d 0x99c4d5449b84ce 0xadc3e086490c16 0x84c10a81e1038e)) (q (w 0xb4c0b787a70a42 0xea440f449d81e6 0x192430584a58dfa 0x1e9c10981e1056e) (w 0x1f6442882d301e6 0x12fe3bc875902de 0x1b0c17e82431101 0x1f0401881c50fda))) (q (q (w 0x19444d5809d097e 0x192432181ef0c16 0x7841de82b70e0a 0x5bc3d38213042a) (w 0x1de424e80f305a6 0x1f6442882950eb2 0x24a0e2c7a70a46 0xc1c1828093886a)) (q (w 0x8641e588af0fda 0x69224ec16f01e6 0x20ec28588490452 0x1d643bc849d0f4e) (w 0x26aa0d2c851052a 0x784302892505ba 0x1e9c17f84a70ca2 0xb7610c80f305a6)))) (q (q (q (w 0x99c4d580930c0d 0xc418383050f82 0x7140d282dd0fda 0x3cc14a885102de) (w 0x24e3ec87590ef2 0x7a427a86290d75 0x7f401a804d0992 0x2142079c1330b52)) (q (w 0x3ca0d2c759086a 0xbfc32985ff11e6 0x3ce0f082130432 0x2304099805f08d5) (w 0xadc03e86490c02 0x1e9c29182d301e6 0x118c1c587a680bf 0x3ce1f6881e80fb))) (q (q (w 0x6b437780bd109e 0x156c38282ef02de 0x3c407b8905105a 0x69403e871f00be) (w 0x1f643ac829502de 0x17e424809310a2 0x18f42a4847104e5 0x11ac372869f09ce)) (q (w 0x88a03ec29510a2 0xdcc1bb807d0146 0x8540dd80310f82 0x1f63d385230452) (w 0xadc0e880f11329 0xb4c235869f0bda 0x7840d2807d10b2 0x67410982150e7e))))) (q (q (w 0x17c3f680310452 0xa54428816f0fb2 0x118c3d385230eb2 0x1b202fc8490126) (w 0x8a4248406d86ee 0x1b41b5407d8432 0x21443ac816f00be 0x10d4108405f8126)) (q (w 0x21bc45786950efe 0x1b610c816f0f4e 0xd42051c0f708fd 0x102c0fe8035009a) (w 0x19144868133056e 0x358bfe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602532670644250820614),(8,6899870500373311791134),(9,21269879245230569004915783757197467677),(12,14362787926),(13,14362820694),(17,1040432129505370247),(18,859166961513258265664530341919),(24,1581239),(25,136902150979741),(26,69288159443515199456957103638206169105),(28,1837523629387644994),(30,777458384895057663468281143336),(32,284758249185828961997027688479),(33,66498447197151379519078544),(36,1058442130035409035),(40,8781704123664945242247),(41,130302598029450),(42,13208918187305820020806),(44,12685074598),(46,11843327642267988451354),(47,76171255697611365276336240),(50,1080992565912526906),(54,40212737257648934389324809802764214301),(60,103916131000470),(62,6490970308991860227099983729885216),(63,51509897194785923004818461721001803782),(64,4722884455657577725994),(65,16644964585),(66,4888650045273050160979254972964896),(72,1040418382992457758),(73,76171255697611365410898034),(74,1740989771712052234733328252064277186831264102143792185362),(79,2596420794514352315081336463548441),(81,8929282540263977492507),(82,86447346399141259898994710),(84,106115489988761),(88,8043618172539943247899),(91,27808651527870649867649046),(92,8191075032088930623623),(96,1572993),(97,316950433047613879150792933407),(98,7822293273551221915784),(99,38689684921224353523425302),(101,126039482375444899532595231),(102,16980582593),(103,174),(104,38689684921224353523425294),(106,963870386419859607),(107,1657386792527913033),(110,136904701403248),(111,133602944950422),(116,710635919714376543991970873366),(121,133055269249138),(124,131957100691567),(126,11584825526706189361181),(136,73449401725068867697614982),(137,8855279414832968810608),(138,999920078253432971),(141,1058448728514551943),(142,7084391984306607669281),(143,1058472918307430539),(146,9335146993667181863090),(149,127005338452103),(151,16980476089),(152,869290946021433483),(154,8458391268877788209022059355234330),(158,8855441560912429711393),(159,1094498969231999163),(160,76473413581740649051766838),(162,56825306493165181198278796),(166,96718788228419618752159773),(168,1139547611030438076),(170,8043618185727237677083),(172,1288047087694594070),(173,1288047087694594062),(174,72846414577305448010981467),(175,1878064273109434418),(176,37781108803955435071840278),(177,4722861937659105329194),(179,8929224018214410985586),(182,9003105604190109925563),(184,6899870500373782470689),(185,1135043460169924701),(189,9150296712871999447073),(194,235304079204459),(196,1585381976390205472),(203,9335137998015013806255),(205,8855419042361449373723),(207,589325956556688316923605319819),(215,1441187618913386528),(216,3166841946425881851614106844371096164492353562),(218,203417369329699),(219,136905372786872),(220,1819509227992186914),(222,121510397894811),(224,76171477306280565729444016),(225,1468229558448218118),(229,500954135271363485617536906128998596345873),(230,8781690634856698331270),(231,76473450493255290010960048),(233,136902151200944),(235,309519769796358256334014242838),(237,27808651550416138681237526),(239,708156714351824009264122552334),(241,9150404781668655423511),(242,38689869474233485082574874),(243,1090000317608058994),(248,63145347830456800525476948755438075930),(249,208),(252,7505090788874315469965556129333298),(253,708174850379242318166716063770),(255,1414190210337841178),(256,16107872400),(257,1121523313090437255),(259,1058472918575865991),(260,8117288054694178029595),(264,1585329197415661585),(269,16175161503),(270,8486524694388450672815),(271,11806461178465904492561),(272,117660295028871),(273,133056410042454),(274,37782289530698984778358806),(278,4612095886679368613917),(279,16980582584),(282,846779546028187787),(285,129207784399023),(286,1892567),(287,188022327369750),(294,842274297670213779),(295,16980345017),(296,15972311079),(297,73148904457722783521513527),(304,239),(307,8929264525865199591447),(310,16242163826),(315,9335137989766931824828),(319,16980582641),(320,16711606407),(322,15238100604645364613233),(325,1558295504352665629),(330,16241401970),(333,824242854582894622),(334,1099011914909606109),(341,111829881547431942942285874),(343,824242854582894678),(344,188030850195478),(345,1094503917570711699),(346,563013732478582876),(349,1022419930287661190),(359,1085497268340654256),(362,8634112156672665083962),(364,9335142498862103412847),(373,1053968771004096598),(378,8634112154473641828406),(379,14966718634),(380,1139543212648169648),(381,14362001441),(385,12282175635),(390,11806479192865622130720),(400,963870386419859479),(401,14794739153262386675778),(403,127005405601927),(404,121510666248348),(406,133603616317610),(409,26296202859679909463449626),(410,194620672491619),(411,37783211917445566571085856),(413,1080983764786307162),(417,16711622785),(418,139104530170013),(419,1139537162649354351),(420,12550873115),(423,1949915),(427,1932092074401251350),(428,940873120095311663271275798588),(430,767587508603611648236347383846),(431,869298093920854161),(432,15200626083972870701088),(433,9335115465721481019580),(434,139104932995265),(435,1139544862251368636),(436,1058470172212961421),(437,133054866907250),(438,16913465473),(439,1827024),(440,129207516135599),(444,134705946517679),(446,1089991520709730443),(447,16980582553),(449,316945898911707537637843927071),(451,1040449724442820742),(455,1135026963468754974),(456,134702725046426),(459,2332724718724998253256490438705158),(460,117660026224704),(461,1062978719843836079),(463,12765556771658043711519),(464,8681324441756734285428465414176794),(465,136904701657289),(466,8966135553199758000274),(467,792352656434416219274722344992),(468,1949911),(469,37783396470469540329250847),(470,219),(472,4722888963655721435186),(473,139104530301116),(476,981902380739747986),(477,159),(478,4722861911817964568602),(479,1089990970954113170),(480,1666464917665529957),(481,215),(483,139104932823197),(484,1053944579668435079),(485,27918336110),(486,16926990787607296603275289),(489,623987672086748304362210328606),(490,102816619372694),(493,108202919607636519910301719),(494,1540278906820018198),(495,1116998271308333089),(496,136905574121665),(498,111829918476942290041921591),(499,14429675667),(505,73753441096003036688662684),(506,1135009371148263485),(507,869281599769935905),(508,106113476460577),(510,102816619511958),(512,316950432973831394360954322976),(513,589330491615012931864871952518),(514,316940458302657787054776385562),(515,1558296054712647754),(516,1558296054712647706),(517,1558296054712582170),(518,1558295504352788506),(520,873798944769122442),(521,9298249004116675018845),(522,8043744286519219970071),(523,8781699644807752048810),(525,1396207697397170198),(526,14698561690),(532,130857454854339),(533,8486322015906839584791),(534,1121499123901767834),(535,4722861928861602676762),(536,128655344197767),(537,981871590655615111),(539,129758144094347),(540,1035930730847658123),(541,16443203723),(542,995415927595483293),(543,981886983952621703),(544,9298240007917839073501),(546,7708187197865530091467832413356064),(547,100617059246215),(548,37783101327067960268169248),(549,1826990),(550,118210453299353),(551,139104396075101),(552,38689020788883260604366870),(553,34760011924705551143452694),(554,12765628834200420605963),(555,8296213655892576140887563882840074),(556,8966135553199758041234),(558,133605092679833),(560,1085473625619161241),(564,16241647730),(565,1585337443753263136),(569,102816149790859),(571,120409476554909),(572,16242229475),(573,16242262243),(574,8929187964671534293015),(575,133056678477914),(576,33853944816841030470271010),(577,40213041402183310231245828196967833632),(579,828750302903738518),(580,14966013982),(582,136355549724784),(583,511824891592419417725439748269651190587441),(586,1089973925973155954),(587,1089971175583572082),(588,16712007833),(589,4908915091071686669025375303229466),(594,708174851264487821989353087002),(595,37781330205425513064038426),(596,20771479606423064932432514880444399650),(597,563012083009781840),(598,16712097945),(600,11806479192865622065184),(601,133603280773274),(606,132505379938498),(613,100617260572822),(614,111829881506892948957519927),(623,1135035763588415581),(624,122407096840672632358789126),(625,133056746578090),(629,136902151176352),(631,13577366650333441097805),(632,297135834935421602510680637464),(635,105563720744993),(641,16175055023),(643,129207784300683),(647,1751961835148230758),(661,86871888756769),(664,623994626362167588364314083495),(685,1925339),(688,7158178969948368552070),(693,16309305533),(695,16913399937),(698,106115422748825),(702,4722884455657577693222),(703,139104932995264),(705,1121531011081502914),(716,114857139918467956908458041),(732,1288061931101593622),(734,28455207022),(745,15200680128819680215100),(748,14351864145614343323654),(749,14499438098204019736582),(750,19948530483311984024567814),(753,15089733908562725388294),(755,3449143),(756,3481969),(757,576521231617622048),(758,3547451),(759,105563720712225),(761,86871619674145),(764,86871888822305),(766,16980582583),(767,3416349),(770,3383583),(773,3514655),(780,138552827641980),(781,86871620321313),(782,12765664862997775466522),(783,9298140900131283918875),(784,623996740063548215489028571168),(785,4722888963655721566290),(790,34458075451054093767082002),(791,16712081639),(793,316932297315501115712523730970),(794,3383607),(798,3547447),(799,86446239720617418101612566),(801,3383611),(802,3416379),(807,15705358563),(813,3547457),(814,3187043),(816,28992077934),(817,129205167055014),(818,6715331001493094449206),(819,14942313105852063088706),(821,1058448728716075162),(823,8855274888140710928435),(824,16443203754),(825,963144856061545443846476873734),(826,131955757875312),(827,128657222991978),(828,117660227665978),(829,117658214400028),(831,1292580927314640918),(832,3514711),(834,1044962122311065775),(835,132506923409578),(836,3383643),(837,1292583126337929242),(839,3514715),(841,124804368777350),(845,3023201),(846,80273610948643),(848,80273610948675),(849,80273610948709),(851,1004403334030155911),(852,3449191),(854,127005875372207),(858,3481963),(859,563012083009585200),(860,12987070839973459787793),(862,8855473063568490938479),(863,711649014735487006),(865,1089951383434608754),(867,136905372827849),(868,277331515939597768003812868140),(870,13577366650333239574576),(872,3416435),(877,123615100291544634567647238),(878,16712097985),(879,1116972981198831736),(881,3449209),(882,4612172451171568713757),(883,1053922586415644778),(884,657604719695413264),(886,1058449279075868826),(889,127008761045158),(891,12953452577),(892,127008761110703),(893,28186771566),(894,10551929453568162258970),(895,28723642478),(896,27808651491856696322809878),(897,117660227412026),(898,1089999768120082543),(903,105563720646689),(913,1135035764393869423),(916,16040263704),(926,1089999768187756719),(931,138552827412601),(934,127008761045127),(942,138553096110173),(944,1035927981598785670),(959,8929021365024385925136),(962,1053968769125048378),(972,16980345011),(974,11812593834),(975,87971601784967),(976,32039338462675541940101126),(980,1053968771272532058),(981,132502963740838),(1021,11585118278274758623261),(1025,76473450493254741261877436),(1066,8781704123664878059658),(1067,12550873258),(1069,122060556427411),(1070,2629919),(1071,4722861914566810796064),(1072,10551947470165694996502),(1073,708176663915671796788658446358),(1076,995415378779332754),(1077,106392593294463480296775710),(1079,27717009518),(1080,316949224343213723158590046230),(1083,1080950781651853342),(1085,16644751512),(1087,136905573753002),(1090,1080990366889271354),(1091,116562259886225),(1092,3547423),(1093,828762948495417479),(1094,222),(1095,1080983767806247005),(1096,14362542201),(1097,86441553801716306798895135),(1098,1058439931279917086),(1099,136353804664890),(1100,886420383052296136777274245190),(1102,1117012562409136157),(1104,981871590654828571),(1105,12953297049),(1106,11745444006),(1108,1974494),(1110,71939720181062680058085511),(1112,56825306493165181198278795),(1113,1139547611231568050),(1114,1139543212849717474),(1117,16443203738),(1118,1035933478015516705),(1119,963850593868234838),(1120,3514721),(1121,106115221422237),(1122,7084261373319203307553),(1123,873801142584434822),(1124,2892123),(1125,2842939),(1126,2580767),(1127,981864992377716826),(1128,1053968769527701568),(1129,8634112134683976319087),(1130,1134987379708313724),(1131,864771402066083904),(1132,837749804301860922),(1133,1053968767246000158),(1136,1053944579131490442),(1137,16926990787607296603275286),(1138,2547999),(1139,819735405792378934),(1142,1040432131183337622),(1143,136350045757470),(1144,136353804632118),(1145,3416445),(1146,4722861914566810861600),(1147,14315123807345938333762),(1148,1004405532986228875),(1151,12765561280206010277919),(1153,27808651527885493341773846),(1155,1818799),(1156,1085473625686343855),(1157,1053947876525031457),(1158,3416411),(1159,2842967),(1160,9298280537558256320614),(1163,981890282486972449),(1164,16980582620),(1165,16711655608),(1166,1053921484755968033),(1168,1080992564033478686),(1170,127005875364010),(1171,13960077471),(1172,8486484121853924925523),(1174,8929061886975671803965),(1175,837755298839748666),(1176,130857387450534),(1178,8633787858466026315806),(1181,9150670558927857172656),(1182,1053947876122378273),(1183,4722861896422922567694),(1184,16644964481),(1185,103366643867818),(1187,138554573168849),(1189,6494024117452704669832),(1194,9298244511517399384240),(1195,12550873242),(1196,1085498363825406097),(1197,1139543212648112304),(1200,819741997962543137),(1201,968374537145409671),(1202,86441553801713007995387935),(1203,130853628108839),(1206,4722861929412298424346),(1207,1139544862318485724),(1209,1116999922856960055),(1210,13651108582383788974135),(1212,869298093987979421),(1213,1085473625686270105),(1215,869295894964723857),(1216,11585073225236054728730),(1219,1085497268072218825),(1221,32040223946946570214768650),(1222,130853629116465),(1223,1139544860908855483),(1225,106115422945440),(1227,103366643761299),(1228,15503909072),(1229,7084252354570109820987),(1231,64986920965243517535568010),(1232,2040040),(1234,1071985915675852939),(1236,12953452704),(1237,10551803340134145040406),(1238,76473561182700542774075563),(1239,4722861909618672943126),(1240,35063091961364546388115530),(1241,134703195054263),(1243,15772377296),(1245,15503966383),(1246,4722861911267604774938),(1248,4722861896422922600470),(1250,130853629149223),(1251,1292566082363932698),(1256,1121528813870252208),(1259,1558314196654440474),(1260,122607359090858),(1262,999886538719502471),(1263,8929052891873461289014),(1264,11621863147636018077725),(1270,16711606438),(1271,963857191877664907),(1273,15089945614032249954338),(1274,16712097975),(1275,133055873171546),(1277,1139516820946133145),(1278,1990851),(1279,19261292654),(1283,106114684551321),(1284,133055873171486),(1285,139104462192727),(1286,64986847178252377344000064),(1287,999905230819868817),(1288,16175161566),(1290,10551929453568162258958),(1291,86441553801710807428620317),(1292,38689869474251629440720922),(1293,873796744135131270),(1295,132506923581645),(1296,127247965928137889474297878),(1297,132502963740842),(1298,1040432681274695830),(1299,134156727894201),(1301,15772475614),(1303,10671538203),(1304,136905372786883),(1306,1949855),(1307,1433759),(1308,133605831123122),(1309,16175128798),(1310,2312442302471184551193173175713809),(1313,4722861914566542360608),(1314,999887088878067851),(1317,9335133471323024908448),(1318,12765664863547799822362),(1328,1139544860908806301),(1330,1666466560019808338),(1338,252561531298705554139634548742),(1341,139104396075228),(1344,1139542662825083065),(1345,1139532215182966941),(1350,1085498367583994057),(1354,1071953480082710663),(1357,133606435250386),(1358,139104530219186),(1360,1004399485672153223),(1362,517250467903357363642553964616032482558018),(1366,12550750362),(1372,16711360629),(1379,1139544862318485692),(1380,1139547610761986268),(1381,87421711761553),(1383,12282282134),(1384,1121528814340202722),(1385,16712106041),(1387,8892271984371414827160),(1391,1121502421899804825),(1394,136904768495769),(1396,139104932921527),(1397,139104597278907),(1398,139104932823227),(1399,16712106167),(1400,102816619405466),(1405,136905573720217),(1406,136905506832571),(1407,133051108442199),(1409,1761455),(1413,1071985915743035531),(1414,16711852216),(1419,1121502422637977753),(1420,86871082803233),(1422,716156463526002742),(1424,129204428857483),(1428,81),(1429,9150675058121249792105),(1431,1090001967412732070),(1438,968375087236792473),(1440,13651113095330339184727),(1441,129758144512170),(1444,7121289990348647784615),(1445,129205167063215),(1447,16913400045),(1454,102816686727334),(1455,1040432681274720431),(1458,11437499272096421175318),(1459,139100771729562),(1464,1139544861982597307),(1468,133051108499570),(1472,132506721845393),(1474,11437373169657520111647),(1490,1040432681274515591),(1493,103366643630227),(1496,56825417187140972093513867),(1515,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2241822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1360b7869708d5 0x5bc026803508fd 0x104a01ac8430146 0x1ac38f80350ab6) (w 0x1424421836b06ee 0x1d64169829500da 0xd64026403590a2 0xadc32186450dd6)) (q (w 0xa142e9404d877a 0x10d402680a31086 0x17c01a821303c2 0xb4c14a87a70a46) (w 0x24c42887d90eb2 0x1362ad843e806b 0x213a02fc2a504c5 0xa8c036c2a116f2))) (q (q (w 0xb1c16687ed1212 0x1e9c3038645056e 0x28e24b816a8127 0x1ab405ec2530f81) (w 0x1b142d0853681ef 0x5ae1de886f0bd6 0x1064361810d0099 0x20b422d811510b6)) (q (w 0x562026c41f084a 0x59c051410d84ce 0x4343bc84630332 0x134235869f1112) (w 0x28e01887c1052a 0x1d6416984350809 0x5ac285883b0146 0x21241c086b71086)))) (q (q (q (w 0x1e9c10c82290efe 0x28e17782950552 0x190c46086eb0889 0x45615b83bd0c92) (w 0x1e9c1c0835f0e3d 0x4344bc877882d7 0x5ac235869f1112 0x45416382d30eb2)) (q (w 0x28c01887c1052a 0x1de4284849a822b 0x1f042ad84771086 0x10943ac882d0062) (w 0x45614a8115086a 0x4344d481990ef1 0x28c01887c10126 0x26a2049c1151092))) (q (q (w 0xaa40498035806a 0x1cfa049c0a30b36 0x228c1418779079a 0x1f043d3890912f2) (w 0x8540dd82e70062 0x148c2cd82a9006a 0x14ca01ac0a30f4e 0x17ac2d080d70952)) (q (w 0xb4c362875902d6 0xef443782c705a2 0x20ec01a88490a16 0x20cc404878d0126) (w 0x1343ac4035852a 0x112428484351086 0x71c05e404d9092 0x24e2ad87a70e0a))))) (q (q (q (q (w 0xd5410284c70901 0x275c212846b0b52 0x20b2051c2fd03b2 0x13429280a30126) (w 0x194437582fd042a 0x1924321868f1182 0xb3410c82b7077a 0x148c01a87ed094e)) (q (w 0xaa43d3878d052a 0xddc227846a806b 0x3dc382404d85f2 0x1363d382fd009a) (w 0x24e38283ed0445 0xbe44ad82e906c5 0xd94427809309f2 0x2304405804d0fda))) (q (q (w 0x1f603e87a6809b 0x19243218651009a 0x13601a8851056e 0x28e493810d0ef1) (w 0x1eac38281c70f82 0x213a05ec7a705f2 0xe2413f88030126 0x200a049c7a70a2e)) (q (w 0x67c1c340d792b6 0xfb439f881f0136 0x2a0c13f884f07f6 0x1c141c484bd064e) (w 0x1e9c28b880b01ae 0x2a0c2c285b081af 0x1c1427f84b7065e 0x35c17c854b0a9a)))) (q (q (q (w 0x1e9c28b880b125a 0x179c1ae40d7858e 0x182415089271332 0x1eac05e87050376) (w 0xa0c01887c105f2 0x1fb404987a71212 0x16d2049c2c701ae 0xe2425e8a830b0a)) (q (w 0x35e4058543017b 0x213c042c0850f81 0x97c2c0825b16be 0x29ec2da87050ace) (w 0x21207bc7a70a2e 0x4bc2b3825b04f6 0x1c14427820b158e 0x2a0c4c386c705b2))) (q (q (w 0x1fb428b880b01ee 0x28a042c7a70452 0x94c18086510c0a 0x11ec38286850f82) (w 0x35c042854109f2 0x86411487ed125a 0x1e9c02682c70126 0x13601a88510552)) (q (w 0x94c042cb5f0f81 0x10a049c2830f4e 0x98c3bc85ab032a 0x1cfc03d809902b2) (w 0x213c10f82910c5a 0x8cc41987c115d2 0x17a021c2830e3e 0x213c39f85810132)))))) (q (q (q (q (q (w 0x10a02fc289050e 0x17c115854109fe 0x8cc3d382290fda 0x28e1f6884e8087) (w 0x2cf4131881f0b02 0x2a0c2da40d78132 0xa4442785810976 0xa0c40580d70e7e)) (q (w 0x151a06bc05f0f82 0x290c02180d7017a 0x8a43f682c9125a 0x145c154880b0432) (w 0x196c37f860b0f4e 0x10e11982c70cc2 0x8cc04e826913bd 0x202c0e740bd8506))) (q (q (w 0x1e9a06bc7a70a2e 0x28f42ee40f78a06 0x1bf405380ab069a 0x207c41689c101a2) (w 0x118c22f845b0ef2 0x20cc404878d01ee 0x210c26a86ff0c16 0xb2406b84e709f2)) (q (w 0x26f41de82c70086 0x16f435a803510a2 0x5645044043809a 0x10c52180f7017a) (w 0x1344de86ff0c16 0xd9403689088087 0xef416380430fda 0xd442887a7009a)))) (q (q (q (w 0x2f44e04043852a 0x1fb406089bd1486 0x8c14b840280db 0x284056873f0f82) (w 0x8e3d3851d1016 0x8cc141805f0109 0x191432882b90602 0x8c0ac86070c0a)) (q (w 0x207c036850b1076 0x9b4231845f0ef2 0x1e9c31982c7125a 0x212401a88510552) (w 0x8e3f680c10086 0xa4439f8b3d01e5 0x17c3e085fd109e 0x26f452182330506))) (q (q (w 0x18cc28482c7125a 0xaa411880231086 0x10c424803510a2 0x8e3f680c10432) (w 0x199c42784af0371 0xcfc27381ff1592 0xf1429c85370946 0x1b141b085ed083e)) (q (w 0xe0414286610bd6 0x1e344218509052a 0xd442888331012 0x1dfc10c80431092) (w 0x17e3d3802305de 0xfb440f845f04d9 0x16c42c0884f00db 0x8c01a885105d2))))) (q (q (q (q (w 0x43451a8778810b 0x17c28e80310f82 0x107c108869f1112 0x1dfc0218849010a) (w 0x20ec3d3802305de 0x84446086ff0a16 0x212414a8085083e 0x8c177877f0086)) (q (w 0xb1c05440238f4e 0x20ec2858023077a 0x1de202fc0431092 0xc2c141809f08d2) (w 0x17c39f83bd058e 0x142c01180310f82 0x17e02188491076 0x9b4231845f03f5))) (q (q (w 0x1bfc30587ed01b6 0x216424883b0a16 0x1f0204fc29f04f9 0x56404e809f094a) (w 0x59a054c7a70a46 0xa3c52140bd88c6 0x2cac241848f0c5a 0x56403d80a9109e)) (q (w 0x21439f80bd0ef2 0x24b437182330c16 0x1bec4de86ff0592 0xd41548833077a) (w 0x10c424883b0a16 0x17e14a805f0fda 0x282c03dc45f103d 0x117c23e87c0810b)))) (q (q (q (w 0x8540e3805e8153 0x8c3d386fd0f82 0x1f6414a85bf13fe 0xf543e0402380f6) (w 0x207c05080ad0e7e 0x8c4e0809d08be 0x1f02011c29503c2 0x270404e80ad07fa)) (q (w 0x8e03d8023052a 0x21443e087990995 0x274056841f0e7e 0x27041c183ef0186) (w 0x117c40f845b105a 0x8e14a80230fb2 0x1cfc3f6877f140d 0x5bc0be81830302))) (q (q (w 0x84c3d3405f8f4e 0x4044fb40bd8b7e 0x17c01180d78fb2 0x3cc17082c081e7) (w 0x6ec07882750466 0x179c2df87a7042a 0xa5402f80230df6 0xac21e882c81e7)) (q (w 0x13c4a58101028e 0x26457884110fb2 0x1e9c40580f30f82 0x68402f802301e2) (w 0x2ec4208402b817a 0x202c03c827d04b2 0x1ea03cc1a10f4e 0x1e405440bd815a))))))) (q (q (q (q (q (q (w 0x8c078802b013a 0xeac428402b80be 0x107c080882d0886 0x255c42781490fb2) (w 0x3c412e82a50132 0x68450387ed0056 0xae38f805f0046 0xac3ac80f513ed)) (q (w 0x1fa015c05f0046 0xdc02b82150376 0x179c3d38809127e 0x8c2df80bd0df6) (w 0x3a03cc29500be 0xa5c12686a7092a 0x202c15480790f82 0x8c06b802b0f4e))) (q (q (w 0x290c3f6402b80be 0x1e62cb8ae50506 0x1e442783ed00f5 0x1b1410c85390946) (w 0x1e614a805f10de 0x116c2f886731059 0x15c1a081dd004e 0x12c0308063006e)) (q (w 0x1d6452180990296 0x1c7c163812d0fda 0x2124115807d0452 0x1e342f5841f00f2) (w 0x8c07887a71012 0x194410c80db00be 0xa54015886f0bee 0x115c02b85e2804f)))) (q (q (q (w 0x207c07d80ff0072 0xdec22d845f105a 0x20cc404878d0e3e 0x1d62025c05f0046) (w 0x12c416b87d9085a 0x194442f8a430506 0xfb4427877f10de 0x214428845f103e)) (q (w 0x3c43d3804b00b6 0x182c10c805f0046 0x9c14a802b0dfe 0x8c57f807a8047) (w 0xc9c12386c28047 0x11cc5a582c10e0a 0x3c401182e10f4e 0x4043ec80f50eb2))) (q (q (w 0xa5c512402793ee 0x284056873f0f82 0x2cba015c7a7013a 0xb8416186ed0416) (w 0x3d408087590fb2 0x9c07885bf0f4e 0xb84376402793ee 0x4043ac87d90097)) (q (w 0x1c1422d882d01ea 0x8c3d380f1004e 0x8c0f38704804f 0x1094200405788f2) (w 0x2d0c16c84e710a2 0x15c3ec804303c2 0x1e9c10c82290fda 0x1c1423c80270b6e))))) (q (q (q (q (w 0x116c416850b1092 0x10e011883b00be 0x7840f6804d0fb1 0x212402f804313b2) (w 0x1e9c41d87050a16 0x10e01380230b6e 0xd4026ca0b10a1 0x1f6402f845f103e)) (q (w 0x78401387a703da 0xd62df87a70426 0x1d6202bc9d10145 0x2bfc3f6885113f6) (w 0x11440498425084e 0x9d4119805706ee 0x238c30482830bce 0x21243e080ad0dfa))) (q (q (w 0x85428481bb038e 0x207c02f80351086 0x1e9c22d845f105a 0x9c01185b70b7e) (w 0xa940db40358086 0x207c57f83ed109e 0x13202bc04308be 0x1a5422d882d0d72)) (q (w 0x10c01581590c0a 0x212402f845f103e 0x1f62026c02700ae 0x21442ca84b106f2) (w 0x210c0368a0b109e 0x1dfc18082830a12 0x181432887a7009a 0x207c021802b02b2)))) (q (q (q (w 0x212402f802708be 0x16dc01a821900ae 0x1e9c4838a090046 0x9e25a89548047) (w 0x362015c543128d 0x2410a81c7047a 0xab44d74035864e 0xbbc06089c111ea)) (q (w 0x1362a08a228087 0x1fbc3f183f10e5d 0x267c46b80b50532 0x71c3f0892503de) (w 0x15e5af88ed0062 0x15c00189630731 0x71c4d2839880af 0x16e01887950a42))) (q (q (w 0x7bc1218a0d159d 0x15c0e38031124a 0x15e018879500b6 0xc402b873d0f29) (w 0x16e1228b5e80af 0xc11e8a3701a5 0xa5c02d405f8012 0xe64004800301a6)) (q (w 0x26018879500ae 0xe6400480bb00bd 0x23b2004c0310f2a 0xc43ca8057048a) (w 0x17c4cf40098012 0x24122845d11da 0xc43ca81c70fc2 0x1664186400980ae)))))) (q (q (q (q (q (w 0x8ac5c04057859a 0x108421188f680bf 0x18e23185f280c3 0x18e031872906e9) (w 0x72a036c0cb0045 0x1c203cc6c50d2a 0xaf4092402f805e 0xc2c10983a912ae)) (q (w 0x26b2038c52305be 0x1c4114832d0af6 0xc7c11d407185be 0x7cc194839280f7) (w 0x7b4095800f06fa 0x265c11d847900f6 0x13f437681ed0272 0xb7c5b8898f06ce))) (q (q (w 0x8a4525822700e2 0x1c1c03c877680f7 0x21bc0a0860b0dfa 0x12844a080f90dfe) (w 0x82c078890708c6 0x1604160847b041a 0x1ec12d83790ce2 0x8a41138a4b02de)) (q (w 0x6403882df0432 0x2b5c01740718062 0xca402981a90866 0x116c4ab824f0272) (w 0xc2c150830f08c6 0x7ac09788a905be 0xc2c42b81ed1502 0xbe06782df00e2)))) (q (q (q (w 0x14e4e083ef0e4d 0x8a038c463141d 0x3a40ac40798aca 0x1f621487fe80f7) (w 0x21ea03fc8b30045 0x3044bd85170752 0xa8c042c941019e 0x8bc04240938182)) (q (w 0x21606082e90126 0x2142b7409386da 0xd0c48d830a810b 0x33c04282290126) (w 0x106c10b40858182 0x1f0c16d82bf0466 0x18242f385230062 0x212c0ae882e8127))) (q (q (w 0x211400781850246 0x24c42981ed03d6 0x182c4078b03005e 0x6144224093810a) (w 0x4ac11481ed1096 0x2143058093064e 0x28e0bb875a8127 0x121445283fd03a1)) (q (w 0x76404a4005800a 0x102c17f82fd06b6 0x243432887ef0266 0x181c30280930bfe) (w 0x1bf41f783eb07d2 0x20f447687c3015a 0x1e3c41a880d000a 0x234043807701e2))))) (q (q (q (q (w 0x208408c877b0146 0x109c4cb82c708be 0x48c417810f0eb6 0x1fba002c907010a) (w 0xafc16382db05fe 0x179c32882750466 0x1de04286090c0a 0xdcc460875d0311)) (q (w 0x48417f865905c6 0x1dec10c810b08c6 0x148c07881590426 0x21416d87ef058e) (w 0x95c3288605058a 0x148c109821905fe 0x21416d87ef058e 0xb0a046c943010f))) (q (q (w 0x1dc0524087810e 0x1f0c0dd890708c6 0x84c10c80f1011a 0x148c10b8523010e) (w 0x160028aac80ef 0x117c1fe81e31041 0x28c03b8907013a 0x117c410408785c2)) (q (w 0x1de03b8907015a 0x5e43f782270e41 0x7c072874102f6 0x28c11a86df0042) (w 0x9643e1807702de 0x53c109824104aa 0x148c04382bf042e 0x28dc3bd4005800a)))) (q (q (q (w 0x12b43974005800a 0x1f8c1f683ef0fde 0x23cc0f8407788be 0x1cba043c085121a) (w 0x5c430d406380c6 0x5bc01985f8811b 0x1c3a049c4630067 0x89c56f409587f2)) (q (w 0x76411b803c8147 0x2961518992807b 0x8a054c2450045 0x92c01140bb8492) (w 0x3062bc8022817b 0x8a065c57b0045 0x11d401140d78ac6 0x3ce2a7847a81d3))) (q (q (w 0x8a07bc0850601 0x153c1df410b875e 0x4561db8022821b 0x14ca090c3b50045) (w 0x2142d44125810a 0x4be042846a825b 0x24fa099c5770045 0x153c23c4139810a)) (q (w 0x52604289ae8283 0x19820a5c08510dd 0x21437d4167810a 0x5c604283ca82d7) (w 0x8a0bcc0850dfd 0x2144e0417b9472 0x6260428aa4830b 0x15f20cac9f50045)))))))) (q (q (q (q (q (q (q (w 0x2143114199810a 0x69604285ea833f 0x8a0d6c08508a1 0x27f401141b9953a) (w 0x72e57e8022838b 0x217a0e7c54f09c5 0xe9401141d9810a 0x206042808083bb)) (q (w 0x10ba0f1c0850705 0x289c01141e7810a 0x7c62b5802283d3 0x31a0fdc0850741) (w 0x44401140c7810a 0x7f625980228223 0x2862102c08512d9 0x214521420d810a))) (q (q (w 0x87e36e8022842f 0x8a0a6c0850299 0x2140f2413f827e 0x88e042887083cb) (w 0x8a0b1c08502c5 0x2141d3416d82da 0x4e0428012845f 0x8a061c0850185)) (q (w 0x2141d84235853a 0x7e62a781f88483 0x342121c3450045 0xfcc01140d1810a) (w 0x92604283d2848b 0x8a125c32d0045 0xacc011424f88b2 0x95e2a783c084a7)))) (q (q (q (w 0x15a02dc05b0045 0x2140294057810a 0x2161d9802280a7 0x8a12ec4ad0045) (w 0x1dc01140df81be 0x8e54d802280ef 0x20ba133c9e10ff5 0xcec414426987da)) (q (w 0x1ef428487be84db 0x1d540bb877484e7 0x6a4113830a850b 0x1872147c0a50546) (w 0xbc3e2403b8076 0xa5645187ae8523 0x221a0b4c66502d1 0x64c3d7429d8136))) (q (q (w 0xace11389a88327 0x89c3c842bd8896 0x1d8c150897f0583 0x1cac0c5870b02ee) (w 0x1eba162c749030e 0xb163a482c5031a 0x2c744b082c10f5d 0x13c04c816f01ca)) (q (w 0xb140b7806f00ea 0xa740b780ee80df 0x1be16287b300de 0x25c09d80b911cd) (w 0x13c0b78b1d01ce 0xa843d78961058a 0x291458e407580de 0x5bc15087af12c2))))) (q (q (q (q (w 0x312037c06f058a 0x39c04d80750f66 0x1be162816f00de 0xb9c3d7816912c1) (w 0x1bc01482c502de 0x3844588b1c80eb 0xb140b7866502ca 0xa603a806f0052)) (q (w 0xa4037c9610529 0x5bc4614029858a 0x1c2c0c982a1058a 0x118c03740298052) (w 0x25e2014c029058a 0x5f43d7876305ce 0xa439582c50322 0x63c160870a80df))) (q (q (w 0xa439581910f5e 0x3a411d406f80de 0x25e21281a480eb 0x1d6a04dc38d03e5) (w 0x13cc09640b9913a 0x1c00588c4818b 0x3864ac844a8017 0xfb417d40e586ea)) (q (w 0x4ee0c086e881cf 0xbcc0f089c504dd 0x5ac2f3898103ca 0x59611b81710c8a) (w 0x16fc19284c100f9 0x5a60f680f280fb 0x1d220c0c8c9025d 0x24bc213875d026a)))) (q (q (q (w 0x4d60b8820d083e 0x5a609581690e99 0x1fc20c7c4b91341 0x15a0c8c3f51336) (w 0x1db202bc65b0dd6 0x404345419391de 0x156c21841e590c2 0xf0c04580d30442)) (q (w 0x9bc05f800e84df 0x21ea137c08b063a 0xf0c04580d30502 0x1a4c50d81dc81a7) (w 0x9bc08680d3017e 0x2fe1e1808b063a 0x1a4069c29701dd 0xd4327824e80d3))) (q (q (w 0x112c2df80691642 0xb4069403593de 0xf441958003006a 0x27bc045810d0772) (w 0x122016c0bf0786 0x98c3278143026e 0x6ac02d80a9049e 0x193c0ee40358062)) (q (w 0x85459086ad04f2 0xb4071803500d6 0xee41e783d103e6 0x112c2df808b021a) (w 0x223405f83c313de 0xd5c0bc402d875a 0x1260c187ea806b 0x1f1a02dc74710a5)))))) (q (q (q (q (q (w 0xee2034c19107ea 0x2fe04583ad0402 0x1a5409783ed02e5 0x218c3f740d38c0a) (w 0x34e06983ed01c7 0x7cc1bb85450b22 0x27454a82290e1e 0x64067811b0a2a)) (q (w 0xee41e780bf12de 0x22c06c83ad10d2 0x193c09f4137805a 0x21542a2849f0287) (w 0x22a40f9844b1542 0x4dc28a80210006 0x43401680d9017e 0x39205fc08b075a))) (q (q (w 0x2152072c0210a2a 0x188209bc0030286 0x3bc0b781a107da 0x5ec0f482330f32) (w 0x51c27b40ef84ba 0xddc033806b01a6 0x3bc26c81f30b5a 0x4a4225825d044e)) (q (w 0x130424f81370236 0x112c55088a504ba 0x2fc072826106ea 0x43419583d1079e) (w 0x741d688690772 0x6406a80030042 0xb4045809d01b2 0x760678a370786)))) (q (q (q (w 0xe04366869b0d71 0xd9401381d08043 0x21744d540278062 0xb60ba80ad029a) (w 0xf82033c1a90149 0xde41258141082e 0x1b343ba88950476 0x1df443586990bd2)) (q (w 0x8643bb8877019a 0x2941858909034e 0x1d9429182a705b6 0xb6c1af828e80d7) (w 0x1dd408b86ec8117 0x1dcc28586b70492 0x5a415d40a58efa 0x1dd4048823b0dda))) (q (q (w 0x21dc3be80a50d6e 0x242406682190eee 0x23403382a30616 0x1d94035808b05b6) (w 0x1ae0088b1880cf 0x83410283950395 0x107c576838e8117 0x22e1ff80f10116)) (q (w 0x2363f980ad0561 0x85401383ed1019 0x8f43f940918452 0x8a419385130122) (w 0x1da2048c4c3019e 0x154c0fe40a58776 0x298437e856701e2 0x1d3c44486d105ca))))) (q (q (q (q (w 0x1a0c33e87c91022 0x79420f8425084e 0x2b40ed8183047e 0x117c3b487f70fe6) (w 0x1f7c446846308b6 0xc6c18b83150122 0x12c06740918632 0x1bf43e4874f01e2)) (q (w 0x2444008965142e 0x1a0c444845b0fee 0x117c3f980ad047e 0x1d3c45187308123) (w 0x60c0bb817d0fbe 0xa8c0db40918122 0x2460488a3a817f 0x33618c831b12e9))) (q (q (w 0x34e18c8317073d 0x29206aca370f2d 0xd3c3fb40918122 0x144433187c901a6) (w 0x24345c281bb0ed2 0xac4341867d0c7a 0x1fcc10d8769015a 0x1da2052c5110752)) (q (w 0xc5c069840d145e 0x2943cb40d38632 0x5040998594814b 0x13425d839b065e) (w 0xa24406859703da 0x1a1c5a582290fbe 0x244189879703da 0xcba026c0a50506)))) (q (q (q (w 0x165c06cc4bb161a 0x39618980a50506 0x1d3c11689b70fed 0x288c40881a303c2) (w 0x1f7c11482f90622 0xc5c072880d0512 0x1343e480a50506 0x139c372881081df)) (q (w 0x1d3c114893b05d2 0x2424188816f0346 0x203414487df0452 0x29414185110122) (w 0x3941bb804d0f92 0x156c3fb40e581de 0x784173874f045a 0x1f2428883170426))) (q (q (w 0x9fc11488111212 0xa34143880d0fbe 0x29414180e50e62 0x2b40f240a5809a) (w 0x1c440bf87f70fe6 0x1da422d845f0fbe 0x249c1b882290456 0x2941c284fb059e)) (q (w 0x1343e48319062e 0x6ec452404d8f2e 0x58c35481e10926 0xc6c18b831502d6) (w 0x1ff402688010a1a 0x1e5a026c7970122 0x2b401a40919606 0x2443f980d50ed2))))))) (q (q (q (q (q (q (w 0x1ff42858319062a 0x1da2048c04d100a 0x118c51540a5811a 0x34c487808c81cb) (w 0x1424515880081df 0x436048804d100a 0x1fdc33e890d01a5 0x740908115011a)) (q (w 0x1fdc22f80ee822b 0x1e420e810d0112 0x94c0728769022a 0x3a43a685070d42) (w 0x142440080910f2e 0x1b54066804d100a 0x243c30e407982f2 0x1da43fb87f3011a))) (q (q (w 0xc5c08c812307ce 0x1564119866b01e2 0xc6c36a809100ea 0x5e428488010632) (w 0x1e43e4804d100a 0xb8c5a740898f2e 0xafc04486a1086e 0x1d409585590466)) (q (w 0x200403c87c903da 0xc6c36a81790a12 0x24402688050632 0x28dc052404d8f2e) (w 0x1a043cb8091047a 0x2bec398404d809a 0x1e602687b107de 0x2261f680c11019)))) (q (q (q (w 0x2241f680791019 0x2263cb8b030fe6 0xc6418d815f02e1 0x28943cb408d8112) (w 0xfbc4068731053e 0x1fcc15883ed013a 0x3f2048c04d0f62 0x284440240a58596)) (q (w 0x1ff428688010a16 0x1e412d809e819b 0xfb4050880d0e62 0x33422f87f30562) (w 0x1343d880d50ed2 0x34c11787c880f3 0x116c13e87f70506 0x1f7c06a87690306))) (q (q (w 0x33402687b10062 0x243436885590466 0x1e4341867d0cb6 0x200404483190636) (w 0x1e63fe87970a1a 0x10943e481971021 0x1fdc3f981e508a6 0x274066845b08be)) (q (w 0x2014400879700f2 0xc5c18a850b0a1a 0x3543b481830632 0x1343d880310fbe) (w 0x1e604481410ffa 0x5ac11986a91131 0x2d743e4409f811a 0x76410b82ad0506))))) (q (q (q (q (w 0x2343ef87690306 0x5ac35484930376 0x1343d8803101aa 0x1ff418a831b00f2) (w 0x7840b18800811b 0x1e5c10a820f0a3a 0x124c0dd808d0432 0xc540b581850d52)) (q (w 0x1da40c1831b062e 0x1ec401887df01aa 0x27403c87fd009a 0xc543fe8079013e) (w 0x1e602687b10636 0x130c046c0f30df1 0x1e5c02687b10112 0x2c0c048409f80f2))) (q (q (w 0x8cc2ac86d50d02 0x1e5c04483190636 0x263407b408980f2 0x47c35040a18cb6) (w 0x1a0c04889630192 0x23b45af82830142 0x3543b481830112 0x1ec40e380310fbe)) (q (w 0x1e43cb8521009a 0x2b3a026c09f1002 0x14640e64079838e 0x11c02281448113) (w 0x11e1708baa808b 0x9040a4856715a5 0x27e0f68aac8123 0xaa445089c70c7d)))) (q (q (q (w 0x336085832e8193 0x19ea069c00d0015 0x29d206ac18501ea 0xfac01b80fb002e) (w 0xe7409c8185006a 0x11c2b040e5809a 0x65443d40ef8586 0x69c05140fd88be)) (q (w 0x9c447281588147 0x43637c80ce8217 0x4560cc826b07b9 0x2962dc88cd0149) (w 0x178a043c0870c0d 0x1341914117809a 0x46e02688f68233 0x176a08fc04d0bb1))) (q (q (w 0x1340c44121809a 0x4a602686da8247 0x1382095c04d0d91 0x13401c4133809a) (w 0x4e02680128073 0x6c209bc04d0bb9 0x1340004143809a 0x13602680608003)) (q (w 0x6a030c0f102b1 0x117c09f41458552 0x2c60a780b0827f 0x100a009c1770025) (w 0x16fc07041478a36 0x2b433f86fc81c3 0x248405682728293 0x1efc108870a829b)))))) (q (q (q (q (q (w 0x58e11380ce82bf 0x7bc28389250281 0x5de0f6885682eb 0xa942ca818f0b05) (w 0x17602e81ae82f7 0x4b616881ff0259 0x28dc2f782b30c35 0x5f606780db02de)) (q (w 0x5fe1dd88a30c35 0x5fe0bf83bb0a55 0x5fe0bf83bb0e1d 0x1d92024c0490eed) (w 0x1fc20c4c7c70306 0x2220c7c77d0306 0x714007419183da 0x40420e87f8832f))) (q (q (w 0x18dc32282b901e2 0x118c35f80ad04ea 0x78437981bb1376 0x8dc007831d0d26) (w 0x99446c88e7032e 0x22604481f68343 0x2240d0823d0035 0x2932044c69304ca)) (q (w 0x1eca0d0c2b71196 0x3c3498089021a 0x436349810c8113 0xb8c518819102a1) (w 0x8f41f688be82a3 0x3c0868151101e 0x1f20a8c0890d26 0xf8a0aec15d03a6)))) (q (q (q (w 0xfb411188bf013a 0xc7440789730ad2 0x37459484aa8347 0x1a4c09f815d0346) (w 0x82c1ba86e7090a 0x10a425084a30376 0x3c3498191039a 0x233c08688e70112)) (q (w 0x147c0a888d5069e 0x10940c08a4c8113 0x233c45f817f0202 0x156c22f8377071a) (w 0x7b446c890703e6 0xd1c46986bd11aa 0x3c51b86bf0112 0x45a044c197019e))) (q (q (w 0xe405580a701fe 0x69409c815b0846 0x2a06ec1790c16 0x3740b7813b0566) (w 0x117c1bb88cf117e 0x1a7448381f308b6 0x3c51b86bf0d46 0x832005c089019e)) (q (w 0x203a06ec15308ce 0x25c1f6881306fe 0x22fc1f7873301ba 0x116c22f8377119e) (w 0x224005890703e6 0x3c51b86bf032e 0x19bc3df400b819e 0x25e2df8b0a8113))))) (q (q (q (q (w 0x3761768a8304ed 0x3be0e482e101dd 0x112c37b822707ed 0x4c609880ce821b) (w 0x35a09dc1630611 0xf220a8c25f04aa 0x41c37341538442 0x1d543cf8acb0212)) (q (w 0x242c49e891d031a 0xb9c083c16f0fd2 0x5bc150813a8213 0x1cea084c1070212) (w 0x4260bf810902fa 0xa140c581310e35 0x4c60848755020e 0x4c437380b300e1))) (q (q (w 0x1c6c0c3873b13ba 0x1d5414281070316 0x62c38d82bd0212 0x5bc08381090eaa) (w 0x211415384ea80e3 0x674226881b07da 0x4260ce85748167 0x206c1f6825d1089)) (q (w 0x2c5c3aa41318786 0x2dc1f680f5108a 0x2b4038802f09be 0x2cc3ba80310f7a) (w 0x206c4148131073a 0x27ec3aa413b8786 0xccc26f84270506 0x1f5411b81011206)))) (q (q (q (w 0x20a4098839d0276 0xf0c40d80ad00e2 0x2cc3ba80310f7a 0xb4406281188167) (w 0xfac14984f10c82 0x9d41f681d507d2 0x182447985e716ca 0x2ca062c2370c0e)) (q (w 0x5413a40b3875a 0x2b43028635142a 0x3ee07d81848233 0x5600a80170331) (w 0x1652098c23704e9 0x1fd409dc2991366 0x57622f80190036 0x21ea0b1c4630e4d))) (q (q (w 0x5f622f86190b02 0x1cd41ce88ff02c5 0x255c33c418188be 0x5e4078868f0302) (w 0x21ec0be8595041a 0x60622f87350e6e 0x19d407b852d025d 0x1a2413f865b0d2a)) (q (w 0x186439388ff0d22 0x21ec0be85950506 0x1cbc031873708be 0xcc19080b681ef) (w 0x21ec07b81010062 0x3de393873708be 0x142406781770ced 0x3dc13f86790cea))))))))) (q (q (q (q (q (q (q (q (w 0x165430c818108c6 0x1cdc1ce887b02fa 0x107c22d845f0e6a 0x117c43d86191232) (w 0x107c0f18162825f 0x1cb443d86191232 0x18a0b1c45f0e6a 0x6f40e54177843e)) (q (w 0x2bba0c0c45f12ae 0x61e22f887b02fa 0xe54085823300fd 0x1c9c19080f70202) (w 0x58c396841f0506 0x5dc2ca89190302 0x21ec30c817d025e 0x61c395873708be))) (q (q (w 0x103c0a8407f88c6 0x165448c812f00fe 0x117c43d861902fa 0x1a3c04e81fa80ff) (w 0x40447f82cd1206 0x3dc09d867881ef 0x21ec01880630e5e 0xe7403f84250e66)) (q (w 0x118c39387370e6a 0x255c2ca410b88be 0x3c41c8845f10f6 0x3d439289030cf2) (w 0x109439a839d016e 0x117c085832100fe 0x42e23187270e6e 0x118c085803300c5)))) (q (q (q (w 0x10b2019c45f10f6 0x14c06a80f112ae 0x30c33c80fd0642 0x1fc39b87350e4e) (w 0x118c22f887b0066 0x21ec019819480a7 0x149c09540d588be 0x23cc091812d098e)) (q (w 0x89430383550c8a 0xc8408089650e02 0xfac1f487390e4e 0x118c39584250e6a) (w 0x1fc39b889101aa 0x14e029845f0066 0xe542ca8349016d 0x1c9c19081cb0182))) (q (q (w 0x19e407e887b084a 0x1cdc019845f00a6 0x18a019c46300fe 0x117c43d80330126) (w 0x57443d403388b6 0xce01983ef08be 0x14e4ab88bb0b29 0x18e0f6837910fd)) (q (w 0x90a03fc0f100a5 0xa443d74093883e 0x3f6126800e81ab 0x16fc050828311f2) (w 0x1f8c11081c70066 0x117c00c801b0fea 0x23e45d280fc8217 0x2844308283112e))))) (q (q (q (q (w 0x71c498800908be 0x2862df80330896 0x112c050809d00f1 0x4840d98a2080f3) (w 0x70c04f866d01e6 0x3c444b8339002e 0x259401a80fb006e 0x23c40568a150dfa)) (q (w 0x59c242844b00f2 0x117c0bc860b02d6 0x42c13488ef073a 0x116c231844b02ce) (w 0x964022863e802f 0x116c4528bd70462 0x286c12d80590c16 0x24c45ae8179013a))) (q (q (w 0x80c5128b5f0d5a 0x112c2df829f038e 0x1f3a01ac0170066 0x15542a98237073a) (w 0x13bc08d865d066a 0x26842ca84a30ace 0xcc1bf82a50c3e 0x1b4412b814b0d8a)) (q (w 0x49203cc45f02e2 0x128c2b382b508ca 0x187c4d0859509d2 0xcc1bf82a500f2) (w 0xfac1f4814b0d8a 0x640c281550336 0x14c317807988be 0xd4242818501e2)))) (q (q (q (w 0x56a050c45b002e 0x182c0f3861d0f42 0x77a07ec1790d1e 0x3c40ab81550096) (w 0x5e430584c301fa 0x2b43c080ab014e 0x3f61a584068097 0x45c08f8039009a)) (q (w 0xfac02587bd08aa 0x29c05584150f02 0x95c05083d9015a 0x5e4347844b08b6) (w 0xd400c81710da2 0xbc401e403588be 0x96c5af403d96ca 0xcc225829f15f6))) (q (q (w 0x28603187648097 0x1db43b28ab907c9 0x117c23181710da2 0x14a085c0330912) (w 0x22e22f876d0116 0x122402587630216 0x5e00b8463006a 0x39a01ac2a5090d)) (q (w 0x5d4208404b88be 0x71c25080f301cf 0xf7a085c0330b7e 0x5c025c4630096) (w 0x260c180088243 0x62402981690239 0xa40568091046e 0xcc22581210012)))))) (q (q (q (q (q (w 0x118c22d8917073a 0x2622f801705f6 0x112090c3ed07bd 0x289402c829b0132) (w 0xcc14f81c7124a 0x119c07e8038808b 0x45c352833500b3 0x41404880af0266)) (q (w 0x59426682370206 0x62402580450052 0x243af876700d6 0x116c12b8917073a) (w 0x5e40b8868f0da2 0x1214019844b0b7e 0xbec231870f09ee 0x4a2004c45f002e))) (q (q (w 0x12c402e86510232 0x5e166823713e6 0x117c00d82af07a9 0x24c407340458066) (w 0x16fc019844b038e 0x225a025c44b011a 0xfb4002405d88be 0x64225805d03da)) (q (w 0x2da046c45f0096 0x2be078810f0172 0x1d6c0b980f5016d 0x91c057804716ce) (w 0xe7440780050ac2 0x23c413483ed015a 0x117c00c845b0896 0x234079874d008f)))) (q (q (q (w 0x236025805d0896 0x12341f685091089 0x20d402680b6815f 0xfac056839d0202) (w 0x514478826907da 0x116c24284c30a1e 0x24046804b08be 0x288430440b98a4a)) (q (w 0x2b4073c23712ca 0x117c0a288f104d2 0x40e2df8a8c81fb 0x116c05c80f301f9) (w 0x10205cc08d0096 0x3f411b839d08da 0x117c0a288f104d2 0x12c22d84c301fb))) (q (q (w 0x51405c80af011a 0x12e004845f011a 0x26c2046c1c713d9 0x3fc32e898b066a) (w 0x10941a980b70236 0x16543ee817b0ace 0x121401982a506fe 0xe7405687d10f96)) (q (w 0x130c22d87cf0f5a 0x117c00c83eb07d2 0x112c025808d00c6 0xb34224833680c7) (w 0x1f142b384250173 0xcc152837f0b2a 0x116c3db87af0f7e 0x2882082c62f011a))))) (q (q (q (q (w 0x2594020860908da 0x43e11b80ad073a 0x20c41a980170071 0x1e24019837f02f6) (w 0x1f9441587f9104a 0x6422d8105021e 0x18bc261845f011a 0x41654183c6802f)) (q (w 0x18f42f6803d0961 0x5c031403d8cb6 0x5e22580090096 0x2da031c62f04e5) (w 0x14c1bf80f109be 0x117c00c839d0066 0x44c44780b68233 0x464284805301e2))) (q (q (w 0x1d3422d862f00ca 0x5c03180ad01e6 0x12c0468019073a 0x14e22f844b0012) (w 0x16fc0298ad104d9 0x12c00b80f308b6 0x39c13640538012 0x642318273029a)) (q (w 0x2b44031c0f308be 0x23400b80f300a6 0x2422585bf0096 0x117c0c9801788b6) (w 0x118c050404b88c6 0x80c0a340538896 0x2e2046c033053e 0x16541c7877d0ace)))) (q (q (q (w 0x2401982a506fe 0x1ddc244876708b6 0x12c02984630c5e 0x2b444904053802e) (w 0x5c025805301e6 0x5e00484630b7e 0x112c103811d013d 0xae2025c463002e)) (q (w 0x28840f080538c8e 0x8dc020846d09ca 0xa41ce8101015a 0x62422d810b122e) (w 0x112c2df84c30096 0x34c22f82fb0066 0x3ba025c01708c6 0x112c09e80e1118e))) (q (q (w 0x28842678052813f 0x40401282370c3a 0xa4056809f0312 0x116c085874d122e) (w 0x12c48580f30a12 0x24019844b07be 0x1c3c27b845f05f6 0x96231801701a6)) (q (w 0x142402484b500bd 0x112c012804b1216 0x118c00b870f0012 0xbec2318120804b) (w 0x5ea025c45f002e 0x102401f898b06a6 0x119c1f483eb080e 0x117c17d839d0066))))))) (q (q (q (q (q (q (w 0xbec26686d50d1e 0x23401484c308be 0x8240d040298066 0xb341b481e10882) (w 0x63c1c7817b09ca 0x11b41d181050132 0x1224025862f0052 0xbec0b785bf08b6)) (q (w 0x1dc406984f708be 0x943b3806b0312 0x118c00b80330896 0x1cc02781f48053) (w 0x2484115838d0426 0x943b3806b0052 0x5c0b784f70e1e 0x112c2df84630012))) (q (q (w 0x117c02280188013 0x962088032802f 0x1262014c0ad0261 0xcc01fc2a501b2) (w 0x12e2df88b4808b 0x13e01987cb0821 0x111c019830311a9 0x1fe420840538066)) (q (w 0x3dc1cc405f8066 0x117c21283030d7e 0x13c019844708c6 0x5c22d805f073a) (w 0x504283804b00a6 0x12a027c44b0012 0x75a025c0090282 0xfb402d877b015a)))) (q (q (q (w 0x174134805391e2 0x5c231845b08be 0x112c00481410a0e 0x242025c04b009e) (w 0x2b40a480410916 0xe7441f87c5046e 0x15c3d740418202 0x23fc05686910d12)) (q (w 0x24020842503ae 0x1392020c39d0986 0x16fc003800d0016 0x1c01f804a800f) (w 0x240a08a1f0a0e 0x112c11d80330896 0x92006c0090282 0x31a012c507000e))) (q (q (w 0x1dec41e850b015a 0xfe47883ed091a 0x117c02e804b84d2 0x141c00b845b08c6) (w 0x240a0800d004a 0x134108404f8896 0xcc407f811f026e 0x61407d81390672)) (q (w 0x2b434a868107ba 0x1e0c3d6814b02f2 0x1f5c44287d30fa2 0x10202bc39d0eca) (w 0x141c00b802506fe 0xcc22580090282 0x142c55c82408083 0x1dcc3b18777046e))))) (q (q (q (q (w 0xe7401284630082 0x504283800d002e 0x15c019844b0012 0x94283801708c6) (w 0x112c0048141001a 0x16044184041809e 0x59c141803d0b2a 0x1edc20a850b0086)) (q (w 0x209441387cf1056 0x13c02087e50ede 0x116c23184c308be 0x240a0800d004a) (w 0x504225823b0896 0x8cc155400d8012 0x6c1f688450996 0x47a01ec03308be))) (q (q (w 0x27b2020c0a70156 0xcc14f859700aa 0xf5c5328afa809f 0x2ac08b40558066) (w 0x3940f38039014e 0x244421280f68073 0xfb441e85970bfa 0x209c49487d3052e)) (q (w 0x6c01987730fce 0x274071405f88be 0x6c13483ed007a 0x5c436881790c16) (w 0x149402f803d88be 0x34004845b08c6 0x20a426f81e280d7 0x154237893505aa)))) (q (q (q (w 0x1b4400d804f0bfa 0x117c0b586a902e2 0x118c02f806b009f 0x24006852508b6) (w 0x1c8c26f80f680ab 0xfb4422857f0f52 0x236c3c287a9073a 0x17c02a850d11a2)) (q (w 0x6c292800d0012 0x156231845b08be 0x5e401c868f08a9 0x2740308aac80bf) (w 0xcc00b83d503d6 0x182c231845f0eda 0x117c175801782f2 0x1b7c0f5800480c3))) (q (q (w 0x10ec005867080d7 0x2d41f6806b15f6 0x1840a9803307aa 0x2402a844b08be) (w 0x16fc456400b801a 0x1dec44987ee80ab 0x116c02e88f104d2 0x117c00c83ed08c6)) (q (w 0x8542a2836e80c3 0x18415281d10b2e 0x240bc860b0b7e 0x2c00180330896) (w 0x243b0844a8007 0x6aa039c00d03ea 0xa9407680eb0132 0x1cc4708055003e)))))) (q (q (q (q (q (w 0x16fc03082130456 0x182c00580330896 0xc0fa846302f2 0x14344224003801a) (w 0x14343de401f907a 0x15646d842b015a 0xfb4391857f003d 0x1ea446d805503ae)) (q (w 0x643c2845b08c6 0x34004800308be 0x1fc0ac40038016 0x392030c1790c16) (w 0x1dcc3c588270856 0x2041a5811a80e7 0x78400a80fb023e 0x2b450a839d08aa))) (q (q (w 0x9a400288450f1e 0x1a3c305801911e2 0x5c4368825702f2 0xaac22a8000800b) (w 0x29c05587810f7a 0x1841ec8415015a 0x117c00c844b000a 0x1b440bc868f0552)) (q (w 0x1dea000c45b02e2 0x400ac4890116 0x641f683e907d6 0x118c039846308be) (w 0xc005801908b6 0x6006845f0012 0x109403fc07f016d 0xfb400f857f0e46)))) (q (q (q (w 0x118c02a88db0006 0x3422d87a9073a 0x2c00c80090002 0x40402f400188be) (w 0x209c49488370fa6 0xf2001c7730f16 0x95c00d8003009e 0x116c23181710da2)) (q (w 0x34004800101f2 0x22c244400388be 0x2d41f6806b00c2 0x54c23183d5013a) (w 0x5c22f80330896 0x407c844b0006 0xe5a001c00d0012 0x1564128803706c2))) (q (q (w 0x285437e8029037e 0x2240fc400b846e 0x5e07c81710da2 0x1ef43f488930fa9) (w 0x1e04020401f9052 0x78c063804d08aa 0x95c1ce8057099a 0x117c00c807308de)) (q (w 0x1f3c00587b6806f 0x7c23780370f12 0x1a3c305814b0b7e 0x95c0b3863d02f2) (w 0x6403981710da2 0x116c00b846301f2 0x2400680010006 0x13343b2400b88be))))) (q (q (q (q (w 0x642448763126a 0x2a00bc46308be 0x118c039801707d6 0x3e40b886d108b6) (w 0x6400680090002 0x182005c45f0006 0xf6c0304017815a 0x5ac35485910946)) (q (w 0x1edc2b38b40803f 0x1400b82f5003e 0x640b886d10896 0x54002c45b08be) (w 0x2c1f683e907d6 0x117c00c845b00e6 0x118c006800101f2 0x112a000c0090006))) (q (q (w 0xe0048141004a 0xcc1f68afb07bd 0x67c2b3845f05f6 0x245c45e839d08de) (w 0xc083845b08c6 0x117c00082fb0012 0x143401280708007 0x5042258463117a)) (q (w 0xe00180010012 0x24404e80350065 0x622005c39d046e 0x245c090800b0476) (w 0x50422584f708b6 0xc03782fb02de 0x118c22f80090002 0x142c04d80488017)))) (q (q (q (w 0x2c231817f117a 0x162005c0010012 0xcc40088455022e 0x6cc11c81150312) (w 0x95c1ce82ab099a 0x1c3c237845b122e 0x1bc17d844b117a 0x400581070006)) (q (w 0x1b440bc868f0d02 0x118c22f800902e2 0x143423188bc8007 0x2400581070006) (w 0xc447840018002 0x2da001c45f0002 0x2b403d8009925e 0xc400c839d0006))) (q (q (w 0xe058845f0002 0x1edc20a807b0f9d 0x2d2c22d80b10006 0x117c45180bf0452) (w 0x2e00080310066 0x55401c803b01a1 0x6d40bc868f0f5a 0x361ce81710da2)) (q (w 0x6d400680ad01c9 0xe740b886d104ae 0x1a540af400d8032 0xa2c07e86890146) (w 0x641ce8033084e 0x46000803108be 0x1eb400888a30e91 0x4600080310066)))))))) (q (q (q (q (q (w 0x43c45180b10011 0xe740198011015a 0x117c00080310032 0x7cc4a381ce8013) (w 0x422f802f03da 0x20c41bf80fc8023 0x1054019875302c2 0x1edc3e7823708be)) (q (w 0x2445180010062 0x130c00080330022 0x252004c45b0016 0x4004816f0566) (w 0x14c44b4009829e 0x31437e400b8032 0x1edc20a87cf1062 0x1d740058789104a))) (q (q (w 0xa844bd81b705d2 0xc400c82ef01b6 0x228c058814f08be 0xcc23080010066) (w 0x18c032400b8002 0x9a2008c0010062 0x44006841500f2 0x2424280310032)) (q (w 0x36005845f0002 0x460008031008d 0x1efc06a80210e15 0x1fa00ac03105de) (w 0xe740088015015a 0x2cc22f80310032 0xc2c10c8575034e 0x401982a105b6)))) (q (q (q (w 0x1c5c1c081a48023 0x69c008826d1056 0xbc3ae80330aea 0xcc451845f0002) (w 0x1d34005800d0002 0x43422d800901e6 0x33c0a780010066 0x105406487ce8013)) (q (w 0x228c4bd8003058e 0x25c0038a1f008a 0x117c4ec81e10062 0x5040008229029e) (w 0xe019844b0012 0x14410a80270381 0x8a42df897b05d2 0xc003c0330896))) (q (q (w 0x26a2001c0010012 0xcc2258229034e 0x14ac22d80028017 0x53c00088a30016) (w 0x4d420a40038066 0x40188019030a 0x1eea005c0b108be 0xa2006c7bf0a16)) (q (w 0x19142f382b912ce 0x1bf411b86070c12 0x2c40058885001a 0x401880190b7e) (w 0x117c001844b0012 0x116c01980011146 0x2e08680328007 0xcc22584610001))))) (q (q (q (w 0xcf41f48004801b 0x3e403981a507da 0x3422581410476 0x240a7800b0006) (w 0x117c00080310032 0x14451875c800b 0x2c001845f005e 0x116c0198001029e)) (q (w 0xfb41bf877a8007 0x8dc21382670efa 0x1d8c3b28745073a 0x117c01880190ede) (w 0xcc00088a30006 0x23ba002c45b08c6 0xc018801900ce 0x400282a90896))) (q (q (w 0x9ea000c46308be 0xcc0e382970152 0x4c3a440038002 0x10543dc87810f5a) (w 0x2c400d8185015a 0x1c0c12e87da800b 0x2622f80010066 0x1d6a006c45f11e1)) (q (w 0x20d40a1401187da 0xa240d781ad0366 0xb41658427014a 0x18142ff86510022) (w 0x3405686fd0c0e 0x36058845f0036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1826931),(1,127008559784111),(2,539806541522783718838288777247),(3,8892384612299612627130),(4,14966800442),(5,122608499802145),(6,337597164637979322588183704556811642470431),(12,14362787926),(13,14362820694),(14,1728663),(17,129208120131698),(21,138554371612849),(22,26296534919090934823247901),(24,1581239),(25,1826968),(31,41210936217154370778870536928462594080),(33,272366455864320430717473644566),(37,41210936217155580885389895499745026080),(45,138555109851260),(46,136354408644666),(52,1135012671697158205),(54,126035128894303908177338399),(58,1058472918575865970),(59,122608432332864),(62,1117024663950090342),(65,16644964585),(66,139104060145778),(67,710615365577330355061098250266),(73,139098757939293),(84,12282388594),(87,9150666053127729176663),(88,981886983817388059),(93,12550824050),(94,12013690994),(96,16712114290),(97,37782990556528776617132063),(99,4058693556219932827670),(101,16980549746),(102,7785444843393597464690),(103,174),(107,134154512908402),(110,1139543210299244701),(111,100615582826610),(116,129208120270962),(129,1085494518957727945),(132,106115422740633),(136,58639839069350577887559794),(144,1116998271308062753),(159,124259780747378),(172,1288047087694594070),(179,3539054),(182,9003006521148272238706),(185,1135043460169924701),(215,1441187618913386528),(220,139103388975218),(226,1597554),(241,33248854650187263668125727),(248,15168151666),(249,208),(270,8486524694388450672815),(282,1099002568859426930),(289,139102986150002),(290,73752518646206060045762674),(295,8338910223695510388850),(302,16711360626),(308,136354072313943),(379,14966718634),(385,12282175635),(403,127005405601927),(444,134705946517679),(490,102816619372694),(522,8043744286519219970071),(539,129758144094347),(540,1035930730847658123),(549,1826990),(635,105563720744993),(643,129207784300683),(664,623994626362167588364314083495),(770,3383583),(807,15705358563),(821,1058448728716075162),(841,124804368777350),(934,127008761045127),(942,138553096110173),(974,11812593834),(1092,3547423),(1093,828762948495417479),(1097,86441553801716306798895135),(1105,12953297049),(1143,136350045757470),(1144,136353804632118),(1151,12765561280206010277919),(1155,1818799),(1158,3416411),(1181,9150670558927857172656),(1213,1085473625686270105),(1291,86441553801710807428620317),(1295,132506923581645),(1397,139104597278907),(1444,7121289990348647784615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2241822 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d4c41782890059 0x117c00d800d0f6e 0xc006c00904ba 0x403b80330896) (w 0x194410c81ae8023 0x7bc30280690f3a 0x193c34981590196 0x222c04e801d01ae)) (q (w 0xc0c06f80a9049e 0x4019845f052e 0xca009c44b0162 0x1dc0088013001a) (w 0xc225400d8002 0x32c01581f28023 0x10dc0f7879d01ae 0x222c349801d0c9e))) (q (q (w 0xc0c06f80a9049e 0xcc2258001052e 0x1f12008c01108be 0x2b406181e30126) (w 0x6c000805d018e 0xa24021401388be 0x1edc20a87cf105e 0x4e22f80130fca)) (q (w 0x1d3408180cd001d 0x3a40118507143e 0xe240f940158002 0xb34036401781ba) (w 0x224c303801700b6 0x714000845f11e2 0x5e22f801b0002 0x5c00fc3ed0fdd)))) (q (q (q (w 0x5ca00bc45f0036 0x243447f80bd0372 0x181c3a68395001e 0x224c07480230a0e) (w 0x117c47880af07da 0x117c00d844b0002 0x5c00f8001038a 0x3e009845f0036)) (q (w 0x224c166806d0c0d 0x422f88f100b6 0x6c00f845f0036 0x3c02e401388be) (w 0x6c134800d0022 0x13e401f400f88be 0x32c11a80850c9e 0x422f824305da))) (q (q (w 0x117c00d800d0026 0x9a4008805d001e 0x972006c45f0036 0x46019800f8002) (w 0x117c00d8121001a 0x23bc00d400d8022 0x36008800d08be 0x8540f882e90a61)) (q (w 0x16fc114897b002a 0x4e00081c50066 0x7c42728b490941 0xa8400085bf01d2) (w 0x4c00280af0066 0x6c019844b1146 0x16006803108be 0xbdc49d84d903e1))))) (q (q (q (q (w 0x16fc114897b000e 0x12c019844b0002 0xc422f801b0012 0x23bc006800b000a) (w 0x16008845f0036 0x12003c8a30065 0x5b4575400588c6 0x422f82e30196)) (q (w 0x1dec50b875a8013 0x9a447883ed1112 0x285a006c01902ce 0x211416b80f5010e) (w 0xfb402d877b0eb6 0x3400c826911e2 0x117c00180150eba 0x240e2807709ee))) (q (q (w 0x2622580050002 0x117c00c80af0019 0x4002800300ea 0x13dc00480038896) (w 0x127c2a281f28013 0xc7c08883270392 0x142df813f05c2 0x3622580010012)) (q (w 0x4440e48083093d 0x12142df82e100fa 0x112c004800d0002 0xcc0078463000a) (w 0x49c1ea84388013 0x19ac06b808f003a 0x4fc05d864f06f2 0x1422580010066)))) (q (q (w 0x3e2318009001b 0x4fc05d82e10439 0x112c004800f0002 0x3040014009800a) (w 0x416d824512f6 0x2c00280330896 0x3400480070012 0x240848009000e)) (w 0x241c22d8033000a 0x19e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h31 h44 h48 h59 h61 h71 h90 h95 h99 h101 h103 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2241822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4093,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2281,Z3456⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨Z634,(R Z1631 u31 31),(R (R Z2802 u86 86) u114 114),Z3886⟩,⟨(R u48 Z786 48),(R u48 Z2031 48),(R u90 Z3004 90),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R u48 Z2330 48),Z3512⟩,⟨Z519,(R u90 Z1432 90),(R (R Z2646 u99 99) u123 123),Z3765⟩,⟨Z660,(R u34 Z1723 34),(R u127 Z2850 127),Z3916⟩,⟨Z814,Z2080,Z3197,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u90 Z1262 90),Z2364,Z3585⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),(R (R Z2699 u84 84) u114 114),Z3823⟩,⟨Z710,(R u44 (R u34 Z1814 34) 44),Z2898,Z3938⟩,⟨(R Z938 u23 23),Z2117,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4047⟩⟩,⟨⟨Z377,(R u90 (R u82 Z1332 82) 90),(R u127 Z2427 127),Z3633⟩,⟨Z593,(R u90 Z1532 90),(R (R Z2750 u101 101) u125 125),Z3858⟩,⟨Z757,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125),(R Z3963 u23 23)⟩,⟨Z1023,(R (R Z2219 u108 108) u123 123),Z3325,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4097,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1095 18),(R Z2299 u61 61),Z3463⟩,⟨(R u65 Z446 65),Z1401,Z2601,Z3733⟩,⟨Z646,(R Z1653 u95 95),(R u63 Z2808 63),(R Z3900 u23 23)⟩,⟨Z791,(R u103 Z2043 103),(R u44 Z3085 44),Z3997⟩⟩,⟨⟨⟨Z172,Z4128,Z172,Z172⟩,Z1217,Z2335,Z3525⟩,⟨Z529,Z1447,Z2654,Z3787⟩,⟨Z670,(R u98 Z1735 98),Z2863,(R Z3922 u23 23)⟩,⟨(R Z825 u112 112),Z2091,(R Z3201 u61 61),(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u101 101),Z4162,(R (R Z244 u71 71) u101 101),(R (R Z244 u71 71) u101 101)⟩,(R u90 Z1268 90),(R Z2377 u112 112),Z3595⟩,⟨Z554,Z1502,Z2704,Z3829⟩,⟨Z720,(R (R Z1850 u99 99) u108 108),(R Z2907 u128 128),Z3944⟩,⟨Z962,(R u44 (R u34 Z2132 34) 44),(R u63 Z3268 63),Z4051⟩⟩,⟨⟨Z398,Z1344,(R u48 Z2450 48),Z3641⟩,⟨(R Z614 u108 108),(R u90 Z1539 90),Z2755,Z3868⟩,⟨(R (R Z774 u71 71) u95 95),(R u98 Z1950 98),Z2966,Z3967⟩,⟨(R Z1046 u23 23),(R u48 (R u44 Z2224 44) 48),Z3335,Z4074⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,(R Z1177 u95 95),Z2309,Z3489⟩,⟨(R u65 Z452 65),Z1413,(R Z2619 u59 59),Z3741⟩,⟨Z651,(R (R Z1657 u95 95) u128 128),(R u127 Z2834 127),Z3904⟩,⟨(R u48 Z796 48),Z2056,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z194,Z4132,Z194,Z194⟩,(R (R Z1234 u84 84) u86 86),(R u48 Z2343 48),Z3560⟩,⟨Z536,Z1464,Z2671,Z3801⟩,⟨Z694,Z1766,Z2875,Z3926⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,(R (R Z3226 u125 125) u128 128),Z4036⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4166,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1277,(R u63 (R u48 Z2392 48) 63),Z3614⟩,⟨Z558,Z1509,(R Z2721 u61 61),Z3835⟩,⟨Z725,(R Z1875 u39 39),Z2922,Z3950⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z2152 98),(R u63 (R u48 Z3272 48) 63),Z4057⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1364 u31 31) u59 59),Z2511,Z3661⟩,⟨Z618,Z1617,Z2768,Z3878⟩,⟨Z778,(R u103 (R (R Z2008 u71 71) u101 101) 103),(R Z2990 u26 26),Z3973⟩,⟨Z1069,(R u44 Z2233 44),Z3351,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R (R Z2326 u101 101) u125 125),Z3496⟩,⟨(R u90 Z497 90),(R u90 Z1424 90),(R (R Z2641 u99 99) u123 123),Z3761⟩,⟨Z656,(R u34 (R u1 Z1668 1) 34),(R u127 Z2843 127),Z3912⟩,⟨Z806,Z2067,(R (R Z3123 u108 108) u128 128),(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,Z2349,Z3575⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z2681,Z3816⟩,⟨Z701,(R u44 (R u34 Z1801 34) 44),Z2884,Z3932⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2112,(R u63 Z3235 63),Z4042⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u90 (R u82 Z1322 82) 90),(R u127 Z2420 127),Z3618⟩,⟨Z564,(R Z1525 u26 26),Z2733,Z3847⟩,⟨(R Z747 u31 31),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨(R u18 Z981 18),(R u44 Z2174 44),Z3318,Z4062⟩⟩,⟨⟨(R u1 Z408 1),Z1381,(R (R Z2538 u81 81) u114 114),Z3703⟩,⟨Z630,(R Z1627 u31 31),Z2781,Z3882⟩,⟨Z782,(R u48 Z2025 48),(R u90 Z2995 90),Z3978⟩,⟨(R u18 Z1077 18),(R u48 (R u44 Z2241 44) 48),Z3412,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4094,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),Z2283,Z3458⟩,⟨(R u65 Z434 65),Z1394,(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨Z637,Z1643,(R (R Z2804 u86 86) u114 114),Z3895⟩,⟨(R u48 Z787 48),(R Z2034 u39 39),(R u90 Z3007 90),Z3985⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z4123,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1202,(R u48 Z2331 48),Z3517⟩,⟨Z522,(R u90 Z1433 90),Z2647,Z3767⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R u127 (R u103 Z2852 103) 127),Z3917⟩,⟨Z815,Z2083,(R Z3198 u61 61),(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4159,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 Z1264 90),Z2365,Z3589⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),Z2700,Z3824⟩,⟨Z711,(R u98 Z1837 98),Z2901,Z3939⟩,⟨(R Z940 u23 23),(R u44 (R u34 Z2119 34) 44),(R u63 Z3265 63),Z4048⟩⟩,⟨⟨Z379,(R u90 Z1337 90),(R u127 (R u103 Z2428 103) 127),Z3635⟩,⟨Z597,(R u90 Z1533 90),(R (R Z2751 u101 101) u125 125),Z3860⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z3964⟩,⟨Z1032,(R (R (R Z2220 u99 99) u108 108) u123 123),Z3327,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1156,(R Z2300 u61 61),Z3465⟩,⟨(R u65 Z447 65),Z1402,Z2606,Z3735⟩,⟨Z647,(R (R Z1654 u95 95) u128 128),(R u63 Z2811 63),Z3901⟩,⟨(R u48 Z792 48),(R u103 Z2044 103),(R u44 Z3087 44),Z4005⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,Z1218,Z2339,Z3547⟩,⟨Z530,Z1452,Z2655,Z3789⟩,⟨Z671,(R u98 Z1736 98),Z2866,Z3923⟩,⟨(R Z827 u112 112),Z2093,Z3220,(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z247,Z4163,Z247,Z247⟩,(R u90 Z1271 90),Z2382,Z3596⟩,⟨Z555,Z1503,Z2706,Z3830⟩,⟨Z722,Z1860,(R Z2909 u128 128),Z3945⟩,⟨Z963,(R u34 Z2137 34),(R u63 Z3269 63),Z4052⟩⟩,⟨⟨Z399,Z1355,(R u48 Z2459 48),Z3642⟩,⟨(R Z615 u108 108),Z1542,Z2756,Z3873⟩,⟨(R (R Z775 u71 71) u95 95),(R u103 (R (R Z2005 u99 99) u101 101) 103),Z2971,Z3968⟩,⟨Z1063,(R u48 (R u44 Z2228 44) 48),Z3337,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4102,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1179 u71 71) u95 95),Z2315,Z3491⟩,⟨Z459,(R Z1420 u26 26),(R Z2620 u59 59),Z3756⟩,⟨Z652,Z1659,(R u127 Z2837 127),Z3905⟩,⟨(R u48 Z797 48),(R Z2063 u112 112),(R (R Z3119 u123 123) u128 128),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4147,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1235,(R u48 Z2344 48),Z3561⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),Z2673,Z3803⟩,⟨Z695,(R Z1768 u39 39),Z2880,Z3927⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,(R (R Z3227 u125 125) u128 128),Z4037⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4167,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1280,(R u63 Z2394 63),Z3615⟩,⟨Z560,Z1510,(R Z2722 u61 61),Z3837⟩,⟨Z726,Z1905,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),(R u63 Z3273 63),Z4059⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1366 u31 31) u59 59),Z2513,Z3670⟩,⟨Z621,Z1618,Z2773,Z3879⟩,⟨Z779,(R u103 (R (R Z2009 u71 71) u99 99) 103),(R Z2991 u26 26),Z3975⟩,⟨(R (R Z1070 u81 81) u86 86),(R u48 (R u44 Z2235 44) 48),Z3384,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,(R (R Z2327 u101 101) u125 125),Z3498⟩,⟨Z498,Z1426,(R Z2642 u123 123),Z3762⟩,⟨Z657,(R u34 (R u1 Z1669 1) 34),(R u127 (R u103 Z2846 103) 127),Z3913⟩,⟨Z808,Z2070,Z3177,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1256 u26 26),Z2361,Z3578⟩,⟨Z544,Z1478,Z2690,Z3817⟩,⟨Z702,(R u34 Z1802 34),Z2885,Z3935⟩,⟨Z917,Z2114,(R u63 Z3244 63),Z4044⟩⟩,⟨⟨Z353,(R u90 (R u82 Z1323 82) 90),(R u127 (R u103 Z2422 103) 127),Z3619⟩,⟨Z565,(R u90 Z1527 90),(R (R Z2747 u101 101) u125 125),Z3848⟩,⟨(R Z748 u31 31),(R u34 Z1912 34),Z2946,Z3959⟩,⟨(R u18 Z983 18),(R u44 Z2179 44),Z3319,Z4063⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z3706⟩,⟨Z631,(R Z1628 u31 31),Z2782,Z3883⟩,⟨Z783,(R u48 Z2026 48),(R u90 Z2998 90),Z3979⟩,⟨(R u18 Z1081 18),(R u48 (R u44 Z2242 44) 48),Z3417,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2285,Z3460⟩,⟨(R u65 Z441 65),Z1399,Z2594,Z3726⟩,⟨Z638,Z1646,(R (R Z2805 u86 86) u114 114),Z3896⟩,⟨Z789,(R u103 Z2040 103),(R u90 Z3010 90),Z3990⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,(R Z1205 u23 23),(R u48 Z2332 48),Z3521⟩,⟨Z524,(R u90 Z1436 90),Z2652,Z3773⟩,⟨Z664,(R u98 Z1730 98),Z2859,Z3918⟩,⟨Z817,Z2086,(R Z3199 u61 61),(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4160,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 Z1265 90),Z2374,Z3591⟩,⟨Z550,(R (R Z1499 u95 95) u125 125),Z2701,Z3826⟩,⟨Z718,(R u98 Z1838 98),Z2904,Z3940⟩,⟨Z960,(R u44 (R u34 Z2128 34) 44),(R u63 Z3266 63),Z4049⟩⟩,⟨⟨Z391,Z1341,(R u48 (R u44 Z2446 44) 48),Z3637⟩,⟨Z612,Z1536,(R (R Z2752 u101 101) u125 125),Z3861⟩,⟨(R Z772 u71 71),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3965⟩,⟨Z1043,(R (R (R Z2221 u99 99) u108 108) u123 123),Z3328,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1159,(R Z2302 u61 61),Z3467⟩,⟨(R u65 Z449 65),Z1404,(R Z2615 u59 59),Z3737⟩,⟨Z648,(R (R Z1655 u95 95) u128 128),(R u63 Z2817 63),Z3902⟩,⟨(R u48 Z793 48),(R u103 Z2047 103),(R u44 Z3091 44),Z4011⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4130,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1228,(R u48 Z2341 48),Z3553⟩,⟨Z531,Z1453,Z2656,Z3799⟩,⟨Z681,(R u98 Z1739 98),Z2869,Z3924⟩,⟨(R Z829 u112 112),Z2096,(R (R Z3224 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨Z262,Z4164,Z262,Z262⟩,Z1273,(R u63 (R u48 Z2385 48) 63),Z3602⟩,⟨Z556,Z1504,Z2713,Z3831⟩,⟨Z723,Z1872,(R Z2910 u128 128),Z3946⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2148 98),(R u63 (R u48 Z3270 48) 63),Z4054⟩⟩,⟨⟨(R Z400 u71 71),(R Z1362 u31 31),Z2488,Z3644⟩,⟨(R Z616 u108 108),(R u90 Z1545 90),Z2761,Z3874⟩,⟨(R (R Z776 u71 71) u95 95),(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),Z2977,Z3970⟩,⟨Z1064,(R u48 (R u44 Z2229 44) 48),Z3339,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1180 u71 71) u95 95),(R (R Z2323 u101 101) u125 125),Z3493⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 Z1421 90),Z2621,Z3758⟩,⟨Z653,(R u34 (R u1 Z1663 1) 34),(R u127 (R u103 Z2840 103) 127),Z3907⟩,⟨Z804,Z2064,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4149,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1247,(R u48 Z2345 48),Z3572⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),Z2678,Z3806⟩,⟨Z697,(R Z1769 u39 39),Z2881,Z3929⟩,⟨(R u18 (R u1 Z840 1) 18),Z2106,(R Z3229 u128 128),Z4039⟩⟩,⟨⟨Z302,(R u90 (R u82 Z1316 82) 90),(R u63 Z2398 63),Z3616⟩,⟨Z561,Z1515,(R Z2724 u61 61),Z3840⟩,⟨Z731,(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),Z3956⟩,⟨(R u18 Z972 18),Z2170,(R u63 (R u48 Z3274 48) 63),Z4060⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1367 u31 31) u59 59),Z2525,Z3690⟩,⟨Z622,Z1620,Z2776,Z3880⟩,⟨Z780,(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),Z2992,Z3976⟩,⟨(R (R Z1074 u81 81) u86 86),(R u48 (R u44 Z2236 44) 48),Z3385,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1197,(R (R Z2328 u101 101) u125 125),Z3500⟩,⟨Z512,Z1427,(R Z2643 u99 99),Z3763⟩,⟨Z658,(R u98 (R u65 Z1694 65) 98),(R u127 Z2847 127),Z3914⟩,⟨Z809,Z2076,Z3194,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1259 u26 26),Z2362,Z3579⟩,⟨Z545,Z1490,(R (R Z2696 u84 84) u114 114),Z3818⟩,⟨Z704,(R u44 (R u34 Z1810 34) 44),Z2892,Z3936⟩,⟨Z926,Z2115,(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),Z4045⟩⟩,⟨⟨Z357,(R u90 (R u82 Z1325 82) 90),(R u127 Z2424 127),Z3620⟩,⟨(R u44 Z569 44),Z1529,(R Z2748 u125 125),Z3849⟩,⟨(R Z749 u31 31),(R u34 Z1917 34),Z2958,Z3960⟩,⟨(R u18 Z984 18),(R Z2196 u59 59),Z3321,Z4064⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3718⟩,⟨Z632,(R Z1629 u31 31),Z2787,Z3884⟩,⟨(R u48 Z784 48),(R u48 Z2028 48),(R u90 Z3001 90),Z3980⟩,⟨(R u18 Z1082 18),(R u44 Z2247 44),Z3428,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1094 18),(R Z2297 u61 61),Z3462⟩,⟨(R u65 Z443 65),Z1400,Z2595,Z3730⟩,⟨Z645,Z1649,Z2806,Z3897⟩,⟨(R u48 Z790 48),(R u103 Z2041 103),Z3071,Z3995⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4127,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1216,(R u48 Z2333 48),Z3524⟩,⟨Z525,Z1439,Z2653,Z3774⟩,⟨Z666,(R u98 Z1731 98),Z2862,Z3919⟩,⟨Z820,Z2088,(R Z3200 u61 61),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4161,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 Z1267 90),Z2375,Z3593⟩,⟨Z551,Z1500,Z2703,Z3827⟩,⟨Z719,(R u98 Z1841 98),(R Z2906 u128 128),(R Z3943 u23 23)⟩,⟨Z961,(R u44 (R u34 Z2131 34) 44),(R u63 (R u48 Z3267 48) 63),Z4050⟩⟩,⟨⟨Z395,Z1343,(R u48 (R u44 Z2448 44) 48),Z3639⟩,⟨(R Z613 u108 108),(R u90 Z1538 90),Z2753,Z3866⟩,⟨(R Z773 u95 95),(R u98 Z1948 98),Z2965,Z3966⟩,⟨(R Z1044 u23 23),(R (R Z2222 u99 99) u123 123),Z3333,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4100,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R Z1176 u71 71) u95 95),Z2303,Z3488⟩,⟨(R u65 Z450 65),Z1412,(R Z2616 u59 59),Z3739⟩,⟨Z650,(R (R Z1656 u95 95) u128 128),(R (R Z2829 u23 23) u39 39),Z3903⟩,⟨(R u48 Z795 48),Z2053,(R Z3093 u59 59),Z4013⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4131,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R (R Z1231 u84 84) u86 86),(R u48 Z2342 48),Z3559⟩,⟨Z532,Z1455,Z2665,Z3800⟩,⟨Z693,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2871,Z3925⟩,⟨(R u18 (R u1 Z833 1) 18),Z2100,(R (R Z3225 u125 125) u128 128),Z4035⟩⟩,⟨⟨⟨Z275,Z4165,Z275,Z275⟩,Z1274,(R u63 (R u48 Z2388 48) 63),Z3613⟩,⟨Z557,Z1508,Z2716,Z3833⟩,⟨Z724,(R Z1874 u39 39),Z2912,Z3947⟩,⟨(R (R Z965 u81 81) u84 84),(R u98 Z2151 98),(R u63 Z3271 63),Z4055⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1363 u31 31) u59 59),Z2499,Z3651⟩,⟨(R Z617 u108 108),Z1606,Z2767,Z3875⟩,⟨Z777,(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),(R Z2989 u26 26),Z3971⟩,⟨Z1065,(R u48 (R u44 Z2230 44) 48),Z3341,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u71 71) u95 95),(R Z2325 u125 125),Z3495⟩,⟨Z486,(R u90 Z1423 90),Z2624,Z3759⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R u127 Z2841 127),Z3908⟩,⟨Z805,Z2065,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,Z2348,Z3574⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),Z2679,Z3813⟩,⟨Z700,Z1799,Z2883,Z3930⟩,⟨(R u18 Z890 18),Z2109,(R u63 Z3234 63),Z4040⟩⟩,⟨⟨Z305,(R u90 (R u82 Z1319 82) 90),(R u63 Z2401 63),Z3617⟩,⟨Z563,Z1516,(R Z2726 u61 61),Z3841⟩,⟨Z735,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3957⟩,⟨(R u18 Z974 18),(R u44 Z2172 44),Z3317,Z4061⟩⟩,⟨⟨Z406,Z1375,(R (R Z2537 u81 81) u114 114),Z3697⟩,⟨Z628,Z1623,Z2778,Z3881⟩,⟨(R u48 Z781 48),Z2011,Z2994,Z3977⟩,⟨(R Z1075 u81 81),(R u48 (R u44 Z2240 44) 48),Z3392,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,Z2329,Z3505⟩,⟨Z518,Z1430,(R (R Z2645 u99 99) u123 123),Z3764⟩,⟨Z659,(R u98 (R u65 Z1695 65) 98),(R u127 (R u103 Z2849 103) 127),Z3915⟩,⟨Z811,Z2077,Z3195,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1260 u26 26),Z2363,Z3582⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z3820⟩,⟨Z706,(R u44 (R u34 Z1813 34) 44),Z2897,Z3937⟩,⟨Z937,Z2116,(R u127 Z3260 127),Z4046⟩⟩,⟨⟨Z369,(R u90 (R u82 Z1329 82) 90),(R u127 (R u103 Z2425 103) 127),Z3632⟩,⟨Z592,Z1530,(R Z2749 u101 101),Z3854⟩,⟨Z751,(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125),Z3961⟩,⟨Z995,(R (R (R Z2217 u99 99) u108 108) u123 123),Z3323,Z4065⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3719⟩,⟨Z633,(R Z1630 u31 31),Z2793,Z3885⟩,⟨Z785,(R u48 Z2029 48),Z3003,(R Z3981 u23 23)⟩,⟨(R u18 Z1083 18),Z2276,Z3452,Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
