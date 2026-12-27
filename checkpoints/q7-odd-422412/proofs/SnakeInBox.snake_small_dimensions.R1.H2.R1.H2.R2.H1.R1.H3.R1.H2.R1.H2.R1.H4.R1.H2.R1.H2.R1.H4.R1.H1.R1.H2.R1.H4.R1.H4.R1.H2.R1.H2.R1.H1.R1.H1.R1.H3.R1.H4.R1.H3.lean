import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 155659) (lf 132503030800529) (lf 117661972889752) (lf 3359055)) (node (lf 10403111059) (lf 12550824107) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 62129454063665) (lf 11677319203)) (node (lf 401449) (lf 14027448521) (lf 1056881) (lf 131955220676686))) (node (node (lf 13356032135) (lf 133603213598867) (lf 68725718605901) (lf 3318163)) (node (lf 47830836371475) (lf 8389107741) (lf 62129454243881) (lf 86871619387416)) (node (lf 2214846493) (lf 58829979607051) (lf 1666395641519816754) (lf 16107462768)) (node (lf 129204361732267) (lf 63227757764691) (lf 3277079) (lf 138553095848026))) (node (node (lf 95118293082253) (lf 12282388647) (lf 16980353229) (lf 3539307)) (node (lf 1253401) (lf 401441) (lf 1630362445917470762) (lf 138548666662936)) (node (lf 319523) (lf 7315497035) (lf 112434676557187076642734132) (lf 133052584837166)) (node (lf 11611234445) (lf 133605361344659) (lf 3309863) (lf 16241328242))) (node (node (lf 5301985311) (lf 991257) (lf 14765654176) (lf 3424633)) (node (lf 120407060603027) (lf 56630687948871) (lf 110016382146554406048989228) (lf 10603487262)) (node (lf 56628540153895) (lf 12322848423588720623686) (lf 14020102025498824769596) (lf 117660227125306)) (node (lf 1450033) (lf 47834326425623) (lf 3473723) (lf 1450033)))) (node (node (node (lf 1335431) (lf 63225878454323) (lf 12765570287955625000986) (lf 3277139)) (node (lf 14161436819) (lf 4094124085) (lf 128108608643271) (lf 100065222246416)) (node (lf 1302559) (lf 1646791) (lf 13577380161131920359472) (lf 12483584058)) (node (lf 11879653513) (lf 14027448465) (lf 3227907) (lf 119861129461846))) (node (node (lf 900812294652502150) (lf 1482805) (lf 12839352759550854397980) (lf 3309923)) (node (lf 47832447049751) (lf 139100905971869) (lf 66528037642281) (lf 100065759117336)) (node (lf 2214830097) (lf 129207314784459) (lf 134706483585203) (lf 16912449571)) (node (lf 129204361715851) (lf 63227757748243) (lf 3440927) (lf 983141))) (node (node (lf 2080514059) (lf 100617260679318) (lf 139103053652125) (lf 3375473)) (node (lf 1269787) (lf 680003) (lf 130307900137643) (lf 100066027552796)) (node (lf 1368227) (lf 14027432139) (lf 139104664330421) (lf 12214362166)) (node (lf 12684992653) (lf 6241820755) (lf 3309867) (lf 12684992653))) (node (node (lf 936845489248239752) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3375485)) (node (lf 120407194820747) (lf 118211393167559) (lf 132507057873101) (lf 102265185058846)) (node (lf 56628540137479) (lf 114363102478534) (lf 139104597410012) (lf 128655343566906)) (node (lf 7583703087) (lf 12617996332616565440534) (lf 3375425) (lf 7583703087)))) (node (node (node (lf 89070240874630) (lf 92484965266054652776169490) (lf 120410684874907) (lf 3424599)) (node (lf 1237015) (lf 33539064504349) (lf 127558852821190) (lf 119856431841296)) (node (lf 2080595991) (lf 15638077641) (lf 132506990543024) (lf 14362632278)) (node (lf 32438747504683) (lf 132505178579089) (lf 3350935) (lf 131955757547606))) (node (node (lf 2885902347) (lf 958517) (lf 14832853149) (lf 3457383)) (node (lf 100615582834835) (lf 1532079) (lf 132506789404841) (lf 117657945423896)) (node (lf 88521357598865) (lf 120410416439435) (lf 134156727763122) (lf 11677491246)) (node (lf 1417261) (lf 133605092925651) (lf 3178789) (lf 133056342933606))) (node (node (lf 5301854225) (lf 450585) (lf 6376087583) (lf 3539313)) (node (lf 50029725442059) (lf 1679561) (lf 129207784521898) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 8121131113) (lf 12214640694)) (node (lf 26941189349415) (lf 14832804051) (lf 3162419) (lf 26941189349415))) (node (node (lf 1204243) (lf 1414163272303001642) (lf 133056343859362) (lf 3539325)) (node (lf 6862900449933387776138) (lf 127007083520135) (lf 130307900154029) (lf 119857371365406)) (node (lf 127005875314855) (lf 1712209) (lf 1139544861982818492) (lf 14362001475)) (node (lf 3288670225) (lf 118211594469526) (lf 3522881) (lf 3288670225)))) (node (node (node (lf 4764917767) (lf 133603213615283) (lf 120960977551514) (lf 3391835)) (node (lf 30238650343447) (lf 4094074909) (lf 127008761233574) (lf 133050571571216)) (node (lf 87971601793174) (lf 1663051) (lf 64329148555347) (lf 15436374118)) (node (lf 58827831861259) (lf 16174948497) (lf 3547567) (lf 14630559834))) (node (node (lf 13624369291) (lf 1499191) (lf 121510733389981) (lf 3342697)) (node (lf 118209782145171) (lf 1433759) (lf 1925227) (lf 128653061865496)) (node (lf 10805813401) (lf 1053955576194228362) (lf 68727329415253) (lf 11677769774)) (node (lf 7315267629) (lf 133604958691475) (lf 3309861) (lf 15704457322))) (node (node (lf 5301985291) (lf 434201) (lf 1810641) (lf 3309941)) (node (lf 32437673615371) (lf 1630279) (lf 62129722712109) (lf 128653330300956)) (node (lf 1482925) (lf 14832738445) (lf 68727329366077) (lf 133053121708086)) (node (lf 11879702699) (lf 1745045) (lf 3522871) (lf 11879702699))) (node (node (lf 5570256915) (lf 12685107379) (lf 893029) (lf 3441023)) (node (lf 33537319477275) (lf 127008023044231) (lf 1135037413930401964) (lf 131951999451166)) (node (lf 127005875298439) (lf 12396576851988690042896) (lf 8658067569) (lf 119860592590926)) (node (lf 132503030849709) (lf 1761433) (lf 3260741) (lf 132503030849709))))) (node (node (node (node (lf 9518817198302440800262) (lf 797232803100295312) (lf 1794139) (lf 3457359)) (node (lf 12013723795) (lf 12550758555) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 13577380161132188991568) (lf 11678277678)) (node (lf 860201) (lf 132505178595529) (lf 3162371) (lf 133054732320846))) (node (node (lf 92918464454791) (lf 6863008549520194945170) (lf 68725718605853) (lf 3514795)) (node (lf 47832446984211) (lf 139100906021045) (lf 66527500755017) (lf 10200834072)) (node (lf 2214846489) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 16241680498)) (node (lf 129205167038635) (lf 63228026200147) (lf 3375389) (lf 15435874405))) (node (node (lf 112710479126669) (lf 12282388631) (lf 14832738461) (lf 3244397)) (node (lf 1677910037) (lf 1441222253529661472) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 352291) (lf 6241787981) (lf 139104664576213) (lf 11677925422)) (node (lf 15906218155) (lf 981902380739747986) (lf 3326247) (lf 16912449656))) (node (node (lf 9961593105863934033926) (lf 8120508441) (lf 1859683) (lf 3449251)) (node (lf 120407060603019) (lf 47834057990151) (lf 110016824868412175078228012) (lf 10940039198)) (node (lf 30239724199943) (lf 114912858300615) (lf 14020102025498287898684) (lf 119859250413626)) (node (lf 3288719405) (lf 1540282755446358086) (lf 3506491) (lf 3288719405)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 12765570287955624935450) (lf 3342675)) (node (lf 7748434236364146507923) (lf 4094124077) (lf 128108608643239) (lf 102264245534736)) (node (lf 18144022454295) (lf 15638012103) (lf 132507057856721) (lf 13825064995)) (node (lf 15637815465) (lf 132505178595473) (lf 3260675) (lf 14362124374))) (node (node (lf 1138699) (lf 434227) (lf 14832853205) (lf 3342691)) (node (lf 47832446984199) (lf 139100905906333) (lf 108807456308923179341512744) (lf 102264782405656)) (node (lf 2214797329) (lf 120410282221707) (lf 133605898215603) (lf 16912769148)) (node (lf 129205167022219) (lf 102157552558725185994768402) (lf 3490079) (lf 16912449637))) (node (node (lf 5301739531) (lf 450613) (lf 9298154428528259072156) (lf 3441009)) (node (lf 32437673631771) (lf 811075) (lf 129758144512202) (lf 102265050841116)) (node (lf 1400995) (lf 14832738507) (lf 138554908754100) (lf 113261912113206)) (node (lf 15906349229) (lf 7852433491) (lf 3457327) (lf 15906349229))) (node (node (lf 936845490254913676) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3391869)) (node (lf 120409073901723) (lf 127007486189767) (lf 132507057873069) (lf 10603749406)) (node (lf 88858040197222780681601030) (lf 13960339658) (lf 139104597409980) (lf 131953878499386)) (node (lf 62125695688721) (lf 14430134471) (lf 3408193) (lf 62125695688721)))) (node (node (node (lf 188423) (lf 92487031301390908245950482) (lf 120960977617098) (lf 3473751)) (node (lf 17044108140563) (lf 68723570860085) (lf 127558852821158) (lf 126453501706256)) (node (lf 6375596059) (lf 1908937) (lf 132506722107568) (lf 14630469667)) (node (lf 58827831877675) (lf 16174948553) (lf 3449251) (lf 133055269191766))) (node (node (lf 5033517067) (lf 12685058227) (lf 139103053766869) (lf 3506535)) (node (lf 118207768879251) (lf 1532063) (lf 132506789159081) (lf 119856968712216)) (node (lf 10805829785) (lf 129206509461643) (lf 133605831098546) (lf 113261375242286)) (node (lf 3288703019) (lf 118211795902611) (lf 3195173) (lf 15436021862))) (node (node (lf 5301985297) (lf 991287) (lf 6376054863) (lf 3359091)) (node (lf 50031738724379) (lf 1745097) (lf 1941613) (lf 119857237147676)) (node (lf 1417379) (lf 15906513101) (lf 1693423836756607080) (lf 126456051843126)) (node (lf 3288719403) (lf 16443416787) (lf 3277107) (lf 3288719403))) (node (node (lf 3422740499) (lf 1414163272303001626) (lf 133056612294818) (lf 3359103)) (node (lf 8043618172539944263826) (lf 127008023109831) (lf 139104396091597) (lf 10604027934)) (node (lf 127004935774343) (lf 62127843434573) (lf 1056863) (lf 16107044931)) (node (lf 7583703081) (lf 1761493) (lf 3547567) (lf 7583703081)))) (node (node (node (lf 4765048839) (lf 133602810945683) (lf 120410617757850) (lf 3490139)) (node (lf 47830836387863) (lf 8389107765) (lf 1908841) (lf 9664659472)) (node (lf 1318945) (lf 50033081294923) (lf 64329148555315) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 8855378520966094717072) (lf 3383707) (lf 126458467762266))) (node (node (lf 13624500363) (lf 3691405351) (lf 139103053766813) (lf 3359083)) (node (lf 118208171532423) (lf 102266796621982) (lf 59930564976683) (lf 131951596797976)) (node (lf 10805813393) (lf 1053962173263995018) (lf 68727597867093) (lf 126455514972206)) (node (lf 7315365933) (lf 133605361377491) (lf 3326245) (lf 138554169589866))) (node (node (lf 3154370567) (lf 991285) (lf 1810593) (lf 3342709)) (node (lf 50029859659787) (lf 47834058006599) (lf 68726792478765) (lf 131951865233436)) (node (lf 98967590600866) (lf 15906480269) (lf 68726792364093) (lf 12214796342)) (node (lf 11879702695) (lf 16443482325) (lf 3211577) (lf 11879702695))) (node (node (lf 5570453523) (lf 12685107371) (lf 958565) (lf 3473791)) (node (lf 51129505521691) (lf 963883583378350214) (lf 1135039063399170220) (lf 133051511095326)) (node (lf 6715398561535624495238) (lf 14027448525) (lf 1056893) (lf 13825253454)) (node (lf 132503030849705) (lf 14430052505) (lf 3293509) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 51133398278219) (lf 3490127)) (node (lf 12013756563) (lf 102816351084699) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 8117414157133615939724) (lf 7047094345) (lf 13577380161132188991536) (lf 12214255651)) (node (lf 11879653543) (lf 114912858284177) (lf 3187075) (lf 13825409102))) (node (node (lf 92919001391241) (lf 8929061901273753084066) (lf 68725718556701) (lf 3162467)) (node (lf 30238650327047) (lf 139100906021037) (lf 66527500754985) (lf 10939990040)) (node (lf 2214846481) (lf 120410416455883) (lf 1666395090623021106) (lf 983075)) (node (lf 129204227498123) (lf 63228026216531) (lf 3359007) (lf 16107044965))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 16980353181) (lf 3342701)) (node (lf 10268876937) (lf 581699) (lf 1630361895557480490) (lf 10469269532)) (node (lf 417827) (lf 7315529805) (lf 139104664576181) (lf 138550143057966)) (node (lf 12685025453) (lf 1089988771796639890) (lf 3162411) (lf 12685025453))) (node (node (lf 1187857) (lf 11511308763640348606488) (lf 63229100089443) (lf 3187075)) (node (lf 120409073885339) (lf 56630151012359) (lf 110016824881924623227781164) (lf 95668115193886)) (node (lf 56628540203047) (lf 114363102478534) (lf 139104664527069) (lf 12483076154)) (node (lf 3288719401) (lf 1540282755446358038) (lf 3522875) (lf 3288719401)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 12765570287405265141786) (lf 3359063)) (node (lf 86321931657363) (lf 4094124061) (lf 128108608413863) (lf 113259361976336)) (node (lf 2214846491) (lf 13490512009) (lf 132506990739664) (lf 13825761358)) (node (lf 1044931881915957384) (lf 16174948557) (lf 3293443) (lf 126458199326806))) (node (node (lf 352267) (lf 4094074931) (lf 14832853197) (lf 3359079)) (node (lf 84022336846697872777953286) (lf 851282596235411612) (lf 108807751456828358694338600) (lf 10201096216)) (node (lf 10625473221738958618640) (lf 129206375243915) (lf 134156727894226) (lf 100067235512366)) (node (lf 6862972516324592599178) (lf 102158438002440724053245970) (lf 3522847) (lf 128658296356966))) (node (node (lf 2080514055) (lf 8120623157) (lf 6376087639) (lf 3457393)) (node (lf 50029859676187) (lf 630857) (lf 129758144512170) (lf 10469531676)) (node (lf 1466531) (lf 15906480331) (lf 134706416484532) (lf 117659958689846)) (node (lf 15906218125) (lf 7852499029) (lf 3522863) (lf 15906218125))) (node (node (lf 936845490254913672) (lf 32439015923739) (lf 133606435250403) (lf 3416479)) (node (lf 120409073868947) (lf 113812943986823) (lf 139104127639757) (lf 113260301500446)) (node (lf 88859811120682653817520134) (lf 13960339654) (lf 139104597278908) (lf 12483231802)) (node (lf 3288702993) (lf 14430134423) (lf 3440961) (lf 3288702993)))) (node (node (node (lf 319495) (lf 92487031319405306755432466) (lf 990912328639266970) (lf 3490135)) (node (lf 47830433718291) (lf 68723570860077) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 10551960966121102983190) (lf 1646729) (lf 1085497268139327664) (lf 14631067738)) (node (lf 32438747488267) (lf 14027399313) (lf 3482023) (lf 14362280022))) (node (node (lf 13624254603) (lf 16443154611) (lf 121510733455517) (lf 3178857)) (node (lf 118209782161559) (lf 1499311) (lf 128108541313192) (lf 10201374744)) (node (lf 10805829777) (lf 129207314768011) (lf 2007157) (lf 117659421818926)) (node (lf 4094009387) (lf 133605361361107) (lf 3227941) (lf 138553901154406))) (node (node (lf 3154370571) (lf 8120623145) (lf 6376054815) (lf 3391859)) (node (lf 32437673615379) (lf 1745101) (lf 68727060930667) (lf 10469810204)) (node (lf 1417385) (lf 14027432077) (lf 2072701) (lf 128655075131446)) (node (lf 1360113478899417126) (lf 1810645) (lf 3309875) (lf 1360113478899417126))) (node (node (lf 5570224147) (lf 1414163272302936090) (lf 827491) (lf 3383707)) (node (lf 8043618172539944263818) (lf 118211393151111) (lf 139104396091565) (lf 126454441230366)) (node (lf 127005875364007) (lf 62127843434569) (lf 25636634718) (lf 983107)) (node (lf 7583703057) (lf 14430150809) (lf 3178821) (lf 7583703057)))) (node (node (node (lf 13355786375) (lf 133603213631667) (lf 1810525) (lf 3244381)) (node (lf 47832447000599) (lf 4094009373) (lf 66528037642343) (lf 138548129792016)) (node (lf 18144022470681) (lf 58829979639883) (lf 64329148424243) (lf 15704809578)) (node (lf 90068884478223274941366282) (lf 1728595) (lf 3244303) (lf 131956025983066))) (node (node (lf 15944059559947) (lf 3691405335) (lf 16980353237) (lf 3391851)) (node (lf 118209782210711) (lf 499761) (lf 58830516477995) (lf 133051108442136)) (node (lf 10805780625) (lf 1679437) (lf 68727597867061) (lf 128654538260526)) (node (lf 11879686315) (lf 120410953375891) (lf 3162407) (lf 16107110512))) (node (node (lf 5301854215) (lf 335897) (lf 14832771233) (lf 3252619)) (node (lf 50031738740763) (lf 56630151028807) (lf 68727060930637) (lf 10469965852)) (node (lf 1368103) (lf 8707854109071898132620) (lf 14020102025498824900700) (lf 138550679928886)) (node (lf 11745452199) (lf 16443416725) (lf 3359035) (lf 11745452199))) (node (node (lf 12013707411) (lf 103916399648939) (lf 1892455) (lf 3506559)) (node (lf 85835946946058649289785356) (lf 1035941177416278150) (lf 1974385) (lf 10604183582)) (node (lf 8486322021408760414342) (lf 132505178595533) (lf 8658034801) (lf 126457662455886)) (node (lf 132503030849681) (lf 1745049) (lf 3342661) (lf 132503030849681))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 12765570287955625001034) (lf 3342673)) (node (lf 14161240211) (lf 1548349) (lf 1612345298024710182) (lf 95667175669776)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 13577380161132188794928) (lf 12482723875)) (node (lf 15637749927) (lf 16174948559) (lf 3195139) (lf 138552290541646))) (node (node (lf 110511187435657) (lf 8929061900174174208146) (lf 68725718491165) (lf 3260771)) (node (lf 47830836371463) (lf 139100906021021) (lf 66528037642313) (lf 95667712540696)) (node (lf 2214830105) (lf 129206509478091) (lf 134706483716307) (lf 1335416)) (node (lf 129205167055019) (lf 50033618214931) (lf 3408159) (lf 16241279077))) (node (node (lf 918828892453707914) (lf 12282290327) (lf 139103053717661) (lf 3285391)) (node (lf 720660063086346376) (lf 614467) (lf 130307900334283) (lf 95667980976156)) (node (lf 811043) (lf 7315628109) (lf 134706483601589) (lf 102266795671606)) (node (lf 15906250925) (lf 1744981) (lf 3244331) (lf 15906250925))) (node (node (lf 936836693155217544) (lf 1531963) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 120407194820755) (lf 56630687883271) (lf 139104396091627) (lf 100066161770526)) (node (lf 56628003266567) (lf 114363102478534) (lf 139104127525053) (lf 126456320278586)) (node (lf 3288719377) (lf 1540282755446259734) (lf 3350935) (lf 3288719377)))) (node (node (node (lf 1335443) (lf 63225878437907) (lf 121510733439179) (lf 3408215)) (node (lf 954862087519273109) (lf 8389107771) (lf 127008828350631) (lf 117657408552976)) (node (lf 2214846487) (lf 1712329) (lf 132506990739632) (lf 14362001443)) (node (lf 1400875) (lf 14027432081) (lf 3326211) (lf 128657222615126))) (node (node (lf 614411) (lf 499765) (lf 16980353243) (lf 3424615)) (node (lf 84023517546404981246148614) (lf 1532087) (lf 132506789404873) (lf 113259898847256)) (node (lf 10805829789) (lf 129207314800843) (lf 134156727894194) (lf 102266258800686)) (node (lf 8633913990596238000266) (lf 120410953392339) (lf 3293473) (lf 131956831289446))) (node (node (lf 3154370577) (lf 450601) (lf 6376087631) (lf 3482023)) (node (lf 32437539397651) (lf 11953940565911115726914) (lf 129758144315562) (lf 113260167282716)) (node (lf 1859747) (lf 13758980237) (lf 138554908508340) (lf 119858981978166)) (node (lf 1433647) (lf 1745107) (lf 3211569) (lf 1433647))) (node (node (lf 7674638256168252833928) (lf 11584825526706189451290) (lf 128658297348258) (lf 3441021)) (node (lf 120409073868939) (lf 127008023060679) (lf 139104127639725) (lf 117658348077086)) (node (lf 127005338443943) (lf 13893189830) (lf 139104060407996) (lf 138550948364346)) (node (lf 7583703085) (lf 118211661586583) (lf 3473729) (lf 7583703085)))) (node (node (node (lf 581639) (lf 133602945179827) (lf 120960977617050) (lf 3359067)) (node (lf 17044108140551) (lf 68723570860061) (lf 127558852591782) (lf 131951059927056)) (node (lf 10805829787) (lf 15638012041) (lf 1990771) (lf 15435874339)) (node (lf 58827831894059) (lf 132505178546321) (lf 3514795) (lf 138552827412566))) (node (node (lf 11476885643) (lf 16443220149) (lf 139103053766861) (lf 3260777)) (node (lf 118208171532435) (lf 1499295) (lf 131957033337000) (lf 126454038577176)) (node (lf 88521223381137) (lf 981897982156300426) (lf 68727597867123) (lf 119858445107246)) (node (lf 7315234859) (lf 120410819158163) (lf 3260709) (lf 131957099724906))) (node (node (lf 5301854219) (lf 8120623129) (lf 6375989279) (lf 3424627)) (node (lf 50029859659795) (lf 14228750536) (lf 62129722712141) (lf 126454307012636)) (node (lf 1482921) (lf 15906611405) (lf 68727329366109) (lf 131953610063926)) (node (lf 97318524510375) (lf 2007253) (lf 3424567) (lf 97318524510375))) (node (node (lf 3422773267) (lf 1414162721943142426) (lf 860261) (lf 3408255)) (node (lf 1286173) (lf 127007486173319) (lf 1080994218401956012) (lf 128653464518686)) (node (lf 127005338427527) (lf 62127843434513) (lf 8658067577) (lf 117661569302606)) (node (lf 91882494582086001678942224) (lf 1761481) (lf 3227973) (lf 91882494582086001678942224)))) (node (node (node (lf 11208417415) (lf 133602945163411) (lf 68725718605909) (lf 3342685)) (node (lf 30238650327059) (lf 8389107757) (lf 62129454243913) (lf 85772107743256)) (node (lf 18144022470673) (lf 50033081278475) (lf 1666395641519816786) (lf 16107044899)) (node (lf 90068884532266470469812234) (lf 50033618231379) (lf 3211543) (lf 14630715482))) (node (node (lf 24740957921293) (lf 1396146124410372118) (lf 14832803997) (lf 3457387)) (node (lf 118209782145159) (lf 499745) (lf 1630362445917470794) (lf 10201530392)) (node (lf 725166411895472272) (lf 6241755211) (lf 112434528969722038816768052) (lf 131953073193006)) (node (lf 12684992683) (lf 133605092909203) (lf 3211559) (lf 138554572243056))) (node (node (lf 5301985287) (lf 991273) (lf 1712289) (lf 3375481)) (node (lf 120407194837147) (lf 56630687899719) (lf 68727060930605) (lf 138548935098396)) (node (lf 56628003282983) (lf 1695823) (lf 14020102025498824900668) (lf 113262180548666)) (node (lf 96768768688294) (lf 1761367) (lf 3391803) (lf 96768768688294))) (node (node (lf 14161191059) (lf 103916399648923) (lf 57731273482311) (lf 3539327)) (node (lf 103914654638235) (lf 1035945575462789254) (lf 62129722695729) (lf 138549069316126)) (node (lf 335911) (lf 114912858316945) (lf 1056889) (lf 128656685744206)) (node (lf 132503030833297) (lf 1646745) (lf 3342667) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a1a3e2c47909c5 0x120a3e3c1f503d2 0xb5a3e4c141028e 0xc1c1b547cb861e) (w 0x19d431647cd86de 0x169633a85a48c5b 0x4523e7c6750bd1 0x16642f847d181ba)) (q (w 0x1f4e33186608be3 0x198c32545ed8bda 0x11b4248464b8cc2 0xfee1fd82d68cc3) (w 0x15d23eac49d0aa5 0x19ca3ebc59b0ce6 0x19d42ee47d98cea 0x17ec31085b88bbb))) (q (q (w 0x18c23edc2cf02a2 0x1f7e24387dd8b2a 0x1f662ba87d90cbd 0xcbc20947e18faa) (w 0x1f960c384b68fc7 0xdb43e5c3490f95 0x1fa61a4836c8fcf 0xb5a3f5c6750c91)) (q (w 0x16b23f6c37f070a 0x197432147ef8b32 0x138e0a884e30b6a 0x15d23f8c16503a9) (w 0x166433f47f38cfa 0x1b6a2d6c5ad0aea 0xb641b647f5851a 0x1f9e3f3836e8fef)))) (q (q (q (w 0x8860a682210021 0x17423fcc38906d9 0x54410985b10cca 0x1fee2ee85e88ba3) (w 0x1f2a3fec4e70a19 0x106420b8461079e 0x187432e85f68fff 0x422fbc429059e)) (q (w 0x193c301461d8e22 0x181631186049003 0x1bc22c9c5930bad 0x38c00845d7889a) (w 0x19d430b480381c2 0x178e2cb85e2900b 0x169c2efc66d0bbd 0x178e2f1861a900f))) (q (q (w 0x19a238ac7150021 0x11343cb4809900a 0x1cac008480b8f42 0x1c2638480108e57) (w 0xb5a406c5910bf9 0xbcc1b2480f8702 0x203e216880e9023 0x1182409c6790ae9)) (q (w 0xff416b844106f6 0x10f416b481587fe 0xc9420c48178882 0xfd41fd4819886e) (w 0x113c229878887f7 0x172e2ca85ca9037 0x3ce07a800b01e5 0x1e5a07ac37b05ad))))) (q (q (q (q (w 0x1dda40ec6ff08aa 0x1bba40fc6ed08aa 0x207e40f845708a6 0x104a410c20504e5) (w 0x208e21784610f96 0x16a4308c6630c21 0x19d430645a987ce 0x17362cc85cc904b)) (q (w 0x209e3a682530f29 0x19aa414c43705ad 0x165c2d5482b8cda 0x176c33385b28b2f) (w 0x20543ae45ab82a2 0x1c440ad45db8e96 0x5442c885ba8e23 0x69e0d384ce8b23))) (q (q (w 0x18022ddc46d0999 0x19b430c46018cea 0x1bfa416c60f0c33 0x15fc37e482f8aee) (w 0x20ce179836c9063 0x1e5241ac2e906d9 0x13cc28848378afe 0x20ee25884969073)) (q (w 0x115439a483d82de 0xd2c16b483f8dca 0x21061bd846106ca 0x210e39984570dc9) (w 0x1e222ebc5d70ddd 0x175e2eb845508a2 0x104a422c37b06d5 0x5d424b48478662)))) (q (q (q (w 0x1ec41d2879a9093 0xa3c14686de8f63 0xb0c3e786729097 0x213615087cf8aea) (w 0x213e3b3828d0dad 0x214636382a10e89 0x214e37e84510f3d 0x1e1242ac49d0909)) (q (w 0x1e5242bc6fd08ae 0x99242cc6fd08aa 0x42132c7a90b56 0x1c3400845ab8e06) (w 0x1bec23286f68e1b 0x6140c3851290b7 0x143c18884b490bb 0x188c33e485f8a22))) (q (q (w 0xc3c18985128cfb 0x218e2ca864c90c3 0x219601c84cf08e5 0xdb2433c6750c75) (w 0x65c13a486985ee 0x198c32b486b852e 0x18ee3f5863a8caf 0x19d432947eb8a0a)) (q (w 0x21b617a836c8ca7 0x16c4437c6650b05 0x1bf2438c1510006 0x19b432a48738a6e) (w 0x194e329865e8cab 0x1bfa43ac2530f71 0x160c001487390e6 0xc1c17f45838b0a)))))) (q (q (q (q (q (w 0x21de29b85228b0b 0x16161b7858506d5 0x94c35f48798662 0x1fec13a487b84a2) (w 0x1db40cb87428ff7 0x21fe129872c90fb 0x1792440c38305ad 0x59424345998b32)) (q (w 0x11c60a78470890f 0x1342441c5dd0cd1 0x1332442c0370072 0x16542f7488789ce) (w 0x222629a85688b2b 0x15a22cac5950c99 0x10cc414488b89ce 0x1532446c4131053))) (q (q (w 0x134c444488f87ae 0x3b420b48898a3e 0x18fe327863e9123 0x8dc2b448938bc2) (w 0x83413948958ade 0x22660cb84c2912f 0x224e261889304e9 0xf1231ec66d0c79)) (q (w 0xe0c1b6489b87a6 0x227e2cc8270913b 0x15ba450c4af0a19 0x14dc3c348a387b6) (w 0x202c073872a914b 0x203e215880e9017 0x1a5a453c32f0835 0x7a4454c73f03ce)))) (q (q (q (w 0x1f1c45448ab839e 0x22b626a85629153 0x10ac21687cd05ad 0xbac1b648af8832) (w 0xb5a459c3811163 0x22d61f882e907e6 0x106a45bc3cf05ad 0x135428348b98776)) (q (w 0x22f6331862e9177 0xb5a45fc42d0831 0xb5a460c36705d2 0x10ac20948c3885a) (w 0x231e2168412918b 0x232600f802107e1 0xc3c465c3d505ad 0xfdc16b48cd86a2))) (q (q (w 0xb5c2158416919f 0x14440c584b491a3 0xf5c16b48d38a1a 0x233e1f988ce91ab) (w 0xfc246bc1c50559 0x4bc23048d985ea 0x23761e882d691b7 0x230a46fc42d119d)) (q (w 0xf3c20948c38856 0x238e192836691c3 0x104a472c8df082d 0x12fa472c8e50072) (w 0xe41b548899112 0x23a6184836c91cf 0xd9207ac38101e9 0x1a9400848eb870e))))) (q (q (q (q (w 0x166c33485628d4b 0xc43785f48b37 0x82c438486f859e 0x113c3cf48ed840e) (w 0xe4c16b48ef8f0a 0x1d3c227874a8727 0x1abc22786b291e3 0x1de4226877691e7)) (q (w 0xc3c230481b9036 0x23de143856e91eb 0x1cd247cc3d70ad1 0x9ca47dc73308a6) (w 0x34c36848fd8b32 0x113439b48ff8f12 0x113435949018e6a 0xf6c29649038d62))) (q (q (w 0x241e1da8417120b 0x15b2484c32f06c9 0xc241f8490b885e 0x106c1a58416921b) (w 0x115404d8114921f 0x244e10e85329223 0x101c48ac6190ced 0xc7c43749178aea)) (q (w 0xc1c24b431b8636 0x201c13a49198622 0x104c01c83389237 0x9b4292491d882e) (w 0x166c30b426d898a 0x247e26a84be8b37 0x248600e830d0051 0x248e1d3839f10dd)))) (q (q (q (w 0x193c492c67b0ae9 0xb5a318c631124f 0x144a494c3ff07fa 0xe4a495c1e10936) (w 0x3342054393871a 0x32c08a492d863a 0x24c617983f0925f 0x17fa499c31906d5)) (q (w 0xc191858f0bce 0x17fe27684ca8647 0x15dc39f84e70e89 0x16a408a49358afa) (w 0x124a49bc0a90b53 0x24ee0b889398962 0x108c14381070d8d 0x185249ec55d0abe))) (q (q (w 0xf9c33ec5750cfa 0x25062d687d0927f 0x19da4a1c6770ae9 0x15d433bc66b0cda) (w 0xb3a4a3c55d128b 0x19a42af45fd8bfa 0x24e24a5c6751293 0x5ce0ad84fb02e6)) (q (w 0x45249cc0210925 0x18c424045ad8b5a 0x253639f849d0c63 0x233a4a7c38706d5) (w 0xa3c397495185aa 0x254417f836e92a7 0x255e311861492ab 0x158a49fc0a9127d))))))) (q (q (q (q (q (q (w 0x88233bc5750cee 0xa3c4a541ab8356 0xabc39785750ce6 0x134c29a85430e8a) (w 0x252e39b8733089e 0x23f24a6c94d0e75 0x1b9433f80dd051e 0x1d144acc2b70aea)) (q (w 0x874397894d09ce 0x14b42988463040a 0xb84227887f1296 0x1ccc1f987350e86) (w 0x252e39d873712aa 0x1a1c4aac0510dc9 0x257609e813312b7 0x9dc4afc5990cfd))) (q (q (w 0x220c2b149618aea 0x3bc397829704e6 0x32410280850022 0x14c438188030d8e) (w 0x107421983db0e8a 0x134c4a5841b0826 0x200e3f0873e81df 0x14b2441c2b30dc9)) (q (w 0x258e263894b87ae 0x17cc2ec40ef81de 0x259614b86c68bb3 0x1cba4b3c38706d9) (w 0x25a610e895992b2 0x24041eb8531040a 0x1d0a4b5c73712a2 0x254a4b5c96b10fe)))) (q (q (q (w 0x23f24a9c6e50566 0x15d4372867f01ba 0x8cc3978223056e 0x205c2b6828704f2) (w 0x1c47ec2050e06 0x240407785430a62 0x1cdc4b5874512a2 0x254614b827281df)) (q (w 0x3ba4b5c36b0e65 0x6b2077c963118a 0x11b44a54285850a 0x24d43a140ef81de) (w 0x21fa077c0ef118b 0x15e4102874312d2 0x1ccc22787450e7e 0x13b4274835306d6))) (q (q (w 0x258e07782d7069a 0x14c429a87e10e85 0xdac399844f12c6 0x1cfc2bc8353069a) (w 0x13b43a284e90e76 0xa124b1c0ef05ae 0x104c39b4285806e 0xb5c1ab834d12c6)) (q (w 0x4cc372496381de 0x14cc11a854e92d3 0x25be236896d8a5a 0x3bc16b84ed12c6) (w 0x1936493864c81df 0x2a408a49278a06 0x25c633e83e292c7 0x984353497385c2))))) (q (q (q (q (w 0x17d24bbc3f912eb 0x11ac16786250cca 0x1f5424083750a76 0x192432f86330a06) (w 0x183430a86750c46 0x23ec170849d07c6 0x25dc39a836b0e66 0xd3427683530e8a)) (q (w 0x1ce43808731067a 0xe7426984b90a2e 0x1d0c39f893501de 0x17d607788b70e76) (w 0x17d4306c4e9116d 0x127424045f581de 0x134414284188c2b 0xb5c1a6835709e2))) (q (q (w 0xbea142c46d076a 0x124c01080110666 0x70c25b84d10922 0x8417d463382aa) (w 0x25e624889358926 0xbdc24c497b8936 0x12443f2849892fb 0x14bc29a893c8fcb)) (q (w 0x21c044807f0e8a 0xf0c276835706b6 0x11b407784d305ae 0x3ba49ec4030bea) (w 0x183c1f1497f87d6 0x24f4335c66b0cda 0x1cd416c80ef073a 0x1f944bf84031202)))) (q (q (q (w 0x13ea336c5f508da 0xf4c319852f11fa 0x1c0c33682d50772 0x25fc201890101de) (w 0xee62fa846d0fca 0x55c00884b71271 0x134420c854f006e 0xd3427683570a5e)) (q (w 0xed41e082d7050a 0x1c0c3f283b90e6e 0xa162fa846d01de 0xa121dcc33306d5) (w 0x3be46280ef0c1a 0x9c413b80dd12a5 0x3d4193836a850b 0x9de06e82768beb))) (q (q (w 0x231a2fac5f505ad 0x18ce39b860d8652 0xda2336c12f12b5 0x17ec167436985b2) (w 0x231622885748bf7 0x14b2463c3271089 0x1f54240853508c6 0x19d4331865f0c5e)) (q (w 0x12742be86730cf2 0x1cfc3a1857d0aea 0x20342e148fd8e76 0x14ec131816b059e) (w 0x197c31787d50906 0x19cc33c86750cc6 0x1cc43728257118a 0x12742be87390e02)))))) (q (q (q (q (q (w 0x15544b684630e86 0x2f412b872c84c7 0xb7417283f104c6 0x1d0c22788fd05b2) (w 0x1a9c319873b0e7e 0xcf4463873307f2 0xb8431840bd85ae 0x15f422685f50e66)) (q (w 0x1cec39f8743093a 0x1cd42aa896d08c6 0x2f616b8633017a 0x113c131c7d90aa5) (w 0x15a429a88c70e66 0x15f416b80ef102e 0x1cec39f8743093a 0x223216ec0bd0e8a))) (q (q (w 0x165416142e58652 0xb9416e87368b87 0x2f616b80bd0e8a 0xb76193837d06d5) (w 0x3bc172c38d11a5 0x234a05ec0bd05ae 0xabc396462f8726 0xa1439746318e5e)) (q (w 0xa16102818f0502 0x1cba30dc6230c35 0x257c2ba46239106 0x198e401873a8c67) (w 0x2f2339c3d70179 0xabc4ac467987e6 0xff435382570e5a 0x8143f187370fb3)))) (q (q (q (w 0xf542b487450a62 0x2f43a1867301de 0x1f663ec87429007 0x193c1b8860306c1) (w 0x15d44a6867b11a6 0x1f6439b84130632 0x1cd4401873305c2 0xf542b487450cf2)) (q (w 0x1cec3a180bd01de 0x14c4102852d08c6 0x34c31146038ce6 0x18cc1394623819a) (w 0xadc0ac82228c67 0xdc04280f1035a 0x10d4267841b0502 0x15a2327c7e3065e))) (q (q (w 0xfcc47d46798866 0x193c1f989008cf7 0x19cc29886030cf6 0x180e05e80ef0e06) (w 0x1334265803b066d 0x19ce21587e28c9f 0x150c33dc43d0ad1 0x180c2bb87450fb3)) (q (w 0x2f607780bd0e86 0x180e2ba89150811 0x15a2401c3d508c1 0xb841b0480d902e) (w 0x23164ae84009107 0x9f613e81bf0359 0xb5c1a5856f12d9 0x132c01d827d1296))))) (q (q (q (q (w 0x2f42dd846d0a66 0x158205ec70301de 0x185c33a866910a2 0x1b1c22780cd0812) (w 0x3ac4aa46178e8a 0x19d62be874281d7 0x19fc2f985e50509 0x11ba142c7450aea)) (q (w 0x534113446f829e 0x5ee0a4817a844f 0x6b2239c14f08e5 0x52c0d741ad8296) (w 0x5f60a4817c835f 0x88a112c14d0449 0x53413e4223829a 0x6760a1819c84fb))) (q (q (w 0x12aa2f2c57d0fa9 0x50c0cf44ab88ee 0x12b623b84ac833f 0x14fa2a0c47b0a81) (w 0x51410a453f88f6 0x84e0a28212842b 0x5aa108c1450421 0x11e4272416b8282)) (q (w 0x138623c84e089cb 0xeb21d5c2c90755 0x50c0cd43ad8592 0x5b60a0816c8337) (w 0x119a234c14708d1 0x51c2354467828e 0x17ce22887d088d7 0x1742381c80b1039)))) (q (q (q (w 0x1c9413245d1828a 0xc8e163832284cb 0xc6a3e8c14f10c9 0xb2449142c7858e) (w 0x1f562bd884c8637 0xa0b9c00902e5 0x163c001458d8b1a 0x161e2c380028b1f)) (q (w 0xa2c4c5890005 0x16c40a840038b16 0x16c62d981508b17 0x5422d9c5b502a1) (w 0x16e40a845b58b6e 0xb3e2fc82ce82a3 0x18922bac67f0ae9 0x19942de45b78cca))) (q (q (w 0x16f633285c48b73 0x16c22c3c6670b0d 0x19742c445b18cce 0x16ce32e85b28b13) (w 0x18da2e2c6470c4d 0x191c00145f98c8e 0x16d632385b48007 0x16ba167c647059d)) (q (w 0x18842c645af8c42 0x17ee31085fa8b1b 0x422c7c5e70b1d 0x53c00841498292) (w 0x52e0a58010829f 0x420a6c14d0021 0x1b8c008415382a6 0x188638c80108bcf)))))))) (q (q (q (q (q (q (q (w 0x42312c7230021 0x1c9c00846278e42 0x4638e80108c6f 0x56a004c00902b5) (w 0x3c0ad400d801a 0x56e1658468801f 0x11aa233c2cb08cd 0x11d40ad44698596)) (q (w 0x119e23a846682b7 0x258a234c47508d1 0xdc3e8446b88aa 0x197622a893e8c8f) (w 0x25c2332c8b70179 0x1cfa333c0bd073a 0x19d633a867f85ca 0x17d439982e10cce))) (q (q (w 0x1cec07789010e6a 0x1332333c66505aa 0x14a4295880d050a 0x180a142c0bd01de) (w 0x110c36385298c46 0x924396452b883a 0x1b8e241815d04ae 0x22f4371849d0cfd)) (q (w 0xfb43a186a71026 0x14bc231873b07f2 0xa1405e866501de 0x234c3318742850b) (w 0x14d429384cb0692 0xa1405e866501de 0x113c4638732850b 0x199c33a8665050a)))) (q (q (q (w 0xa1639b866501de 0x1844206811107d1 0x199e4a188130c32 0x9d4343805112a5) (w 0x250c1ae85df071e 0xa0c39781ad0382 0x10640c780370192 0x15ec19484cf085a)) (q (w 0x1ccc293880d0e8a 0xca42fa84cb11f6 0x2f407782850776 0x88a141c66505aa) (w 0x2314399428582f2 0x12640bc887e86bb 0xd741df83eb0296 0xb5401d84610e86))) (q (q (w 0x22dc1a583270692 0x11b426580bd0b76 0xf0a05ec28301de 0x3be044814d05f2) (w 0x220a141c57f0e85 0x12d4289435d863a 0x12d627c81c702aa 0x34c4a845bb91a6)) (q (w 0x2f4237852c8ccb 0x19fe16b83d70ceb 0x20ac28282bd0abd 0x1b8e492894310c6) (w 0x19fe16b83cf0cfd 0x1c6600680090299 0xb5422788410e65 0xd4c230471d8e6e))))) (q (q (q (q (w 0x1c8e1a5836a8e43 0xc6418e83670e65 0xf0a1b3c0dd081a 0x11bc297808912ee) (w 0x19d433f82d5017a 0xb641b386e48ceb 0x1cd420083e30266 0x19d633a87428e4f)) (q (w 0x1f461e180890a5d 0x154a405c0510e65 0x1cca420c66f0fa6 0xe341bd8663089e) (w 0x198c4bb8900909b 0x220e27988d290cb 0x11bc4b6884d10ca 0x14d405e867f05aa))) (q (q (w 0x219639b86750e86 0x129625184a50fb5 0x110c47ec9650ac1 0x1f5c2f44915883a) (w 0x24e632685069247 0x24f616185950a0d 0x24fe3a182af10fd 0x1f5c48083eb0e39)) (q (w 0x205c3a289150cd2 0xadc372471d88b6 0x1c9c43f83eb06ce 0x250c3f9861912ae) (w 0xdb21b3c743073a 0x113c480873307d6 0x1cbc38e846106ce 0xb543a1884d127e)))) (q (q (q (w 0x2f439e87370cfe 0xd9e33a88650a6a 0x19d637282b70e59 0x1d1439f84f305c9) (w 0x19fc3a185770afa 0x1c762c685d485cb 0x25d21b3c2e506cd 0x9fc07f80f10266)) (q (w 0x2143a1896d0ade 0xa3c139427f8a66 0xd2413f84608e4f 0x243c209832b069a) (w 0x9fe21682d508de 0xa34432c0cb04e5 0x24fe192836a922b 0x252e1bd89730e65))) (q (q (w 0xb6417088e30e65 0x252e4a5867d07c6 0x23ec4a8c37b127d 0xe741dd87351296) (w 0xd9c05e873b04fe 0x241213fc2e50cfe 0xf4c29942e587a2 0x71c27c43678a5e)) (q (w 0x1d0a27cc50d0a26 0xff433fc6a704c2 0x13da4a5c2d7120b 0x25662b689538396) (w 0xadc43f467b8cf6 0x257614f859092b7 0x34c2b188090815 0x170a4afc2970846)))))) (q (q (q (q (q (w 0x108c49645c3851e 0xb6423187e492c7 0x18044338361097e 0xe3c3e385070c92) (w 0x166c496460186e2 0x155436388510846 0x214421186768b37 0x25d233bc5550d8e)) (q (w 0x1d0c33b892d8272 0x2596231897a8cef 0xe3c4b9c13b08c1 0x166c372497b8886) (w 0x3dc4af872f0566 0x1804230459b863a 0x1a1c02886e5025e 0x166c363844312f6))) (q (q (w 0x13544a5827f063a 0x166e05e873d0e7e 0x19a4300c2a10ac5 0x108c311840b100a) (w 0xd2c33b84608c47 0x166c399837b108a 0x1cf439f84d51296 0xc744b5459b817a)) (q (w 0x110c36346778632 0xe3408d812108c2 0x118409c86c6908b 0x188e26983570c46) (w 0x9cc05081930ba1 0x16942ee811504ea 0x37414782c30bd2 0x94c12d82af0e5e)))) (q (q (q (w 0x14440f0825f10fe 0x1b9442286770c46 0x1cd41c685170e72 0x1cf43a1840112b6) (w 0x188e4a582d5017a 0x188c33bc3f90cfd 0xe74298459b8b36 0x32404881188c47)) (q (w 0x1b9418d840d07ca 0x14400b804b05b6 0x1864302895706c2 0x1ccc4a187f3063a) (w 0xe3c1bd845f0d0e 0xcf4380873906e2 0x97c438404b8e7a 0x1240508299053a))) (q (q (w 0x17a408a82c30026 0x22a43f987d70b2e 0x71415782ac8533 0x15bc288887f0a8a) (w 0x33414c84f3101a 0x4f437286c70d0e 0x118408d81330272 0x1ce43a184010096)) (q (w 0x2f416a87010e62 0x1d1439a894b0882 0x1f6a025c6770b36 0x12a42e842998326) (w 0x154c11e80730456 0x255c3eb865f07ca 0x14d414382730fe6 0x13643a2880d0ade))))) (q (q (q (q (w 0x177c324850709aa 0x3ac39789430fae 0x1cf428b87390f8e 0x12c39b842d017a) (w 0x2f606486871296 0x1cd2075c4d51271 0x1ccc1ce83bb017a 0xdec20984190e7e)) (q (w 0xe3c1a48353071a 0x12c39b842d06e2 0x80a05ec7431296 0x14442b784b1038a) (w 0x202a14ec4f30a1a 0x4f43728687127e 0x118416a84010266 0x12c39b80bd085a))) (q (q (w 0x12e3a189771296 0x113c399837b1065 0x23ea05ec7371202 0xd241bd84130776) (w 0x24fc47d431b885a 0x19de17c83f08b37 0x210c07385ab0176 0x243c209832b064a)) (q (w 0x10b418d859b0776 0x9fc4a5804b017a 0xe94294404b8506 0x158440484088177) (w 0xdb205ec29701a6 0xcec13fc00505fe 0x199428e84088637 0x19a42ef86190ac2)))) (q (q (q (w 0x34c14b87d71286 0x166e0e184fa8a53 0x199626585ab89a2 0x1a1e28f89650aa5) (w 0x184a398c4e70c9d 0x11941f184bf0c7e 0x184e1d2831d05c2 0x19b2404c41106d5)) (q (w 0x25540fb466d8276 0x16c435385cf0266 0x6e4130825b09aa 0xa3c161855f0302) (w 0x1ce43eb85e90cd2 0x1c0629b811b0e02 0x1f6a05ec4230179 0x1cd226ec4df09ba))) (q (q (w 0x25642b44739874a 0x199619786649017 0x211616185950a11 0x21fe06684230811) (w 0x185a47dc2370add 0x1b1c2aa85370846 0x240611b854c8c2f 0x1a9c29482570c61)) (q (w 0x14ac1d2873507f2 0x14a620e84430d8e 0x213439a83a50d0d 0x252c40987d30cae) (w 0x11844bb804b0e82 0x1d044a585290a6e 0x126c13145298096 0x98e29b84e90a1a))))))) (q (q (q (q (q (q (w 0x15ba294c5290e85 0x1c82295c5691202 0xb54295894b0882 0x1d144a584410096) (w 0x132a294c7370a52 0xc7448b46318696 0x12ae0c184aa8d0f 0x1126223844905ad)) (q (w 0x14ac390c3d511f1 0x138632184e0909b 0x190e17784af0921 0x240628883110a1d) (w 0x14b248bc46d0995 0x5c424b49398762 0x24e62a1893892ab 0x256610b85450a5d))) (q (q (w 0x256e27384f31239 0x10624afc25f02a1 0x12ac2a94965866a 0x13a419484ca8957) (w 0x25fe1a7806692d7 0x12fa33bc0bf0ced 0x18e24c0c347067e 0x159428646398b22)) (q (w 0x243412384969307 0x13424c2c2ef095e 0xcd44c3c419006e 0x126418584929313) (w 0x245c1a5864e9317 0xc4c3fe498d88da 0x21c1e2498f861e 0xca430689918832)))) (q (q (q (w 0x25d24c9c2d5085a 0x24a4353497587fe 0x265e3a1899584c2 0x265a4ccc9750e85) (w 0xe34131499b9326 0x14a2131c94b0e86 0x26763a1835f125a 0x26724cfc39308c1)) (q (w 0x2f4363866d11ea 0x1cdc1d287450a6e 0x158205ec7430e6a 0x20ac291840904d6) (w 0x204c4a186570c32 0x1cdc1d280bd083a 0x1d0429b87351336 0x267a05ec7430e8a))) (q (q (w 0x265c3a182d50e02 0x157a380c73d0e82 0x1c0439f84d5051e 0x20ac3a187410a6e) (w 0x23f2380c73d1286 0x14dc380841d0862 0x250c41587430e82 0x83406e86748e03)) (q (w 0xe9418e8523081a 0x195c30c87010e6e 0x2f439e88131286 0x1d143a085370e6a) (w 0xc4c27c40bd8e86 0x2f605e872e8ceb 0x2082380c9990095 0x1cbe20b85310192))))) (q (q (q (q (w 0x137205ec7010179 0x158429e853b04be 0xa3c3e748218ac6 0x266e184866091fb) (w 0x267619b800b0785 0x1452131c2630e81 0xaf40f0855f09a6 0x4e424d86c70faa)) (q (w 0x267c08d84010aa6 0xe3416a87430a6e 0x20ac40987d31296 0xe9434349a19286) (w 0x268420e842d0e6e 0x1cd44a582630e7a 0x98e3a289990e82 0xe943a1866d0c2d))) (q (q (w 0xb841f146178e6a 0x98e38082628cdb 0x1184200813910a1 0x106407683c490a3) (w 0x157c42883490826 0x10b44c9873d09aa 0x1d0c3a287410a6e 0x1002428c94b05aa)) (q (w 0x1cdc294861712d2 0xd7c4a582d510a2 0x250c41580bd0e8a 0x25d43a082630e7e) (w 0x1f1c3ea40bd8e86 0x46c09c813d0d8e 0x2f638080bc84c7 0x2f2294c3f3133d)))) (q (q (q (w 0x13e205ec74312ee 0x14aa30bc2d1095e 0x252c428c35305aa 0x1cd24b4c8f508c2) (w 0x1b1c39b80bb07ee 0x107440b8445085e 0x2ee3a080bd12d2 0x2f64a582d51189)) (q (w 0x2f2462c4f30a55 0x2ee05d874312ee 0x2c04383390831 0x2ea05ec91d078a) (w 0x2ee380874312ea 0x10e621c843505ad 0x132c26883570b35 0x16cc2e3819c8b37))) (q (q (w 0x1c06010817a8b8f 0x10641ce83191111 0x1c042484889882e 0x13a426547018926) (w 0x13c401b81ac92d3 0x25e2278c4cb09a2 0x14324bac4910612 0x2644209499989d2)) (q (w 0x268627682d69323 0xb0a4d1c0e1082d 0xca42ff49a5851e 0x162c2de819a8bff) (w 0x204c32b851e8337 0x26a6155856e934f 0x1ff22e1c5c30a11 0xe9433649ab8726)))))) (q (q (q (q (q (w 0x26661c989988cdb 0x14ca33ec67d0cd9 0xc3c30b49ad8782 0x26be0e5856c8c2f) (w 0x26c61ab834d0825 0x14b24d9c4f50ad5 0x16dc2c547d18fa2 0xc641b449b588d2)) (q (w 0x26e617987e6936f 0x20141f189b7080d 0xcbc1b54805904a 0x26ee27482d6936f) (w 0x1f9a4dec3cf0fc5 0xc944c849bf87d6 0x270e19382d69383 0x173a4e2c1c30359))) (q (q (w 0x1f8a0fbc1f70b62 0x27022e7c3db07a6 0x13b429549c785aa 0xf544de49c985ae) (w 0x272e1758364937b 0x15824b4c32712d1 0x7cc2c849cd8a6e 0xe9440249cf83de)) (q (w 0x274611585d0900b 0x14fa4e9c30b06d9 0x232a32cc5fb0cb2 0xb644b848cb8696) (w 0x2756042841692e3 0xd924ebc3eb06c9 0xdf444049d9864e 0x276e39082d69103)))) (q (q (q (w 0x1f9a4eec4e7131e 0x2a42f949df8612 0x234c1a684b493c3 0xdb418584f8896b) (w 0x27961a588dc93c7 0xdba4f3c37d127d 0x5e44be49e985ee 0x268e1e089a293d7)) (q (w 0x27b624883130fc9 0xb5a462c2d51189 0xd4c4a949ef86a6 0x104a4f8c56d0ad2) (w 0x202619288191012 0x20ea40cc8b105ad 0xdb241dc2f702f2 0xe941f249f385da))) (q (q (w 0xbcc39c840c93eb 0x1ce61b5836d0632 0x1cd41b683a512e1 0x27de1d283e292e3) (w 0x252a331c5370cc5 0x4e433f49f991d2 0x1ccc48280f508c2 0x24144ef467f8176)) (q (w 0x252c4fdc0bb0e66 0x12a33fc67f0886 0x234c331404b93f6 0x241407a82f30e86) (w 0x251a331c0bb0e66 0x14dc1b6866309a6 0x241407a83f70e86 0x1cdc21180bb0e66))))) (q (q (q (q (w 0x25c433f86c70e8a 0x2ec399890501ea 0x178c13a46638e6e 0x3d449f88ce8bc7) (w 0x19fe05d8733120a 0x25c6331842d132d 0x241416882630801 0x11843a189950e7e)) (q (w 0x1ccc48280f512e2 0x1d14331867f0176 0xc2448484f884c7 0x241407a894b0626) (w 0x241407a8263127e 0x98e33180bb0e66 0x98e131804b0e81 0x2722331c0f506d5))) (q (q (w 0x24144fd867f902e 0x11944a6473f84c6 0xdb439c82d90e76 0x2ec399890501ea) (w 0x4cc4bb84008e73 0x98c40b84610e86 0x2ec399890501ea 0x1b9406687388e77)) (q (w 0x118449686c70e76 0x1ccc48280f5102e 0x1fcc30d82630176 0x1cfc39e88e90e86) (w 0x2ec399890501ea 0x26e2363c7410e6e 0x15342b84739920a 0x4f41018159038a)))) (q (q (q (w 0x234c0c587390802 0x13cc23085110a1a 0x241407a894b102e 0x23a405d873304c6) (w 0x1ccc48280f50d8e 0x104a025c04b0176 0x20244fc46c793ae 0x3d4131804b085e)) (q (w 0x12e05d8733120a 0x12a05dc59904e9 0xd3c022404b8506 0xa0e23687e484c7) (w 0x1cb21a7c2610eb5 0x11b4268473380a6 0x1cee150875c8e73 0x1f9a39ec2970ac5))) (q (q (w 0x236417a873f879e 0x129c25484dc8e8b 0x20262ca88ba8953 0x24160f181e50b15) (w 0x24b614787fb1349 0x24fe221843f05ad 0x54241cc3911071 0x1a224a5c1e303ca)) (q (w 0x1cec364494d80a2 0x14b239dc4430882 0x1d2a4b8c3d7079e 0xae4373497780a2) (w 0x265e3968051132b 0x14424e4c46d12e1 0x21c20941d983b2 0xaa42b649f98832))))))))) (q (q (q (q (q (q (q (q (w 0x103441683e293f7 0x27f61c48460905b 0x24824ffc97b1251 0x2486033806b0312) (w 0x28060e281c70add 0x16aa0bec18702f9 0xb5a2d5c91708da 0x11b44e489750626)) (q (w 0x28160e285109407 0x40408181c90089 0x21ae069886a808b 0x1b0a503c2eb05ad) (w 0x20a420b4a09852e 0x18f432a88889417 0x1fee3fd82c29113 0x88a506c0830299))) (q (q (w 0x283e299852d046a 0xbf61f8830905f9 0x14ca508c3bb0a65 0x284e1dd852d046a) (w 0x14ca50ac1b510e1 0x285e1dd8a130446 0x2692468c90f11a1 0x5ea404c1f51012)) (q (w 0x12462488499030e 0x236239fc73f1261 0x27142654a19879e 0x243446849c589a2) (w 0x287617984989437 0x21c250fc2f30921 0x147a0afc16702be 0x134c267416788ca)))) (q (q (q (w 0x16f62de858a9443 0x752291c6550a45 0xbcc39f4a238b9a 0x26fe1e789be8e7f) (w 0xb2e165847510e1 0x1b6a512c28f0e11 0xbbc4684a27852e 0x79c4d24a2987e2)) (q (w 0x28860c78a209457 0x2272516c3710a0d 0xe0c4f142ed85da 0x278e0ae81d4913b) (w 0x81e103829304e1 0x24a407a844308c1 0x1c8c494429387fa 0x1182391c38908c2))) (q (q (w 0xc2c17f4a2f9196 0xbfe18482fe9463 0x24a2519c38906d5 0x94c3cf4a3586f6) (w 0xf401f8870946f 0x13341a684d0807b 0x28e602886f8807f 0x28ee3c080530d2d)) (q (w 0x28f602980610d09 0x28fe376804f0d19 0x290e0348a41947a 0xf92522c8430095) (w 0xca445f4a478152 0x1bb406586ce917f 0x32c36d4a498ebe 0x1332525c76b0df2))))) (q (q (q (q (w 0x290452244eb89d6 0x227e44f8574948b 0x342f34a4d851e 0xbea527c00f0012) (w 0x11b424c4a519316 0x2956236849294a7 0x153252bc3d10785 0x26bc2b4454d9146)) (q (w 0x152e2a6854a9147 0x143a2a6c3930a25 0x18ac0ad49af89ce 0xefc17e4a598b22) (w 0x106c487833894b7 0xece1d982d694bb 0x188a52fc8a50f05 0xb4c22546238a6a))) (q (q (w 0x1bda530c8f505a2 0xe5416b4a6389aa 0x2904372438f871e 0x299624e8504872b) (w 0x23ec4454a6783d2 0x205c2b748fb89ce 0x281627a8a0494d3 0xe5c1c181f90729)) (q (w 0x77a1cac4f51202 0x143c0df84eb0916 0x205c47c839294d7 0x3c21cac4f5072a) (w 0xc7420548f98072 0x29be1cb82d694db 0x249a072c0e5082d 0x1302493c57909aa)))) (q (q (q (w 0xc4c4cd4a71832e 0x95c1fc86a09337 0xcb42f3821f0dce 0x1bf44b684ed122e) (w 0xcb623685331392 0x5bc111800b1389 0x20941f14a7382e2 0x108c335855c904b)) (q (w 0x1bc42eb81070d86 0xe7437783c1010e 0x29d61dc85e68cd7 0x14d42a782370cd5) (w 0x29d41e0807f0fa2 0xd4c27686ff12da 0x15f4269835706b6 0x25a419386f9122e))) (q (q (w 0x19ae37e846d05aa 0x29d63618287020d 0x293c2588a730925 0x13442d581c30356) (w 0xb5a0d5c46d122e 0xbdc175866b12e2 0x19ae16c846d05e6 0x19ac201832d066d)) (q (w 0xcb451486f0865b 0x6b40b7898b05f6 0xec335846d149e 0x15bc16a896c865b) (w 0xbec514898d066e 0x6fc0d087010616 0x214041832d02aa 0x1c044821b043e)))))) (q (q (q (q (q (w 0xec264866b08da 0x14440e28a4e865b 0x6b2201c4b10ade 0x12dc539c155056a) (w 0x1f442a282230806 0xb541a480ef12da 0x25e4264898d066e 0xcb42f382f105f2)) (q (w 0x3be236866b0076 0x32413881071411 0x6fc4a189610bbe 0x15dc5398a4f0382) (w 0xf742a182230dfe 0xb941da852d0a8e 0x207c077832905ae 0xcb42f382f905e2))) (q (q (w 0x1bf4335846d0dd2 0xa04102803b031e 0xbec00383c281df 0xbe41df85e6820f) (w 0xb5c19481068383 0x193c1e085e68503 0x70414082d105e2 0xec077853306ce)) (q (w 0x3be335846d0992 0x26741e083350bcd 0xd40348a3c8503 0xcdc4ea85e6865b) (w 0x6140b786e5065a 0x8d42778565149e 0xa04296853312da 0xbbc178830d1316)))) (q (q (q (w 0x19ac37682d3060e 0x11b4077803f099a 0x20c51482fa82df 0x12da140c007010a) (w 0x5cc4bc815509d6 0x150c14085e705f2 0xcd41da852d0a8e 0xb5c1b384cd0cd6)) (q (w 0x11b4077803f02de 0x157c2118a748503 0x15dc3eb86690aba 0x14b437f853507ba) (w 0xe417d83b11272 0xcdc2278005006a 0xb5c17282810de2 0x133401f84d302de))) (q (q (w 0x19ac376846d01de 0x151c0d540ef8dfa 0xd9c1d889390a5a 0x25b20b7c46d05aa) (w 0x5bc16b84ed07d6 0x245c335800505f6 0x25b20d5c46d01de 0xbe40e0816f1342)) (q (w 0x5be077891708da 0xb5c08384ed12d9 0x6ac0b789c908da 0x6ae07789170cd6) (w 0x14b42a3854302e5 0x19220b9c2d5076a 0x1a141bb8503104a 0x15f40c5839d00d2))))) (q (q (q (q (w 0x13b437c84b712da 0xb5c4b5835b06a6 0xbec24d801d02e6 0xb64377881f12f2) (w 0x134c37e866b0dda 0x3bc26889170386 0x5ba00ec1ab08da 0x6ac00e88b9006e)) (q (w 0xc2423680ef09a2 0x13a425782d6803b 0x12dc16885aa81df 0xd9c0b7c54501de) (w 0x124452782170a5e 0xec0d481a5122e 0x11b424c8187000a 0x6b20b9c01d0cc2))) (q (q (w 0x22410c85e702ee 0x5ba0d2c52d0a5e 0x132452781a50a8e 0x11b424c81870386) (w 0x5be0b9801d0cc2 0x6960ba82af0359 0x1b9c0d4c2530df9 0x5cc0ac81a50357)) (q (w 0x706236801d0932 0x22410cc2850bcd 0x14bc1b3854e8503 0x68c0b98281050b) (w 0x61c0e08a4f0aaa 0x74330846d0932 0x1c10f84908503 0x15ba10cc4990432)))) (q (q (q (w 0x1fcc30d8407083a 0x245c18c86f90afa 0x1bf41ce81bf02de 0xa0437f83bf0bae) (w 0x86429983c10de2 0x293c0d181730342 0x11b424c81870382 0x1442178c01d0cc2)) (q (w 0x94c3734307872a 0xbc42f38179061b 0xa0437f86fd060e 0x6840d182190a66) (w 0x5bc0e08a4f037a 0x11b424c818702e6 0x27b20b7c01d0cc2 0x5bc266801d09ce))) (q (q (w 0xac4111417388da 0x290a0d0c15902ea 0x134400e82190666 0x68e372846d02de) (w 0x67c12682550b79 0x19442e681d5005a 0x1a434281eb0a0a 0x68c133821d0dce)) (q (w 0x153c29781a10dca 0x12dc1698311062e 0x12e437986e10dfa 0x12640c3815d0936) (w 0x15e4269801d0cc2 0x6c40ac86ff0df2 0xfc27d81cd038e 0x11b40b784cd02e6))))))) (q (q (q (q (q (q (w 0x5cc4e480ee82e7 0x5bc266801d0cc2 0x86c1b3417388da 0x61c27580ef149e) (w 0x133400e86610932 0x67e0b9846d02de 0x13bc4b682d30505 0x61c044821b149e)) (q (w 0x133400e86610932 0x67c0b9846d02de 0x293c277854e82e7 0x5642a284fa8343) (w 0x5cc29783670342 0x5bc266803f033e 0x743308499030e 0x1f7c492401d88da))) (q (q (w 0xc4425b416f88ca 0x67e168892882e7 0x6861c383991481 0x22720d1c01d0df5) (w 0xadc37441b185a2 0x232c1b541c1855e 0x86e21887fe8433 0x1a22126c3f301e9)) (q (w 0x152416b425592ee 0x15b41a988d48503 0xbc618788cd14d2 0x114c47888df0e99) (w 0xd4131430786be 0xc5e2a1867884c7 0x22ea196c57b1349 0x3c38c43958af2)))) (q (q (q (w 0x100e2bb89cc87bb 0x291a275c5791159 0x11344fa452f88aa 0xd76227835c8a8f) (w 0x258a2a4c45110fd 0x113c336455d889e 0xc3e18788e88acb 0x299a165c1470595)) (q (w 0x11ec32c45bd8afa 0x19ae227867c8cb3 0x1f82336c5811011 0x15e42e146798afa) (w 0x137623c84dc8b87 0x12a233ec44d1059 0x5040af44a988ee 0x57e23b84a48283))) (q (q (w 0x199a0d2c1a50491 0x15dc37144a588ae 0x1b8e22689f68ccf 0x28aa372c57b1259) (w 0x113c34347198af6 0x1f7e2bd88fc8d0f 0x184a3f0c57b1499 0x1134402461388a6)) (q (w 0x202614687ce900b 0x18e2c4859d00c5 0x1626002800701e1 0x24d22cec1fd0a99) (w 0x120a412c66108da 0xcbc457482d88ca 0x84246817c90ff 0x1216170848482fb))))) (q (q (q (q (w 0x1236249898b096d 0x124e3da849d0f85 0x1334265803b0359 0x22b62df816a913b) (w 0x1f32256c6390959 0xfc27d4639865e 0xab42b648bb899a 0x34007863691ab)) (q (w 0x294424c48f18012 0x1e4c29b879691fb 0x24d618e84c4925b 0x147a023c35b008d) (w 0x152c4d9435b874a 0x110c467451f89ea 0x34007814e8a97 0x3c0a449638012))) (q (q (w 0x267629b875a92ef 0x14b24d0c45f06d5 0x7ac34249a58776 0x27362d888ac9367) (w 0x25162bb89450805 0x19a420486230ac1 0x188e3f987d70c36 0x1bda4eac2e10dd9)) (q (w 0x12a42a9401d803a 0xec45c49f58aee 0xfdc10c49f7806e 0x86622c88f31206) (w 0x1ac4229836d0d5d 0x28a646688329413 0x2066215842d1031 0x240e4668a291206)))) (q (q (q (w 0x10ac16b83091411 0x10ac16b8835085a 0x211210cc219085a 0x15cc09482a103ea) (w 0x1b0434f86bf093a 0x205c35d843f0d02 0xe041c380f50712 0x240c35b821906e2)) (q (w 0x114c46f86b08433 0x86610c88f30d5e 0x24006800f0d49 0x3c004814a908b) (w 0x1df40b2874a91e7 0x282606586d29207 0x2822449c1971125 0x2643584a0981ba))) (q (q (w 0x3743614a298152 0x11443764a2b81a6 0x26c3b04a3d889e 0x1d32521c6ab0dd2) (w 0x291e51486a90136 0x65c34a804f0ded 0x288e5118574949b 0x293e3ad81650f65)) (q (w 0x1a6634c804f0df5 0x286a528c38b0a25 0xc4c4654a678776 0x29ce1dd84171172) (w 0x285253ac5791249 0xb0a50ac1d5005a 0x82c11f4a7783d2 0x16042bf87bc8417)))))) (q (q (q (q (q (w 0x29ee26a8a7094f3 0x1bd253ec4431251 0x14c253fc6b70246 0xf5c200421d843a) (w 0x178e2f1840a9503 0x26d629b853d1369 0x296214dc29b12b9 0x14f62af85370a7a)) (q (w 0x5b24aec17712f9 0x157a4bec1d5002a 0x25f252cc5050aa2 0x12024bec58b0b72) (w 0xcbc4fc4a8386d2 0x2a1e198836a950b 0x1382544c0d90b05 0x1443bb44e18b66))) (q (q (w 0x46c16145b38d1e 0x1a3c1cc85109517 0x15d2547c4d3151b 0xc9c26740bb8176) (w 0x13a419484ce9523 0x207c19785d69527 0x2a5e5178a32952b 0x1b4254cc9df05ad)) (q (w 0x494090868f13fe 0x5411f4a9b8d62 0x2a6e0918a9a953b 0xf0e29983670785) (w 0x12ee2b184bb0815 0x270616a842d1381 0x26ba54fc0a50b05 0x240441449af8962)))) (q (q (q (w 0x277e4ef84009543 0x1182551c3ff102d 0xf2c2a04aa585e2 0x8cc11a856c8797) (w 0x2aa621785d6954f 0x2aae23083fd071d 0x2ab6236896b1405 0x2184557c35705ad)) (q (w 0x2ac6401899f0a22 0x3545444ab38732 0x2ad645884009513 0x24a254fc09f153d) (w 0x2ae62308ab7885a 0x227a517ca2f06d5 0xf2c292489f832e 0x196c23383cb8a42))) (q (q (w 0x2aee2c585910b6e 0x1ce445780371389 0x1843bb832f157b 0x163255fc46d0e6a) (w 0x752560c05b00aa 0x150c2b64ac38322 0x2b1e2738510958b 0x79c3c8868f0732)) (q (w 0x1182564c1e103d2 0x2b3609a8acb8732 0x1ac2567c99b05ad 0xe644b94ad19252) (w 0x2b5652386ee95a7 0x209a56bc2b5104d 0xc742f14ad9856e 0x2b6656c86ee8bc7))))) (q (q (q (q (w 0x27142688037115d 0x71c2674037865e 0x7a43ef41c7837a 0x29ba56ec79115b7) (w 0x65c1384a6f8722 0x9c403b89d095bf 0xad439a4ae184ea 0x11b44ac4ae3904e)) (q (w 0x2b9e1cb88a095cb 0x1314574c34109c9 0x17745704aeb94e2 0x65c16185e904be) (w 0x9d406785d095db 0x18fc57540cf84e2 0x1b4432280cf0bc2 0x2564154859108c6))) (q (q (w 0x8e4387878b0452 0x1d840cb8555104e 0x8c0c640cf8a2e 0x294424b891905f6) (w 0x5c625881710a26 0x63625783970a25 0x15ac2b684f311b9 0x85c2a280cf0a62)) (q (w 0x13f441381710e22 0x150c16b40cf831a 0x11242b7856d09e6 0x5c6143828d0da2) (w 0x1e2447f841d0bc5 0xb5c2a183170ad2 0xe2c1c882ab0eee 0x33c27a851114d2)))) (q (q (q (w 0x6343b0819702e2 0x5c60f487ce819f 0x16441a0864509c9 0x120a17dca71098a) (w 0x2b840cb81d1136a 0x134c24d855f0a6e 0x1a3c1cc85110a26 0x7940f188bd0f22)) (q (w 0x16640f081e903ce 0x15d43ef88130cd2 0x1c3c3c5878d0fae 0xa3c2bd88270472) (w 0x84a1a0c7950ec2 0x1cc56085d504b6 0xa3c06e85f304e6 0xe462ee85a50a2e))) (q (q (w 0x1dc41c88abf0f11 0x73c11c87610e1e 0xe4641382b70dde 0x6344b889bb0a21) (w 0x1c640f0868f0732 0x1d841c885e9065a 0x1e543b08add08da 0x79c54643918682)) (q (w 0x134c26d8aed03c2 0x15ec41382390f16 0x29c21cbc761051e 0x78c31f86690a7a) (w 0x1b942f085dd03ca 0x65c147857b04ea 0x4e41da840089cb 0x1b4421c87ff082e)))))))) (q (q (q (q (q (q (q (w 0x1bbc06e80cb0f12 0xe5c27280c9056e 0x1e3c0b887910c2e 0x1c3c3c585170722) (w 0x1d84147857b104e 0x2b8c1a0847d0f2a 0x2a3c2af43418f2e 0x1f7c33481e103ce)) (q (w 0x24b456d87910fae 0x1e5c147857b0682 0xd0657187950ec2 0x17a41b8862d1505) (w 0x1274231832d0b86 0x253c3c8866503d2 0xe463cb878d12a2 0x175c1c8846d1579))) (q (q (w 0x1d8415b8a95103e 0x2b8c0e78795104e 0x19d42dd43918682 0x207c2eb8951070e) (w 0x16f229ec827056e 0x7a426a832d0b2a 0x1d843c6853d0f22 0xd0457187950f2e)) (q (w 0x25ca29ec3910f1e 0x44c377456b8862 0xe5c2728595856e 0x145c413870f0f16) (w 0x165437243978ec2 0x11f41cb879103d2 0xe443c781970a7a 0x1e543b08797104e)))) (q (q (q (w 0x175a1c8c34115c6 0x9845684397856e 0x207c2eb89c109cb 0xd041c88827056e) (w 0x13b41cd43418f2a 0x118447a89ff09ce 0x111409c856f102a 0xa3413086d10d62)) (q (w 0xe462bf82c3050e 0x4e440a89ff0b65 0x202413086d10d62 0x248c1c8439b8afe) (w 0x1e542bf83411592 0xe463b08ad70e6a 0x252a29ec57f0fad 0x83c1cd85959582))) (q (q (w 0x1e2c3b889610412 0x3740cb857f0e1e 0x1ac409d88148737 0xa3413087770da2) (w 0x13c16180610d1e 0x12cc16b45b38afe 0x11bc4ac89710e22 0x144c41c80cf09ea)) (q (w 0x1e4434783990a22 0x7a40f381e503c6 0xe6c3c985b303c2 0x14f42f48761104e) (w 0x2b5c39a83910f1e 0x33e56c83410f2a 0x248a1c8c21f1359 0x2a921cdc7950afe))))) (q (q (q (q (w 0x98436886b10272 0x15fc1618287051a 0x1a3c41c84e48967 0x7840f481e70f22) (w 0x1e24217839b0966 0x1e5456b8735019e 0x1b42067c3410ec2 0xaf4532439b851a)) (q (w 0xe5c413453d8afe 0x62c38845b3819e 0xe1c288850d1402 0x8dc41382b7103e) (w 0x8de217856f0ad2 0x1f8c26585270a55 0x207c2b48a950b9e 0x65c08982748a4f))) (q (q (w 0xa1c37785270f1e 0x17a42ee82b70ade 0x8dc3c881e90586 0x16cc217856f050e) (w 0x209c3b08ad70e6a 0x44e06785730682 0x17a443389330985 0x1e5211bc1970966)) (q (w 0x44c1a084f309ca 0x205409c839a89cb 0x9842f886b10586 0xe6e0f485bd0ca2) (w 0x13b448489bd140d 0x141c1b882370f1e 0x1e3425985ef10c6 0x33c2b987610736)))) (q (q (q (w 0x10bc08984d30f2a 0x1e440f483410b66 0x44e56b873509ca 0x44c11bc2b7103d) (w 0x2aaa067c0cf104e 0x2a6c56c4113827a 0x1b22067c0cf0683 0x1c7410a439b84a6)) (q (w 0x12ce2588a50842b 0xfa2272c0610d9d 0x852293c2c50592 0x1dfa03bc14500ee) (w 0x92c2c5421580c2 0x16ee02786968b67 0x1a0a2e1c04f0d39 0xe942a445e1809e))) (q (q (w 0x178e03087848a93 0x21ec1a7c34f0d51 0x291c04e86a08c5b 0x34479465187be) (w 0x1ac62768a908ceb 0xc8a326c64d0a11 0x8041ee4323867e 0x139c3dc41ff83fe)) (q (w 0x94c344433f8f7a 0xb0c0f386e58d36 0x1c4603086f88e1f 0x1ba238cc04f0d21) (w 0x1cd63af871d80c2 0x1d7a3c6c04f0d15 0x1c74025479380c2 0x1e5e10286328e3b)))))) (q (q (q (q (q (w 0xa3c3ef81d30175 0x11dc2a9480981ba 0x2a43a748dd88f6 0x35c43747898f12) (w 0x106020810490df 0x1d1a082c23507b9 0xaac020423581ba 0x21f643e87b88083)) (q (w 0x2ba479c4b10a25 0xc1432c40af8b3e 0x12ce10084b28b3f 0x16e648285b902d9) (w 0x5c232cc57b1011 0x83431941718b02 0x12160b284849013 0x1b7247fc02d0b19))) (q (q (w 0x94c3c2439b8736 0x1dcc3ed49098e96 0x9da3b9c71f0f4a 0x42c2044277832e) (w 0x10323edc3a50a8e 0x19d2190c0db0642 0x248e0c58919837a 0x1be2496c7110f01)) (q (w 0xf741e149339366 0x1c7638e875e92e7 0x26b63b581970f6d 0x26ce3c081eb0d19) (w 0x1a022ddc5bb0df1 0x258c4b949b5809e 0x29242d64973801e 0xb843d749bb80c2)))) (q (q (q (w 0x292619789c49403 0xfc2538c4e71139 0x3743d0448f891e 0x2fc0a74a838ede) (w 0xdb45204a8d8172 0x27b617989ec951f 0x2a463b781970f75 0x36006800912ed)) (q (w 0x1a6a326c49d0c99 0x251a4bbc78500a2 0x52c2684a9b89aa 0x1a6c02987849557) (w 0x11e0e68046957b 0xc820e6c2390ca1 0x15f4532432188a2 0x10f621e867a8ca3))) (q (q (w 0x147a256c4770959 0x50c0cd451f82b2 0x138623c84e08337 0x23b233dc455126d) (w 0x11343ed48ed828a 0x1f6e2c08820889b 0x10f2227c44f14d9 0x15e4075443d8a86)) (q (w 0x19d60e1867481d7 0x1e32410c9d50de9 0x26c49749378196 0x2996401840093ab) (w 0x47637c811d0db5 0x29b623087cb1321 0x299255fc3fd133d 0x10bc42648e991d2))))) (q (q (q (q (w 0x2b4621784609593 0x192e328864b0bc9 0x2b5e34980510ef9 0x1aec37c89d50db5) (w 0x12a4eac7910ed6 0x47435d4ad9856a 0x2b7630688ce823b 0xeec2094ae38776)) (q (w 0x219614b886495d7 0x2bb63c280610e85 0x2822577c2f312cd 0x1f8a578c0c91416) (w 0x28243784af3885e 0x52c45d4af59456 0x1a9613086a49177 0xdaa57bc1e903a9))) (q (q (w 0xadc37c4af98076 0x2bf6197858495f7 0x10408182a9001d 0x23401280270892) (w 0x9615b8710801f 0x105a020c3b10a61 0x4c47f4aff8876 0x10ec36e48ff82a2)) (q (w 0x1d0e15a87429603 0x1d0a581c2890425 0x2c163c2874380c2 0x2c1e0a281470a49) (w 0x147a584c88305ad 0x2c2e5388887037e 0x2c3616a837d1611 0x29c2587c19904e9)))) (q (q (q (w 0x2a82588c887037e 0x22041b645678ace 0x2c4e0d985d09543 0x14ca58ac32f1555) (w 0x2a1a58bc085010e 0x2e45334a878716 0x228e45188d49633 0x1e3a46ac2b70b11)) (q (w 0x1faa3c7c6f708aa 0x1fae2b98a7b09aa 0x28f437884570ef1 0x29ee13086a0947b) (w 0x3d258dc4550272 0x2a2a58ec46112e2 0x22243ff828d0bd6 0x17ae2b985890d86))) (q (q (w 0xb5a3ffc92914f5 0x1622444c0f513e6 0x10ac4838b1d1636 0x2b244a982f09517) (w 0x1bfc2f58b1b08c2 0x2a2c37d885b0fd6 0x1bd424e88890856 0x216440f846f12a2)) (q (w 0x115437c81e90f1e 0x1fac21e86fe8bd7 0x11cc24d837b01ea 0x126424b886908c6) (w 0x7a42f5817905ee 0xad441f881f0df2 0x1e3c06784550382 0xc943ff42f7856e))))))) (q (q (q (q (q (q (w 0x216440f82f7129e 0xbde0678455056e 0xcbc1b589bd01e9 0xbde15b881f05ee) (w 0x1ffa2f5c9290d41 0xabc17b47eb88aa 0x208c07f88d485ef 0x153c52e89b10ade)) (q (w 0xfcc1fb88cf1186 0x284c4d288d91226 0xbdc05f80050776 0x3d447182d68a9f) (w 0x2fc1fb82f51432 0x290442142f585ee 0x10642c4813b056a 0x14ac1a9834d08c2))) (q (q (w 0x10bc17a88cf05aa 0x14ae237854f05ee 0x1e1c26a81e90c95 0x115c3bf878114be) (w 0x115c3be464b94f6 0xfe432547ff8dea 0x216e1c78a408c97 0x210c3ff864b10ad)) (q (w 0x210e09186ae8c97 0x14ac17a82b50c95 0xbd6237854f05ee 0x14ae37c84570f01) (w 0xbd615b82af05e9 0x153e17b838710d9 0x192e35084570d5d 0xfe4325826110ad)))) (q (q (q (w 0xbd42a782f70c97 0x11cc24c42f5856e 0x5e433b82f90776 0x13c217ac2f705ea) (w 0x11c446788bf0652 0xabc17b82f515c6 0xabc11344f1856a 0x89e25b81570492)) (q (w 0x144426781c70359 0xe4c15782b5038f 0x233c194822701de 0xbe424b83af07ee) (w 0x2b8c27881790cee 0x1417b80bf05ea 0xbd61cb8227800e 0x114417bc2610d65))) (q (q (w 0xfe442984cf94f6 0xadc17a822709e3 0xbd64258ade844f 0x33c22a88790bcd) (w 0x11bc1c88227055e 0x2bf22a7c237056e 0x153e11b854f044e 0x21e61dd82430a65)) (q (w 0x22d40a6842d108d 0x14cc1c8822710f2 0x115c38648798776 0x90c17e470d8bce) (w 0xeec113853310f2 0x1bfc22b87868487 0x90c56e846e90f3 0x1c52121c54f0776))))) (q (q (q (q (w 0x1cda2a7c5e708a2 0x150c02047158e32 0x1acc22886a08083 0x90c27883968e33) (w 0x3d41d888b48487 0xadc121439786f6 0x187422a85e68487 0x1e4422a86f88763)) (q (w 0x27043f588588bcf 0xabc06785d7103e 0x226c405461d8486 0x207c4e08aa9108e) (w 0x1a9239bc00b0bae 0x9241138637016a 0x89c0a681490c3a 0xbf419288b48d4b))) (q (q (w 0x1a9405c83bd13f2 0x1a9630e8227085e 0xece1fb83b31169 0x1a943f5c4f10c39) (w 0x12742b988408d4b 0x157c1578a249017 0x13542b985371016 0x89c00886270e56)) (q (w 0x89c31286210c6e 0xeca310c6a50486 0x237c4fc4625864a 0x2e41de82fd0c4a) (w 0x188630e82270c42 0x188430e83f9099d 0x1c32267c62110a6 0x2bcc3324621962a)))) (q (q (q (w 0x2e41de860d05fa 0x90c23882270c42 0xeca310c4cf0c3a 0x28f42a780b9118e) (w 0x187411384cf0c42 0x211c1d78662899f 0x192c21783310a9f 0x1872310c61d099e)) (q (w 0x153e26783310a9e 0xcc430e80f51181 0x153c215842d099e 0xcae19584128a9f) (w 0x1e0a1f6c3ed11c9 0x115c3bf462588ae 0x189437d44578dee 0x133c1f6861c8c4b))) (q (q (w 0x59c32985e487db 0xbf41ce88570a6e 0x14ac30e822707da 0x90c312862110f2) (w 0x237c2a787ff08ae 0x11c44c341678c3a 0x133c0b38243066a 0x59c19a86210b36)) (q (w 0x1fac267824308e2 0x12fc31d850282cf 0x223c48542438ae6 0x10bc42681590396) (w 0xb541a6899085fb 0x1e54229878487db 0x59e15b816688af 0xe1c11382ff06d9)))))) (q (q (q (q (q (w 0xfdc58442ff82ce 0x104a267c38707e6 0x12d4295c8eb07d6 0x133c1c383f708b6) (w 0xcbc22d852a8a9f 0x1182295c1670a9e 0xbfc1c3852b11be 0x59e17f84f102ce)) (q (w 0x59a17fc4b506d5 0x192c11b8167856e 0x29ea0b3c2b702ce 0x106211bc0cf08aa) (w 0x8da25ac33111ce 0xec44fc83251252 0xabc1138859096a 0x175c40c85d7103e))) (q (q (w 0x8de15b8167103e 0x12d611b883302cd 0x8de25a864b046d 0x8da195c32b1239) (w 0x233c40f4237856e 0x12d611b8387071a 0x207a278c851119d 0xd24467452b8c96)) (q (w 0x24cc22a868e8a9f 0x1ba20f5c5e703d6 0x33c196861d88aa 0x187630e87608c43) (w 0x189611b824d0a55 0x191a2f5c12b0bd5 0x27e420c814f09a6 0x218c54a86650a0e)))) (q (q (q (w 0x188433685ef0f1e 0x33c22a86850bd6 0xad415787c70c3a 0x18942eb85e7103a) (w 0x12d41b882270ae6 0x8dc295837b0712 0x187622c82368bdf 0x1f941d8836313f1)) (q (w 0x12d411384730e6e 0x8dc295838102ce 0x18742f786250bae 0xa1c269893c8703) (w 0xe042e7890b0ad2 0x33c22a86850bd6 0xabc07a82b50f8e 0x17bc31285d70bce))) (q (q (w 0x12d41b885730c3a 0x8dc295837b0712 0x20fc0f583948703 0x126c43388490c92) (w 0xe442318243097e 0x1c0c18c836309aa 0x104c3c7843d0762 0xed43398847082e)) (q (w 0x175c2f380f5101e 0xe241bd83810c4a 0x59c11384b50a56 0x59e15b823706e2) (w 0xc320f5c325119d 0x1b1a113c16708aa 0x1d3211bc52b03d6 0x90e0b386e708aa))))) (q (q (q (q (w 0x21640b38227104d 0x14ac1268237044f 0x1b9c228874e846f 0x95c38c424d82ce) (w 0x214c12685d707f2 0xc3619388ce849b 0x204446984e9119d 0xdaa1c0c3f7061a)) (q (w 0x1fdc30a430d861a 0x89e11b8226872b 0x3d20e6c1cd15a9 0x8de1c3837b087a) (w 0x26e2113c2270499 0x237c11343b187e6 0x24a412b821888a3 0x1144113842d0486))) (q (q (w 0xdb2113c45110b2 0x27942cd4243901e 0x932172c2e512da 0x59c1a74227844e) (w 0x10b61fc824d90f6 0x59c3a587330d11 0xfe443d8227026a 0x114623082270572)) (q (w 0xc1e0b383070e95 0xfe410c825711dd 0x866228830711be 0xc1e16a83b51239) (w 0x1184228c1330c59 0x206c461822702ce 0xd344eb42198432 0x18b222ac80d0a5a)))) (q (q (q (w 0x59c22844b587f2 0x86610c8a2f044e 0x53a113c1531175 0x53c113452b90d2) (w 0x3a60748964844f 0x8640b383ff0c59 0x15a615084ea8433 0x59c3a684530e95)) (q (w 0x1d5c12987bc82cf 0x15ce1a4833888a7 0x1f0a2ebc2530eb9 0x17ae3ae85e784a6) (w 0x115c216825302cd 0x28d410c4167885a 0x1aea0b3c167049a 0x9363ab821984a2))) (q (q (w 0x1b2a216c8c3060d 0x1ef222bc6ab024e 0x1a0a2f7c5770af2 0x102230ec1250242) (w 0x1b4a310c16701ba 0x1a7a312c6f10242 0x1e5c311463b8246 0x191e069862382ce)) (q (w 0x188a325c1670fbd 0x18456c4623851e 0xa5c323465382ce 0x199653186f88c8f) (w 0x18b2336c0610095 0x188a339c3f9056e 0x15ec20e86731456 0x188c17b879e8c47)))))))))) (q (q (q (q (w 0x18ea311c54b07f2 0xc7448f463b8242 0x1a9613086c08d1f 0x188e31183f90f86) (w 0x1b1e37681250d19 0x1e7a381c57f0f09 0x59c336470d8afe 0x1c660b387d68cdb)) (q (w 0x24020c6c1fd0319 0x96c2c5473789ce 0x1d8651582728e9b 0x188c3c7c3f7102d) (w 0x1e560b387ce8c47 0x1e5e2bd857f0f85 0x1db43e3c2610d55 0x1f7e157862c8faf))) (q (q (w 0x18ec35081270d85 0x1fae12987468fcb 0x1440f0806b0d15 0x1fac15b86e90f9e) (w 0x59c36582a10ebe 0x1f3c1fc84568f9f 0x1dbc225835106b2 0x188c3b6845b0c46)) (q (w 0x1f7a1acc3f30f2e 0x1b7a1acc35907f2 0x94c3a744578242 0x1a4c0b2868888b7) (w 0x110c30b82d68c47 0x152c1ac443f887e 0xd5c1a581a686b3 0xf441ed821c834f)))) (q (q (w 0xf4615a871c843b 0x110e3d781650ead 0x2af21acc78f06b1 0x184418471d8afe) (w 0x1b0c09486848f9f 0x180e0b386028fbf 0xf423fbc4e714d1 0x18743ef43d182ce)) (w 0x1f7e52f87848c3b 0xf8a08ac1670229 0x59c20543e382ce 0x10260b384088817))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600871),(7,626446022704158281875865084041),(8,1053922586415644778),(14,1094501713648107550),(18,1080964523399700527),(27,8670987648569691291822),(30,16616688715103144019930474951534026758),(31,129207784546474),(32,1139544310817661106),(34,544755278406032920444406988938),(35,130302598029450),(37,11677712430),(49,193138595101796551330933850118),(59,282270278373146871828672757766),(87,118477903405421912725274630),(93,4722789854223926640666),(94,599233709292125307270466224332),(103,14362820694),(114,990912328639144093),(116,1058466873409265803),(117,4612194984015461744688),(119,8892398125847945208020),(121,981886983952629915),(122,14228791503),(130,134702188298408),(131,65894353330339971014918343),(137,14765203601),(138,1288047087694594070),(142,8855148809893817745441),(160,2089335797133173826439968242941962),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,14905419600110310195234),(169,95117554827398),(173,194621209362531),(175,2454431560583041301546289728946210),(179,95),(181,10846928735012546469894),(182,10847144912192706764806),(183,38689869460746878073749542),(184,508958438966288416),(185,131957033410728),(189,819750800968704134),(190,128106460790951),(198,1085494517279613073),(205,247605539200129040543652315146),(206,10994736874783114616842),(207,1646745),(208,132505178193967),(209,1058472916629209118),(210,69822218392811115683954826),(211,1058467422225785007),(212,10603651102),(213,12215107614),(214,837765199746654346),(215,1053944578930204810),(216,1135039612953682121),(224,12281397278),(227,596758434229817130051825942666),(230,7896026205551489114135),(236,1085497266528444587),(245,120410953343179),(251,2271877479334687806636249575604240),(255,1085466478256726161),(259,11585118260682304167978),(261,11437247068317056942099),(264,11289668611578937106450),(265,11289920813158069854226),(266,1053955569616281631),(268,131951596798007),(269,120407261946010),(270,1094496219781619895),(272,1094477525801844870),(273,837769598330101906),(274,1089973376620331187),(275,9298240006262598221958),(282,6863008500583537827867),(283,1139544312092696783),(289,121510733406406),(294,131953610391664),(298,927841588460568607),(305,111611974123661),(306,4427461800660425834520),(310,7505387856700126030729720984199195),(315,94904624852840169098043423),(318,851278747542053002),(319,8486466158589753491595),(320,1139545409590984885),(321,8966198612941531054278),(322,1135040711928217778),(329,113810192179353),(332,145657470096019569166547312004427082432546),(333,15089999657227509891106),(334,626470506182420868841535291536),(355,2028466290842674116885172300431366),(357,29922832695026112912244742),(359,14794739153262386675778),(366,132506923425997),(370,76171292834334579202171080),(374,132505044328583),(376,16980254908),(378,94909974701381909530165295),(379,119856968966234),(381,33067857343278268256500813882572209388418291269666),(382,139104463052973),(383,76171219020333936612597960),(387,8966171583096624423118),(390,129207046373583),(391,1695945),(395,1139544312226996437),(397,4746653365566915466453483746058440),(400,12765628834200420605963),(401,262471398731836522570574807046),(405,8634067138824709456011),(406,1441220604195110944),(415,1139541005906608234),(416,14362001441),(423,12215058486),(428,1094496220117393614),(429,13651113095330339184727),(430,100949254004974105169363023),(435,133605831123122),(436,114363102478407),(448,1085496717242663119),(455,14228791441),(456,1094498968963309715),(457,16174973137),(458,108206535633355625212993634),(459,1094492920978464918),(461,12215091228),(469,12470404365078758055954),(470,12470512451469814947858),(472,15503909071),(473,968387733029568659),(476,129206576603275),(481,8966135553199758000274),(485,921139219441970303187357696050),(488,927843790101921850),(494,98968060395688),(497,188022327492678),(502,8929291605748087439565),(509,14430077081),(513,14020088512500852293692),(516,1558296054712647706),(517,1558296054712582170),(534,8966171582546465898696),(540,121510733349021),(542,9335147007963584700620),(543,9298244509318174711965),(545,8855473083357954695207),(548,139103053611165),(550,856757874586225719177164103711),(551,12765628834750780792858),(552,12215132319),(553,16107618416),(554,5132053817913626321131127415873736),(555,1134992876326101023),(557,119858982232154),(563,194620672491619),(564,194621209395299),(565,10551929453568162258970),(567,15705358563),(568,16242229475),(569,16242262243),(578,108202698242195238399959087),(579,13208332681418425950255),(582,1080990919329906854),(583,8523418197380820164758),(584,8523413684433464967302),(585,1135033558256984169),(594,316940156329556390618482655263),(596,2535600816102142132265419658395682),(597,931039717589282765553613455432),(598,297137347494716228791800496162),(601,1085494517682217105),(602,1761462),(605,517286689427102108695301729244003095109658),(615,1139543212312682703),(622,2535581007851665260734022372622370),(624,277331515939561726010775109666),(625,2515288693821595256373964144181282),(626,927827288299659292),(629,14020088508102268911676),(632,1139543761397407953),(636,9298244509318241714380),(655,1139543762806472877),(657,1878064824006098994),(659,1540282755446235158),(660,132505916858528),(661,8523418193532327968906),(663,1540278906819895327),(670,13577348635934797389885),(671,13724918087124272185396),(672,13724936103172250435636),(675,1540294300586926102),(676,104576695600647841765384221),(677,14832820381),(678,132506722140336),(679,14430118091),(686,104576695564619044209549341),(690,12618090917005437362255),(691,9335137990317962666160),(692,14020088508102268911645),(693,120410483171473),(697,1053957225595887754),(698,28992077918),(705,14351864145614343323654),(706,1035945575932575878),(707,14499438098204019736582),(708,837756402579759239),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,3449143),(714,247607957051781782249547227154),(715,3514655),(716,3547451),(717,9298240006267967611082),(718,1085495067773624465),(719,2434178864865653283477311055216692),(722,3383583),(724,28412966809682179250143254),(725,76171292834334579537576138),(726,4722789838828884672534),(727,3318049),(728,14499591230488700059682),(729,14315123791400871985186),(730,14794739135668052885538),(731,3187043),(732,16949685320931284633034605010952142854),(733,1080950781652107311),(734,13577348635934797389871),(737,1134986279256449055),(738,3285347),(739,2150183021712667094620374800023562),(741,3481903),(742,3547439),(743,1103511116020621519),(744,282280554095039643588122443794),(747,138550679928953),(748,3547447),(749,6715335502891617730614),(750,3383611),(751,3416379),(752,702640709861367836),(753,113257751109663),(754,1693419988130340967),(755,16912449591),(757,16912924796),(758,3088705),(759,16107184253),(760,3547457),(761,10551947470165694996502),(762,129206845038792),(763,247616118703174372530829410332),(764,3285353),(765,14942313105852063088706),(766,15052993570294320398402),(767,1139539913509396685),(768,14020102025498287898653),(769,576511335945879578),(770,3514703),(774,129207314825421),(776,3449175),(777,34760602292582301121044559),(778,13208413754460270772294),(779,1135039612953878729),(780,3416411),(781,3514715),(782,86871888756769),(784,12765561280206010277919),(785,8486322008206566809616),(786,981871590655082529),(787,1080944184179867760),(790,1491096),(791,1085497268005142728),(792,1062978719844114637),(793,4722789854223926706202),(795,80273610948728),(796,129207314800841),(797,85772107784223),(798,3416427),(799,3481963),(801,1085494518957662409),(803,73446966471072129072193565),(805,68723436552224),(806,38690090848697360352673840),(807,8707921672962785788108),(808,13577348635934797389872),(809,12281569311),(810,3416435),(811,3449203),(812,37782400260703023943385119),(814,576508585757302815),(816,1094503917638443206),(817,14228775114),(818,8855491084563197567006),(819,37783396497502685851615326),(821,4722884453457749270607),(822,11677589535),(825,1761439),(826,130304208887976),(827,1040449725516931207),(828,544999334170386526),(829,3210048751038095417370),(830,3357699279667662995482),(831,1139543762404016328),(835,4722848418613416312911),(839,109412398870107956041179215),(844,1089957980906864687),(850,138548666663033),(856,1139539912234213546),(867,927828394321231905),(881,1540294300586926150),(882,12214992912),(896,8560329705972183711912),(897,13825482830),(900,837749804301860922),(902,14630789210),(903,96720780832601883365728288),(904,1080950779504353327),(906,981880385942798367),(908,3383424),(910,113259362394159),(912,16980476117),(913,113810192146577),(915,1414199006430904346),(917,1134987379708313724),(919,777500098112323837167787278395),(920,76473450479738995181469900),(921,819750794995089425),(922,927843788423381039),(923,1139543212648112304),(924,1094503917571096746),(925,995408229805039670),(926,114852675792881974466011165),(927,127008023109782),(929,100613367652383),(930,118211392749703),(934,14315218391732058390562),(944,94906506713487256108621874),(953,594245071879327059109264850984),(964,8043744286519219970071),(966,837748699420811295),(967,16980353239),(969,927843781712404511),(970,70372771102752),(971,2064513),(984,8929260079443331440723),(994,13429788191944845393964),(995,102264782921786),(996,196819561537571),(997,14228791499),(998,13893189833),(999,86870076284975),(1000,9003105606939157643476),(1001,3449209),(1002,563001633689305117),(1003,12483493946),(1004,139104530301141),(1005,63140865400599605772963154063977316386),(1006,3481959),(1007,1135040160829710414),(1008,563001634427650090),(1009,1058466873409683663),(1010,86871888822305),(1011,14228775110),(1012,113813212455110),(1013,102266796187706),(1014,116562259992721),(1015,3547423),(1016,11142297321521979711530),(1017,28723642462),(1018,1080949679992578107),(1019,1139543212648104124),(1020,13893157009),(1021,38687840102695747849551898),(1022,1139543212648366288),(1024,3481935),(1025,14295892128),(1026,124829265653053476420935767),(1027,2580767),(1028,38689869402176441069002778),(1031,121510733422799),(1032,1040449725382910154),(1033,28186771550),(1034,139102113759385),(1035,16980353224),(1040,8486430102296889712670),(1041,1139531116476776608),(1042,73450914556265487358607560),(1043,14362787926),(1044,139103053766856),(1045,3416445),(1046,13208386729564038815782),(1047,1134993976173994014),(1048,10604257310),(1049,127008023118031),(1050,118211460325577),(1051,14362353750),(1052,1139543210634641553),(1053,8892371088853662244999),(1054,1085494517078286505),(1057,927825091356794911),(1058,810742502202212376),(1059,990912328639307915),(1061,138548934582331),(1062,139104463192284),(1063,1035930179346415677),(1066,13208413754460270542886),(1069,954878033793368111),(1070,132505111175335),(1071,1085497268004847784),(1072,16174882992),(1073,3481969),(1074,11585118260681968443421),(1076,127007553347719),(1077,94905289007702009469853725),(1078,118211460325511),(1079,136128068440738034159215693611858126782470),(1080,2028404384168011861222355525255174),(1081,1134993975368638494),(1082,15704342583),(1083,13651153631026661179442),(1085,1245239),(1086,1053944579064004651),(1087,129207314800794),(1088,132505379938511),(1089,9335137995265026924744),(1090,129207784136843),(1091,1139543212648317098),(1093,1139544862318485724),(1094,1139531116342493384),(1096,990912328639144083),(1097,32644945066126123295170586),(1098,139104060407989),(1099,11585073225236054728730),(1100,13355929156954310008879),(1102,8707921672960638042284),(1103,38689574254271261716135983),(1104,1085497268072218825),(1105,9335151500564874297500),(1106,9298086821201158496334),(1107,1058466323049865370),(1108,131953073455153),(1109,131951059410991),(1110,14462490573459618586630),(1111,120410416431258),(1112,127007553347785),(1113,15503843529),(1115,14161641672),(1116,1094495120404332698),(1118,3449191),(1121,14832853192),(1122,1139543762806735053),(1124,118211594215559),(1125,14832722120),(1126,1810641),(1127,1761484),(1128,120410617741466),(1129,1085497268005109960),(1131,851282596235452572),(1132,968389382498336903),(1133,120960239001757),(1134,206716776947813),(1135,14832853207),(1136,120960977641674),(1140,963884683359420568),(1142,2028404386284037923462673126735878),(1144,98967590600824),(1145,1085494517749383337),(1146,14765596832),(1147,139104060407869),(1148,7490215850328657715346),(1149,1139543212648267957),(1150,8523413693231168536710),(1151,2028404384168011874736454016098322),(1152,132506990485680),(1153,8486430115490425069607),(1154,14315123789751940145186),(1155,1094498968963555482),(1156,13825917006),(1158,118211594494102),(1159,120410617782426),(1160,10551929440923711389721),(1162,1414162721943052317),(1163,1094504467595583690),(1164,98967926169768),(1165,1292566082363932698),(1166,8634067138824709456076),(1167,13356005721448725102666),(1168,7674741838960152158348),(1169,128105185681579),(1170,28455207006),(1171,4612194984016132948048),(1172,1671321),(1173,132505110650929),(1174,1080977170870698031),(1175,86441664356061815668711446),(1176,1040449725517127830),(1178,13355924648408021327914),(1179,6862837339606898417691),(1180,1139544311555875029),(1181,1085494518957400233),(1183,14832697501),(1184,38689094625413994817773590),(1185,27918336094),(1186,4612231017210527318076),(1187,4722929496601989464156),(1188,15200693646216236204092),(1189,14905419600110645796898),(1190,819734302320672799),(1191,16174932170),(1194,1044962120432017577),(1195,3514711),(1196,1139544311555612853),(1197,76473450488742895968469198),(1198,1040455772629491847),(1199,14905514202091300945954),(1200,4722789853673566847002),(1201,124806650757288),(1203,16174932166),(1204,1085496717980852429),(1205,1085496717980950733),(1206,1135040711928479954),(1207,9298253517067185193170),(1208,16309305557),(1209,8966099522201434030248),(1210,1044962122311319758),(1211,113259362320415),(1212,8560329705974331457736),(1213,13758603409),(1214,411078048925814595148352666896638757109794),(1215,7674768884197953249416),(1216,1630361895557636173),(1217,9335156015712461103312),(1218,8892371093253520957623),(1220,1058470172011749515),(1221,127008761258150),(1222,73450951463264434129682638),(1223,139104396075209),(1224,8929215044004330766538),(1225,1090000317138518221),(1226,100067302621214),(1227,819698566514982929),(1228,1085496718383546573),(1229,133606435250377),(1230,819723859510845494),(1231,132505916833952),(1232,13893189793),(1233,1094495670428213395),(1235,4722888963654916227154),(1236,1139540462862180509),(1237,1139543212648366292),(1238,8855491099955487432747),(1239,9335137998015349260457),(1240,130306826453197),(1241,8855364976073895190575),(1242,684626311351885848),(1243,129207314809039),(1244,127008023150799),(1245,34231393810884068181906870472183898134),(1246,129207314849999),(1247,14430134479),(1248,1089991520709894349),(1249,1058462474557808840),(1250,8670987639222433071242),(1251,8929215044004330725581),(1252,133606435250389),(1253,1040445877025063113),(1254,2028374673607142817089751238328326),(1255,15089945614031377539106),(1256,34458075451054093767082002),(1257,128107064975561),(1258,47524769157510176551841460063268749344),(1260,1058460275534569670),(1261,139104060276936),(1262,139104396075212),(1263,117661972947096),(1264,86441553801713007995387935),(1265,1360178899908419626),(1267,132505849684173),(1268,127007486197895),(1269,1040455772629557383),(1270,1080990919330291919),(1271,130306356682952),(1272,9335151511563212128465),(1273,114363102470279),(1274,62476251402708055010567875212901515298),(1275,1094495120404078731),(1276,120960977551507),(1277,1139544860908757149),(1278,120960171901073),(1279,10537345169),(1280,8855473044873370263623),(1281,8966176092743230144716),(1282,1139543210836074669),(1283,1040448076048335047),(1284,981870484633411611),(1285,1139531116342476954),(1286,98416425255046),(1287,8966135548799832473746),(1288,1094498968963571890),(1290,3367548648892260790728930442054176270729756678),(1291,73450582456316567458594962),(1293,986406529988247702),(1294,1040455773166624934),(1295,69823804979453883109982342),(1296,129206173147179),(1297,4722789847626051567654),(1299,8855139785649448001595),(1300,963853886832238615),(1301,711654509138894875),(1302,13577744960948678787120),(1304,1049465171377447046),(1305,13893189777),(1306,14027448473),(1307,14630469687),(1308,1080950779504353297),(1309,1080977169931173935),(1311,927828394321231919),(1312,113260302041135),(1313,7896044219949998620695),(1314,113261375897744),(1315,963870386016215063),(1316,71032730817082911062605962),(1317,8855274911783164182555),(1318,8633787874405991702571),(1319,1035927977906790439),(1320,1085495067438088337),(1321,1094503917571063974),(1322,1094503917638443174),(1323,995415378779332754),(1324,7708226811946787259666526789664816),(1325,73450730012249808406995078),(1326,8634062630277010899082),(1328,1135026966354985116),(1330,963884682889658520),(1331,1094495120403939478),(1332,139104060244156),(1333,596758434229920705695758803117),(1334,8929215044004330766496),(1335,132505379938449),(1336,76473450479738993033724076),(1337,1094502817254269082),(1338,233104854622302),(1339,11806492730052850343968),(1340,1966209),(1341,86871620132894),(1342,14832345241),(1343,1035914785915191329),(1344,134704537338008),(1345,9298140900131283918875),(1346,1058466873409659027),(1347,1085487920612253835),(1348,117570471193471488694116358),(1350,1022435325195247754),(1351,936857584748593199),(1352,9298212957725321977899),(1353,1085496717511073962),(1355,936862535369621649),(1356,14228775116),(1357,38690238436166247341867100),(1358,1396146124410241031),(1359,117570471175457090184601610),(1360,132505379922118),(1361,16980353177),(1362,139102986404000),(1363,139102986346675),(1365,8670987639219748421766),(1366,73451135930705171090948302),(1367,130306960687304),(1368,132505111232672),(1369,132502963617937),(1370,8523359648936263016600),(1371,14832853145),(1372,120410483196057),(1373,4125806661722910743014263376384913609589063714),(1374,113259362320431),(1375,132505916407961),(1376,14942159963120948469778),(1377,11142099159290017587238),(1378,1139544311153205436),(1379,1139543212648169648),(1381,132505916407953),(1382,132505916399761),(1383,1094503917571178700),(1384,139102919458976),(1385,132505916383377),(1387,1035941173657387039),(1389,4612194976866287083552),(1392,6368958896100940945218756199923752),(1394,9335147005214604058805),(1395,1085497268072161425),(1396,13429788193594314154028),(1397,1094495670428688586),(1398,113261375586335),(1399,132506655056079),(1400,76472306623941944652587035),(1402,981871590654828571),(1403,1360149213027319846),(1404,114363102224523),(1405,131953677172766),(1407,1139531116342124698),(1408,1139532216457429020),(1409,92487031332919954129707026),(1410,113261979566111),(1411,203417369329699),(1412,9335137995265295384776),(1413,76473487400253688703828142),(1414,9335137995264959815880),(1415,11585037196439035527179),(1416,76473450479738993235148974),(1417,2312442299146564760276648040136722),(1419,133605830647955),(1420,8966104026351018393747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9a203c167080d 0x59c1f443e782ce 0xf960b383e487d3 0xd82206c1670819) (w 0x59c3ea436182ce 0x1ffe0b3892e8fab 0x15d2333c1670ccd 0x59c409457582ce)) (q (w 0x20360b389429017 0x24923f9c1670fe5 0x59c4b0481382ce 0x16b60b385ac9033) (w 0x1f82025c1670095 0x59c49347e182ce 0x5be0b3816e9037 0x19e240ec167134d))) (q (q (w 0x59c4a3467982ce 0x20fe0b38944903f 0x29d2319c1670c65 0x59c25d484182ce) (w 0x21260b3889e8977 0x2b6a075c16701d5 0x59c511485182ce 0x2ee0b380ba90a7)) (q (w 0x1962293c1670a4d 0x59c0b8465982ce 0x20260b3880882e3 0x275242bc1671535) (w 0x59c4dd485982ce 0x19360b3864c90cf 0x25022d4c1670b51 0xad4025416782ce)))) (q (q (q (w 0x222604d85a890f3 0x1b9a447c95707cd 0x4fa0e6ca47039a 0xae4025489b8566) (w 0x22d617083e8913f 0x22ee1c6850b0c9d 0x12a45fc04f0095 0x29dc43c48c18562)) (q (w 0x23560278878918f 0x24c2471c17f03a9 0xcb43e248e5877a 0x238c4be47c5832e) (w 0x16be2d7815091c7 0x1f6a473c4451549 0x15ec14787190cd2 0x23be415880c91d7))) (q (q (w 0x10c08080c500dd 0x1af413087c080df 0xc5618a8028818b 0x205a35ec1971031) (w 0xe94301490b9162 0x139c39b8a689227 0x249e1d2840c924b 0x4fa497c47312e9)) (q (w 0xd402349338572 0x1a249ec36b00d2 0x26e4584406983fa 0x29e41c383f307ee) (w 0x15fc3b649418f2e 0x25162bf87c09287 0x23c24a3c57f0f71 0x45c09f49518afe))))) (q (q (q (q (w 0x15b4230892901fe 0x259c1b1879707ae 0x20a416b83cf1416 0x29e41928797061e) (w 0xd8e4a78a7881ff 0x15fc31b40ff81fe 0x25862bf86be92a7 0x1e5c19389dd14f1)) (q (w 0x2c3418d496586c6 0x1e5c53c838712ca 0xd8c07f830f1282 0x4bc2bf86dc8637) (w 0x259e06980dd1062 0x1e5c2b682a71135 0xe944b3867c854f 0x19f615380cf1286))) (q (q (w 0x88c15a88930095 0x134c4a3894312ce 0xf3c2988aa70fb2 0x19f44a2856d050e) (w 0xe1c401836d05b2 0xb5419d800b14f2 0xff44b280ff0e1a 0x1e5c4a083630632)) (q (w 0x15b413c83d707aa 0xb6433e89450a62 0x1c341c3836d1006 0xf541e783fd14f2) (w 0x3fc4a0879707ae 0x1e5a07fc3630632 0x254233eca79053a 0x12c433e81f9112a)))) (q (q (q (w 0x232c1a685110a1a 0x29e420083871252 0xd8c18789410f2e 0x100207fc0ff0636) (w 0x7e616882d51372 0x12a18dc8a113b5 0x11c18c889300d2 0x11e2698a870826)) (q (w 0xdb416c888912c1 0xa8c067894315e2 0xb4c1eb83cf0ada 0xc6c27a89511532) (w 0x20c425981f9119e 0x4d408d879714f2 0x3fc230813d0276 0x11c0ab831480d3))) (q (q (w 0x4d44a182ad0b12 0x13d407f813d0276 0x15b414389470e42 0xcec50580c907ae) (w 0x118426789a104fe 0xb4c16a89dd00d2 0x11e53c8797079e 0x254401182011279)) (q (w 0x11c44882a312a6 0x27742b684f50676 0xf5c1e7872104fe 0x3fc09d82d305aa) (w 0x29e43cb84cf1342 0x133c4ef806908c2 0x118409e879714f2 0x3fa011c06901fe)))))) (q (q (q (q (q (w 0xc3c40b40478712 0x1e5c023802300d3 0x11e30d844e8047 0x1eca07fc0230e05) (w 0x1c844cf41358afe 0x7e622f84590f2e 0x9fe0118517125d 0x214156800b0089)) (q (w 0xad41588aa70446 0x9fc4a285310ada 0x233c28584f50732 0x267c1e783d907ae) (w 0x1e5c273845908be 0x267a022c38d03f2 0x11bc22c845f12e2 0x1e5c0fc84e7008a))) (q (q (w 0x2514309883684ff 0x1c34022813504fe 0x267c46783cf123a 0x134c27380ff128e) (w 0x1164011879703f2 0x1c72022c45f071a 0x11402583990046 0x250c4b38272808b)) (q (w 0x12fc32082790b32 0x114401897108c6 0x8c48e870d063a 0x1f64269894701fe) (w 0x8141ea856d050e 0xb544ee83d70a62 0x1d6a0fcc3cf0f2e 0x2762bf86bf013a)))) (q (q (q (w 0x12c42898201054d 0xa8c3098951026a 0x21342b684d309ea 0x186420689671286) (w 0x200c1fe83d70c1e 0x251c07f831d008a 0x20dc0fc8945074a 0x277448e870d07e6)) (q (w 0x8c1ea82d5079e 0x259c44942018f2e 0x134c14382af1286 0x200c1eb884d0ada) (w 0x12c4a3831d008a 0x1b8c16c849902ea 0xff42a3809d08e6 0x3fc1008565026a))) (q (q (w 0x7e44a283f3106e 0xf3c4ee891d0e1a 0xb543cb802307aa 0x3fe56687ce813b) (w 0x9d20fcc2530d35 0x25d2100c1bb036e 0x9e616b88cf0626 0x101a13fc42f0179)) (q (w 0x134c30c884d083a 0x159430983a50c1e 0x20dc13f870d063a 0x1c0c3cb88cf026a) (w 0x231213fc9470046 0x11cc13c42a38882 0x1e5c15189dd04fe 0x9fe4a2809d0046))))) (q (q (q (q (w 0x2743cb847d1611 0x2542153c313008a 0xa9c09a84b1140a 0x1e5c2b78895008a) (w 0x2af209ac0450a1a 0x12c011870301fe 0xaa449940ff8afe 0x7ec4a885450ada)) (q (w 0xc4c07f859d10c2 0x13d4279892905ae 0x9fc3cb809d026a 0x250a07fc04508c2) (w 0x1840cb88310566 0x12c32085cd03aa 0x7840ae81db097e 0x218424b84d308c6))) (q (q (w 0x274022831b04f2 0x1c3418e83090626 0x263c2208947085e 0x1c0c3cb80ff102e) (w 0x260c3e840238046 0x263c189802308de 0x3fc40b842f0f1e 0x1e5c022809d04fe)) (q (w 0xe3c230402394f2 0x276106823e808b 0x102207fc4f51351 0xe941f44135874a) (w 0x132c1a4864e83ab 0x9fe431881284f3 0x141a153c09b07c9 0x108c323431383ea)))) (q (q (q (w 0xc6e0918910862b 0x1b3a1b1c95707d1 0x148c40643d58242 0x1034190886e87b3) (w 0xb6c30c8421083e 0x1294406868705c6 0x11d440e42db863a 0x51c26242e388f6)) (q (w 0xb1416d43218286 0xc841d284a505c6 0xb6e18e880d0c7a 0x2afa171c38b0a21) (w 0x1fca190c19f127e 0x18fc40943e98046 0x15e438c89488813 0x4cc40a442189aa))) (q (q (w 0xdb41928a0688b3 0x44a24cc7ed06d6 0xe1445844a59546 0x12fe269853c870b) (w 0x1fca190c1390641 0xacc0e6450b8c0a 0x159641786fc8a47 0x158a2bfc31d0819)) (q (w 0x64c438459d91de 0x16b413a802d0026 0xd72307c80d0bbe 0xdcc2fe435d8a16) (w 0x8c3ca450b86ea 0x4a4320c28d0c27 0xb8444787f28c8f 0x1676147859c8cfb))))))) (q (q (q (q (q (q (w 0x1d32381c537103d 0x1c3616181ed03e2 0xdac1b683091195 0x1c7623287ae8613) (w 0x104e20988f9082d 0x1f523a6c0231019 0x1024262478f8242 0xf9c3c486f08813)) (q (w 0x94c3b644c58dc6 0xc2618484608f13 0x1daa3cbc1210db9 0x10823e7c79d01ba) (w 0x13d442f47d5851e 0x201c432481f82aa 0x20be2bc87f2900f 0x1f0415a82530eb1))) (q (q (w 0x70c26481ae9063 0x214a0d7c1df15f2 0xf3429f48378046 0x19a4147859d0abe) (w 0x6fc266453f8e32 0x2a242d941bf8ade 0x16ce1448150899b 0xdac1b6817d035d)) (q (w 0xad40fe8a5105c6 0xa242c5417d8716 0x6be0888a9f04e6 0x23b40d784cd0b59) (w 0x6be01185750b32 0xa2c127805700ba 0x8c38c85e90586 0x20a42e7888a85c7)))) (q (q (q (w 0x25fa266c3831102 0x2640b345cf8692 0x2b1c0c587fc90bf 0x21be0fa8a2c8317) (w 0x21c6222813908c1 0x19fe1fe83ff0cfd 0x1be437f86650a09 0x75617081d48ccb)) (q (w 0x1ec633e87b107c9 0x1a2a444c45f06d9 0xad43ad488f91aa 0x544560804a9127) (w 0x5143ad87a9056a 0x26c293822b0302 0x12a293c25104c2 0x149c0f1889b9126))) (q (q (w 0x140a293c26104a2 0x17d2458c3010606 0x52a465c0f513e6 0x1fa41b7414b810a) (w 0x1fa640387fe86df 0xc22403c8bf0d35 0x1a42304309870e 0x210c3764069870e)) (q (w 0x23e621b89c69087 0x2b441eb84f114d9 0xeec247846e87af 0xed4298448f9422) (w 0xb544cc44f18a86 0xb5616a843c925f 0x29da21ec4371189 0x111446d48c58b02))))) (q (q (q (q (w 0xfb61ab83ec9267 0x1c8a195c8470655 0x47442c4847827a 0xe061c3838090b3) (w 0x215a2e3c1430b8d 0x15f432648578af2 0x16062c088c68c9b 0x1312037c13700dd)) (q (w 0x6dc3e244c587be 0xb0e01182c2836f 0x1672381c5770e05 0xe1c45d459d8af6) (w 0x1f344f7836a8f8b 0xf3c4ee891c9177 0xf3e568899f071a 0x143242cc59710b1))) (q (q (w 0x13a413c85111246 0x3743af44e9807e 0x15fa463c6ed0ef2 0x8ac03b492381ba) (w 0x1e243a34077847e 0x250651580ba927b 0x22a274c4e90e61 0xa843b740b38166)) (q (w 0x27ea425c84b0d96 0xb841f149438a8a 0x132c33a84d085c3 0x29841c48a968997) (w 0x19d6500878089a3 0x12a4a2c39d07c9 0x22dc298478d8f1a 0xb5a45bc545154e)))) (q (q (q (w 0x22dc1ee896306ce 0x1d4c328875a87bb 0x22a43ca48b78eae 0x25260d985c6928f) (w 0x254613982710062 0x62e880010b8d 0x254e35082610df9 0x1d324b0c97b119d)) (q (w 0x1be42b4882b9056 0x1b0c40b86ff083a 0xa8441f4569927e 0x1bf437f86c312cb) (w 0x177c43581c092cf 0x1bc415a804b0e9a 0x1bec00e86ff0d86 0x230c40b893f12ce))) (q (q (w 0x12ea00ec1ab083a 0x20344a086690c32 0x1ba2435ca2b0e32 0x10744b24967862a) (w 0x1bf449f86c30dfe 0x1cf24b2c6fb102e 0x1ba414b89411442 0x14c18c804b0562)) (q (w 0xd741b086850dee 0x25d636183710732 0x1b0c46984d30c01 0x204c400882112ea) (w 0xd6437787190cd2 0x1bd44b285650dda 0x1bc440b86ff003a 0x200620e893f1186)))))) (q (q (q (q (q (w 0xe1c4018aaf11a5 0x1802400c01d1002 0x24fc36186ff083a 0x7446984d30aca) (w 0x1594477845d102e 0xe5222ec801102e 0xd6437e82e508c6 0x1f7400e86f51186)) (q (w 0x1bfc37c85791026 0xb964b2845d102e 0x1bf21cac8c10dd1 0xf8403b456590aa) (w 0xe540b2856505ce 0x344374821d0dce 0xc64203840b1456 0x107437585f506d6))) (q (q (w 0x24fc36188c30de2 0x1bd4417861b0a2e 0x1f742ba85d9003a 0x1bfc37c85791026) (w 0x1bbc4b2845d102e 0x5942b2407785ca 0x259c13381c081a3 0x230c37880d10dce)) (q (w 0x7437a893f0d86 0x1be42bc88130fba 0x259422e88170dfe 0x69c10e82d681a3) (w 0x23b20d3c3150dd2 0x1cf4100840b0066 0xa5c51589410ec2 0x5840b482b10dd2)))) (q (q (q (w 0x12c0d386e70aca 0x1bbc03b882101a2 0x107437986eb05ca 0x24fc36188c30de2) (w 0x7437a882f0c36 0x15d42cc87190cd2 0x1be42bc88130fba 0x259422e88170dfe)) (q (w 0x742b486f6803b 0x1d5a00ec8cd08ba 0x21d43aa4033856a 0x3464e988d280ef) (w 0x1d8c0668a2b0d95 0x13d445040cd9412 0x5a614686ce82c3 0x69e2d680a904a9))) (q (q (w 0x1a220e0c1970175 0x494348421d824a 0x8d611a874e84cf 0x1b6a172c1fb135d) (w 0xc4a1cac6f90242 0x7a4283431386ee 0x159649788ce86ef 0x15a635f84a50d35)) (q (w 0x2ea2bcc1270252 0x296a300c0d3051a 0x98434f46eb800e 0x2414561858a8ddf) (w 0x82a39ec24b049e 0x5fc24140a38146 0x13bc0df417f8306 0x82e2368b16837f))))) (q (q (q (q (w 0xd62223c4471589 0x15bc21b834b1022 0x20cc1ac443789e6 0x23244c2817a89df) (w 0x15142b684ef0776 0x125c42e81db12c6 0x12bc321886102c2 0xbc421b82d705de)) (q (w 0x1da4232876682c3 0x26f431c82d682f7 0x10de49f88da83b7 0x62e563818b0405) (w 0x80e27386310e61 0x125e34b81250df1 0x1a0210ec21d0dcd 0x48c09286318642))) (q (q (w 0x1cc64e48ace8c73 0xed42c484390fc5 0x1422400c2d310fe 0xd6c3c5427f84fe) (w 0x11ec23a87990f4e 0x99e13386f086b7 0x11d635f81230df9 0x1e2e0c781e110a5)) (q (w 0x1be43e7831b0d75 0x200e18c894e8f4f 0x1872408c0bf11b1 0x1c8a410c7e5108e) (w 0x18ec30e86cf0236 0x18341fd47238d86 0xe8c1d086d30da2 0x18ac233881d073a)))) (q (q (q (w 0x8bc26f84a90b22 0x1b1436a883f0e06 0x215c36c857d0d9a 0x154c0c186ef0a6e) (w 0xe8e29b86790afa 0x15f41d187190cbd 0xabc36443a38dba 0x7d432582530d96)) (q (w 0x183608d813d0d06 0x44c230886f0d05 0x1c64324841d0ab6 0x12a22adc60d0afa) (w 0x264c12d86d3083e 0x1b6449483f90aa6 0x1b142ad84210abe 0x19a432f85170d9a))) (q (q (w 0x14dc1d1857d0e32 0xe8e36e86ef0dba 0x183a254ca3508c1 0x1cc11e87510e92) (w 0x16b40f8822b0286 0xa3c32580bb0c66 0xfbc50741f18af6 0x7c3a243ef8922)) (q (w 0x13ba2adca1d143e 0x119c40e44ef919a 0x163416386290a72 0x1c6a163c31f063a) (w 0xc7e0a18147126a 0x146c29fc65b0a7d 0x81c26087e1139e 0x1664420863f09aa)))))))) (q (q (q (q (q (q (q (w 0x15ee14784210aea 0x10a229fc9cf0a7d 0x83444b886501ba 0x16644e7853f0c3e) (w 0x16741a1828f0aea 0x167c28244298496 0x13043f0857b0a36 0x210431f8863040e)) (q (w 0x10841e685750b32 0x13542ce8343051e 0x81c1828298840f 0x3ac282824f0686) (w 0x10841e6884110c6 0x81e26a859d051e 0xf8c3c289ed019d 0x181425e851906c2))) (q (q (w 0x4c1f3429992ae 0x101403c83ab0b1a 0x1ecc14c8525123e 0x1c942fe8303093e) (w 0x1fcc4ab87a90eea 0x203432a88410c7e 0x10841e684fd0bde 0x66426a859d051e)) (q (w 0x12b203cc60b0eda 0x1e4166898108ca 0x1674420863f0a02 0x17bc26a853f139e) (w 0x7bc0a8876d09fa 0x1e63d481f30e4a 0x10a40ccc2b90df9 0x225c23980791036)))) (q (q (q (w 0x14fc0258517041a 0x1c9410381e90af6 0x15d42cc87a90eea 0x10841e684fd0bde) (w 0x1ee426a859d051e 0x66443e40798eda 0x1e612580788333 0x13608a804d1511)) (q (w 0x81e20f839f0d0d 0xa660cf88c3157d 0x1e0a166c0230e31 0x1bec34c8061108e) (w 0x1f041298759056e 0x1032062c0c50e82 0x186c06b85ad00ea 0x281428f40758fe6))) (q (q (w 0xd14271418b8316 0x31641880c4860b 0x10821a1c5671115 0xe7e4e7829b0462) (w 0x220a1bdc37b13b1 0xad431643ab85a2 0x3ec07c840287cf 0x3ee18686ae81f3)) (q (w 0x233c33c853508a9 0xfdc23783f301ea 0x1afc35784cf0d76 0x74443c44298d6e) (w 0x17ec18088550c5a 0x14ec0c081b302a2 0x206c28284c30462 0x1a8c24e84d50cf2))))) (q (q (q (q (w 0x192419e86b50d5a 0x204c31f87dd0e32 0xc6435f86b90aee 0x234c35d41d1919e) (w 0x233c1fb834d03a2 0x1adc1f986af01ea 0x1aba0e8c4290d82 0x7460e883f30cc6)) (q (w 0x204c3ee83690c29 0xfcc35780f50afa 0x6d40af43698d7e 0x154c2af84c1045e) (w 0xf2432f86690c7e 0x1c0c40e87191026 0x1b0426985370aee 0x1ab43518b0d11a6))) (q (q (w 0x1adc23286bf067a 0xd3442686c082bf 0x19e41b485370696 0x314232815f0d76) (w 0x1afc1fb86b703a2 0xfcc35780f5119e 0x1abc1f989b90d72 0xfcc35780f501f6)) (q (w 0xad42de804a81f7 0x6d629b867882bf 0xadc35080610d4d 0x3ee07d862d056a) (w 0x19e20e8c5370841 0xe1c13c434b8a6a 0x10a646a868086d3 0x11560fa81250c95)))) (q (q (q (w 0x312256c1e910f1 0x10c49044bd94a6 0xb5a1b7c37f06de 0x3121bfc7ed106a) (w 0x24dc2d644cf9422 0x10bc1e744e38bc2 0x26407d43cf80d2 0x14661858a8e8a03)) (q (w 0x105a0d8c1b105fd 0x14cc062453b885e 0x10b621680c48a67 0x9ca29fc6571575) (w 0x312148c2910412 0x14045144567931a 0x3122bbc3210a03 0xe543ca457b8dd6))) (q (q (w 0x15f6011876b0fea 0x16761ba82c10a11 0x187400ec01d0225 0x16722cfc7e507fe) (w 0x8c38c8649094e 0x97c26e8a588b3b 0xb0426ec02304b6 0x167415f87db083e)) (q (w 0x1c8c38c86490cd2 0xe5436286cd0daa 0x2ae431280230242 0x1e5c252838f08ae) (w 0x187408d83fd0b3e 0x67c00e44578fca 0x7f4272804a803b 0x24a41ab8511108e)))))) (q (q (q (q (q (w 0x1f942cf81210226 0x67e30e84570732 0x1e1c3bc86590ebd 0x494349435780c2) (w 0x9fe011827e88af 0x1a02272c1b909c1 0x1a822cfc6850246 0x167e2cf812b024a)) (q (w 0x1d9a2f7c0dd0e4d 0x2542306c76b0c2a 0x187e0c0820d0496 0x188e31180531205) (w 0x3121ddc3bb0189 0x15140624217842e 0x14b629680c48a8b 0x312298c5310189))) (q (q (w 0x884062446d88da 0x11ce28b84728443 0x154a2a1c5430189 0xed406245538046) (w 0xf1628b83c4876b 0x3121e0c3c10189 0x8c28343bf877e 0x140e01185028a0f)) (q (w 0x14122b1c0230ac5 0x8c2af45058046 0x158601185608abf 0x312112c5170449) (w 0x8c284421f843e 0x18a645c80c48a13 0x312238c51708e1 0x25b40624663920e)))) (q (q (q (w 0x1a663ec80c48d0f 0x31232ec0230cb9 0x25bc06242d585aa 0x1b3649c80c48d4f) (w 0x12aa330c6610189 0x8c2ba44ab8046 0x1b46011880a8aeb 0x2062375c0231025)) (q (w 0xd9c06246fb8046 0xc5e18b80c486cf 0x3122d6c0230b59 0x145c05e4703922e) (w 0x1c6639780c4817b 0x312391c5171321 0x145c4c947278fa2 0x19ae011866a8e5f))) (q (q (w 0x3123a0c5171099 0x25c406242838506 0x1e0e4e480c48eb3 0x3123cac9a30189) (w 0x16ac06247c1942e 0x1f4650180c48b57 0x20720b7c02302dd 0xa1406247d98046)) (q (w 0x1f6e41280c4850b 0x31228fc5170a3d 0x27dc06247f3941e 0x18ce01186329017) (w 0x312406ca730189 0x8c25d481394ce 0x206601188488977 0x31240dcae50189))))) (q (q (q (q (w 0xf0c062481d92b2 0x209628b89c08787 0x237239cc7390189 0x8c05d482f8046) (w 0x202601188088177 0x312418c02310cd 0x10406243918722 0x20d628b8b0a8083)) (q (w 0xfb20b3c02302cd 0x145c21e43ed8a2e 0xe5e1cb80c4887b 0xbf2424cb190189) (w 0x2c5c06242fd8a2e 0xd661ac80c4909b 0x312183c3070189 0x8c301485395d6))) (q (q (w 0x31401183148c07 0x1f7e28b87de862b 0x244a151c5170545 0x25cc06248578046) (w 0x183e011860e90bb 0x1c3a42fc02310bd 0x2954062470f8046 0x1c36011870c90c3)) (q (w 0xb6a33ec0230cf9 0x8c20442db8046 0xd76011835c8813 0x1ec601185170f61) (w 0x1992432c0231161 0x145c47c46658046 0xf5e28b83d690cf 0x19fa247c48f0189)))) (q (q (q (w 0x8c1ec467f8a2e 0x13c627880c487b3 0x3120d3c023034d 0x8c4a3486f9286) (w 0x1806011860090eb 0x21aa189c0230625 0x8c35e486b8046 0xf761ee80c48d7b)) (q (w 0x312441c0231281 0x58406244ef89de 0x111e22380c482c3 0x702450c99b0189) (w 0x82c06241c18046 0x1cc639880c48417 0xd6a0c5c5170315 0xfbc062435b8a2e))) (q (q (w 0x145e011878a87df 0xb1a1bbc02306ed 0x8dc06242c78046 0x1e2e40080c4846f) (w 0x1d2103c023040d 0x8c3fd40758046 0x20060118a588ff7 0x138a062caad0189)) (q (w 0x2adc08940238046 0x9bc0d982c289c7 0x92c11e858b0516 0x9be2cc85f1049e) (w 0xfa23fac7f50ed5 0x9d2023c423008e 0x34c21182970976 0x15b42798280852f))))))) (q (q (q (q (q (q (w 0x127441642818ade 0x20b606988568977 0x1a22391c8e10e45 0x4a435488b1894a) (w 0xd943a548b9824e 0x134c1a9834d0626 0x1a2415187410eae 0xffc49484a5102e)) (q (w 0x1b8c16c82cd0c92 0x1d3c41383e912ae 0x151c2918313896a 0x209c3a783e912ae) (w 0xf407e434d896a 0x34c12c825d0186 0x1d441a68747051a 0xb342d187490e0a))) (q (q (w 0x1b2437180191172 0x151c18986a9012a 0x209c3a783e912ae 0x2b343ab403d896a) (w 0x20b4146841d02e2 0x2541598746812b 0xf434482b90096 0x151c45c8313039a)) (q (w 0x1d3c41383e912ae 0x1aa201ec6c9096a 0x1d0413083ed1252 0xf421784b50eb6) (w 0x267c4fa8756807b 0x100c2af841d084a 0xff409982a104b6 0x1b243a487050c5a)))) (q (q (q (w 0x2674166865f0cd2 0x25601e875d0eb6 0x134c3ab838d0a29 0x1e3c2af81e109fe) (w 0x18b4494849b0542 0x26742a980950dce 0xb3432f86690eb6 0xf6364803d0eba)) (q (w 0x160c5448b0f08cd 0x137c25540958b6e 0x157c04a86350b16 0xa7c0e84095851e) (w 0x17e42da84670956 0x25410885d30b8a 0xc0c43b87d908fe 0x1d24382875107c2))) (q (q (w 0x166436886570cd2 0x197c2a981830aea 0x29c12d8537059a 0x1f543a340958142) (w 0xc8407287550eae 0x13141f1872f073a 0xa6c41f40c3904e 0xf941d085fd0bee)) (q (w 0x30c18180950a8e 0x24a4413893f067a 0x1c143a883f907fe 0x1b9c01e80f70e92) (w 0x154c0c183e912ae 0x18b429b82cd0cbe 0x12a412a40958eb6 0x11143168139094a))))) (q (q (q (q (w 0xf437380950eba 0x10dc1a98740812b 0xf41ff893f1252 0x107c16740c3812a) (w 0x2b416385a1080e 0x1b8c43b801900e6 0x1c143a883a50a8e 0x209c06081090e92)) (q (w 0x255c494833d07f2 0x1b4432b83e90c36 0xffc49f84a90e96 0x26742a984a70cf2) (w 0xb3432f80c30eba 0xf41908757025e 0xf1200cc75b012a 0x37c20a810100fe))) (q (q (w 0xd241aa80190e9e 0x24a41fe893f086e 0x25409783f907fe 0x18443684019807a) (w 0x18b203fc547007b 0x153c42940198032 0x2b6252862c812b 0xae439940c3843a)) (q (w 0x30c09586a90bb6 0x2b434485550236 0x37e38187528187 0xacc3a380190629) (w 0x1aa4271874f0eba 0x30c09086e7024e 0x39636481290d12 0x10c49440f793fe)))) (q (q (q (w 0x1d5424e80de81fb 0xd4c3ad80eb04fe 0xff43e5837103ea 0x11843ab80191252) (w 0x30c3ae811b0642 0x30e07b868901ca 0x18b40618a7d01c9 0x37e1ce852c8187)) (q (w 0x1cb2072c9ff069d 0x14c4cb40eb932a 0x49e194885281ef 0x1d2c07280f70d11) (w 0x3de09c829281cb 0x396072812b8c5a 0x2812097c1c5103d 0xc5c217856f0726))) (q (q (w 0x4bc28f418389ea 0x32c0cc412f8306 0x166413882530736 0xa1c11c85751012) (w 0x83428f82ab054a 0xa9411c893d0306 0x29aa0ccc1830a3e 0x7140cc812f09ea)) (q (w 0xaea097c1830a3e 0x8e4097851f054a 0x45c1e7412f8306 0xb5c1e9812f1416) (w 0x13d41a18901087a 0x60c28f81c50332 0x4be2bc86dc822f 0x60e24187dd0dd5)))))) (q (q (q (q (q (w 0x66636e80d30f3d 0x8fa0e2c2b70185 0x4a436e41d182c6 0x20c40941298d36) (w 0x20e3e084cf109a 0x4240e684e31299 0x8cc112421d896a 0x8ce1b183e8844b)) (q (w 0x13aa09ac4230269 0x7a43f8425d9056 0x13c03083788527 0xa861b885028537) (w 0x21e2152c19710f1 0x16ec02542ab90a2 0xb3e2078a56858f 0xc0e1b682d90465))) (q (q (w 0x40a189c623106d 0xcb218ac43901c2 0x1cc218bc28f0c3e 0xf8a19ec46d12d2) (w 0xb2416286d10c22 0xde2368036858b 0x312164c37b119d 0x246456340c5867a)) (q (w 0x11b449d881b110e 0x56410b81a48693 0x1dd413086ac82b3 0x696162877107f2) (w 0xe3407785170a21 0x228416b8283007e 0x11b4330815d0f06 0x5de25e81770096)))) (q (q (q (w 0x774141c03f0e61 0x5dc2368491097a 0xdb43e2817283bb 0xa0a0b9c187066e) (w 0xb442d5428388da 0x20741b380ef096e 0xec38184cb042e 0x19840c3846d0506)) (q (w 0x271210bc1dd097a 0x12dc16882af02e6 0x5d4330818708da 0x5ce10b84bd03ba) (w 0x9041a481590509 0x11b40b987c5048e 0x85c0ee8661097a 0xd9c10f814882b3))) (q (q (w 0xfc3f3833682e7 0x85c0b981590e72 0x11b425e817703ba 0x52419987da82b3) (w 0x55424684b70042 0x1cc20b9c46d09f6 0x3d413c417589da 0x41e1f5810682ef)) (q (w 0x5d434c864f05a2 0x270a0c3c46d02b2 0x21c431641dd85d6 0x9ec13e82ad056a) (w 0x15bc0df88950a66 0x5dc0ee8567030e 0x5d434c87030076 0xee141815908da))))) (q (q (q (q (w 0xec0ac81070d4d 0x77432782d1020f 0x1d64381815908da 0x1e0c083417588da) (w 0xabc00581ac820f 0x75c08287010786 0x16ac2a68727030a 0xb444c5830b05de)) (q (w 0x132401d815908da 0x1e0c14181750386 0xec45d81068077 0xa0c0ba84c90f06) (w 0x41653785108077 0x41e357831b0eed 0x3c620c89f901e1 0x209a08ac91b0229))) (q (q (w 0x56616c82f30cba 0xa120bac0b911c9 0xeec01d417788da 0x133a0c2c2f907e2) (w 0xec40588130296 0x11b40c28731007e 0x17a44628452807f 0x1cec225414b859a)) (q (w 0x1294271811301ca 0xdcc1ba85fb078e 0x6ec12f864d02a2 0x1d4445b875b0ea6) (w 0x7a437588630e0a 0x61e0d2862d045e 0x1f0c42882b30ed9 0x61c129862d094a)))) (q (q (q (w 0x1840d580530dca 0x160a0c3c9090296 0x1660d2805f00b2 0x1cfa02fc18708a5) (w 0x128c2a941878122 0x13a410188fa835b 0x12c159892c837f 0x7c17c84bc8387)) (q (w 0x129434b401f830a 0x75e4968878830b 0x15f40eec1d30175 0x324101c7f50ed6) (w 0x12c07080e701da 0x6cc0c088fe842f 0x18cc05d857d0412 0x1be43d2871f0b5a))) (q (q (w 0x6941ca87f50ed6 0x1f8c1a889b68483 0x133c2bd846f03b6 0x20604380850102) (w 0x47408f84e30d2d 0x18ca042c6db0df2 0x1dac043c5ad047a 0x85c15a87570fea)) (q (w 0x21437c80ed0192 0x2b82070c0e701c2 0x17c42cc82c30302 0x3b657f87be81cf) (w 0xa3c29a882b0ac1 0x1efc1e0821f0a62 0x105c20e842f0ed6 0x4761e0845301c2))))))))) (q (q (q (q (q (q (q (q (w 0x47415888a70385 0x16ea08fc0e10782 0x11bc158804b0932 0x297420b853107b6) (w 0x8841e08533023e 0x384003800b023a 0x75a08ec11d0566 0xae451c411f856e)) (q (w 0x1b6a0ebc6970f02 0x85e08d81370fd2 0x88636d80850fd1 0x85c0638027062a) (w 0x2c506807d040a 0x1efa10bc6f9000e 0x1be40548217094a 0x1d5c3b581d70572))) (q (q (w 0x23420ebc11d044a 0x1c4409880c7004e 0x2c506807d01c2 0x28ec3c08089000e) (w 0x1e4408f81d70096 0x31e15a807d849a 0x1f406380250095 0x283450d40258f02)) (q (w 0x38404480070016 0x38450d802480fb 0x224003800b141a 0x1f8407687f4800f) (w 0xad402589ad1032 0x9645387b70ed6 0x1efa063caff0fe9 0x1dac40c80c7051e)))) (q (q (q (w 0x88437c40c78f6e 0x2a420b876b0862 0x1e4401287570df2 0x9429d87be804b) (w 0x814063804b0572 0x2240708007114e 0x230c448400780fa 0x941758242804b)) (q (w 0xb6412140259122 0x941ce852e80fb 0x1e443ab86f912ae 0x103c45740258566) (w 0x1582063c0e10113 0x1efc42582f50a36 0x1dac20e8433086a 0x262c45489e281db))) (q (q (w 0x177c07682d70932 0x1d3420486690b96 0x12c4d682cd0dd6 0x106c18c8417121e) (w 0xabc08e84730f6e 0x902076c0e1114e 0x26b443c411f9496 0x1edc3d784650812)) (q (w 0x4c608e80e1114e 0xabc09882b501d9 0x3b6070841b0632 0x282c21c8a270f7d) (w 0x1dac07084171166 0x15642b887be8263 0x14d418c84c309a6 0xe7406383d90832))))) (q (q (q (q (w 0x1bac143863f0262 0x3843db89ad1032 0x12c08e876b041a 0x2a1406388a68263) (w 0x1eba063c0e10262 0x11940ae8311092a 0xb64292823f06da 0x1b4411986550b26)) (q (w 0x1e441ce80a90e9a 0x1edc15c86f9077a 0x474070887f08e6 0xedc19282d70066) (w 0x834158876a8067 0x47401982b50eae 0xce07080890832 0xc0a044c2b3058e))) (q (q (w 0xacc37c839d0152 0xef43c883b70fda 0x22604482af0eae 0x110c52489ad106d) (w 0x1d5c45580c708e2 0xcc025800b056e 0x12c2dd811d0112 0x165441b41318066)) (q (w 0x15ac08f41d7834a 0x4c43f68071056e 0x4c608e8089076e 0x834063871d0a49) (w 0x1d3432a81310eae 0x1dac019839d0f6e 0x38443f811d0112 0x1efa044c0ed0067)))) (q (q (q (w 0x3840198aff0fc2 0x1d5c10688190fea 0x47402589ad0112 0x38401988a70f6e) (w 0x1d32044c2b90ed6 0x164c54e40c78bbe 0x92c2c58a890da2 0x1be43d2871f049e)) (q (w 0x64c10681a50ed6 0x9c43b588a70f6e 0x83404880c704e6 0x1efc1478089023a) (w 0x1dac070803315fe 0x22c0468218818f 0x3840198007018e 0x4740388089023e))) (q (q (w 0x22407687568113 0x31e15880898066 0x1ebc221807d02dd 0xabc44887b7004a) (w 0x31c1f4804b0112 0x4740708033114e 0xabc1fd824c804b 0xcc0708089121e)) (q (w 0xac40e18025804a 0x1e02003c0070067 0x9637c80250ca6 0x72407e82630831) (w 0x4e421881030202 0x177c48a407d811a 0x1b6c04287ff0b4e 0x1dac070807d0df2)))))) (q (q (q (q (q (w 0x83405482190066 0xcc3b580250eae 0x1f63c886f9023a 0x934059808d023d) (w 0xcc0708071004a 0x1f41de8007023a 0x9608d8118800f 0xb82003c2b7000d)) (q (w 0x18144ab8361080a 0x1e043d7867507d2 0x1f605b803e8067 0x1aec042c847092d) (w 0x23632c88788113 0x48c35d89ff092d 0x233c22084608167 0x31e0e98612816f))) (q (q (w 0x1632001c1a50005 0x6942c740e1834a 0x3f60d285fc81db 0x161a080c1a50b05) (w 0x6940a04103834a 0x4760d289f48233 0x2b02098c1a51429 0x69454f4141834a)) (q (w 0x70e0d288ec82df 0x23aa0e4c1a51511 0x6943074217834a 0x6be0d281ae8433) (w 0x142a110c1a505c5 0x6940314225834a 0x1360d2804c80c7 0x5f20d2c1a509b9)))) (q (q (q (w 0x424066417d8562 0x8ce0848820819b 0x2162120c1091061 0x18e430e424382e2) (w 0x93606580ba848f 0x98e30981f50dc9 0x1f3446188e101e9 0x2aaa13cc33106d6)) (q (w 0x9e40a78279150a 0x8643dd427b93f2 0x105a13ec7290f56 0x4cc14c42838776) (w 0xa160d989d08267 0x184c14f825f0b15 0x90c1f4429984b6 0xab605f87448487))) (q (q (w 0x67c121884710e9 0x90e15682b50096 0x17d446984c70eb1 0xe1c4a782ed0076) (w 0xadc2c4824310fe 0x80e52582028487 0x1794170853501bd 0x9c4018827281bf)) (q (w 0x1be405983948063 0xac601685c68167 0x80614a82010ac5 0xa0214ac46d0fe5) (w 0x1502140c2a90892 0x40c05742a984b2 0x15c2f9805d015f 0xae623d858a8207))))) (q (q (q (q (w 0x2ec0c881950385 0x70e2ba859904e6 0x1b6a139c14102a1 0x49a162c6df0746) (w 0x1ea40e141278872 0x70e12982bf049e 0x167a163c46f0d0d 0x19cc1fc87e512c2)) (q (w 0x1f94271861c85a3 0xbb63f6836a85c7 0x19c03581890051 0x19e48682d68053) (w 0x1f0a0c4caf51011 0xad4061407980f2 0x14dc2a942ef8096 0x1b9409281aa85eb))) (q (q (w 0x7a452887b685f3 0x26fc1f8430383c2 0x64411d82708617 0xafc02c858b0e7a) (w 0x1662e6824f0496 0x59a0acc15906d9 0xa2c471423b8152 0x6fe23681be8623)) (q (w 0x27218ac2bd0c3d 0x1c313409d8152 0x1a4422a8762800f 0xc5a198c6f10f42) (w 0x1d342ef82cd0bd2 0x1d744f0876e862f 0xb6c3a743378f42 0x152436442db8eaa)))) (q (q (q (w 0x4d21a6c0e50e9e 0x39436440f981f2 0xd3e51b874e826b 0x1d2a082c1fd0209) (w 0x39a0fec0a9043a 0x3b4315421d83c6 0x96c482435188d2 0xd5641787a886a7)) (q (w 0x1db41b0c2b50fd5 0x129428043638cda 0x621b2c75b12ee 0x12c15a836784a6) (w 0x18402582b506ca 0xd961b1835f02ce 0x1d6c3e1828f112d 0xdd63a8894886e7))) (q (q (w 0x62444182090302 0x177c42587610c26 0x15dc07243798e9a 0xb6c13080ae86f7) (w 0x51410784b90eba 0x212c3b083790312 0x15c030816706f6 0x4243a685df00ba)) (q (w 0x177c02582b506e6 0x3741b2874d00c2 0x1074226418986c6 0xfa4230861912ae) (w 0xd0412383990e9a 0x4240c4811b05a2 0x20e444a88d68313 0x233c14e84f312c2))))))) (q (q (q (q (q (q (w 0xad41f9816108be 0xc843eb41618a52 0x2b6056825485b7 0xd9628083f9019d) (w 0x4d21b9c0ad13c2 0xeb419b80a90aba 0x1d41e480030c12 0x1dc18e8923089e)) (q (w 0x17402582b506e6 0xd8c06e816700c2 0x18f42cb831f00ae 0xd7c3a683e90c32) (w 0x10fa09ac1890076 0x67c1cc8461088a 0xec09a811b048e 0x1aca09ac1090312))) (q (q (w 0x42431281230642 0x12c15a845a8313 0x4d41b1c79f00c2 0x249c5838322826b) (w 0x33c1d288570142 0x24402a805b0e7e 0x1d340b3861b0caa 0x2772191c0dd07d2)) (q (w 0x5044af42a38546 0x83c104828b06e7 0x12c2cc82770382 0x1e143bf82b50aea) (w 0x1dec385875f118e 0x1a2a13bc1350212 0x13c3558379894a 0x249a1bdc76d04c2)))) (q (q (q (w 0x1d3430c838d9006 0xdec06e83b1019e 0xa8c13b82b50096 0xe1c0ac801884ef) (w 0x56609a82771212 0x9de15a83570095 0x1a2c1abc8470d55 0xe8602782a7072b)) (q (w 0xe321d1c3e912ae 0x1d3430c83a301ba 0x12c57780cf074a 0xe360ac8277056a) (w 0x61e49e818702cd 0xe9419b852f0699 0x255c4848187019e 0x1d341f486190b2e))) (q (q (w 0x56609a8159071a 0x1ff40c584890ff1 0x61e1c382b5106a 0x1c3412f828b0b65) (w 0x1f0a0c5c10101c2 0x2343dd434d811a 0x3fc4378962871b 0x5641ac81608747)) (q (w 0xef60a085d482c3 0x2841e2c22d0426 0x33c0b386bd0382 0x8e415a804b02c2) (w 0x424463875f0e16 0x4d40ac81bf0efe 0x25520b0c1351212 0x9841ab41bf8962))))) (q (q (q (q (w 0x12c3b6804f0d16 0x2c443fb4357856a 0x5841ab893c878f 0xf740e5872087b3) (w 0x72e1be888105e2 0xc3c0df84ef1066 0xe0c1e341bf85e6 0xbc615a834908da)) (q (w 0x8b4145825f0595 0x65c35e81c10812 0x1802116c6d90dba 0xc64116828d018e) (w 0x29c06e805506d6 0x12c06e85a90142 0xad41b682d9019e 0x5841ec81bf05e2))) (q (q (w 0x29343fd40c782b2 0x78416b8447050e 0x217425988f3053a 0xbac063828101fe) (w 0x12c06e890b06da 0x4241ec81bf056a 0xe1c0ac816105e2 0x72c1b640c782c2)) (q (w 0xbcc277830f107a 0x72e4858160837f 0x191a0fdc1fb11e5 0x1a24364851103c2) (w 0x4fc494867b09e6 0x5f41ec80dd00d2 0xdb416c81bf019e 0x58408480c70576)))) (q (q (q (w 0x3fc42e422d82b2 0xbac0fd822d0502 0xaec0df81cb06da 0x5640b080c70212) (w 0x1e1a063c161070e 0x4d43af8909011a 0x6fe1ab8161818e 0x1a720e5c3b102c1)) (q (w 0xf140e041fb811a 0x37439486bd00ea 0xe2c1b58319011a 0xe3411c804f03f6) (w 0xcf40df82b50096 0x5860ac80c702c2 0x108c43541bf927a 0xa3c3aa80e50d92))) (q (q (w 0xec08485eb0476 0x5640e580cf037e 0x1aca063c161018e 0x13c3488261108e) (w 0x1de43cf82b50096 0x154a0acc135018e 0x78424d832d0bda 0x58629b85110a1a)) (q (w 0x1f4c196892b0aa5 0x157c338866f0be2 0x14dc147816109a6 0x1e7c0ac845a82c3) (w 0xc841ea40c7818e 0x23a20acc1091086 0x91c0ac838b108e 0x4d4063811b05a2)))))) (q (q (q (q (q (w 0x5bc2c540c78212 0xa2c144802d03e6 0x18cc37d822102ce 0x1c943ad87bd041a) (w 0x239a09ac0dd0f52 0x194c3af41bf8276 0x12944b081068397 0x5a415a804b1482)) (q (w 0x15d42cb85f10b02 0x1e1c06e810907d2 0x72c3298781011a 0x94c12a41fb818e) (w 0x12942808018845b 0xa7614785d68477 0x8ec14e88090031 0x37409a8167045a))) (q (q (w 0x242406381fb127a 0xd8c3bc413583f6 0x7ee1ab8135826a 0x1af40cb814511c5) (w 0xc8c12d828b06b6 0x12c462873f03d2 0x17c42e686550122 0x15d43a68167056a)) (q (w 0x37411c835f08fa 0x111409d89fc845b 0x12c10185bb0477 0x2343df8109056a) (w 0x1a6c0df86dc811b 0x16040278287051a 0xad41a685f10096 0x7ec046822d0aea)))) (q (q (q (w 0xbda116c0c7026a 0x160414686d301ee 0x1e743cf85750be2 0x31c0fd822d053b) (w 0xbcc16441fb826a 0xb260fd893c845b 0xec406789e10031 0x4d416485750fde)) (q (w 0x4d60fd834f03f6 0x1b1a0fdc1090165 0x1fa164c1090ca6 0x4d41688341021e) (w 0x99c4ff86b280ff 0x48c084807f0c4a 0x3dc2cf407f826a 0x2a41d880ce826b))) (q (q (w 0x2a41b242f182ce 0x1e7432981670eae 0xbce06387810ed6 0x1a3217bc6530ef1) (w 0x1e1c0df82b5117e 0xc3e143828f02d2 0x17a42ee82a504e9 0x231c3bf830f0b02)) (q (w 0xbcc08486530ebe 0x1d72152c07f0076 0xeb434780a9015a 0x3b4315860b02b6) (w 0x248c22780750792 0x59c02e8077063a 0x15c18f893d01ba 0x1d3431e83e90c36))))) (q (q (q (q (w 0xc3e152834e82b7 0x242218fc4a50d19 0xec152830f02b6 0x56e03f847d05e6) (w 0x6fc152c2b5100d 0xa3c14687c30dba 0xad443e42f3850e 0x16042f485dd04ea)) (q (w 0x1daa179c0dd05e6 0xd5c0ad408d811a 0x1af438d8272861f 0x11e428242738ba2) (w 0x33c050827308ee 0x97c14586490762 0x7a4166816704b6 0xbcc15a804b02e2))) (q (q (w 0xec046830f01ba 0x56c11c807f018e 0xbce0cb88e2811b 0x31c046829d0ec5) (w 0x1fc01d408d82b6 0xc3e046893c853b 0x862178c2f10eb5 0x1b240b3828d0142)) (q (w 0x1d4438280e50eaa 0x374129825b04be 0xc3c17883b1019e 0xd3c046815b053a) (w 0x27fc355408d811a 0x494084819f0d16 0x1a6a0adc08d0246 0x1e1a0b3c47513fe)))) (q (q (q (w 0x210c363828f094a 0x12c10a80610382 0x56c06e803b056a 0xbdc046807f0212) (w 0x85608482f882b7 0x11616a84450089 0x11403cc25300f1 0x67c08d81fb042a)) (q (w 0xa74061807f0212 0x116063808d02b6 0x1fe0848135033d 0xbac01480350675) (w 0x1fe4423836f06d6 0xa7403f838910d2 0x234084819f0236 0xad45224029808a))) (q (q (w 0xf4c50540358212 0x249439b82d70686 0x3240ee4045887a 0xf4c14384170c26) (w 0x20a416b888b0ade 0x12c21e84e715ce 0x7241a9864a80ff 0x16c3bd870b0f0e)) (q (w 0x774325408d80c2 0x2343298787051e 0x2c1415a804b00fe 0x1fe01480350396) (w 0x1722046c64b0bad 0x23c2063c19d01c2 0x166418a413585ca 0x1ef4110857503d2)))))))) (q (q (q (q (q (q (q (w 0x56e3d487250eb6 0x7cc02b805d035d 0x1d6c3de822103de 0x203202ec7a90e4a) (w 0x9145068861110a 0x11b401f801f099e 0xad426681c6833b 0x71e13c832f09ce)) (q (w 0x1e1a0eec9e904f5 0x1a341438169037e 0x12c027817110a2 0x72c3298781056a) (w 0x764549407f80fe 0xe4c2b288cf01de 0x25da077c2bb07e6 0x4d20b4c8c3031a))) (q (q (w 0x1b7208bc11711f6 0x9443f486bf0642 0x12c0b481170f86 0x1d6c2f180a9041a) (w 0x18b208bc0cf0eda 0xd9c08b41358642 0x1fc084802901de 0x1e140ad876c81df)) (q (w 0x56e2528682822f 0x1fc0778367022d 0x674062407f8972 0x1cc2077c02900fe) (w 0x1a9a08bc46d0bfe 0x11b4215859b059e 0x5cc0aa889c82d3 0x5e425e898b091a)))) (q (q (q (w 0x6744e282270652 0x262415a846d0722 0xe44077811702d2 0x1fc2368029033a) (w 0xed4105829481df 0x3120aac46d0cc6 0x16b2062c46d0106 0x17412986c90196)) (q (w 0x63612980e482e7 0x31449e805d02e6 0x11b404180cf03fa 0x2424014807f01de) (w 0x203c4e5405d81de 0x20940ed407f9186 0x1fc0ee40c5845a 0x176014805d065e))) (q (q (w 0x46c0848acb048d 0x3be329884280ff 0x4720b9c2c900b9 0x10c4089419d8412) (w 0xb8c0b980ef037f 0x3be014805d0212 0x3bc17c81bf0c59 0xa402e810905c6)) (q (w 0x3bc19781dc81df 0x17408482e30862 0xf4297405d8052 0xae43ec403d873a) (w 0x78c01582cb0202 0x2c1c0bc814903ca 0x28405382490c26 0x2a9c14386570122))))) (q (q (q (q (w 0x15b436882410452 0xedc1e980cf1146 0x3be1ce8029075e 0x3bc05e864305ad) (w 0x10f415a891d0096 0x3be02e84730052 0x3400483af11f9 0x2f2004c28105ae)) (q (w 0x247400482d30c86 0x26239843d01fe 0x1d6c36e820d1229 0x23dc0e0400d8eda) (w 0x282c26180c909a6 0xb5c4fc83b70632 0xe2c1b682eb1052 0x12c43e804f0d36))) (q (q (w 0x1ee43b682b510ce 0x11cc4f5863702ea 0x149c13240bd84f2 0x12c40c81e30412) (w 0xa3c3258181056a 0x255c31e80bd0f86 0x5d406783e90e9a 0x8e44f5863700e2)) (q (w 0x1db4014827908e6 0x18da05ec05d0f72 0x8fc4ae809111ca 0x9e450e815d0ab6) (w 0x64c13840ff8eb6 0x5412781af0516 0x33c04e846b01b2 0x165c2c9859901fe)))) (q (q (q (w 0xfa43688575041a 0x1db43dc80bd0eb6 0x11cc01487a90e4a 0x17040b6401580ba) (w 0x184c02d81410262 0x28740ba814880b7 0x75a04ec9eb04f2 0x97c12d805b0b72)) (q (w 0x21f418840bd832e 0x12c3d487250eda 0x2a3449840ff845e 0x4c613c83bb013a) (w 0x9e41c889eb0c6d 0x32c14680868293 0xcac0a7868682db 0xc0a0b9c3070f2a))) (q (q (w 0x2c402d82490916 0x440388391043e 0x1ae4027869510d2 0x8e413c847d0e36) (w 0x1af2008c5750b9a 0x4405e81450222 0x984025825f04b6 0x173411c847d056a)) (q (w 0x4605380a10aea 0x3ba02dc3b50e31 0x24ec014842f0012 0x3ea004c05d08e6) (w 0x2c61fc807184c2 0x1f7a05ec1a110f1 0xb3432f85530ca6 0x185c05889790936)))))) (q (q (q (q (q (w 0x1742398b050012 0x290408986ae8013 0x10bc130810900c2 0xa415a804b0bc6) (w 0x18442887868163 0x2c4077c109125a 0x2415a804b0f26 0x87c24782488013)) (q (w 0x5cc3438413151a 0x19dc46f83070656 0x138c01a40fb8776 0x3ec30b842d0802) (w 0x3bc3c940358212 0x2c401a82b50096 0x26014800900ba 0xf3c1eb89f115a1))) (q (q (w 0x185c4614035885e 0x38c2b940b180fe 0x10c4230821b0e46 0xd41688121058a) (w 0xa401a80b10236 0x38e004811b00ba 0x12c08d885b08c1 0x67c2188307056a)) (q (w 0x424014800901c6 0x226435c400980ba 0x541bd863d04c2 0x24a415a804b0e9a) (w 0x274391831910ce 0x1d04269805d08e6 0x38e014842f0012 0xa1c2b782fd09ed)))) (q (q (q (w 0x38c003842f02e2 0x27415a88670096 0x11cc4f5802904f2 0x1a9204ec00900ba) (w 0x13e4494849b05ea 0x279c16680150cbe 0x2402e809d070e 0x21442e140158052)) (q (w 0xe242b540e3911e 0x2740b8884b01c6 0xa413c89eb000e 0x2423982b50096) (w 0x1a7200ac01500ba 0xe241bb869509aa 0x49404ec46106e2 0x2c400382330862))) (q (q (w 0x11cc4f5811b006a 0x12c166864904f2 0xa402e8015056a 0x13c424c40078012) (w 0x4fc434814f043e 0x9e407883251252 0x561e7842f070e 0x1e541d1883b029d)) (q (w 0x562178279002a 0x44190813d0045 0x197c1aa8261108a 0xe1c09880cf059a) (w 0x5241e782b50096 0x1c240a9881d1276 0x17400a839113d6 0x2413c80070212))))) (q (q (q (q (w 0x16c3eb40118052 0xc9449482d71502 0x230c13c884b01e2 0x26d200ac5750b32) (w 0xed420b80c90636 0x54190856b0802 0x4c406783e90b2e 0x230c15a804b070e)) (q (w 0x1c02e80110c2e 0x4600481090052 0x4fa00ac0f71569 0xc9449482d7070a) (w 0x2b4416a801501e2 0x9e402e842f046e 0x1c00481090262 0x80a00ac0110052))) (q (q (w 0xad42f4804b0b02 0x212c0088109059a 0xa3c10e4023802a 0x1e943df89ad0c96) (w 0x1aaa02dc5750ed6 0x2a4447140e381ee 0x214414587ab0e52 0x8bc07f826101c6)) (q (w 0x12c02d858103d2 0x15d415a85e90b9a 0x8c11c847d059a 0x44003800900ba) (w 0x8dc5684011802a 0x192404e804a802b 0x46c00a82cd056a 0x49409180890862)))) (q (q (q (w 0x44119843100fe 0xa40848009000e 0x5b412a400780ba 0x24f4316839b09c6) (w 0x1c09a80070052 0x46003893c8013 0x8e056816d0735 0x1c9413182bd0441)) (q (w 0x114c12984a50f52 0x8c07289090c5a 0x8e00480070022 0x1c1411580730431) (w 0x5b448a87ff0ea2 0x184c1cd81810196 0x16641f485971096 0x1e4072405b8aea))) (q (q (w 0x114c03b801100b6 0x17400480230113 0x3dc1cd4009800e 0x4400c816d0c5a) (w 0x24a2008c0070012 0x9e4078813f064a 0x540be812b0047 0xaec02e8029085e)) (q (w 0x1c08480090022 0x38e0f58852813b 0x38c20082eb1111 0xb5424c802301ee) (w 0x10bc0088015013a 0xa4004805d0212 0x1e603c8452802b 0x1e54200852b0eb1))))))) (q (q (q (q (w 0x118401180e30272 0x185c15d88c302fa 0x440448279070e 0x1740148109002a) (w 0x30a004c009000e 0x1c08d803500f2 0x2408d80350162 0x208a008c02900ba)) (q (w 0x1fc03c82d5007a 0x44084819f0862 0x46c16883410186 0x17400380290012) (w 0x3dc4fe859e800f 0xa3412640098236 0x32c58084188023 0x1e642c540158192))) (q (q (w 0xbca014c0dd0392 0xf63d687a30e2e 0x75a03fc3171125 0x35410480898232) (w 0x21f40e0881901b2 0x1ee439287a90096 0x13045748408813b 0x191432d83cb04d2)) (q (w 0x195c144828b0b22 0x14ec3cf40b18da2 0x82410c80c901ba 0x1f64290839d041e) (w 0x1b4432b87250f52 0x64c0dc84c081ab 0x3c415a809c81e3 0x1ea40bf80b10c26)))) (q (q (w 0x1ee423284fd0e4a 0xa8c36888bd0f66 0x32058c76d0f86 0x166431e80b1026a) (w 0x3600385750e9a 0x1a6c067809b0099 0x162c09d88cf0d7e 0xdc4250846110e2)) (w 0x134c27685070a0a 0xaf436e84450ade 0xa1c14682890516 0x2c63b687250f52))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1805962143481282566),(3,15503671327),(4,990905728079470625),(6,72844643379089159938637855),(7,626446022704158281875865084041),(8,32438411845661),(10,76472638674322679469957147),(12,12214755382),(14,86871687438366),(15,1058472920454586482),(17,544759813611981026470665617552),(18,87421510402081),(20,4421711386238358975924283461820422),(24,1414163272303001611),(25,594280739692173385789124304976),(26,1139539363283337331),(27,71032915284523648158122098),(29,129208120197234),(30,50183103494211076549632043348065116204),(31,1058472920454709362),(32,1139528917520367730),(34,76473450479735144071774323),(35,4612167953620597448730),(37,1425454),(38,963203790936997240536834424849),(44,71950834196086004564408644998640443410),(45,623978001565761202005760802847),(46,129208119935007),(47,8855473096556791848992),(49,23575750736072334194589702),(51,968390482211733654),(52,139104395845792),(55,544756488992145071750031548561),(56,14429651065),(58,409868250168680467),(59,15704965226),(60,9298240005715527122999),(62,8671010164365583343730),(63,3549731201920881486271862236626976),(64,8486488680432690946162),(65,8338914727845095194738),(66,8855369487375137636385),(67,2213875031461878554650),(68,17115838815451127618241579473118052362),(70,9297978734806208741408),(74,990912328974868594),(78,38883691835734474182251025946200342559),(81,11437373171306787553299),(86,1139523967636652063),(87,212942008510136900825406062598),(88,500943169140502246722358818851158745153567),(89,131951999451169),(91,139102651023520),(93,32989308600346),(94,132505178398878),(97,12214255649),(98,1058472920723611763),(99,262457192598933338477446643718),(102,981886983817388059),(103,14362820694),(104,8892393621148604694735),(106,344385696096970771338039573246154998284319),(111,7627032830268672713277070407032911),(112,1823976541990764550),(113,990912328974852210),(114,12215099446),(115,8782565638935489725668479102959648),(116,1058466873409265803),(117,100059182383134),(118,1841990940500246534),(119,76171182000650980576985119),(120,13355924648405873598509),(121,981886983952629915),(122,14228791503),(123,13892821145),(124,7708172341678216737237175869120541),(126,1837523629186318408),(128,1751918947952836614),(129,389298149470488493894053819065873750753298),(130,1085497266796880017),(131,86446092236734625036361754),(138,18136064199188913963876374),(139,1139539913844940914),(142,7626495532557135621407211329585186),(143,72542412077327681185513490),(147,71032472544650382047158386),(148,85771571626017),(151,139098690879521),(153,132505849290905),(160,1823983689890258962),(165,1080963970153963552),(166,98416089710726),(167,124804368777350),(168,14905419600110310195234),(170,71032915284526946693070962),(172,1085480765128712223),(173,1139496477899587600),(175,13577627863510076457063),(176,72845455040332552542314528),(179,711655060840652816),(180,5111761502371993222904105265152114),(181,10846928735012546469894),(182,265742616732360733),(183,14351814606019314769930),(184,62126433886240),(187,9298217486067720142962),(189,8634112156672665083962),(191,196819494387753),(193,57181517660198),(194,1139542657388642320),(195,626470506330044360476081971315),(196,1085487363003785247),(197,53171574250564517535711672885842100230),(198,12215099513),(204,981870488727281691),(205,247605539200129040543652315146),(206,511805451490984387251182630103880235900962),(207,10604478497),(208,132505178193967),(209,1058472916629209118),(210,63145794036039231774377761822608850978),(211,62266394973562410019053594),(212,10603651102),(213,12215107614),(214,1693419988130259017),(215,16616546745664767841152858179516841990),(216,9298244509318107496655),(218,563016481593237607),(219,7383589410300383433029353218596896),(224,481918149437284378),(225,2176963524517970526214),(226,10670751777),(227,76473450479735146152411319),(229,927843790101102623),(230,963870386419859479),(232,11437229051170372370439),(234,103367400792108542871592982),(248,450647957179610338971116322833),(251,2271877479334687806636249575604240),(252,9664126992),(255,1085466478256726161),(256,114859537981668596111482906),(257,8855274911783164182575),(259,4612167953621134778447),(264,11289668611578937106450),(265,11289920813158069854226),(267,309521583996802982460778831906),(268,145657469609199642671983077534381105168402),(269,120407261946010),(270,71946777714159531832676183560560132128),(271,100617327632498),(272,247611886318976968973818789919),(273,837769598330101906),(274,15053052125886106181711),(275,9298240006262598221958),(282,8043618185727237677083),(283,1139539362612633714),(285,139102113734801),(289,581894387238306826185109028924),(291,1085454381278830623),(298,927841588460568607),(302,563012083009683516),(306,4427461800660425834520),(307,981871589849776161),(310,7505387856700126030729720984199195),(311,8783244030076981202545581972733975),(313,2609342373603945598690324209241631496826208274),(315,76170370343981565471883295),(316,14698537099),(318,343043508290350041451459899711208093335570),(319,62129386946608),(321,990912328974418034),(322,282280554095035138888916336658),(328,11585073224685896048666),(329,11142342383907002245162),(331,940939013525403961419945697309),(332,117270416733627991049125920),(333,12396576850888909774879),(336,1657439569421631592),(337,139104396075123),(338,100614978600991),(339,1540278906819698713),(340,13724936103172250435609),(341,824227458869321760),(342,118211393020039),(344,32040223802814887383883816),(353,175925887369248),(354,1135039057962623004),(355,9298212981920484704370),(358,413),(360,1761313),(362,1139542662825287794),(365,132503634681914),(366,132506923425997),(368,1540287703248683087),(369,120407127719969),(374,116562125734033),(375,3624255521),(381,33067857343278268256500813882572209388418291269666),(383,76171219020333936612597960),(386,2515288693821595278891962281033762),(388,16174932128),(389,118211393142934),(390,129207046373583),(392,411078048925831928424744229995170410872866),(393,69520835506133846121111594),(394,777461105199692869253869215790),(399,1139523965690691600),(400,16174522521),(406,1441220604195110944),(408,76170370253894177145102426),(411,5801393134317497750423480742182943),(415,1139541005906608234),(416,14362001441),(421,134698295500903),(424,34458297014635613919461382),(428,995415378846400626),(430,3948067152569081397327),(432,102266326425658),(436,8892393622247847968977),(441,299611714571225469294773264402),(442,3691661007475349764659511394893834),(443,1657386792527724591),(444,1139512970574250000),(447,968390482010407057),(448,132506923491535),(455,14228791441),(456,1017933924591100018),(458,932347381339586576),(459,968388832742522994),(461,12215091228),(463,1012672735236750122826550542370),(464,846813555644945818762195886111),(469,1139543212312625357),(470,12470512451469814947858),(473,968387733029568659),(474,120410819158130),(476,129206576603275),(477,120410953375858),(478,1382630926407950354),(479,118211661160562),(480,120410684416114),(481,8338910223695174844530),(485,921139219441970303187357696050),(487,139104395944096),(488,927843790101921850),(497,188022327492678),(499,1433752),(500,428),(503,38386042735230309766337391595998986354),(509,14430077081),(513,14020088512500852293692),(516,58830449360938),(517,1558296054712582170),(518,1558295504352788506),(521,66499000698567076326113426),(528,563013732679901244),(532,824242304356442136),(551,12765628834750780792858),(552,12215132319),(554,563012079787958289),(555,1035907085977788447),(556,139102113751193),(558,1085489019654225950),(563,194620672491619),(564,194621209395299),(565,10551929453568162258970),(566,129208120270962),(567,15705358563),(568,15436898419),(570,86871620124705),(578,108202698242195238399959087),(579,13208332681418425950255),(585,1135033558256984169),(594,16979796113),(596,120960171901081),(598,12281847857),(602,1761462),(605,108203325485551235583762470),(607,13577871057889954422845),(615,1017933926738837618),(616,9298140911678572953745),(624,277331515939561726010775109666),(625,14698094737),(626,277331515939561726011110653986),(642,1657386792527921200),(644,1657386792259289136),(652,8597119597582667087919),(660,132505916858528),(662,134155586912370),(664,134154512908402),(665,124258908258418),(669,139102919475354),(670,13577348635934797389885),(671,4694475664285441633123424192337446827991564322),(673,139104664330354),(674,139104664068210),(677,14832820381),(681,206716307144808),(687,1711436585663037500),(692,139096274173968),(698,432),(699,1085453825550311447),(701,8486470661086043594866),(703,12765628834200420999194),(706,1035945575932575878),(709,14315123789751604543522),(712,15089887040847405711394),(715,3514655),(716,3547451),(718,544997682620997665),(719,86871620321313),(722,3383583),(726,17594266632214),(727,10662668463157113323554),(728,14499591230488700059682),(730,14794739135668052885538),(731,3187043),(733,1080950781652107311),(734,13577348635934797389871),(739,262473513392659557448776220682),(742,3547439),(743,923349534779777160),(744,282280554095039643588122443794),(748,3547447),(749,6715335502891617730614),(751,3416379),(752,702640709861367836),(754,1693419988130340967),(755,16912449591),(759,11585118278274758623263),(761,10551947470165694996502),(768,50031738830877),(769,50583642456090),(774,886437612163849164542370693178),(777,4026925088),(778,13208413754460270772294),(779,1135039612953878729),(781,3514715),(784,12765561280206010277919),(788,986406529451376754),(790,1491096),(791,1085497268005142728),(792,1085453831522942992),(793,32989308665882),(795,80273610948728),(797,85772107784223),(798,3416427),(799,3481963),(800,32438814507037),(805,68723436552224),(806,544997684231667760),(808,13577348635934797389872),(809,12281569311),(811,3449203),(812,4612095878432226017311),(814,47833453879327),(817,1017933926604423282),(818,911200040096166688525549699102),(819,4612231017761558331496),(821,517970588104056911),(828,66528239034471),(830,56630687948822),(831,139103992750195),(835,1135031365140103282),(844,139104060350578),(850,138548666663033),(851,9298217486069867888754),(856,1139539912234213546),(862,481917599077490714),(867,927828394321231905),(870,1139534964968824946),(872,420),(882,12214992912),(887,85772108505116),(893,32438948806682),(896,8560329705972183711912),(900,837749804301860922),(903,11806735941475158581280),(906,981880385942798367),(912,16980476117),(917,1134987379708313724),(922,927843788423381039),(926,960732748074450555184060088354),(928,139104060407923),(929,100613367652383),(930,118211392749703),(934,416),(953,594245071879327059109264850984),(964,12482723895),(965,581898015011997952938223919218),(966,837765197866680351),(971,85769960300575),(979,708174246064032567532456902743),(984,103371644061172647355605014),(995,102264782921786),(996,196819561537571),(999,8855419042361449373723),(1000,8671010163818982113394),(1003,12483493946),(1004,63779392733266),(1006,3481959),(1010,86871888822305),(1013,102266796187706),(1014,116562259992721),(1017,8338874179505261527154),(1018,1080966175620202557),(1019,1139543212648104124),(1021,2213875027614258954266),(1022,1139543212648366288),(1023,10551803340134145040406),(1024,940945655644524570919362330672),(1026,124829265653053476420935767),(1032,968389382498607239),(1033,986406526230118514),(1034,139102113759385),(1035,16980353224),(1038,1139534962821079154),(1044,139103053766856),(1050,76473450479738993033724019),(1055,563016481593065532),(1056,28455182449),(1057,927828394858102817),(1059,13892788369),(1060,8080642278820318175346),(1061,138550948626493),(1062,124255217016946),(1063,1035930179346415677),(1064,563012079788089376),(1065,990912328974811250),(1066,13208413754460270542886),(1067,517964540790104090),(1071,3357573164031870754841),(1073,3481969),(1074,1657386792527667271),(1078,118211460325511),(1080,139102180843673),(1081,1134993975368638494),(1083,13651153631026661179442),(1084,1499182),(1085,1245239),(1086,1053944579064004651),(1087,129207314800794),(1088,132505379938511),(1091,1139543212648317098),(1093,1139544862318485724),(1094,1139531116342493384),(1095,837770145669005343),(1101,8053506094),(1103,1302574),(1106,9298086821201158496334),(1107,1058466323049865370),(1110,14462490573459618586630),(1112,1139510771550961680),(1114,12618036865013211848726),(1118,3449191),(1119,11677196305),(1120,1531950),(1122,1441214007192444960),(1123,8043708259925788049435),(1125,129206845038727),(1129,1085497268005109960),(1130,12281176081),(1135,14832853207),(1146,14765596832),(1147,139104060407869),(1156,13825917006),(1158,118211594494102),(1160,10551929440923711389721),(1162,1414162721943052317),(1166,8634067138824709456076),(1170,1139543212648005808),(1172,1671321),(1174,1080977170870698031),(1177,139102180860061),(1182,12483739706),(1186,188030649032726),(1188,262473513392673069347169959946),(1189,14905419600110645796898),(1193,10604445726),(1195,3514711),(1197,76473450488742895968469198),(1200,14429692049),(1205,1085496717980950733),(1211,113259362320415),(1213,13758603409),(1214,411078048925814595148352666896638757109794),(1216,1630361895557636173),(1223,139104396075209),(1237,1139543212648366292),(1240,130306826453197),(1241,8855364976073895190575),(1243,129207314809039),(1250,8670987639222433071242),(1254,2028374673607142817089751238328326),(1255,15089945614031377539106),(1262,139104396075212),(1273,114363102470279),(1279,10537345169),(1304,1049465171377447046),(1305,13893189777),(1307,14630469687),(1309,1080977169931173935),(1311,927828394321231919),(1312,113260302041135),(1313,7896044219949998620695),(1319,1035927977906790439),(1330,963884682889658520),(1336,76473450479738993033724076),(1341,86871620132894),(1343,1035914785915191329),(1345,9298140900131283918875),(1360,132505379922118),(1368,132505111232672),(1369,132502963617937),(1374,113259362320431),(1379,1139543212648169648),(1385,132505916383377),(1387,1035941173657387039),(1398,113261375586335),(1403,1360149213027319846),(1405,131953677172766),(1407,1139531116342124698),(1409,92487031332919954129707026),(1410,113261979566111),(1412,9335137995265295384776),(1416,76473450479738993235148974),(1417,2312442299146564760276648040136722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x184c0b883151135 0x19243b687a90162 0x16641f48597059a 0x382058c4b90aea) (w 0x16b42048013005e 0xf2c107826b04d2 0xa2c2c881510cb6 0xbe36886570512)) (q (w 0x188418c80150f3d 0x14741e6821904da 0x1afc1e582a9041e 0x1a6c4e784a50cb6) (w 0x184c06a81f50462 0x1c943d4817f005e 0x22f41f4861b0f86 0x1ee423286d10cae))) (q (q (w 0x1ef43a6863d0162 0x1ecc3b687c3001a 0xc8435b400d800e 0x263c3fb40158dae) (w 0x2b1c0228368805f 0x184c05d81e10192 0xa1c443818f09ce 0x11c441a8361005e)) (q (w 0x124070402f800e 0x7dc02680970126 0x1a92022c1510b16 0x2522026c84b0642) (w 0x1b7c00881d3005a 0x98412f86c10642 0x1dbc026861304b6 0x3425c802f0f56)))) (q (q (q (w 0xe1c1d58928805f 0x25e252888e8127 0x1aa2058c93d0fae 0x24c36740d5856a) (w 0x24e252868300a2 0x35600380d50642 0x1abc340813b00d1 0x21c40ad40fb8d3e)) (q (w 0x1840d0804f01f6 0x94c13080d50096 0x39206ac28d0212 0x65c17d40fb856a) (w 0x1b5c36286d508ca 0x35400640ff8db2 0x83c10c40d58162 0x1ad435180cb122a))) (q (q (w 0x15d42cc86ef0d72 0x44e12f826104b6 0x38415a875102a1 0x6cc0168013041e) (w 0x443ff89150286 0x16641f485970126 0x74c00840938aea 0x24c02581e301fe)) (q (w 0x94c30984fd0226 0x18c2049c25f04b6 0x2b4c07d804b03ce 0x94c1308093088a) (w 0x18f405880d50c26 0xbc00680070e9a 0x2454107827c8127 0x1b0419086df0196))))) (q (q (q (q (w 0x13412d826104be 0x24c3b785750b32 0xc12017c00d005e 0xaf432885090376) (w 0x13624e825b04be 0x2c616680938c92 0xbc3b587070eca 0x12e40038767001a)) (q (w 0x1f5c0fa837881ab 0x13c4e640fb8c26 0x1294328868b09b2 0x94c12d825f057a) (w 0x1d9416686490fae 0x183400d80fb0e0e 0x3543b4817b0976 0x343b3876b01f6))) (q (q (w 0x1c36888bd005e 0x1a8c02686b681ab 0x3fe13086bb0d6a 0x1fd436286d50099) (w 0x12e433f80fe8227 0x4207fc2cd0c92 0x134c15041198562 0x111409d874108c2)) (q (w 0x7bc34081190dde 0x1adc24e81f503d2 0xb3432486bb0d6a 0x46612f826104b6) (w 0x4ae36d81f502b5 0xb4009820f018d 0x24540a181d30366 0xfa42cb80110ffe)))) (q (q (q (w 0x462063c5750b32 0x12e407f86130cfe 0x354003802f001a 0x134c1a5857081ff) (w 0x1adc3778651088a 0x13c0b541198d76 0x185400d86830b7e 0x119425d84a50b62)) (q (w 0x213c36c86c50daa 0x94c36888bd0fea 0x98412f82bd0232 0x4c61668649050e) (w 0x4d625280f715ad 0x1e7407b803310ad 0x127428440338f9e 0xfe406781350066))) (q (q (w 0x4e4438803506e2 0x98415e81190262 0xa3414382cd0c92 0x22b208cc28b0512) (w 0x7a42d886150036 0x1adc23284bb01e2 0x1ae435d86b50d46 0x57425d87a28263)) (q (w 0x12c0ef811f0432 0x7040a1818f041e 0x32c0088915018e 0x1b4445e81090256) (w 0x97c12d85750b32 0xca08fc61303c2 0xdc41fc80cf095a 0x4e443880e5006a)))))) (q (q (q (q (q (w 0x98412f8131023e 0x464309825304b6 0xbc00680d501fe 0x1d3431e86d1117a) (w 0x2c43da4033800e 0x12e43df87290f56 0x5c443c875c806b 0x1c006803504a6)) (q (w 0xd601780330f7e 0x135c180829b02d5 0x194428486070b7e 0x97c15e85910b62) (w 0x1eac166864904a6 0x6c3dd87bf0e52 0x12ec3b7828b0512 0x1ed43dd84650c2a))) (q (q (w 0x3563df86d1117a 0x96c12f81ef1399 0x354309825302e2 0x119425d86150036) (w 0x1efc24980350f76 0xcc3da87ab0e52 0x3400386d1117a 0x6cc022400d805e)) (q (w 0x165c06e865904ea 0xa3c2ba859907d2 0x6e12c864b0302 0x1a6c02781ed0089) (w 0x6c3cf843115a6 0x1b7419086bf04b2 0x1db43258181018e 0x165c27e87a90e4a)))) (q (q (q (w 0x109c272401b87d2 0x184c41f855f04be 0x1f5c190884b0d96 0x19a427e85550e0e) (w 0x12e400d825b0a6e 0x1f22017c00d059a 0x5428784e10936 0x98426981b9068e)) (q (w 0x157c0f08181018e 0xbc147864b107e 0x22f400d853704b6 0x1c16686d10cd2) (w 0x5625c84fd001a 0x6e0c082590089 0x8e4065829104c9 0x1afc190805b0dba))) (q (q (w 0x3c404e81cf0036 0x6042cb85990c7a 0xfa423285750e9a 0x1db43dc828f0c96) (w 0x1c3d487250f66 0x5427e800d0aaa 0x157c26d85b48037 0xc84108884b0ba6)) (q (w 0x15543eb825304be 0x148403d87070eca 0x1f64334865704b6 0x1da40bd82cd0da2) (w 0x1c6c270402f8a6e 0x145424d85528067 0x42405e805a806b 0x11405e80e4808b))))) (q (q (q (q (w 0xd1c0dc8033006a 0x94c12d855f09a6 0x197c33481e10302 0x1554166864b107e) (w 0xbc147853709fa 0x42400380150036 0x12e403f4015801a 0x1db4428804b0f52)) (q (w 0x2194240401b8f7a 0x260429c80fd093e 0x119412e8421073e 0x60400d87b909aa) (w 0x192c43187dd0c7e 0x1db43de828f1082 0x6e3d487250f66 0x14dc3b386790ed5))) (q (q (w 0xaac38f84e0805f 0x155406382c501ca 0xd1c12d82530302 0x19a42af81b9107e) (w 0x6c29b828f059a 0xf243b940338c96 0x1ebc23287d9035a 0xd1c0dc803309aa)) (q (w 0x19a40c0825b0abe 0xb34325883f0cbe 0x6c017828f0a6e 0x360068007002a) (w 0x15ba00ac1d310f1 0x3ec00dc287097e 0x111416d87cf005f 0x1db43b382cd0c92)))) (q (q (q (w 0xce54180cd000e 0xd615a8ad30e29 0xad4025804d02e1 0x11616686490972) (w 0x4ec1c788f514c9 0x1fe22284a512c2 0xb5403f88d50d21 0x111401a879d008a)) (q (w 0x1c4c3cc8253046a 0xcc06e879f0f36 0x340038a83019a 0x1294011875e8067) (w 0x33c13086ab05c2 0x10bc1e7839d0776 0x3408482db0a76 0xfa44ab87670eda))) (q (q (w 0x10bc0174023800e 0x1924011802f8ed6 0x1db43b78767059a 0xf9c45f4023800e) (w 0x86c03f81390d36 0x1f0c36e8aff076a 0x178201ac0cb0192 0x32c43c869f094a)) (q (w 0x1fc09c8428808b 0xa9c1da80450436 0xe7400683bb019e 0xfa44ab80c90a76) (w 0x1140c6839a808b 0x32401180350196 0x19f201ac00d0066 0xffc16b40458222))))))) (q (q (q (q (q (q (w 0x1b040228787064a 0xe741da80cf054e 0x10c420b84190506 0x255c01a87b50dbe) (w 0xcc01180cb07d2 0xce064800d000e 0xeb41ef88471485 0x103400183c90c12)) (q (w 0xdac18c80750816 0x1cd402a868b0716 0x186c3838109009e 0xe2d683e90026) (w 0xe00183610095 0x3ec1fb88170035 0xb34324876f0ece 0x1db43b180030ed6))) (q (q (w 0xc04b8a428007 0x24f42d6876f0212 0xe0038033001a 0x220455082e91611) (w 0x277201ac46f0d9a 0x2bb401ac03505ba 0x129435f4097856a 0x13c04d8568813b)) (q (w 0x12c04b80cf0b5a 0x15140474097856a 0x2e4020808b0a62 0x3cc31b821f077e) (w 0xe244b0886d0772 0x42445f869b094a 0x1b72020cb05056a 0x2dc34d828d0276)))) (q (q (q (w 0x21f411b804f0ff6 0xad402581e90082 0x10604b87bd160a 0x26c35f84a50549) (w 0x10602080cf0b5a 0x1d6c0b685770db9 0x22e3e180410b5a 0x15c0f981ef035d)) (q (w 0x8f437d408f8442 0xba416b86b1031e 0x9ba04bc0910616 0x16b42ba804902de) (w 0x18dc426800e816f 0xdfc176802b0b9e 0x1c940e7874500c6 0x1a6c09b878507ea))) (q (q (w 0x12c43e8292801f 0x25c23780b7001e 0x22c3de808f0f0a 0x1b7435f80cf07ea) (w 0x244054809f014a 0x16b40b6885f0b9a 0x1e7c020875b0aea 0x1ea439287b30f86)) (q (w 0xc019800d000e 0x263c2a1862e801f 0xae1ac84e71116 0xa2414580730111) (w 0x65c0e086bd00aa 0x1df43bf877b0e16 0x41a020c5ad00c2 0x165c51f8089894a))))) (q (q (q (q (w 0x10401583e900c2 0xae15a804b0212 0x22e35b84a50d25 0x1a643fe85191611) (w 0x1ff204bc4e7070e 0x139c04b838b01a2 0x178204bc2b50096 0x1a0419081970022)) (q (w 0x7fc28940118d2a 0x140058a310786 0xdb41d5836b0676 0x11bc40e80110716) (w 0x16b404d804f012e 0x12c0158035019e 0x412002c109056a 0x222c15d82550a86))) (q (q (w 0x2e08484e704a6 0x1d3c3aa857f0e95 0x11bc3f9839d04a6 0x186c1ac857b0016) (w 0x2e2d683e90122 0x33c0e684a5034d 0x142d681090016 0x62a005c007001a)) (q (w 0x211c344402b8092 0x2843a887050056 0xd406781cd08d6 0x17a42cb80130016) (w 0x1416683e90b5a 0x1600680070212 0x1df43bd870b0099 0x4244968061118a)))) (q (q (q (w 0x2e16686490bd2 0x21e201ac4b910f2 0x1400380350082 0xd60198003001e) (w 0x3c01a82530159 0x1061cb830c806b 0xb5c101897b0b75 0x12615a83f70096)) (q (w 0xa24145801b0079 0x205c025817103d2 0x1b3402482b507ee 0x192411c804108de) (w 0x2442ba85cd059a 0x1e9c01581848093 0x136084871f0f4a 0xa3400d84450225))) (q (q (w 0x12c02781710116 0x17a425c804d056a 0x26c00982cd0c92 0x165c02480cf0142) (w 0x6e2d6810907d2 0xf413984790b79 0x7a4144828b04be 0xad4025803d82e2)) (q (w 0x33c050801b009a 0x165c2e680130092 0x15d42d685e90c92 0x42411c82cd07d2) (w 0x3c002800d000e 0x1601a80330006 0x1c14015813d0d11 0x11ac05085db0ea2)))))) (q (q (q (q (q (w 0x4c25a80cf039a 0xfa42d685e90b2e 0xd41af8005059a 0x3c00180330212) (w 0xeb4076860a800b 0xd642386c08037 0xad445f869d04c2 0x126002800f04ee)) (q (w 0xd6404785290f7d 0x13639487ab0f0e 0x1b4021802705ad 0x4dc02687ed00d6) (w 0xac360869d07ea 0x2640f080cf0dbe 0x23419b816d013e 0x17a42cb80490eba))) (q (q (w 0xb341f485ad0026 0x3c00287ab0e52 0xe0018033001a 0x162a189f31611) (w 0x10441c8852d0e12 0xe2c0e3836b08de 0x13c39a868b04f2 0x3e08482b50096)) (q (w 0xeec04088110e11 0x3c017402784f2 0x1d9c01182cd0c92 0xc003876d0ede) (w 0x256c469400f801a 0xeec4868829012a 0x165c0488a410112 0x4241f485ad00c2)))) (q (q (q (w 0x133a011c2b50096 0x9e41dd8811029a 0x1754581402f8722 0x10e0a086bd0382) (w 0x532024c7250f72 0x16299852d000a 0xb64002839d07c5 0x13c008838b06da)) (q (w 0xfa42d689570136 0x11bc1c8802f019e 0x12c0118279038e 0x2c0254005856a) (w 0x2e25c82b5160a 0x26c410288f70c65 0x2c2378339099e 0x243444680391052))) (q (q (w 0x16b404888130776 0x20440a7802e8023 0x20444680390022 0x2441dd8813121a) (w 0x2744bb40118b5a 0x144170808a8047 0x41c015831e805f 0x1a5a01cc77b0e16)) (q (w 0x247420980df12f6 0x144017808b073a 0x10bc237809b0212 0x11bc1c880230072) (w 0xb3432f85e90016 0xfa42cb801312ae 0x4406780a10136 0x232a005c5ad000a))))) (q (q (q (q (w 0x42419785850f16 0x8e402488788047 0x1c7c02187b6805f 0xbc15a804b007a) (w 0x33c050800b0046 0x16b432485cd0022 0x8e400282cd0aea 0x8140108248800b)) (q (w 0x1eec1c886bd0e56 0xe2c4db836d08de 0x13c3c3869d04f2 0x2e15a804b00c2) (w 0x1caa008c0ef10f1 0xeec40988110102 0x138c34e402184f2 0x26c05086c10056))) (q (q (w 0x2c0088021019e 0x16b42f480910026 0x1f0c3d58729059a 0x34003800f000a) (w 0x11ba002c0030066 0x20c42980670652 0x1afc21d83f50776 0x2a404c86dd019e)) (q (w 0x2e048875b02da 0x1d44382802b1161 0x33c0e6846b0142 0x42449e800b096a) (w 0xb342f4800d0006 0x16b41f485970026 0x2e0198007000a 0x2434237812707f5)))) (q (q (q (w 0x33c36083bb0106 0x5b405480990dbe 0x244005876f0eba 0x3400380050b5a) (w 0x2001c0030066 0x231411581ef03e6 0x177c2f485ef065a 0x17cc08a85a70b4a)) (q (w 0x1d6a000c0dd051e 0xecc1134005810e 0xe5c1b58333064e 0x1ef40008091055a) (w 0x12e43a187850702 0x1411c87a9001a 0x1db4147879f01ba 0xa12000c0030aaa))) (q (q (w 0x2ec31981810142 0x4067864b0b5a 0xa3c06e80050472 0x343d4876d0f3e) (w 0x2b4c44740018006 0x3e1af81ca8017 0x4613083f90d65 0x1f5a007c00f01ba)) (q (w 0x231c0208021816a 0x39a011c109001e 0x1f3c42881ef0b8e 0x15d412d825f0702) (w 0x37406c87990c96 0x3c4638023051e 0x3e11c84b90212 0x1d7c2d680910081)))))))) (q (q (q (q (q (q (q (w 0x1e642e84023801e 0x7940f180730456 0x192c2d686330cb2 0x3c11c82b50096) (w 0xc3298023051e 0x8d2007c00d0002 0x97c1ba402384a6 0xa3c04682530176)) (q (w 0x12e403080570fd6 0x3c000802304b6 0xdaa015c0030aaa 0xfd416b8327072e) (w 0xba43a380990d56 0x2ba017c0910616 0x9843828073005a 0xa3c12986330176))) (q (q (w 0x4c0158909005e 0xf7c00780230b5a 0x3e000800d0006 0x12a011c3210f8d) (w 0x1c1c3b282b506e6 0x184a015c0d704b6 0x1f3c01581ef053e 0xae06687630046)) (q (w 0xc843e788470661 0x37413086b3005f 0x33432988c70056 0xc2aa80010212) (w 0xad4423878c8057 0x42452186530ebe 0x5405d40338b5a 0xcc147864b002b)))) (q (q (q (w 0xae001800f0056 0x18cc05d80a11625 0x97c11a87510b5a 0x24f4147808d04a6) (w 0x3c067825b0056 0xc2aa800d0002 0x7d44b0868a8003 0x2c3e784d50ca2)) (q (w 0x1d9c3b680cd0a96 0x2e16686490ed2 0x1d4206841f0035 0x186c02b831d089e) (w 0x3e2d683e90026 0x6e3b584d502bd 0x1d7c1fb839705fe 0x2c2d68091001e))) (q (q (w 0x1d8c3b482cd0c92 0x1c383876d0ece 0x3400080030aaa 0x443cf400b87be) (w 0xef4025400f81ba 0x514039822b0426 0x3c2d68633056a 0x8e4001800b051e)) (q (w 0xc843b5400b801a 0xc64519400f844a 0x7d40cd868b0986 0x16f432881ef03e6) (w 0x231c01187cf09aa 0x42406680db008a 0x96c3b187650c92 0x3a008c2cd0eda))))) (q (q (q (q (w 0x15c10386cb01da 0x1c1c3b2835d008e 0x6c2007c9110d56 0x1d7c00d8023870e) (w 0x16b405080a7001e 0x1d9c3b187690022 0xb3432480cf0eda 0x3e2aa83e90b2e)) (q (w 0xa419081ef0f9d 0x192c0c0867d014e 0x96c389879b019a 0x4606e82610d66) (w 0x1acc008802f118d 0x33406e879f04c2 0x192c00a85550212 0x1d3431e800f051e))) (q (q (w 0xc003800b019e 0x3e49e800b8002 0x4611a80dd146d 0x4c03181030e9d) (w 0x21c0a28073005a 0x16b431980bb0382 0x18b4060801103e2 0x165c1ef800f051e)) (q (w 0x4001807707d2 0x11ac072400f8016 0x33c49e805b0022 0xfa42cb8077001e) (w 0xc2aa80010016 0x2e01088128003 0x10c4384884b0485 0xcbc45384190782)))) (q (q (q (w 0xe84025400f84f2 0x198c34382b5073a 0x1143af800f08de 0x1554064800b019e) (w 0x1d9c00680010006 0x2e00383e912ae 0x3e409802707a1 0x504080894b0531)) (q (w 0x28443c825b00aa 0x244009800f019e 0x34001800b0b5a 0x1c1c3b281090002) (w 0xb1a005c0070eda 0x1b7431b8435066a 0xa0c05a80bf00e2 0xeec42488130c52))) (q (q (w 0x21f410e400f8192 0x1e1419782b50096 0x1b742188419008a 0x32411c87a90f66) (w 0x3c2ba864b019e 0x462aa828f0196 0x4e23d84790abd 0x1a341c7806f1251)) (q (w 0x105c3c083b508aa 0x1b3c35784310642 0x198c4a28686802b 0x255c2aa887f08de) (w 0x194c00a811107d2 0x192c0f0801104c2 0x324065800f019e 0x40068555000e)))))) (q (q (q (q (q (w 0x1e12007c0030016 0x4646f865301c6 0x560d980130ba1 0x604334825b00e6) (w 0xb342d686330176 0xa3c11c80110c96 0x28411580148023 0x18cc05d81810cd2)) (q (w 0x33c32582cd0b5a 0x2c147800f0022 0x4001800d0472 0x1e2007c93d0017) (w 0x19f43c2887f0046 0x15543d9875b0152 0xc00584b5019e 0xe6c0c68001000e))) (q (q (w 0x2c00780c90196 0x96c0398b128003 0x21c31980bb0b5a 0x19a40098001000a) (w 0xa3c32582cd0302 0x34001800b001e 0x42c3d888c68003 0xfa44ab83410212)) (q (w 0x43c0ea400385a2 0xd043d9879f0f0a 0x1616883e912ae 0x115c36b89ff14fd) (w 0x4005c1090242 0x6d43d0400d800e 0x99c359879d094a 0x34335800f8312)))) (q (q (q (w 0x1416881230682 0x4600380010212 0x107c24e819d0ccd 0x1e04452878710ee) (w 0x56425283a510ae 0x1d7c3bc877d0e16 0x1400888430d8e 0xb3432f83410006)) (q (w 0xb4408486d10cae 0x2001c0070002 0x3dc23a4005821a 0x18ea008c1090f2e) (w 0x46c25481090012 0xb441a08857083a 0x14008800b001e 0x42409180070006))) (q (q (w 0x43c33e40038002 0x1942003c2d10682 0x2e2f285570582 0x4240cf812502cd) (w 0xdac0ac400f8002 0x10742058319000e 0x67c123839915a6 0x461f4861b0212)) (q (w 0x11841b882c10a11 0x5624e811b088a 0x1c36389ff020d 0xfa42cb8109033e) (w 0x4168800d000a 0x11e429e8012800f 0x5401a869c8027 0x67c09181250166))))) (q (q (q (q (w 0x4416686490212 0x4006800f000a 0x2143d3401b800e 0x1742010c2d10682) (w 0x80412d82df0cba 0xe5412f85ef042e 0xb343348603074e 0x12743e485750b32)) (q (w 0xd0400586d1117a 0x197c3248123024a 0x8400982d1059a 0x1400880070036) (w 0x340848003001e 0x165c16686690c92 0x85a001c00107d2 0x197c324859d0016))) (q (q (w 0x211c3bc4005859a 0x1e7425287a1000a 0x1e640c482670d66 0xc3b1879f0e26) (w 0x3400081090246 0x10c400480068007 0xc000810905c6 0x29c40de89248003)) (q (w 0x1aaa001cb11110e 0xec3aa400584ae 0x5544b582d6800f 0x51c1a8400988da) (w 0x16002876c8017 0x26cc00581950625 0x2154242818305ce 0x28c36888bd093a)))) (q (q (q (w 0x2af42ba85d902ca 0x73c380400b9476 0x3e0e789c4801b 0xfba001c1cf0005) (w 0x73c01b4011839e 0x6e16883408027 0x6aa010c3590a51 0x227c011c2390002)) (q (w 0xa622c862c804f 0x1fc005402b80be 0x134c390874101ea 0x24cc222837106ee) (w 0x9c015801b025e 0x1bf43b684b90472 0x19243de87b30002 0x11a2005c253059a))) (q (q (w 0x5c11f8487041a 0x28c2db81010156 0x21440ca801b0e7a 0x1f0c44f8a4f15ee) (w 0x17342ec88bd0016 0x12e411c85750da2 0x1c9400086fd0eda 0x94c3de87b30f52)) (q (w 0x1a6424d89aa8017 0xc23184710906 0x1ecc27e84b9067e 0x7842288ab28007) (w 0x5e147864b0e1e 0x4cc3c284d10251 0x28c43d80590642 0x1f0c00b811b0036))))))) (q (q (q (q (q (q (w 0x17642cc88bd0006 0xb342ba86d10bd2 0x1db411c8027149e 0x1ea439280010dfa) (w 0x1bfa001c00b04a6 0x92005c6f910a2 0x1740d440258122 0x14fa015c89f0006)) (q (w 0x1b44127824b0516 0x1ea43de885102e2 0x1e2410682530e4a 0xac001847d0972) (w 0x3841d48524805b 0x8fc2db816308ce 0x64401281510b16 0x18cc13880310192))) (q (q (w 0x92c2ec85990cae 0x15d436882bf049e 0x1db439287a9041a 0x6a4016801b04a6) (w 0xc02e847d0972 0xa8c3e140258056 0x17a412986fd002e 0x17411c8789059a)) (q (w 0x5e012802b0006 0x1dba016c0ab03a1 0x186c3b186cb01f2 0x4cc190867f0cd2) (w 0x9400282cd07d2 0x174374876d0036 0x662002c0170006 0x94c0e181330642)))) (q (q (q (w 0x1764016887b0356 0xc02e82390aea 0x5c00d80250056 0x42002c005041a) (w 0x11b400f803f00fa 0xc08b803a8023 0x88c0bb4017800a 0x12bc1e0800d02ae)) (q (w 0x11b40aa80090d4e 0x2602e81a3113e 0x3a400783290fa1 0x2435383c102d2) (w 0x4401d801302aa 0x1740d18017113e 0x1411c800308da 0x160f485048007))) (q (q (w 0x7e2004c00110e5 0x1164252890900a6 0x9c11c862d0472 0x8e403c800d8046) (w 0xa5c3cf400f8006 0x1afc19081330dba 0x3c001823900ee 0x19a42f3825304a2)) (q (w 0x186c2ba8599059a 0x8c3c4800d07d2 0x3aa006c2ef0007 0x3e43c80030002) (w 0x1182008c0030031 0x52a009c61708ba 0x1d4c42882cd0126 0x1d4406187570eb6))))) (q (q (q (q (w 0x3c00187470e0a 0x2c40b840178972 0x1b8437986f510a2 0x437c86fd0dd2) (w 0x5c00784b9056e 0x67c07b89528033 0x5c15b80190002 0x2144014875c802f)) (q (w 0x1d1c06187570dce 0x6600780010006 0x254c1b888710d85 0x7a4005864d0c82) (w 0x1be437e86e90dea 0x6415b800f0002 0x5440a87e48017 0x1bd40f4849d0cca))) (q (q (w 0x192408d86f90dfa 0x6400582b7059a 0x2e000800f002e 0x437e832114f5) (w 0x79c4238684802b 0xa3413082c30d42 0x1bf400780150d86 0x416685e90dd2)) (q (w 0xc2200bc00b002b 0xadc00b800b08a2 0xc240054017802e 0x6da005c0170236) (w 0x1544002827f068a 0x18ac32284670a42 0x195c4be859104d2 0x97c2f486490b9a)))) (q (q (q (w 0x15d436882890516 0x160f48171059a 0x68c00181870dcd 0x1bfa00bc0010016) (w 0x1be41c3801702c2 0x1bcc25c81a3000a 0x11f437e86e90dc2 0x4001800f0016)) (q (w 0x17341448310800b 0x1be40f4857502e2 0x65c37986e108fa 0x3c00280150dee) (w 0x437480030016 0x167c11d87e4800b 0x47200ac11b102a 0x96c2af883f083e))) (q (q (w 0x5437f8009051e 0x197c33480c50de2 0x1b8437486fd059a 0x400581a3000a) (w 0x201433484028013 0x1bfc378841d051e 0xe1c00b80c508c2 0x2c0d180090df2)) (q (w 0x46c00086e90dfa 0x1082004c0050036 0x1bfc332828f0aa2 0x1bf437c81e9002a) (w 0x1bdc16686490dd2 0x4002800f0012 0xe1c0348012802b 0x1408d8009002a)))))) (q (q (q (q (w 0xadc002c00b0002 0x7842288ab08013 0x5c43ab8641070e 0x1d1c07286c9051a) (w 0xadc002800f0006 0x240614005800a 0x5c2002c003000a 0x1d5c07286c9051a)) (q (w 0x2600780030e8e 0x14c4a9801d0d09 0x3c00280010dda 0x2600482b70017) (w 0x12944a9400d801a 0x4b426f85ae801f 0x6941308801084a 0xa3c10b825f04b6))) (q (q (w 0x340f4800f0dfe 0xb342ce86490cd2 0x1b8437480090dfa 0x1400086ed0de6) (w 0x2904006400f80ca 0x30c15b8005001e 0x2bea006c0030012 0xc00480c30002)) (q (w 0xadc0084001801a 0x4cc31640098016 0x33a006c00b0002 0x84039807b116a) (w 0x60412d84510ba2 0x184c31989570366 0x1d3c30080d307d2 0x394364828d001a)))) (q (q (w 0x1d443a5875b0ea6 0x400280030e8e 0x2c15b80090016 0x34c0e0889e8003) (w 0x1d3c00380e50d92 0x394364828d001a 0x2400580030e8e 0x71400582b70002)) (q (w 0xabc000c00b0006 0x1646080008007 0x2422000c2b30001 0x211c372400780c2) (w 0x1402780070c5a 0x80030356 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h28 h32 h55 h59 h61 h95 h97 h108 h112 h114 h124
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1227,(R (R u108 Z2273 108) u124 124),Z3680⟩,⟨(R u65 Z443 65),(R u95 Z1484 95),(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨Z719,(R u34 Z1800 34),Z2878,Z3981⟩,⟨(R u28 (R u18 Z981 18) 28),(R u112 Z2042 112),(R u63 (R u32 Z3273 32) 63),Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1280,Z2337,Z3756⟩,⟨Z525,(R u32 Z1516 32),Z2654,Z3919⟩,⟨(R u32 Z780 32),Z1872,(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨Z1053,Z2067,Z3427,Z4132⟩⟩,⟨⟨Z287,(R u95 Z1378 95),(R u112 Z2369 112),Z3809⟩,⟨Z565,(R u32 (R u28 Z1623 28) 32),(R (R Z2722 u55 55) u61 61),Z3939⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),Z2991,Z4031⟩,⟨(R u82 Z1108 82),Z2109,Z3505,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 Z320 7),(R u32 (R u28 Z1413 28) 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3860⟩,⟨Z651,Z1763,Z2776,Z3961⟩,⟨Z926,(R Z1979 u55 55),(R Z3200 u61 61),Z4054⟩,⟨Z1182,Z2185,Z3594,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1242,(R Z2299 u61 61),Z3703⟩,⟨(R u65 Z452 65),(R u32 Z1501 32),Z2623,Z3901⟩,⟨Z724,(R u108 (R u98 Z1827 98) 108),(R Z2884 u55 55),Z3986⟩,⟨(R u82 Z1008 82),(R u112 Z2046 112),Z3321,Z4114⟩⟩,⟨⟨(R Z191 u66 66),Z1288,(R Z2351 u48 48),Z3773⟩,⟨Z531,Z1545,Z2665,Z3923⟩,⟨(R u32 Z791 32),Z1886,Z2948,Z4015⟩,⟨Z1065,Z2080,Z3463,(R Z4149 u124 124)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z1391 u92 92) u123 123),Z2375,Z3826⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2736,Z3944⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),Z3010,Z4036⟩,⟨(R u82 Z1119 82),(R u34 Z2122 34),Z3524,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z402 u71 71),Z1452,Z2512,Z3873⟩,⟨Z659,Z1777,Z2782,Z3965⟩,⟨Z937,(R (R Z2007 u71 71) u119 119),(R (R Z3224 u125 125) u128 128),Z4060⟩,⟨(R u32 Z1191 32),(R Z2196 u59 59),Z3614,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1256,Z2320,Z3719⟩,⟨Z512,Z1506,(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨(R u7 Z735 7),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z3996⟩,⟨Z1025,Z2053,Z3328,Z4120⟩⟩,⟨⟨(R u1 Z211 1),(R u28 (R u18 Z1303 18) 28),(R u112 Z2359 112),Z3789⟩,⟨Z541,(R u127 (R u95 Z1594 95) 127),Z2680,Z3929⟩,⟨Z808,Z1893,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨Z1076,Z2093,Z3488,Z4155⟩⟩,⟨⟨(R u7 Z309 7),(R u32 (R u28 Z1400 28) 32),(R u63 Z2398 63),Z3832⟩,⟨Z627,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),(R u28 Z3086 28),Z4042⟩,⟨Z1130,(R u98 Z2148 98),Z3553,Z1130⟩⟩,⟨⟨Z406,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3879⟩,⟨Z665,Z1782,Z2789,Z3971⟩,⟨Z952,Z2011,(R Z3229 u128 128),Z4081⟩,⟨(R u32 Z1199 32),(R (R Z2222 u111 111) u123 123),Z3619,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1268,(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨Z518,(R u32 Z1512 32),(R (R Z2646 u119 119) u123 123),Z3915⟩,⟨(R (R Z772 u71 71) u111 111),Z1852,Z2920,Z4006⟩,⟨Z1043,(R u112 Z2057 112),Z3339,Z4125⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2364,Z3800⟩,⟨Z554,(R u127 (R u95 Z1599 95) 127),Z2700,Z3935⟩,⟨(R u112 Z816 112),(R Z1901 u97 97),Z2971,Z4026⟩,⟨(R u18 Z1089 18),Z2100,Z3495,(R Z4160 u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R u32 (R u28 Z1406 28) 32),(R u112 (R u108 Z2472 108) 112),Z3848⟩,⟨Z632,Z1746,Z2757,Z3956⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3195,Z4047⟩,⟨(R u95 Z1157 95),(R u108 (R u98 Z2158 98) 108),Z3579,(R u95 Z1157 95)⟩⟩,⟨⟨(R u1 Z424 1),(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨Z674,Z1792,(R Z2804 u114 114),Z3977⟩,⟨Z963,(R Z2033 u48 48),(R u63 Z3266 63),Z4104⟩,⟨Z1212,(R u112 (R u108 Z2256 108) 112),Z3637,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1229 u96 96),Z2276,Z3684⟩,⟨(R u65 Z446 65),(R u95 Z1487 95),(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨Z720,(R u34 Z1802 34),(R Z2880 u55 55),Z3982⟩,⟨(R u28 (R u18 Z985 18) 28),Z2043,Z3317,Z4111⟩⟩,⟨⟨Z173,Z1282,Z2339,Z3763⟩,⟨Z528,Z1533,Z2655,Z3920⟩,⟨(R u32 Z783 32),Z1875,(R (R Z2935 u59 59) u61 61),Z4012⟩,⟨Z1058,Z2070,Z3451,Z4141⟩⟩,⟨⟨Z288,(R u95 Z1379 95),(R u112 Z2370 112),Z3813⟩,⟨(R u28 Z568 28),(R u32 (R Z1630 u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),Z2997,(R Z4032 u124 124)⟩,⟨(R u82 Z1109 82),(R Z2112 u97 97),Z3506,(R Z4167 u124 124)⟩⟩,⟨⟨(R u7 Z323 7),(R u28 Z1414 28),Z2488,Z3861⟩,⟨Z653,Z1764,Z2778,Z3962⟩,⟨Z934,Z1985,(R Z3201 u61 61),Z4055⟩,⟨(R u32 Z1184 32),(R (R Z2191 u44 44) u59 59),Z3595,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,(R Z2300 u61 61),Z3706⟩,⟨Z455,(R u32 Z1502 32),Z2624,Z3902⟩,⟨Z725,(R u98 Z1828 98),Z2897,Z3993⟩,⟨(R u82 Z1009 82),Z2047,Z3323,Z4116⟩⟩,⟨⟨Z194,(R u28 (R u18 Z1290 18) 28),(R u112 Z2356 112),Z3774⟩,⟨Z532,Z1546,Z2670,Z3924⟩,⟨(R u32 Z794 32),Z1887,Z2958,Z4016⟩,⟨Z1069,Z2086,Z3465,Z4151⟩⟩,⟨⟨(R u7 Z304 7),(R u32 (R u28 Z1395 28) 32),Z2380,Z3828⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R (R Z3013 u114 114) u124 124),Z4038⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3540,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z403 u71 71),Z1453,Z2513,Z3874⟩,⟨Z660,Z1778,Z2783,Z3967⟩,⟨Z938,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z4061⟩,⟨Z1192,(R u108 Z2198 108),Z3615,Z1192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1259,(R (R Z2323 u111 111) u125 125),Z3721⟩,⟨Z513,Z1507,(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨(R u7 Z739 7),(R u108 (R u98 Z1839 98) 108),(R (R Z2910 u119 119) u128 128),Z3997⟩,⟨Z1032,(R u112 Z2054 112),Z3333,Z4121⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),Z2361,Z3791⟩,⟨Z542,(R u127 (R u95 Z1595 95) 127),Z2692,Z3930⟩,⟨(R u112 Z810 112),Z1894,(R (R Z2964 u123 123) u125 125),Z4022⟩,⟨(R u18 Z1077 18),Z2094,Z3489,(R Z4156 u124 124)⟩⟩,⟨⟨(R u7 Z310 7),(R u32 (R u28 Z1401 28) 32),(R u63 Z2399 63),Z3833⟩,⟨Z628,(R u98 Z1736 98),Z2753,Z3951⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),(R (R Z3092 u44 44) u59 59),Z4044⟩,⟨(R u7 Z1132 7),(R u98 Z2151 98),Z3559,(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3880⟩,⟨Z667,Z1789,Z2793,Z3973⟩,⟨Z953,Z2014,(R u63 Z3235 63),Z4095⟩,⟨(R u32 Z1200 32),(R u112 (R u108 Z2250 108) 112),Z3620,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1271,(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z519,(R u32 Z1513 32),Z2647,(R Z3916 u124 124)⟩,⟨Z777,Z1854,Z2921,Z4007⟩,⟨Z1044,Z2060,Z3341,Z4127⟩⟩,⟨⟨(R u65 Z239 65),(R u28 Z1343 28),Z2365,Z3801⟩,⟨Z556,(R (R u95 Z1600 95) u96 96),Z2710,Z3936⟩,⟨(R u112 Z818 112),(R Z1903 u97 97),Z2977,Z4028⟩,⟨(R u18 Z1094 18),Z2102,Z3496,Z4161⟩⟩,⟨⟨(R u7 Z317 7),(R u32 (R u28 Z1407 28) 32),(R u112 (R u108 Z2474 108) 112),Z3849⟩,⟨Z633,Z1751,Z2762,Z3957⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1950 98),Z3197,(R Z4048 u124 124)⟩,⟨(R u95 Z1160 95),(R u98 Z2160 98),Z3582,(R u95 Z1160 95)⟩⟩,⟨⟨(R u1 Z426 1),(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z675,(R Z1794 u97 97),(R Z2805 u114 114),Z3978⟩,⟨Z964,(R u112 Z2039 112),(R u63 (R u32 Z3268 32) 63),Z4106⟩,⟨Z1215,(R u108 Z2258 108),Z3639,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2281,Z3686⟩,⟨(R u65 Z449 65),Z1490,(R (R Z2619 u55 55) u59 59),Z3897⟩,⟨Z721,(R u34 Z1811 34),(R Z2881 u55 55),Z3983⟩,⟨(R u82 Z997 82),Z2044,Z3318,(R Z4112 u124 124)⟩⟩,⟨⟨Z184,Z1283,Z2348,Z3765⟩,⟨Z529,Z1535,Z2656,Z3921⟩,⟨(R u32 Z785 32),Z1880,(R (R Z2938 u59 59) u61 61),(R Z4013 u124 124)⟩,⟨Z1059,Z2076,Z3460,Z4145⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R u112 Z2371 112),Z3817⟩,⟨(R u108 Z606 108),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),Z2998,Z4033⟩,⟨(R u82 Z1113 82),(R Z2114 u97 97),Z3517,(R u82 Z1113 82)⟩⟩,⟨⟨Z353,(R u28 Z1418 28),Z2499,Z3866⟩,⟨Z654,Z1765,Z2779,Z3963⟩,⟨Z935,(R (R Z2005 u111 111) u119 119),Z3220,Z4057⟩,⟨(R u32 Z1187 32),(R (R Z2193 u44 44) u59 59),Z3596,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,(R Z2302 u61 61),Z3716⟩,⟨Z486,(R u32 Z1503 32),Z2630,Z3906⟩,⟨(R u7 Z726 7),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z3994⟩,⟨(R Z1021 u92 92),(R u112 Z2051 112),Z3325,Z4118⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1293 18),(R u112 Z2357 112),Z3784⟩,⟨Z533,(R Z1547 u96 96),Z2671,Z3926⟩,⟨(R Z799 u48 48),Z1888,(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨Z1070,Z2088,Z3467,Z4153⟩⟩,⟨⟨(R u7 Z305 7),(R u28 Z1398 28),(R u63 Z2394 63),Z3829⟩,⟨Z622,(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),(R (R Z3015 u114 114) u124 124),Z4039⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),Z3543,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z404 u71 71),Z1464,Z2525,Z3875⟩,⟨Z663,Z1779,Z2787,Z3969⟩,⟨Z941,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R Z4063 u124 124)⟩,⟨(R u32 Z1196 32),(R u108 Z2200 108),Z3616,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1260,(R Z2324 u111 111),Z3722⟩,⟨Z516,Z1509,(R Z2643 u119 119),Z3913⟩,⟨(R Z747 u31 31),(R u108 (R u98 Z1840 98) 108),(R Z2911 u128 128),Z3998⟩,⟨Z1037,(R u112 Z2055 112),Z3335,(R Z4122 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2362,Z3793⟩,⟨Z548,(R u127 (R u95 Z1597 95) 127),(R (R Z2697 u114 114) u124 124),Z3932⟩,⟨(R u112 Z812 112),Z1898,Z2965,Z4023⟩,⟨(R u18 Z1081 18),Z2096,Z3491,Z4157⟩⟩,⟨⟨(R u7 Z314 7),(R u28 Z1403 28),(R u63 Z2401 63),Z3835⟩,⟨Z630,(R u98 Z1739 98),Z2755,Z3953⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3177,Z4045⟩,⟨(R (R Z1151 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3560,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z668,Z1790,Z2794,Z3975⟩,⟨Z961,Z2017,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4099 u124 124)⟩,⟨(R u32 Z1202 32),(R u108 Z2253 108),Z3632,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1274,Z2329,Z3745⟩,⟨Z522,(R u32 Z1514 32),Z2652,Z3917⟩,⟨Z778,Z1866,Z2922,Z4008⟩,⟨Z1046,Z2064,Z3385,Z4129⟩⟩,⟨⟨Z249,(R u28 Z1344 28),(R u112 Z2367 112),Z3803⟩,⟨Z557,(R u32 (R u28 Z1617 28) 32),Z2719,Z3937⟩,⟨(R u112 Z821 112),Z1905,Z2978,Z4029⟩,⟨(R u82 Z1103 82),Z2103,Z3498,(R Z4163 u124 124)⟩⟩,⟨⟨(R u7 Z318 7),(R u32 (R u28 Z1411 28) 32),(R u112 Z2476 112),Z3854⟩,⟨Z634,Z1752,Z2767,(R Z3959 u124 124)⟩,⟨Z917,Z1955,(R Z3198 u61 61),Z4049⟩,⟨(R u95 Z1166 95),(R u98 Z2163 98),Z3589,(R u95 Z1166 95)⟩⟩,⟨⟨(R u65 Z440 65),Z1478,Z2594,Z3885⟩,⟨Z692,(R Z1795 u97 97),Z2859,(R Z3979 u124 124)⟩,⟨Z967,Z2040,(R u63 Z3269 63),Z4108⟩,⟨Z1218,(R u112 (R u108 Z2262 108) 112),Z3641,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R Z2297 u61 61),Z3696⟩,⟨(R u65 Z450 65),Z1500,(R (R Z2620 u55 55) u59 59),Z3900⟩,⟨Z722,(R u98 Z1826 98),(R Z2883 u55 55),Z3985⟩,⟨(R u82 Z1000 82),(R u112 Z2045 112),Z3319,Z4113⟩⟩,⟨⟨Z185,Z1286,Z2349,Z3771⟩,⟨Z530,Z1536,Z2664,Z3922⟩,⟨(R u32 Z789 32),Z1881,Z2946,(R Z4014 u124 124)⟩,⟨Z1064,Z2077,Z3462,Z4147⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1384 95),Z2374,Z3823⟩,⟨(R Z612 u92 92),(R u34 (R u1 Z1666 1) 34),Z2732,Z3943⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),Z3001,Z4034⟩,⟨(R u82 Z1115 82),Z2117,Z3521,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z401 u71 71),Z1447,Z2511,Z3868⟩,⟨Z657,Z1766,Z2781,Z3964⟩,⟨Z936,(R (R Z2006 u71 71) u111 111),Z3223,Z4059⟩,⟨(R u32 Z1190 32),(R (R Z2195 u44 44) u59 59),Z3613,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1254,Z2307,Z3718⟩,⟨(R Z511 u66 66),(R u32 Z1504 32),Z2636,Z3907⟩,⟨(R u7 Z729 7),(R u108 (R u98 Z1836 98) 108),(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨Z1023,(R u112 Z2052 112),Z3327,Z4119⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u28 (R u18 Z1299 18) 28),(R u112 Z2358 112),Z3787⟩,⟨Z536,(R u127 (R u95 Z1592 95) 127),Z2679,Z3928⟩,⟨(R u112 Z807 112),Z1892,(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨Z1074,Z2091,Z3473,Z4154⟩⟩,⟨⟨(R u7 Z308 7),(R u32 (R u28 Z1399 28) 32),(R u63 Z2396 63),Z3830⟩,⟨Z624,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),(R (R Z3017 u114 114) u124 124),Z4040⟩,⟨Z1129,(R u108 (R u98 Z2145 98) 108),Z3546,Z1129⟩⟩,⟨⟨Z405,(R Z1468 u31 31),(R (R Z2537 u97 97) u114 114),Z3876⟩,⟨Z664,Z1780,Z2788,Z3970⟩,⟨Z950,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4064⟩,⟨(R u32 Z1197 32),Z2211,Z3617,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1265,(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z517,Z1510,(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨(R u95 Z753 95),(R u98 Z1841 98),Z2912,Z4005⟩,⟨Z1038,Z2056,Z3337,Z4123⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2363,Z3797⟩,⟨Z551,(R u127 (R u95 Z1598 95) 127),(R (R Z2699 u114 114) u124 124),Z3934⟩,⟨Z814,(R Z1900 u97 97),Z2966,Z4024⟩,⟨(R u18 Z1083 18),Z2097,Z3493,Z4158⟩⟩,⟨⟨(R u7 Z315 7),(R u28 Z1404 28),(R u63 Z2402 63),Z3837⟩,⟨Z631,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,Z3955⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3194,Z4046⟩,⟨Z1156,(R u108 (R u98 Z2157 98) 108),Z3575,Z1156⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z671,Z1791,(R Z2802 u114 114),Z3976⟩,⟨Z962,Z2021,(R u63 Z3265 63),Z4103⟩,⟨Z1205,(R u112 (R u108 Z2254 108) 112),Z3635,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1277,Z2335,Z3749⟩,⟨Z524,(R u32 Z1515 32),Z2653,Z3918⟩,⟨Z779,Z1867,(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨Z1048,Z2065,Z3424,(R Z4131 u124 124)⟩⟩,⟨⟨Z261,(R (R Z1367 u31 31) u59 59),(R u112 Z2368 112),Z3806⟩,⟨Z558,(R u32 (R u28 Z1618 28) 32),(R (R Z2721 u55 55) u61 61),(R Z3938 u124 124)⟩,⟨(R Z824 u96 96),(R u34 Z1910 34),Z2989,Z4030⟩,⟨(R u82 Z1107 82),Z2106,Z3500,Z4164⟩⟩,⟨⟨(R u7 Z319 7),(R u32 (R u28 Z1412 28) 32),(R u112 (R u108 Z2479 108) 112),Z3858⟩,⟨Z648,Z1754,Z2768,Z3960⟩,⟨Z924,Z1958,(R Z3199 u61 61),Z4053⟩,⟨(R (R Z1178 u71 71) u119 119),Z2170,Z3591,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u65 Z441 65),Z1479,Z2597,Z3886⟩,⟨Z700,(R Z1796 u97 97),Z2872,Z3980⟩,⟨(R u28 (R u18 Z972 18) 28),Z2041,(R u63 (R u32 Z3271 32) 63),Z4109⟩,⟨Z1224,(R u112 (R u108 Z2267 108) 112),Z3670,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
