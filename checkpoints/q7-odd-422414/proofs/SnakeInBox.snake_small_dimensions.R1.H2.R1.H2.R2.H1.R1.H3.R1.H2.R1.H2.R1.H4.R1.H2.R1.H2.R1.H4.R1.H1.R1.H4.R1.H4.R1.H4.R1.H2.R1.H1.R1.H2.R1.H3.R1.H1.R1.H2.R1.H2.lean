import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677491246) (lf 90119) (lf 90119)) (lf 7046766631) (lf 1071978770998050958) (lf 68727597867093)) (node (node (lf 13758505101) (lf 16241279043) (lf 13758505101) (lf 13758505101)) (lf 12953460881) (lf 48934106603545) (lf 3424537)) (node (lf 5838659603) (lf 103366643826858) (lf 121510733389981) (lf 3293515)) (node (lf 121508719763613) (lf 13490512007) (lf 1630362445917470762) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 113261912113206) (lf 4764917767) (lf 4764917767)) (lf 12550758539) (lf 6510157841) (lf 712759)) (node (node (lf 113811198713999) (lf 15033172054) (lf 113811198713999) (lf 113811198713999)) (lf 133053390676114) (lf 123709622395033) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 12953559227) (lf 15101321423) (lf 3473755)) (node (lf 2214830097) (lf 58829979623499) (lf 13429788191944845590604) (lf 138548129792016))) (node (node (node (lf 109961364447366) (lf 123157785346106) (lf 109961364447366) (lf 109961364447366)) (lf 1941693) (lf 1089987672217763986) (lf 1711436585663037532)) (node (node (lf 792721505079361672) (lf 131956428636256) (lf 792721505079361672) (lf 792721505079361672)) (lf 3691405335) (lf 122610245001371) (lf 3326259)) (node (lf 1946378259) (lf 1441187618644951072) (lf 1859683) (lf 3342697)) (node (lf 88521223381137) (lf 129207314768011) (lf 16175194287) (lf 138548666662936))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 1071952929991475342) (lf 16443449557) (lf 3227907)) (node (node (lf 12013723795) (lf 138554706460786) (lf 12013723795) (lf 12013723795)) (lf 66524816023577) (lf 68725718605853) (lf 3408193)) (node (lf 120409073885339) (lf 630851) (lf 130857454813350) (lf 3309941)) (node (lf 352291) (lf 14832738507) (lf 7852679267) (lf 11677319203)))) (node (node (node (node (lf 1138823) (lf 119858445107246) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 7583948877) (lf 136905641320661)) (node (node (lf 1140973575) (lf 16912449603) (lf 1140973575) (lf 1140973575)) (lf 1080969475564880016) (lf 48934106505241) (lf 3490077)) (node (lf 84023517546404981246148614) (lf 1548349) (lf 139103322218701) (lf 3457359)) (node (lf 8117288054694580748428) (lf 729161) (lf 130307900137643) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 1728595) (lf 8121131097)) (node (node (lf 927820697673220230) (lf 16241279062) (lf 927820697673220230) (lf 927820697673220230)) (lf 7852171315) (lf 1794139) (lf 3309863)) (node (lf 88520954929289) (lf 16980091067) (lf 6510321753) (lf 3318163)) (node (lf 4362346521) (lf 99739700883462732043010058) (lf 16175177963) (lf 102264782405656))) (node (node (node (lf 2885787659) (lf 133053390143546) (lf 2885787659) (lf 2885787659)) (lf 26941189349391) (lf 6241820755) (lf 139104664527069)) (node (node (lf 3422724115) (lf 16107044965) (lf 3422724115) (lf 3422724115)) (lf 12282380454) (lf 999920078253801626) (lf 3178809)) (node (lf 32437539397651) (lf 106115489988768) (lf 827491) (lf 3506539)) (node (lf 123705863938193) (lf 8634058123378647646346) (lf 1958095) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (lf 35737416622097) (lf 16443416725) (lf 3350935)) (node (lf 14161436819) (lf 33539064487979) (lf 53332555702301) (lf 3547567)) (node (lf 981870491076804746) (lf 1679555) (lf 1908841) (lf 3309943)) (node (lf 1315106070263562274) (lf 14832738445) (lf 7718330419) (lf 1597475)))) (node (node (node (node (lf 1597579) (lf 131953073193006) (lf 1597579) (lf 1597579)) (lf 58827026554891) (lf 5302198289) (lf 136355885498580)) (node (node (lf 3154239499) (lf 123159127523406) (lf 3154239499) (lf 3154239499)) (lf 63225878470707) (lf 66526963769417) (lf 3440927)) (node (lf 100065759912082) (lf 33539064504349) (lf 139103053652125) (lf 3162451)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 1071986469458493610) (lf 9664380944))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 1450155) (lf 63228026216531) (lf 136905641238745)) (node (node (lf 3288473613) (lf 14630559834) (lf 3288473613) (lf 3288473613)) (lf 4094074901) (lf 1558296054712582170) (lf 3326251)) (node (lf 119307280490633) (lf 139101174472861) (lf 123710025212065) (lf 3490145)) (node (lf 6510092321) (lf 129206509478091) (lf 139104396091597) (lf 113259898847256))) (node (node (node (lf 2885902347) (lf 13087801408) (lf 2885902347) (lf 2885902347)) (lf 1360113478899384334) (lf 5973385237) (lf 139104597278908)) (node (node (lf 3422773267) (lf 131957099724906) (lf 3422773267) (lf 3422773267)) (lf 35737953558581) (lf 53332555817045) (lf 3391803)) (node (lf 6107127827) (lf 614467) (lf 16040927459) (lf 3285391)) (node (lf 123708011454617) (lf 6241755211) (lf 7584194609) (lf 10469687324))) (node (node (node (lf 1207006482650996746) (lf 14631329882) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 62126769446953) (lf 5973401623) (lf 3514795)) (node (lf 116558434312338) (lf 1414163272303001626) (lf 105181121531399715324264476) (lf 3260741)) (node (lf 51131384569883) (lf 1745101) (lf 16712081641) (lf 3219847)) (node (lf 10846928731713944436742) (lf 5302214671) (lf 133605898215603) (lf 15033172003)))) (node (node (node (node (lf 1006706695) (lf 102266795671606) (lf 1006706695) (lf 1006706695)) (lf 10994736881380117200906) (lf 7584096333) (lf 991319)) (node (node (lf 96216999387275) (lf 133054732320846) (lf 96216999387275) (lf 96216999387275)) (lf 133602945163411) (lf 136904298930389) (lf 3178789)) (node (lf 48929945346069) (lf 68723839311925) (lf 9298167940976811278492) (lf 3211609)) (node (lf 157232310435854) (lf 15638012041) (lf 68727060930667) (lf 128652524994576))) (node (node (node (lf 84122371432583) (lf 13087752250) (lf 84122371432583) (lf 84122371432583)) (lf 1548465) (lf 133605361361107) (lf 136905574121688)) (node (node (lf 720655664502898824) (lf 136354072559706) (lf 720655664502898824) (lf 720655664502898824)) (lf 31339772698647) (lf 121510733439179) (lf 3506479)) (node (lf 972861642219094152) (lf 35738222010417) (lf 1013431976714764448) (lf 3309923)) (node (lf 53328528777233) (lf 129206375243915) (lf 1135039063399416012) (lf 128653061865496))) (node (node (node (lf 10403029131) (lf 123158187999296) (lf 10403029131) (lf 10403029131)) (lf 1071953480082866342) (lf 14832804051) (lf 1949918)) (node (node (lf 10403094675) (lf 133057014022256) (lf 10403094675) (lf 10403094675)) (lf 35737953542169) (lf 68725718605909) (lf 3277117)) (node (lf 102814874558611) (lf 1663171) (lf 15637995687) (lf 3482023)) (node (lf 1008911880453062808) (lf 630797) (lf 132507124990128) (lf 131951865233436))) (node (node (node (lf 112710479093899) (lf 15704342595) (lf 112710479093899) (lf 112710479093899)) (lf 16174686383) (lf 5839052823) (lf 3178765)) (node (lf 1677910023) (lf 103916399648923) (lf 123709890977949) (lf 3293511)) (node (lf 121506840682651) (lf 47834057990151) (lf 136355549880520) (lf 3506557)) (node (lf 12282290311) (lf 122609439662223) (lf 133605831098546) (lf 16912449571))))) (node (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (lf 3825606697) (lf 1071978770998018190) (lf 68727597867061)) (node (node (lf 13758603405) (lf 16241942642) (lf 13758603405) (lf 13758603405)) (lf 16174817457) (lf 53332287348809) (lf 3522841)) (node (lf 3691175943) (lf 103366643826842) (lf 139103053766813) (lf 3342667)) (node (lf 121506572181645) (lf 13893165191) (lf 1630362445917274154) (lf 95667175669776))) (node (node (node (lf 9597689991) (lf 12214517814) (lf 9597689991) (lf 9597689991)) (lf 15772115115) (lf 7583899665) (lf 1684412238985347126)) (node (node (lf 113811198697611) (lf 827478) (lf 113811198697611) (lf 113811198697611)) (lf 3825639475) (lf 136904298930329) (lf 3326245)) (node (lf 88520954929301) (lf 106115557187741) (lf 14967070927) (lf 3490139)) (node (lf 4362346525) (lf 58829979639883) (lf 13429788193594314358860) (lf 85772107743256))) (node (node (node (lf 109961364504713) (lf 12483076154) (lf 109961364504713) (lf 109961364504713)) (lf 1941645) (lf 1089990970752647314) (lf 1711436585663037500)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 3691307031) (lf 120410684874907) (lf 3359031)) (node (lf 1946378251) (lf 106115489988768) (lf 13060808269526108487714) (lf 3359083)) (node (lf 106113677893785) (lf 8634058124478226456770) (lf 1958123) (lf 95667980976156))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 14564368533) (lf 3260675)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 94300641436780481776877608) (lf 68725987057749) (lf 3473729)) (node (lf 120409073868947) (lf 696387) (lf 127558517047462) (lf 3342709)) (node (lf 417827) (lf 15906480331) (lf 7852679219) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 123156980039726) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 5302231057) (lf 139104664576213)) (node (node (lf 3154255887) (lf 16913031292) (lf 3154255887) (lf 3154255887)) (lf 1466419) (lf 66526426882073) (lf 3522845)) (node (lf 100615582834835) (lf 35738222026805) (lf 123709890863261) (lf 3490127)) (node (lf 8117414157133615939732) (lf 860233) (lf 129207851638955) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 128655075131446) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 50033618231379) (lf 8121131065)) (node (node (lf 927837190347636870) (lf 16643981398) (lf 927837190347636870) (lf 927837190347636870)) (lf 4094107701) (lf 50033349713947) (lf 3162411)) (node (lf 119307817394327) (lf 139100906021021) (lf 6510321697) (lf 3375457)) (node (lf 6509830169) (lf 99740291179273090748661770) (lf 139104127639757) (lf 105563317338136))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 11142049619144025096206) (lf 7852433491) (lf 139104664395965)) (node (node (lf 1812127763) (lf 16241279077) (lf 1812127763) (lf 1812127763)) (lf 12282380438) (lf 990912328639266970) (lf 3211577)) (node (lf 32437539397643) (lf 12953452704) (lf 860261) (lf 3539307)) (node (lf 123708011454621) (lf 8634058124478159274122) (lf 1958063) (lf 10469531676))) (node (node (node (lf 7453250302387237781643) (lf 704579) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446959) (lf 9003002018649834406036) (lf 3416479)) (node (lf 46731190542357) (lf 33539064487963) (lf 68725987057693) (lf 3178821)) (node (lf 981886983751221386) (lf 1745091) (lf 66528037642313) (lf 3342711)) (node (lf 1368103) (lf 15906480269) (lf 7718199347) (lf 13825064995)))) (node (node (node (node (lf 1597587) (lf 133052584837166) (lf 1597587) (lf 1597587)) (lf 58827831861259) (lf 7584096335) (lf 138554908754132)) (node (node (lf 3154239495) (lf 13825253454) (lf 3154239495) (lf 3154239495)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3473695)) (node (lf 100065759912070) (lf 68723570860085) (lf 9298167940976811344076) (lf 3359063)) (node (lf 1812127759) (lf 13490512009) (lf 1062978719843958954) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 1548459) (lf 50033618214931) (lf 136905574121688)) (node (node (lf 82208726765350394861289480) (lf 128657491050586) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7852236853) (lf 1558295504352788506) (lf 3359023)) (node (lf 720660063086346376) (lf 16980091037) (lf 123710025179297) (lf 3514795)) (node (lf 18143888220177) (lf 113813212455051) (lf 16980517101) (lf 10201251864))) (node (node (node (lf 5033385995) (lf 113262583201856) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 7852499029) (lf 139104060407996)) (node (node (lf 5570256915) (lf 133056611369066) (lf 5570256915) (lf 5570256915)) (lf 35737953558569) (lf 53332555817037) (lf 3473723)) (node (lf 3959644171) (lf 680003) (lf 15638225095) (lf 3375473)) (node (lf 123708011454609) (lf 7315497035) (lf 1657386792527921200) (lf 119857237147676))) (node (node (node (lf 86321394720907) (lf 15033172035) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 5839151175) (lf 3547567)) (node (lf 116558702747794) (lf 1414163272302936090) (lf 123709890978005) (lf 3293509)) (node (lf 85835946946058649289785356) (lf 116561924391106) (lf 16175145161) (lf 3375485)) (node (lf 100617059360903) (lf 1504245711217672206) (lf 134156727894226) (lf 16107044899)))) (node (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (lf 12550791339) (lf 6510190609) (lf 991287)) (node (node (lf 113809185431691) (lf 136353267253326) (lf 113809185431691) (lf 113809185431691)) (lf 133603213598867) (lf 123709622493337) (lf 3195173)) (node (lf 48930482233367) (lf 68723839311901) (lf 9298154428528259072156) (lf 3293529)) (node (lf 157231907782670) (lf 1044953874296258696) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 110511187370119) (lf 113262180548666) (lf 110511187370119) (lf 110511187370119)) (lf 1450125) (lf 133604958691475) (lf 16712007896)) (node (node (lf 792713258540826760) (lf 138553095848026) (lf 792713258540826760) (lf 792713258540826760)) (lf 3825655847) (lf 121510733373595) (lf 3522863)) (node (lf 972865490711134344) (lf 1441187618913452080) (lf 123709958095008) (lf 3342691)) (node (lf 53330676293661) (lf 129207314800843) (lf 16175194347) (lf 131951596797976))) (node (node (node (lf 11476770955) (lf 12885729344) (lf 11476770955) (lf 11476770955)) (lf 8781442908838841073806) (lf 16443416787) (lf 3162371)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 66524816023605) (lf 51133398294557) (lf 3309885)) (node (lf 120407060603027) (lf 1728707) (lf 16040878247) (lf 3506545)) (node (lf 1008911880453062800) (lf 7315628109) (lf 132507124957360) (lf 133051376877596))) (node (node (node (lf 13758472331) (lf 15705071722) (lf 13758472331) (lf 13758472331)) (lf 106114751783057) (lf 12617969311018801217558) (lf 3244301)) (node (lf 3691192343) (lf 103916399583387) (lf 139103053766869) (lf 3342663)) (node (lf 86322065875085) (lf 12027628456416746422278) (lf 1925227) (lf 3539325)) (node (lf 100067236438150) (lf 1071978770998051014) (lf 2007157) (lf 100067235512366))))) (node (node (node (node (node (lf 548871) (lf 113261375242286) (lf 548871) (lf 548871)) (lf 3288670217) (lf 8781650092016033906830) (lf 112434528969722038816768052)) (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 16174686353) (lf 66526963769431) (lf 3375389)) (node (lf 5838659591) (lf 103366643761306) (lf 139103322218709) (lf 3359055)) (node (lf 121508719730837) (lf 927851487757353094) (lf 1630361895557480490) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 119858981978166) (lf 10134560903) (lf 10134560903)) (lf 15771984011) (lf 7584096273) (lf 2039929)) (node (node (lf 113811198697607) (lf 15704342614) (lf 113811198697607) (lf 113811198697607)) (lf 4094074931) (lf 136903761928345) (lf 3162407)) (node (lf 84122774184073) (lf 139101174472891) (lf 123160269373646) (lf 3539291)) (node (lf 6509830173) (lf 50033081278475) (lf 139104396091627) (lf 95667712540696))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 1062952877965000844) (lf 1744981) (lf 1711436585662906428)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (lf 11437233557518980268054) (lf 999920078253867210) (lf 3424567)) (node (lf 3959660571) (lf 12953551024) (lf 16309379299) (lf 3391851)) (node (lf 123705863938201) (lf 8043708269824413548682) (lf 16040943823) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (lf 35737416622121) (lf 16443482325) (lf 3293443)) (node (lf 12013756563) (lf 94300641405253634983526424) (lf 53332555767837) (lf 3506497)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 130857454583974) (lf 3252619)) (node (lf 811043) (lf 13758980237) (lf 64329148555315) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 11677769774) (lf 1597575) (lf 1597575)) (lf 32438747488267) (lf 6510207049) (lf 139104933028053)) (node (node (lf 5301739535) (lf 13825130574) (lf 5301739535) (lf 5301739535)) (lf 32439284441139) (lf 66526963769429) (lf 3359007)) (node (lf 100615582834823) (lf 35738222026781) (lf 139103322218653) (lf 3539279)) (node (lf 8117414157133615939724) (lf 598025) (lf 1071986469458690250) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 47834460741651) (lf 8121032761)) (node (node (lf 1187857) (lf 16912449622) (lf 1187857) (lf 1187857)) (lf 3825639445) (lf 1558296054712647754) (lf 3244331)) (node (lf 119307280507017) (lf 12953559197) (lf 1585320401323098144) (lf 3408225)) (node (lf 4362346513) (lf 99740291233316286277107722) (lf 16980484331) (lf 10201096216))) (node (node (node (lf 2885804043) (lf 138550948364346) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 5704933397) (lf 139104597410012)) (node (node (lf 3422740499) (lf 16643981413) (lf 3422740499) (lf 3422740499)) (lf 12282282134) (lf 999919527894007962) (lf 3309881)) (node (lf 50031738724379) (lf 1597507) (lf 893029) (lf 3244397)) (node (lf 106113677861009) (lf 1679437) (lf 16040714415) (lf 13087506460))) (node (node (node (lf 1155085) (lf 1597526) (lf 1155085) (lf 1155085)) (lf 62125695688721) (lf 5973401683) (lf 3449251)) (node (lf 86321931657363) (lf 33539064422427) (lf 68725718556701) (lf 3195205)) (node (lf 1286173) (lf 1679561) (lf 66528037642281) (lf 3449251)) (node (lf 30239724216359) (lf 1062970472097464460) (lf 134706483716275) (lf 704547)))) (node (node (node (node (lf 106662426919046) (lf 136351119769646) (lf 106662426919046) (lf 106662426919046)) (lf 10994520702000933650442) (lf 6510206993) (lf 138555110105300)) (node (node (lf 5301723143) (lf 128656685744206) (lf 5301723143) (lf 5301723143)) (lf 102816619585683) (lf 66526963769369) (lf 3490079)) (node (lf 100065692762246) (lf 68723570860061) (lf 8265136760400524181660) (lf 3424599)) (node (lf 157232310468630) (lf 15638143177) (lf 1071985919098699946) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 105565599039546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400973) (lf 63228026183699) (lf 16712106216)) (node (node (lf 97317584773257) (lf 131956025983066) (lf 97317584773257) (lf 97317584773257)) (lf 1499191) (lf 122610379350227) (lf 3408175)) (node (lf 7969714099905612644488) (lf 1135012671898730652) (lf 123709890961569) (lf 3539297)) (node (lf 35736342732825) (lf 129207314784459) (lf 16175177933) (lf 119856968712216))) (node (node (node (lf 5033517067) (lf 12885606464) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 7852433429) (lf 1139544861982818492)) (node (node (lf 5570453523) (lf 136355146301546) (lf 5570453523) (lf 5570453523)) (lf 35737953558553) (lf 68725987057755) (lf 3506491)) (node (lf 6107127819) (lf 811075) (lf 15638225063) (lf 3408241)) (node (lf 864779649611399312) (lf 761933) (lf 132507124990184) (lf 123155772080156))) (node (node (node (lf 9731940491) (lf 15033983072) (lf 9731940491) (lf 9731940491)) (lf 12953460911) (lf 47834326425623) (lf 3383707)) (node (lf 1237015) (lf 1414162721943142426) (lf 123709890977997) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 16712016073) (lf 3391869)) (node (lf 12282355879) (lf 122609439695047) (lf 134156727894194) (lf 16241279011)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 11745452171) (lf 7583932433) (lf 942167)) (node (node (lf 96216999387271) (lf 138552290541646) (lf 96216999387271) (lf 96216999387271)) (lf 102266796662930) (lf 136903762026649) (lf 3227941)) (node (lf 48932092846103) (lf 11658900734477227950108) (lf 9298167940976408625308) (lf 3359067)) (node (lf 1318945) (lf 1663051) (lf 68727060930637) (lf 133050571571216))) (node (node (node (lf 110511187435657) (lf 12482953274) (lf 110511187435657) (lf 110511187435657)) (lf 1941681) (lf 133605361344659) (lf 2072701)) (node (node (lf 792721505079378060) (lf 15033213024) (lf 792721505079378060) (lf 792721505079378060)) (lf 3825655831) (lf 122610245066955) (lf 3162419)) (node (lf 972865490711117960) (lf 1441187618913452064) (lf 123709958062240) (lf 3178857)) (node (lf 53330676293657) (lf 120410416439435) (lf 1974511) (lf 133051108442136))) (node (node (node (lf 13624254603) (lf 128655746220096) (lf 13624254603) (lf 13624254603)) (lf 1071953480082866318) (lf 14295916693) (lf 3187075)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (lf 35737953443865) (lf 68725718605901) (lf 3350935)) (node (lf 102814874558603) (lf 1859779) (lf 15235342503) (lf 3539313)) (node (lf 1008911880453030032) (lf 6241755149) (lf 132506990739632) (lf 136349911810076))) (node (node (node (lf 10537279629) (lf 16107044931) (lf 10537279629) (lf 10537279629)) (lf 132504104607919) (lf 1777753) (lf 3490065)) (node (lf 5838675991) (lf 102816351084699) (lf 121510733455517) (lf 3162443)) (node (lf 121506572230805) (lf 13893181639) (lf 59930564976683) (lf 3383707)) (node (lf 3288670247) (lf 999912930287337614) (lf 68727597867123) (lf 102266258800686))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677646894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541129) (lf 6510207053) (lf 139104933028083)) (node (node (lf 1140973579) (lf 16644595832) (lf 1140973579) (lf 1140973579)) (lf 132504104607889) (lf 53332287348761) (lf 3391773)) (node (lf 5838921751) (lf 102816283967642) (lf 123709890928797) (lf 3408207)) (node (lf 6936696433977169445004) (lf 1646665) (lf 130307900334283) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 12396716463577138528272) (lf 8121131113)) (node (node (lf 783705509597364358) (lf 16107044950) (lf 783705509597364358) (lf 783705509597364358)) (lf 3557187605) (lf 1008925627771322520) (lf 3211559)) (node (lf 119307280507029) (lf 12685107357) (lf 1843297) (lf 3244381)) (node (lf 2214797329) (lf 58829174300683) (lf 132507057873101) (lf 100065759117336))) (node (node (node (lf 1006739467) (lf 131953878499386) (lf 1006739467) (lf 1006739467)) (lf 1433647) (lf 5973385299) (lf 1711436585126035516)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 100617327796375) (lf 999920078253867162) (lf 3522871)) (node (lf 6107144219) (lf 12953551008) (lf 133056612294850) (lf 3457387)) (node (lf 106113677893777) (lf 8634004080183119200394) (lf 16040943791) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 62125695688745) (lf 14832803989) (lf 3326211)) (node (lf 14161240211) (lf 1531963) (lf 68725987057741) (lf 3522881)) (node (lf 837755303000948874) (lf 1646787) (lf 130857051930790) (lf 3277175)) (node (lf 434217) (lf 15906611405) (lf 64329148424243) (lf 12885426211)))) (node (node (node (node (lf 1204363) (lf 128654538260526) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 7583948873) (lf 138555110105330)) (node (node (lf 43433863553039) (lf 119860592590926) (lf 43433863553039) (lf 43433863553039)) (lf 32439284424723) (lf 53332287332377) (lf 3408159)) (node (lf 83573018345606) (lf 68723839311931) (lf 139103053717661) (lf 3211601)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 1071986469458690218) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 133053121708086) (lf 11208417415) (lf 11208417415)) (lf 1053944579064422538) (lf 63228026200147) (lf 8120901689)) (node (node (lf 2214731791) (lf 123159932829786) (lf 2214731791) (lf 2214731791)) (lf 7852204085) (lf 1558296054712647706) (lf 3309867)) (node (lf 119307817394325) (lf 16980123837) (lf 123710025212121) (lf 3473761)) (node (lf 6509830161) (lf 120410416455883) (lf 15906726093) (lf 13087473688))) (node (node (node (lf 5033287691) (lf 12885450816) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417102) (lf 7852466261) (lf 139104597409980)) (node (node (lf 5570224147) (lf 16912449637) (lf 5570224147) (lf 5570224147)) (lf 100617260679318) (lf 1810525) (lf 3359035)) (node (lf 3959644179) (lf 581699) (lf 958565) (lf 3309933)) (node (lf 123705863905425) (lf 630859) (lf 1974385) (lf 113260167282716))) (node (node (node (lf 42333143965709) (lf 14630469699) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 5973401671) (lf 3482023)) (node (lf 117108525703317) (lf 1414163272303001642) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 33537051025421) (lf 1745097) (lf 13282196222757233557544) (lf 3187075)) (node (lf 30239724199943) (lf 1695823) (lf 134706483585203) (lf 14630469667)))) (node (node (node (node (lf 1105927) (lf 138550143057966) (lf 1105927) (lf 1105927)) (lf 10994736874783047434250) (lf 7583948817) (lf 991347)) (node (node (lf 5301985295) (lf 131955220676686) (lf 5301985295) (lf 5301985295)) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3522847)) (node (lf 1253401) (lf 35738221977629) (lf 9298167940976811344028) (lf 3539287)) (node (lf 157232310468622) (lf 14564270217) (lf 1941613) (lf 9664503824))) (node (node (node (lf 9740205152083657170950) (lf 12482797626) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1941675) (lf 102158438002440724053245970) (lf 16712106200)) (node (node (lf 6493974569610265067656) (lf 133055537627226) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825655859) (lf 122610379350171) (lf 3457327)) (node (lf 972865490711134356) (lf 1581121) (lf 123709958095064) (lf 3162467)) (node (lf 35736342732817) (lf 120410282221707) (lf 16980484301) (lf 123155503644696))) (node (node (node (lf 9597722763) (lf 119859653066816) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 14564368595) (lf 1958111)) (node (node (lf 10134659219) (lf 138554169589866) (lf 10134659219) (lf 10134659219)) (lf 66524816023607) (lf 53332555816989) (lf 3522875)) (node (lf 6107389979) (lf 1630403) (lf 16040927399) (lf 3457393)) (node (lf 1008894837687255184) (lf 893005) (lf 1085498367919587504) (lf 128653330300956))) (node (node (node (lf 10537246859) (lf 1597541) (lf 10537246859) (lf 10537246859)) (lf 11879702673) (lf 5839151127) (lf 3211529)) (node (lf 1677910035) (lf 103916399648939) (lf 139103322218715) (lf 3211591)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 136905372803273) (lf 3416479)) (node (lf 11745419399) (lf 122609439694991) (lf 134156727763122) (lf 16643981347)))) (node (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (lf 15772016811) (lf 7584096329) (lf 942135)) (node (node (lf 113809185431687) (lf 14630469718) (lf 113809185431687) (lf 113809185431687)) (lf 133053122240658) (lf 136904298930377) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 11658900736126696718364) (lf 15101321435) (lf 3391835)) (node (lf 2214830105) (lf 50033081294923) (lf 13429734148749317144652) (lf 136349106503696))) (node (node (node (lf 109960827576454) (lf 119859250413626) (lf 109960827576454) (lf 109960827576454)) (lf 1548429) (lf 981901281160872082) (lf 68726792364093)) (node (node (lf 792721505079378056) (lf 128657893703776) (lf 792721505079378056) (lf 792721505079378056)) (lf 3691405351) (lf 122610245066907) (lf 3309875)) (node (lf 1269787) (lf 1441187618913386528) (lf 123709823844512) (lf 3211625)) (node (lf 53330676293649) (lf 129206509461643) (lf 16175194319) (lf 136349643374616))) (node (node (node (lf 10403045515) (lf 131954281152576) (lf 10403045515) (lf 10403045515)) (lf 1071953480082833550) (lf 14832836821) (lf 3195139)) (node (node (lf 10403111059) (lf 136355683172466) (lf 10403111059) (lf 10403111059)) (lf 66524816023593) (lf 51133398229021) (lf 3375425)) (node (lf 120407060603019) (lf 598083) (lf 130857454813382) (lf 3277173)) (node (lf 319523) (lf 7315496973) (lf 1990771) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 53332287348821) (lf 3211543)) (node (lf 3691175955) (lf 846779546229620890) (lf 139103053766861) (lf 3244363)) (node (lf 121506572230797) (lf 113812943986823) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 3825541159) (lf 1071970524325265550) (lf 68727329415253) (lf 105564793733166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23963ca826d1015 0x1ffa473c54d0b41 0x1e22474c26d04e6 0x23a6474878304d6) (w 0x2314475c4131135 0x1a32477c8db11db 0x23ce36f88f18efa 0x18420048f5832a)) (q (w 0x23e63be86de91ef 0x65447dc8f3067d 0x23fe0ab819491fb 0x240645c884b0362) (w 0x1b92373c6730dcd 0x240e34a83410ce2 0x2102482c13f0605 0x15142af490782ae))) (q (q (w 0x242e3be86b29213 0x664486c8f10e55 0x24460428400921f 0x1a82489c77d0d9d) (w 0x24560f486f30e52 0x23e4359491786ca 0x246e1dd84c49233 0xdca48ec77d0ea5)) (q (w 0x17c200491f87da 0x248e1de84c91243 0x1d3234bc6730d2d 0xd942d086ef0eca) (w 0x19f6399867c8b43 0xc12492c22904c1 0x93c09f89278416 0x19d434686b3032e)))) (q (q (q (w 0x24ae212879e9253 0x24b608681f30599 0x1a4a497c26b0681 0x1f62498c6b70eb2) (w 0x42c1654933861a 0x24de07a82ca926b 0x65a49cc4250f11 0x24f60d8893b82ae)) (q (w 0x24fe40a8619100d 0x250630c86211061 0x2504455861b1045 0x2516107824e9287) (w 0x251e0d881ad0f29 0x1af24a4c29b0029 0xa4c34c86bd8ede 0xc3c19d494b83d2))) (q (q (w 0x180c1898642929b 0x99c2b685d2929f 0x254e498819692a3 0xcf40cb83091209) (w 0x19d433786df0d26 0x662359c6b30d6e 0x193a4aac1ab01f6 0x1b7a4abc233046e)) (q (w 0xcf417789599226 0x21624adc1b1061e 0x17524aec1c3038a 0x147c29d495f8b4a) (w 0x1c9c3b286ee92c3 0x1582277c4ef06ca 0x181c2fb496383ea 0xcfc479819892cb))))) (q (q (q (q (w 0x2194191884c92cf 0x25ae250853c92d3 0x25a4198832b1069 0x1dd43bb872c92d3) (w 0x25be2bb863292db 0x1dca4b8c86d0029 0x1ccc39849738cea 0x1c224bac6e50e63)) (q (w 0x1ccc38547098eb2 0x19b633686c48e17 0x1b82362c9730d19 0x524b9c7750eee) (w 0x1c724bbc15b02be 0x25ee39589798efa 0x1b424bec6710da9 0x2606347897f8eee))) (q (q (w 0x20fa4bec97d0e45 0x524c1c83912ee 0x5640ae898590e2 0x1dca4c1c98302c2) (w 0x222c00a498792f2 0x262e42880149313 0x524c6c8750029 0x8e41a5498f9072)) (q (w 0x142429d4991868e 0x14f4250849b06e6 0x14141b949938a42 0x7d412c49958a12) (w 0x26664c9888c932f 0x94435bc66f0d6d 0x4c0b3499b8dc6 0xd6c26241678022)))) (q (q (q (w 0x1df4361499d86b2 0x267e14582f08d87 0x1c4a38ac76d0e29 0x186447147138efa) (w 0x247434649a1915a 0x268e06f81148d1b 0x21544d2c6211035 0x26a640f8014934f)) (q (w 0xd2235dc6730d75 0xb5c45549ab84ea 0x20ca4d6c8551046 0x7d416749af8c42) (w 0x26ce27f83729363 0x209c41184851061 0x1dd63bb8774936b 0x1a6a338c6710d29))) (q (q (w 0x1a560f486cb0ee2 0x26de45086191189 0x212a4dcc6eb06c9 0x250a4ddc83d0c32) (w 0x19a435149bd8946 0xab448a466983d2 0x17c13046a386ca 0x26fe3038636922b)) (q (w 0x8c418049c18946 0xc024e1c321068a 0xcfa4e2c30300ca 0x8a42c849c792ea) (w 0x209c30d88c49393 0x273630e88609397 0x187446149cf90aa 0x19624e9c8a113a3)))))) (q (q (q (q (q (w 0x181c2fa49d58b9a 0x27662a2858e93af 0x19624edc99b067d 0x1df438249dd8a42) (w 0x277e3bb871e8e0b 0x14da4f0c5450bf1 0x278e31d8577132a 0x18ca4f2c57111b9)) (q (w 0x1c2434949e78c0e 0x27ae2b888a693d3 0xd224f6c5b10bb1 0x7444c849ef8506) (w 0x119c0c280f293e3 0xfec03180a6830b 0xf841b940a78806 0x27ce29d83fb06b2))) (q (q (w 0x13120c2c0d70309 0x172c2b249f5877a 0x7d413049f783ea 0x1734200806913f3) (w 0xc343ef49fb8146 0xc3442449fd861e 0xc6c40b49ff8fb6 0xd742b34a018f86)) (q (w 0x240c0cc4a0386ae 0x1a5634a82e49207 0x24541824a05919a 0x5248ac657044e) (w 0x5f40794a079006 0x52504c0d908ce 0x14040c44a0b90d2 0x1f540a388ae941b)))) (q (q (q (w 0x28c113825c941f 0x94449881989423 0x42c14a82ca9427 0x285e1ca85da942b) (w 0x205250cc66f0ead 0x22ba50dc807090a 0x28763ea88c709c2 0x287e11982410b21)) (q (w 0x100a510c77d0e85 0x83c1794a238706 0x9a41a04a25862a 0x174c48e8742944f) (w 0x23e43a1491d8b02 0x25cc19e4a29867a 0x28b651087729457 0x2362517c425114d))) (q (q (w 0xc42014a318bb2 0x28d64ac82f09467 0x1dbc32d4a37867a 0x7a400386991473) (w 0x176251ec2111477 0x118c0794a3f84c6 0x290e1cb803e9483 0x29161278919067d)) (q (w 0x196e32e865b000d 0x197633a87430b01 0x190a33ac7750ea9 0x1ddc35a47438bf6) (w 0xbca524c6d1148f 0x83c40a495992b2 0x19cc36b4a4b9096 0x1b5e48987728ce7))))) (q (q (q (q (w 0x293603280670b29 0xd02527c5970b1d 0x109444b4a5185ae 0x19be33786e294a7) (w 0x1d5a52ac4650a29 0x10943dd466f8cde 0x295e51787908eaf 0x26ca52cc4250f21)) (q (w 0x118430849b389f6 0x29763ac874694b7 0x8e412e4a5f8da6 0x83c2c14a618466) (w 0x160c52f82f294c7 0x299e3bb874494cb 0xbca534c45b0881 0x19ae33583090da2))) (q (q (w 0x1752535c5970ca5 0x291c3a24a6d8ae6 0x291e13185da8e8b 0x1332537c4650ca5) (w 0x1c42538c35906b6 0x1bf2388c6eb0ede 0xea437586fd8ede 0x9a43cd4a7386ca)) (q (w 0x91c1358a759022 0x29d64748a7494ef 0x217a53cc5990c8d 0x17342004a7b882e) (w 0x29fe27a837294fb 0xdca540c3150f91 0x105c3c44a8388be 0x16fc32c4a8590be)))) (q (q (q (w 0x2a2624f8372950f 0xdca545c20f1069 0x13cc53f4a8d88b2 0x2a462b4863a951f) (w 0xd940038a390dd5 0xa341478a3a9473 0x2a5614b83069527 0x229254bc3210609)) (q (w 0x11843264a998b86 0x227c0a687d09537 0x2a7e1c78384953b 0x14624e3c9c70a59) (w 0xb3a28bc51706e2 0xa5c1654519852e 0x2a8e23285f29543 0x1942552c439098e))) (q (q (w 0x22c3c24aa789ee 0x170c4ec4aa98ff6 0x2aae486852c93b3 0xf842634aad832a) (w 0x3f40ca4aaf899a 0x2ace14b85f89563 0x65a55ac7770d1d 0x6b41788ab79302)) (q (w 0x74c29d4ab9861e 0xe7c1d28a389577 0x2af64c082f2874b 0xf1a55fc1451562) (w 0x2b0626384c500ce 0x15fa561c31b0679 0x15c42ed4ac58b32 0x14b2564c657158f))))))) (q (q (q (q (q (q (w 0x70c1a34acb88e2 0x1c7e55a871e959b 0x2ad60ab84b111fe 0x10ce219842b1471) (w 0x2b3e250849b06e5 0x12c2544c4991511 0x1752568c3a3028e 0x1c82569c5db047a)) (q (w 0x523a3c7470eb2 0xdca10ec1f7043a 0x1d6650b85d70b6a 0x1e8a56ac1450329) (w 0x10256bc77f0342 0x2b6606080bd0046 0x248256dc4d50961 0x25ec296492180ce))) (q (q (w 0x1b743814add895e 0x2b7e00383ab0cce 0x1852570c2970be9 0x17cc31d8ae38b5a) (w 0x2a7c1b78391087e 0x151432b858f070a 0x2b9e2d4857895cb 0x18dc5734ae98c12)) (q (w 0xdcc57485f308ae 0x2bae209880a95cf 0x17ca576c803087d 0xdbc2ba8aed15c6) (w 0x195c401855f15ce 0xf041dc8ae50a8a 0x200c2ca858f077e 0x2b8e00785450cae)))) (q (q (q (w 0x2b8a572c3090609 0x1cc05c4ae3844a 0x2bb6198834695cf 0x16521ffc65707fd) (w 0x151432b8aef846e 0xa6430d87fa95e3 0x17e43048815002a 0x2bc440185870be6)) (q (w 0xcac3e1458795c6 0x2bc61918acc95c7 0x101c37ac6f506c9 0x2bd61988acc95e7) (w 0x157c57bc0330ac1 0x161c2a285f315d2 0x171432c45878cae 0x2be64b9864695d3))) (q (q (w 0x65257dc1cf0a79 0x1b9c5614afd921a 0x1ba43634aff8e6a 0x100401683fa8d8f) (w 0x2c0e18a82f09603 0x1ff2582c1d1068d 0x2c1e18483150602 0x1962584c19d0a75)) (q (w 0x18ea2c3c5c30b0e 0x16bc1b94b0b88fa 0x161e4018587161b 0x1e92587c1070329) (w 0x1dbc3754b11839e 0xb2a375c3650e6e 0x170c32c4b1381c6 0x18dc22d8b0c962b))))) (q (q (q (q (w 0x200c2c38b0d08ae 0x1bbe37783648b0f 0x1d44378841906c9 0x190415986050ebe) (w 0x15840198384961b 0xe0c2b34b178abe 0x161e2c3893e9633 0x193258dc5710c65)) (q (w 0x23dc2c84b1d8c0e 0x82c1ce8590963f 0x2c8e0ab82f49643 0x2c961da84f50989) (w 0x1e0a593c5fb0c89 0x105c29d8b298392 0x2cb60ab84b09657 0x2ca620b8b290a7d))) (q (q (w 0x1bcc1b24b2f8f86 0x2cc630a85f28de7 0x1ff2599c5bb0cb1 0x2b8e0ab814715c6) (w 0x18da388c71106c9 0x1ccc3914b35893a 0x2cde0b284cc8e47 0x1c7619e88f90e39)) (q (w 0x1932235c0ef08d5 0x2bfc29644fb89f6 0x163403483c491f3 0xefc58f4aff8b1e) (w 0x2ce6282864c963f 0x14f259dc13f095d 0x193259ec53b08be 0x147c29b4b3f932a)))) (q (q (q (w 0x2d060348803078a 0x2d045a1c5210a6d 0x17cc1b8846108ca 0x15c45888a749683) (w 0x1b7c347833f1562 0x1b3c368877d0eee 0x1ffc0ab830f05ea 0x88c0ce83450ffa)) (q (w 0x2c5c318853f0462 0x194c40b8b31100e 0xed41f083b11012 0x82c4018b4106e6) (w 0x163411985f30516 0x27642a285f90b86 0x182449f46cf8b0e 0x1912368c5450be6))) (q (q (w 0xc3c177877d8dae 0x88c1a287fd0ffe 0xa2c2fd820b0462 0x17cc329881709aa) (w 0x202c4ec85f90466 0xed440483e10d9e 0x163440186d106e6 0x1b3e2e185870a8a)) (q (w 0x1e0a368c5710ba9 0x65a588c7ff03a6 0xbc1644b41811a 0x36c0794b458596) (w 0x10fe1ad843e968f 0xf121c2c3570709 0xd6c22043c586b2 0x110e1ad84428883)))))) (q (q (q (q (q (w 0xf1a1e4c3590791 0xd641e143c786b2 0xf2e1ac83ca8787 0x29a253ac33714e9) (w 0xd5c54f4a6986b6 0x85e0f08216953f 0xeaa1d6c3510759 0xd441d443ab86a2)) (q (w 0x8660f082188753 0x18122b7c54b0add 0x78c14946058a9e 0x168e2a685a28527) (w 0x10da2cfc54d0b3d 0x78410a443786a6 0x7c60ef81f0842b 0x150a1bdc34f06f5))) (q (q (w 0x173450841e583ca 0x27d629189f48a87 0x14f248dc5231235 0x78c4a54a118a42) (w 0x28163fb8a049297 0x28f256fc35115bd 0xd441d24a3d83c2 0x10ce1a98432874b)) (q (w 0x1a4f9c36d13e5 0x199c00346658cca 0x197e32f80068ccf 0x1a330c661000d) (w 0x1a640f440078cc6 0x1a6634d81e88cc7 0x7a234dc69d03d1 0x1a840f4469d8d3e)))) (q (q (q (w 0x1a7e376836483d3 0x188a1b2c6f106c9 0x1da431146a18ece 0x188e3b586228ddb) (w 0x1a02343c7770d0d 0x1ccc34446818eda 0x1a0e37486828d13 0x1cda345c6e90d15)) (q (w 0x1dbc35246e98ede 0x1aae3b786aa8d4b 0x1a6232fc7710cbd 0x1dc434f46998ee2) (w 0x19863b286608d3f 0x1bba34dc7650d35 0x1d4400346ef8eca 0x1a763a8869c800f))) (q (q (w 0x1be21b2c75106c9 0x1ca438046f18e52 0x1c06394871a8df3 0x1bca332c7290cc9) (w 0x1b7435846f38e52 0x1b0636e86c08d63 0x792333c6dd0ccd 0x520f2c54906aa)) (q (w 0x1fa400a46dd86ba 0x1ca61a680148e37 0x52399c8770029 0x21fc00a47379106) (w 0x1d963e680148ea3 0x523b3c8870029 0x1e3400a476990f6 0x1db60cf8abe8ed7))))) (q (q (q (q (w 0x7ea3b7c0e9087d 0x3a41c285670596 0xdc421f800b01c6 0x2c54290851f078a) (w 0x27642e1858d00d2 0x1dc62c386cf0a8a 0x2c0a3bbc97f05e1 0x142c29d4abf829a)) (q (w 0x2d26267853a9607 0xc0a5a5c30d0679 0x2d3e1838b4d8466 0x1c7c5584b5181ce) (w 0x2d4e3d2814715a2 0x1afa5aac71f032d 0xb325abc2930cca 0xedc2644b5983d6))) (q (q (w 0x1e0c046880496b7 0x1f0c26481c9075e 0x2ac40cc8ad5027e 0x2d760ce84f501fa) (w 0x2c3a3bbc7770d1d 0x11645514b0f828e 0x17d422d85f89547 0x142c56887c296bf)) (q (w 0x20242908805099e 0x27a40cb4b618a3e 0x154432c4b6387e6 0x19625b2c93f0c66) (w 0x2da64088b678b7a 0x100c1fd80630791 0x2db62e4865896d7 0x2d945514b6f900a)))) (q (q (q (w 0x24fa5b2c45f08ca 0x200c29b8b719512 0x2d96401837316ca 0x19425b9c71f0965) (w 0x2ce659c8b758482 0x199a516ca2d1589 0x2dde0cc81050202 0x12c25bcc39d0801)) (q (w 0x13840a68647130e 0x182458d4b7b862a 0x15ac48b4b7d927e 0x1d1c562456b8ada) (w 0x2a8c3e1854115a2 0x15b61d184cf0a0e 0x6740e784e116a5 0x2ca429f87830f86))) (q (q (w 0xdcc408856d082e 0x148440288071006 0x203c5b2851f1012 0x1384568456d8ee2) (w 0xdcc5be856c9653 0x182c59c456d9006 0xdcc2b68817132a 0x15b64018b711006)) (q (w 0x191c046831b1621 0x25e434b8773032e 0x16640a38ad10e4a 0x1f0c267853d033a) (w 0x2c4629b8b690a16 0x15b25a9c5410afd 0x2c463b8880f1622 0x2dba5b2caf9067d)))))))) (q (q (q (q (q (q (q (w 0xa5c5834b119622 0x1884323820b0ff6 0x29743b987fd0b06 0x2c1e390897916f6) (w 0x133c2858b610f86 0x148440283a3100e 0x13845838ad096c3 0x2d845978b078746)) (q (w 0x2014403856d0b32 0x1dc44078b110a42 0x17542b8893e9623 0x2cbe4038b070b2e) (w 0x24fc5b0c5710c75 0x2b12588cb111022 0x142c5954b718a82 0x16644038b070f86))) (q (q (w 0x14ea595c80f1022 0x15b25bec50b0392 0x190a595c7711656 0x2cac5b746758cea) (w 0x1d1e3a384b29657 0x2dfe184813f0319 0x2cac58885331321 0x2e0e131833e9703)) (q (w 0x1e0c184807f017a 0x4fc042808d0606 0x1b9c34b8ab10332 0x17d25c2c1a901fa) (w 0x2b142a08b170c62 0x200c14b8b850e96 0x252a5c2c805100e 0x3541548b878406)))) (q (q (q (w 0x12cc321833f067a 0x277c3ba86df05e2 0x23fc34788f112fe 0x2e143fe8157061e) (w 0x1ffc0d486210ff6 0x128c3d280fd1702 0xe8c58387c3127e 0x14842998807100a)) (q (w 0x20442cc8b2b0cae 0x203c2b685df101a 0xbca06acb110ee2 0x2d9c06a4ab7956e) (w 0x2cae21485f6960f 0x1a5c0cc4b818516 0x69c046874b170b 0x15043c180fd0afe))) (q (q (w 0x2c5c14387a50b2e 0x15c456484a30baa 0xe8c4038803127e 0x2c1c5888521100a) (w 0x1dc440780d50b7a 0xcfc5bf8ab09713 0x15fc3a586e70d2e 0x165c1f585410352)) (q (w 0x175458b82630f4a 0x24fc2b88ac90946 0x2cbc3e18b890ffe 0x14bc40388050746) (w 0x16f458385210a66 0x15b44018b1101aa 0x2c7206ac771101e 0x142449f8b078b6e))))) (q (q (q (q (w 0x3562b680d5102e 0x2db4402841716d1 0x65a588cabb0f06 0x2da64788b2f810a) (w 0x18da5bfc1471561 0x155416445338a66 0x2e2e2b88ad29713 0x2d925c6c28b0595)) (q (w 0x17542ed859704c6 0x7e45034b658ae2 0x2e3e14b81650592 0x1ff25c8c3250ca5) (w 0xcf43e1830f02c2 0x147c5884b939586 0x114c48b4b1189ea 0xddc18786470c86))) (q (q (w 0x17245c788050ffa 0x19643f08801101a 0x11ec5c982d905ba 0x23c43ba87150dbe) (w 0x3f4558868f0d22 0x1324214843d027e 0x17ec2f947e1898a 0x28042a08643171f)) (q (w 0x299c3ba81c9158a 0x2ac420b868f0f06 0x67428f8aaf027e 0x2a52500c8170b32) (w 0x26e25a6c297169a 0x191c32186e908a6 0x11ec0f28377061e 0x299c3ba8715158a)))) (q (q (q (w 0x20345ae868f0d22 0x166428f83cd1002 0x2d343fe437781fa 0x280421484c306ee) (w 0x1f841ce83af100a 0x20442cc86210ff6 0x205c1e6880f0bbe 0x14dc23e853b033a)) (q (w 0x1e945b3851f09ea 0x2c443ff85370946 0x201c58384f50a3e 0x35440484f5127e) (w 0x201a06ac56d0ee2 0x12ba1bbc8130c3a 0x1c241f944f58e3e 0x2afc2f384ae8adb))) (q (q (w 0x16a42ec45e78c8a 0x1f8601580148ee3 0x1d3a500c28b126d 0x13222cfc59f0de6) (w 0x2c045034b078776 0xd22261c4c31242 0x2ba2588c2830642 0x183431b4b5d8a42)) (q (w 0x2e565ba864c9727 0x4fc2644b978c1a 0x5342f34b99873a 0x138425745e789c2) (w 0x3640784b9b828e 0x271a5cec191031a 0x1c4421b4b9f8376 0x143c2888372886f)))))) (q (q (q (q (q (w 0x12b25d0c6530e23 0x170c214858d073a 0x2a6a5d1c6cf0a8a 0x10d451c4a9b88be) (w 0x6f419e4ba5885e 0x2ea62cc8640974f 0x12ba5d5c5730abd 0xcc43ff4bad8852)) (q (w 0x2ec61c885d4975f 0x2cc2484c5c31211 0x249c3fe4bb38a8a 0x2ed62a2858c924f) (w 0xf8c1e34bb78b86 0x169c1da858c9773 0x2ef6143834a9777 0x257a5dfc3e50171))) (q (q (w 0xf442bf495f8b76 0x19a43a04bc187b6 0xcf44ba852c9787 0x5941e084ca92eb) (w 0x15145778bb4978b 0x159a5e4c5c3178f 0x17ec2fa4bcb8702 0x281c0fc8bca979b)) (q (w 0x170c2a282991797 0x159c1c88560979f 0x2f4e192830497a3 0x2bfa5cfc30d173d) (w 0x2bfe2a28bb507c2 0xc125dac39512bd 0x39c2204bd582ba 0x3a45a84bd78992)))) (q (q (q (w 0x2f66111859496a3 0xd1c09d81850279 0x2f6e1118304830b 0x15cc5694bdd8642) (w 0xa5c1644bdf8b7a 0x2f362a08bcc97c3 0x4ec09e80d701e5 0x13d627a819481af)) (q (w 0xdca5f1c6690ec5 0x16325f2c50109fa 0x16943684aef95de 0x25b43234be78b86) (w 0x2fa601981fa92db 0x157a5f5c5b10c99 0x2e2a5f4c56117d2 0x11f431b4bed8b7a))) (q (q (w 0x2fc62d385d497df 0xdca5f9c5a70b19 0x15d42af4bf58aee 0x157c1c78b1697ef) (w 0x129424e837297f3 0x2ff61968acc97f7 0x13125ffc5770c75 0xc3c19e4bd797ae)) (q (w 0x300e0ad84c69803 0x1aa2602c30f067d 0xca43294c078cca 0x39414f4c098b5a) (w 0x30361808c0b860a 0x194a2e8c5d10c8d 0x30462d68c0f8666 0x176a609c4cf0a6d))))) (q (q (q (q (w 0x15541664c158b7a 0x306618789c6982f 0x191254fc031153d 0x88c1804a2b9456) (w 0x8942ca4c1b852e 0x307e21e85f8983b 0x2422610c9b31639 0x18ca611c38f072a)) (q (w 0xc3c38e4c258aea 0x16d414285dc8e3b 0x30a61878b64984f 0x135c32883330f85) (w 0xa5c4824c2b899e 0x30b607d8194920b 0x2042375c6eb03c9 0x2bae49f8aeb17da))) (q (q (w 0x193a617c2970605 0x1dbc2fa4c318b66 0x15d406a476f8be6 0x30ce49f837715d6) (w 0x18ea61ac3210689 0x2bac06a849f1866 0x309206ac93f06ee 0xc542f34aeb8c0e)) (q (w 0x2dbe06a8b6e8bcf 0x2fea619c05514e5 0xec41b94c378b62 0x30ee0fe89169873) (w 0x30f64dc86fd0755 0x2dda5cbcb9706e5 0x132261fc1970286 0x55c0cd4c4197ca)))) (q (q (q (w 0x31161be83fa9887 0x2fce2e283b117e5 0x246c26480e70985 0x19a2261c3bb0b8a) (w 0x41c0cc427184e2 0x2ebe5d787c29237 0x252a2c3c5871745 0x2f3c2fc4ba38546)) (q (w 0x202425684290d9e 0x2f241ce83bb077e 0x2f3e31087fb0a8a 0x281c367843b06e5) (w 0x311e401838306fa 0xd142b482630ba5 0x71c1a34c498c6a 0x1bcc3b086049897))) (q (q (w 0x166458686468ec3 0x20044068bcf101e 0x20442ef80d5100a 0x1dd43958979102e) (w 0x7e43fd4b0d8e5a 0xdcc21d8a070c42 0x24242b385750d9e 0x2f241d883bf188e)) (q (w 0x1b3e2e488030a8a 0x1d825e7cbe30c09 0x1002159c2b3089e 0x18242f94be3877e) (w 0x191c1598640988f 0x31365b287fe8567 0xdca627c6310edd 0x2a6e2d28bb51536))))))) (q (q (q (q (q (q (w 0x66a628c29b060d 0xf845464c538e3e 0x3543678804951b 0x249c2c046cf900e) (w 0x2b742a0813f02ae 0x2c34222844b0ede 0x190418485fb083e 0x1cb451087750c8e)) (q (w 0x2024403852d0e56 0x112e40b88110b32 0x6542c0804b0429 0x28840f2819911fe) (w 0x1dcc39c86af0d2e 0x106432086f30ef6 0x203423886370bf6 0x20442cc85df1002))) (q (q (w 0x11fc241847d102e 0x1894367880f0896 0x20142918809100e 0x161a10ac93f01aa) (w 0x1cac4bc8b611846 0x11f45b0444b8a5a 0x1612225c44b0b0f 0x2acc18385410416)) (q (w 0x1ff409f84ab052e 0x10a423b88ff032a 0x1cac51087350d2e 0x3132255c6210ff6) (w 0xa5c18183090646 0x4fc0ab87c30ffa 0x1fec2558add1736 0x14b439589790c42)))) (q (q (q (w 0x854225880f102e 0x201c291880906ee 0x2dbc32b80d5100a 0xddc10a85871016) (w 0x85649f880b16de 0x1ffc191c19d068d 0x2ff43e1444b8362 0x6c40d287a50ffe)) (q (w 0x85640582150356 0x17cc3b784571725 0xddc49f86070a8a 0x85406a88050a46) (w 0x30bc3fe46cf96de 0x1fec09f8ae302ae 0x14b4255862115ba 0x1e9614585f48957))) (q (q (w 0x12ac23e89bf1435 0x202440386cf101e 0xddc06a88050a46 0x12ae4058b6f042a) (w 0x6c40d28baf0895 0x85640582150956 0x130a225c3a90afd 0x20142918215099e)) (q (w 0x84c2c244ab81aa 0x135425588088987 0x12ae4058215102e 0xebc21e8bcb06e5) (w 0x13242638aa5077a 0x1b3e2e485231006 0x281c3fec1f91631 0x1724367815f02b6))))) (q (q (q (q (w 0xdfc0fc85648d9f 0x10f41b98a070aea 0x131c1de83af0872 0x172429188030992) (w 0x1a5c597840286ff 0x200e06a88050e96 0x200c562839d1601 0x57c0ad8a070706)) (q (w 0x1b3c2a0837f027e 0x24fc31087fb0b92 0x148c27587c3099e 0x85440b84d51012) (w 0xddc06a88051016 0x12ac4078811100e 0x1b3e21e8c028957 0x200e0fc83830ac9))) (q (q (w 0x1fec1bf815f140e 0x24fc31084ab0ae2 0x1f0c29186cf100e 0x205c26a880909d6) (w 0x172410a84cf1016 0xdfe1bb80d5100a 0x12ae2e4837d17ed 0x19623e1c52316d9)) (q (w 0x181c615480d8a46 0x8541bf8377127e 0x172440688091016 0x85429580d5100a) (w 0x252418142159016 0xdfe4be82f286ef 0x2012404c0fd0331 0x172410a80d513ba)))) (q (q (q (w 0xb2206ac0d5100a 0x127c4ca42158516 0x2ca2407c53d0a76 0xf9c2ea481196aa) (w 0x8f4327492786e6 0x281e1318344927f 0x184a4b6c96d0a59 0x2a9631a8a1b88c2)) (q (w 0x15e22e8c7750ba1 0x106437a4ae3872a 0x2c660a684ae961b 0x2cbe01780e30029) (w 0x20825b7c1f704bd 0xcac3e24b93882a 0x2ebe26a84d71066 0x30625e5c4250f09))) (q (q (w 0x104c4104bf789aa 0xf6422886a29807 0x1a8e0bb81750406 0x93a60cc4171059) (w 0x105c3c24c2b8416 0x3156212882c989b 0x315e4168413104d 0x20b247cc4eb11f1)) (q (w 0x13ac4e34c598826 0x10543c24c5b8636 0x317e20b882098bb 0x1652630cb930f09) (w 0xc543234c638a8a 0x319e105825c98cb 0x20b2601cc031059 0x54c3334bcb9796)))))) (q (q (q (q (q (w 0xabc3224c69829e 0x3012635c319067a 0x1992636c30f12b2 0xdca637c15102aa) (w 0x14dc638c50b0a0e 0x168e1eb85a298e7 0xcf25cfc4d7173d 0x7a263ac30b05b2)) (q (w 0xb7c3344c7784ca 0x31ee0b0830498f3 0x31f623084570be5 0x97a63fc32b0609) (w 0x151463e4c81813a 0x101605184049907 0x10fa642c5230801 0x14ec4134c8788ae))) (q (q (w 0x29fe22f8a7e9913 0x322e12f823104c1 0x14b25f8cbf11511 0x25ec2564c8d899e) (w 0xf8c1e2497b8a5a 0xc0a647c5950b1e 0x2df45674c918536 0x63406c81909927)) (q (w 0x325e11e8652992b 0xe541b94c998472 0x170c6418bf91937 0x252460f4c9d8a8a) (w 0xc0264fc81f1352 0x1762650c30501ca 0x31344164ca38472 0x329e0a38196994b)))) (q (q (q (w 0xbca654c37d06e5 0x1b5c53c4cab8612 0x131a36bc315144a 0x7ac1284cad9366) (w 0x1762658c6bb195f 0x256419f4cb384f2 0x32de0708014996b 0x1e5265cc29d0bf1)) (q (w 0x7d41664cbb882e 0x32fe0fd8566997b 0x330618681b7067d 0x160a511c5c91445) (w 0x32ac3294cc38e8a 0x33161f385149957 0x1b5a663c6510c9e 0x9b43c34cc989d6))) (q (q (w 0x2f8e2e28be29997 0x17ec33ac6750ba5 0x333631d86370ad2 0x30d248cc9190499) (w 0xe742c24ccf8506 0x198433d807099a3 0x192e32586128cf7 0x334e015802d0acd)) (q (w 0x100266ac3290605 0x11642644cd78b92 0x85259bcb370882 0x934177821583d6) (w 0x336e35d867319b3 0x32b61b984391959 0xbba66ec5710ac1 0x2b3a66fc28d0626))))) (q (q (q (q (w 0xf842004b039606 0x338e2db865299c3 0xa7264dcc9b0c69 0x193c1f0859305ee) (w 0x326a2c9c5ab0c9a 0x17cc074859306b6 0x18dc63e86070bea 0xf8c2ca45938c0e)) (q (w 0x105c3c34c9b8b1e 0x339e209885299cb 0x22c3c74ce990b2 0x32ec4484ceb812e) (w 0x33be209885e99db 0x1e22674cce910bd 0x2282678c859035e 0x315c4104cf38826))) (q (q (w 0x20ec0a287ce98af 0x211c0a287d899eb 0x33e631088a099ef 0x2f1a67dc4eb0a59) (w 0x2c542e1876f097a 0x163a67ecc7d0be6 0x227a67fc5bb0b52 0x22b2680c8250c42)) (q (w 0x33e44134d03935e 0x33f667e86369a0b 0x229c683c4131119 0x104c13588529a13) (w 0x9041824d0b8ba6 0x25c4294d0d8b1e 0x1e7413d88609a1f 0x344e2e5825c9a23)))) (q (q (q (w 0x97412c805f0fc1 0x345620a87868fc3 0x345e1828ca10fc1 0x11943084d198436) (w 0x105c4294d1b8c9e 0x109442c4d1d8f12 0x7cc08682ce9a3f 0x32ce2e08cb29a43)) (q (w 0x348e3c4841510b1 0xe12692c3830069 0x15142b34d2797a2 0x16b468d8c089a53) (w 0xca46064d1b8652 0x34b622c843e9a57 0x20ea537ca6f0c21 0x105c46d4d2f882a))) (q (q (w 0x16cc6594d319136 0x87c2d6858e9967 0x29bc3074d338b8e 0x294e20a8a528c1f) (w 0x29be3ec84250f01 0x34d626a84d70fbd 0x34de42384250f0d 0x34e644784131169)) (q (w 0x1f1a69dc5bf0bb5 0x79269ec84109ae 0x217a69fc6690e76 0x104c3cd4ce799ce) (w 0x133455783c69a83 0x35162e38c8e9a87 0x1e7a6a3c5c30ac9 0x352e44d8d49882a))))))))) (q (q (q (q (q (q (q (q (w 0x34d43e984eb1175 0x353e212879c9a9b 0x181c3274d5191b2 0x4ec52081329aa7) (w 0x3556212877e9483 0x1eda6abc5690ac1 0x8a46a24d59882a 0x24962e389249a8b)) (q (w 0x23026adc5fb1655 0x1e426aec8911976 0x35864468d5f882a 0x35065298d410f1d) (w 0xdbc28d4d639aba 0x353450e451b86da 0x355e2a08d56943b 0x2dba6b2c51f087d))) (q (q (w 0xbc12f4b6f99a6 0x32dc32b8d678052 0x33fa6b4c2cd0592 0x8f412c4cff843e) (w 0x14f26b5c657046e 0xcac63d4d6d83a6 0x35be192834498f7 0x29b26b8c5b30ba9)) (q (w 0x16f42eb4a6d8b7a 0x147c5604d738ae2 0x35de2de85d89aeb 0x35c62b885bd1ae1) (w 0x131a6bcc3a30961 0x79c1494d7b82c2 0x199435486bf03e2 0xbbc179801d01a2)))) (q (q (q (w 0x242c489824d049e 0x1aa6107833b0dbe 0x244c127804b05e5 0x1aa436f8d7d9216) (w 0x35f2354c20f0676 0x83c2c04d7d841e 0xe14005843e9aff 0xf1400483849b03)) (q (w 0x361613180ba9b07 0x361e01882cd0539 0xdca6c4c5750c75 0x19c0b54d8b8aea) (w 0xff61ff83fc9b1b 0xffe38883330ca9 0x1956425848b0f51 0x1eda6c7c2410bb1))) (q (q (w 0x23126c8c4850916 0x364e6c887bf090e 0x125645084950f65 0x235a6c9cd931156) (w 0x121c4464d958746 0xe6405d4d978f62 0x27e62e589f89b33 0x366e45f84870f71)) (q (w 0x36763de84871185 0xd126cfc4130f75 0x368e13a8da1865e 0xa826d2c06104b1) (w 0x369e16682c901c2 0x97a6d4c5c70cb1 0x2b3c29e4da59b4a 0x30b60cf8c2c9b57))))) (q (q (q (q (w 0x19623abc7570efd 0x140f84dad8b96 0x1cf439f86a50d3e 0x162a582010ade) (w 0x36aa39ec4f912c1 0x25c4104daf8a16 0x1bd404886669b63 0x151e1ae85469b67)) (q (w 0x192a597c35b165d 0x16ec5dd464b88ca 0x27262e389c89777 0x33c2368c5bd0da1) (w 0x364424a4cf1928e 0x2a361ad8a8c892b 0x2ba227dc60b09f5 0x67c5bf4d918a46))) (q (q (w 0x27ce1b889f296ff 0x10da560c99d1581 0x153c3b0443786a6 0x30f61a88c3c8ec3) (w 0x316a5f8c5bb17e1 0x170432c4c5b8376 0x2d962de8b649b6b 0x446088800b0225)) (q (w 0x16342c780690789 0x2c9628f8b248227 0x2bfa4f9c52113e5 0x18542fa4aff8b86) (w 0x2bdc1c24db796be 0x321257bc9090a8a 0x1cc42964db98776 0x227420a87a09b77)))) (q (q (q (w 0x1e0420a87ce9b7b 0x370611b82589b7f 0xb326e1c3a316f5 0x16642c04dc58052) (w 0x15845e885789b8f 0x372e20a889a9b93 0x4465689b316b5 0x32b611889d896b7)) (q (w 0x15ba075c0eb122d 0x11a40784bc39786 0x373e28686509b9b 0x159a6e8c1f50591) (w 0x18744504d279a4e 0x37561d184b29ba7 0x17626ebc3a30b09 0x147c6d64dd98b66))) (q (q (w 0x377606f81689bb7 0x13226efc3990081 0x37c1814de18a3e 0x37962dd85d89bc7) (w 0x30c26f3c5b30ca5 0xc026f4c5b30c1e 0x105c44c4deb846e 0x37be46c8ded8f3a)) (q (w 0x184a6f8c2751869 0xe742584df388b6 0xc1403381689beb 0x17344ee4df79942) (w 0xd741ac8bd89bf3 0x37ee2ae83fc97b3 0x199a358c6b10de9 0x18da6fec1430282)))))) (q (q (q (q (q (w 0x9726ffc775164e 0xc12700c5c104fe 0x170c2c84e03864e 0x381e14b83009c0b) (w 0xa5c5f0802f0595 0x27264e485469c13 0xc02705c60f0c9d 0x14340b44e0d8612)) (q (w 0x12ee25d8df69c1f 0x3712708c10d0271 0xe0c1fe4dc58056 0x3856251810e9c27) (w 0x298270bc2970c25 0x98270cc30700be 0x38641804e1b83e6 0x387611c8da49c33))) (q (q (w 0xbfc70fc0df0595 0x171c2ca42ff852a 0x388611e858e8b2b 0x356e2578d5b0c89) (w 0x18ea711c7230ee6 0x7441a54aa5954a 0x389e2e489dc9c4b 0xcea714c5230709)) (q (w 0x2d442fb4e2b9336 0x2dbe32b8b6e9c5b 0x75a717c21b1941 0x1f4a718c2cd021a) (w 0x65c49d8e33828a 0x38de2b886349c6b 0x330e1078cc31289 0xcbc71cc2830689)))) (q (q (q (w 0x38f630386349c77 0x38ca532c20f14c9 0xe8c55a4e3382ae 0x41c07d87b29c7f) (w 0x2064107882a9c83 0x39160a387c69c87 0x391e3d480fd1079 0x39043d380fd1045)) (q (w 0x69c0d587949c83 0x93c498893a9c93 0x231430b88c29c97 0x393e1ce85829c9b) (w 0x3946469861d1149 0x2232729c08b1c95 0x395e44c8e558c3a 0x1e7410781af1ca5))) (q (q (w 0x4c0b54e5991a6 0x25c1f94e5b8022 0x397e0a28c2c9cbb 0xcf2730c26b067d) (w 0x15ba731c2d50352 0x29b43884e658402 0x399e04b889094db 0x30f2734c0971425)) (q (w 0x1fc2894c3d87a2 0x240a0c5c18b030e 0x1d8a735c2690116 0xaa414986050d82) (w 0x1f4428186508d83 0x22a23b1c8ad113e 0x2fba736c61f0c42 0x19142968e6f8bf6))))) (q (q (q (q (w 0x29dc474885e9ce3 0x29de57c894c91d3 0x2b3a57cc5991afd 0x39ce3e8850b10da) (w 0x2cc273ac00f0539 0x39de1ae835b06d6 0xc8473cc2211c0d 0x39f614b85f69cf7)) (q (w 0x12c273fc2810691 0x17146dc437f86fe 0x3a0630c889e9b73 0xc344568dcf0fa1) (w 0x187c4114dcf861e 0x3a160fa8d6a9d07 0x1ba43a981e50cb9 0xb7c31686630ba6))) (q (q (w 0x8f405e465d8c2e 0x7ac6e44e878486 0x170c4ec820b049a 0x2f43c84e898a8a) (w 0x65a057c19d015e 0x3a360ab8e8b8116 0x2232729c20f1ca5 0x138c3794e8f8776)) (q (w 0x3a4e18c86689d23 0x3a5624684911619 0x1d8274bc04d0431 0x139c74cc4e3055e) (w 0x166453c8643067a 0x139c27186f49d37 0x1e962fd87a49d3b 0x3a5e1268e9704a1)))) (q (q (q (w 0x1902748c4e71d21 0x4341664e9f87ae 0x180c69f4ea183f2 0x1cea2fec6430bfa) (w 0x8245e1460384e2 0x7c269fc5d3083e 0x3a8e126824f003a 0x138c2f0841f0dd5)) (q (w 0x1dd453c864309ce 0x17862cc833f0dc2 0x31e2375c4131d1d 0x9ac19f892f0616) (w 0x138c2098a7298f3 0x3862539c4d509ce 0x1bac44f4e19844e 0x29e420f8a728dd7))) (q (q (w 0x29ce19f86e10eea 0x253c2e986010ad5 0x1dd450c8bc10c86 0x1b7c37086e31442) (w 0x1664187894d14ee 0x18060ac89708ad7 0x19d2057c085015d 0x2c1a316c62d0c56)) (q (w 0x2f441b9467582c2 0x198c3528ea2929f 0x2c1e07a819494ef 0x22a25e0c5451cd9) (w 0x3a3e45586170a8a 0x15aa752c09f1445 0x15ae18785990c5a 0x227a316c10d026d))))))) (q (q (q (q (q (q (w 0xf6c2d04ea78746 0x16862e886e087b7 0xcf22e8c2711619 0x13ac3e845a18b42) (w 0x3aa60ab889e961b 0x65a755c27f1abd 0x18bc6dd4ead812e 0x3abe3228a2b0ef2)) (q (w 0x3abc315862912e9 0xbcc5cc85848c53 0x196a4bac9131442 0x128c31b4b9982a6) (w 0x62473981369d5f 0x2292758c16d038a 0x27ac2ed4eb3843e 0x38dc4534eb5914e))) (q (q (w 0x1dcc20f8e9a9d6f 0x16043a58a210dce 0x6c475b8e9b8b32 0x3ad275cc20b10d6) (w 0x7144b04ebb8462 0x514267889f0fa2 0xbcc53c87b302ae 0x1b9c33987731cc6)) (q (w 0x16642c0874b1442 0x186c75c88a11d76 0x17d42e585411286 0x82c42a830f1046) (w 0x3ae62ef883d1d66 0x172c45382791d69 0x794301894c9d6b 0xbbc66f8581056e)))) (q (q (q (w 0x1dcc37386731442 0x3ad42cc86430ef6 0x228c75c85fb1286 0x215418788230fda) (w 0x177c41e8eb30416 0x1642301c8231cda 0x14fa66fc5a70762 0x308c6c44eb38946)) (q (w 0x2f0464d8b5f06e6 0x171c411886d1286 0x39b44114eb9914a 0x1b4275cceb91d77) (w 0x9cc3c84ebd8b2e 0x14846498a109d7f 0x3b065be8daa9927 0x139c27184d51865))) (q (q (w 0x29e45628e9b083e 0x21ac1f78b8b114e 0x30ce0d885df1146 0x15c42e58eab0bb5) (w 0x3b0e20988a69d37 0x1d0c2fa4e9b9d36 0x30cc45385410b32 0x1dd474d888d1716)) (q (w 0x186c36f86e11442 0x22840d8833d1286 0x23fa5c5c5cb1046 0x12bc16084cf1612) (w 0x23c4489897905e2 0x6745a44c3382ae 0x1b7c3b9833d14f2 0x176a5a4c30f1866))))) (q (q (q (q (w 0x172c2b88c3384f2 0x128c72081949d8b 0x133c6f08537027e 0x1dd45628a79073a) (w 0x1b7c37088f11442 0x39cc3d94ec7867a 0x6a40d1853b0a7a 0x2d2444f8ec7033a)) (q (w 0x2d264a1830f1046 0x3b1e3c88ec10fa1 0x55c1d187470afd 0x10a45a4851f113e) (w 0x16642fa85f70a82 0x142c01e83728e8f 0x1f4403e853f0182 0x68c13189bd0f22))) (q (q (w 0x25343d9819d035a 0x1dec3738e63067a 0x1d1c2fd86090c86 0x223476288a70b32) (w 0x21b45c589431c4e 0x1b423a3c30f1046 0x18ec5fd894d8b6a 0x259a5a4c86d0ae2)) (q (w 0x98404280a11d7e 0x18d42aa8413111a 0x2e2e0d885cb0bea 0x10640f283a91589) (w 0x12c39d87030826 0x23fc0cc819504e2 0x1b9c34b8a21067e 0x17ec321877b0ee6)))) (q (q (q (w 0x2d2445385991716 0x228c45081b1057a 0xb442ef830f0fda 0x3a9a5a4c2d50f66) (w 0x14f44468ac50a3e 0x28840e78a1103ca 0x9c43b987910e76 0x1664666864304e6)) (q (w 0x18dc31d85fb13d6 0xb543d98b490946 0x177c3a389ad05a2 0xc3c41187ed1146) (w 0x180c7368eb910aa 0x2282301c83d1046 0x6c40d681a31d8e 0x6a43d9886d033a))) (q (q (w 0x17e45af843e8e8f 0x2e2e20a88a09693 0x1a5c47f8acd1c81 0x17e421484af0e4a) (w 0x70c4d54ea782ae 0xe243b04eb99c82 0xa341e78ebf888e 0x2b6c25786450a5a)) (q (w 0x277c3ba872b05e2 0x135434788f112fe 0x1b544898e229d8f 0x3b1c47f82c105e2) (w 0x55c2ef84d50c36 0x3b2620b87909c47 0x3b2e13e827b114e 0x356e3ba89df1ab5)))))) (q (q (q (q (q (w 0x13843e881cb0695 0x22343478ecb1ab6 0x9ec7124ecd9bf2 0x23fc5a08e410f22) (w 0x55c7664e2582ae 0x22846fc888d1c4a 0x388e43588231c46 0xbd2712ceb911fd)) (q (w 0x10dc2be828f851e 0x2f0422382b3114a 0x12bc29683cf0712 0x21ac26a8adb1d4e) (w 0x186c0ab85df1146 0x3b2c1a44ea79046 0x22846fc81cb111a 0x1dd44ef897f1d4e))) (q (q (w 0x3894478872b0d1e 0x388c18483150fa2 0x9ec52b4e23913e 0xbcc0428c669c4b) (w 0x70c1a54c67832e 0x13e40e589609d4f 0x357a75cc1450fa2 0xcb4766c349038e)) (q (w 0x5143e88ecb1d9f 0x3b0a768c603107a 0x7341a54ed384fa 0x6545a08e410f22) (w 0x3b3e767888c9dab 0xf5c1c484550ec1 0x14b432381750c8a 0x3b3c3e88ed789d6)))) (q (q (q (w 0x1cac178861b051a 0x23c4343897f0eea 0x3b447698ed50d1e 0x147c29188a1111a) (w 0x177c411886b1b5a 0xa3641e86031c46 0x22844468ecb1d99 0x180c6d6851f0a46)) (q (w 0x20f418a83090fa2 0x180c41e8e23051a 0x1a5c3398c66851b 0x166436888a69c47) (w 0x250c30d82b30b2e 0x2b6c29683a10712 0x208c451886b09aa 0x3a9e13a8ea68743))) (q (q (w 0x39b2765c4f90a75 0x1eca146c823051a 0x6940d587d11d4e 0x3b3e4c0819a9d9b) (w 0x3ae444f4ed185e6 0x9d41a54eb982ae 0xa340ce86031da7 0x180e20b888c851b)) (q (w 0x3b5629184151119 0x28ea2b9c5730bb5 0xcf407f82d305a2 0x21c33886df032a) (w 0x2ae436a89130112 0x223276cc30f05e2 0x250c2e58e9b101a 0xa7274dc8a1101b))))) (q (q (q (q (w 0x3a6c28f84f90d9e 0x55c0a2889f0fa2 0xcfc36f891305e2 0xc3c146828b04c6) (w 0x3a6e0ce883d10aa 0x227c4508ed50cb1 0xa2c3c88ed902ae 0x21ac45187ed1046)) (q (w 0x17042e68a529dab 0x70445087911daa 0x67441e828d038a 0x7ac105825a94a7) (w 0x66416282ef010a 0x23c436189130b96 0x390416a8e630dbe 0x96e18788230f66))) (q (q (w 0x22840e78ed90f21 0xcf416b82d11dae 0x1a2439886df0ee6 0x51417886d51226) (w 0x3a6c12d8a530fa2 0x1fb4451886b033a 0xc3c146828b1046 0x1b0e41e85df10aa)) (q (w 0xbc40ab880d113d 0x98c19f86df1226 0x20f4146828b061e 0x203439e88a0901b) (w 0x55c0a2889f0fa2 0xcfc36f891305e2 0xc3c146828b04c6 0x1684636480d907a)))) (q (q (q (w 0x23fc453820b057a 0x2847638b6504ba 0x227c292815709aa 0x186c293830f10d6) (w 0x22345648ec28b43 0x250c32c85a10a46 0x149c2ef88231daa 0x1b7c15e833c8b43)) (q (w 0x172c2d0461b91fe 0x20f4361880d051a 0x19c430d45a190aa 0x55c17886d51226) (w 0x133c593461b913e 0x26b425185390c6e 0x244c36f8773067a 0x147c3e8814505e2))) (q (q (w 0x186c2d088a10e7a 0xc3c146828b1046 0x1686361883d10aa 0x4d40c4803d18e1) (w 0x38407280db00fa 0x1e443e889bd053a 0x6c40d681a31142 0x2154146886d0b42)) (q (w 0x203412d45a18d86 0x1b0c2d087b30352 0x2154146828b107a 0x27aa12dc8231cda) (w 0xe2451c45a18826 0x11c22a80c50036 0x654296864507b2 0x1dcc0bb8175032e)))))))) (q (q (q (q (q (q (q (w 0x244c34486710e62 0x51427582f10daa 0x71c1a540c5862a 0x1cac1d0461b84f6) (w 0x1a3c47889df0eea 0x229c13e8ac88d87 0x1e444a18dad084a 0x3b3406287d10c36)) (q (w 0x1fb441e828d0516 0x186e12d886b1146 0x203675c87770329 0x72c72083470612) (w 0xa34145883d1d4e 0x294e30d88a104b6 0xd1c13a82331a25 0x65c720808503a2))) (q (q (w 0x186c450825b101a 0x51417886d50ce2 0x20f452987d1062a 0x3b4a146c28d0516) (w 0x96e12d828d033a 0xa364468b8b0f21 0x22b230dc279145d 0x250a406c25b0666)) (q (w 0x2c9e3288a538c0e 0x22825c5cbad0bed 0x21b421284171332 0x186c13b87909333) (w 0xccc64b850d1142 0x14fa30dc25b115a 0x2c9c4564bad959e 0x354c4a14d1384b6)))) (q (q (q (w 0x3b1e24686f49d37 0x2e2e34789df1715 0x255c12e80851276 0x3a6c32485cb02ae) (w 0x344c2678503113e 0x22b441e861b101a 0x114451c461b84b6 0x3fc0818047083e)) (q (w 0x2b540cb8419138e 0x1fb4451886b1142 0x5d40bb86df11e2 0xcfc3708687028a) (w 0x113421b4451861a 0x1bc58c88ff019e 0x13dc3c88387113e 0x5d422881cf132a))) (q (q (w 0x1a1c64b84cf02ee 0x1b7c37088f112f2 0x8e413c88a7067e 0x177c411886d1146) (w 0x2154186825b115a 0x20f430d87d1028a 0x1c7c568406f84c6 0x40c22683a4819f)) (q (w 0x2b5458c8b2d01fe 0x5d44468387113e 0x1a1c4c9899509ee 0x1b8422888f112f2) (w 0x325c19f84cf0dbe 0x1bc11c8279114e 0x21b43f688a304c6 0xc3412d88ad1046))))) (q (q (q (q (w 0x186c3e8814510aa 0x15546e0406f907a 0x19344a189d71c7a 0xe9612d88ad0b96) (w 0x114612d8a531159 0x1cd44a18bef0a59 0x172c0a2830d1c46 0x170456389429327)) (q (w 0x116425a851495a3 0x193c1f386590bee 0x38f228aca53164e 0x12d42fb4d138ae2) (w 0xe9426789929b83 0x1f4442a88a108a2 0x26f431b43a5907a 0x2da436f44519286))) (q (q (w 0x181c4d6833d14c2 0x2154186825b115a 0x114441e87d1028a 0x1bc30d85cb074a) (w 0x14542e68d06874b 0x11464508ad1114e 0x250c58c86071655 0x13dc44f8e230e4a)) (q (w 0x172c0a28b27099e 0xc3403783a508a2 0x22b441e861b0fa2 0x23fa037c85504b6) (w 0x140c44f81571716 0x20345298651099e 0x390412d88ad107a 0x1b7c73143a580de)))) (q (q (q (w 0xc340a28c2d11e2 0x1bc3d983a50fa2 0x1be42a8823107a 0x1e440e0803d017d) (w 0x14340e2853a874b 0x55c264889e88a3 0x135c58c4515827e 0x20362d28d728c37)) (q (w 0x14fa4c9cbfb0c75 0x5141784ad1839e 0x181c5ba8b1c9657 0x22b475d894316d3) (w 0x1bc4544b7584b6 0x208c41e828b0522 0x111c1e78a3880df 0x3fc081804f0523))) (q (q (w 0x24ec59684af0a5a 0x19c4391873111fe 0x22840ab82f10daa 0x1c44286889f070e) (w 0x1fb4451886b0a06 0x28d25c5c4cf10da 0x11c32d4ebb828a 0x2b540cb80ff0206)) (q (w 0x19c40bb8663028a 0xb4417886d50d12 0x228c435833d05a6 0x133c42a88230fda) (w 0x2e2c3e88ebb028a 0x13414840479046 0x12bc29680ff0206 0x6540cb82f5165a)))))) (q (q (q (q (q (w 0x23c448989790e62 0xa460ab86df0dca 0x13c17a897d1659 0x3fc081865b009a) (w 0x13e0ab8195032e 0x12bc296842f092d 0x1a3c47889df0e56 0x1c044df88a9009e)) (q (w 0xb4c252866303d2 0x228c43589ad05ae 0xe1c08b88230fda 0xe92217c85502ae) (w 0x13c042866304de 0x1fb4451886b032e 0x109a027c26302ae 0x1c3c10b826f0746))) (q (q (w 0x1a7c35781e904e2 0x111c1e786f30dea 0x2cb4257852d00aa 0x25fc4ef872b05ea) (w 0xd04027868f11e2 0x22840ab8291085e 0x1c44286889f070e 0xc3418587d10a06)) (q (w 0x1fb4451886b008e 0x2154123882310da 0x111c61d4047899e 0xf3c25782c50a5a) (w 0x19b43958c750682 0x1a44478829113be 0x55c47f8ab50d1e 0x143444f83871142)))) (q (q (q (w 0x228c43585030e22 0xb54267886d0fda 0x5143bb8e5e809f 0x390402787d1061a) (w 0x1bc5ba80470f66 0x96c4568823107a 0x26f44df404790aa 0x22b40d487b31286)) (q (w 0x11c0d888a104b6 0x11e4118e6d10aa 0x1942027c06312e1 0xadc17840558c0e) (w 0xcbc456406f867a 0x389210bc04704b6 0xd12138c8a11c76 0x22b40238271042e))) (q (q (w 0x14c46d6421784b6 0x85c19782750692 0x2dd4023825b115a 0xc3c2f08af8808f) (w 0x3af4321421784d6 0x96e4538e370bf6 0x934138c2bf05dd 0x2f04710820b0523)) (q (w 0x96c10b88a50b86 0x242c4898a210eea 0x98c60286df0dc2 0x201c41188a310d6) (w 0x21540d888ad061e 0x229c4f58c14874b 0x223404b8a44885f 0x227c4ec8d910416))))) (q (q (q (q (w 0x191432184d50b2e 0x22945e08cfd0bf6 0x39b45108775042e 0x9ac60286df0dc2) (w 0x6c44a183a5085e 0x208c451886b1142 0x22b442a830f100e 0x178604b888c874b)) (q (w 0x22942e18bc11c41 0x244c148820b041e 0x208c60286df1216 0x98c456830f100e) (w 0x128c5b088a68cdb 0x1abe1d18a648d13 0x1dde45287018b32 0x39b4344823d195a))) (q (q (w 0x148444f888d02ae 0x6a43a387b30a3e 0x215418788230cda 0xe9440388ad1286) (w 0x1d0a336c047107a 0x2f044ec8cfd0b2e 0xa44105820f114a 0x1b8448589130eea)) (q (w 0x10bc1358c050dbe 0x1d0e18788231cda 0x15d41b9850b0a7d 0x2f0467e863b0c12) (w 0x208c73684a310da 0x22340ab86890eee 0x1f4428f8521113e 0x6a40d187470f66)))) (q (q (q (w 0xc3c3368743033a 0x201c456894310aa 0xe96023883d074a 0x19b6131826b085d) (w 0xa42344c5a70da1 0xdca3a1c90b1226 0x1dde2ec8a1707ce 0x2f1a15cc2b90331)) (q (w 0x14ac0cc497d8b8a 0x19c417786450582 0x1ad435c897f0eea 0x2f940e3818c8a57) (w 0x1f443c8832d00fa 0x55c0a2826d113e 0x158476889eb027e 0x94c0f582c317a2))) (q (q (w 0x2f04436852b049e 0xec4577452b8b86 0x22342558a6586e6 0x17ec304852b012e) (w 0x21b45e085c319fa 0x22b40238807107a 0x190a295c823074a 0x10ba55acd7f179a)) (q (w 0x2ad42cc88a7050e 0xb040cc81af0f22 0x1dd433882ef0516 0x1ad435c897f14ce) (w 0x2be42174ab5915a 0x1b4c39d8a5d03ca 0xafc76882ef18d2 0x94c13181ef0586))))))) (q (q (q (q (q (q (w 0x1fb44358ab5049e 0x34ea55ac5df115a 0xea25bac8a713d6 0xf4426a87390df2) (w 0x2be42c18a7903ca 0x1b4c4898a5d0ee6 0x16641338a9305de 0x228c435826316ea)) (q (w 0x174a37cc88d0fda 0x2dd42cc8af91aae 0x7ac3698a5d0502 0x22342e4824d0522) (w 0x3212148c7430ea6 0x227c39d81e519a2 0x299c179815718d2 0x1be414886b512fe))) (q (q (w 0x22c44687910b92 0x2140488093012e 0x21ac29588a5156a 0x22b402388070fda) (w 0x208c2ef83a5107a 0xd0c0e387908523 0x7ac2b089eb04da 0x14ae127825304c6)) (q (w 0x70c1a1823d1959 0x1ae433889550f66 0x11c40388230a56 0x30e2295c5c3074a) (w 0x25c446897d0956 0x2f0467e86090a56 0x208c023880710da 0x1be60a78b988a57)))) (q (q (q (w 0x198c37c8ecf05e9 0x7bc16182bf03da 0xbac160819a92fb 0x2a4e2cc85d285d7) (w 0x19c44aa8acd0f65 0x21ac4be82530d72 0x208c40387ed1146 0xc543e883130612)) (q (w 0x9341318342956b 0xa0457c8b749717 0x79417a86d314ba 0x7b433186e90df2) (w 0x1fb4451886b057e 0x1e4404b888d0126 0xa1c5ba46e98116 0x31a41474b99914e))) (q (q (w 0x79439c873b0cca 0x25fc5338b9915f2 0x71c3748b8b0d6a 0x25c045888d0f22) (w 0x229455a80910126 0xc5418987d10a56 0x1fb443582910612 0x22b402388071046)) (q (w 0xa3e2ef83a5107a 0xa461b9857517d1 0x33f42e186091936 0x83c452852b9782) (w 0x20f4436828f0416 0x228402388071046 0xa3e41189431cda 0x1b4c16186b704a5))))) (q (q (q (q (w 0xbd2374c2f31da2 0x1ae44bf867105d6 0xc4c4be82530d6a 0xf8454442eb8dd2) (w 0x74c50884010a76 0x22343c885210b92 0xbac04280970116 0x21b43f688a310d6)) (q (w 0x14aa175ceb91046 0x83c452882310da 0x201c4a182eb0416 0x11c1d2828f115a) (w 0xa3e4118e6d107a 0x3422175c32d068d 0xe965b383138b92 0x14f2295c4d50c89))) (q (q (w 0x1ba629d850b1512 0x229c4bec5a51bc9 0x229a55ac26304d6 0x165c131826b1ae6) (w 0x22941078581049a 0xcea5c5c5410a8a 0xdca3a1c7430dbe 0x35cc50b84570b62)) (q (w 0x9ac45385bd1636 0x2294107874304c6 0xadc4eb85f71782 0x115e303886d0516) (w 0x285e4118bc10b25 0x16f458d8b7517f1 0x98c13588a713d6 0x1adc52e824d1716)))) (q (q (q (w 0x229410782ef0da6 0x208c4368457142e 0x30dc3d94b8b8c0e 0x229c5d38b1b1ae6) (w 0x244c131826b0dbe 0x229410782ef0e86 0x2e2c22b8a170576 0x208c41e886d0c0e)) (q (w 0x22841478047100e 0x164a22bc8231cda 0x115c4a145938a8a 0x36ec3a4445790aa) (w 0x22943d98d7f037a 0x15042a2847d17f6 0x140c2ba876f0c66 0x133c28787110a22))) (q (q (w 0x181c6a980550b2e 0x39b4287c8a110da 0x250c18687d10612 0x208c41e885508ae) (w 0x115e1478047100e 0x11f412980af0a59 0x1d2431986bb0e62 0x8f412185750e96)) (q (w 0x11642cb83731afe 0x19446a984cf07ce 0x275c2fb8541065e 0x2294107860710da) (w 0x35fc2cb8d52815f 0x2e5a3a1c541065e 0x2c6e1b783711546 0xa725ccc9b30ca1)))))) (q (q (q (q (q (w 0x1d0c5e0c5f301d2 0xa2c17786d314ba 0x164c452820f0c0e 0x11c403883d051e) (w 0x1d2c3398270978f 0x2f1c4eb80af0e86 0x208c2c988a5041e 0x201c14788a108ae)) (q (w 0x39b44a1883d008e 0x24433242719046 0x99c0f48bc78126 0x228c4358253049a) (w 0x99e71d88a70fda 0x22943a18bc113ad 0x201c41e85930c0e 0x250c22b828f008e))) (q (q (w 0x39040e683428e87 0x93c131826d0f22 0xafc05743438326 0x99a5e0ce6d0516) (w 0xb1414e82ab0186 0xbd41a186c7015e 0x83c33988a11782 0x1d2c35d8a17114a)) (q (w 0x229c4118e6d0e86 0xc244a1828f1c76 0x11c403845704e2 0x52433240af907a) (w 0x1a7436c831f0296 0x55c3b1414b83d2 0x7bc0f6814b0622 0x19cc5e082f5015e)))) (q (q (q (w 0x1d0c452874b041e 0x250c7368a170c0e 0x20f43f688a310d6 0x18f402388071046) (w 0x115c19b88a1051e 0x253a057c2710612 0x52e2e185450c16 0x145431b83e31511)) (q (w 0x227c286851f163a 0x21b40a281570fa2 0x14343e841ed8c0e 0x7be184830d00aa) (w 0x7bc41182bf1715 0x398c4e087b284cf 0x99c17889130dbe 0x215441181ed03de))) (q (q (w 0x201c411883d1cda 0x250c057828f008e 0x7b61978054808f 0x21b44df8a890a12) (w 0x11c4a180af051e 0x99e0e9880e808f 0x9c66a385470ac5 0x11e41180471cd9)) (q (w 0x356a147c931049d 0x31b2162c4d502ae 0x27e437c82630416 0x349c669801716de) (w 0x7d441e87ed10d6 0x31a2188c5cb008e 0x2560ca8199012a 0x5c267804f0995))))) (q (q (q (q (w 0x82c09f8c6913f2 0xa642f8895b05e2 0x25407a82cf0516 0x103474e89b90622) (w 0x227c6d68523111a 0x7d426a84e709c6 0x1b7c47889130c52 0x228c43581b1067a)) (q (w 0x20f418788a10fda 0x229a027c0471156 0x2c545b388a5042e 0x201c41e88a310d6) (w 0xcf436f8a21009e 0x20f4456830f0362 0x83c1d642179142 0x7c010825307e6))) (q (q (w 0x26e40a98c690dfa 0x10340cb81991d3a 0x227c291888d012e 0x18a426a84e709c6) (w 0x23c44858705042e 0x21ac0d8833d0dbe 0xc3c45087ed1146 0x13c40388ab107a)) (q (w 0x185c4544021915a 0x864558021009f 0x132c034806313f1 0x32dc693815f0be2) (w 0x7d465e8dd1021a 0x13ac44f87d10a46 0x195c31484cf09aa 0x20f4187886d1b5a)))) (q (q (w 0x11c45582e10f66 0x196210bc8a10362 0x31da167c8a1074a 0x1b7c602840d1d22) (w 0x229c2d489d88623 0x82c107826b114a 0xa2c0f582ef04a2 0x66407a82cb059a)) (q (w 0xc44478890b1226 0xb3c291888d012e 0x201c31484d5113e 0x228c43581b1042e) (w 0x22b418788a10fda 0x22ac01082db107a 0x21808e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(16,76171477315280065180385345),(35,12483739734),(39,16241336406),(42,1139547611231649980),(55,792376528217830102324822147098),(74,1012721393246426344512865697814),(83,71939277553793149130899590),(87,123157786050646),(98,2535548817783202240660741470552093),(103,10588913034053053702173),(106,1425454),(107,7969948290934929301640),(117,16616891588724640790009755555990806549),(136,12215058583),(137,71939794188743398680805580),(165,76473598089725328739549350),(179,107214867234971),(194,8154433764212744593544),(197,41875225666782005104206695762565955729),(242,23757471843),(244,1819509228529057826),(246,1139547611231649985),(247,626472924476804406787445334075),(248,1324087979945549830),(266,12281339943),(268,1342130966965346314),(270,873794546454290578),(301,14020646961053468115004),(307,76473745582605977626615953),(312,133056477839526),(326,123159127916630),(327,1292559484488859662),(328,616566078989269643936585400494),(329,11289920813158069854226),(345,517249969341432039186687935647780430217282),(348,10551794345579810914318),(354,1032515441575152631514676035643),(373,12953321629),(383,846779546565165203),(393,131957435146326),(401,12953550881),(434,14794739153262386675778),(443,73449401725068866288173190),(445,1468216364308684806),(447,27808651491857247890653210),(450,113263121064070),(464,4237620762786245604013287165601483000146821146),(468,12175256455500821782538),(469,12175328513094859710474),(470,12175328519691929477130),(481,1053962173398221003),(482,981897982156300426),(483,1053955576194228362),(484,1053962173263995018),(485,1053962173398212746),(493,307042076882518961542083969090),(510,113813011087502),(511,9335151509361906958493),(514,71939277553795349765021835),(535,136901009735766),(537,2028466291749516060052333485178886),(539,282280555275775397087943393298),(543,119860996235410),(544,133055135768722),(545,133055538421906),(549,7343049349592778218679346689310730),(552,1139534415682314393),(565,73752592536779443454320793),(586,123155503849561),(597,136904365957321),(605,66800641758581733673107611),(609,13355924648406880313355),(631,2028478672963555933725056765018140),(634,3394610782210772647958),(637,1139544312226996437),(647,42041886288395839621794578121345163311),(651,1135030266232520860),(652,1094477526070509718),(653,1135028616763613340),(661,14020088509750865256508),(665,1121530462735163553),(673,932347939015483531),(675,16242262243),(693,170161290326082713192072152560028587786274),(694,1914073277308387342),(695,1621361843598065704),(697,132507124703408),(707,16712081497),(713,1139547611231772854),(714,1058470170803429546),(719,277331515939669829996165791810),(720,1121524406830153807),(721,200119438671981),(744,18777373921608059592012769921887248418),(752,113255469408271),(755,940939013525403965817992208413),(766,7707625170971447096645526657237026),(768,6899789433930282745942),(769,113257281667089),(770,13724918087124272185396),(775,1117027414004564156),(781,12765583798204147130397),(785,1837534626315943990),(788,37783396411922745173442592),(790,7969817686545534189703),(805,134706416558269),(810,9150422813659485626426),(813,14351864145614343323654),(814,164715443125939864841309377265914719060002),(815,14499438098204019736582),(816,14647012050793696149510),(817,1747451634491129890),(818,14942159955973048975366),(819,15089733908562725388294),(820,1842027226665910306),(821,1878104952422088730),(822,1121443590577725487),(823,3023169),(824,3514655),(825,3547451),(826,71032583247640519492722845),(829,188186834501861113768557232134),(830,3514641),(832,3449113),(833,3547417),(835,3416349),(836,136905372819661),(837,3547421),(838,3023135),(842,297135834677153679077911314456),(843,3547423),(844,1769969632627982370),(845,1787984031137464354),(846,1805998429646946338),(847,14499591248083033849922),(848,1801505829296980022),(849,25942769225122153478127861994331950864809295323162),(850,3186983),(852,155186539079191546771280519075977541050402),(853,3186987),(855,267427390608980069483643527194),(856,11031603362225638146114),(857,91583030719768198914506766),(859,3481903),(861,3547439),(862,3186995),(864,36272091640008663909163026),(865,47689746056851189699685453314801270810),(866,3121439),(871,8966117539901095518355),(872,16712081644),(875,309519165923766777377276010522),(878,124804368777350),(883,3547457),(884,9187491980682326179997),(885,8670884007496762736726),(886,1819520227806462006),(887,14647165200672710262850),(888,3318087),(889,14942313105852063088706),(890,15052993570294320398402),(896,2535581007247460636865639045521434),(900,3481935),(901,3514703),(904,1139532215182966941),(905,3383639),(906,3449175),(909,80273610948643),(910,12802603372845937917984),(911,2842911),(913,3514715),(916,80273610948675),(920,3514721),(921,80273610948709),(923,1089951383434608754),(926,123709756276893),(930,2973999),(931,122051562577953),(936,1080944184179867760),(939,1080947483117101080),(940,72846562326914918312853680),(944,297140974714950986839901093940),(946,702641815480746012),(947,1116972981198831736),(948,1053922586415644778),(949,657604719695413264),(950,3210003717241516040217),(951,1099011914909565140),(952,132507124981936),(954,3416445),(955,72846562277375322411778224),(958,1418702609883824188),(978,133605830336563),(993,1794255),(1008,71938244396500788295458962),(1022,1071980970021150855),(1025,1071984268556034183),(1028,1288077324331458574),(1030,1139547611097555120),(1032,309517351944682983435037523982),(1138,8264925050529462878257),(1139,1639378441399517260),(1140,8855301942176215605295),(1141,1117005965339533409),(1142,1117015866715603057),(1143,1117024664017289336),(1144,3383583),(1145,2629919),(1146,176473763954710),(1147,8781650092016033685643),(1148,37782510927659966457446429),(1149,1292568831210160160),(1150,2398346971950310703126),(1151,1288079525166710806),(1152,708176663915671775896394014742),(1153,2398328957551801188366),(1154,1094478076094898203),(1155,1008908577555570715),(1156,133606435258566),(1157,3383599),(1158,2892063),(1159,194065949966350),(1160,1071978770998050831),(1161,3383611),(1162,8228094636420488282251),(1163,247613398103517356856889901090),(1164,1445681871819456550),(1165,1288077325875019790),(1166,34156139382775536758947882),(1167,71334740879529738610688140),(1168,1071978770997665931),(1169,8781650099164000411787),(1170,1058448728514674830),(1171,72846562326917117336158402),(1172,124828527693181698831548430),(1173,1116971880479072353),(1174,100617059246215),(1175,11806425149669892284448),(1176,2482463),(1177,8855139778499468304443),(1178,100617260572819),(1179,12282380311),(1180,864770300876431424),(1181,1288079525166710798),(1182,10551974509357860085774),(1183,139104597016753),(1184,16644489303),(1185,2031798),(1186,11142315338119512449038),(1187,123154966519841),(1188,8965991420966902775942),(1189,34458075451054643992657938),(1190,16712081613),(1192,13577348635934796931113),(1193,166578159304718),(1194,1288082823433101326),(1195,16980541611),(1196,1445688469694529562),(1198,725165861937872960),(1199,139104396075240),(1200,123709823869088),(1201,1071984269831102639),(1202,1139547611231568050),(1203,2398346971950310670350),(1204,851266649557827642),(1205,1013431975439237273),(1206,37782916796576830268604448),(1207,1121530463808848073),(1208,80273610948694),(1209,3121473),(1210,8377184878184582828580199610146858),(1211,986394981559394438),(1212,3383643),(1213,29319845736440270149992480),(1214,139104396075184),(1215,3416379),(1216,2580767),(1217,707150362641645626),(1218,981864992377716826),(1219,3121499),(1220,1134987379708313724),(1221,864771402066083904),(1222,1008886590141939808),(1223,837749804301860922),(1224,1581216),(1225,1121523864255873177),(1226,1139534415615557826),(1227,1071957328440713386),(1228,9334773161357635928081),(1229,1445681871819423758),(1230,122060556427459),(1231,1414228693312036890),(1232,16913465468),(1233,100065961238662),(1234,105565330792512),(1235,12886392896),(1236,819735405792378934),(1237,106115489980576),(1238,1116998272918667321),(1239,138550679928919),(1240,100617260753046),(1241,1139532216458084546),(1242,1117015865104736310),(1243,16644833376),(1244,14315123807345938333762),(1245,16644522042),(1246,123709622239385),(1247,139104933011672),(1249,12953542834),(1250,103366643826827),(1251,29319845722916825407553568),(1252,8929287105995609694383),(1253,136354475720800),(1254,133053792575552),(1255,16241918016),(1256,133055940132951),(1257,16242180192),(1258,14899863727),(1259,1139547611231699122),(1260,133606502391978),(1261,19647258394225192422604814),(1262,15973753039),(1263,3416411),(1264,133606435078322),(1265,76473745654665222811222210),(1266,1135044010932404336),(1267,1139547611231748312),(1268,2744607),(1269,136904834941014),(1270,1139543212849471664),(1271,132504104698016),(1272,15101075609),(1273,8781663602815117344928),(1274,990912328639307915),(1275,127556637876399),(1276,100617059385486),(1277,999912929012080779),(1278,1134992872366907451),(1279,8929061886975671803965),(1280,12281339927),(1281,15973507238),(1282,74957828291419568188227608),(1283,12953550897),(1284,14832328853),(1285,927821796849270862),(1286,66196252509633430609363084),(1287,1008926173768187931),(1288,123709555335328),(1289,1771099121151471960078),(1290,102816619372691),(1292,3481969),(1293,138554908754137),(1294,1135030266030686301),(1295,130857655943357),(1296,3383659),(1297,122059683381383),(1298,94905289007684416478355482),(1299,11806208971939372072977),(1300,1634842402890383392),(1301,37783211921949166198521888),(1302,14056981996249688064074),(1303,131947905597457),(1304,8929296118140921331824),(1305,8781650092012610896007),(1306,1445688469694595098),(1307,19647258443769736931311642),(1308,2028448957264014187361744988487686),(1309,247607957051741242705001398278),(1310,2170465435547780508135207559380998),(1311,132507124990001),(1312,5903660749251633365128),(1313,119306676412550),(1314,19647258394225192691040270),(1315,132507124957233),(1316,2580783),(1317,9150422825756194070571),(1318,1071985919098314891),(1319,1071985919098437741),(1320,11806461178466844147744),(1321,139104664576182),(1322,9039913523944877555868),(1323,131951059804246),(1324,79172421296214),(1325,136355885498585),(1326,3481963),(1327,2974011),(1328,130854568714382),(1329,13355929156954310008879),(1330,71939757254715157295726786),(1331,3416427),(1332,134706416476306),(1333,139102986403949),(1334,9335137998564434133149),(1335,1080949682140356636),(1336,122060489121946),(1337,1393950400318465135298120220238428231199621130),(1338,1080959577744744497),(1339,6125535304633078786466832821059618),(1340,14020088508102268911676),(1341,1080969468987310097),(1342,999912930287149198),(1343,8302030249098034610370),(1344,7084252354570109820987),(1345,995414828352340162),(1346,1080969473349509184),(1347,16175055055),(1348,1121520016837673154),(1349,7084387452663326171179),(1350,121510196502728),(1351,1013431426891710658),(1352,16711876713),(1353,13577366650333239771184),(1354,1094477526070542490),(1355,106115422830746),(1356,16039886934),(1357,9335137998014409965762),(1358,981870486445580315),(1359,119310837670039),(1360,133603213631638),(1361,133605831188693),(1362,138555177189608),(1363,1139544861244612796),(1364,819750799357165583),(1365,1292586425544015904),(1366,3579082729846030417942),(1367,999919527894032538),(1368,1288077324331466777),(1369,1094498968359362743),(1370,9335110894492827656239),(1371,2213875024315052933134),(1372,37781330205426611501801486),(1373,1013431976714576017),(1374,1292566082363932698),(1375,11585118278274758623261),(1376,70730351792736862400528588),(1377,11806479192865420607517),(1378,13356005721448725102666),(1379,136905372844208),(1380,136905372721328),(1381,12986944727638752886807),(1382,106115489833113),(1383,1013429226861772953),(1384,1013430876934185105),(1385,16175186152),(1386,1288061931168702486),(1387,702645114417455128),(1388,7379490350989369811084),(1389,12765709902292852490266),(1390,29319845736440270149648410),(1391,262466865186225991416331452422),(1392,1099011914909311159),(1393,136355549880537),(1394,102815746965565),(1395,5903665248452677296264),(1396,15772401871),(1397,1139547611231617225),(1398,139101174235293),(1399,130857656139978),(1400,106115422724249),(1401,123314123386402266375848002),(1402,139101174210713),(1403,8966189605742343471304),(1404,109412398870107956040917039),(1405,1013431976445812881),(1406,194065949999126),(1407,73450951463258936370118850),(1408,1071978770998050951),(1409,68010268685079400624136345),(1410,123708011675801),(1411,157240296472602),(1412,123709958094881),(1413,16712007769),(1414,702630267856855126),(1415,10551947485560401297437),(1416,132504104689824),(1417,116010759110803),(1418,1925342),(1419,8781695138457936527554),(1420,12765561280206010277917),(1421,9335174031210079494338),(1422,1139547611231781084),(1423,8781713157805322133643),(1424,1071986469457453099),(1425,1414180314733232170),(1426,1058469622188753101),(1427,1139544311153000630),(1428,12765709907790410670109),(1429,1414163272303001629),(1430,1558296054712582203),(1431,116009685147786),(1432,9298276039463033012434),(1433,16175161566),(1434,136905573965977),(1435,599230082477696399194557923467),(1436,1139544861244621013),(1437,1558330689396105298),(1438,123709958037664),(1439,9335151509363584729282),(1440,1288072926284955665),(1441,123709823844559),(1442,12282380423),(1443,116560246309013),(1444,1094498968896159890),(1445,11806208973589243494429),(1446,133603213631642),(1447,12550815898),(1448,14161502355),(1449,1630427866926506058),(1450,190767415115790),(1451,2312358119223893354409706884513798),(1452,12282150951),(1453,76473524208164645364777099),(1454,15772426447),(1455,133605831123122),(1456,16712081624),(1457,2914918868503589240846),(1458,75264524164654729448095776),(1459,1974494),(1460,139104933011676),(1461,71939720343215909902057670),(1462,1818831),(1464,13356465095208189386826),(1465,1292583126337929242),(1466,1121510118480805974),(1467,1012721393541574235948188811274),(1468,1071978770997559371),(1469,4612172457219889520669),(1470,1013431975707648145),(1471,1288079527045734425),(1472,134156726722611),(1473,1441249191900184608),(1474,238046415077390),(1475,282280554205729115779860144146),(1476,128108339847346),(1478,12282150963),(1479,133605831098485),(1480,1139540462862344379),(1481,927841585306451985),(1482,16980541660),(1483,9335174018564219273410),(1484,9335151500016058122428),(1485,1558314196654506013),(1486,66498742345056558871937164),(1487,29319808829428677921341469),(1488,9335115460773275992221),(1489,34458075464566542386397202),(1490,19109680905698706004960229466862338054),(1491,11806353092076122865689),(1492,14020088509751939129436),(1493,1085498367248244934),(1494,8302025737250526199961),(1495,57128644878783260614418486),(1496,1085498367919333575),(1497,9298276039463636992210),(1498,1139543212648243401),(1499,133606502392010),(1500,1067481768373346442),(1501,1085496717980950733),(1502,132504104468625),(1503,7564079388915934544008),(1505,36271648855093902892662818),(1506,8670960626972128403595),(1507,14942159963120948363279),(1508,16309379274),(1509,1080963975791517750),(1511,297140974715023048830643142690),(1512,130857051955366),(1513,1139516821147566234),(1514,846779545692643467),(1515,8929224051753676865738),(1516,130857655886011),(1517,129205234262170),(1518,129205569806490),(1519,1974473),(1520,133603213631654),(1521,1058467972115447947),(1522,995415927595483293),(1523,139104932995307),(1524,1071984269831094446),(1525,1139544862318362829),(1526,2040049),(1527,16712106073),(1528,75264524660127665011499202),(1529,1085496717980852429),(1530,9187564044324886380738),(1531,309514329630174497402702397472),(1532,8781695138458674774210),(1533,1121515617918664857),(1534,12953297049),(1535,136905372664009),(1536,11806479192865622130720),(1537,1080977172481187894),(1538,11806479192865622065184),(1539,10883876259756947619846),(1540,139103993299131),(1541,8929070911221921112234),(1542,1089974476467519658),(1543,139104060407965),(1544,139103993299101),(1545,123709958062173),(1547,128108339847318),(1548,1080963971429089297),(1549,1094503914685292727),(1550,1071985919098699915),(1551,1094498968963268755),(1552,76473745663678469178458306),(1553,133606435135689),(1554,136905573990601),(1555,132506722082961),(1556,616566986125964337928605229088),(1557,1360181098931675150),(1558,1288059731944095769),(1559,1094478076094898330),(1560,139104597450940),(1561,132507124957359),(1562,12953542832),(1564,8670924591577570017474),(1566,262473514905463726972644950026),(1567,1012721393541574235948188934158),(1568,67103463572353292891824282),(1569,1288079525166628878),(1570,1071978770998051017),(1571,1121529913046376658),(1572,111230362982079015997546604),(1573,106115489833105),(1574,819734304602578998),(1575,75264598438093461590319316),(1576,1094477525197996179),(1577,190767012429838),(1578,1080963972637048849),(1579,1080987069697146934),(1580,1080963972637253686),(1581,4612122915974116933661),(1582,819734303528837174),(1583,927841586380193809),(1584,927841588460920886),(1585,1094505567106973866),(1586,14020088505352482938909),(1587,6369384789186676059783984958406682),(1588,15089733922307694616582),(1589,114859759342597481028821024),(1590,37781330205425513064038426),(1591,14942272563556993163270),(1592,1013431425616593053),(1593,8302034751047253639325),(1594,11806208973589042167833),(1595,122105197422654854925770786),(1596,67963271955192637887850520033454473248),(1597,1139531114798727325),(1598,133605831155925),(1599,1139513521471725722),(1600,8781442908838572466311),(1601,133606435135701),(1602,1071977121730609294),(1603,119861331779730),(1604,8191345260711358758966),(1605,130853629116558),(1606,1585388571379564576),(1607,71939757254718455763255434),(1608,1094478076094660755),(1609,68009715179155706009034897),(1610,8117414157133615882380),(1611,139102986404017),(1612,16980345009),(1613,1071985919098724522),(1614,8966176085046111862978),(1615,601707171482019217629267410998),(1616,103366643761299),(1617,132507124990141),(1618,1080963975791370294),(1619,1288079523354746894),(1620,954876934147858626),(1621,94910011955220149545811994),(1622,133606502391985),(1623,1360178899908419598),(1624,1950150451093954574),(1625,16980517039),(1626,19647258443765338347929626),(1627,873796744135131270),(1628,8966135548799832473746),(1629,1008885488952279119),(1630,12282355862),(1631,8781668101465398689926),(1632,11806208973588706598929),(1633,32644945066125572801159182),(1634,8744765618765524795548),(1635,76473561110659443088392348),(1636,309519165923789295375412863002),(1637,6862837375892594237487),(1638,75263601827462591728287792),(1639,16174817467),(1641,130857051480199),(1642,139100771729562),(1643,122059683872910),(1644,777517625322378296533493080106),(1645,130872971751863002314694698),(1646,1121528814340161702),(1647,8892402629445827535018),(1648,8781650099712950902926),(1649,139102986543292),(1650,837748703112060986),(1651,1080977173152276544),(1652,1080987069697228864),(1653,113259361722383),(1654,1008919575893254240),(1655,1080969470195392576),(1656,123158188392481),(1657,123152886317135),(1658,927843788289327131),(1659,1080966175620202523),(1660,15033172023),(1661,12987070831177165439005),(1662,1121530463943221474),(1663,132506923581615),(1664,14631223386),(1665,16912924796),(1666,15033876576),(1667,113257281757270),(1668,131955220553814),(1669,911186135677808726171221499951),(1670,8781708649255543324826),(1671,927847080649941007),(1672,8929021365024385925136),(1673,139104933011697),(1674,837748702038319162),(1675,71938244450550581296488618),(1676,8781523980780100255919),(1677,1139547061408850107),(1678,927847086019190848),(1679,1008911877231083537),(1680,824256600088977543),(1681,1008911879311581248),(1682,7637699726526800527495),(1683,1071980969953902726),(1684,1094505567106941094),(1685,1139543759182545066),(1686,121510666330258),(1687,927843784329740305),(1688,1117024662808625169),(1689,139103993348271),(1690,1134992874514653275),(1691,1080966174814773306),(1692,1080983771161567322),(1693,132506722099376),(1694,8264979100320718872634),(1695,61146921975065661919437230803306020898),(1696,131955220938849),(1697,70730351788228314701971594),(1698,71032730812578761746538634),(1700,1116971880478941263),(1701,1117005966950203489),(1702,1135026963334570077),(1703,1089950282312196193),(1704,1090003060883603553),(1705,1139547611231781052),(1706,684626315781611544),(1708,1008889884716498961),(1709,1032515441575152628765896966170),(1710,1080987069696835680),(1711,79171347464271),(1712,113259362132054),(1713,131956429406352),(1714,1013432525933666450),(1715,1071953480082710663),(1716,67404772604471676373352586),(1717,130307094601894),(1718,1013431976446140561),(1719,139101174456496),(1720,16980582641),(1721,136905372827824),(1722,579423948580465087757011222722),(1723,16175169712),(1724,12765628834750780792858),(1725,8191345281055680061597),(1726,124825538748690652589318155),(1727,13355929156955920621615),(1728,8043735295270669844679),(1729,8043708269824413597895),(1730,653100020690649137),(1731,7342641909284524408967),(1732,16711876809),(1733,1121524414548639938),(1734,981896331680506002),(1735,132507124605104),(1736,15772377295),(1737,136354475475033),(1738,9298212923638247186507),(1739,927825092632322126),(1740,8597088058640507715724),(1741,8634085116382599127127),(1742,8929233021562488823895),(1743,1080947479962837016),(1744,16980123824),(1745,16980123823),(1746,1071953480082833547),(1747,133053390708902),(1748,15772401839),(1749,8302034744449780940953),(1750,1818799),(1751,68010268703093799133618329),(1752,927841582420713487),(1753,16617053857906804222925970537476907014),(1754,16175055023),(1755,1135043461848514738),(1756,129207314800782),(1758,1135020365459718241),(1759,927827294809759772),(1760,9003105605290091569330),(1761,37782916841612276182507549),(1762,12282093703),(1763,13356005721448725102634),(1764,1117024664956977318),(1765,1117005965339402257),(1766,134700376170642),(1767,73752776878049562263527483),(1768,12282380463),(1769,15033327712),(1770,12765628834200420999194),(1771,13355924648408021327914),(1772,139104396099760),(1773,15101288623),(1774,981870491076845706),(1775,128103306305670),(1776,1013430877135913114),(1777,846779546229465235),(1779,139104395952316),(1780,1139547061408899260),(1781,130304745889970),(1782,1089984369185931377),(1783,1090003065044598898),(1784,12953542831),(1785,138554908754131),(1786,1558357077675171866),(1787,8043694750228364476572),(1788,15101190319),(1789,1022430928423936142),(1790,15089733908563463725062),(1791,15385706072536626462780),(1792,1085463728873414798),(1793,102815746990234),(1794,129758144315562),(1795,1094478076094898346),(1796,133603213631623),(1797,1139547061408858300),(1798,102816283967549),(1799,76472860120873839417770122),(1800,7969817682696907849863),(1801,113813010628743),(1802,9187491977930661314694),(1803,9298262511619103187123),(1804,1071959527598186635),(1805,8781474434036232470663),(1806,1071960626908414091),(1807,100617260589203),(1809,1072128011601448465368397119514),(1811,1843407),(1812,1004423126850265222),(1813,19647258430254539801411598),(1814,1099011912291991699),(1815,103366643802259),(1816,67706598154436270779138183),(1817,119857236893723),(1818,10552519480646496944142),(1819,16712106225),(1820,16174817468),(1821,16980517057),(1822,139104933011688),(1823,32342160285471893740584982),(1824,12215058455),(1825,8633913996085943459883),(1826,837755298705260571),(1827,102264782405655),(1828,123154966257689),(1829,27505239328232134907527182),(1830,136355684024416),(1831,1630414672786972714),(1832,16242262122),(1833,32342123247851515010088977),(1834,13825368142),(1835,16242032718),(1836,4908922523547625601238539262361647),(1837,119859855179931),(1838,1504245711217672239),(1840,11806425149670160719904),(1841,1441187618913443865),(1842,1621361843598065703),(1843,1008919572671488015),(1844,2914801762269296590870),(1845,2398328957002045374481),(1846,1982519),(1847,16711065689),(1848,940940824516056648283975024672),(1849,8302030247994227081244),(1850,102266796662923),(1851,138555110088899),(1852,1094478076094898315),(1853,1094480824873967755),(1854,1099011913835569335),(1855,106115489857681),(1856,14630723674),(1857,12214755414),(1858,130307094667439),(1859,130302866497678),(1860,747790746095384406539456872495),(1861,1288055334098911249),(1862,10551947470166701637649),(1863,136355214286934),(1864,122408351372412926619615298),(1865,123617277192009961460531234),(1866,123314898221719753516064834),(1867,91284894117785883143168038),(1868,20771621613004175872298087096181604409),(1869,1139544312226742454),(1870,123315045737123898500644930),(1871,1711436585662906445),(1872,12282175623),(1873,91284746309640615218200616),(1874,122059683405959),(1875,106114617417881),(1876,119852539273243),(1877,8892127876875826151503),(1878,1288072927291637786),(1879,136905574064281),(1880,557120473699127305818548043862),(1881,1121520017038639257),(1882,136900942626902),(1883,136905573138518),(1887,297140974714973508686597079092),(1888,68010268581477917295583377),(1889,131947905597519),(1890,16712081583),(1891,1010195645752699359689353789506),(1892,79172421206095),(1893,1013431976647196829),(1895,173174826385422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85e45486171155 0x864558021009d 0xb3e0ab899f0589 0xc4636f86e11226) (w 0x191c63583d31d7d 0x2cb4257852d0c8a 0x388c39287350ef6 0x55c1888c0504c6)) (q (w 0x2754291889f09aa 0x22b4187886b0b9a 0x177c0108625107a 0x3b0a18fc8a10362) (w 0x223445086590b82 0x9fc2ec4343863e 0x229c20a85970f22 0x1b843ba84130c8e))) (q (q (w 0x3e40e087b2874b 0x90404a8c69031a 0x176474e879100fa 0x228c435840d082a) (w 0x13ac3e884cf0fda 0x23c47558c67027e 0x20f41d286df1226 0x10ba04ac6571d86)) (q (w 0x301413183a58b9e 0xc7c4468343012a 0x6c4456830f0042 0x125a04ac83d1142) (w 0x3b0a1a1c69f0e32 0x228418f888d012a 0x1dd42e7825a812b 0xc3c131833f0dc2)))) (q (q (q (w 0x8445081b1107a 0x842e7842f115a 0x8c411e8590863f 0x35f4539858287a7) (w 0x1b7c510820f0b32 0x115e187826b067e 0x229c22b8ae91149 0x22b4451886b063e)) (q (w 0x201c45081b1107a 0x19b4602431f812a 0xc7c291889f0622 0x8441e88ad061e) (w 0x25440388a10362 0x7c00386a08623 0x242c0cb8251029e 0x259c36f820d11e2))) (q (q (w 0x2fd20a7c33f148a 0x8362ec85db0b6a 0x1fb44358263029d 0x201c188888d012e) (w 0x18942ef81b1012a 0x2284456830f0042 0x25641e8047056a 0x242c0a7ccaf0599)) (q (w 0xcfc4b386df01ea 0x2541d28020863f 0x2284188888d1d86 0xc4610782ee812b) (w 0x113c3b082a90b3e 0x1dd4323864507ae 0x1b7c37083891226 0x1354187833f17ee))))) (q (q (q (q (w 0xbbc0688ba2874b 0x1dd412d43d785e6 0x98c24bc33f0dc2 0x8441e88ad061e) (w 0x16a613b8a588a2b 0x16d6042820b13f1 0x201c04a81f51b4d 0x1f405e4095808e)) (q (w 0x36946b38cb68d8f 0x1be60fa8cbd0592 0x145442a46fd90da 0x1c1652786428a2b) (w 0x21540108515085d 0x33420c8ade8a2b 0x104c17880930122 0x55c49d88ff165a))) (q (q (w 0x25e448988f109aa 0xc3c135833f0dbe 0xc7c6c885e08e33 0x11c41e88ad061e) (w 0x22b42bd8719113e 0x9ac3f6883d1142 0x145642a80950a2a 0x10ba24bc30f092d)) (q (w 0x22b424b857b84c6 0x229422b883d0042 0x20f4451886b0a2a 0x215404a88ad1142) (w 0x2562de88a68043 0x228442a81b10041 0x125e2da82f28043 0xbc228ac1571276)))) (q (q (q (w 0x244c47f85b59402 0x55c19f86df11e2 0x1c666d28d688bc3 0x1d0e0108cb3114d) (w 0x11c43685a90df1 0x1d0e40387431142 0x38f402a83950e21 0x8e46f44763937e)) (q (w 0xbcc59084b0901f 0xcfc36f891312f2 0x227c54e87d1061a 0x133c43689b30e22) (w 0x1694656897c929f 0x203e010897d101e 0x3a520a5c5ab0295 0x1cc436f852d18f2))) (q (q (w 0x194c35c890b099e 0x7ac1058233049a 0x15142d68dc913b2 0x20f43f688a310d6) (w 0x13c453826b1156 0x8442a88a1101e 0xf5a407c8ab0e86 0x1aa436f82df1226)) (q (w 0x1f424adc20f067e 0xc24186865314da 0x21ac2ef85b312b6 0xad443687ed1146) (w 0x13c41e88ab008e 0x98c6ec497d9156 0x25f6452897d1383 0x2806135861712b5)))))) (q (q (q (q (q (w 0x165c3178c8d0ca5 0x1cc436f8d7f0682 0x1ad435c890b14ce 0x1cec35381e51d46) (w 0x177c10786690d32 0xdf41ce83fc8e77 0x194c2a087110b0a 0x2140f585971b92)) (q (w 0x25141268951111a 0x242c5108a190826 0xb7c1a086df0dc6 0x9ac107886d0e76) (w 0xc343e8830b0612 0xad445588a71402 0x228c3f6883d008e 0x22944be804f10d6))) (q (q (w 0x228442a88ab101e 0x188a39dc7430042 0x158433385470bbe 0xbbc0f5801d01a2) (w 0x244c6be824d05e6 0xcfc52286df1216 0x165c58e4623841e 0x15a44e385d3099e)) (q (w 0x28644df8e3d08fa 0x203e184833f0dc6 0x25463e881451079 0xbc42f5861b0dd5) (w 0xccc50f87d112a2 0x244c4bc880f1152 0x20f4184833f0dbe 0x35c4453826b1142)))) (q (q (q (w 0x843a188550e76 0x9ac58589c68bd7 0x37d42c846eb8aea 0x25e4126820b05da) (w 0x1cd439581eb0d76 0x11f41c7852d0aca 0x1f44281889f0c76 0x253c2ba86eb061a)) (q (w 0x17ac2d68653099e 0x229c13588a1107a 0x2154010873b1ae2 0x5341d445eb8e86) (w 0x16142cd84130fa2 0x15a42f485d30666 0x198437f86230dda 0xbbc00e80d10cca))) (q (q (w 0x35f450c824d05e6 0x1b8c48589131442 0xc2419f8a450dbe 0x189415a87ed10d6) (w 0x2294107826b008e 0x244c66c46eb907a 0x9ac19f86df1216 0x55c1d4480f841e)) (q (w 0x1bb437f85e90b0a 0x166c20986650cc2 0xbbc2e9801d01a2 0x35f450c824d05e6) (w 0x15a448589131442 0x291431186df0dc6 0xea6107826b067e 0x7041d98c9512e1))))) (q (q (q (q (w 0x1c44041879107da 0x2fe42538373084a 0x18d431d860d071e 0x21b42b0855f03f2) (w 0x35c445380471142 0xe3c2ba8ba0871f 0x34fc1a0438f90da 0x158648586df0ea6)) (q (w 0x9342cdc1eb1b4d 0x151c1c785970ac2 0xc3418587d10a1e 0x229410786eb0752) (w 0x35c4453826b0bd6 0x21ac3a1873b0c4a 0xad441e87ed1146 0x8442a88a1008e))) (q (q (w 0xea60d888a0871f 0x143e2ba84a50c75 0xe3e42a83a9071d 0x22841c785bd0625) (w 0xe3e28f8b328627 0x17a660282630df1 0x20f428f8515113d 0x244c32c8515808e)) (q (w 0x21b42f486df11e2 0x20f4456830f0626 0x17ae403804710aa 0xcf4105862b0e09) (w 0x25fc3ba86df05e6 0x25c0cb868f11e2 0xe3c446889f02ae 0x20f4187831316ba)))) (q (q (q (w 0x174a1c7c54510aa 0x3a242cb86430c4e 0x1b8c48587751432 0x9ac60286df0dc2) (w 0x20f4187838f114e 0x3aa21c7c8ab10aa 0x28fc4ad46238a3e 0x1fb4451886b0b2e)) (q (w 0x20f41878047056a 0x188c32c462b90aa 0x35fa330c313107a 0x99452e87730bfa) (w 0xbcc63686d31226 0x18ac330820f061e 0xe3c4528a01114e 0x1fb4451886b0bbe))) (q (q (w 0x20f41878047056a 0x22b42f588ab10aa 0x14f21c7c8ab009e 0x2c522f5cb3d0eee) (w 0x1b7c47889130a2a 0xc3c189886d0bd2 0x11c42a883d115a 0x17f604b893a8a2b)) (q (w 0x21b42b88bf10c75 0xe3e1c783130c57 0x14843118ead1119 0x301436f88f10cb2) (w 0x20f41c788a704d6 0x201c456831310aa 0x13846ad438f8a2a 0x244c24b81968a2b))))))) (q (q (q (q (q (q (w 0x125e023883d11e2 0x21b424b86df0bd1 0x125e41e830f008e 0x201c1078097156d) (w 0x1484311888d092e 0x22b418783130cb2 0xe3c4528855107a 0x165c7278bd6871f)) (q (w 0x13dc55386530c1a 0x16c454489e2892f 0x32f440345e990da 0x24ec47f809701ea) (w 0x227c446804711e2 0x1bf40234661907a 0x9ac6ec88a68dd7 0xcfc13186eb100e))) (q (q (w 0x215433086df071e 0x1964189851f0a42 0x1bae1058e008cc3 0x14343298e85008d) (w 0x215441e830d0fa2 0x1984184838f0626 0xe8c53146ed8cb2 0x2ad4657814a8dfb)) (q (w 0x299c35b86fd114a 0x65c454868f0d26 0x1bb440380970c2e 0x1f4428686530b2e) (w 0x1984184830d1b9e 0xe3c42a886d1156 0x227c290888d0c46 0x20f418986590a3e)))) (q (q (q (w 0x18ec3068bf48297 0x21b42d88a890c6e 0x9440f7859a8cc3 0x1b44453826b067e) (w 0x1a4c35b8855008e 0x25c0cb88f10dbe 0xc4c3118521111a 0x201c1c7814b107a)) (q (w 0x2a422cdc6590dda 0x9ac2d585d31512 0x198437e88a7114a 0x299c50c859b0b2e) (w 0x25c0cb868f0d26 0x22340a586ed100e 0x147c2908623113e 0x215441e886d0cb2))) (q (q (w 0x14da0a5c38f0626 0x2804452438f94b6 0x21ac2e585c3100e 0x11c15a87ed1146) (w 0x16f4453883d061e 0x22b445588550296 0x19860ab8c6c8b37 0x25c17989811275)) (q (w 0x2234452820f02ae 0x17042df85bb100e 0x2a2429c45bf861e 0x19841078a988ddb) (w 0x229c2e5880704d6 0x22b40a5889f0b7e 0xb322dfc855107a 0x19860cc81eb01ea))))) (q (q (q (q (w 0x1b02382c5bd0295 0x2b5417880cd0bc6 0xf541c584ef028a 0x29e432185d308a6) (w 0x23c448987751432 0x301436f86e10dc6 0x11c15a88a310d6 0x12a4312830f0a4e)) (q (w 0x16fc2e188a50b32 0x2154189814b0b36 0x1c1445388ad107a 0x9ac2e588068b37) (w 0x21542cd814b0b7f 0x392a2cdc705114e 0x83c2e4888d012e 0x172c40385c3114a))) (q (q (w 0x1c1644f814b107a 0x25239dc5cb0295 0x1cec04ac80704d6 0x1c16382814b10aa) (w 0x160a04ac5cb0129 0x28844a2874387e2 0x19741a086df1216 0xc2418586530b2e)) (q (w 0x83c2e4888d1402 0x16f445385c3114a 0x228c43585cb100e 0x11c15a883d0fda) (w 0xc4c38284f70296 0x197642a88ab0b36 0x19723bbc1cf0a75 0x2560a58855012a)))) (q (q (q (w 0x125a32ec5c30295 0x1ad418481ef14ce 0x223404b8945148a 0x1974452820f0b92) (w 0x215441e873b100e 0x166c0a586570626 0x14da0f7c0950e0a 0x17a42ee864d0c62)) (q (w 0x16fc45344978cae 0x2540f78263092e 0xc4c42a870509ee 0xc4a04ac59b0296) (w 0x9fc37c414b93ba 0x1764656804e83df 0xbca24bc8ab0b4e 0x166e10789451492))) (q (q (w 0x201c04b8497114a 0x21b42518acf03de 0x2234456830f008e 0x1ecc41e86230296) (w 0x21540d687910352 0x15ca0a5c313012a 0x141c2858373050a 0x1f443c8814b0a7e)) (q (w 0x21b432c81a3035a 0x215404a819d0626 0x125e28f87468297 0x67443685eb1611) (w 0x1abc40345bf84c6 0x2b3c2d381ef114a 0x227c023883d10da 0x165c42a8095092e)))))) (q (q (q (q (q (w 0xdca0f7c3130bb2 0x14fc283850b0ae6 0x1f443c887b303de 0x22340d181ad0352) (w 0x98c2df85210c46 0x21b4456830f0296 0xc4c04a819d107a 0x16c4607414b90aa)) (q (w 0x1ecc286853f159e 0x52c0d181a90fa2 0x674189885510da 0x2c2404a414b812a) (w 0x3944b841ef8626 0x4c404c82cb1d62 0x30405e8039025a 0x14fc567807f04ee))) (q (q (w 0x674023849790da 0x6b43c881a30fa2 0x25418981a90f66 0x18c1e945a790aa) (w 0x17766e280ab0b7f 0x2e411c81310321 0x3ac22eec5dd0bd3 0x4b409880ab00be)) (q (w 0x177406080bd0072 0x229429f8acf00fe 0x21b42d388070e02 0x22b4187819d008e) (w 0x147c44f883d0c46 0x52c4538521111a 0x6b43c881a30fa2 0xc4c32c81a90f66)))) (q (q (q (w 0x22922d3c855012a 0x1dbc2a285410ad6 0x22ac30a86171152 0x22b43f688a310d6) (w 0x3042df80b88ad7 0x60c08688a512e2 0x4f409d859901da 0x22b4187856b199a)) (q (w 0x52c453851f107a 0x142c2838373007a 0x14bc0d6879110da 0x1f440d487b30b4e) (w 0x215418986590346 0x15ae0238095033a 0x98c06081830279 0x142c1b9803d0ad6))) (q (q (w 0x1ecc2d3852f0a0e 0x6b40d487d10f22 0x215443686590346 0x15ae04a819d0626) (w 0x330c4bf85971955 0x83c4a283a30d6a 0x201c04b8c11114a 0x6741898047092e)) (q (w 0x68c3e8883d111a 0x6a43d981ad0f22 0x201c1358855012a 0x1f443c887b3092e) (w 0x227c0d181ad0352 0x7bc28f85210c46 0xc4c42a8047107a 0x52c4538095033a))))) (q (q (q (q (w 0x68c3e8414b8ad6 0x21542b5814b0a1a 0x1d1a0a5c0950626 0x25442a814b0cae) (w 0x13545558e8c812b 0xf7c024867a8297 0xbcc32380f701f2 0x19cc3ba8ad502ee)) (q (w 0x1cd439686970d16 0xd1a024c145062a 0xc4e04a81ef865e 0x237a1efc4851b95) (w 0xa5c24bc6190c3a 0x238c26a88b88ad7 0x16fe26a8aaa8b4f 0x2e4a2eec26914a1))) (q (q (w 0x380a2f5c8250a46 0x188e0cb813f0436 0x26142ec81f31ad5 0x14b421284d5116a) (w 0x150c31188f10e56 0x7ac125464d942a 0xc14166820b0497 0x664184813f01ea)) (q (w 0x1aec34b833f032e 0x19ee134865d8dce 0x1d9a326c64d01aa 0x20542a1825f03e6) (w 0x1cd432680850116 0x149445c84d50a5a 0x148c6e54543942a 0x186443185430c9b)))) (q (q (q (w 0x340f987188a87 0x150e2a189a08d5f 0x109426a82791169 0x89c5ea47018a5a) (w 0x1cee30e87368e0b 0xa5c12a82cd021a 0x205650a8303060a 0xb3414b81f30e6d)) (q (w 0x12bc07a84310596 0x135440a813f032a 0x9e444b4815942a 0x109438084150a46) (w 0x26142918a0a8e03 0x1c143118815011a 0x25e411c892d142a 0x1c0439a872b0d2e))) (q (q (w 0x1c060ae8e028c47 0x188c4c48815844e 0x22e2311ca15125a 0x256e26a894f8c32) (w 0x226a4bec2311c05 0x256c2918a018c32 0x197439a852d082a 0x188c06a82630116)) (q (w 0x218a2a1c9a10a86 0x150e2a186238c32 0x1abc40ac8150ecd 0x165c30e82b2942f) (w 0x109446d841b0bb2 0x221424188b909aa 0x19343bd8485119a 0x354134808b0cba)))))))) (q (q (q (q (q (q (q (w 0x205250bc485142e 0x2cea40aca15125a 0x382446f897d0862 0x25f60ae897c925b) (w 0x22e44ad892d0ece 0x98c32e8725142a 0x218c40a80d50116 0x238c50b864d102b)) (q (w 0x28542a1848510c6 0x19360ce81db1282 0x1934496c6190f3d 0x256e21288dc8c9b) (w 0x380c51fc235031d 0xf7c2964a49864e 0x293e20c876087bf 0x94a1ecc3d9122d))) (q (q (w 0x82c498c1991262 0xb2c18381eb01ea 0x8dc1824a518592 0x125a52dc24114b3) (w 0x356c3474a63969a 0x3d40b281951172 0xa5c70482cb002a 0x298c24b813f110e)) (q (w 0x238c3ee84eb0636 0x28540e0819d0c32 0x29b603383fc94c7 0x19344a08a630c45) (w 0x298e0458a128c9b 0x349a539c3270605 0x23cc0cb4a9183ea 0x193632689b69533)))) (q (q (q (w 0x39c22f5c5eb0f09 0x23c4395868f0eea 0x33ac2918792953b 0x106c37a4aa78116) (w 0x3a7255ac48308fe 0x1bd256fc52d0842 0x120c23f8e9d1d3e 0x2c26137834095d3)) (q (w 0x2b74296847715f9 0x11b423884f495fb 0x2cce26a8b2195fa 0x2cee09f81611a02) (w 0x2cf631d857118a9 0xc1459e812f147d 0x28fe0e08785064e 0x17ae31084a90bd5))) (q (q (w 0x6743108b3b147d 0x35251fc9af0c9a 0x1cda5b7c0f5197a 0xa5c5c5c61d1d42) (w 0x2e2a5d0ca151727 0x2cbc5e0c6dd1566 0x2e8416582c9021a 0x29225d0ca1502ba)) (q (w 0x63a5e6c637025e 0x29225eac30500b6 0x29cc5e68e1701de 0x28fc5d0c64d1742) (w 0x2f367048b8a947f 0x326a5f8c08b12cd 0x16bc2c84bf58a8a 0x30de5b28c58982b))))) (q (q (q (q (w 0x20ba61dc41311b1 0x652633c6210c3a 0x2bf418d8471153a 0x31e63108d010f8a) (w 0xf62646c31b0f9d 0xcf40bb82ad0406 0xf661848175067e 0x83406a826b11b9)) (q (w 0xc2419f82390fc2 0x19a45744cab8602 0x1a3c3ba86410a9a 0x14b423e86370bf6) (w 0x31e2574c8f10e56 0x1f142758825028e 0x148c61b882098f3 0x1f1418d84eb18f2))) (q (q (w 0x17bc2f88cfc986f 0x32be3108c3698f3 0x26bc51f864d033a 0x334630e87da9967) (w 0x3366184831b1c0e 0xcfc23e8dff0dc1 0x2bf445b4d3f98b6 0xb2c14b861d08e2)) (q (w 0x336454e819501ea 0x148c50e816900ca 0x2f343b24cd9827e 0x2e4c1654bcd942a) (w 0x285454e819501ea 0x2f3418d84eb027e 0x285466c852502ca 0x33425e6c19d1727)))) (q (q (q (w 0xc2418d8303052e 0x351e5b288d899b3 0x11a400a80391c21 0x285431b8e1706d6) (w 0x6542388afc9aaf 0x2a7430e88b7028e 0x148c50e8cd919a2 0x33665e68b4d033a)) (q (w 0x351a6b3c31b19a1 0x67430e88990826 0x351c2758cd09a8f 0x2f345a68cd91ace) (w 0x336630e88e0979b 0x1944c44d47852e 0x28541658301021a 0x111424183d89acf))) (q (q (w 0x1cac6558a1d0a5a 0x440b286870dbe 0x6544c4868f11e2 0x359c07a810d05f6) (w 0x222450a819d0596 0x4fc3ef87f9119e 0xbee5e68d47179a 0x2f3417d8b4d19b1)) (q (w 0xbee3268a3f1966 0xa5c4e743d9934a 0x262c0ae8a48947f 0x28541658123021a) (w 0xbec1ec81db147e 0x1947068a9c8247 0x43409f898b032a 0x28fc1658b4f01ea)))))) (q (q (q (q (q (w 0x1f242758a15033a 0x48c51fc8650382 0x48e32682fb07b2 0x2fc217dc0a504c1) (w 0x188441343d984d2 0x230a5f8c1231493 0x277c6ad8b9b0862 0x38dc46044318d1e)) (q (w 0x32ce14b89d09957 0x2e860ed8ba117e1 0x5943ba8a1d0c89 0x18dc4c6868f0bf6) (w 0x4ac086813f032a 0x32cc1658b4f01ea 0x1f5418d8a15033a 0x2e8446388590382))) (q (q (w 0x48e5f8864d0246 0x1a3c23689df1735 0x2aa40a38ca715fa 0x26bc3108d010f8a) (w 0x7346f885eb143a 0x329a326c19d0386 0x2aa4412852d121a 0x1e7a4dac9b50f8a)) (q (w 0x2e861ef852d090a 0x2fc66df84eb1b79 0x22da6a3c5711059 0x187446c4d678c3a) (w 0x35ae30e879c9ad3 0xa5c2128ccf1ad1 0x30d41188a969ae3 0xa5c6b88d6a9afb)))) (q (q (q (w 0x193632689c3039a 0x1e726b8c27501a9 0x48a6c8c899082a 0x51c556464d8c9a) (w 0x36ee3268a48955b 0x19346dd8cb31385 0x2b2c0cc41238246 0x93c35b86930e5e)) (q (w 0x354045864d84d2 0x36ee267820b0436 0x36ec6e5c6210f09 0x5e4182819d134a) (w 0x269609181db0302 0x22e26ddc41b1471 0x14b41ef84850a46 0x188461b881a87bf))) (q (q (w 0x26bc4d281c1033a 0x5e418149a59282 0x12dc5a74dcf8302 0x29d26f2cdcf0a2e) (w 0x119470b4df58bb2 0xa5c1108b8a9bff 0x60418289a5052a 0x150a0c0c12302f2)) (q (w 0x148c5d04e01890a 0x285c32e88150e6a 0x12143cf808b04d2 0x1e8470088e2902b) (w 0x26945e68a3e942f 0x269414b8cd903b6 0x15ac4d241818302 0x6060918de50302))))) (q (q (q (q (w 0x70c28b84b71af9 0x209a0c0c1230302 0x37940c086211966 0x118c31b41238246) (w 0x36c078829f0c12 0x20b206dc235031e 0xe5425341818c42 0x269631b863508be)) (q (w 0xc1251fc12303b9 0xbf406d4b3b9676 0x2e86091819d1676 0x88400a809f1c25) (w 0xa6c1b483e1179b 0x269423286130a26 0x26bc1938ba11676 0x148c51f8123033a))) (q (q (w 0x86c13b825c8537 0x1e9a59dc0a1147f 0x341484ba18c42 0x184c2f68621193e) (w 0x36c4d2850109fa 0x14940b083050442 0x1ec206dc1230536 0xc9c06d42919b3e)) (q (w 0x379610d830481b7 0x36c193852502c2 0x76206dc9410536 0x385a06dc0db0246) (w 0x15c471b863b08c2 0x380616c8c768537 0x28fc04e810f1979 0xb740f4409d852a)))) (q (q (q (w 0x2f1c63b83411c1b 0x1a5c3ba8c6b0332 0x54439a872d0dce 0x135457e80fd0a5a) (w 0x1fd44408523116e 0x236263bc61d1196 0x384614b84130536 0x3f4709c0970331)) (q (w 0x31dc70888989c43 0x23844e7819d01aa 0x77263bc2970c3a 0x36743de8c77013a) (w 0x48c06d82970c3a 0x27606d8297092e 0x5640bc8055053d 0x8dc32940db8656))) (q (q (w 0x11f44df8c6683bb 0x31de32b8123053f 0x354a708c6070edd 0x152662c055198a) (w 0x18742968861099e 0x22c48d88f10e56 0x67419581c10f12 0x2c3c26b8aaa9c47)) (q (w 0x215c71187c9161f 0x1932711c19d1036 0x1e14554820b099e 0x70406d830500aa) (w 0x36e06a819d0656 0x1f1426b814715f9 0x319c68080db0c9b 0x67463b8e230c42))))))) (q (q (q (q (q (q (w 0x195c09180d50a46 0x77418040db9492 0xcac63bcdcf15fb 0x340432688269b9f) (w 0x36c6e7829f0c42 0x195c0918523033a 0xa7e110830481b7 0x193650a8b8b02ba)) (q (w 0xcac06d8e23852e 0xcac63b86570246 0x1642712c6570246 0x195c11185ad1bee) (w 0xa146ec4e4f8a46 0x39c60a38b209cbf 0x1f6c45b8e8989ae 0x148c0ce861d1186))) (q (q (w 0x3a5606d82971c4a 0x335274fc3291389 0x389474a8e9f02d2 0x48c29180db142a) (w 0xaec12840db8cae 0x286c2f68be899ab 0x195c4f58e370c76 0x229a712c425114e)) (q (w 0x389671284250536 0x1c4432985b3145d 0x1e44712832b0a1e 0x28aa517c86d0382) (w 0x65415e88f91cde 0x51c45084d7153a 0x34fa515c7d10636 0x34fe14d88a704d6)))) (q (q (q (w 0x22b418d8a2b1046 0x1f4426b8855033a 0x3896291889f1142 0x26fc24e83291989) (w 0x3a5641185231cda 0x12bc29684470685 0x23c420f89df0e56 0x4e407a81950d1e)) (q (w 0xf845e68245016a 0xf342db80810ca6 0x18345a383730652 0x18940ce81170c6e) (w 0x135c43688a310d6 0x227c14a87d1028e 0x19fa040c50f0a46 0x24405ac1090cbe))) (q (q (w 0x1a5c32e81950126 0x14b456e8735086a 0x45c135808108fa 0x22a415a814709ae) (w 0x1fb4291889f0fa2 0x20614b819d10d6 0xd0e453828516e9 0x76c7128e950102)) (q (w 0x228442a80d5145e 0x1adc125408181b6 0x65c1c186930aca 0x4fc0ac820b002a) (w 0xc241818301138a 0x109445389eb16ca 0x7043c882690116 0x1354436819d0cae))))) (q (q (q (q (w 0x6745158523113e 0x148c44f88551142 0x28be09f8b4e8497 0x27141848a9d032a) (w 0xb2c5a280f512e2 0x13541258823142a 0x227c06a819d115a 0x20406d88a10a46)) (q (w 0x17dc7168c868497 0x148c7368607137e 0x3a7c4b84b759046 0x92c5ba8a15168a) (w 0x7a2040c0db0102 0x2c3a06dc2df05b6 0x2044a0424b890a 0x236c2d288d496eb))) (q (q (w 0x2042b58b74979b 0x37ae1948dea96eb 0x253a712c3291c9d 0x1f72716c0810a46) (w 0x2ab2727c19d1d12 0x18647274aad89ae 0x2045ba8e2d1b9e 0x2044db86570246)) (q (w 0x12342488dba96eb 0x1cc40cb852d02aa 0x1b9408180ff11e2 0x22c2ee8e6b0dbe) (w 0x13e14b804e8bbb 0xc243598c2b0601 0x14b402786290c5e 0x9a4045867b0e6a)))) (q (q (q (w 0x18a2317c8ad09aa 0x7043e886b38636 0x13544a1862f0f22 0x22ac42a819d115a) (w 0x36ee20c8a389857 0x31da6e7c0811285 0xcac30b88a9052e 0x227c61588ab03b6)) (q (w 0x2045ba88a10a46 0x3612615cdcf01aa 0xc240bb833f00da 0x271404d86870dbe) (w 0x6544b8868f11e2 0x3d4094810d0216 0x1f440a384d7033a 0xb2c291889f0382))) (q (q (w 0x30ac30b88a9052e 0x228442a88ab1b9e 0x772036c08116ea 0x20663d85030656) (w 0xc12094c30900a9 0xca411b8b95096e 0x302a5bac60702ef 0x32fa605c329046e)) (q (w 0x302a615c00d06ae 0x149432b812316ea 0x17cc1ae8bfa96eb 0x31de1948d529817) (w 0x195c0918b7518ce 0x37ac0914b7580da 0xc0a6c2cb750cae 0x2c726e7c653096e)))))) (q (q (q (q (q (w 0x319c6e0c6071b82 0x48c2928b751b0a 0x2f6a5bac06d0cae 0xca452c4bdb8652) (w 0x9a40478a4494b3 0x8c4306820c9b0b 0x195c19483051862 0x38b61948de69863)) (q (w 0x236a618cc31096e 0x2dd44a04e4f8826 0x1a42c48bb896eb 0x1543298a690996) (w 0x140c19581610ca2 0x187444c4a6998f6 0x5947038b8a9773 0x31ee50a8a59046e))) (q (q (w 0x88465b4ea98652 0xdcc01e8139021a 0x445c5413997f6 0x119418280f30272) (w 0x354c6e784b709fe 0x285453486530c9e 0x195c1e085908273 0x3aa419481389b9f)) (q (w 0x2dd450a8a6903b6 0x1b432b81230a4a 0xa5c52c8e0a9d53 0x149252cc3290606) (w 0x371405d4eab80da 0x18441b580150072 0x8dc121823d1c0e 0x5943298651142a)))) (q (q (q (w 0x15ac1814eb1896e 0x25c5284eb19d62 0x48c1948eb09d73 0x3aa404081db0cae) (w 0x2dd475586570246 0x2dd60b085248103 0x3ca754c26b1a1d 0x2ea755c0d908d2)) (q (w 0x2a740cb4eb18472 0x237426a88b49d77 0x1e8426a87929d7b 0x204036828c9d7f) (w 0x3b4618d8a9c9d9b 0x942769c469168d 0x3b5636f890b0586 0x3b5e3ec831b11b9))) (q (q (w 0x3b663ec81471169 0x1a5c51382b904a1 0xae613486e70d76 0x316a2d0c5a10c75) (w 0x22b42d0847d0cda 0x168642a888d0fa2 0x1b476681c11142 0x1772336c0d50102)) (q (w 0x101c51c45dd85ae 0x6640a081430206 0x123424888f1032e 0x25c56188f90dbe) (w 0x22b445589ad0fa2 0x1fb442a888d1046 0x7044e5886b1146 0x1b40ce866d051a))))) (q (q (q (q (w 0x1b7a081c0d50102 0x21b4618428d9252 0x2234292866d9d86 0x26b632b8e5e9253) (w 0x24ba067c0cf194d 0x22824e5c26b19aa 0xa341a04cd59252 0x397e2038ec6851b)) (q (w 0x65c206852d1bfa 0x1b7c37288f10e62 0x13a427286f49d8f 0x13a672f852c89cb) (w 0x139272fc6571bb1 0x33544a14edb881a 0x40e040806d0206 0x229c2bd858718b5))) (q (q (w 0x1f4442a88ad0826 0x2234292866d0382 0x3b34040806d1142 0x1cd465882cc8b0f) (w 0xc6c27586288cdb 0x13a2314c8ab115a 0x19743348735081a 0xc2418b828d05be)) (q (w 0x7c12844e9812e 0x259c36f8ec71216 0x13a604b84e9067e 0x9ac4d6c9ad114d) (w 0x21ac0ce84e91963 0x7043e887ed1146 0x19a476d44e981aa 0xc2418b828d05be)))) (q (q (q (w 0x199c2724cd5812e 0x10340658143003e 0x23c4485819704a2 0x335419f89670dbe) (w 0x18a42748cb1012e 0x22ac76681c10fa2 0x1fb44508855111a 0x1b40ce886b1146)) (q (w 0x161c04080d50206 0x20634b8ca680db 0x40e3e986b31175 0x13a6187810707b1) (w 0x20fc41287931176 0x232443e83a48b0f 0xe9642388e911ba 0x209c3ca84e91081))) (q (q (w 0x55c59044e9918e 0x32c631088188d67 0x32c435984d5135d 0x6742c384e9135f) (w 0x161e291806d01aa 0x20aa66ac5231a01 0x1e142c982691ca6 0x3354658862118ce)) (q (w 0x674763c09501aa 0x161e03680950b0e 0x1f1c423831b16c9 0x1acc6804ecd909a) (w 0x18843e24edd9962 0x340435984d71dbf 0x25452485231962 0x6742c381c11dc3))))))))) (q (q (q (q (q (q (q (q (w 0x17ac292458780da 0x3182274c09509d2 0x318604a8a490c42 0x3182771c5eb1491) (w 0x20ca630c06d0b0e 0x234261bc621186e 0x203446c4ee59592 0x18741078ee50b26)) (q (w 0xcfc131826b05e6 0x1a3c478897f0dbe 0x25c1868145032e 0x32c431088210f8a) (w 0x70406a819d186e 0x2542c38c611492 0xb5c735458780da 0x2c82406c8b90f26))) (q (q (w 0x252630c15709ae 0x161c4a04ee59282 0x161e4d3806d012a 0x284c18c81ff15d1) (w 0x9a41ec8e6b0332 0x19b45654ae98116 0x9a426a8ae901ea 0x305c3b7466d8116)) (q (w 0x26fc71e812b093a 0x2124336884d0c0e 0x674291883f0c3a 0x1e1c41b87e5012a) (w 0x161c06a87871a5e 0x39c43e34ae980da 0x34f669e8e709a5f 0x2540ce8523107e)))) (q (q (q (w 0x30fc5794ee78f8e 0x25c12886b90ce2 0x211a579c47f0906 0x7ac579826b0ae2) (w 0x11f431d89bf1b4e 0x210c41b87e501aa 0x30fc76d852c95e7 0x1a5276dc6710e62)) (q (w 0xd04128831703fe 0x3ba635c86e5067e 0x213427584131d99 0x9ac4234ecd8f8e) (w 0x181c76d8e371dd2 0x18744248ecd15e6 0x1f1c773883b012e 0x20dc4218ae90382))) (q (q (w 0x3540ce81170fca 0x189415a806d012a 0xd5c5fd4ae98b0e 0x2fce46b890917e6) (w 0x2a9c766cebf0d65 0x3b343c94ee78116 0x2d842a28bf29d9b 0x109447083a513ca)) (q (w 0x22ec72988d70c3a 0x3b34134831f061e 0x148c31280d51dce 0xc2402a8d6a874b) (w 0x344c3ce49e58bc2 0x133c4f28a750c3a 0x6740458aa70d66 0xd743b749e581aa))))) (q (q (q (q (w 0x26fc3038763093a 0x194c2d288d897e7 0x1acc72c84cf084a 0x18745f988b70f3a) (w 0x29d2689c31f0612 0x344c6b5c2631cbe 0x6740ed83a513ca 0x161c036809501aa)) (q (w 0x2b524f2c52315d2 0x344e54e828b126e 0x21bc3e988bb018a 0x27f435988b10fde) (w 0x16d456a4e59943a 0xcfc36f88f11226 0x3bb60a28eeb861a 0x98c1358ac91169))) (q (q (w 0x1f4c776852301aa 0x1546684eed8a46 0x1f62777c5e10612 0x3bbc131826b1592) (w 0x3bb435984cf09ae 0x27940e08e591ddb 0x25406a819d0a46 0x2796574858700da)) (q (w 0x67418f830f1b79 0x2b2453a4dbd99d6 0x2b526decdbd04c6 0x23c439884eb1596) (w 0x1b7c372889d0f9e 0x27f418f833f012e 0x225c2758c289ddf 0x3bc632b889d0f9e)))) (q (q (q (w 0x237467b84eb1d75 0x98c4fe8ac90fb2 0x3bbc1358ef1012e 0x6746de81c11d77) (w 0x1546c84dbd81aa 0x33ac18f861d0612 0x6740ed85031ad6 0x27946de80d50a4a)) (q (w 0x1b404a858715d2 0x1f3c67a8eea9ad7 0x12d427f8c0a9dd7 0x27fc02a89bf0c0e) (w 0x25c18f861d0612 0x2b2444b4c0b9dd6 0x3bae1358263012e 0x2364468854513ad))) (q (q (w 0xbc430e820f0516 0x65c347897f05e6 0x2b243ec8cf7061a 0x98c1358eeb01aa) (w 0x35ac0e08c0b9816 0x6744f285251b7a 0x161c036809501aa 0x5343e749e595d2)) (q (w 0x2b244604ae9911e 0x17846b5c26304d6 0x674463830f1b7b 0x230a775c523115e) (w 0x178430e830917e6 0x6743ca81db04d2 0x37644604eef915e 0xc342f0826304d6)))))) (q (q (q (q (q (w 0x3bac77781c10faa 0x67432b8523115e 0x21042c3809501aa 0x1a52775c06d13ca) (w 0x1b7c178833d0546 0x65c34788f112fe 0x1e540e087d5028a 0xc3c18f826904ca)) (q (w 0x22f415a819d022e 0x1d8c4614eef8fe2 0x9a418f861d0612 0x21d40ce879503b6) (w 0xc346b5831e9de3 0x231c77881c10faa 0x3bac44880971dde 0x189404a80d5033a))) (q (q (w 0x1b44f288410b0e 0x279403689ba93cb 0xb7c26889169dd7 0x108420d8a270a5a) (w 0x24ec47886df0e56 0x238c45d87a1090a 0xc2c44488cf0ff2 0x121456f4917861e)) (q (w 0x1fbc43788bb18d2 0x65c45c87931162 0x1b944788731127a 0x259c19f81050dbe) (w 0x3b347738269122e 0x40e08188b8922f 0x245c0e08d4d0d66 0x18644954917833a)))) (q (q (q (w 0x1e7c4788e8c9257 0x31a619f86190dbe 0x18643cf8e531799 0x31a4184892b0ca6) (w 0x24ae4a786b3099e 0x24ae49582691259 0x135c634c6190fb9 0x24ac0e0894f0d66)) (q (w 0x3540ce8eeb122e 0x148c4f2806d012a 0x14b248bc9e5136e 0xb3427280f5121e) (w 0xc5c16f81eb0cd2 0x243e19f834104a2 0x2352495c6191a95 0x24ac04a4d4b8c32))) (q (q (w 0x24ae03689e5122e 0x31a2773c30d18d1 0x1b7c4788197028a 0x25c5004eeb867e) (w 0x3bae7738eeb1ddf 0xcf450282a305e1 0x1a3c478897f0dbe 0x18643ee8145032e)) (q (w 0x3bac1328ee71dde 0x45c4dd892b0382 0x1b404a80d5033a 0x245c4f28587056a) (w 0x2d8248bc9e5136e 0x159a495c2cb0256 0x7ac2a28c6307ea 0x93c12889cf0416))))) (q (q (q (q (w 0x22c32b894510ba 0x215c74686930d6e 0x2d821fac19d0a46 0x83c42e8cdf17f6) (w 0x24ac14582f50416 0x1a3c4bf83f511d2 0x67432b87891d1a 0x148c42b815710a2)) (q (w 0x24ae062886487eb 0xfd40e08c610f91 0xfd60ce852310ae 0x4ac14589bf1255) (w 0x21840f582cd0592 0x1f9c42d861d04a2 0x65c34986b7109e 0x217a3f3c19d028a))) (q (q (w 0x1f9c13184131592 0x343c69181c10f92 0x25406a83f510a6 0x245c41a88590b0e) (w 0x245c04a862300da 0xe8c3cc406d80da 0x161e1318ac887eb 0x1b5419f824905e5)) (q (w 0x1adc0a742498dca 0x271436e414f8d26 0x1f9e14b8e091692 0xaac15d88290d29) (w 0x289c19f81df03fe 0x23c435b86df04a2 0x9a431281b10d26 0x41c412485b8116)))) (q (q (q (w 0x2b7c4194917913e 0x319c238873117e6 0xc14105824f0d72 0x199c414813f04d2) (w 0x245c08280cb02aa 0x41c40e87e3032e 0x6c408b885b0332 0xa320aac3270116)) (q (w 0x96a495c1b1057a 0xc2419588ad084a 0x208c15c877b1256 0x216c0cc826902aa) (w 0x5560d8808b022e 0x55412dcdcb0f21 0x1f9c6b3415581aa 0xc7a42dc89f142a))) (q (q (w 0x22c134892b8362 0x2b7e4f58b0a93cb 0x2c2e26a84250a5a 0x194c2d98999114d) (w 0x143c58588ad0e22 0x1f9c42d864d10da 0x19ec39a89e50612 0x216e50a81b10116)) (q (w 0x1e4450a87e70c99 0x1b40aa885b064e 0x20320aac52301aa 0x20360d88825122e) (w 0x150c50b84d51029 0x253c0d88657142a 0x28543f384968a87 0x3544a185430656))))))) (q (q (q (q (q (q (w 0x22a450a87e68a87 0x22ac31786170656 0x250c0d88543113e 0x24b43c8454381aa) (w 0x148c0aa85430c5f 0xa5c184864c82ab 0x22340d88a5113ca 0x1e3c2f580d502c2)) (q (w 0x554292888d19d6 0x23c4653415581aa 0x289c08386df0f8a 0x150e04581b11cd6) (w 0x1394379847f0a59 0x19a40f4841b0842 0x1cd440ac31705a6 0x245c15c83d91cd6))) (q (q (w 0x1fbc43787d3104a 0xae604581b11162 0x216e7748671194d 0x6c441487e30f8a) (w 0x9a404582b90c42 0x18940aa80d5022e 0x22b215ccdcb0a46 0x1b7c19f831b1d2a)) (q (w 0x9a40458ca711e2 0xae43c8889f0fa2 0x5540d880d50a46 0x39ac39588148573) (w 0x246c08388f107b2 0x33ac3c787cf1042 0x223443387eb1126 0x135c4da48158362)))) (q (q (q (w 0x19a455a49178f8a 0x23343fb87dd161e 0xb5c16982d1110a 0x1772168c1b10a86) (w 0x1fb445587d109ae 0x6c4168886b1146 0x1e7c125878085a3 0x203448b82d10f22)) (q (w 0x35440a85230572 0xda125c1550362 0x2cc33b8421040e 0x5bc0a181050cbe) (w 0x65c0cc828d0282 0x279433e86710612 0x21bc3e980379dd2 0x6c408b88b10fde))) (q (q (w 0x22c1348523056a 0x216a059c62501aa 0x18743fa87db1196 0x2cc4f283090fce) (w 0x9a429182b5022e 0x18940d880d50116 0x216c3e840b3942a 0x2cc45187ed113e)) (q (w 0x148c15a81170c4a 0x6c406a808b04d2 0x1adc36f890e8167 0x139461f869311e2) (w 0x5061ef84850842 0x1fbc43787d31172 0x22c13481b11162 0x1fdc774414381aa))))) (q (q (q (q (w 0x14b43388485119a 0x50c63484d7194e 0x9a429182b5022e 0x354045867b0e6a) (w 0x36c51341438362 0x123420d86df0de6 0x329c29688f10922 0x227c45587d109ae)) (q (w 0x50c43588a30fda 0x22c33d87350166 0x2ce29181b101aa 0x181c4df8c871cf9) (w 0x1e4c744878081b7 0x6c429180b30f22 0x45c31280368167 0x1fac433888d056a))) (q (q (w 0x6c406a82691126 0xdc0a0889a806f 0x12a4134867b0e6a 0x224c675878f0f9e) (w 0x149444688670fd6 0x3540aa824b0166 0xd5c2af40378362 0x182453240b386ba)) (q (w 0x2f642a28cfd0956 0xa1436341418cae 0xaac0ff82e48287 0x5be219847a82ab) (w 0x107c20c871306f6 0x81e26a852d0e56 0x120c23f84191371 0x196c33386fb040e)))) (q (q (q (w 0x20a426a8b2102a2 0x244049881d0fc6 0x3a1c6a9420781aa 0x6c410388330656) (w 0x214633862119aa 0x2ebc02a8832840f 0x20b2125c4cf09aa 0x2140c98143040e)) (q (w 0x1884633824b1642 0x259a103c1b119aa 0x9ac4978a1302aa 0x1a7c366870f084e) (w 0x11b425683cf0de6 0x1cac296848308fe 0x1a3c47889df0dbe 0xae631081b10332))) (q (q (w 0x24bc1288155067d 0x296c368415584d6 0x1b9c35d8155105a 0x2b2c63787350d9a) (w 0x4fc10382b9020a 0x1f8c40e824b1642 0x33543108c671052 0x2b40d880d5022e)) (q (w 0x1b0c0ca41558c4a 0x2da103c8230c3e 0x88411880150072 0xc9c03e83051922) (w 0x81c45242b990da 0xc245f988ad0282 0x65447886df067e 0x9ac291889f0362)))))) (q (q (q (q (q (w 0xae409f8143114e 0x21441180d51cda 0xe840a088a4840f 0xe6a0a0c523113e) (w 0x14443888bfb0aea 0x504456832b00aa 0x1b944bc87750e62 0xaf449786df0dc2)) (q (w 0x25c401c8383040e 0xae409f815d02b2 0x39b430f8143114e 0x21b40d880d5010a) (w 0x1adc4e541419046 0x81e47886df0d26 0xaf414683091c55 0x9ac10381990586))) (q (q (w 0x55441181410686 0x33120a0c1b101aa 0xc240aac9bf093a 0x39c2103c26b138e) (w 0x319c68087c50496 0x50429181b10c42 0x81a125c06d006e 0x227c3e884d717de)) (q (w 0x39b43038eb70c0e 0x227c4118a2b115a 0x35403681410496 0x250c29180370362) (w 0x129457b8a1a8283 0x15c432b8e370c76 0x92e3108820840f 0x2d220a0c141111a)))) (q (q (q (w 0xa5c146ce090dba 0x285419387e68573 0xb4e193864c85a3 0xb5e29182d185a2) (w 0xd0e01c807d0171 0x5741d0c2211c05 0xb5c1a18971079f 0xd0a16bca15010a)) (q (w 0x2e2c4b88427813e 0x2854291815d0572 0x294414b82d2891b 0xf3c6ab42d38362) (w 0x197439a852d08fa 0x135414d88a704d6 0x2944169889f115a 0x6c406a82d7091a))) (q (q (w 0x19344b8429b8a46 0xb4e1958a1502ba 0x25c216bc32b0c99 0xb4c18282d70442) (w 0xa6c1958bf3084e 0x23f214dca150a46 0x1f9c165830901ea 0x22ea169c1b1052e)) (q (w 0x35340d88b931642 0x98c05e42d7827e 0x148c16b42d385a6 0x22dc73887da85af) (w 0xb5c5a6848d8c3a 0x50414d8d4d0362 0xb5e291806d006e 0x65407a8d3f0595))))) (q (q (q (q (w 0x22b40a38ed10636 0x353416b889f0fa2 0xa6c29181b101aa 0xb5e03680370282) (w 0x1f6a248c5230919 0x124430e88b709ae 0x2e92248c5230362 0x277c77484af0126)) (q (w 0x6543478671083e 0xdcc09b83cd01ea 0x45c31b860d1d56 0x135c0a386250362) (w 0x24c05a454384d6 0x2b7439a84350cba 0xad40d88aad0a5a 0x150a05ac4d7028e))) (q (q (w 0x45c13580b508fa 0x5a402289ad056a 0x21ac3e8850f10da 0x228c44f88a90fda) (w 0x2d62918a1501b6 0x25c421ac329053d 0x36c24880b51d42 0x1b450a829b05ae)) (q (w 0x148c0a0803701aa 0x27c0fc8d24816b 0x180214dc039021a 0xa6c36e42d782ba) (w 0x57429182971692 0x109c16b449182b2 0x85a248c491092e 0xa5c5394543892e)))) (q (q (q (w 0x180603e818c8bbb 0x1cc326c09b0171 0x85c2ee84968cbb 0x25c2248c4910bba) (w 0x2c0b445dd892e 0xa5c74f46778012 0x40e6a681028cf7 0x6c40818b21042d)) (q (w 0x164169467d9a9a 0x148c50a81690136 0x148c09f867d027e 0xca47438e0a85a7) (w 0x28540b4867b0136 0x2d4248852305a6 0xb4e03680370282 0x28543b3861912e1))) (q (q (w 0x4cc2318b468cf7 0x4345a286c38276 0x1a46fd46c78072 0xa5c5f08b49060e) (w 0x19ec04d8a150a46 0x31a43e8467b8d8e 0x19f408181470d9b 0x124429181b10cf6)) (q (w 0x1b401b8141016a 0xae42ee410385a6 0x124450a86c7086a 0x2d416981030a46) (w 0x2d60a0803700da 0x380c03e8231016d 0x282a081c0391b8a 0x28540b081030742)))))))) (q (q (q (q (q (w 0x5940b18a0a85a7 0x2d3c14b8bb88923 0xb4c3638491111a 0x1b401b81410a4a) (w 0xfbc6a04037816a 0xc1411a8186816b 0x17ac6af4141864e 0xb4e01b83ef0a4a)) (q (w 0x1f418282310181 0x17760b08039064e 0x3b42f5c6211351 0x5842ee81410742) (w 0xe8407680148cf7 0x58443685dd0282 0xe406045dd8cf6 0x19f608a81368cf7))) (q (q (w 0x149403685dd05a5 0x3ae2169c03707de 0x6c406a81611c46 0x2da2eecd5f064e) (w 0x8c46ab80ab0262 0x380c03e81410742 0x25c49546fb8206 0x29a437d85dc8e1f)) (q (w 0xfbc0d88a151d72 0x3ae22eec16101aa 0x15ae06a81b10ad6 0x13c75c46fb82c2) (w 0x1bec455804f8362 0x1b40b082d30bba 0xdc1f7852501aa 0x17764b28c6685a7)))) (q (q (q (w 0x351a37dc1b1195d 0x319c4198e3d0826 0xdc37d87678c42 0x24a42d046fb85a6) (w 0x35401b83ef0df6 0x3ba22d0c94305a6 0x1dac38d873304d2 0x9c36146fb8eca)) (q (w 0x9e0868b45059a 0x5940cb86710df5 0x2792361c1b1027e 0x1bee3b2876b0636) (w 0xad431286c3053d 0x35404b83ef0a4a 0x1bee37d8988853f 0x1c3c12082391be9))) (q (q (w 0x195c37d829f0612 0x10d45c5429f81aa 0x3ae414b829f142a 0x25c0d881170d86) (w 0xdc1f7852501aa 0x9c50a8625056a 0xa7e03682d30b42 0x285425f81651781)) (q (w 0xda428e84ca8d87 0x14761ad836b06b2 0x90411c861d1461 0x5411083050826) (w 0xa5c50a86570a3a 0x149401386c31d72 0x4e228ec1b107de 0x147419483ef18f6))))) (q (q (q (q (w 0x149406a806d053e 0x1684169803707de 0x1b401386c28273 0xb4c2d081390ad6) (w 0x4e601b83ef0a4a 0xc6c38784130af5 0x25c40b28435115a 0x9e3e88a15004e)) (q (w 0x53c1358e2d114d 0x58c0cb8971021a 0x6c409f84b702ca 0x9c4558097009e) (w 0x4e43e880270c52 0xfbc29282d30b42 0x6c406a806d006e 0x24005816a804f))) (q (q (w 0x13e4d78cd4806f 0x2c8468041398362 0x6c405e85e9099e 0xfb214fc07d012a) (w 0x28241b98d8d1d0e 0x4dc01e80ef01da 0x4fc03e829f0276 0xa7e01b89a31cb6)) (q (w 0x133c64a824107d9 0x4dc23e8bfb0a5a 0x5ac47880ed0e56 0x21404d83f7032e) (w 0x4fc0d8807d053e 0xa7e01b89a31cb6 0x18846808b331065 0x25409c852485a7)))) (q (q (q (w 0x148c1254139804e 0x4e601380950272 0xda41f0806b0029 0x61c0c680ef0a26) (w 0x2f401c82310472 0x2062035c07d0172 0x188468082d302ae 0x3b1c291829e85a7)) (q (w 0xa408a429f8362 0xf409d83698172 0xa742ee451d97f6 0x3bc076843f0ad7) (w 0x148c199807d030e 0x168603f81888af7 0x254763829f0af5 0xccc300429f8362))) (w 0x4e414f824a8af7 0x4e6013809500da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(16,1135030264286101590),(19,554664542298685871833863692353),(27,119859250946183),(35,12483739734),(36,58654720843010786032086032583292559376),(39,623989185052064990234162159648),(42,1139547611231649980),(53,41875225666766287924826549215978201230),(54,8265145753303577272473),(55,792376528217830102324822147098),(64,1950108668578209806),(74,12886425686),(78,41875509635375061392716696427816558679),(83,71939277553793149130899590),(87,123157786050646),(89,15973810371),(90,131951059804239),(98,2535548817783202240660741470552093),(103,32342160285471891928621070),(106,1425454),(107,7969948290934929301640),(109,76473745663668571426185362),(117,16616891588724640790009755555990806549),(129,463044888952644845498233135239),(136,12215058583),(137,71939794188743398680805580),(145,623993719151244479538979348567),(148,1139547611231649853),(156,338958460360589452855915472718066308726849),(160,842261101785858196),(161,1085455481663791246),(165,309514329630174494103362076689),(167,10589255339507685122062),(170,626472924476799975763840565401),(179,107214867234971),(183,3813563557017258452111071658619218261641871366),(187,9335151509913206481083),(192,131953610063959),(194,8154433764212744593544),(197,41875225666782005104206695762565955729),(238,139102986404011),(242,23757471843),(244,1819509228529057826),(246,1139547611231649985),(247,16980123808),(248,1324087979945549830),(259,76171514199767063142711449),(262,9187564047073665368240),(266,12281339943),(267,16644980822),(268,1342130966965346314),(270,873794546454290578),(292,1059696320886729280101571313679),(293,113261912186958),(301,12214992912),(307,76473745582605977626615953),(312,133056477839526),(326,73450287164278607306702986),(327,1292559484488859662),(328,1080977170467921944),(329,11289920813158069854226),(333,932345738448478343),(345,517249969341432039186687935647780430217282),(348,8966099507358228168842),(354,1032515441575152631514676035643),(359,1032536902406527520764768780347),(360,8043622689883534073943),(361,76170370253907368130306080),(363,842259452384034902),(373,12953321629),(381,8781582520427289559175),(383,846779546565165203),(392,11585037196439035723823),(393,139100704473174),(399,55310754594341236060192782),(401,12953550881),(417,5903665252850925158535),(434,14794739153262386675778),(436,55012028430693032319352968),(443,73449401725068866288173190),(445,1468216364308684806),(447,27808651491857247890653210),(450,113263121064070),(455,9150688575524651647196),(464,102814874550411),(466,1544941849485543470171723154993017375971124012112180371488),(468,123151074205729),(469,12175328513094859710474),(470,12175328519691929477130),(481,1053962173398221003),(482,981897982156300426),(483,1053955576194228362),(484,1053962173263995018),(485,1053962173398212746),(487,12550643851),(489,130857655943345),(491,6368958896100940945220406138454056),(492,2398346971400554856465),(493,307042076882518961542083969090),(495,7140022266146067064092308141244433),(506,8633724794875492786192),(510,113813011087502),(511,9335151509361906958493),(514,71939277553795349765021835),(531,7637672708778065272967),(535,136901009735766),(536,390681379219697757177828317996754890104858),(537,2028466291749516060052333485178886),(538,139100771532939),(539,282280555275775397087943393298),(543,119860996235410),(544,133055135768722),(545,133055538421906),(549,7343049349592778218679346689310730),(552,1139534415682314393),(555,20771479611373918284407259527203119136),(565,73752592536779443454320793),(582,73148055569716076792700960),(584,8080601748622762098766),(586,123155503849561),(587,16644980823),(597,136904365957321),(605,66800641758581733673107611),(609,13355924648406880313355),(626,123314123386407213708361757),(628,343041848763675379761333342134327402946592),(631,2028478672963555933725056765018140),(634,3394610782210772647958),(637,1139544312226996437),(647,16711753881),(650,1032515441575152628214060523546),(651,1135030266232520860),(652,1094477526070509718),(653,1135028616763613340),(654,41376359478075186895207162908003934348),(661,14020088509750865256508),(665,1121530462735163553),(673,2031858),(675,16242262243),(688,412442169420293901943552432837220207181856),(693,76473745515032191201067095),(694,1914073277308387342),(695,1621361843598065704),(697,132507124703408),(701,9335043381186522202257),(707,136905372721201),(713,1139547611231772854),(714,1058470170803429546),(717,32340979549718945017839630),(719,277331515939669829996165791810),(720,66498483964537087903039633),(721,200119438671981),(723,9298276025712023183453),(724,797233348896104534),(730,11585379470010715684887),(735,10588994101595125514272),(744,18777373921608059592012769921887248418),(752,55311713847557664968933408),(755,940939013525403965817992208413),(757,819735405792378967),(766,10551947481162623344672),(769,113257281667089),(770,13724918087124272185396),(775,1117027414004564156),(781,12765583798204147130397),(785,136352327458880),(789,1121528814138826838),(790,7969817686545534189703),(791,16644177936),(805,134706416558269),(806,7637672702180123041928),(810,9150422813659485626426),(813,14351864145614343323654),(814,7637672708777528352904),(815,14499438098204019736582),(816,1288130101359411214),(817,1747451634491129890),(818,14942159955973048975366),(819,15089733908562725388294),(820,1842027226665910306),(821,1878104952422088730),(822,2776691884680803761278700563089275024516055057),(823,3023169),(824,3514655),(825,3547451),(826,71032583247640519492722845),(827,119857237680263),(829,6493974574008512905351),(830,65288709594692868663033990),(832,3449113),(833,3547417),(835,3416349),(836,136905372819661),(837,3547421),(838,3023135),(842,297135834677153679077911314456),(843,3547423),(844,1769969632627982370),(845,1787984031137464354),(846,1805998429646946338),(847,14499591248083033849922),(848,1801505829296980022),(849,25942769225122153478127861994331950864809295323162),(850,3186983),(852,155186539079191546771280519075977541050402),(853,3186987),(855,8781654582419776725127),(856,11031603362225638146114),(857,3579082731498989117472),(859,3481903),(861,3547439),(862,3186995),(864,36272091640008663909163026),(866,3121439),(867,6752228992690250981511),(870,16644276252),(871,8966117539901095518355),(872,16712081644),(875,309519165923766777377276010522),(878,124804368777350),(883,3547457),(884,9187491980682326179997),(885,1085463727195668523),(886,75263934305763912670789792),(887,14647165200672710262850),(888,3318087),(889,14942313105852063088706),(890,15052993570294320398402),(892,1071963376224436399),(894,109411771653779054783848495),(896,102815746990219),(898,846779546028187787),(900,3481935),(901,3514703),(903,55311935271539693112918063),(904,1139532215182966941),(905,3383639),(906,3449175),(908,71939314388726255191449766),(910,12802603372845937917984),(911,2842911),(913,3514715),(916,80273610948675),(920,3514721),(921,80273610948709),(923,1089951383434608754),(925,1089951383434608727),(926,123709756276893),(929,13355929156954645413903),(930,2973999),(931,122051562577953),(936,1080944184179867760),(939,1080947483117101080),(940,72846562326914918312853680),(944,297140974714950986839901093940),(945,9335174031207931805853),(947,9187298272015769329743),(948,1053922586415644778),(949,657604719695413264),(950,3210003717241516040217),(951,1099011914909565140),(952,132507124981936),(954,3416445),(955,1013431976714248337),(958,1418702609883824188),(978,133605830336563),(993,1794255),(1008,71938244396500788295458962),(1011,8966099507908252721298),(1022,1071980970021150855),(1025,1071984268556034183),(1028,1288077324331458574),(1031,453120210480749292626196684832),(1032,309517351944682983435037523982),(1138,8264925050529462878257),(1139,1639378441399517260),(1140,8855301942176215605295),(1141,1117005965339533409),(1142,1117015866715603057),(1143,1117024664017289336),(1144,3383583),(1145,2629919),(1146,176473763954710),(1147,8781650092016033685643),(1148,37782510927659966457446429),(1149,1292568831210160160),(1151,1288079525166710806),(1152,708176663915671775896394014742),(1153,2398328957551801188366),(1154,1094478076094898203),(1155,1008908577555570715),(1156,133606435258566),(1157,3383599),(1158,2892063),(1160,1071978770998050831),(1161,3383611),(1162,8228094636420488282251),(1164,1445681871819456550),(1166,34156139382775536758947882),(1167,71334740879529738610688140),(1168,1071978770997665931),(1169,8781650099164000411787),(1170,1058448728514674830),(1171,72846562326917117336158402),(1175,11806425149669892284448),(1176,1734183115005916004366),(1177,8855139778499468304443),(1178,100617260572819),(1179,12282380311),(1180,864770300876431424),(1181,1288079525166710798),(1182,10551974509357860085774),(1183,139104597016753),(1184,16644489303),(1185,2031798),(1186,11142315338119512449038),(1187,123154966519841),(1188,8965991420966902775942),(1189,34458075451054643992657938),(1190,16712081613),(1191,136354072313943),(1192,102265051070491),(1193,166578159304718),(1194,1288082823433101326),(1195,16980541611),(1196,1445688469694529562),(1197,1135039055814991889),(1198,725165861937872960),(1199,139104396075240),(1200,123709823869088),(1201,1071984269831102639),(1202,1139547611231568050),(1203,2398346971950310670350),(1204,851266649557827642),(1205,1013431975439237273),(1206,37782916796576830268604448),(1207,1121530463808848073),(1208,80273610948694),(1209,3121473),(1210,8377184878184582828580199610146858),(1211,986394981559394438),(1212,3383643),(1213,29319845736440270149992480),(1214,102816216752267),(1215,3416379),(1216,2580767),(1217,707150362641645626),(1218,981864992377716826),(1219,3121499),(1220,1134987379708313724),(1221,864771402066083904),(1222,1008886590141939808),(1223,837749804301860922),(1224,1581216),(1225,1121523864255873177),(1226,1139534415615557826),(1227,1071957328440713386),(1229,1445681871819423758),(1230,122060556427459),(1231,1414228693312036890),(1232,16913465468),(1233,100065961238662),(1234,1121530462668038296),(1235,12886392896),(1236,819735405792378934),(1237,106115489980576),(1240,100617260753046),(1241,1139532216458084546),(1243,16644833376),(1244,14315123807345938333762),(1245,16644522042),(1246,123709622239385),(1247,139104933011672),(1248,139104396099633),(1249,12953542834),(1250,103366643826827),(1251,29319845722916825407553568),(1252,8929287105995609694383),(1254,133053792575552),(1255,16241918016),(1256,133055940132951),(1257,16242180192),(1258,14899863727),(1259,1139547611231699122),(1260,133606502391978),(1261,19647258394225192422604814),(1262,15973753039),(1263,3416411),(1264,133606435078322),(1265,76473745654665222811222210),(1266,6751945215879705649169),(1267,1139547611231748312),(1268,2744607),(1269,136904834941014),(1270,1139543212849471664),(1271,132504104698016),(1272,15101075609),(1273,8781663602815117344928),(1274,990912328639307915),(1275,127556637876399),(1276,100617059385486),(1277,999912929012080779),(1278,1134992872366907451),(1279,8929061886975671803965),(1280,136353266982990),(1281,15973507238),(1282,74957828291419568188227608),(1283,12953550897),(1284,14832328853),(1285,927821796849270862),(1286,66196252509633430609363084),(1287,1008926173768187931),(1288,123709555335328),(1289,1771099121151471960078),(1290,102816619372691),(1292,3481969),(1293,138554908754137),(1294,1135030266030686301),(1295,130857655943357),(1296,3383659),(1297,122059683381383),(1298,94905289007684416478355482),(1300,1634842402890383392),(1302,14056981996249688064074),(1303,12550815771),(1305,8781650092012610896007),(1306,1445688469694595098),(1307,19647258443769736931311642),(1308,2028448957264014187361744988487686),(1309,247607957051741242705001398278),(1310,2170465435547780508135207559380998),(1311,1071959527396614286),(1312,5903660749251633365128),(1313,119306676412550),(1314,19647258394225192691040270),(1315,132507124957233),(1316,123157516910679),(1317,9150422825756194070571),(1318,1071985919098314891),(1319,2434178864865948489930934562865204),(1320,56524034377040290835070990),(1321,139104664576182),(1322,9039913523944877555868),(1323,131951059804246),(1324,1139547057717436570),(1325,15906332826),(1326,3481963),(1327,2974011),(1328,130854568714382),(1329,1771099121151471960081),(1330,71939757254715157295726786),(1331,3416427),(1333,139102986403949),(1334,932353984919879819),(1335,1080949682140356636),(1336,122060489121946),(1338,1080959577744744497),(1339,6125535304633078786466832821059618),(1340,14020088508102268911676),(1341,1080969468987310097),(1342,999912930287149198),(1343,8302030249098034610370),(1344,7084252354570109820987),(1345,995414828352340162),(1346,1080969473349509184),(1347,16175055055),(1348,1121520016837673154),(1349,7084387452663326171179),(1350,121510196502728),(1351,1013431426891710658),(1352,8781668105863512318086),(1353,13577366650333239771184),(1354,1094477526070542490),(1355,106115422830746),(1356,176473763954702),(1357,9335137998014409965762),(1358,86749614598901636551639072),(1359,119310837670039),(1360,133603213631638),(1361,133605831188693),(1362,138555177189608),(1363,1004381887781003279),(1364,819750799357165583),(1365,1292586425544015904),(1366,3579078226246403072022),(1367,999919527894032538),(1368,1288077324331466777),(1369,1094498968359362743),(1371,2213875024315052933134),(1372,37781330205426611501801486),(1373,1013431976714576017),(1374,1292566082363932698),(1375,11585118278274758623261),(1376,70730351792736862400528588),(1377,11806479192865420607517),(1378,13356005721448725102666),(1379,136905372844208),(1380,136905372721328),(1381,12986944727638752886807),(1382,106115489833113),(1383,1013429226861772953),(1384,1013430876934185105),(1385,16175186152),(1386,1288061931168702486),(1387,702645114417455128),(1388,7379490350989369811084),(1389,12765709902292852490266),(1390,29319845736440270149648410),(1391,136896714580054),(1392,1099011914909311159),(1393,136355549880537),(1394,102815746965565),(1395,5903665248452677296264),(1396,8043708243427744768027),(1397,1139547611231617225),(1398,139101174235293),(1399,130857656139978),(1400,106115422724249),(1401,23112771336272610065638142686416145739641725911069),(1402,139101174210713),(1403,8966189605742343471304),(1404,109412398870107956040917039),(1405,1013431976445812881),(1406,1139531664621789362),(1407,73450951463258936370118850),(1408,1071978770998050951),(1409,68010268685079400624136345),(1410,123708011675801),(1411,157240296472602),(1412,11806208971938969419793),(1414,702630267856855126),(1416,132504104689824),(1417,116010759110803),(1418,1925342),(1419,8781695138457936527554),(1420,12765561280206010277917),(1421,9335174031210079494338),(1422,1139547611231781084),(1423,8781713157805322133643),(1424,3579082731498988896282),(1425,1414180314733232170),(1426,1058469622188753101),(1427,1139544311153000630),(1428,12765709907790410670109),(1429,1414163272303001629),(1430,1558296054712582203),(1431,116009685147786),(1432,9298276039463033012434),(1434,136905573965977),(1435,599230082477696399194557923467),(1436,1139544861244621013),(1437,1071970523318444177),(1438,9187451426288936861713),(1439,9335151509363584729282),(1440,1288072926284955665),(1441,123709823844559),(1442,12282380423),(1443,116560246309013),(1444,1094498968896159890),(1445,11806208973589243494429),(1446,133603213631642),(1447,12550815898),(1448,14161502355),(1449,1630427866926506058),(1450,190767415115790),(1451,2312358119223893354409706884513798),(1452,12282150951),(1453,76473524208164645364777099),(1454,15772426447),(1455,133605831123122),(1456,16712081624),(1457,2914918868503589240846),(1458,75264524164654729448095776),(1459,1974494),(1460,139104933011676),(1461,71939720343215909902057670),(1462,1818831),(1463,12281298967),(1464,13356465095208189386826),(1465,1292583126337929242),(1466,8265145761001031049371),(1467,1012721393541574235948188811274),(1468,1071978770997559371),(1469,4612172457219889520669),(1470,1013431975707648145),(1471,1288079527045734425),(1472,134156726722611),(1473,1441249191900184608),(1474,238046415077390),(1475,282280554205729115779860144146),(1476,128108339847346),(1477,8929048374529670332503),(1478,12282150963),(1479,133605831098485),(1480,1139540462862344379),(1482,16980541660),(1483,9335174018564219273410),(1484,9335151500016058122428),(1485,1558314196654506013),(1486,66498742345056558871937164),(1487,29319808829428677921341469),(1488,100065759387672),(1489,34458075464566542386397202),(1491,11806353092076122865689),(1492,14020088509751939129436),(1493,1085498367248244934),(1494,8302025737250526199961),(1496,1085498367919333575),(1497,9298276039463636992210),(1498,1139543212648243401),(1499,133606502392010),(1500,133054732099662),(1501,1085496717980950733),(1502,132504104468625),(1503,7564079388915934544008),(1505,36271648855093902892662818),(1506,8670960626972128403595),(1507,14942159963120948363279),(1508,16309379274),(1509,1080963975791517750),(1510,9335169524304802873450),(1511,297140974715023048830643142690),(1512,130857051955366),(1513,1139516821147566234),(1514,66497856896835771717288075),(1515,8929224051753676865738),(1516,130857655886011),(1517,139103993028762),(1518,129205569806490),(1519,1974473),(1520,133603213631654),(1521,1058467972115447947),(1522,995415927595483293),(1523,139104932995307),(1524,1071984269831094446),(1525,1139544862318362829),(1526,2040049),(1527,16712106073),(1528,9298086840444423774301),(1529,76473745663668571493081241),(1530,1094505567106998442),(1531,309514329630174497402702397472),(1532,8781695138458674774210),(1533,1121515617918664857),(1534,12953297049),(1535,136905372664009),(1536,11806479192865622130720),(1537,1080977172481187894),(1538,11806479192865622065184),(1539,10883876259756947619846),(1540,139103993299131),(1541,1551071831649140849132160274413022687990573931156319100960),(1542,1089974476467519658),(1543,139104060407965),(1544,139103993299101),(1545,123709958062173),(1546,1071985917689413802),(1547,128108339847318),(1548,1080963971429089297),(1549,1094503914685292727),(1550,1071985919098699915),(1551,1094498968963268755),(1552,76473745663678469178458306),(1553,133606435135689),(1554,136905573990601),(1555,132506722082961),(1556,616566986125964337928605229088),(1557,1071980969215836334),(1558,1288059731944095769),(1559,1094478076094898330),(1560,76473745654664123098087611),(1561,132507124957359),(1562,12953542832),(1563,5111783781664114827184887877345312),(1564,8670924591577570017474),(1565,1090003058870198351),(1566,262473514905463726972644950026),(1568,67103463572353292891824282),(1569,1288079525166628878),(1570,1071978770998051017),(1571,1121529913046376658),(1572,111230362982079015997546604),(1573,106115489833105),(1574,819734304602578998),(1575,75264598438093461590319316),(1576,1094477525197996179),(1577,190767012429838),(1578,1080963972637048849),(1579,1080987069697146934),(1580,1080963972637253686),(1581,4612122915974116933661),(1582,819734303528837174),(1583,927841586380193809),(1584,3579078225698459222045),(1585,1094505567106973866),(1586,14020088505352482938909),(1587,16241836119),(1589,114859759342597481028821024),(1590,37781330205425513064038426),(1591,14942272563556993163270),(1592,1013431425616593053),(1593,8302034751047253639325),(1594,11806208973589042167833),(1595,1139547611231781051),(1596,1121529913650340019),(1598,133605831155925),(1599,1139513521471725722),(1600,8781442908838572466311),(1601,133606435135701),(1602,1071977121730609294),(1603,119861331779730),(1604,8191345260711358758966),(1605,130853629116558),(1606,7600761188634916823101),(1607,71939757254718455763255434),(1609,68009715179155706009034897),(1610,8117414157133615882380),(1611,139102986404017),(1612,16980345009),(1613,1071985919098724522),(1614,8966176085046111862978),(1615,601707171482019217629267410998),(1616,103366643761299),(1617,132507124990141),(1618,1080963975791370294),(1619,1288079523354746894),(1620,954876934147858626),(1621,1121530462667145312),(1622,133606502391985),(1624,102266795909178),(1625,8264983618769524621399),(1626,19647258443765338347929626),(1627,873796744135131270),(1628,8966135548799832473746),(1629,1008885488952279119),(1630,12282355862),(1631,8781668101465398689926),(1632,11806208973588706598929),(1633,32644945066125572801159182),(1635,76473561110659443088392348),(1636,309519165923789295375412863002),(1637,6862837375892594237487),(1638,75263601827462591728287792),(1639,16174817467),(1640,133051376656412),(1641,130857051480199),(1643,122059683872910),(1644,138554706460759),(1645,130872971751863002314694698),(1646,1121528814340161702),(1648,8781650099712950902926),(1649,139102986543292),(1650,837748703112060986),(1651,1080977173152276544),(1652,1080987069697228864),(1653,113259361722383),(1654,1008919575893254240),(1655,1080969470195392576),(1656,123158188392481),(1657,123152886317135),(1658,927843788289327131),(1659,1080966175620202523),(1660,15033172023),(1661,12987070831177165439005),(1662,1121530463943221474),(1663,132506923581615),(1664,14631223386),(1665,16912924796),(1666,15033876576),(1667,113257281757270),(1668,131955220553814),(1669,911186135677808726171221499951),(1670,8781708649255543324826),(1671,927847080649941007),(1672,8929021365024385925136),(1673,41375933359277304466760458559694307357),(1674,837748702038319162),(1675,71938244450550581296488618),(1676,8781523980780100255919),(1677,1139547061408850107),(1678,927847086019190848),(1679,1008911877231083537),(1680,824256600088977543),(1683,1071980969953902726),(1684,1094505567106941094),(1685,1139543759182545066),(1686,121510666330258),(1687,460560846300209164299276861472),(1688,1117024662808625169),(1689,139103993348271),(1690,1134992874514653275),(1691,1080966174814773306),(1692,1080983771161567322),(1693,132506722099376),(1694,4543720312064274379622682967932957),(1696,131955220938849),(1697,70730351788228314701971594),(1698,71032730812578761746538634),(1700,1116971880478941263),(1701,136355146186839),(1702,1135026963334570077),(1703,1089950282312196193),(1704,1090003060883603553),(1705,1139547611231781052),(1706,684626315781611544),(1708,1008889884716498961),(1709,1032515441575152628765896966170),(1710,1080987069696835680),(1712,113259362132054),(1713,131956429406352),(1714,1013432525933666450),(1716,133057014005847),(1717,75263897416711185828814895),(1718,1013431976446140561),(1719,139101174456496),(1720,12953460782),(1721,136905372827824),(1722,579423948580465087757011222722),(1723,16175169712),(1724,12765628834750780792858),(1725,8191345281055680061597),(1726,12953542810),(1727,13355929156955920621615),(1728,8043735295270669844679),(1729,8043708269824413597895),(1730,23878683284360327426474001),(1731,7342641909284524408967),(1732,16711876809),(1733,1121524414548639938),(1734,981896331680506002),(1735,132507124605104),(1736,1089984369185931361),(1737,136354475475033),(1738,9298212923638247186507),(1739,927825092632322126),(1740,8597088058640507715724),(1741,8634085116382599127127),(1742,8929233021562488823895),(1743,1080947479962837016),(1744,16980123824),(1745,16980123823),(1746,1071953480082833547),(1747,133053390708902),(1748,15772401839),(1749,8302034744449780940953),(1750,1818799),(1751,68010268703093799133618329),(1752,927841582420713487),(1753,16617053857906804222925970537476907014),(1754,16175055023),(1755,1135043461848514738),(1756,129207314800782),(1757,18777373921608059592012752877174996998),(1758,338958460360567143940240640260059523571744),(1759,927827294809759772),(1760,76473745663678469447049394),(1761,37782916841612276182507549),(1762,12282093703),(1763,13356005721448725102634),(1764,1117024664956977318),(1766,134700376170642),(1767,8707921671313585160331),(1768,12282380463),(1769,15033327712),(1770,12765628834200420999194),(1771,13355924648408021327914),(1772,139104396099760),(1773,15101288623),(1774,981870491076845706),(1775,128103306305670),(1776,1013430877135913114),(1777,846779546229465235),(1778,103366643802266),(1779,139104395952316),(1780,1139547061408899260),(1781,139104127246514),(1782,1089984369185931377),(1783,1090003065044598898),(1784,12953542831),(1785,138554908754131),(1787,8043694750228364476572),(1788,15101190319),(1790,15089733908563463725062),(1791,9298262516566905512115),(1792,1000285777286411089550051131417),(1793,102815746990234),(1794,129758144315562),(1795,1094478076094898346),(1796,133603213631623),(1797,1139547061408858300),(1798,122105197422657603906060313),(1799,76472860120873839417770122),(1800,9335174031210079535316),(1801,1288072927291637782),(1802,9187491977930661314694),(1803,9298262511619103187123),(1804,1071959527598186635),(1805,8781474434036232470663),(1806,1071960626908414091),(1807,100617260589203),(1808,10551929466763308433433),(1810,9335110969818904748188),(1811,1843407),(1812,1004423126850265222),(1814,139104395952315),(1815,103366643802259),(1816,67706598154436270779138183),(1817,119857236893723),(1818,10552519480646496944142),(1819,16712106225),(1820,16174817468),(1821,16980517057),(1822,139104933011688),(1823,32342160285471893740584982),(1824,12215058455),(1825,8633913996085943459883),(1826,837755298705260571),(1827,102264782405655),(1828,123154966257689),(1829,27505239328232134907527182),(1830,136355684024416),(1831,1117024657037074511),(1832,16242262122),(1833,32342123247851515010088977),(1834,13825368142),(1835,16242032718),(1836,343046002621474325066840404467292985319456),(1837,119859855179931),(1838,1504245711217672239),(1839,139104395976880),(1840,11806425149670160719904),(1841,1441187618913443865),(1842,1621361843598065703),(1843,1008919572671488015),(1844,2914801762269296590870),(1845,2398328957002045374481),(1846,1982519),(1847,16711065689),(1849,8302030247994227081244),(1850,102266796662923),(1851,138555110088899),(1852,1094478076094898315),(1853,1094480824873967755),(1855,106115489857681),(1856,14630723674),(1857,12214755414),(1858,130307094667439),(1859,130302866497678),(1861,1288055334098911249),(1862,10551947470166701637649),(1863,136355214286934),(1864,122408351372412926619615298),(1865,123617277192009961460531234),(1867,91284894117785883143168038),(1868,20771621613004175872298087096181604409),(1869,1139544312226742454),(1870,123315045737123898500644930),(1871,139100771729547),(1872,12282175623),(1873,91284746309640615218200616),(1874,122059683405959),(1875,106114617417881),(1876,7600923311622486089743),(1878,1288072927291637786),(1879,136905574064281),(1880,851260053696643208),(1881,1121520017038639257),(1882,136900942626902),(1884,56524034377040292982677536),(1885,23021427534305040711639047790538998346072849768480),(1886,9298239996914467348573),(1887,9298140877039728304144),(1888,68010268581477917295583377),(1889,131947905597519),(1890,16712081583),(1892,79172421206095),(1893,1013431976647196829),(1894,623987671570099846064101392400),(1895,173174826385422),(1897,134702188167317),(1898,11843057419692470886414),(1899,9298239962829606625341),(1900,1080983767806246939),(1901,583941158953889350049739841430533286633486),(1902,65893320177501174644793376),(1903,100066027823132),(1904,554664542852110718642303500320),(1905,8265145768147520979031),(1906,136352328270006),(1908,4772522824638343840398824986836989585221943310),(1909,5030547660153116833017954627346464),(1910,23112771386638388236656739475405730893893942501408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f409d83ed17f5 0xe405c80c10052 0x177603e8015053f 0xdca2f4c00d0bd5) (w 0x4ca2f5cbfb17fe 0x17a42ee46018052 0x57c0ad84b70982 0x6c41f784e90a4a)) (q (w 0x35401380950272 0x18c48f45dd80da 0x17a606080bd007a 0x3bc33d8629802a) (w 0x6340c482410472 0x14745f2467b80fa 0x1f4292867b0a02 0x2f946cc863a8a3b))) (q (q (w 0x61c0c48bfb0472 0x3c07680ab141a 0x1f4292851d0016 0xd74615451d87de) (w 0x177428e467b8cae 0x3540d8806d09d2 0x9c09c867b07de 0x56c25f856a89d3)) (q (w 0x15ae281857a8a3b 0x3b8c28e83ef0a4a 0x4e41f7852509d2 0x4e6013809500da) (w 0x13a60d883a51a6d 0xdbc077803f0279 0x363228ecbfb0bd6 0x14722eec3ed192a)))) (q (q (q (w 0x148c01b8e5b129a 0x1b0e07289348cf7 0xdca274c67b09d1 0x8e41c8819101de) (w 0x144a33dc0bd07fa 0x18dc33d86fb88ca 0x19ee2918bfb0c76 0x22ec45a84571165)) (q (w 0x2c8441f88b110de 0x305474383ed099e 0x35432b81430cf6 0x17c27485230362) (w 0x5ac6c6806500b2 0x1b409f8e5b0d86 0x148c09c8027012a 0x1474077862c80b3))) (q (q (w 0x20fa0a1cbfb0bd6 0x20dc42687870cda 0x6c406a83a50fca 0x1354359416b8a46) (w 0x26244c2898f074b 0x6c400680110026 0xdcc01e80c089d3 0x6240c680ef0472)) (q (w 0x2fec31b86fb00fa 0xfdc1f6451d8a46 0x634076824100d6 0xfde03e85230312) (w 0x1ac04d8dc50029 0x115c46c406b8a46 0x212447088811196 0x6c406a861d11a6))))) (q (q (q (q (w 0x8e450f8299041a 0x3b4085818b0596 0xdc41fb83e100d6 0x148c27486570a3a) (w 0x254036805902d6 0x1e3a02cc139004e 0x20ec18780d513ca 0xa7c505406b913a)) (q (w 0x57c0ad84b70982 0x2f20b5c07d10d2 0x165c0428899195a 0x333418f861d112a) (w 0x35444b826b08ae 0xc3c44988670362 0x3bc0c4418b9076 0x17ac0c5429f89fa))) (q (q (w 0x2da1fbc86917f6 0x9ac098831f010a 0x8e410688970316 0xfdc2808a0d031a) (w 0x195c03e816b053e 0xc3c43481b101aa 0x149444e806b1076 0x9c04a806d00b2)) (q (w 0x143c1b940598272 0x2fec31b860d00d7 0xccc2888ce282d7 0xfde1348e528317) (w 0x2e2a25bc18b02d5 0x12dc5f980110026 0x12da274c5230666 0x25402c84e910d2)))) (q (q (q (w 0x53a02cc139004e 0x56c0cb8015021a 0x13a60d8813f02be 0x50e1f781431a81) (w 0x57c0ad8ea10029 0x1c3c6b98a748a23 0x35418482410472 0x1404041818c8a3b)) (q (w 0x50e28e81430a22 0x263c4c4830f13c9 0x3400880130ed6 0x2da0a1c0d50286) (w 0x5413180391b8a 0x1f40af815b09d2 0x211c4a288d089d3 0x66434984130d6e))) (q (q (w 0x2ac03180f50b22 0x98c11e82311b8a 0xf406080b90276 0x195c5fd85eb06e6) (w 0x35404b83ef0362 0x3a84314451180fa 0x3b40c682410472 0xa7c2888a0d0a02)) (q (w 0x1f406a809709d2 0x1c3c2c3875089d3 0x262443d830f08ae 0xd6443b8aef131e) (w 0x340088013069a 0x3540d8865706ba 0x140427481428a03 0x2e2c14589d68287)))))) (q (q (q (q (q (w 0x65c347897f05ea 0x1da4265820f027e 0x4c1ac8aef131e 0xd74006835b0022) (w 0x14940a18503096e 0x4e402c83ef012e 0x6c406a806d0cae 0x30da02cc027012a)) (q (w 0x3b8209cc0950362 0x50e01380590362 0x18f40a187670495 0x16401380950272) (w 0x6c4697883e8273 0x50e0d88e591a9a 0x13a60d88ebb1075 0x1c3c4238263158d))) (q (q (w 0x21343e3831b0826 0x13a475d80d50cae 0x6c406a81430a46 0x20fc69e87c68287) (w 0x3542918eed0362 0x397c42344e98362 0x3b6c774826304d6 0x20ec3e3809715e6)) (q (w 0x45c3f288371086 0x35415a86250362 0x50c27485251816 0x6c406a80590272) (w 0x238a02cc027012a 0x26ec30c88b9074a 0x50e29181b10273 0x174c1a0820903d1)))) (q (q (q (w 0x107c50c86df0de6 0x6c4480869311e2 0x13a63fb88cd110a 0x3044280ca4b11a9) (w 0xad450281ff049a 0x107c6d9893c8a23 0x14441a086df11e2 0x158427481050202)) (q (w 0xc2418586530b2e 0x13443fb88cd110a 0x133c26b87dd09a6 0x3540d888b90d66) (w 0x14460d885e089d3 0x147632985b311b5 0x45c288830909d2 0x6c435984cf0286))) (q (q (w 0x236a274c5231172 0x13a4131826b1bb2 0x186406a81430cae 0x16477280951376) (w 0xc2c5024143804e 0x39a44b3890303fe 0x238a274c0970362 0x4fc387830f0ad6)) (q (w 0x13a407a814f032e 0x45c77584150f3e 0x226c04b82b50362 0x16cc471414f81aa) (w 0x9ac46d830f09d3 0x66436282b28a23 0x158630e84710a52 0x191c3218e990679))))) (q (q (q (q (w 0x1a3c47887750dbe 0x2ddc74e896c8ad7 0x15842b5819702a6 0x1444274861d0362) (w 0x101c20685d90b2e 0x53c131826b11b6 0x23343fb889b012e 0x3544dd8657110a)) (q (w 0x3b940a185250c32 0x1b4013809500b2 0x16602983aa804f 0x50e15d82bd1cd1) (w 0x50c1a08ed51205 0x53e30b88988287 0x54e0f081df04a5 0x23c44bf86df00dd))) (q (q (w 0x103474e406f8d1e 0xd3c1a88b6283bf 0xaee32b89ec83c3 0x3a8414b89c51319) (w 0xeae50a861d1186 0xeac274c0271a09 0x144601388a10612 0x1586659893707b1)) (q (w 0x652168c2d11141 0x32cc16580f50862 0x1f5445788c7143a 0x36c4e84431941e) (w 0x144445082d10862 0x13a401388c5142a 0xb466598eb881b7 0x148c44888a102c2)))) (q (q (q (w 0x594168443181aa 0x1e5421886c7131a 0x224450a88a10ac2 0x13a406d80d50a46) (w 0x36e288802700da 0x137426c838b0ec1 0xb4632385d30c86 0x285421383cf1319)) (q (w 0x40c1d0898c884f 0x2854213852502c2 0x68c4a387d509d2 0x1864013806d01b6) (w 0x26da06dc0271142 0x148c457830f1b7a 0x26dc43a84b68207 0x35408183a1918e))) (q (q (w 0x13a401380db1082 0xb441578642884f 0x166466d875d0ef6 0xc3c15a820f0d52) (w 0x42c5a442d184d6 0xefc60e44318596 0x15142188299131a 0x2b2226ec5230cae)) (q (w 0xb444608511850a 0x230c14d84dd117e 0x1fc406a86250c3a 0x148c45788a110e6) (w 0x109c4a383a1136e 0x9c06d884109d2 0xe860138cf885a3 0x26dc291815513a1))))))) (q (q (q (q (q (q (w 0xe844138103118e 0x35416887d50346 0x9c06d88411142 0x181c1358caa8207) (w 0x26dc30e88c30bc2 0xb443ea83350346 0x22bc081830909d2 0x210445080d50a46)) (q (w 0x231a081c02701b6 0xc3418787d5096e 0x21d44db8d6b063e 0x40c4488a49012e) (w 0x9c45080db1082 0x85412940db81aa 0x17a44c6421585de 0x62411c824101da))) (q (q (w 0x25dc03e818d053e 0x26dc2878ea117ca 0x36c0d189470faa 0x1b408185251492) (w 0x9e01388a110ea 0x63206dc18b06e5 0x2fe45b041038bba 0xb4632b8c8e853f)) (q (w 0xc7e0dd81bf0f01 0x211a19acc3b1131 0x188445343a18826 0x225a25bc82d084f) (w 0x300a26ec8950b32 0xe8441d44e98c42 0x158666887d08743 0x15ae24e80ef026d)))) (q (q (q (w 0x163a2c3c03d15cd 0x22622c8c6570466 0x15543b745dd8826 0x17a631b8635093a) (w 0xa7e2b88657053d 0x33ba2f5c5b10da1 0x9c4d34629853e 0x19b63688cee8c5b)) (q (w 0x10542ec82850f11 0x1aa62d9867b8cae 0x132a361c4a90a49 0x1dba362c39d099e) (w 0x2152363c6071636 0x17b431a46fb8c3a 0x1c6e0d287c88e1f 0x18a23b2c20f1645))) (q (q (w 0x18a642988510a8e 0x3d467882631cd1 0x7ac1658c270eb2 0x159430485ed17f6) (w 0x15c471b829f0c76 0x18b442887ff0cae 0x18a4673802710a6 0x143c42c85251c52)) (q (w 0xa7e013862d1d42 0x21440b585ab0cd9 0x81c673416b90a6 0x9c14f885902d6) (w 0x81e0d28aac82d7 0x305c07a818b0f92 0x38f4363847d17f6 0x215c42889cf137e))))) (q (q (q (q (w 0x10a45c78640853f 0x1dcc42f84af0b32 0x1b5448985110e46 0x55c359876519e2) (w 0x10c41458297106a 0x215c42c84d510aa 0x4fc52845ab8a46 0x1acc590808b106a)) (q (w 0x38dc67887890bda 0x148c42b88590a22 0x1d9452f8af88a23 0x2f8416488350516) (w 0x1ec3268cf08c53 0x42c398898b0a5a 0xb2c23e812d0ef2 0x17b431d864106e6))) (q (q (w 0x17a42aa85fb0c12 0x144442f85990c52 0x13544e785ab0a82 0x143c42c829f10ca) (w 0x214431688551d42 0x215c42e87ff00da 0x1b6013816b0a46 0x262c1df822518c5)) (q (w 0x273c2a284310532 0x3a840b5852300da 0x1b631680270cae 0x1ee431861910a9) (w 0x217a013c02700da 0x1902036c4130d52 0x7346a0412d930e 0x8961188c0c82d7)))) (q (q (q (w 0x69414fc145032d 0x16ae6338e828a23 0x16ae2d58e6d105d 0x1e62040c0810e49) (w 0x14422f4c8451d1a 0x211444a87d7012e 0x25c0d28e348a23 0x18a641f888f0fa6)) (q (w 0x3502316ce3b004d 0x5ac0f7464d8502 0x1e02336c0270c5a 0x35ba354c1a5035e) (w 0x5dc0aa46c78506 0xd2a3acc6071aa6 0x363c1a247678506 0x9c32b87798506))) (q (q (w 0x18a66538628901b 0x205640684e9015d 0x216e41d89451129 0x23f6423820f11a1) (w 0x3582487cb11004d 0x243c32b8123039a 0x19b640a866d004e 0x19b4013864d0695)) (q (w 0x3414013866d02d6 0x2060408b288c9b 0x2ef2336c1231141 0x7344c84815839a) (w 0x245e04b883a921f 0x85248dc90f004d 0x1adc347897f041e 0x332c42342158d26)))))) (q (q (q (q (q (w 0x203448d8d40923f 0x246e1908346901b 0x24a61848a071289 0x85634982150d6e) (w 0x70c3ea81451681 0x8544c881c3833a 0x23e40a8795011e 0xa0c32b866d0695)) (q (w 0x35404788410d8e 0x33b2047c8bf004e 0x19b6013834b039a 0x230433682811975) (w 0x19344068891011e 0x69456a408f804e 0x1b1e32b87708cdb 0x1e82314c6290f8d))) (q (q (w 0x227446e8771882e 0x1b1e11c86c6901b 0x1f52495c5450a85 0x1b1c047492d8342) (w 0x2d1408580148d8f 0x38c465b49358596 0x5143c0494d859a 0x25b667b826d0f0e)) (q (w 0xd2c0e686c71a81 0x1b1c6ae80270472 0x9c11c834b039a 0x26660138e390d8f) (w 0x224442081c30f29 0x94435c867102d6 0xd6449a894d03d6 0x8c411e83d31b9e)))) (q (q (q (w 0x98c67585251332 0xd1c5668345039a 0x23c32b80d50d8e 0xf4a0b5c0270c9a) (w 0xd142928bdd0982 0x23c32b816b0642 0x17a4459408f804e 0x1094766878682d7)) (q (w 0x3b7a0e1c19d039a 0xcb416980af034a 0x292429180af065e 0xb4e04780af004e) (w 0xd1414386a9009d 0x18b452480af159a 0xb4c04780af004e 0x25040aa8c66809f))) (q (q (w 0x9c57a808f0a46 0x1e52260c2d3015e 0x6740d083490502 0x6040e183468bd3) (w 0x13045248523015e 0x2bc01382d3009e 0xec452a404f811e 0x8f41e986530c9e)) (q (w 0x2be2918657068a 0xc943ac82250689 0x9c0278af11286 0x9c667804e8303) (w 0x7340918a568387 0x70c32b8347044b 0x60402780270642 0x60632b8224809f))))) (q (q (q (q (w 0x26420e1c3211cfd 0x13c68241818302 0x5560aa848c809f 0x38d2112c6b31a5d) (w 0x20fc55388b3042a 0x5543078e07044a 0x133c1a381cd033a 0x2bd419786530c9e)) (q (w 0x8f4057823101aa 0x148c57a832f068a 0x295c013804f011e 0xcbc1a3862d039a) (w 0x243471a4155804e 0x394c1d58840842b 0x98c3ca80af117e 0xd1c1a285e9039a))) (q (q (w 0x148c45788a1065e 0x9c0278af50faa 0x2be04781551016 0x55632b81231621) (w 0x2a72091c1231321 0x1e4441e8e8d062a 0x1aa411287d1115a 0x2a7471a42d3902a)) (q (w 0x1f4c45d8aa7062a 0x1aa429182d3107e 0xb4e5fe8ccf102a 0x3a3414582c50d1d) (w 0x20f410b80c5062a 0x1fb443588a30f22 0xb1611287d1115a 0x1e4c553821507bd)))) (q (q (q (w 0x1aa4162883f113e 0x1f9c1848d5a842b 0x65c3478217052e 0x22c45687d1028e) (w 0x28540aa8791113e 0x205435482d3042a 0x9c0278bfd143a 0x5560478523015e)) (q (w 0x1aa410ac2810695 0xb160138bfd033a 0xb4e06283151a25 0x232443e87d9108e) (w 0xb4a1d5c8dd0fe6 0x22ec45887ef10de 0x20f21efc83f0fa6 0x1fb443588a305a6))) (q (q (w 0xf7c11287d1115a 0x13c5fe8a1d058a 0x23c29180af004e 0x55401380af0302) (w 0xb4e0d286cc858b 0x13064a78bfd0449 0x85c1458e8f0861 0x254466480c5114a)) (q (w 0x21ac45188a7107a 0x13043e888ad0fda 0x13c5fe8a1d05a6 0x23c29180af004e) (w 0x5540c082c502aa 0xb3a0aac0af004e 0x6bc0a5418192fe 0x32422686c08297)))))))) (q (q (q (q (q (q (q (w 0x2afc5cd85e70c8a 0x25fc4ef877502ea 0x684653868f0d0e 0x1e5210bc3150116) (w 0x287415a8217121e 0x231c5fe87d5141e 0x5540278523115e 0x9c04780af01aa)) (q (w 0x48c420404f8c4a 0x5544508657009e 0x26dc01380af01aa 0x1eaa013c0d502aa) (w 0x152027c1b10356 0x30ba047c607134a 0x1acc09f883512d2 0x2da443140af9642))) (q (q (w 0x2bc30c84cf0247 0x2ab43e4863d139e 0x13c42a80fd090e 0x91c01388570f56) (w 0x3542057c5230a4e 0x9c0478a570c3a 0xd1c0e38527048e 0x1472047c3311c76)) (q (w 0x1cd42968425099e 0x1e7c04581990d2e 0xcc407e86191896 0x85e1988c4a82ab) (w 0x10942678de7114d 0x241441e42c58a5a 0x1cd434b893b032e 0x85c3c8808b058a)))) (q (q (q (w 0xcc42a18155113e 0x149c12380271b26 0x1ecc30c87be82ab 0x9c0478155058b) (w 0xc8c2918527048e 0xa040eb408f8662 0xb3e1a2834702ab 0x3f43df42d3865e)) (q (w 0x9c16944318c32 0xb2a169c527048e 0x23c169444d9bba 0x6ac0d287a2811f) (w 0x23e04780ae8983 0x3ab2057c61911b5 0xa041a2451d92a2 0x17a61418e5e8bcf))) (q (q (w 0x183e44d86191119 0x3502316c1c71a81 0x5e432945e98bd2 0x1a5c330825082f3) (w 0x71c2f4464d8d76 0xb4e1698331068e 0x23c169806d10a5 0x23e746879080db)) (q (w 0xb4e29684d51159 0x17a60cc808b0f0d 0x122314c9170c51 0x1fb443587d11d1a) (w 0x9c41e87b3115a 0x12a42938a1d048e 0x287429687350d2e 0x1efa330c4a90a4e))))) (q (q (q (q (w 0x1cd434b86191c42 0x1d662938d928d8f 0x22b228ec51d1119 0x148c44f47e7961a) (w 0x1cd434b851d8a3a 0x2ac23f3c7e70a5a 0x19b2405c7b119ea 0x1ed441f87d301fa)) (q (w 0x1a5c363880b0a46 0x9c3ac87e70e6a 0x1e8a363c527048e 0x13ac3ee48159c42) (w 0x243630c89059342 0x24d63e784eb1139 0x20f2486c90d0a59 0x1cd434b808f811e))) (q (q (w 0x2ac43bf42d385a6 0x6624a6c1571d1a 0x391c2f4494f8116 0x4e416945e9929a) (w 0x91c0138d930952 0x17a404741398a4e 0x91c01387350d2e 0x109456f408f8a4e)) (q (w 0x20f445687910296 0x109414188dc8297 0x12a429684d51d7e 0x121c5b0875685a7) (w 0x23c0a582d308fa 0x149c12380270272 0x71c1418d40811f 0x22d209cc345068e)))) (q (q (q (w 0x148c3c984250506 0x6740e3808f0272 0x1f62047c345068e 0x104c09cc8dd09d6) (w 0xf7a0a5c52d126a 0x23c0aa42d3943a 0x91c0138347068a 0x109475e408f8a4e)) (q (w 0x14b46a085231d7e 0x75c5ba8d7c82ab 0x179c2938247004e 0x5521efc347011e) (w 0xb3c24381c70506 0xd1c29387b5113e 0x121c45645e9868a 0x1a5c0ca47578f82))) (q (q (w 0x1d5c4a6cadb0e4a 0xb341fe80f5073a 0x540fc8dc50706 0x57431b861306d6) (w 0x364c14a8297027e 0x5544e18d7d08fa 0x17a41a381d71c72 0x9c04783df0a46)) (q (w 0xb3a0aac527048e 0xd1c0aa82cf838e 0x5562938247004e 0x253a1efce811171) (w 0x22c3bf45e981fa 0x1e424a7c1971562 0x35f409f894f1d16 0xb3c2938247004e)))))) (q (q (q (q (q (w 0x149c1238027068e 0x53c44d42cf8d2e 0x1ec407e888c829f 0x25a60cb8195012e) (w 0x23c0aa82cf0e69 0x24d4296408f8646 0x17640a541559b2e 0x121c76142cf8cae)) (q (w 0x195c0aa85d91b3e 0x5562938247004e 0xb3a169c52705a5 0x5143d4415582aa) (w 0x25a44058e210f46 0x55439a86970a3a 0xcb42938247004e 0x55604782410472))) (q (q (w 0x24404980cd0ccd 0x24ec062866d0dea 0x20ec3e78a9d091e 0x224c3d887eb10ce) (w 0xeac2098419113a 0x195c29683890bb2 0x34d42938247004e 0xe7450f8510818b)) (q (w 0x55c17984b1041e 0x1a5c33989790c52 0x34d406287350e56 0x8e412081550952) (w 0x23c1848657065a 0x1d6448687e6818b 0x149c12380270d8e 0x149c062832d0d86)))) (q (q (q (w 0x148c16940c5811e 0x46608c817482ab 0x20f43e8895111fe 0x91c01382250f66) (w 0x19143bd868b0a4e 0x1d5c31b8a9d0bf6 0x91c013852d08fa 0xb3e04783090a4e)) (q (w 0x21ac41e80490fa1 0x8943d988ad0fda 0xb3c2938247004e 0x5541a581d7015a) (w 0x9c1968239143a 0x148c0478527048e 0x1b1c2964049818a 0x556293832d143a))) (q (q (w 0xcb450e82250cc1 0x148c0248d9302aa 0x149c1238027018a 0x1260478321011e) (w 0x9c024832d0981 0x1260478527048e 0x23e0d781ab0efd 0x2a92062c2971385)) (q (w 0x6744c841558aaa 0x2be05788a6844b 0xb3e44e84dd0c8d 0x2b22169c48710a9) (w 0x186433d8863047a 0x84429841310be 0x2152010c5270a46 0x14b439a86971562))))) (q (q (q (q (w 0x8442b815709aa 0x13c41a87ab10ca 0xb4c2938247004e 0x149c12380270f56) (w 0x3882010c06d0092 0x215442984871556 0x9c02787ab0a46 0x632169c527048e)) (q (w 0xc0c182809d046a 0x1f24193816110aa 0x133c26a84eb10ae 0x27643286570a4e) (w 0xc9c181813f1561 0x1cd43e482970d2e 0x3f42968aad139a 0x35e2191c857090e))) (q (q (w 0x21521d5c1970e3e 0x13c04e82d30646 0x149c12380270f56 0x86010806d0092) (w 0x61c0c6846701e1 0x1b60e389908093 0x52a04ecb671c9d 0x19644c885bd0c5a)) (q (w 0x280430c809c8297 0x6640368cea813b 0x388408b880b01fa 0x2db40a587350d2e) (w 0x67417584c08297 0x38820a5c1170296 0x8404e42d38d2e 0x845b3409d866e)))) (q (q (q (w 0xa45114323866e 0x181c4d28b688963 0x149c04e8e3b066a 0x19642e4861d022e) (w 0x121c0a583370042 0x2db204ec3370042 0xcd20a5c3370042 0xcdc01080c516ce)) (q (w 0x2760a5809d0c3a 0x7b630389a503d9 0x1462288c3211835 0x8458a451d8052) (w 0x2d9c6844629866e 0x52c19b8021013a 0x21340ab88ba813b 0x18b604d84028297))) (q (q (w 0x1e1a330c06d0fa1 0x654045879302ae 0x51436b466d8332 0x155c32c467b89d6) (w 0x83c46b46c3954a 0x23ac46d46c7909a 0xcdc01086588eb3 0x19ec03687a28fcf)) (q (w 0x1ee43dd84250efe 0x166a33dc7a90f82 0x1f643cd83150116 0x237442388d119ee) (w 0x2d9c5b6829091d7 0xa4619b8021013a 0x20fa486cb6d1a81 0x38d449ac7c7028e))))))) (q (q (q (q (q (q (w 0x19ac1a24969832e 0x394c74682630d1e 0x20f40ab820f035e 0x19ae4528791113e) (w 0x2666347897f1449 0xc8c19b80211219 0x18a4191867b121e 0x85c6aa467b813a)) (q (w 0x2b3404e83230f76 0x2da204ec67b0662 0x17cc3b7835b1366 0x181c2ba8551093a) (w 0x1d6210bce3d137e 0x85c19b802116da 0xcdc01086591c76 0xbca198c67b0522))) (q (q (w 0x1a4c4bf86b71252 0x25c10781970d1e 0x26ec30788a512a2 0x8404e862916da) (w 0xcc430c8625066e 0x18a40d287d08c53 0xcc6198809d0c32 0x123430e84d7116d)) (q (w 0x19ac0e68312891b 0xcd2189c561091a 0x325c1a243358c3a 0x21b4197850f1366) (w 0x8458a85430626 0x1f9c2e48335066e 0x23fc3e943138646 0xcc4189432395aa)))) (q (q (q (w 0x27633d809d0522 0x272148c6250a85 0x85c32c409d844a 0x2db419a8d08842f) (w 0x3145b383370042 0x27619b8021013a 0x52189c953049d 0x2292198c359077e)) (q (w 0x121c45343358c32 0x366c452448d8f76 0x1ea4243883c8c53 0x1e8c24387d08cd7) (w 0x1d6639d89708cf7 0x23a23f3c32d13dd 0x170c63148e9848e 0x24a62e58962921b))) (q (q (w 0xbea2b9c5bd0ae5 0x195c35742fb8b9a 0x254e2e18af68d5f 0x1be24b1c0e11bc5) (w 0x195c38c46f98b96 0x26b62828b388e33 0x167a4d7c54b1785 0x704649459f8a9a)) (q (w 0xf6e2a683da936b 0xf624e5c1c11d81 0x6b473543d9835a 0x27465388c40939b) (w 0x17ca25dc4bb0609 0x182c4d649e58a8a 0x836142820c935b 0x30a20ddc1bb11f1))))) (q (q (q (q (w 0x35a445348f98b7a 0x27be1b88b6a93db 0x28063ce861d0f21 0x22fa503c33511a9) (w 0x2744db4a0b8b32 0x2d9c7138d30941b 0x180c4534a0f8c32 0x18bc5078b671c4e)) (q (w 0x2b52301ca0d03a6 0x23941474a0f81fa 0x2d9c07e88c10332 0x2c5445f820f0f6e) (w 0x22c12380c51082 0x26640cb4a158f2a 0x28544ae87d5028a 0x67419b87950116))) (q (q (w 0x3144208b15117e 0xc543b6495d918e 0x71c3db87d51333 0x83c463895d039a) (w 0x3144208b15117e 0x71c10b81ec838f 0x274450861d1186 0x16f452341c78c06)) (q (w 0xd6c2f941ed8ae2 0x66434685d2842f 0x3f4045859904da 0x23843ce88d311b2) (w 0x1d72346c61d0f7a 0x166413685d30c9a 0x1e4445288a70116 0x2a942b4868d115a)))) (q (q (q (w 0x27c40e9819d16ce 0x1a3658a81c70c06 0x2f5c6ba83e31721 0x43c006867709ee) (w 0x94422081eb059a 0x1a4c10586b71942 0x33ac30681970626 0x389c131893f027e)) (q (w 0x27c41928d6f1afa 0x9b45094441962a 0x1e7446c80fd0116 0xc4a4aec61d0f7a) (w 0x2544045826d041e 0x1e4445288a7107a 0x11046d381eb12ba 0x6743468e3b162a))) (q (q (w 0x180c4f881d30396 0xa0c2ed4441838e 0x9b418a859a8d1b 0x254641e89510116) (w 0x43c42d8dc51445 0xb241668299082e 0x284c34981eb0d6e 0x391c3c3808b0332)) (q (w 0x20243d1485b818a 0xc4c35c81450ce2 0x1dfa404c20f128a 0x202404587811332) (w 0x267c164495d841e 0x284c34781eb12fe 0x51418a808b15aa 0x1ee43eb879901fa)))))) (q (q (q (q (q (w 0x22c404495d92ba 0x216c4ae87a111ae 0x1e62404c0c511d6 0x216e10788fd04da) (w 0xc24347897f05e6 0x25b448f8345129e 0x2026062880904c6 0x1e444528951114d)) (q (w 0x31440488ad0fa2 0x72c58a819d16ce 0x71c4f8844103a6 0x14d41978650818b) (w 0x110406289bf0c0e 0x20f2062c603038e 0x69c3c041c78caa 0x180e0cf87d88883))) (q (q (w 0x110656b819f0881 0x2a92062c0c51321 0x186428046558ae2 0x229424587b89013) (w 0x253e20b862e91d7 0x37224a8c2950029 0x25b60fa895d8b96 0x121641e84851081)) (q (w 0x171c1148bd91a2d 0x1eec50787d8907b 0x172c50186f8933f 0x285e06a8a1583ea) (w 0x1e5250fc77518c9 0x352354c6a9125a 0x314496c6590b96 0x229c4cf8846818b)))) (q (q (q (w 0x289e26a852c933f 0x1eea4d5c32d1355 0x109445f46038c06 0x2d043cd4a2b8f32) (w 0x2e0458c4a3199ee 0x2946489897905e2 0x28c60ce81d31461 0x7c252ac3151655)) (q (w 0x1a644a586a70006 0x15346bf400383c6 0xa940fe80030a92 0x25143b282f304a6) (w 0x25fc53386b7041e 0x78e0ab868f0d26 0x212a0fec61d114d 0x72c51842a5890a))) (q (q (w 0x25c0f185fc890b 0x28c61978e7e8a93 0x295e1268ea904a5 0x274252fc09b17c5) (w 0x25441814a6982be 0x246648c833e94e7 0x1c6a54ec1c1030d 0x6c4429471b8362)) (q (w 0x2aae1958a72954f 0x217442b8dd510a5 0x4dc5218132955b 0x2ad60d8898a9487) (w 0x307a566c50105e5 0x11a40c74ad78532 0x23de03488f695bf 0x2cda16fc2df1611))))) (q (q (q (q (w 0x29cc1828069001e 0x3a45894ae794e2 0x2bce18682f295e3 0x2bd607280e70bf1) (w 0xc7c3e481b90f11 0x1b545c682f0863f 0x2942e68c8a95ef 0x6a43d841f383e6)) (q (w 0x2c2e11383069613 0x2c360078165166d 0x2c3e1db81650991 0x266e497826b1335) (w 0x20ea588c26b0ba5 0x1312589c7cf14aa 0x2c32262cac10782 0x10e45604b19877a))) (q (q (w 0xc6c53c4b1b86e2 0x1f1451288189643 0x15c45fc4b239056 0x2cce2cc85829657) (w 0xdca59bc3bb17ad 0x16940894b3990fe 0x236c36b87dc968b 0xf0a36bc8d511c6)) (q (w 0x105c3bf43c387c2 0x21942cc8dc296d7 0x1f2442b885d10a6 0x68c3c04b7590be) (w 0x55c2574b81835a 0x2e3647f871f1717 0x23e0478e490f6d 0x2172553caa71121)))) (q (q (q (w 0x215a5c7c8bf0362 0x55c1bf4b918362 0x68c3e94b938746 0x1f240cf87aa974b) (w 0x2f060d487a2975f 0x2f0e0a6831506fd 0x21425ebc4131081 0x83c5c94bd98352)) (q (w 0x398c07d88f49727 0x23d65c888ae81f7 0x35436f88f10bf9 0xbc43d286449723) (w 0x16640968d788f4b 0x29e44c38d78825b 0x2f760c0868e930f 0x154e31985530be5))) (q (q (w 0x2f025f1c1cb0dd1 0x282c4604bc18346 0x1bf62cc86fc9417 0x1f525f9c3a31589) (w 0x1c6e38d88590346 0x302e0fa827f04bd 0x2652606c2db0cc5 0x55c6294c158aea)) (q (w 0x98c19d4c179716 0x24ce499885e8677 0x352528c14d14a1 0x2f045d74c1d8df2) (w 0x307e646889c975f 0x309e3ef81a310c9 0x30a63e7819f0f61 0x3982615c1471859))))))))) (q (q (q (q (q (q (q (q (w 0x3b64408497392e6 0x1c141bb481191a2 0x30b60fb8c8086ef 0x5261bc949169d) (w 0x30bc0328c3b82b2 0x56436e4c3f9c0e 0x1c1461d83769883 0x30ee0ae8c4086ef)) (q (w 0x29e2620ca0b118d 0x89c00a497392e6 0x314e675824e9897 0x318e3e480cf10b9) (w 0x20844138b6718b1 0x31a60d888c498cf 0x1d2a63dc1b1104d 0x318c42b4c818d2e))) (q (q (w 0x32364798e6098c7 0xb1c00a802904c1 0xa470d4c8f852a 0x195c70e89149923) (w 0x324e1d18582922b 0x85a12ec25d01a9 0x16c41b9821786ba 0x2f0a2d8cb1d0c0e)) (q (w 0x8c1cd4bc389c2 0x2a245ff4023805a 0x181c10b8509132a 0x32560e587e68737) (w 0x20ec42280cf0f8d 0x59c53840cf907e 0x1ec44cc883a9957 0x39124ccc89d0f9e)))) (q (q (q (w 0x1e42656c19511fe 0x2340cc4caf8116 0x8a46fb85949967 0x32ee18d86448b2b) (w 0x28de16082bd146d 0x1bd2662c0730311 0x3002249c48f0926 0x332649d88f391e6)) (q (w 0x23c4665c6df1809 0x39841318c1c99a3 0x2fb46f74c1d867e 0x5c0874cd59c4e) (w 0x82c1668ca103e2 0x1adc3318a770d4a 0x7fc184831713fe 0x259c481869303d6))) (q (q (w 0x1f6c07e8e211cd2 0x33540e781c90f7a 0x20bc3fa88cb033a 0x389c44c80971cda) (w 0x22a45f688d904d6 0x11ec21583ac802f 0x1bd42e984810afa 0xfcc20784090ade)) (q (w 0x1a940f8800106f2 0x19a433187030e82 0x286435b8709049e 0x1a4c0ff82ab0e2a) (w 0x39a44b389030d22 0x9ac04b80fd1c42 0x7fc155869486f3 0x1b7c128833f0682))))) (q (q (q (q (w 0x9ac34988f10d6e 0x184c284853e875b 0x3d409b846906e6 0x128c75783ad1c26) (w 0x220c1bc87bd0a1e 0x39b43fa88811196 0x25c5f688d90c4a 0x5c4548e271132)) (q (w 0x1a56638853e8c27 0x1ef43ed850f0946 0x220c30981a90346 0xb743344017802e) (w 0x18c4e48d268c27 0x8f44fc8c91191e 0x1be41648da70462 0x1a960fa85cb197a))) (q (q (w 0x389c736882f1106 0x264200bc01701aa 0x5c4308ded03a6 0x5e7138bed11b2) (w 0x2c54381c5470acd 0x335600b85429393 0x2a660a28a991981 0x20bc04e826b10c1)) (q (w 0x336e66a88c31cda 0x10de223846d086d 0x100451183bd0e6d 0x230a223c5230b92) (w 0x236466fccd51a9e 0x151a682cb6119df 0x43465b8d270456 0x7d44fc8cbd0592)))) (q (q (q (w 0x226404b80d50b96 0x8ae736882f1106 0x18dc287860d01b5 0x135c26a87db11c2) (w 0x36e66a88c31106 0x15644fc82271b4d 0x172420083fd004e 0x2a4c4704d138c76)) (q (w 0x204c3068a1919b6 0x234c4fc83730e42 0xcc403483b3095a 0x39b44178883073a) (w 0x143c2b48d130e6e 0x236466a863b0c6e 0xa6c39b80db16c2 0x111c45b8e6d105e))) (q (q (w 0x125c6ce8d0508da 0x1f6a06dc47d19aa 0x6c40d2886117fa 0xd2a14dccd51186) (w 0x7360e6809d1ae2 0x20bc44182770df1 0xeb440943319cda 0x1fd446581990662)) (q (w 0x218414d8b6111b2 0x20bc66a88c3039a 0x36c11541cd9cda 0x11f468281cd010a) (w 0x11c446184870c32 0x36e24b8cd51b3a 0x73404980911b75 0x30c3fa88811196)))))) (q (q (q (q (q (w 0x32f44098b6111b2 0x230c736882f0216 0x236406d8d4f19aa 0x121c23f847116c2) (w 0x186424184971b3a 0x36e23e8cd51186 0x220c37c84251a21 0x3354461809d01aa)) (q (w 0x736736882f10c2 0x73446c827d0df1 0x220c430809d01aa 0x33544618e6d105e) (w 0x33542ee88c2839b 0x20bc44186f88457 0x89c150429b9cda 0x20bc0fa89f90592))) (q (q (w 0xa86051800f1cda 0x159c2a3858b07f9 0x32dc6e283831922 0x173415081f50592) (w 0xa86736882f1106 0x9fc6c8422b8456 0xa6c150822b11b2 0x20bc65e8cd51186)) (q (w 0x28c4fc422b9cda 0xa8607b86668537 0x22c147c28f0331 0x24007810e8663) (w 0x33540d888c2875b 0xa142ed43b3839a 0x150c24bc5bd0ae2 0xdec216847a8b17)))) (q (q (q (w 0x24c37886f3178e 0xdd40b788b6885b 0x9c0858403088e 0x10b40f482dd0f7a) (w 0x24c048841f0832 0xcfc0cc82ab010a 0x1b9c34b87130682 0x220446587350e56)) (q (w 0x734736882f0fea 0x104c44c85c919b6 0x204c07a83b301b6 0x5be66a88c30456) (w 0x34e22480d31471 0x148c32f8151116d 0xdd41bd84030dee 0xdee44c87f51102))) (q (q (w 0x30c0a88447116d 0x17760ff824c8893 0x3a7418e81e905da 0x1c3338bc70db2) (w 0xcfc15581710892 0x1c5c37386bb0682 0x244069837b08f6 0x6540cc80850126)) (q (w 0x7343fa88811196 0x104c44c85c919b6 0x14b4115881301ea 0x36c0b78419083e) (w 0x1e66a88c30766 0x83c45b82070639 0x42c31f88e7088e 0x7fc3de85d3049a))))) (q (q (q (q (w 0x1d3c0f482dd0412 0x232c042842d0db6 0x39b441787f51102 0x14b407a84131132) (w 0x36c0b78419083e 0x1a4438a8cd51186 0xaac34986b71432 0x23c436f833f0682)) (q (w 0x8ac4098cdb000e 0xc72069c1cd0766 0x3a4427288e7041e 0x19a436c874d0ba6) (w 0x1a7434d89af03d2 0x34c509828f03fe 0x1b7c1a0833f0556 0x1c34988f11432))) (q (q (w 0x5bc296841f0832 0x230c3fa88811196 0xecc07a81cd19aa 0x204c66d80db0c32) (w 0x22a42c588d90456 0x36441be84a6800f 0xb942b28461022e 0x16f42b88b611c6e)) (q (w 0x39b445485430c32 0x1b2c0f58cd51186 0x284c0ff82ab0d32 0xecc13489cd0116) (w 0x734003879d07b2 0x1fd4115881301ea 0x1c66f40d39196 0x1c06988d8800f)))) (q (q (q (w 0x7c0ff8a3a800f 0x94412780cb00a2 0x1a5c35d8199032e 0x2d64126401f8556) (w 0x34e2de8ac68197 0x22da0b7c65311c1 0x2fb42a141718f86 0x83c60288e685db)) (q (w 0xdee1768cee863b 0x1344215857d12f5 0x19a435586f51d2e 0x23821d9c24d0cc6) (w 0x297c21a88d30b32 0xb743de80271242 0x1fd444088cb0766 0x336c0e68cd51186))) (q (q (w 0x8ac40982ed11b2 0x1c16681eb05ce 0x26ba1d9ce6d105e 0x10b62e982098412) (w 0x111c45488b70766 0xa541288737010a 0xb3416581eb03f2 0x336c00387f50556)) (q (w 0x107c1bd822b1026 0x104c44c85c90832 0xbb446c8cd51186 0x10d21d9ce6d105e) (w 0x23843ed844982ba 0x1cdc45b84d509ae 0xb3417f81f9088e 0x20bc0038cd51186))))))) (q (q (q (q (q (q (w 0x934042820b1cda 0x336c10082ff84a2 0x1cc429684131132 0xbb446c892f0dca) (w 0x230c0e6822b1026 0x13440b8444799aa 0x111c2b7873f0d3e 0x106420f88811196)) (q (w 0x14b418484131132 0x236449786e50e62 0x734115881305da 0x5ba0b8ccd51186) (w 0x133c18485970c7e 0x5bc0b885d282df 0x24bc37287310a5a 0x204c66d81cd0766))) (q (q (w 0x236466a88c30456 0x7ac17f417185da 0x1d6c398852d059a 0x204c66d800702e2) (w 0x230c20988990456 0xc2417688d919aa 0x10b20b8ce6d105e 0xd040b782ff8556)) (q (w 0x1cc436f87530a5a 0x1fd40b886b91216 0x8ac4098cdb039a 0x236466a88c3083e) (w 0x29ac2e9416f85da 0x242c36f83410412 0x236466d81cd0fea 0x5c6115881305da)))) (q (q (q (w 0x3044469820f0195 0x336c0038e6d105e 0x32e424822b1026 0x3354461841f02e2) (w 0x27fc18482ed11b2 0x212418788e10616 0x5c626781cd02de 0x234a1d9c5dd14ed)) (q (w 0xd041d9820f1822 0x5c43ae86e70d76 0x39b43fa88cb099e 0x2364115881319b6) (w 0x238418589ff05da 0x7340b78849061e 0x1ef416e869a82e3 0x1c4418e850f0e9a))) (q (q (w 0x8241d980cb0ba6 0x1b9c35d8a190682 0x5c429687350e5e 0x27fc187830b11c2) (w 0x232c441816f1092 0x336c0e68e6d0fea 0x107c46f822b1026 0x236466a88c30832)) (q (w 0xeec45b40cb85da 0x18f41ed8e0509a2 0x5be2cb88d31102 0x2fdc45b83bb1c09) (w 0x230c2cb816f11c2 0x236466d81cd19aa 0x83c469820b05da 0x1f6a0b7c22b1026))))) (q (q (q (q (w 0x2fdc5cf88e11822 0x9440428db9116e 0x5bc2e989af0402 0x7343fa820f11a6) (w 0x107c115881319b6 0x335446184131132 0x5c626782ed11b2 0x12c068801d16ad)) (q (w 0xbcc1778919148a 0x39b43fa888102e2 0x336c66a88c3138e 0x286436f89131216) (w 0x23640e68e610dc6 0x5c6115881305da 0x12c068801d180d 0xbbc48c8a451d46))) (q (q (w 0x148c59b401d85e6 0x1a7c22284d1116e 0x234c2e9856f0e7e 0x79c00e820f02de) (w 0x1fd444088cb02e2 0x226420c841f1cda 0x230c4e384cf0826 0x244c4858cdb19aa)) (q (w 0x39843718a190dbe 0x204c17688d9039a 0x2d6448c401d8456 0x23640e68cdb000e) (w 0x20bc115881305da 0x4fc63f40079cda 0x22dc5bf8ab10fb6 0x9c29188a90f7a)))) (q (q (q (w 0x12e1158cd516da 0x3a9418380e90e6d 0x148c0b08d7b1246 0x316c26a87db116e) (w 0x1c105804b11c2 0x133c478801d1092 0x32c73089c70dbe 0x230c20988990b92)) (q (w 0x236466d81cd19aa 0xdec115881305da 0x36c45440078522 0x7c19f4007800e) (w 0x65200ec6e70682 0x7e07b811f018e 0x230c0e681b1000d 0x36bc29d404b99aa))) (q (q (w 0x118c09780f0818f 0x34665186528197 0x2eb206dc09716c5 0xc6c73040e9839e) (w 0x5be135801c825f 0x38120b8c01d0eb9 0x8fc06041cd8976 0xbec051801483cf)) (q (w 0xa5406f83068457 0xc1e4ef84b28523 0x216218ec1f50acd 0x1c142ca437b8042) (w 0xeee290851f1a8a 0x79a1edc19d0a7d 0xe8c46a41e78472 0x111e7698136885b)))))) (q (q (q (q (q (w 0x22fa230c3e10789 0x2ca231c7951ca6 0x15225dc5710b7a 0x6a4710456f8656) (w 0x15c40598b168afb 0x55c5b9893a8b17 0x177660983aa8b2b 0xc8e1918cad107d)) (q (w 0x199e2e082791a31 0x35a07dc1a901f5 0x183a34fc995007a 0x18c53046ab8a42) (w 0x151448682d10776 0x8a428f85210cae 0x1b662908e568777 0x181c197893f0691))) (q (q (w 0x1bc602a889c8db7 0x1b6e30385330db5 0x356a37bc1cb05d5 0x25fc589828b05d2) (w 0x1f3c270883b02ae 0x30a4347880a85d3 0x227437b899905d2 0x223444781170db6)) (q (w 0x1b6428f85210d56 0x45e29089f10f62 0x208447886df1839 0x21a40d480fb1562) (w 0x165c4ec84dc81f7 0x1b6e32b8bf485d3 0x98c40286f91041 0x2254666820f0c42)))) (q (q (q (w 0x21a410582e90db6 0x71408146f7912e 0x138411982350f9e 0x19142cb82e9099e) (w 0xbcc48987730c86 0xc3c07d87b10dee 0x1824318889d06e6 0x225c43485fb0c0e)) (q (w 0x223c41d8157111a 0x45c42986d90a3e 0x40e35585750a42 0x3ec184830f0de1) (w 0x18dc757852f0f62 0x1aac44688970206 0x147c447883b02ae 0x148408b88530db2))) (q (q (w 0x1ec418780fa8207 0x18ec71e84a3113a 0x1b6408b88530206 0x223c44b883b02ae) (w 0x1aac290888d0a3e 0x40e0d48ab081f7 0xeb408780df186d 0x92c2f68e090596)) (q (w 0x128c5fc861d1132 0x21a432b863b0c6a 0x3ec3558521111a 0x20842aa8be0822f) (w 0x223407d81170c42 0x126462742e98a42 0x2bc46b246d98a3e 0x182431088211566))))) (q (q (q (q (w 0x223417486d90c6e 0x45c07d86ab0a42 0xba61948ce2822f 0x148444681171771) (w 0x4fc26784ae822f 0xca46f583030ca6 0x1c943738c1c8d57 0x21941d181a30966)) (q (w 0xc8446e88d70fbe 0xd741848329064e 0xa5c70f82b88db3 0x1aac6ca84b28573) (w 0x352a355cb4f027e 0x375c45288d71aa6 0x8dc355872114ba 0x45c36c83010416))) (q (q (w 0x150414b8b4f027e 0x1b6623b81948d57 0x68c60e86df11e2 0xc9c19087df10ca) (w 0x11d41f946f18612 0x25c34b870b0336 0x375c40b874b0e92 0x1bc4180820b0436)) (q (w 0x235c1d18b4f027e 0xd7408b88dd115a 0x3a7c15c44758a82 0x2d3c28f86ab08ea) (w 0x354c1ef4475852e 0x147c45d83291bd6 0x2bd45a446ab852e 0xa5c5a786ab08ea)))) (q (q (q (w 0x387c5a744758a3e 0x70e0e981c28d57 0x194a378ccd91159 0xca474f8deb1c1e) (w 0x11d428f86ab0de2 0x187444f46ab969e 0x30942a146f7916e 0x14340b48011132a)) (q (w 0x255c32883050a5e 0x265238bc3290a3e 0x12c30e886d1b12 0x1c5c28286110a5e) (w 0x18f423a86ab052a 0x1aae5448d8888eb 0xd9c1b787178c22 0x16dc5cb85428e5f))) (q (q (w 0x220a39bc3290ca6 0x1cdc39fc86d0c3a 0x1d3604b819a8e6f 0x1e763d180fd1965) (w 0x6740e981d10f02 0xbb617688a68f7b 0x1764120886d0ccd 0x2522e0c5c104fe)) (q (w 0x9fc0ce85c10696 0x6745de80948b83 0x1f6e0ce8bbc8ccf 0x1fd63ed81a910a9) (w 0x1f6c402c1a310a9 0xf463880e89027 0x205e05e80bf07d6 0x2b3a417c2d714b5)))))))) (q (q (q (q (q (q (w 0xa4060813b07d6 0x176440b882f0072 0x1f443a38657004e 0x21b43fa87b31026) (w 0x215433385c1033a 0x20122e0c2850fb6 0x2a244a14667844a 0x14bc2d08ace8fb7)) (q (w 0x25c407681408b43 0x1f440ce81a90f66 0x89404a88550cce 0x199c3e88095079e) (w 0x2b8c2b24141844a 0x170429f85658946 0xac01687470cae 0x6a43d980390172))) (q (q (w 0x5040ce822510aa 0x1fd4739813a8feb 0xe40ce80b90052 0x21540d487b30282) (w 0x3a209dc667044a 0x21b409d807f0306 0x6a43d986670fa2 0x4f209dc22510aa)) (q (w 0x50401c813b0b42 0x21b43a381a90f66 0x1f441128855033a 0x180405c413b8cce) (w 0x67443680e900fe 0x21540d487b30072 0x199c3e8813b05ae 0x2e20a0c225012a)))) (q (q (q (w 0x39cc0bf81350052 0x1ecc01c819d0282 0x4ec16b88550352 0x89404a86670fa2) (w 0xb40158564826b 0x5ec0be80b90a7e 0x195c3d98039026a 0x4ec16b87470352)) (q (w 0x215404a85c1033a 0xea433387d1044a 0x1eca016c22510aa 0x6840d387d117fa) (w 0x215209ac02d0f22 0xb43c88135035a 0x149459d8026826b 0x119c079413b8cae))) (q (q (w 0x264717897081e7 0x2294310882a8283 0x166463b88ac82f7 0xe2c4d7417d8b2e) (w 0x50e04b814282ff 0x60e2b882851a75 0x88c6818dc702f5 0xc9c52d83051aa6)) (q (w 0x39bc29543a99286 0xc241958d03144e 0x119e4a18135008e 0x119c182820b0751) (w 0x1ce40f28183114e 0x30ac09f8c6f0fa2 0x28843ba8731032a 0x1b84372809311e2))))) (q (q (q (q (w 0xd0448187910dbe 0x390468082d5139a 0x196401385230f66 0x223471385c91142) (w 0x4d443587ed0286 0x208c736861f1286 0x1f420a1c247008e 0x135426b88ad0ade)) (q (w 0x16a43f04183899e 0x37942e5821b1c5e 0x11c436814301aa 0x65407f84368753) (w 0x107c20c8147095e 0x1dd439884670fa2 0x1b8437288f112f2 0xc2419f89c70dbe))) (q (q (w 0x187c09a88a30752 0x341a07fc8a11046 0x36b407f889f0a46 0x3ad4450814301aa) (w 0x3fe0a180d51286 0x50c06a8ec51285 0x227c291888d1d86 0x250c45080ff0306)) (q (w 0x11c0a180d51b5a 0x379207fc8231cda 0xaf41848195027e 0x1b9c34b8341067e) (w 0x1d740be85d28307 0x4d42b489eb0306 0x136432041839cda 0x279c37985fb1a06)))) (q (q (q (w 0x7945fc87390c6e 0x15fc20784090a82 0x21ac43688a302fa 0x22341d185cb0c3e) (w 0x60c28f8d011c4e 0x36b407f83bb02f6 0x250c0a180d51cda 0x1dec3a580471046)) (q (w 0x10de2e58c328753 0x60c21b83a9114d 0x3fc6d683bb02f6 0x208c736814301aa) (w 0x1eca1d4c0471286 0xb5616a863b0946 0xb541a086e70751 0x3fc1dd817b0306))) (q (q (w 0x4d40a180d51b5a 0x11c4118e6d1286 0xc8413a8d1681ff 0x21b42e581438436) (w 0x15041ba85628307 0x299c384857f07e6 0x39a4347869303d6 0x22842518e411c26)) (q (w 0x2fb44a142d58826 0x29fc55d8ec88753 0x229c20988a1093e 0x21544a1886d16ce) (w 0x10de3e1888d01fe 0x147c45083a91d85 0x10de3e1888d086e 0x384c6818c8117e5)))))) (q (q (q (q (w 0x2fb47208055114e 0xfbc29284a30a5e 0x208c7368943026a 0x1b43c844679a02) (w 0x229c10387d1084a 0x228401383a91c82 0x1504233888d1c4e 0xc8406a865717d2)) (q (w 0x60c21b8d0108fa 0x119e02380ff10aa 0x223404b83a305a9 0x196445385c902fa) (w 0x10dc680846716ce 0x11c0c180d5026a 0x208c73680ff10aa 0xb564a1863b1286))) (q (q (w 0x93a21bc1351d59 0x4fc182820b0e86 0x60c06a817d086e 0x198465744378642) (w 0x9c3d989551856 0x1f0c45086591a02 0x10dc4468e270b92 0x1a5c510818301aa)) (q (w 0x174c3ae87530d76 0xb542b489eb02fa 0x11c4118e6d1286 0xdca0bec0ff10aa) (w 0x2fa42ba82230db6 0x60c2e18b1510da 0x182402380ff10aa 0x5f4452854519fa)))) (q (q (q (w 0x3fe4a188231cda 0x22320bec027094d 0x340405084e1130e 0x340c09f816302f6) (w 0x25243e88b4f13b2 0xc9c120832912e2 0x28fc0a080990612 0x9cc3c88c2d0436)) (q (w 0x172c07f826310da 0x208c736818310aa 0x36b456488a7008e 0x26607f82631286) (w 0x9ac42a82631869 0x11c04c80d501fe 0x3fc1318943085e 0x2663048d8a808f))) (q (w 0x3fe120823d1079 0x32a20a0cbfb137d 0x60e2008403075e 0x265416ac4a115f5) (w 0x1a7c75944018eee 0x10be0e786370c1a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,34458075451054643992657959),(2,36271648783038509220282407),(3,16241279008),(11,136905439846514),(14,8782530966338704686193726175051790),(15,86448526675474819022266387),(16,1004403328727646255),(17,1044953874295808135),(19,123160269013145),(22,9731489825),(27,119859250946183),(35,1491030),(36,56825417187140972361957516),(37,1982578),(39,105563317608481),(42,1139547611231649980),(44,12175328513094859710491),(53,1121512869139595417),(54,12953297041),(55,86742825904327642453377050),(61,16644571200),(64,37782879876059934501347342),(71,123155504037921),(74,12886425686),(76,9187582064222363287746),(78,106115153797167),(83,71939277553793149130899590),(87,16644964464),(89,15973810371),(90,131951059804239),(98,14899749047),(99,8302034738949941076121),(101,119307817361554),(103,4746623651378161906564458566909966),(104,1139543212849725660),(105,16712081584),(106,1425454),(107,7969948290934929301640),(109,2914918868504595922970),(116,8302025737250526142609),(117,16616891588724640790009755555990806549),(121,121506505072786),(125,1080987620593844302),(127,130307900006575),(129,1288077326546059289),(136,12215058583),(137,71939794188743398680805580),(139,131956496654414),(140,5760432135305116150217077826986007),(145,9335146996965649088576),(148,1139547611231649853),(150,309520072839559989372977274906),(151,96718677764131256539545629),(154,704545),(156,9298239962829606887517),(157,8265145767598100783249),(160,9335174031208602943641),(161,1071963376895615151),(165,1135026965348057115),(167,136355683876942),(169,166029410197518),(170,1135044011537227943),(179,107214867234971),(181,708172432675303137889025908768),(183,8782563163055632542854562621685774),(184,7484456751704997779061102092746766),(187,9335151509913206481083),(188,9335115454173991379099),(189,15704965226),(190,8265145767050023076014),(191,540489683134906402),(192,126039482375448200147861563),(193,71939277607844043455742094),(194,8154433764212744593544),(197,16980222109),(221,4612122915974116999197),(225,123708011667601),(227,1116994972370542650),(230,71335294322376649089564828),(238,139102986404011),(239,123315045737123898500702274),(240,355821206349496334),(241,710612040883680386502728474638),(242,23757471843),(243,103914587431048),(244,1819509228529057826),(246,16712081457),(247,16980123808),(248,1324087979945549830),(249,113811735830663),(254,16107069552),(259,436899197539819542),(260,4427691495237410521122),(262,9187564047073665368209),(266,12953321617),(267,16376553667),(268,1342130966965346314),(270,873794546454290578),(274,1581089),(277,62569069289981063516536975),(292,1059696320886729280101571313679),(293,113261912186958),(301,12214992912),(302,1071953479747092526),(307,76473745582605977626615953),(312,133056477839526),(326,73450287164278607306702986),(327,1771099123350495215630),(328,842273747041968275),(329,11289920813158069854226),(333,932345739925078155),(335,1288061931168702478),(336,123615100178949695544049670),(338,1117015865373171770),(345,517249969341432039186687935647780430217282),(348,8966099507358228242570),(349,1139543211842838704),(354,16644243480),(359,940910601039015841510602686524),(360,71032730835103358228185226),(361,15975272224433916608537),(362,1013431975439179921),(363,842259452384034902),(367,11806461178465904492561),(372,139102986543291),(373,12953321629),(374,16241262678),(381,932341341542989959),(383,7464223873909382432404471812587554),(387,1878051077896093722),(392,11585037196439035723823),(393,1771099123350495248398),(398,1071980969417171119),(399,864776900026572833),(401,10552519497145680920598),(408,1771099123350495215633),(410,15704465514),(413,1441249191900184632),(417,5903665252850925158535),(434,14794739153262386675778),(436,55012028430693032319352968),(443,73449401725068867697614982),(444,1338198536158800365239070529739607132325806105),(445,8265145753304180457519),(447,27808651491857247890653210),(450,113263121064070),(455,9150688575524651647196),(461,9335174031211086225629),(464,1080977172749623354),(466,4612122917624860860448),(468,1974454),(469,32342160285471891928596494),(470,10201784459),(473,6125535305539846956169048141152290),(477,8966176089445299085487),(481,1053963823470985419),(482,981897982156300426),(483,1053955576194228362),(484,1053962173263995018),(485,1053962173398212746),(487,12550643851),(489,130857655943345),(491,6368958896100940945220406138454056),(492,292766964282212369),(493,123709823844385),(495,16644784218),(506,8633724794875492786192),(507,32342123274879160088264721),(510,113813011087502),(511,9335151509361906958493),(512,9335065933272002535569),(514,71939277553795349765021835),(531,16107044919),(534,9150638968849547518027),(535,626472923812681147116990701713),(536,136349643104279),(537,2028466291749516060052333485178886),(538,139100771532939),(543,119860996235410),(544,85772108693537),(545,133055538421906),(547,74054676251068184176828566),(548,139100771557515),(549,7343049349592778218679346689310730),(550,8043604672736178430090),(552,1139534415682314393),(555,20771479611373918284407259527203119136),(560,995415378242396298),(561,4746638487916962420415619037257760),(565,73752592536779443454320793),(570,626470204061668955872046833847),(578,708174246322318525155548987471),(582,1080947480969617497),(584,8080601748622762098766),(585,123314123386405014953541657),(586,123155503849561),(587,16712081553),(597,136904365957321),(600,122059683455111),(603,16107618416),(605,16712081603),(608,85772108308513),(609,13355924648406880313355),(610,67103500542408132340056203),(622,8855491110951476633678),(626,123314123386407213708361757),(628,1080977172481187927),(631,2028478672963555933725056765018140),(634,3394610782210772647958),(637,1139544312226996437),(640,9150639005139001606187),(647,16711753881),(648,1094503915020837047),(650,1032515441575152628214060523546),(651,1135030266232520860),(652,1094477526070509718),(653,1135028616763613340),(654,8965959893569615552647),(665,1121530462735163553),(673,2031858),(675,16242262243),(676,282282671080404632232341659680),(681,9187577560621595115719),(688,16241623068),(693,9187437903399454187670),(694,1914073277308387342),(697,16174882992),(701,9335043381186522202257),(702,10551929466764516515865),(707,60754426100887966954143883),(709,9187564047074604990664),(712,1062978719844131005),(713,1139547611231772854),(714,3357676757270472687630),(717,32340979549718945017839630),(719,33853944816845430664527938),(721,200119438671981),(723,9298276025712023183453),(725,1982646),(728,76473745663681218024734920),(730,11585379470010715684887),(735,10588994101595125514272),(744,18777373921608059592012769921887248418),(750,4564091871485010826522934976397326),(752,55311713847557664968933408),(755,12953550993),(756,10551929449170115698705),(757,139104932995277),(766,10551947481162623344672),(769,1080949682677350433),(770,13724918087124272185396),(775,16644685902),(777,123616354697175890374443033),(781,12765583798204147130397),(785,136352327458880),(788,1053965468308422745),(789,1121528814138826838),(790,8781650092015765037195),(791,16644177936),(805,134706416558269),(806,15975704552955713945614),(810,138555177189617),(813,14351864145614343323654),(814,7637672708777528352904),(815,14499438098204019736582),(817,1747451634491129890),(818,14942159955973048975366),(820,1842027226665910306),(821,837753100084912186),(822,86446239720610822038487062),(823,3023169),(824,3514655),(825,3547451),(826,71032583247640519492722845),(827,119857237680263),(829,702645111263797276),(830,65288709594692868663033990),(832,3449113),(833,3547417),(835,3416349),(836,136905372819661),(837,3547421),(838,132507124957377),(842,8302007720652993462429),(843,3547423),(844,1769969632627982370),(845,1787984031137464354),(846,1805998429646946338),(848,1801505829296980022),(849,25942769225122153478127861994331950864809295323162),(850,1089984372541939887),(852,123155772473377),(853,1121520015965233346),(855,1004403334030155911),(856,11031603362225638146114),(857,3579082731498989117472),(859,3481903),(861,3547439),(862,3186995),(864,36272091640008663909163026),(865,1135044011537186983),(866,986403777450582091),(867,9298212957725321977899),(870,16644276252),(871,8966117539901095518355),(872,16712081644),(875,41875712499088502384089682609608974362),(876,1288077327754067994),(877,1094503917034250410),(878,124804368777350),(883,3547457),(884,9187491980682326179997),(885,1085463727195668523),(886,75263934305763912670789792),(887,14647165200672710262850),(888,16913416316),(889,14942313105852063088706),(890,15052993570294320398402),(891,16242131034),(892,106664910258351),(893,12885844032),(894,896306371543924372040243961903),(896,102815746990219),(897,1090001967412461734),(898,846779546028187787),(900,3481935),(901,3514703),(903,1121529913449144499),(904,1139532215182966941),(905,3383639),(906,3449175),(907,74055635688954190456496322),(908,8228121655819296432294),(909,123158188490785),(910,12802603372845937917984),(911,2842911),(913,3514715),(916,80273610948675),(919,1103514964713898185),(920,3514721),(921,80273610948709),(923,1139543761397285051),(925,1089951383434608727),(926,123709756276893),(927,1982659),(930,2973999),(931,122051562577953),(934,1288072927291588630),(936,1080944184179867760),(939,1134990677303369817),(940,133050705985670),(944,297140974714950986839901093940),(945,9335174031207931805853),(946,11585037213481465954351),(947,16174817440),(948,1053922586415644778),(949,657604719695413264),(950,3210003717241516040217),(951,1099011914909565140),(952,1134986279256989775),(954,3416445),(955,1013431976714248337),(956,16175186113),(958,1418702609883824188),(974,708148856186404542788254531601),(978,7708093149182888012823166202634266),(990,708169711669759217893015937052),(993,1794255),(1005,1013429226861772982),(1011,132504104468637),(1022,1071980970021150855),(1025,1071984268556034183),(1028,9150639005139001335851),(1029,708163969013839111175342243872),(1030,1135039061318303868),(1031,453120210480749292626196684832),(1032,326709956584929202385507594057951587049486),(1034,708148856186404542789261197340),(1069,594281947880267333963476230187),(1138,8264925050529462878257),(1140,1080969473349263407),(1141,1053925883809448025),(1142,1117015866715603057),(1143,1117024664017289336),(1144,3383583),(1145,10588994084000791724064),(1146,1008926176184057889),(1147,1071978770997797003),(1148,75264524164654729448087584),(1149,1292568831210160160),(1150,8855491099955487432747),(1151,1288079525166710806),(1152,708176663915671775896394014742),(1153,2398328957551801188366),(1154,9298275991627162722397),(1155,1008908577555570715),(1156,133606435258566),(1157,3383599),(1158,133606435012778),(1159,12953264273),(1160,1071978770998050831),(1161,3383611),(1162,1004405532986228875),(1163,927843781712404495),(1165,12953542816),(1166,34156139382775536758947882),(1167,8855274904080005603375),(1169,8781650099164000411787),(1170,1058448728514674830),(1171,72846562326917117336158402),(1172,127558516924591),(1173,16644923619),(1174,1818670),(1175,11806425149669892284448),(1176,1734183115005916004366),(1177,8855301932278463569979),(1178,981886983817609243),(1179,12282380311),(1180,864770300876431424),(1181,1288079525166710798),(1182,10551974509357860085774),(1184,16644489303),(1185,2031798),(1186,11142315338119512449038),(1187,123154966519841),(1188,8965991420966902775942),(1189,34458075451054643992657938),(1190,37782510941175711531221014),(1191,136349106446415),(1192,7158178974346951868550),(1193,1094503917638238408),(1195,16980541611),(1196,1445688469694529562),(1197,1135039055814991889),(1198,1117024664151253158),(1199,139104396075240),(1200,123709823869088),(1201,103366643605651),(1202,1139547611231568050),(1203,2398346971950310670350),(1204,10552519497145680920590),(1205,1013431975439237273),(1206,1117024664151318703),(1207,1121530463808848073),(1209,309519165923766780676683456544),(1210,8377184878184582828580199610146858),(1211,986394981559394438),(1212,3383643),(1213,29319845736440270149992480),(1214,102816216752267),(1215,3416379),(1216,2580767),(1217,707150362641645626),(1218,981864992377716826),(1219,309519165923766794971609792538),(1220,1134987379708313724),(1221,864771402066083904),(1222,1008886590141939808),(1223,837749804301860922),(1224,1581216),(1225,1121523864255873177),(1226,1139534415615557826),(1227,1071957328440713386),(1229,34154552733070276633559054),(1230,122060556427459),(1231,86447051377356669375610912),(1232,16913465468),(1233,100065961238662),(1234,1121530462668038296),(1235,12886392896),(1236,819735405792378934),(1237,106114617442461),(1238,139104530211029),(1240,100617260753046),(1241,1139532216458084546),(1242,8301967184955329159313),(1243,16644833376),(1244,14315123807345938333762),(1245,16644522042),(1246,123709622239385),(1247,139104933011672),(1248,139104396099633),(1249,12953542834),(1250,103366643826827),(1251,29319845722916825407553568),(1252,1090001966607155366),(1253,8302034738949739716753),(1255,16241918016),(1256,8191340768109532520602),(1257,16242180192),(1258,14899863727),(1259,1139547611231699122),(1260,133606502391978),(1261,19647258394225192422604814),(1262,15973753039),(1263,3416411),(1264,133606435078322),(1265,76473745654665222811222210),(1266,134156727967954),(1267,1139547611231748312),(1268,2744607),(1269,136904834941014),(1270,16242311280),(1271,71939720343215910304735430),(1272,15101075609),(1273,8781663602815117344928),(1274,990912328639307915),(1275,127556637876399),(1276,100617059385486),(1277,999912929012080779),(1278,1134992872366907451),(1280,16241524752),(1281,15973507238),(1282,74957828291419568188227608),(1283,16644915306),(1284,14832328853),(1285,8855491120847081283680),(1286,1117015865843703855),(1287,10551929455767185498137),(1288,123709555335328),(1289,1771099121151471960078),(1290,12282364079),(1291,12282363950),(1292,3481969),(1293,138554908754137),(1294,1135030266030686301),(1295,15385147566806989758493),(1296,3383659),(1297,122059683381383),(1298,94905289007684416478355482),(1299,12987070831177367224352),(1300,1634842402890383392),(1301,1053965467771609194),(1302,14056981996249688064074),(1303,12550815771),(1304,139101174235281),(1305,8781650092012610896007),(1306,1445688469694595098),(1307,19647258443769185967489047),(1309,247607957051741242705001398278),(1310,2170465435547780508135207559380998),(1311,1071959527396614286),(1312,5903660749251633365128),(1313,5903647236803349577862),(1314,19647258394225192691040270),(1315,132507124957233),(1316,123157516910679),(1317,9150422825756194070571),(1318,1071985919098314891),(1319,2434178864865948489930934562865204),(1320,1022612225890252600466699935773),(1321,139104664576182),(1322,1414199006430904349),(1323,91281500304216125042147366),(1324,1139547057717436570),(1325,15906332826),(1328,130854568714382),(1329,1771099121151471960081),(1330,71939757254715157295726786),(1331,3416427),(1332,8191340768109532520587),(1334,932353984919879819),(1335,1080949682140356636),(1336,122060489121946),(1337,58639839069354975732777094),(1338,1080959577744744497),(1339,6125535304633078786466832821059618),(1340,14020088508102268911676),(1341,1080969468987310097),(1342,999912930287149198),(1344,7084252354570109820987),(1345,995414828352340162),(1346,1080969473349509184),(1347,16175055055),(1348,1121520016837673154),(1349,7084387452663326171179),(1350,121510196502728),(1351,1013431426891710658),(1352,8781668105863512318086),(1353,13577366650333239771184),(1354,1094477526070542490),(1355,106115422830746),(1356,19647221500728798062190606),(1357,9335137998014409965762),(1358,56825306493165181198278796),(1359,119310837670039),(1360,133603213631638),(1361,133605831188693),(1362,138555177189608),(1363,1008919579114192929),(1364,819750799357165583),(1365,626456299680560257235109888134),(1366,856725237389638869256136818714),(1367,999919527894032538),(1368,1288077324331466777),(1369,1094498968359362743),(1370,7084207325725359611937),(1371,2213875024315052933134),(1372,37781330205426611501801486),(1373,1013431976714576017),(1374,1292566082363932698),(1375,11585118278274758623261),(1376,70730351792736862400528588),(1377,11806479192865420607517),(1378,13356005721448725102666),(1381,12986944727638752886807),(1382,6369290704535133481679323430084634),(1384,1013430876934185105),(1385,16175186152),(1386,1288061931168702486),(1387,1094498968963309715),(1388,7379490350989369811084),(1389,12765709902292852490266),(1390,29319845736440270149648410),(1391,74054823978158554413744268),(1392,1099011914909311159),(1394,102815746965565),(1395,599230082477633348801720959110),(1396,8043708243427744768027),(1397,1139547611231617225),(1398,139101174235293),(1399,130857656139978),(1400,14161469587),(1401,11584848044703789326362),(1402,133605830647955),(1403,15791237168294584082458),(1404,109412398870107956040917039),(1406,1139531664621789362),(1407,73450951463258936370118850),(1408,1071978770998050951),(1409,68010268685079400624136345),(1410,123708011675801),(1411,157240296472602),(1412,927825091357057057),(1413,842270998598467723),(1414,8929224051202779996299),(1415,8191345281055344517259),(1416,13577312604388730609711),(1418,1925342),(1420,8929224051203115540619),(1421,73450877617735296687448270),(1422,1139547611231781084),(1423,8781713157805322133643),(1424,114852565058373786924490781),(1425,6369256027706776000641441565368346),(1426,1058469622188753101),(1427,1139544311153000630),(1428,12765709907790410670109),(1429,75264524673635164821766338),(1430,1558296054712582203),(1431,116009685147786),(1432,9298276039463033012434),(1433,13356005721448724906026),(1434,136905573965977),(1436,1080980472493310064),(1438,9187451426288936861713),(1439,9335151509363584729282),(1440,1288072926284955665),(1441,123709823844559),(1442,626470506440742849764356899020),(1443,116560246309013),(1444,1094498968896159890),(1445,11806208973589243494429),(1446,133603213631642),(1447,12550815898),(1448,14161502355),(1449,1630427866926506058),(1450,190767415115790),(1453,76473524208164645364777099),(1454,15772426447),(1455,133605831123122),(1456,16712081624),(1457,2914918868503589240846),(1458,75264524164654729448095776),(1459,1974494),(1460,139104933011676),(1461,684626315781464088),(1462,1818831),(1463,12281298967),(1464,13356465095208189386826),(1465,1292583126337929242),(1466,5111761502069282085085689812615227),(1467,1012721393541574235948188811274),(1468,1071978770997559371),(1469,4612172457219889520669),(1470,1013431975707648145),(1471,1288079527045734425),(1472,85771571175457),(1473,1441249191900184608),(1474,238046415077390),(1475,282280554205729115779860144146),(1476,128108339847346),(1477,1558296054712647739),(1478,3394610782212584636438),(1479,1053965470992777249),(1480,11843593371689775751200),(1481,32342160285471893807915055),(1482,16980541660),(1483,9335174018564219273410),(1484,9335151500016058122428),(1485,1558314196654506013),(1486,66498742345056558871937164),(1488,100065759387672),(1489,34458075464566542386397202),(1490,981870486714064929),(1491,11806353092076122865689),(1492,14020088509751939129436),(1493,1085498367248244934),(1494,8302025737250526199961),(1495,105563586494497),(1496,1085498367919333575),(1497,9298276039463636992210),(1498,1139543212648243401),(1499,133606502392010),(1501,1085496717980950733),(1503,7564079388915934544008),(1504,85772108046369),(1505,4612095886679368613917),(1506,8670960626972128403595),(1507,14942159963120948363279),(1508,16309379274),(1509,1080963975791517750),(1510,9335169524304802873450),(1511,297140974715023048830643142690),(1512,130857051955366),(1513,1139516821147566234),(1514,66497856896835771717288075),(1515,1008908578696323130),(1516,107215268880409),(1517,139103993028762),(1518,86749393237972751969910843),(1519,1974473),(1520,133603213631654),(1521,9187491980682326450333),(1522,995415927595483293),(1523,139104932995307),(1524,1071984269831094446),(1525,1139544862318362829),(1526,2040049),(1527,16712106073),(1528,9298086840444423774301),(1529,109412398870107956041179215),(1533,1121515617918664857),(1535,136905372664009),(1536,11806479192865622130720),(1537,1080977172481187894),(1538,11806479192865622065184),(1540,139103993299131),(1541,8892402600856377237646),(1542,117270269065080568348475426),(1543,139104060407965),(1544,139103993299101),(1546,9335174025712454312130),(1547,3394610782212584554510),(1548,1080963971429089297),(1549,1094503914685292727),(1550,96721223730091791860858912),(1551,9298086840439994327101),(1552,76473745663678469178458306),(1553,133606435135689),(1554,136905573990601),(1555,1135012669683630113),(1559,1094478076094898330),(1560,76473745654664123098087611),(1562,12953542832),(1563,8965991420965225054342),(1564,8670924591577570017474),(1565,1022419930287661190),(1566,262473514905463726972644950026),(1567,73449401725068868234485894),(1568,9298240005718076661856),(1569,1288079525166628878),(1570,1071978770998051017),(1571,1121529913046376658),(1572,111230362982079015997546604),(1573,7158178969948368552070),(1574,819734304602578998),(1576,1094477525197996179),(1577,11142761241211866308650),(1578,1080963972637048849),(1579,1080987069697146934),(1580,1080963972637253686),(1582,819734303528837174),(1583,927841586380193809),(1584,3579078225698459222045),(1585,4746623647145814445031311307702286),(1586,14020088505352482938909),(1587,1008928376147591222),(1588,1117015860943790113),(1589,114859759342597481028821024),(1590,37781330205425513064038426),(1591,14942272563556993163270),(1592,1013431425616593053),(1593,8302034751047253639325),(1594,11806208973589042167833),(1596,1121529913650340019),(1597,1008906376451637281),(1598,133605831155925),(1601,133606435135701),(1602,1071977121730609294),(1603,119861331779730),(1604,8191345260711358758966),(1605,130853629116558),(1606,10588940040805330313248),(1607,4827693862928374670001550256169098),(1608,8781474434036232544391),(1609,13355929156955451023402),(1610,132506252222621),(1611,139102986404017),(1612,16980345009),(1613,1071985919098724522),(1614,8966176085046111862978),(1615,601707171482019217629267410998),(1616,103366643761299),(1618,1080963975791370294),(1619,1288079523354746894),(1621,999919526887243932),(1623,79170608947215),(1624,102266795909178),(1625,1288072926284922897),(1626,19647258443765338347929626),(1627,873796744135131270),(1628,8966135548799832473746),(1629,14020088509750529499165),(1630,12282355862),(1631,8781668101465398689926),(1632,11806208973588706598929),(1633,32644945066125572801159182),(1634,66496823744058005491163275),(1635,76473561110659443088392348),(1636,37782289463144991978422286),(1637,15200680102428179562528),(1638,75263601827462591728287792),(1639,16174817467),(1640,10588994084000791658528),(1641,130857051480199),(1643,122059683872910),(1646,1121528814340161702),(1648,8781650099712950902926),(1650,837748703112060986),(1651,1080977173152276544),(1652,1080987069697228864),(1653,113259361722383),(1654,1008919575893254240),(1656,123158188392481),(1657,123152886317135),(1658,927843788289327131),(1659,1080966175620202523),(1660,15033172023),(1661,12987070831177165439005),(1662,1121530463943221474),(1663,132506923581615),(1664,14631223386),(1665,16912924796),(1667,113257281757270),(1668,131955220553814),(1669,911186135677808726171221499951),(1670,8781708649255543324826),(1671,927847080649941007),(1674,837748702038319162),(1677,1139547061408850107),(1678,927847086019190848),(1679,1008911877231083537),(1680,824256600088977543),(1683,1071980969953902726),(1684,1094505567106941094),(1685,1139543759182545066),(1686,121510666330258),(1689,139103993348271),(1692,1080983771161567322),(1696,131955220938849),(1697,70730351788228314701971594),(1700,1116971880478941263),(1702,1135026963334570077),(1705,1139547611231781052),(1708,1008889884716498961),(1709,1032515441575152628765896966170),(1710,1080987069696835680),(1713,131956429406352),(1714,1013432525933666450),(1718,1013431976446140561),(1719,139101174456496),(1721,136905372827824),(1723,16175169712),(1724,12765628834750780792858),(1726,12953542810),(1727,13355929156955920621615),(1728,8043735295270669844679),(1729,8043708269824413597895),(1730,23878683284360327426474001),(1731,7342641909284524408967),(1732,16711876809),(1733,1121524414548639938),(1734,981896331680506002),(1737,136354475475033),(1738,9298212923638247186507),(1739,927825092632322126),(1743,1080947479962837016),(1744,16980123824),(1745,16980123823),(1746,1071953480082833547),(1747,133053390708902),(1748,15772401839),(1749,8302034744449780940953),(1750,1818799),(1752,927841582420713487),(1754,16175055023),(1755,1135043461848514738),(1759,927827294809759772),(1760,76473745663678469447049394),(1762,12282093703),(1766,134700376170642),(1768,12282380463),(1769,15033327712),(1770,12765628834200420999194),(1771,13355924648408021327914),(1772,139104396099760),(1773,15101288623),(1774,981870491076845706),(1775,128103306305670),(1776,1013430877135913114),(1778,103366643802266),(1780,1139547061408899260),(1781,139104127246514),(1784,12953542831),(1785,138554908754131),(1787,8043694750228364476572),(1788,15101190319),(1790,15089733908563463725062),(1791,9298262516566905512115),(1792,1000285777286411089550051131417),(1793,102815746990234),(1794,129758144315562),(1795,1094478076094898346),(1796,133603213631623),(1797,1139547061408858300),(1798,122105197422657603906060313),(1800,9335174031210079535316),(1801,1288072927291637782),(1802,9187491977930661314694),(1803,9298262511619103187123),(1804,1071959527598186635),(1807,100617260589203),(1808,10551929466763308433433),(1810,9335110969818904748188),(1811,1843407),(1814,139104395952315),(1815,103366643802259),(1817,119857236893723),(1819,16712106225),(1821,16980517057),(1822,139104933011688),(1823,32342160285471893740584982),(1824,12215058455),(1825,8633913996085943459883),(1827,102264782405655),(1829,27505239328232134907527182),(1830,136355684024416),(1831,1117024657037074511),(1832,16242262122),(1834,13825368142),(1835,16242032718),(1837,119859855179931),(1838,1504245711217672239),(1840,11806425149670160719904),(1842,1621361843598065703),(1843,1008919572671488015),(1844,2914801762269296590870),(1850,102266796662923),(1851,138555110088899),(1852,1094478076094898315),(1853,1094480824873967755),(1858,130307094667439),(1864,122408351372412926619615298),(1865,123617277192009961460531234),(1869,1139544312226742454),(1870,123315045737123898500644930),(1872,12282175623),(1874,122059683405959),(1875,106114617417881),(1879,136905574064281),(1880,851260053696643208),(1889,131947905597519),(1892,79172421206095),(1893,1013431976647196829),(1895,173174826385422),(1899,9298239962829606625341),(1900,1080983767806246939),(1902,65893320177501174644793376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574829 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a17dc1f705f5 0x148c33a40c7838a 0x2a3c29c443797ca 0x94c42d891e88cf) (w 0x17241fd44a184a2 0x15143d244d98a46 0xac451d452b862a 0x7c08f82050032)) (q (w 0x660cc81210682 0xcfc19e826f1819 0x47e2a282d0803f 0x2d2a158c49f1b11) (w 0x171c2c745398346 0x6600c833c8acb 0xb1c130805f191d 0x16860fa8be08adf))) (q (q (w 0x1f722d4cba510ad 0x18642e0c8630346 0x211a330c1350c03 0x2162333c8b502ae) (w 0x9ac1264675809e 0x1a7e4c08a54849b 0x1b9652a81451d9d 0x350a3a1c6df1cc1)) (q (w 0x1e96007816316a2 0x211a3f0c45d031d 0xe5c54147f592be 0x1182099c133026e) (w 0x30241228e0500ba 0x9a1cbc2230b5a 0x3abc08748058a42 0x4414b86a49027)))) (q (q (q (w 0x38540be46a58146 0xa5414b875882fb 0x205e1188c908eb3 0x1abe32b87590d5e) (w 0x264411e817903ad 0x5e61948d7d1ade 0xb1c14b839504e1 0x208e6c487590062)) (q (w 0xa5c00689950e6d 0x20f64748c52905f 0x1d742e981fd000d 0x1c34b8e12800f) (w 0x165c12180bb11d2 0x385c1b883c51c0a 0x15a407a819d0a66 0x88c32a8117154a))) (q (q (w 0x20bc28f8dc5004a 0x1d6406a82971046 0x27aa299c5210d5e 0x5e00b861d1d92) (w 0x45c00b8533017d 0x2a946e280250caa 0xa5c3ac8823105e 0x37dc0e48bbe817f)) (q (w 0x2fc1e98239078a 0x88c32a8117002e 0x148432b80251b8a 0x208c4178aa50a3e) (w 0x35f200bc2970eb2 0x26440e580bf82d2 0x5e28f8295002e 0x14ce3ec88111169))))) (q (q (q (q (w 0xb1c14b80170e05 0x5e32b87590062 0x13c3db81a90ce9 0x6740478215009f) (w 0xf261e483fc8ceb 0x1c440b4470386e2 0x1c466048bdb1366 0x16fe45685bf0329)) (q (w 0x16fc408c61d0095 0x271c05b8a748b7f 0x8e40ec8309047e 0x4fc70183051a9a) (w 0x274c04e80210b7e 0x51c33d4021852e 0x65205bc13f1c06 0xe744a645bf91e2))) (q (q (w 0x274c3ab80b707fa 0xa5c29286f70042 0xc40128dc501ea 0x8608680d50cea) (w 0x12c30e8d0713d5 0x8429189d3016f 0x151c2b882230e22 0x208c00b856704e2)) (q (w 0xa5414b86570d5e 0x1d64018800d058e 0x86243877e802f 0x9c42e48297016d) (w 0x1d6401880171392 0xa5c4e98297058e 0x105c26e8006816f 0x1a5c40689ed1402)))) (q (q (q (w 0x389c58a813f032a 0x3d455285691afa 0xa041318297199e 0x30d411c8347033a) (w 0x325a003c0b7002e 0x8e405b800709ee 0xd1c0e580bf186a 0x2dc14a8c350472)) (q (w 0x2df40e486ec800f 0x4bc45640bf98e2 0x273c408856113d6 0x2fc5d785bf0dbe) (w 0x3541448305027e 0x8c411c857513f2 0x4346e2800d01ea 0x2a943ac8007002e))) (q (q (w 0x394205fc0b7052e 0x384c44646af8b32 0x1be42e488070e8e 0x1d7434b89cf1022) (w 0x1abe35785d28ddb 0x204413586f9100d 0x1bb43578711939e 0x1bb614b89ec8d5f)) (q (w 0x1bc23a3c2350175 0x3407a86ed0d5e 0x15a43ac8007002e 0x272405f8297154a) (w 0x1d6400b8031058e 0xba45cb4007852e 0x341388575132a 0xba628482e8817f)))))) (q (q (q (q (q (w 0xb1c14b80bf000d 0x2c543ac80b70062 0xba45444007802e 0x2dc003865513c6) (w 0xa5c3ac800d002e 0x151c2de8cdc800f 0x2d8200bc2c7052e 0x169470283b91536)) (q (w 0x1c0088017045a 0x2de5fd810e802f 0x2fe6ff8adf1c2d 0x5e14b80170ca9) (w 0x21644608c411621 0x123624688c08773 0x1f4432ac31b12e5 0x27ac4528855115a))) (q (q (w 0x104c1dc46af9022 0x1bb611389f88773 0x1c11386a513f1 0xdca378c0d50d4b) (w 0x2dc31b860d0e5e 0x2414a829705d2 0x14fa397c0070022 0x31c40c68079016e)) (q (w 0x1e6008800902ba 0x3abc2518dff0a7d 0x2a942ba8079175e 0x1c14a82970e5e) (w 0xb203cc19d068e 0xd1c03c8cf11022 0x9c2016c297033a 0x13fc66380798c62)))) (q (q (q (w 0x1e4328427186e2 0x2405b8a9f04e2 0x16dc6c540798022 0x18ec31b860d0022) (w 0xb1c003844900f2 0x9c63298297052a 0x22d20e6c22d0399 0x22ba397c8d10756)) (q (w 0x1cbc20988bf0756 0xa5c72b472f812e 0xc1409f81650e5e 0x19240e684cf005a) (w 0x9c416380790c6e 0xa5400b86f10892 0x10d203cc297000e 0x1e6003807905fa))) (q (q (w 0x736004816515cd 0x912138c97d000d 0x73428b82710442 0x117c1f483e702fa) (w 0x37fc31b80b7072a 0x1c0088009052a 0x1e455286f1048e 0x32c31b41cd852e)) (q (w 0xa5405f818f031a 0x1a4c50c8d0a817f 0x22440ca84dd013a 0x28743978897113a) (w 0x3d4182813f02ca 0x32e55282210ad2 0x32c0ae8077017d 0x5c0038297039a))))) (q (q (q (q (w 0x1de03c802d0de2 0xc140b285251629 0x1de0038077045a 0xcfa03cca1b1025) (w 0x174c05fc85f1dae 0x1a4c4788a190dbe 0x214c60f8ccc8197 0x32c7098897113a)) (q (w 0x13745e2888e8197 0x384c3e7889d028e 0x4bc42941cd832a 0x91644b87cf113a) (w 0x103c10c884f0d61 0x15342cc859d025e 0x8643e586b084e3 0x15342cc859d04e2))) (q (q (w 0x73c3d04271881e 0x105c29f8271021e 0x91404b828f017e 0x32c0e688f10dbe) (w 0x11400480f505ce 0x237413588648197 0x204438882ec839b 0x15a400880cb04c6)) (q (w 0x1e431b8df3154a 0x27c408740cb8012 0x1c0048077048b 0x32c3784271852a) (w 0x11146ff802d002e 0x1dc03c86371c2e 0xa5c14a80070012 0x5745ea427184e2)))) (q (q (q (w 0x385c6ff827108d2 0xa5414b80790c6e 0x9c603b80070012 0x63c0c681c501e1) (w 0xb1e0ae830500b6 0x27b20eec1dd04e1 0x15a42df87530ba6 0x10bc4f8863b11d2)) (q (w 0x4fc08780f50946 0x165c16381dd060a 0xa5c32886530c1a 0x1c0088009052a) (w 0x1dc01680170de2 0xac44ca402d84e2 0x4403b8271005a 0x2c3428b402d800e))) (q (q (w 0xf840be84350e02 0x2dc409845f072a 0x2432586370c6a 0x9c08740778022) (w 0x18dc21a8df283bb 0x77458784c7016e 0x1aba138c0110012 0x287431d83210e36)) (q (w 0xbe417b807704e2 0x1c3788247005a 0x10d458a8297052a 0xb1e01682f9000e) (w 0x23a4675896706f5 0x8e411f81d915b2 0x10d470b836f0642 0x18dc16380270cea))))))) (q (q (q (q (q (q (w 0xb417c830901ea 0x1c00b86f1048e 0x1f6410388b4858f 0x271c73342ed9182) (w 0x214a1cac26b12ce 0xbb41ca8d0f18c6 0xc2407a871b162a 0xdc41b6817d08fa)) (q (w 0x241638011016e 0xbdc03b8271143a 0x1bc4123802d05f2 0xa5c14a8007002e) (w 0xb417c82f7152e 0x23c43a18858816f 0x223a0bece130826 0x5f43e78891040e))) (q (q (w 0x2dc192871b05da 0xc2407a82c708fa 0xbe417b807704e2 0x5c3788247005a) (w 0x380c14b8295000e 0x2de01682f705f2 0xbdc17c807707b5 0x1e43788247005a)) (q (w 0xa540038009016e 0x380c065417d852e 0x18dc70b817d088a 0x1dc05b800900f2) (w 0x5c378824705ee 0xbe414b8295000e 0x1c0048245005a 0xbe421a80b7052a)))) (q (q (q (w 0x3972016c007005a 0xb203bce1313d2 0x2874357407996da 0x1e408b81dc816f) (w 0x5c01683ef0d4a 0x1e14a80070012 0xf3c03a81d90171 0x2429080271bbe)) (q (w 0x22941358a92802f 0x3432016c8ad114e 0x1d632b822d149a 0x5e00b82811869) (w 0x1e64c883cf03ad 0x15541e78075016d 0x3540478523059a 0x1e6290802700f2))) (q (q (w 0x158444f8caf194d 0x26c00b40b79022 0x2a94003829700f2 0x89c14d4017852e) (w 0x7d448a4017802e 0x32e00382cc80f3 0x22b4016866f025d 0x20442b4856113d6)) (q (w 0xb606a881110aa 0x2ebc75784a3088d 0x1c016819d0e36 0x2da016c297154a) (w 0x33ac12886b90ce2 0x98c140816501aa 0x264461a8a97033a 0x2a942aa8075005a))))) (q (q (q (q (w 0x88400b829703d6 0xb345f68079079e 0x2744c64017800e 0x5c16680d503f2) (w 0xb66f88295000e 0x9c61a828102f1 0xb472640759be2 0x37c414b80d5013a)) (q (w 0x3f4450402d80ea 0x1e6114856480eb 0x1dba016c02d1385 0x2de55185f3096a) (w 0x265a0bcce850bb1 0x104c6cb417d8466 0x5f41a241d7891a 0x2f0a0bec2750cae))) (q (q (w 0x163c2c6820b073a 0x1d447f41dd8cae 0x89e2918d5c80eb 0x1f5419786e5118d) (w 0x89c140806d068a 0x2244450809701fa 0x9c3db80d50a46 0x8b6016884102fa)) (q (w 0x1d40ce8215011d 0x55c17886d50ce2 0x9c11688af0f6e 0x8b6016817d1082) (w 0x231c2f6863f1891 0x7ac32982c91b4e 0x1adc5968251099e 0x1a4c1ce89df1432)))) (q (q (q (w 0x1d41e9858f0d1e 0x9c3db865708c6 0x8c411e8263033a 0x210446083470116) (w 0x1e54016817d01aa 0x1d618483450502 0xa0403a8227115d 0x298a03ac309068a)) (q (w 0x89e3ca88e5011e 0x22fc2c889d902a9 0x231c347897f144a 0x8cc120814515aa) (w 0xd143ea819d065e 0x89c140806d0696 0xb4420802701aa 0xb240f5817d1182))) (q (q (w 0x8b414582cb01ea 0x27432b877900ea 0x35203ac17d01aa 0x1d40aac17d141a) (w 0x51c36c8b9a80eb 0x1132113c97911e2 0x30bc703829700ca 0xc24122c7c7045b)) (q (w 0x1f641358e61180a 0xc24187824484e3 0x914523833e848b 0x91613885bd0ae2) (w 0x1f8a138c2270dbd 0x1a743f487f3183a 0x17ec3028e370ebe 0x32ec63584550a9e)))))) (q (q (q (q (q (w 0x89c342877302ea 0x186430e8621028e 0xc6c19f820309c2 0x11545e742959586) (w 0x1dcc0ba8cbb18d6 0x1fdc0a382270d0a 0x186430e8295119a 0xc6c19f820309c2)) (q (w 0x2f0c41a42959586 0x1514105839d15c2 0x217a163c9d9176e 0xb1c42e85991c6e) (w 0x191c32285970bf6 0x20d2163c86309c2 0xb1c1848315045a 0xa5440d82270ee6))) (q (q (w 0x2044310816d04e2 0x217a113c4a90c32 0x8b62cb85990da2 0x10ec22c8d8d031d) (w 0x15144f2876f08ba 0x63c2558a8c84e3 0x165407380dd1a1e 0xe742548429087e)) (q (w 0x65423b84b2852b 0x1b5433882c78e46 0xa542fc828b05ea 0x20d40ab82710c12) (w 0x88c11a823301aa 0xa56105839d043e 0x21744ec8bb70a8a 0x12a44088597045a)))) (q (q (q (w 0x89c3e4861910c6 0x151414a8bc8845b 0x2044254861910c6 0xdd406d80d4852b) (w 0x12ac484892910a6 0x18240ab83730aea 0x90460d8271106a 0xa542c78c9b0486)) (q (w 0x170c2a28bc9073a 0x186443184a91022 0x36e42886211036 0x1d2c3a48697058d) (w 0x152442942958b06 0xb1e2e585c901aa 0xbb60ab81e3032d 0xa54290839d1222))) (q (q (w 0x55c2a4820f10a6 0xa56310861d058e 0x206c17cc1f51915 0xac463843958c42) (w 0x262c14c82c887a7 0x7d440880a50146 0xfca1edc6211036 0x214c55683a308e6)) (q (w 0x1a4c4ef870907b6 0xe5404281970d1e 0xb1c42c82950ffe 0x18743108157074a) (w 0x30fa14ac85d0952 0x20d4163c3271c12 0x214411680db052a 0x204431087c91036))))) (q (q (q (q (w 0x56414640db844e 0x12a41938c2f1cf2 0x3772116c811052e 0xa362e589b11c32) (w 0x1b7c16588f1160d 0x4fc14680d5048a 0x89c254822d169e 0x8b6408829701b6)) (q (w 0x8b43ee8887058d 0x8b640882270c32 0x37940c3807d1551 0xc9c0ca8199027e) (w 0xa401280b8848b 0x4440e081871346 0x3b40928368851b 0x44403e81c1051a))) (q (q (w 0x18ec2ba869481db 0x20b42128827024b 0xa3640f812716c2 0x128c14aca27104d) (w 0x94257813d08da 0x268c26789df0e56 0x64434788f1027e 0x3d41468245030e)) (q (w 0xc9c07687850222 0x4f631086191062 0x209c75780990c75 0x2fec6b9882d084a) (w 0x207c041823b0486 0x4ac59e88268107 0x1e14041813d038a 0x20c4408811101da)))) (q (q (q (w 0x20e19386190c42 0x2662128bed1059 0x16f410686091c6d 0x166437f805881db) (w 0xacc37784ad095e 0x106420f847f08da 0x1cd43bd852d0826 0x207430c861d0e4a)) (q (w 0x16626a86211052 0x15ac0c68ce10a25 0xb743d381c10276 0x208415585c903d2) (w 0x104c4978e61178e 0x5440428de501aa 0x1a5c0ca8199027e 0x3b441680590dce))) (q (q (w 0x12a404c878500fa 0x186441888110c7a 0x207c41487e3103a 0x89c3e28083064e) (w 0x1884116882701b6 0x354132801c80b3 0x196c6f28c6b0cc6 0x4fc0c986e70eea)) (q (w 0x2b7439a872d00a6 0x41423b8acb12f6 0x135402c810108e2 0x1f8c40e80db104e) (w 0x8b43e283271052 0x2752029c2270c42 0x32945548821022e 0x5740ac80150686)))))))) (q (q (q (q (q (q (q (w 0x16604281c5103e 0x2aa404b89b51041 0x65c02c8de501aa 0x20c440f8bed064e) (w 0x1663108e410c32 0x64c6f2816f01a9 0x207434b8059027e 0x20b419388290fc6)) (q (w 0x188430c883117da 0x207c08b86e880b3 0xe8c5e4817a8107 0xfca04cc811073a) (w 0x20c04c84b30326 0x71402c870d0e4a 0x2fb423c8e4108ee 0x16630c86211062))) (q (q (w 0x3543c285cb147d 0x3b60428097011a 0x3b60768e271041 0x4462e9838b0411) (w 0x410c812b8b32 0x1a6c35386ad03e2 0x284c18c81ff0d32 0x9ac4978e61051e)) (q (w 0x23c436f86931432 0x2645b840018332 0x47c4108cd31056 0x7dc6fc82611b5a) (w 0x172c10d83770e0a 0x1a3c533800101aa 0x20b402c80ed0332 0x207c193805317da)))) (q (q (q (w 0x20c43f187c51052 0x12a430c8621045a 0x14e40880db044e 0x28f463781010329) (w 0xcfc18c8a7703d2 0x16637386bb0d2e 0x1643ae817f0ba5 0x9ac2cc86190c42)) (q (w 0x2acc5788b4880b3 0xb2440c4099852e 0x28c65b40ed8c42 0x4f62f686368277) (w 0x54630c884b1022 0x27e43ae80851709 0x1be413182310ba6 0x1cc4513884082bb))) (q (q (w 0x174c48b875b1c4e 0x57406a826b0002 0x20e431088190ad2 0x11f442186190fca) (w 0x38dc42380f50c6a 0x54416686191096 0x17b471b88470b32 0x212c310881901da)) (q (w 0x20442a288450c32 0x64026858081db 0x1a5c3418a210332 0x14b439a872b0dce) (w 0x20dc3f284d50cd6 0x36a00cc7a91086 0x1ba2026c05301da 0x3b61f781c901f6))))) (q (q (q (q (w 0x6416c82dd00b1 0x210c41b87e50f52 0x9c20140198b32 0x1e1c07688410032) (w 0x4042808b0126 0x212c3f288390c42 0x173c06a88430c32 0x3d438782ca8033)) (q (w 0x212c31088190032 0x151442285410c32 0x743a540199022 0x1f9441d891717e6) (w 0x641358843106e 0x20442a288450a82 0x2fb4423401981aa 0x156c2ae801900b3))) (q (q (w 0x36c02681f50aaa 0x89c3e386211032 0x6602986191096 0x10cc23d819315b9) (w 0x24c0488419083e 0x1cd4395801d0e26 0x20dc3f284d50a5a 0x9ac2af83751086)) (q (w 0x2fb4423892901aa 0x188440c86191096 0x1e1c0458000809b 0x210425180ed1c8e) (w 0x1f9441c847d009a 0x212c5f688471086 0x24a406a85c90c32 0x212c31d86211032)))) (q (q (q (w 0xa6c65b404d8c32 0x1be465e82c90462 0x7d42b383831072 0x3ee2e486211032) (w 0x2f5c0a8c4a30c75 0x1f9441d83790f52 0x13442188371096 0x2fb4423892901aa)) (q (w 0x188440c86191096 0x245c0b885d2809b 0x210c41b87e504d6 0x11fc2418a4e82bb) (w 0x210426a8a270c82 0x22c18c878701da 0x743988775183a 0x1d743ad87550dce))) (q (q (w 0x188440c861d0ba6 0x186442587e51072 0x211c1358843106e 0xdcc304827081db) (w 0x163c1d882350466 0x165c2cc88451792 0x3520b7c5c91072 0x211c0b780ed01f6)) (q (w 0x1342ba856917da 0x204425486191096 0x349c6698c8a81db 0x2f2207dc1f50b96) (w 0x211472e816f873a 0x42cc870d08f2 0x9ac48b815d003a 0x3b441d80fb01aa)))))) (q (q (q (q (q (w 0x2fb4423804d0ad2 0x212c41b88430032 0x14c40c87c70fca 0x89c30c88110c42) (w 0x35cc468400181b6 0xd2a00cc9d911aa 0x34c464404d84f6 0x233437c80d504d6)) (q (w 0xb8c4a588771052 0x186414986bd0d92 0x80c13186210c3a 0x34c41640538546) (w 0x3b6544863a81b7 0xcc20aec69f15a9 0x5c63c087d7041e 0x5fe36383310f41))) (q (q (w 0x6463c38e4714c5 0x1e043d185e90fa1 0x7c60e58aec8327 0x179a0c8c91f0321) (w 0x3d40ae41f7865e 0x57616482cd0516 0x1ae4338829f0325 0x287c347419384a2)) (q (w 0xd24582819d1016 0x13842ec85970482 0x223c41d8657113a 0x32543e7888d0a3e) (w 0x376406280750a42 0x7fe14180c50cae 0x3140ff811700e9 0x7fc01680c483ff)))) (q (q (q (w 0x82408b80c48413 0x32e06582c88413 0x7fe0ff8ccf0411 0x258a015c02b0a39) (w 0x2aca104c2910466 0x83600a86dd06b6 0x824550421992c6 0x223c70484908413)) (q (w 0x68c0ca868f0a2a 0xc2442987cf113a 0xa5c1938b4f027e 0x3d42e481ff0652) (w 0x862116c6591542 0x2a841168e791c12 0x91611b8d2a845b 0x9c630584390bed))) (q (q (w 0x9a053c62d014d 0x1e22146c51f1ba2 0xa465c087c90342 0x283a14dc6070be5) (w 0x1734202419f833e 0x86673c82188567 0x1312163c5231245 0x148c58c42e393ea)) (q (w 0x1e607f80788633 0x2a6207fc603133d 0xbf42b743438346 0x91612285b88693) (w 0x64a053c009014d 0x16ec5a241938882 0xdde25d8b2a86d3 0x22c13488fb032d))))) (q (q (q (q (w 0xe2e0e2873c86f3 0x32121cac3af1bc1 0x9a419843af8b92 0xfa60b28b0a87b7) (w 0x312202c3290ca1 0x147c062415582aa 0x1ef43e8442f82aa 0x10ce0ce8ca70396)) (q (w 0x15142958ab31375 0x2e6c2148a070a86 0x1b3427081471652 0x25fc4ef87751342) (w 0x18bc04684330d1e 0x72c21781ff07be 0x1bca21ac15503a6 0x15fa21dc4df09b6))) (q (q (w 0x104421d44418b46 0x194a21dc1470756 0x10d40aa8531065e 0x111e21a85ad018a) (w 0x1102224c0fd0f69 0x1ce43a78a6703ca 0x10cc1d1843b0d1e 0x1e4445187d1114a)) (q (w 0x7fc30c886b113e 0x74c0e5819d085e 0x111c0aa84350c7a 0xc1a219c5cf0bbe) (w 0xc1e3478b6308e6 0x23540a38ca70746 0x10d63ee88b91156 0x74c21dc94f015d)))) (q (q (q (w 0x72c22384350866 0x7fc217819d02aa 0x23431744338a86 0x5540e981ff0866) (w 0x246a219c76702ab 0x10cc21d443582aa 0x554026843b83fe 0x10ee036843a8883)) (q (w 0x2dea19ac3350dad 0x15140ee859702de 0xc542708b93066a 0xf7c4dd86cd1c66) (w 0x10bc31e843303fe 0x10ec21a844101aa 0x554518416f8a86 0x10cc4d080af129e))) (q (q (w 0x31606281ff02de 0x3b64550851f0d85 0x6640cb80cb01ea 0x2340ce80c5090a) (w 0x5560ff81d30f36 0x369c1a2823d1aa5 0x5be06280cb065e 0x43c4088af113c1)) (q (w 0xa2c47e82cb114e 0x25fc06a8a5505e6 0x57434781f903ea 0x121446e8cf7062a) (w 0x27c40ff87d9108e 0x105c4c881cb033a 0x47c40841dd83fe 0x2c5428f8791075a))))))) (q (q (q (q (q (q (w 0x1284145820b0596 0x25fc35b8a5505e6 0x33ac14f868f0d26 0x5740f581f501aa) (w 0x1e1c3d08145062a 0x7fc1f781dd0f02 0x72c0e9819d13e2 0x1444408415d9322)) (q (w 0x26440e9815d0f22 0x155c73d8aa483bb 0x147c3d286590ed6 0xfbc3cc80810f26) (w 0x31406581f903fe 0x1e0c67581dd0f42 0x6740ff83ef0f02 0x7d44c881cb03a6))) (q (q (w 0x776062815d0196 0x1ae4338841702a9 0x7740f581cb04a2 0x32c0fa80d519d6) (w 0x26440e980c502ba 0x30d413181ff07de 0x155c31d415582ba 0x14c429a865902bb)) (q (w 0x2644192823d0ca6 0x7760aa80c50196 0x74c0c88ceb0325 0x7c44f883ef033a) (w 0x77406a815504c6 0x5bc0f5899103fe 0x36840aa8da302aa 0x7dc676415582aa)))) (q (q (q (w 0x368c06a809d1182 0x5be0aa81ff07de 0x1f5420b806d0f29 0x210407a80970dca) (w 0xb2406582cd0516 0x231c46080c503fe 0x5bc0aa80d5013a 0x27414c89d28323)) (q (w 0x2c520c9c15501aa 0x83c45f807580ea 0x24c41318c351082 0x3d404b82251cd2) (w 0x7e44c681930596 0x35404e819103d6 0x36b20c9c15503fe 0x64e0c9817d82fa))) (q (q (w 0x5546ae80b503fd 0x64205ac1ff07de 0x55403a417d82fa 0x13b42f286c080eb) (w 0x2be453c86430292 0x299c3ba8a250622 0x94a0a4c31512fe 0x83c0a486b5012e)) (q (w 0x1f5403a8a0b117e 0xad442080b500da 0x7fc0f580c50c4a 0x35404e88c71182) (w 0x5bc0aa817d03ea 0x5bc01686c280eb 0x30d411c8e7902aa 0x1d40c980c502fa))))) (q (q (q (q (w 0xb40698283005b 0x18242a9402d818a 0x47c73a8db680eb 0x25b410f80791a66) (w 0x12ba03cc54519fe 0x2f7449e409d96aa 0x293418240b5861e 0x2132062c65705a2)) (q (w 0x227446b88bb0a92 0x2e605c82888293 0x20ea0aac32915f9 0x37520b7c88f02ae) (w 0x87c08f417d82ae 0xfac1f2858c823f 0xe8c2ca41918cae 0x227445d884d11ae))) (q (q (w 0x74e32b8c8a8327 0x776005800f0151 0x23a0f8cd951175 0x63438d408f804e) (w 0x31a443141f7833a 0x1b44d5808e83ff 0x4740ca408f833a 0x3d4550421f867a)) (q (w 0x94e0ed8a40844b 0x2132141c097112d 0xa264fe87c70636 0x44a115c22b04c1) (w 0x195c29f858d07c2 0xef453442618a7a 0xfae22f8926866b 0x25604a802d008d)))) (q (q (q (w 0x1f5442c81b70f29 0x3944b241b7863e 0x77c296431f81ce 0x10be1c486a283bf) (w 0xdca219c71f16fd 0x142428285750e7e 0x8e411e8d531932 0x18ec1ef44358c76)) (q (w 0x14c428280d70732 0x21c44ca850d0a5e 0x141406b443b8a3e 0x35e286852f0a62) (w 0x1fd2220c50f0c5d 0x1e1c04680cf082e 0x111e4088094819f 0x2652226c8511329))) (q (q (w 0x265222ac50d0f9a 0xf4067445f9072 0x148441d845f0732 0x35c28684cf0a3e) (w 0xb7c16d8668819f 0x1fcc46d8b4b0dea 0x1f5a16dc7d91192 0x176c4af82630686)) (q (w 0x10ac596839f05b6 0x277c20b86df06a6 0x1a3c47883ab013a 0x11041c38b41011a) (w 0x10ec0ab84cf0cae 0x35c01e83990a1a 0x1b7c5288810813b 0x175413186491982)))))) (q (q (q (q (q (w 0x45c3c7830d0bb6 0x148432b809d0f9e 0xe6421d850d099e 0xe6431d80d7007a) (w 0x33c04a80d70a5e 0x21437580d4813b 0xe8c1d58b9306fe 0xd740ab836910f6)) (q (w 0x26fc39d42db90d2 0x4c01f82db0af2 0x14844ca800d0022 0x14bc28484cf0a3e) (w 0x195c059899485b7 0x27422a830d05b6 0x33c04a80d70876 0xe6431d8622813b))) (q (q (w 0x35c297809d089a 0x68c22a409d812a 0x1434148803d089a 0x2044106867c8167) (w 0x5a41948303168e 0x2654008801310da 0x1414286851f0072 0x2cc04e852f0a62)) (q (w 0x3401f40cf81ae 0x33e06b80cf132a 0x18ec7058a09186d 0x258c65082370266) (w 0x14bc29885090652 0xd9c01d80150732 0x35c059809d019e 0x37a468d847485b7)))) (q (q (q (w 0x4cc31d81151c0e 0xca407983990a5e 0xd9c01d800f0442 0x33c28685090a62) (w 0xb6c06b80b3013a 0x14244c989428077 0x250a04ec03b005a 0xe640c240b3805a)) (q (w 0x14c401d852f013a 0x38cc49a409d932a 0x4540798136819f 0x143404e800d0026) (w 0xec016852f0a62 0x27629881ee8077 0x2fb421a839708e9 0x204402383290a86))) (q (q (w 0x147c2978521088e 0x329c40a87d081af 0x38444a140f3812e 0x4ce1ae835b1566) (w 0x250c52c8e790571 0x26542978aeb0652 0x35c28f85050266 0x33ac40483128267)) (q (w 0x98c13c828501aa 0x195c1cd85b30bb2 0xec04e8baf0a42 0x1434067809501ae) (w 0x235209bc1330a3e 0xf7c21889bb1c7e 0x30520c2c0950c32 0x6144f38607042e))))) (q (q (q (q (w 0x14bc2678137022e 0x35c01d809d175e 0xee28f850d0266 0xec2d6854504c1) (w 0x35c29785310a42 0x187404a403b8a3e 0x35e30c8122813b 0x214a091cb690f7d)) (q (w 0x2252099c7cf061a 0x128c5b04137841e 0x8cc12089d8830b 0xbb446a41ef888e) (w 0x26ec30c86210b82 0x88604b809507be 0x35412c81f51285 0x8e45b482330442))) (q (q (w 0x45c2ef803b0cae 0x7be0f784470a3e 0x195c042809704b9 0x250c1868c1c8443) (w 0xec4dd80d7015e 0x186444340d7812a 0x1b3216dc09504bb 0x23c436f82db01ae)) (q (w 0x7bc28f805512d2 0x25430084470076 0x111c01d81ef00aa 0x8dc11e822081af) (w 0x7bc32980d70443 0x16cc06bc03b022e 0xec32b80d701a2 0x3440168a5281a3)))) (q (q (q (w 0x92a068c03b172a 0x204206bc0950a42 0x15ea068c09501a2 0x6a465987930392) (w 0x55c412802d10ae 0x147c290813f02de 0x303a0b7c0d10076 0x67457688530442)) (q (w 0x5bc0818ab10336 0x34404a852101fa 0x292c649416f8076 0x165c6088e8511aa) (w 0x1544a1860f07be 0xccc04a86190ca6 0x14840b7868f14ce 0x147c01d844701a2))) (q (q (w 0xec04a86190246 0x48e04a8621088e 0x25401d8b691021 0x2eb2091c1231376) (w 0x62c121818d1cb6 0x34409181c50a3e 0x344199803b0ca6 0x206c0d6878481a3)) (q (w 0x5be3108ca48247 0x66e1b786111729 0x1f620f7c25d10d9 0x17b406242218346) (w 0xa5c39b40c58602 0x90e01d80d102aa 0x38b41748b270489 0xec19486531812))))))))) (q (q (q (q (q (q (q (q (w 0x1aac0cd424581a2 0x91414b824306ce 0xec068815505d2 0x14dc39f8a888077) (w 0xec1c7803b05d2 0xec58a40d1972a 0x141417487168337 0x3072121c0d1132a)) (q (w 0x286430b892f05fe 0x35e439287210dce 0x229c452880704d6 0xb43f6813510aa) (w 0xc142cb813f0c3a 0xca412189570c9e 0xec32c85cb099e 0xe1c713819b1cae))) (q (q (w 0x1bdc02580d1132a 0x2d9c39f80d109ee 0x382410640d18076 0xca40688e790412) (w 0x2e611d80b881a3 0x20442a180cb0129 0x91658488528487 0x8fe11f82351c0d)) (q (w 0xcfc19e842f0a59 0x23c434386df0e56 0x32f212ec30d0d1e 0xa9c5c342db81ea) (w 0x5d419e833f0192 0x96a064c68b0dce 0x3abc3bf425b805a 0xad406481b5036e)))) (q (q (q (w 0x3263c4816d0f2e 0x1e1415b833b1ae5 0x17ec2f1862f0192 0x19cc3b98abf0c8a) (w 0x1c944bc879b0dce 0x2dec6bc89870b2e 0xc6c27083a3029a 0x1e02064c25b0f12)) (q (w 0xc3c18687a10ec6 0xc2401687890f1a 0x1dfc0d48000829b 0x30fc3c98ea10f22) (w 0x1e8418d878102c2 0x30bc70382371aa6 0x1e243c6814d0f0e 0x209a0a6c309005a))) (q (q (w 0xb452a8251057e 0x1a4c42c897f0d6e 0x22c14f83430d1e 0x231c46087d504da) (w 0x23720b6c0ad0d52 0x23c4212872b19f6 0x5b4537808b053e 0x167a0dbc0ad0d52)) (q (w 0x21f4227841b0712 0x28942128c650c8a 0x25fc0a2831509d6 0x22c14f868f0eea) (w 0x5b40db8a6f12b6 0x2bd2056c0ad0d52 0x256429c416d8a8a 0x6b41bc41b7861a))))) (q (q (q (q (w 0x244c2da819484b7 0x250c4dd814511e2 0x19e41ee8070854f 0xab432d817302ea) (w 0x281404980910202 0x22140818197032a 0x190c47140718fee 0x62049c597179a)) (q (w 0x17d42fd80930416 0x83c280828b0a8a 0x1a3c4bf82f305e2 0x3984131826500e2) (w 0x1a143b9833f067a 0x51412d82a70dbe 0xb443182b50a86 0x26ec06a88ab1286))) (q (q (w 0x1c63be82f28033 0x34a2049c61710c5 0xb5454741758b86 0x26fc54489a484b7) (w 0x1e6a153c6070282 0xdca156c85f035a 0x200a15bcc831846 0xdec06a42bf8b92)) (q (w 0xd40528b6d1c4e 0xd61c181f9005a 0x15c442f85211a3d 0xb430c8863057e) (w 0x10c01a80291446 0x218c15f85751d42 0xd601687890c32 0x14841bd8c8b01a9)))) (q (q (q (w 0x7e401a809f1d4a 0xb44c588550b92 0x10e0ab84b2806b 0x7204fc5c90ff9) (w 0x1d1a134c2690116 0xa451942df8462 0xbfe0fc80ca85d3 0xc0e04f8e090a8d)) (q (w 0x7e41c181750a85 0xc0e0fc80cb0606 0x2c02189c1a90f7d 0x40c3dd433387c2) (w 0x15c415f41038cce 0x133c09482488677 0x13c359867103c6 0x3a8446080d50206))) (q (q (w 0xd401682b503e6 0x211c30e80090016 0x7e41c1817511a2 0x199c45a80951022) (w 0x2ce2081c33b0606 0x26b459f83fb07c6 0x3430381030a42 0xe0c19d85750b92)) (q (w 0xafc18180951022 0x29d42cd80d48207 0x100c7528085014a 0x234429083830b92) (w 0x13c1d24129861e 0x23740948ea11182 0xd401686670206 0xe0c0ba80090016)))))) (q (q (q (q (q (w 0x211c04a881103f2 0x40e19d88b50606 0x129a094c5230961 0xe0c2e48ea113de) (w 0x9263e182bf0aea 0x23c45108ac502d5 0x291408186df0d8e 0x2da40c78309067e)) (q (w 0x32f406a80f114ea 0xdc01a809f0a82 0xccc24c87c30606 0xb44f981d5033a) (w 0x3abc00580090676 0x288c0428ea50c62 0x172458083e5073a 0x7e40ba82491512))) (q (q (w 0xa400682bf0706 0x1c0c25340359446 0xd42908ea11b8a 0x243e182bf0aea) (w 0xd61c181f902ea 0x27c0fc813d0591 0xc0c04a8811006a 0x1f040a58ab0806b)) (q (w 0x3c62e28b1e813f 0x1c6a081c5c91889 0x119a09ec02d1c4e 0x10020b5c51f05aa) (w 0x128c33042498076 0x1c6c5e0819d1422 0x300215fc7cf066e 0x36fc3ea42d5946a)))) (q (q (q (w 0xcde30b87dc8667 0x14ea19dc2410b1d 0x3e417243678076 0x252c33286cb0c2e) (w 0x33415181e90d32 0x190c2cb8d7285cb 0x198c00f82af1062 0x1f8c414830f0cb6)) (q (w 0x7e1378263103a 0x7e00f81010129 0x22448986df0ee6 0x84c1728ab905e2) (w 0x1f8c414830f05ce 0x7a157c26f103a 0x1dcc0cb80870112 0x1b5448986710dbe))) (q (q (w 0xc3c17382af05e6 0xa4c30e8108803f 0x197c16e86bf0cfe 0x33415182e50cca) (w 0x244c0cb82f10112 0x31b436f821311e2 0x20a4187801f067e 0x175a00fc81d0fc6)) (q (w 0xaa4321859704f2 0x18744a082930ae2 0x1b02084c5cd012a 0x114c13985d30c4e) (w 0x166453c86430bc6 0x199435f8109105a 0x20840438089019a 0x28645a0819705e2))))) (q (q (q (q (w 0x1b8c47889130eea 0x35417386df0dc2 0x20743f1830f06f2 0x9cc00f882c810f) (w 0xc3c0438c05067a 0x20b40698942803f 0x1b7c602826304e6 0x7e00f819511e2)) (q (w 0x7c0378a370329 0x1884023401f861e 0x1ba044c2b5010f 0xaf416a406f861e) (w 0xc3c03788ff0582 0x1da422b898a819b 0x26243a887330e52 0x1e4c06487808213))) (q (q (w 0x84e2e5831c8193 0x9a149c50d06cd 0x2a3c29d42a38a3e 0x124a157c51f12d6) (w 0x7446d542a18542 0xb5601689ce8583 0x28c4c582991ba1 0xb5401687ff014a)) (q (w 0xb5613c8a14814b 0x214c53d802d0ffe 0x2960168789014a 0x29412f823113f1) (w 0xb43ff85cb03ea 0xb413b87fe814b 0xb43ff8a15014a 0x78e0f18c42814b)))) (q (q (q (w 0x32a12fc28b1ba1 0x2eec64e42e583ea 0x5d4025431d8a8a 0x134426989b882eb) (w 0xdfe0d887b686d3 0x20820c0c1810095 0x16aa1c1c785011a 0x8f474d438f805a)) (q (w 0xe3c192802d1ade 0x5c60b887c6864b 0x38f21c7c5f90095 0xe5e02589d70aa2) (w 0xcc21ccc03b0cb1 0x99a136c26d034e 0x2bfc02542678076 0xe7e4b2804a8737))) (q (q (w 0x9821eecc510095 0x2dd41b985450b5e 0x143c508816b0c12 0x17042518eaf030a) (w 0x67417380950c32 0x2ebc14888510492 0x61637d804b0e36 0x33a0b5c4a302d5)) (q (w 0x1f5c096813f169a 0x92461385a915fe 0x28445d787cd057e 0x67438d82910346) (w 0x14fc1f3816b099e 0x3abc2fd860906e6 0x128c31087c50a1e 0x68c3e686cd026a))))))) (q (q (q (q (q (q (w 0x2ebc148819d0442 0x2fb433042618e36 0x2642aa80ca857f 0x19840b589a702a2) (w 0x9844288185106a 0x2ebc148819d057e 0x89c432416b8e36 0x215428f803b10ae)) (q (w 0xafe1bd80a484c3 0x5ac130837b934e 0x89c44642618f92 0xf8644e888f0f9e) (w 0x229c06a8c0b0f21 0x261c0428097011a 0x138402388a50756 0xeae0a382270636))) (q (q (w 0x21404b82f901a9 0xc1c65342f98cae 0x340c0f888ad05f2 0x147c32b81470756) (w 0x34c29941478076 0xc6c19f8c1d04c6 0x25a41128198860f 0xbe418386df11e2)) (q (w 0x340443883df1176 0xec1f08261028e 0x51e0b585210a3e 0xbe42ca847316c5) (w 0x41d187c51c66 0x1f4c3ef87d70c42 0x5ac1f081470fa2 0x51e01d851f0a42)))) (q (q (q (w 0x1f62112c2f9032d 0xc1e0e688b5044e 0xc1c06980190d99 0x98c50a80d51cc2) (w 0x89447886df067e 0x14840b583e10c32 0xec1308289012a 0x51c2a28099019e)) (q (w 0x89c3e240198a3e 0x11c3108d031a02 0x5ac28f803b0032 0x193c2db82a68033) (w 0x8961ae8329080a 0xdea113c37f0f55 0xdea130c227037a 0x67448d85270362))) (q (q (w 0x149c0138260860f 0x98404784c084c3 0x26aa047c527004e 0x9ec5e54261833a) (w 0x674016834b04fa 0x34a13dc1350c42 0x104c416827d84fe 0x4d43108c7a8697)) (q (w 0x149c047827b06f6 0x285413b8cf08757 0x23c293827b0756 0x9c0508524811f) (w 0xeae2f68b8884f7 0x265a0c2c1851069 0xc8400c43e18cae 0x88c0628321864e))))) (q (q (q (q (w 0x2e72062c51f0a42 0x1dfa111c23b0472 0x11a11dc1ad0352 0xbc21f1c0950132) (w 0xbca1f2c157061e 0x276402543fb861e 0x100e2f9804a8803 0x12a202c5f70095)) (q (w 0x2524025442b8a8a 0x10d62ef8546885f 0x12a21dc5ed0095 0x181c02544418be2) (w 0x10e621c804a888f 0x12a221c5df0885 0x17bc025443d887a 0xa5e14b804a889b))) (q (q (w 0x12a227c6090095 0x2acc02542998532 0x117e598804a88ab 0x12a231cb1d0095) (w 0x2ecc02544678a32 0x11d6484804a88d3 0x12a23bcaa30095 0x13ec025448596be)) (q (w 0x12865db804a8923 0x12a253c76f0095 0x1b3c02544ad98fa 0x12c667e804a895f) (w 0x12a25acbc90095 0x254c02544c1993e 0x136e5ad804a898b 0x12a26fce090095)))) (q (q (q (w 0x2f8402544ed9c0e 0x14166a9804a89f7 0x12a288ce770095 0x32e402545139c7a) (w 0x1466610804a8a2f 0x12a02ac0550095 0x2d24025451d937e 0x14ce6ad804a8a57)) (q (w 0x12a2a2c5930095 0x37040254547921a 0x150e2ef85428a9f 0x53a2a8c5df0ac1) (w 0x2794025414f8bbe 0x155e56b804a8aa7 0x12a18cc5df0631 0x2c6c025455d95ea))) (q (q (w 0x159673c804a8ac3 0x12a2b5cc3f0095 0x30dc025456f98f2 0x15ee54a804a8af3) (w 0x12a2bfce110095 0x85c025429b8536 0x16064f3804a842f 0x12a2c6c5b10095)) (q (w 0xae402541418282 0xeee1dd804a8573 0x12a2c7c5a10095 0x30bc02545938db6) (w 0x8b6116804a8b37 0x2a9205bc0b70095 0x1454025459d8bbe 0x836106804a8a2b)))))) (q (q (q (q (q (w 0x12a2cfcaa10095 0x82402542198432 0x9c6138804a8413 0x12a015c02b0095) (w 0x311c025407580ea 0x90e2ef82428b43 0x12a2d1cb690095 0x47c025431f863e)) (q (w 0x5360a6804a823f 0x12a11fc23f0095 0xa9c02540b5816a 0x5b60b6804a854f) (w 0x12a15bc2b70095 0xc7402540998132 0x5ae0b5804a863b 0x12a0a3c1470095))) (q (q (w 0x64025407980f2 0x896112804a8033 0x12a1d5c3ab0095 0x31402543218642) (w 0x12e1f1804a818b 0x211a12dc25b0eed 0x1d9442e43e39266 0x1f722d4c857106a)) (q (w 0x17422d5c8c50c36 0x16dc1ff45af883e 0xdfe0de837e87ff 0x1e1206dc26301b5) (w 0x187402345b18492 0x1e1413389428b67 0x1f140da81b31036 0x1e9c0d588270a1a)))) (q (q (q (w 0x16c441341b3903e 0x16c640f81a50342 0x6bc41341b38366 0x31ec576881a8b6b) (w 0x6cc3e2850d0b6f 0x6742db41b3833a 0x1f12124c81f0492 0x209a124c2490b62)) (q (w 0x1e9c0d5836786ce 0x6ae0d9819d0492 0x209c29f803b1605 0x207c0d381af0f4e) (w 0x6ac3c281b3033a 0x1f140dc8366835f 0x6cc0d58785035e 0x8543c241ab833a))) (q (q (w 0x6be3e2819d0342 0x1f140d781a31035 0x6ce63d881a835f 0x272a0dcc0e50809) (w 0x14fa10ac1af103e 0x4c601e8c710262 0x8540d7832d0365 0x31ec1a3881a8493)) (q (w 0x856124819d042a 0x9260d7819d05d5 0x92440d81bf1911 0x6fe10a8785033a) (w 0xb02124c2150245 0x207c0df85b50a16 0x9240d782150f0a 0x31ec4d5881a837f))))) (q (q (q (q (w 0x6bc0ce88050a42 0x9840d74215837e 0x6ce0df80270366 0x1e1409187e71831) (w 0x85441081af033a 0x20644e280aa8247 0x18cc66180230876 0x16641d180b917d2)) (q (w 0x31c4415803d0aea 0x250c30e853f0802 0x8e411e8231137a 0x20cc0ce881f0b9e) (w 0x209441086570356 0xa0413180470a3e 0x1fec6d881af0246 0x8e0df81b3042a))) (q (q (w 0x20b205cc0e71ac9 0x9dc0918023050a 0x2e40dc40238246 0x126c25186151352) (w 0x62429f805f0b66 0xf401c813118e2 0x8c03e80c1017a 0x207c0df81b30246)) (q (w 0x8e0d781ab033a 0x69c40d806d0f09 0x8c3d381af0352 0xf637489428047) (w 0x250c2ba863b1285 0x207c0e4853f18e2 0x1fc13b8ad881cf 0x39c251849f1512)))) (q (q (q (w 0x39e4a181c9103e 0x127c544807f15b1 0x72409281c90946 0x2091c943103e) (w 0x496140882b0a92 0x31c42ba8be90856 0x195c011881f0a7e 0x1fec29081231042)) (q (w 0xec419894301ce 0x11c0e4851f104a 0x82c2c981248263 0x26f45448e41051e) (w 0x36c409182630262 0x207c4a180e70ff6 0x11c29088210046 0xec419851f104a))) (q (q (w 0x72401e80470c3a 0x105c041403d903e 0x113c53240838f0a 0xac42e4842b0962) (w 0x55c1ca882481cf 0xc2419f4123827e 0x23c441986df00aa 0x9cc0918195003e)) (q (w 0x2a247208be31036 0x16cc011881f0946 0x1484416803d0f0a 0x31c4073882b18e6) (w 0x16cc40c881f0562 0x14845f140e78a42 0x20b40738c5e824b 0x2e0a073c03d0f0a)))))))) (q (q (q (q (q (q (w 0x23c418780d30dbe 0x31c42c68cb31066 0x128c24f84991c82 0xf43c28023103e) (w 0x206c5b085b31042 0x1a32098c0e71032 0x4c40d5c5bd0ae2 0x2ffc639413181ce)) (q (w 0x7c344882a835f 0x14d42c681231066 0x6bc24f8a890932 0x1484092881b0dd2) (w 0xf43c280e70262 0x20642d98023103e 0xec228401f9286 0x250c041882c81cf))) (q (q (w 0x6ac0004083807a 0x8c29d803b1066 0x2b4a091c04705ce 0x31c437485770cae) (w 0x207c39e88250246 0x20e4a18083003e 0x20942cc84371055 0x15441980010222)) (q (w 0xc2415582b11432 0x6644b389030d26 0xb9c011881f0fc6 0x20b413985b3003e) (w 0x1e1404181cb1036 0xea44a18625007a 0x20c0e280471c82 0xf4c01e8df91552)))) (q (q (q (w 0x20b462f8943103e 0xf601e87850752 0x2eaa041c03b1b59 0x2ad443a41239762) (w 0x4d2092c00d0022 0x188409a41318c3a 0x37606e838e8357 0x6be40f825b1899)) (q (w 0x1694248812306e5 0x250a091c42b1776 0xfbc40f831d16c2 0x111c5da896e8367) (w 0x20b20dcc5a50a32 0x29520d9c4130366 0x14e46ec88331746 0x98c137897f0dbe))) (q (q (w 0x2d041a1868f11e2 0x7443c283831036 0x8c41482af04b6 0x39041f785c3103e) (w 0x51428f80470202 0x6fe40c803d0f8a 0x147c0df81af1059 0x6be72081b3104e)) (q (w 0x16ca0d9c5bd06ed 0x18743d941bf805a 0x8601087948397 0x23120e8c0d31ac5) (w 0x2d840eb42158b4e 0xe8c45c41d788fa 0x162c1bb8bfe847b 0xa2454088648493))))) (q (q (q (q (w 0x9ce0ce896084c3 0x59e0b384f91339 0x26c140cab51319 0xc6422142af99e2) (w 0x29a160c3ef045a 0x55c5b942eb8b92 0x1e4c3c3866d063b 0xc7618e88fe865b)) (q (w 0xf221b3c857106a 0x110c1b8837782ea 0x148c1744383887e 0xa4094838285d3) (w 0x38c2e485670dba 0x148c7654129965e 0xe0c15783fc8707 0x2401683bd027a))) (q (q (w 0x29b40c44383833a 0x241578cf100e6 0xe56016816b033a 0x62602e80670311) (w 0x11740ce853f0729 0x321c696843f0886 0x28c1fe43838706 0x4a429083ad004e)) (q (w 0xe5403489f8872b 0xeb429080270146 0xc7442043958252 0xe544fd43a9915e) (w 0x83c57943c98252 0x215c459883f0fa6 0x1a3c4bf89df0966 0xd9a1e9c323019e)))) (q (q (q (w 0x704184832d07b2 0x3541e98189031e 0xefc02e80670792 0xb421480f5073a) (w 0x117469683ad0706 0x4a41ca82c1087e 0x78c42b406781c6 0x354045820f07b6)) (q (w 0x62615982ea8117 0x19e094839500ce 0x19c1de85230311 0x14041ed40678252) (w 0x186431788630a8e 0x2b441a4129812a 0x5fc05f812f0f12 0x23a45478be502e2))) (q (q (w 0x14742a38bed06fa 0x1b7c23d847d0252 0x35434888f10e2a 0x26c05180610332) (w 0xb4214835b010a 0xebc04a83bd06ea 0x19746784061877a 0x4f419a84f90726)) (q (w 0x148c0168061033a 0x1842e482c680c3 0x148c16080950c3a 0x18603380e301ea) (w 0x9a056c1c11989 0x8b42bd8e271896 0x65409f80ad0646 0x1bb401340bf87de)))))) (q (q (q (q (w 0x254074822d027b 0x8b4713813c81d3 0x2b42d5413d87de 0x27e445c89bb00ca) (w 0x26c29080270c6e 0x26ec5bc831c815b 0x116c21486371172 0x2b344dd41718136)) (q (w 0x18dc0ff817082ff 0x172422d802d015a 0x321c5688619027a 0x26c074842908ba) (w 0x34b4221843f06e2 0x7fa056c3ef06b6 0x1c9434b80bf0c6e 0x186422d802d015a))) (q (q (w 0x3a422e8c8715a2 0x110c21f83710136 0x2b61f7835b1a5a 0x2fe6968c871685) (w 0x26ec094839d0639 0x27ec47b80d507be 0x11046e840e9805a 0x9c0fa895d0253)) (q (w 0x33c42e4842901d2 0x120c61e40e9805a 0x2e2c466831d0116 0x18641ef862f136e) (w 0x277c38a847b054a 0x354336868f0d22 0xfbc07482d5012a 0x1141ba82b50852)))) (q (q (w 0x1160168cf1088a 0xfbc11683f90279 0x22c31b80448117 0x110c22d80ad017e) (w 0x3d40308c87087e 0x19c0718031021e 0x1141ad8014808b 0x11607180670062)) (q (w 0x11407182e90229 0x984144883480c3 0x1862e4806080cf 0xc4017800906ed) (w 0x110c02281150052 0x38c030843f06e2 0x53 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084112724291507142688),(1,34458075451054643992657959),(2,36271648783038509220282407),(3,1121499123834839191),(11,76171514118675878886400139),(12,1013432524591038578),(14,8782530966338704686193726175051790),(15,1013412182954844214),(16,8264825971336050040848),(17,12214255649),(19,123160269013145),(20,14161666199),(21,842273745229897842),(22,1581239),(26,136903090692231),(27,119859250946183),(29,16980386015),(30,123707273224246),(33,1558295504352788539),(35,1491030),(36,56825417187140972361957516),(37,124259444605014),(38,106114617442449),(39,123158188458017),(41,391844507085578258),(42,1139547609687883890),(44,136901680824378),(51,1135012671697158205),(53,1121512869139595417),(54,12953297041),(55,86745039536134485736423450),(56,37783211921946417352228890),(58,9187451443338951581810),(59,2914918868504595922966),(60,74962071790244229817950322),(61,16644571200),(64,37782879876059934501347342),(65,16980385967),(67,1490999),(68,55),(71,14966071329),(73,136352327688256),(74,1523798),(76,1017933375104016498),(78,1523827),(79,708177872841491408119566884896),(82,12281446446),(83,8781650092015765274763),(87,16644964464),(89,2031809),(90,37783138157505163483897870),(91,1099002568859426930),(92,1013432525933666459),(98,9039963065740137291890),(99,1013431974969450649),(100,539789010548616072404778049552),(101,136901748514982),(102,37782289463144991911313434),(103,119859250954267),(104,139103321940151),(105,16712081584),(106,1425454),(107,1013432524188598350),(109,1121496370290016305),(110,1017911382321029234),(115,139103321694361),(117,16616891588724640790009755555990806549),(118,1121523865665241282),(120,1062978719575564427),(121,86443952171194159812960288),(125,124258639863983),(127,10552618576337484054640),(129,122059683872969),(132,343044507442738779007729504566237886537760),(136,911160140858078901958682738722),(137,71939794188743398680805580),(139,131956496654414),(140,5760432135305116150217077826986007),(143,71032620132114318683619442),(145,76473450493254741932916850),(146,1008913531800797217),(148,1022433126172188786),(149,7464236255425580095597346554249250),(150,309520072839559989372977274906),(151,96718677764131256539545629),(152,942113),(153,7600923335263932358715),(154,704545),(155,8634004010904221769771),(156,9298239962829606887517),(157,62569069307998209798430854),(160,9335174009767454777458),(161,1071963376895615151),(163,8634089659020661194866),(164,41875428490876228158232383763681501216),(165,1135026965348057115),(166,9187302786611653615632),(167,136353267212366),(168,136904768757913),(169,166029410197518),(170,139102986395826),(174,136905238446247),(179,8302034752696185471131),(181,105563586183201),(182,129203019341938),(183,1080963975791435855),(186,129205905178738),(187,9335151509913206481083),(188,8892402622847146918063),(189,15704965226),(190,12765628834200420999227),(191,777501306705948911337808035866),(192,126035128894307208792604731),(193,71939277607844043455742094),(194,864793393506025505),(197,16980222109),(200,1058470172212961421),(201,5111746641952664570096724385988622),(205,16980467937),(207,1288077326143430681),(213,450593),(215,581898014015761143379503005719),(217,1121528813534781646),(219,2398342472749400956954),(220,76473745654670720167854194),(221,4612122915974116999197),(223,1581171),(225,123708011667601),(227,1116994972370542650),(229,10201489432),(230,9298239982621621100591),(232,1121519466343432336),(233,122607291908238),(235,9187487468283786698841),(238,113259563843727),(239,8276094665860160089353458796740640),(240,355821206349496334),(241,282282671080314557490545213454),(242,23757471843),(243,103914587431048),(244,1819509228529057826),(246,16712081457),(247,2031811),(248,9298212975317508284491),(249,113811735830663),(251,67707963330606158870315041),(254,16107069552),(259,436899197539819542),(260,102816619323506),(262,6899906522572792053874),(265,124258102993071),(266,9298276029017134923869),(267,16376160370),(268,6936818045460558168178),(270,873794546454290578),(271,792368066622559034005006794777),(272,1080949679992610849),(273,8117522252870723018904),(274,9335174031759902204018),(275,1008911879848075288),(277,71938724092911498036560018),(278,999901933895303246),(285,83572547919905),(286,9150566911256583331915),(287,102816619274354),(289,12282282099),(290,927847086555775009),(292,1121528814340161742),(293,113261912186958),(294,11142342363015744405542),(297,554655171795265149568732496008),(301,8302034752696118091921),(302,390660774542806199975480254115423709274138),(303,12282355763),(307,9335174021312327196817),(308,1072086299601892661338254344209),(310,4169175852932267163665),(312,1139531116543623282),(313,123709823868961),(317,8265145767595819016335),(318,136905372328081),(320,8265006116423945207841),(321,1080977167783157775),(326,1004423125709242521),(327,1771099123350495215630),(328,105563586428961),(329,139103321718941),(330,871577494217983975580150186016),(331,102816619585650),(332,100617327632498),(333,1139547610090717298),(335,1288061931168702478),(336,16617317561419301641822431885672923142),(337,122610244763801),(339,9335174019113975038066),(342,1080969473349779489),(343,67707483715237151939543073),(344,16711950537),(347,1058465223135477874),(348,8043622689883399733362),(349,1139543211842838704),(351,1008928924963889216),(354,16644243480),(359,940910601039015841510602686524),(360,71032730835103358228185226),(361,15975272224433916608537),(362,16174735535),(363,842259452384034902),(365,12282355735),(367,94017976123528),(369,8191345281055680200843),(370,136901748514991),(374,282282671080314557490545295374),(380,122607828066319),(381,113811198918791),(383,136901748514951),(385,113812004331655),(387,122608096649249),(392,11585037196439035723823),(393,1116976278525190177),(396,986402130398109811),(398,3357676757270472687638),(399,1139547605325471858),(400,1013432524389965938),(402,16980123835),(408,1771099123350495215633),(409,1008919576698814492),(410,8191340770858311590027),(411,136349911769116),(413,1071985919098593450),(417,2398342468350481932302),(420,589318098501998861084173492375),(421,75262347674063152295305270),(434,14794739153262386675778),(436,117269494288334069109948482),(444,2398346971400554889233),(445,123160269160512),(447,1008889885924794401),(450,113263121064070),(453,123709756252313),(455,124258908258418),(459,1139547610962870386),(460,16980492513),(461,71335294322393143039246450),(463,1139547609016713330),(464,1080977172749623354),(466,4612122917624860860448),(468,554663030919640546513952964630),(469,1103510017045618802),(470,10201784459),(471,120410416431246),(473,6125535305539846956169048141152290),(476,61149599567608199656958045518241062959),(477,8670983147167744909426),(481,1053963823470985419),(482,981897982156300426),(483,1053955576194228362),(485,1053962173398212746),(487,12550643851),(491,6368958896100940945220406138454056),(492,292766964282212369),(494,842266599142613106),(495,16644784218),(496,1004403334030155946),(497,8855301948774091194429),(498,11585118278275161350194),(500,986391134678147211),(501,72846562326917117671702722),(506,8633724794875492786192),(507,32342123274879160088264721),(509,11585118263981107396634),(510,113813011087502),(511,9335151492319476727965),(512,129758144053362),(513,134155586912370),(514,134154512908402),(531,16107044919),(533,15772442738),(534,9150638968849547518027),(535,7158178972145177116786),(536,136349643104279),(537,1562799104315334681),(538,15705333875),(540,120410819158130),(541,134705409581170),(542,120410684416114),(543,119860996235410),(544,124808731189362),(547,139104933027954),(548,981868287690989591),(549,7343049349592778218679346689310730),(550,134704335839346),(551,136905641074802),(554,1017928977057505394),(555,20771479611373918284407259527203119136),(559,9298276030116244635762),(560,995415378242396298),(561,1139547610761887858),(563,842273746773524594),(564,9298276035064046960754),(565,73752592536779443454320793),(570,129208187142258),(571,124259646742642),(578,124259109585010),(582,1080987066072694873),(585,123314123386405014953541657),(586,123155503849561),(587,16712081553),(592,129758144315506),(595,1099002568523808882),(597,136904365957321),(598,124259378307186),(599,8191345281052122964082),(600,1121530463406276722),(602,15772237938),(603,16107618416),(605,16712081603),(608,559615093345517799776568885302),(609,13355924648406880313355),(610,1058473469606953074),(620,120410416431302),(621,76472749431392302233903218),(622,8855491110951476633678),(623,102816619225202),(626,123314123386407213708361757),(628,1080977172481187927),(630,846779546565165170),(631,2028478672963555933725056765018140),(634,3394610782210772647958),(637,102816619479154),(640,9150639005139001606187),(642,1139547610761625714),(647,16711753881),(648,138555109695602),(649,139104932921458),(650,1032495794575179479080858001434),(651,8338874179505261527154),(653,1135028616763613340),(654,139104932790386),(661,1017933374499733618),(665,1032495794575179479632694444058),(668,1441187618846343197),(673,2031731),(674,1139547610694467698),(675,129206173646962),(676,282282671080404632232341659680),(679,76473745632146124961103986),(680,10469924892),(681,134156190892146),(683,1017933924591100018),(686,124255217016946),(688,70730351792736862601855090),(690,846779546564911218),(693,58639839069354975934070898),(694,1914073277308387342),(695,1121525513992953970),(697,16174882992),(700,7158178958401281769586),(701,842273747041992818),(702,10551929466764516515865),(703,9335174021863693779058),(704,1139547610493419634),(707,60754426100887966954143883),(709,9187564047074604990664),(711,102816619552882),(712,1062978719844131005),(714,3357676757270472687630),(717,846779546565034098),(718,138555177107571),(719,102816619348082),(720,1121520566325100658),(721,139104932823154),(724,777497074875311477968066723887),(727,2292159902540046309893472935878690),(729,1491059),(750,4564091871485010826522934976397326),(752,55311713847557664968933408),(757,139104932995277),(766,10551947481162623344672),(769,1080949682677350433),(775,16644685902),(777,123616354697175890374443033),(785,136352327458880),(788,1053965468308422745),(789,1121528814138826838),(791,16644177936),(806,15975704552955713945614),(810,309519165923766780675810918429),(813,14351864145614343323654),(820,1842027226665910306),(824,3514655),(825,3547451),(827,119857237680263),(829,702645111263797276),(832,3449113),(835,3416349),(842,8302007720652993462429),(843,3547423),(848,1801505829296980022),(852,123155772473377),(857,3579082731498989117472),(859,3481903),(861,3547439),(866,986403777450582091),(867,9298212957725321977899),(872,16712081644),(878,124804368777350),(883,3547457),(884,9187491980682326179997),(887,14647165200672710262850),(889,14942313105852063088706),(890,15052993570294320398402),(893,12885844032),(894,896306371543924372040243961903),(900,3481935),(901,3514703),(908,8228121655819296432294),(909,123158188490785),(910,12802603372845937917984),(913,3514715),(916,80273610948675),(926,123709756276893),(930,2973999),(934,1288072927291588630),(936,1080944184179867760),(939,1134990677303369817),(944,297140974714950986839901093940),(948,1053922586415644778),(950,3210003717241516040217),(952,1134986279256989775),(954,3416445),(974,708148856186404542788254531601),(978,8634076146023695605907),(993,1794255),(1005,1013429226861772982),(1008,66498779342142890883367052),(1029,708163969013839111175342243872),(1031,453120210480749292626196684832),(1035,8781474435136079716487),(1054,91282754745906969293742122),(1140,1080969473349263407),(1141,1053925883809448025),(1142,1117015866715603057),(1143,1117024664017289336),(1144,3383583),(1145,10588994084000791724064),(1146,1008926176184057889),(1148,75264524164654729448087584),(1150,8855491099955487432747),(1151,1288079525166710806),(1152,708176663915671775896394014742),(1153,2398328957551801188366),(1154,9298275991627162722397),(1155,1008908577555570715),(1157,3383599),(1159,12953264273),(1161,3383611),(1162,1004405532986228875),(1163,927843781712404495),(1166,34156139382775536758947882),(1170,1058448728514674830),(1172,127558516924591),(1173,16644923619),(1174,1818670),(1175,11806425149669892284448),(1176,1734183115005916004366),(1179,12282380311),(1180,864770300876431424),(1181,1288079525166710798),(1182,10551974509357860085774),(1184,16644489303),(1185,2031798),(1186,11142315338119512449038),(1187,123154966519841),(1192,7158178974346951868550),(1203,2398346971950310670350),(1209,309519165923766780676683456544),(1210,8377184878184582828580199610146858),(1211,986394981559394438),(1215,3416379),(1216,2580767),(1217,707150362641645626),(1218,981864992377716826),(1219,309519165923766794971609792538),(1220,1134987379708313724),(1223,837749804301860922),(1224,1581216),(1226,1139534415615557826),(1229,34154552733070276633559054),(1230,122060556427459),(1232,16913465468),(1234,1121530462668038296),(1235,12886392896),(1240,100617260753046),(1243,16644833376),(1245,16644522042),(1248,139104396099633),(1251,29319845722916825407553568),(1253,8302034738949739716753),(1256,8191340768109532520602),(1261,19647258394225192422604814),(1262,15973753039),(1263,3416411),(1272,15101075609),(1275,127556637876399),(1276,100617059385486),(1277,999912929012080779),(1281,15973507238),(1289,1771099121151471960078),(1290,12282364079),(1291,12282363950),(1292,3481969),(1294,1135030266030686301),(1296,3383659),(1300,1634842402890383392),(1301,1053965467771609194),(1302,14056981996249688064074),(1303,12550815771),(1311,1071959527396614286),(1313,5903647236803349577862),(1314,19647258394225192691040270),(1316,123157516910679),(1318,1071985919098314891),(1322,1414199006430904349),(1323,91281500304216125042147366),(1325,15906332826),(1328,130854568714382),(1329,1771099121151471960081),(1331,3416427),(1332,8191340768109532520587),(1336,122060489121946),(1337,58639839069354975732777094),(1338,1080959577744744497),(1340,14020088508102268911676),(1342,999912930287149198),(1346,1080969473349509184),(1347,16175055055),(1349,7084387452663326171179),(1351,1013431426891710658),(1352,8781668105863512318086),(1358,56825306493165181198278796),(1363,1008919579114192929),(1364,819750799357165583),(1365,626456299680560257235109888134),(1367,999919527894032538),(1368,1288077324331466777),(1371,2213875024315052933134),(1372,37781330205426611501801486),(1373,1013431976714576017),(1374,1292566082363932698),(1376,70730351792736862400528588),(1378,13356005721448725102666),(1388,7379490350989369811084),(1389,12765709902292852490266),(1394,102815746965565),(1396,8043708243427744768027),(1399,130857656139978),(1403,15791237168294584082458),(1404,109412398870107956040917039),(1416,13577312604388730609711),(1418,1925342),(1424,114852565058373786924490781),(1425,6369256027706776000641441565368346),(1426,1058469622188753101),(1428,12765709907790410670109),(1433,13356005721448724906026),(1434,136905573965977),(1441,123709823844559),(1445,11806208973589243494429),(1447,12550815898),(1449,1630427866926506058),(1454,15772426447),(1457,2914918868503589240846),(1458,75264524164654729448095776),(1459,1974494),(1461,684626315781464088),(1462,1818831),(1463,12281298967),(1467,1012721393541574235948188811274),(1473,1441249191900184608),(1478,3394610782212584636438),(1479,1053965470992777249),(1480,11843593371689775751200),(1482,16980541660),(1484,9335151500016058122428),(1488,100065759387672),(1491,11806353092076122865689),(1492,14020088509751939129436),(1495,105563586494497),(1503,7564079388915934544008),(1507,14942159963120948363279),(1512,130857051955366),(1513,1139516821147566234),(1516,107215268880409),(1517,139103993028762),(1519,1974473),(1522,995415927595483293),(1523,139104932995307),(1524,1071984269831094446),(1525,1139544862318362829),(1526,2040049),(1527,16712106073),(1528,9298086840444423774301),(1529,109412398870107956041179215),(1533,1121515617918664857),(1536,11806479192865622130720),(1537,1080977172481187894),(1538,11806479192865622065184),(1543,139104060407965),(1544,139103993299101),(1547,3394610782212584554510),(1550,96721223730091791860858912),(1554,136905573990601),(1560,76473745654664123098087611),(1564,8670924591577570017474),(1565,1022419930287661190),(1568,9298240005718076661856),(1570,1071978770998051017),(1574,819734304602578998),(1578,1080963972637048849),(1579,1080987069697146934),(1580,1080963972637253686),(1582,819734303528837174),(1584,3579078225698459222045),(1587,1008928376147591222),(1589,114859759342597481028821024),(1592,1013431425616593053),(1594,11806208973589042167833),(1602,1071977121730609294),(1603,119861331779730),(1605,130853629116558),(1606,10588940040805330313248),(1613,1071985919098724522),(1621,999919526887243932),(1624,102266795909178),(1625,1288072926284922897),(1626,19647258443765338347929626),(1627,873796744135131270),(1630,12282355862),(1631,8781668101465398689926),(1632,11806208973588706598929),(1636,37782289463144991978422286),(1637,15200680102428179562528),(1640,10588994084000791658528),(1643,122059683872910),(1650,837748703112060986),(1651,1080977173152276544),(1652,1080987069697228864),(1653,113259361722383),(1656,123158188392481),(1657,123152886317135),(1658,927843788289327131),(1659,1080966175620202523),(1660,15033172023),(1661,12987070831177165439005),(1664,14631223386),(1665,16912924796),(1668,131955220553814),(1671,927847080649941007),(1674,837748702038319162),(1678,927847086019190848),(1680,824256600088977543),(1683,1071980969953902726),(1686,121510666330258),(1692,1080983771161567322),(1696,131955220938849),(1697,70730351788228314701971594),(1700,1116971880478941263),(1708,1008889884716498961),(1713,131956429406352),(1714,1013432525933666450),(1718,1013431976446140561),(1723,16175169712),(1726,12953542810),(1727,13355929156955920621615),(1728,8043735295270669844679),(1729,8043708269824413597895),(1730,23878683284360327426474001),(1731,7342641909284524408967),(1732,16711876809),(1737,136354475475033),(1739,927825092632322126),(1743,1080947479962837016),(1746,1071953480082833547),(1748,15772401839),(1750,1818799),(1752,927841582420713487),(1754,16175055023),(1762,12282093703),(1766,134700376170642),(1768,12282380463),(1769,15033327712),(1771,13355924648408021327914),(1773,15101288623),(1774,981870491076845706),(1776,1013430877135913114),(1778,103366643802266),(1781,139104127246514),(1784,12953542831),(1788,15101190319),(1790,15089733908563463725062),(1792,1000285777286411089550051131417),(1798,122105197422657603906060313),(1801,1288072927291637782),(1804,1071959527598186635),(1807,100617260589203),(1808,10551929466763308433433),(1810,9335110969818904748188),(1815,103366643802259),(1817,119857236893723),(1819,16712106225),(1821,16980517057),(1824,12215058455),(1825,8633913996085943459883),(1827,102264782405655),(1829,27505239328232134907527182),(1831,1117024657037074511),(1834,13825368142),(1838,1504245711217672239),(1840,11806425149670160719904),(1842,1621361843598065703),(1843,1008919572671488015),(1844,2914801762269296590870),(1858,130307094667439),(1864,122408351372412926619615298),(1865,123617277192009961460531234),(1870,123315045737123898500644930),(1872,12282175623),(1874,122059683405959),(1875,106114617417881),(1879,136905574064281),(1880,851260053696643208),(1889,131947905597519),(1902,65893320177501174644793376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574829 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2062017c90110c5 0x34b2018c825063a 0x21d415340458972 0x18602a850507ce) (w 0x3982045ce930679 0x20dc5e9884f15ca 0x4fc2c2820b041e 0x1b7c56281971112)) (q (w 0x1ae44858a670ce2 0x2b61aa83510d6a 0x3d416182cd1039 0x2b944b340bf83d6) (w 0x2fe5e9884f017e 0x8b401a86171109 0x188443540e990ce 0x1ca4074881d027b))) (q (q (w 0x21bc0b1852302ca 0x219c1a983510966 0x65c34789df03c2 0x2b44a28837027e) (w 0x251441b8251017e 0x2fe056824f0416 0x1440e86170b3d 0x6642e980f50586)) (q (w 0x1d2c51086970ea6 0x2fc4448599158a 0x2b44a28251106e 0xd7c1b0835506a2) (w 0xd4402140ad86c6 0x104c439404386a6 0x3a630c8884817f 0x7e45e88373089e)))) (q (q (q (w 0x154c59282e30e52 0x170c435851f069a 0x4f440e842b0aae 0xdcc1da8aee82e3) (w 0xd3439481f917a2 0x207421585570b86 0x29346f04189827a 0x5c421c81890782)) (q (w 0x2bba0b8c42b0b86 0x5c427981890782 0x2b20b8c5c30856 0x2d3c0b0816b012e) (w 0x21f45168b20815b 0x13e44448bdf0f96 0xd442678a8f09ee 0xb44278355069a))) (q (q (w 0x62643c813d103a 0x21e411682970159 0x2074016884f04d6 0x2222056c801027a) (w 0x24742cb859908c6 0x1d2c35d824d000a 0x2b441b820f0b0a 0xd841aa835104d6)) (q (w 0xb4427836306be 0x21e4400813d103a 0x2fb443e40ad910a 0x62430c8885015a) (w 0x36b4435851f02e2 0x1f0c43340ad8a3e 0x5c405680be82e3 0x6265b3817190fa))))) (q (q (q (q (w 0xa8c3d680fd00ed 0x219c1a8834f1002 0x21ac0c482d50a46 0xb442781b102e2) (w 0x2b4439813d103a 0x221430c886a80ef 0x15c428940ad97da 0x2b405f887c82e3)) (q (w 0x2642ad84fa817f 0x62609e881d00ee 0xbe41f941e18cb2 0x21e456287490e16) (w 0xd541a8834f0856 0x2b443e813d103a 0x22241cc80be83ff 0x207404c818903fe))) (q (q (w 0x2fe0f08077027a 0xa5c1cf80290595 0x2fc09e881d10ce 0xa400088888053) (w 0x2fc08b88730362 0xb4427886b03c2 0xb9c056807710de 0x21ac074813d103a)) (q (w 0x16540d6878a8053 0x7d464580850142 0xb4427835306a2 0xa441b807710de) (w 0x2fe2e4813d103a 0x16143a487230085 0x20dc1aa8351041e 0x3a603b886f0052)))) (q (q (q (w 0x1ca41b982990909 0x12ac57783bf0762 0x200407488790856 0x221401a85c9017e) (w 0x20741a6886b0c32 0xfea05fc867027a 0x20c4fc88890416 0x19cc0ab802d109e)) (q (w 0x21f420988730e4a 0x1c2472e8801015a 0x1dc43780430e42 0xd3c05f8029106e) (w 0x2b609e881d06a2 0xfcc38389df0085 0xd3c05f80ad010a 0x20dc03b886f06a2))) (q (q (w 0x187443540298052 0x31414e40298052 0xdc41e28aee8087 0x19642958043094e) (w 0x7e421585c316ba 0x10e004800b02ea 0x170c2158da9197d 0x15bc03c40778086)) (q (w 0x1e621585170a56 0xeec03c800f023d 0x170c65f80770a42 0x63a03bc0430856) (w 0x164414c855d01ba 0x11842c480150322 0x2bbc1688359078a 0x359402287e080f3)))))) (q (q (q (q (q (w 0x63c0e28dcc808b 0x15d430a40ad831a 0x100c056847718e2 0x174034833b008a) (w 0x440078a4d15de 0x148401d801900f2 0x10c23a842b0b86 0x10e58a8077005a)) (q (w 0xdac24282990029 0x3b42d68468808b 0x10ac2e18c9b0802 0xe441e2800f087e) (w 0x326c2a3837306fa 0x10c1ab842b0b86 0x151c5a18d8280bb 0xd5c2e18c9b056e))) (q (q (w 0x17423b836f0086 0xdf461c405d8856 0x18c4262406986ae 0x10ac6c0840308d2) (w 0x361a03bc19b0086 0x3141c7800b0066 0x14dc2538d81070a 0xdb403b80430856)) (q (w 0x170c03481130736 0x128402183570856 0x11dc5a181128087 0x170c0218371095a) (w 0x162425a40438856 0x7ea021c05d0086 0x12202ec22f0132 0x2b42988c710a1e)))) (q (q (q (w 0x7ec01682330032 0x10fc22f821d0cb2 0x44007806500b6 0x8ba02dc4a70012) (w 0x62032c09903ea 0xdcc6be83ed18e2 0x8d40068be90aea 0x10c032805d046e)) (q (w 0x145c17e82f71bca 0xf2c295843f08be 0x16c032865913ba 0xd1400c40698086) (w 0x1de1b983ed18e2 0x157c1c980bb02dd 0x1b4408b80770aea 0x8dc11a8a610c2a))) (q (q (w 0x4c02e825504ae 0x196403280690016 0x10c4ee805b0796 0xdca02dc4a70096) (w 0x196009805d9b12 0x1da44c781570259 0x7e43a88989130a 0x264400c40698a2e)) (q (w 0x188400f40798a62 0x16c1ee80790596 0x38c05c800b1a4e 0x195c23b843f089a) (w 0x147c05b804b0a42 0x1e42858064815b 0x14bc23b80ad08be 0x280c5e8807680cb))))) (q (q (q (q (w 0x296c02d8231046a 0xc8428f8657060a 0x349c638867680b7 0xd1c00c407797a2) (w 0x10ba03cc53118e2 0x15d41e7855f0066 0x147c03b80790a36 0xce32b83210a42)) (q (w 0x21ec43f812d1115 0x16c09f803310e2 0x14841e184cf0a2e 0x45c05b838f0bf6) (w 0x11dc056845f17da 0xce032851f0086 0x31c400880691405 0xb404c8d890032))) (q (q (w 0x2fb408b80650066 0x10c2fd80ad08be 0x195c28f80b70a5e 0x252019c477099e) (w 0x196431805b8c32 0x5840ac8c3b0a55 0x2b92034c4df052e 0xb24166833f0692)) (q (w 0x98c0cb88f10dbe 0x8a44928259010a 0x7d45018247014a 0x2af40ca40778b8e) (w 0x215c0d487b480f3 0x2de3108022815b 0x69c3c440b9805a 0x1eba05dc23b0f56)))) (q (q (q (w 0x4c09240bf97b2 0x376256857e818b 0x11c31082951a05 0x3a601485ae81c7) (w 0x375a076c1b51695 0xf341b941139442 0x496193856a823f 0x252047c08f0749)) (q (w 0xafc1bf84d50d66 0x211a096c527005a 0x307409689bb1c6e 0x135432285fb042e) (w 0x149c01682bf06fe 0x1cb43ba87350dce 0x4b41878000825b 0xb415f837f012a))) (q (q (w 0xae42cd412d8a4e 0x4f625483090aca 0xa5c09e8a2f0a65 0x4b626a872d025a) (w 0x1a843d9848f06c9 0xa429384951146 0x4f40478000827b 0x123420c8389056a)) (q (w 0x4b42968d9317da 0x149c01682bf06fe 0x98c1a1408f89aa 0x209c0fa80a50e32) (w 0x21d401382470c42 0x1f54420808d012a 0x147c29188910f2a 0x183c04a86191a92))))))) (q (q (q (q (q (q (w 0x2fb46b1412d8a46 0x4b428f813d8a46 0x32cc14f8e46825b 0x148c405879d011a) (w 0x147c09686a9012a 0x5660168a48811b 0x2c413780eb02e5 0x1a1c1868cc118ea)) (q (w 0xa447886df0d1e 0x2c40ac88588163 0x1fc445e8841028a 0x25420a84110816) (w 0x1aa4096808d1ab2 0x38ec42940eb8a3e 0x106c210889d0162 0x20ec67a8d4119f6))) (q (q (w 0x365c3d888930fd6 0x1aa429180eb1122 0x23c4395812d0a3e 0x147c2918333011a) (w 0xc345c181d0811b 0x2fc43178e3b0f12 0x358c36f872b0a5a 0x1e1c3c0819f11e2)) (q (w 0x2343ca80210efe 0x147c29186a9025a 0x31d43094021812a 0x20b401682bf0a72) (w 0x2fb43f988c909ca 0x1b7c20684130a3e 0x1884478872b0a5a 0x104c02c8029012a)))) (q (q (q (w 0x388413e80d480b3 0x8402c80ff012a 0x6e403340598826 0x83c4b3861d0fae) (w 0x1f2406a8097051e 0x34c131828704fe 0x1f1c3e687d901fa 0x104c010809500b2)) (q (w 0x16424b87ba80b3 0x2542010c0210826 0x23f42c24017802e 0x6dc15e807880b3) (w 0x4fc30f816d11fa 0x58c1f187d9108e 0x2360ad885f0442 0x23441680e51c3d))) (q (q (w 0x147c460408d81aa 0x3ae28f825a8163 0x6940d088c10f36 0x12da07fc7d90c06) (w 0x26c425b4159805a 0x39406f8159011a 0xf8413b80a8811b 0x82c47e80d513f2)) (q (w 0x1e206fc00f0016 0x237418780df126e 0xa642ab839f0856 0x229c057861d087a) (w 0xb442f88470a46 0x27dc47e80d481cb 0xdf42ba830f00e2 0x17ec223837311ba))))) (q (q (q (q (w 0x10ac1e384cf08ca 0x13342638405015e 0x10f414c8557155e 0x211c046800f0026) (w 0x3940fe802d10be 0x352038c427105a 0x1dcc4fb8a2100b2 0xe74322837d0aea)) (q (w 0x13346a184cf17ca 0x15040078013095e 0x155c21588d10bf6 0x101422388dd061e) (w 0x234057843d0532 0x166423802d10be 0xcfc19e820307ad 0x1912072c6e70ce6))) (q (q (w 0x1d2c3bd85850d8a 0x16429180df01ca 0x111c46888dd061e 0x2bc2a0842b0bf6) (w 0xa642ab885f080a 0x23446482b5005a 0x7f425b843d108e 0x15e2038c07119ee)) (q (w 0x3c009800b03fa 0x1c6038808d811a 0x3fc0d880b100b1 0x234009802d10be) (w 0x16625b81fd00e2 0x1bba038c02916ed 0xa4379408d8052 0x37e01486f48163)))) (q (q (q (w 0x1d8207fc0290cb5 0xa427741598052 0x5b60148dfc82b7 0x3a720b9c0291d21) (w 0xa422b41898052 0x6460148bc6831f 0x124a00ec0290039 0xa40ef419b8052)) (q (w 0x686014825c833f 0xda20d2c02904d1 0xa415041a78052 0x6d6184859a8053) (w 0x252034c0690af5 0xc9c04a41b785ae 0x74601682be8373 0x8aa0efc5bd0b15))) (q (q (w 0x148c54341e18b9a 0x321404d893883f7 0x217c1de88590b92 0x218a0ffc1fb005a) (w 0x4454786190562 0x8b41de80950992 0x7fc016852307de 0x13c157858683ff)) (q (w 0x5ac19a84f9128e 0x3c0048523033a 0x3e1de83ae8013 0x148c081c3bd0205) (w 0x1b1c4b98a2a8407 0x26c53a8a4511fa 0xef426484cf010a 0x3c41d780d50a46)))))) (q (q (q (q (q (w 0xdcc4fd806707ce 0x4410184db066a 0x240fd83ef045a 0x1324266843903fe) (w 0x260168523077a 0x2a3a053c37d014d 0x4426480090206 0x2172004c523077a)) (q (w 0x335a078c79906f2 0x148c004810380be 0x7ee04e8009877a 0xef429180a314f9) (w 0x2418c81fa8147 0x148c0538a8e8013 0x28e2e480a30022 0x28c1de85230991))) (q (q (w 0x250c3688c548147 0xdcc413878507ce 0x4426c837d0c42 0x11c051800f0136) (w 0x133426484590012 0xef408183bd0a46 0x8c450a40098a46 0x2372007c2a313f2)) (q (w 0x148c44e841317da 0x26e4d0851f118e 0x28e0f8814b16c5 0x5ac44584df0249) (w 0x35dc0e640a7805a 0x65447886df067e 0x2d3c09f82cb01ea 0x219414b82410472)))) (q (q (q (w 0x40e18480d5005a 0xa5c26f82190595 0x29e053858f0206 0x1f40e481e70091) (w 0x25401686228093 0x25430c83128207 0x1e464585008297 0x150c30c84310086)) (q (w 0x25428f86570296 0x3a840ab81f91b8a 0xec08189a1061e 0x40e28f83df1376) (w 0x52e41d857d0f51 0xa3c0a6841711f9 0x2fb408b8a7512ce 0x12467580bb0086))) (q (q (w 0x148400580f5004a 0x3a84081851f006e 0xb404a861d0032 0x195c6e28c8b01aa) (w 0x2172005c1f9059a 0x299c37e861d0086 0x29442f874d0d1e 0x1eac0ab80fd17da)) (q (w 0x219441a885310ae 0x2540818ea10016 0x148428f803b005a 0x13ec0fc82428017) (w 0x130a005c00b03f2 0x1441784037874e 0x272c3dd404985de 0xab40d881a91182))))) (q (q (q (q (w 0x14642f887f0442 0x20d2081ca8b10b9 0x6c4432414d8362 0x147c0b38a70839b) (w 0x26742818caa82cf 0x7c6481837a83cf 0x7a20d3c41f034d 0x1dd447886df18d6)) (q (w 0x33c20fdc1990d1e 0x27420ffc27704ea 0x5344204203876e 0x7360e688c6829b) (w 0xfca10ec31310c5 0x37a110c41707ea 0x72c22342298cd2 0x2fbc6c987b70eae))) (q (q (w 0xb4000422b9b26 0x2e843d983a5045f 0x8ac3db87b50f66 0x8ce0168ba08457) (w 0x8ae3d9822b044e 0x8ac29181d70f6d 0xb94023422b9b26 0x6dc7124235812a)) (q (w 0xff211bc09517b6 0x1e4404281d9177e 0xdcc5318a130316 0x32c30681eb0ab2) (w 0x9ac436863b0c6e 0x215404a823501aa 0x2aaa0c5c047005a 0x1040c541d9879e)))) (q (q (q (w 0xd411b84350956 0x93a020c0470a4a 0x106401482110122 0x47449786df1216) (w 0x228c3f6804101f2 0x215411a80d504d6 0x18a45f6848d005a 0x14940238035046e)) (q (w 0x8ac243847d1b26 0x11c0db81d88053 0x1d5a020c86d012a 0x4640ca40298052) (w 0x1b7c37088f10d0e 0xc6c5b2848d183a 0x2d3c09f81b70cf6 0x364c2928035002e))) (q (q (w 0xb442a886d012a 0x227c26a863d008e 0xa6014822b090e 0x364c014852303ad) (w 0x58c0b280148053 0x374a07cc017169e 0x87a014c1310052 0xc6c28a86e10d1e)) (q (w 0x149401a81250cf6 0xb442a886d026a 0x11c14b8b4f027e 0x364c28e8757012a) (w 0x8ac243889f08fa 0x47626f80f88233 0x254436851d0232 0x364c23e8487008e)))))))) (q (q (q (q (q (q (q (w 0x300208cc0290456 0x37c463866905ba 0x1b7c1e88c750a3a 0x11b447884f50752) (w 0x11f407e88ff02ae 0x120424488bd0fe2 0xb442c8841115e 0x364c11580291142)) (q (w 0x47c058418b8232 0x18dc0f48575089e 0x47e16e82d90c76 0x464450818b1491) (w 0xca46f585048317 0x22bc00088a0832b 0x654463802d05ce 0x364c014818b052e))) (q (q (w 0x4644508a490232 0x3540fa81d28317 0x23c40cc8e21010a 0x26c60081958dbe) (w 0xb442c811f0a3a 0x1fc40148d9308fa 0x12042448875117a 0x62c07e85231122)) (q (w 0x46442088a10456 0x75e08c8cf9104e 0x147452488750239 0xa40eb81191142) (w 0xa623e8d930316 0x2dc014802d009d 0xa608c80291142 0xb7460080ed09e1)))) (q (q (q (w 0x23463a86690e4e 0x23c41e886df01be 0x3f418e88ff171a 0x23c407980d481db) (w 0x307445286df00ee 0x2545f688a7130e 0x1f4418d84e110da 0x4fc0db802d10aa)) (q (w 0x22b403bc017169e 0x254436889f111a 0x150c28f85210076 0x16cc30e80290016) (w 0x44c47540f38262 0xc2419e892b0dbe 0x1a42b582e10416 0x2c2a0801910aa))) (q (q (w 0x227c025888d005a 0x147c02388ab012a 0xec07985110a42 0x10b418e41138052) (w 0x3cc0e3846d0086 0x147c45c85211136 0x8bc47141198052 0x147c24588b90076)) (q (w 0x3f408c894105ce 0x44e01481130916 0x46600581250031 0x11c04a886d005a) (w 0x28c5c680008317 0xbe4021846f08da 0xb428f818b0076 0x71e01480f3099e))))) (q (q (q (q (w 0x40be822111a1 0x1a4c05189df0e12 0x664237846d0d1e 0xec17c8bed0086) (w 0x724016851f0316 0x6423e81c70a7e 0x5f60798029005a 0x20ec429846d01d9)) (q (w 0x149c0be88930fd6 0x3f424084890a42 0x3cc089802d0316 0x23cc0cc40ed8052) (w 0x20fc42b82f9023e 0x22c443888bb111e 0x11f401680ed0fde 0x120424485210076))) (q (q (w 0x147c089818b01fa 0xc2076c02901e6 0x1884236817b0746 0x340428f818b0086) (w 0x62c07e80ed01ae 0xc601480f30a3e 0x26400c8c3b169d 0x147c016800b052e)) (q (w 0x2fb40e1816e81af 0x188468180011042 0xb9c0c585210076 0x47e68080ed81ae) (w 0x44c01880d70a3e 0xb14018c0f30052 0x11c40be87a68227 0x147c3da87b30c42)))) (q (q (q (w 0xa429080310f62 0x1ed408980ed0226 0x3cc014851f0062 0x3b601689408063) (w 0x20d423682f9182d 0x14840168245015a 0x67429f84cf026a 0xa428f811b08fa)) (q (w 0x4d405b80310352 0x35c05b40ad8062 0xc409a80f3015a 0x305c3d440ad8052) (w 0x11c401180d705f2 0x4d4079862108da 0xc40ce853f099e 0x1ec428f87b508fa))) (q (q (w 0xa60148521015a 0xc639a82d301a9 0x167a056c32b0ad5 0x1f4410380d781ea) (w 0xc0c04788ad015a 0x227c43680290a4a 0xeca079c543012a 0x3540bf85010672)) (q (w 0x43a089c7f7119a 0x7cc65e8dd10532 0x44e15a8c110226 0xd041c682050451) (w 0x1b7c63a81130242 0x13444bf86810d6e 0x1f744d084cf09a6 0x1a3c348869311e2)))))) (q (q (q (q (q (w 0x81c0ab83a50d66 0xdec46687f7005e 0xa430c83df1376 0x3f42a18525005a) (w 0x2b43ee411381e6 0xf7c0008207014e 0xd74173802d0c32 0x3f408983030132)) (q (w 0x3cc2a180290a4a 0x3ce16a8e4e815b 0x221c32b81231c9d 0xa3a089c5231136) (w 0x35428080971382 0x226c089865705aa 0x23bc45580fd0a46 0x44e05685230a86))) (q (q (w 0x1cac63a8669033d 0x259c47882650dbe 0xc3c07e80971c42 0x46c07980d48237) (w 0xa442581130136 0xb443187f7119a 0x22ac05685231136 0x259c7008ba681e7)) (q (w 0x14b426781548227 0x35471088f10e56 0x22ac291889b0b1e 0x6d40894121852e) (w 0x14b4482817302c2 0x23c420686df0e56 0x163c06a80971c42 0x3f407981210136)))) (q (q (q (w 0x23343fb88631136 0xb42a180291156 0xdca079c0ad0a46 0x7c413182bb0ae6) (w 0x104c057893710da 0x9c46e880d5012e 0xa5c291888d005a 0x6e42cd4113812a)) (q (w 0x26c0dd87d102c2 0xb8405680290226 0x254079802d10aa 0x26dc07986190a86) (w 0x7440de89b6815b 0x10a056c943015a 0x3ce056851f0a86 0x82c1848a291bad))) (q (q (w 0x51c034856b0a82 0x215417086170096 0x2234452802d0016 0x22ac04a886d113e) (w 0x148428f8135008e 0x2b4079861d0097 0x98c0fa87188227 0xc3c2a485e101aa)) (q (w 0x484092884a8243 0x238c46a88b90a22 0x147c418800b1062 0x218c290889b0076) (w 0x44c10e8621028e 0x3b405680f30096 0x186405680f30096 0xb1405680f30096))))) (q (q (q (q (w 0x3541358e688097 0x229c0658dd103d6 0x2c00b862b015b 0x254436803b008e) (w 0x10d412480ac81db 0xec005801701da 0x11c32b83ef0a4a 0x29ca056c86d012a)) (q (w 0x15440db81b9079e 0x148401a88a1040e 0xa425480ad111a 0x21b404a80470096) (w 0x2f9c76140f38c3a 0x2284291888d0096 0x6cc31d41138a3e 0x10d476185230ae2))) (q (q (w 0x148c446804b0226 0x3cc44f851f1142 0x15c42ce41138c3a 0x44c30e804b1d86) (w 0x148c28f888d1142 0x3ce30e80f3113e 0x7449781911c19 0x271c39a83170dce)) (q (w 0x35426b826b0a5a 0x10411a88a70fa2 0x227c292803517da 0x11c45187ed0052) (w 0x10601d88a10096 0x1042918c311a11 0x21b404a803b1142 0x12c30e80f301ee)))) (q (q (q (w 0x223400580768083 0x254023804b0a4a 0x1de44f88ad10da 0x12c01a80170595) (w 0x3de4368095008e 0x3dc03b82ff01f1 0x21b407980f50082 0x187437d8047012a)) (q (w 0x4943e840418096 0x22842928207006a 0x12c014889f0316 0x1de4368095008e) (w 0x12c22381770a9d 0x4740238095052e 0x254436804b00ee 0x11c04a80d7008e))) (q (q (w 0x26942d140778082 0x3ce02580d7888e 0xec41df804506e5 0x10ac25a84ab06b2) (w 0x184c06f4045806a 0x2374074841f0682 0xf542688c7517da 0x213447886b30dbe)) (q (w 0x23c3fc88cf013e 0xeb465b408f8096 0x63c06a8cbd1ba2 0x22c401a8bed116a) (w 0x20fc45988bb10e2 0x1160258045011e 0x1b7c5f68c1d1181 0x231c47f830f11e2))))))) (q (q (q (q (q (q (w 0x11443a88af1082 0x3f41bd852501e6 0x116025804100ee 0x23e0c984730145) (w 0x14c57b80c3021d 0x55c1f28c05061e 0x25fc33880011992 0x66447886df0d1e)) (q (w 0xc3c60e405381fa 0x14c438883f116a 0x3f40cc88f10dbe 0x20d437e885e80a7) (w 0x14c42b885d014a 0x6643478a67011e 0x10c5f6811705f2 0x11401d85210016))) (q (q (w 0x1dc07e80410096 0xe7c18f8c86808b 0x14b445740538a3a 0x14c0538a1d0002) (w 0x4fc55888f10e56 0x149401a8125169e 0xb9c02580770052 0x11404c835d052e)) (q (w 0x2641ae81190082 0x3ca022c041008a 0x168402e40538a3e 0x12d41da84bd056e) (w 0x2fb4025405d8856 0x1fcc464811a813f 0x43a051c413108e 0x28546e880e1102e)))) (q (q (q (w 0x2252061c657197a 0x224c41d8897031e 0x27c06180d50146 0x12c02e85230052) (w 0x35202ec0770082 0x3ec57780c38212 0x4c1ac88390976 0x1741ae800d0022)) (q (w 0x26c291804b0cae 0x23040ca8c1c80bb 0x2244420830f013e 0x1dc07e805d10ea) (w 0xdec04d851f0a46 0x11402080530a3e 0xe3c26f86dc80a7 0x2d3c0b184bf02ca))) (q (q (w 0x1040228053052e 0x14e1d28000808b 0x209c02980d71a05 0x1760258621104a) (w 0x3162070c03d0031 0x148c4108827013e 0x188402080e100ba 0x168a020c04500ee)) (q (w 0x8e41804045899e 0x195c48a8259085e 0x88c56c405d8436 0x1f429f849f0932) (w 0x14bc6c48c7080ef 0x2ebc05d80bf00ee 0x12c020819d009e 0x133c76e80608083))))) (q (q (q (q (w 0x11c19285a3065e 0x81c3e24061805a 0x66203ec0470c42 0x20640a186971552) (w 0x38c1d2881f0e6a 0x11c32b86211a06 0x1b403e40e3805a 0x184680802d01c6)) (q (w 0xb40238e410c3a 0x2924014804b0082 0x186020802d008e 0x33ea03ec1bf0081) (w 0x843e281430062 0x11c02580290cae 0x1040168821103e 0x10543c2806d0a46))) (q (q (w 0xb402386211042 0x3cc04d85230082 0x11c524806100fa 0x2ca2010c041005a) (w 0xf441087c50866 0x34043108d0302f6 0x148401d8043008e 0x147c03e8041005a)) (q (w 0xb402380b70042 0xa60e580218082 0x1f02018c04b01ae 0x1edc3d9803100a6) (w 0xc601087b5044e 0x1ec43db809f1b3d 0x8cc01080310a46 0x1e9a018c0210f66)))) (q (q (q (w 0x1ebc31080010242 0xec3e087b50f66 0x10c3dc85210f62 0x1eac01480310a3e) (w 0x1dcc5d440418042 0x2fcc3198a210bf6 0x31c43dd85410aea 0x2fb4267852f0066)) (q (w 0x1040ce80bb00ee 0x1ed43d780430f72 0x14843d8803b0f82 0x147c01080290032) (w 0x1ecc119804b0062 0x7d412140218042 0x22ba014c021004e 0xa42d94031920e))) (q (q (w 0x10602c87508053 0x3b400bc017126d 0x21b442a888d0a86 0x2c290803b012a) (w 0x150a025c61d0052 0xa429086570492 0x5a025c04b086a 0x1bec056809510da)) (q (w 0xec28f85430c3a 0x12c08b80290016 0x5e09885b30052 0x148432b800b1521) (w 0x8475386a88053 0x5e0df80168097 0x209c40c8c610f89 0x14e04a86211a02)))))) (q (q (q (q (q (w 0x285414c823103c1 0x14c0fa8a031ba2 0x8401380170cae 0x18613c817880b3) (w 0x303a02cc0590a49 0x1acc26782151d0a 0x9c30c89b707be 0x1b64dd80950042)) (q (w 0x374465e813b03a5 0x7d4501806d006a 0x16401080270cae 0x250404a40358a4a) (w 0x252036c03500b3 0x11441940779962 0x5c31083a50d66 0x1dc04a8a491a02))) (q (q (w 0x2da01ac03500da 0x25401381d303ea 0xd40108cf104f6 0x674026804a806b) (w 0x82025c021004e 0xb4029404d9d4e 0x9c01a804d0096 0x13a404a40358042)) (q (w 0x13600b858e8097 0x8401380351286 0x2840ed8a4280a7 0x111c11280dc80db) (w 0x298203bc0170a3a 0x37740b480d900da 0x10ec5a78e190602 0xd7402e85550c6a)))) (q (q (q (w 0x149410d82fb0cae 0x14c0108027002e 0x15741ee405d806a 0xfc129406d802e) (w 0x9c10d806d022a 0x28fa01fc0350042 0x174255803f04f6 0x195c292821b05f6)) (q (w 0x8401a802705ca 0x44c4403f80a6 0x149418382fb1306 0x1dc1e7804705ce) (w 0x38bc6f2821b05ca 0xfc0108027064e 0x292201fc053006a 0xd40108027009a))) (q (q (w 0x9a01fc03f1142 0xd401f80211be2 0x280c13b8718806b 0x16401fc65703ea) (w 0xd4010812d004e 0x8413e8026809b 0x176310809480a7 0x13450a80530095)) (q (w 0x4b4291802704ee 0x2922026c0350042 0x4b40268277142a 0x25401a8021004e) (w 0x212c55c879e809b 0x9c32b806080db 0x9c01f8d630042 0x250401a85230042))))) (q (q (q (q (w 0x18c2654061812a 0xa6400a844112ee 0x3c1468a0317ca 0x3a840fa850f01f6) (w 0x8401380170cae 0xd2007c0350a46 0x13a2031c061027a 0x18c02980350a46)) (q (w 0x184026800f012a 0x254030800f1492 0x6bc410400f809a 0x5c106404d820e) (w 0x14c085859e80a7 0x5c14b83e91a42 0x14e01a8021004e 0x3172030c00f1286))) (q (q (w 0x3c02980470c42 0x9c310834a80c7 0x18c02980470042 0x148c1258061001e) (w 0x3c0298047006a 0x3c02980471492 0x26ec0ab806c801f 0x3c28f861907be)) (q (w 0x1854202828b012a 0x61c0c680ef1a5a 0x15c02f8da50472 0x74c04281dd0152) (w 0x71429086571342 0xec28f80210032 0x7d4007800b002e 0x16401f8247014a)))) (q (q (q (w 0x26ec2a488d4804f 0x148430c860f07be 0x3c28f8043012a 0x9c06a82b5002e) (w 0x382013c0951282 0xd7403540358c42 0x14fc01985070a16 0x71401d80270946)) (q (w 0x3c01080170032 0x3c4f88020804f 0xd40234027804e 0x2641ae812480a7) (w 0x5c007851f0016 0x6401380530017 0x250a02bc017001e 0x3c28f8017023e))) (q (q (w 0x9e02b802d004e 0x2940d6803f0c5d 0x54201fc027048e 0xa401f8eaf0756) (w 0xa600780170042 0xfe00b8053001d 0x5fc23c856d0da5 0x55c18783a303c6)) (q (w 0xf7c4dd89a111aa 0x9c09a80170c32 0x25c007803b0a3e 0x10c03282b501aa) (w 0xa400b800f0a3e 0x3c290860f007e 0x14fc1d580328053 0xa42518eaf02a2))))))))) (q (q (q (q (q (q (q (q (w 0xec00b8021007e 0x86013819d001e 0x64010800b0069 0x5c0078027026a) (w 0x2e01381350172 0x2c5b3400f9b6a 0x25fc12f83e4802f 0x6616d88ff0d1e)) (q (w 0x2c52010c1070129 0x72414940278016 0xce0058b6c8053 0x36b201ac017015d) (w 0x16c476403b8016 0x20c4d0403f806a 0x14e4dd803f0032 0x1b1c3dc80e70fad))) (q (q (w 0x301472582e1061a 0x25c4978e6111aa 0x14c06a854904d6 0x10c01a88f10dbe) (w 0x26ec15a8543007e 0x17f45b788fe807f 0x35201fc9bb007e 0xfc307405387ee)) (q (w 0x100201fc94307be 0x44410580578b2e 0x3074497830b0766 0x23c450c86b70dbe) (w 0x16613582b50d26 0x10943cf80a11915 0x24ba02fc5c903ea 0x354280826b0766)))) (q (q (q (w 0x1b7c60e830b00be 0xad434988f10d6e 0x17e44387f7119a 0x40404880ff034d) (w 0x32f404a80d50d66 0xbc49e80f50036 0x23343fb88c500be 0x5c01f80af1376)) (q (w 0x1e7a00dc05b004e 0x1f740148df900a6 0xa6187830d11c6 0xbcc07a8cbd0a01) (w 0x1b7c478891311fe 0x221c46a8029183a 0x2bc4dd805b02ae 0x150c00b801b0086))) (q (q (w 0x174a00dc3df007e 0x250a014c54b0a9a 0x87200dc0650036 0x26dc31788871396) (w 0x6c40b581350c32 0x6c2a1800b035a 0x6e00d81350c46 0x19a4017c19b033d)) (q (w 0x196201fc40705b2 0x2c62240538016 0x18627c827280bf 0x5fa031c21301a9) (w 0x514186829f1302 0x2c40fd406b9096 0x1b6238847f0a52 0x6a03bc01711dd))))) (q (q (q (q (w 0x16e02d80770f86 0x339a03bc03b01a9 0x14da03ec859002e 0xe2c21840838016) (w 0x1404035828f0fba 0x2bc30c809704d6 0xec06a80950c1e 0x5c00d805b004e)) (q (w 0x1cf419b406580ca 0x612035c19d0346 0x16c00d806b0e7a 0x5aa035c065033a) (w 0x16c032806b00c2 0x65a00dc0330036 0x2c028405b8342 0x1aec0a9801c80a3))) (q (q (w 0x645c88c1c803b 0x22bc46388c1061e 0x18642088751122 0xe8404a80450d65) (w 0x16445f40459a72 0x22bc46085fd0a92 0x21043f888bd1122 0xec06a8045056a)) (q (w 0x11622382170c4a 0x114025805d104d 0x35414180b4808b 0x1b8200cc8dd0032) (w 0x22741878c1d0302 0xe8400c841310d2 0x27402280611a72 0x2b6a00cc01b002e)))) (q (q (q (w 0x23fc1f882bd0e3a 0x104c46e806f127a 0x8447f404b82ae 0x12c44e815700de) (w 0x1146018d390742 0x6400d8017013a 0x231c06688268043 0x8442088af0062)) (q (w 0x5c04e80450032 0xa1468a40198036 0xe8441d801b01a6 0xc602d87d88043) (w 0x133c281804599ee 0x112025c8c90fe6 0x23243f984cf17ca 0x33dc09c8030808b))) (q (q (w 0x1d2018c8c90fe6 0x5d45e883730872 0xf0415b801503f2 0x10ac2ab8aef076a) (w 0x104c02540598b86 0xec06a8097172a 0x112025c01b088e 0x57c10140458826)) (q (w 0xe4055805b8016 0x1eec0e080c1017a 0x1fc206806d0146 0x29143cd826304ca) (w 0x23f4018830f1b0a 0x25c3f988c911ba 0xdcc20983cd01aa 0x35404b80450ac2)))))) (q (q (q (q (q (w 0x12c02c80950076 0x8404e801b17da 0x259a018c00b0032 0x369413189c708e2) (w 0x104c46e8041061e 0xe40428c8a8073 0x7d42e58095099e 0xe40948ac08073)) (q (w 0xdb449489f70702 0x14b201cc00b0aea 0x39439a840700da 0x23f41878a4504ca) (w 0x25c3f988c911ba 0x26041eb40458826 0x1b7c01b833d00e2 0x79407289750e96))) (q (q (w 0x5cc522873904ca 0x237447e8189061e 0x25c3f988c911a2 0x104c0058045099e) (w 0xc41c3803901aa 0x6c02c8bed0096 0x8404e8095056a 0x12d406140318032)) (q (w 0xd6425d81e70426 0x341ab80110026 0x332a006c00b06ba 0x1504069897504c6) (w 0x2f7c005830f03be 0x35447c820f099e 0x22540b88db5113a 0x271a008c00b00b2)))) (q (q (q (w 0x168c26785030266 0xec23e80d504d6 0x12422540138a3a 0x1ce437f82a903ca) (w 0x138c0b9808d02b2 0xb3c321841f09ce 0x1b844898a210eea 0xc3c26e8c1d0dbe)) (q (w 0x4444b8013113a 0x16401888951126 0x1894010809d001a 0x3600c84a90036) (w 0x399c10781ed1489 0x3c46380d5061e 0x21d402c88bf02e2 0xc242ba8b98801f))) (q (q (w 0x9ac1078a450a26 0x111c01d80d51cce 0x4643a8059117e 0x5640ad82a914a9) (w 0x190c229840f0812 0x1b84489877514f2 0x31041878c1d0dbe 0x3c4608011118e)) (q (w 0x12a43128059117e 0x224445e88751082 0x6400d800d013a 0x5c3108c56801b) (w 0x460068095001f 0x206441585491259 0x35b2009c8251042 0x17400940198016))))) (q (q (q (q (w 0x2c016809d0086 0x82c02b86428027 0x13425880790bf6 0x51459183150856) (w 0xa7c347877512fe 0x8640c87c51b62 0x390c720826d0f4d 0x15142518785105a)) (q (w 0x20cc28e82671c76 0x254310801f0042 0xb46ed816701aa 0x319c04e80130166) (w 0x4e005802d0112 0x4a00fc44f1669 0x2a3a009c00b16da 0x2c00c8abb093e))) (q (q (w 0x860d580228033 0x14f2009c02d0026 0x2c26440318016 0xe60058ea4806f) (w 0x274201dc00b0dd1 0x2c2ee40458016 0x12e00580c68093 0x8b2026c00b0f49)) (q (w 0x2c0c140578016 0x2e0058a6880bb 0x352030c4a30061 0xb4043406583fe) (w 0x6600c8c4c80d7 0x5aa036c01319d1 0x72401d404b8096 0x127421c846a80df)))) (q (q (q (w 0x172402e844f09fa 0xdb41f58bea80bb 0x66449d844880e3 0x1e614f87a280eb) (w 0x4aa03fc0130205 0x143c1ff408d8556 0x1b2048c4470282 0x4440d406d8066)) (q (w 0x4601980890026 0x4c008800d00d9 0x4dc41d400d8066 0x4cc65a40118066) (w 0x4c41d8ae90022 0x4c68e406d8066 0x105c06440998066 0x27e009801a8137))) (q (q (w 0x1f141868c8d053d 0x206c40c803d1b62 0x28601980890026 0x20fc42280cf0091) (w 0x22ca024c033122e 0x1b7c10788f10bfa 0x28e1358e61196a 0x1f22021c0590085)) (q (w 0x20d43d5807f0eda 0x25c03c40598026 0x23c4405814b1c42 0x16602c8e610dbe) (w 0xcc009851d00ce 0x28404e8043012a 0x1e6006809f00ee 0x4c184805500cd))))))) (q (q (q (q (q (q (w 0x127c547805900ff 0xcc03780eb00f2 0x1dc0508043012a 0x16604e800d013e) (w 0x13e4547850f03a9 0x27c00980310106 0xcc2018c059001a 0x443d8878f01fa)) (q (w 0x20e67280118066 0x1dc2052ce2116d5 0x3074602830900aa 0x20c05288f10dbe) (w 0x128c54780a58022 0x23a404c8031093e 0x10c04a801300b2 0x27c03b80a1013a))) (q (q (w 0x73c0304031801a 0x215c176885c80b3 0x22400988351a1e 0x265403f40998066) (w 0x28a03fc01300ce 0x1b7c478814b1c66 0x127c036807f1cc2 0xcc037805900f2)) (q (w 0xc404c826b012a 0x3404f80a10086 0x3c202cc077013a 0x19c024809b019e) (w 0x264135801300da 0xcc28e814900b2 0x28404e80430112 0xc403b800d013e)))) (q (q (q (w 0x143c0e286948093 0x20c668807480cf 0x1b60198ceb04d6 0x14740a4804900ce) (w 0xc404c80950112 0x3404f80a10086 0xcc03b8059013a 0x1b44ca808e8093)) (q (w 0x127c2518011014a 0x9ac02c8ceb0092 0x25402180310132 0xcc03b80a1013a) (w 0x33da008c09f001a 0x361455b879b00de 0x147447e88dd061e 0x27c006809d0086))) (q (q (w 0x4c42f8089105a 0x1dc1418897108e 0xc42018c0330022 0x994037800307c6) (w 0xa3c498883d18ea 0x23444bf86b70dbe 0x1a3c34988f111fa 0x187407e857d0086)) (q (w 0x3425180950f76 0x2324044882d013e 0x225c423801310be 0xcc00880770506) (w 0x360f780038062 0x203c14d830f1115 0x254013887b0c3a 0x20e443f8063001a))))) (q (q (q (q (w 0xd6c1ab881f10a2 0x224009800306ba 0x2eba006c1310007 0xa42008c03b00c2) (w 0x6740098cf10076 0x285a018c003013e 0x224001802300ca 0x49c6128be48077)) (q (w 0xc3c54e81f70b52 0xbd4188813f0612 0x10ec6bf874b0ce6 0x1c6c04881cd0a82) (w 0x5345c7820f009e 0xee2021c28b0026 0x23d437e8a210ea6 0xdcc2b1805b0ad2))) (q (q (w 0x10c287801f070a 0xb24085801500e6 0xcc553814d059a 0x2e3c2cc8ea10076) (w 0x3404881cd004e 0x13c01880510e36 0x4c04f80890046 0x17ec5d4401f8006)) (q (w 0x15d425284cf0c72 0xa040af800b006e 0x150447a839d0aae 0x1dd457c86fd0b06) (w 0x7ac52b86b514ce 0x2e3c1078599003e 0x2a9c0a68ea1004e 0x2440e6803b0066)))) (q (q (q (w 0x13c028871b001a 0x4c04f80890046 0x67400980110006 0x6a005c003013e) (w 0x4c06280bf00c2 0x5c0058003033a 0x2e203802e8007 0xa006c2e70005)) (q (w 0x584001401182ca 0x6e18080028027 0xa00fc2970005 0x11540014023864e) (w 0xc62338002805f 0xa01bc4c10005 0x13ec001403b89da 0x1265a780028087))) (q (q (w 0xa028c57b0005 0x13400140598b36 0x60068000809b 0xa006c0570005) (w 0x1c00140578196 0x16e2cf8002800f 0xa030c2190005 0xac00140638412)) (q (w 0x19606880028057 0xa033c23f0005 0x137c001406d864a 0x1a6034800280e7) (w 0x238a001c0a70005 0x235203ac8d51666 0x1d603a889b047a 0x1f14419831b067d)))))) (q (q (q (q (q (w 0x2ea03cc81b007a 0x3402037cbaf00de 0x1fe0238d030002 0x7f472a861d19e5) (w 0x276c046899a8107 0xb437d408d84d6 0x3a4c321408f8b66 0x80400287410bfe)) (q (w 0x2c4420784091cca 0x1fb4002c599011a 0x1dec01488a5115a 0x9ac30e864d0eba) (w 0x189415a8097011e 0x16cc013808300ca 0x24a014ce5500ee 0x2362d98029005a))) (q (q (w 0x2334032800511c5 0x1d743bd88d50fee 0xad404b864d0c2e 0x16cc046814f04d6) (w 0xa4041802700ee 0x6a002c01703fa 0x259c14783090416 0x22a003c0f5000e)) (q (w 0x1cac0058265007e 0xcc002400b8dbe 0x17c02240058262 0x195200dc5c90026) (w 0x3d402d402989d6 0x1400680771c26 0x3e0078046807f 0x15441683091cc1)))) (q (q (q (w 0x14743ed85090bd6 0x36a022c00500ee 0x1146818079025e 0x6643e288f10dbe) (w 0x250c3108db1007a 0x1dc0238e41134e 0x10a007c021001e 0x1dc135825103d6)) (q (w 0xe5c0294043800a 0x1f40218035003e 0xfc04b86930d6e 0x14007800d00ee) (w 0x1c02d4045809e 0x1eec46088c90016 0x10c0a980450006 0x1a4c35b88f100fa))) (q (q (w 0x140068097007e 0x5c03b800f009e 0x1adc03e8043006a 0x1dc01f80970d26) (w 0x14007804f001a 0x1a4c35b8042800f 0x3403b803f012e 0x43c02d400b800a)) (q (w 0x3ac416f803a807f 0x7e40188067004a 0x34542803f0056 0x5c002800f00c6) (w 0x1400f8048804b 0x4403980408057 0x1940018001116a 0x2c00b8005114e))))) (q (q (q (q (w 0x94015800700de 0x2c01a4001801e 0x4d430c821c8007 0x9400780010006) (w 0x1e03680018066 0x2092007c06b0001 0xf43e280810032 0x20ac4168413104e)) (q (w 0x3c6d888211066 0x9c003802d0b7a 0x2cc000805300ee 0xb401080330002) (w 0x13fc2d140018002 0x4002851d17f6 0x3e0388bfa800f 0x4002808500b9))) (q (q (w 0xdc3a58b528033 0x6c01c801d073a 0x300c3c280090032 0x166401487c5084a) (w 0x20b4003826b1066 0x1403b882b1052 0x21c413881b002e 0xcc4104007804e)) (q (w 0x1602004c82d0826 0x40028447001e 0x242de857100fe 0x250c0038087104e) (w 0x82c0088050800f 0x4340f58931002a 0x4165805701ea 0x3403b8097003e)))) (q (q (q (w 0xc03d4009800a 0xfbc02680090007 0x14a004c005001a 0x15c085852b0ab6) (w 0x2400f80010596 0xc0138007000a 0x1e0108003800e 0xb2c750802300c1)) (q (w 0x7c001816b0002 0x1472001c005000e 0x250c00080050946 0x114c06f40078006) (w 0x5b43218423083a 0x20b408285991642 0x2fb43bd83d906f2 0x1f1441981a50636))) (q (q (w 0x20a401e882b0f0a 0x11c4d386210fc6 0x1c013807701d6 0x1c03f80030002) (w 0x4002804b1286 0x57402940078006 0x2600084a300ae 0x2403d800b015d)) (q (w 0x162005c0070006 0x93a007c0130046 0x186413580750e8a 0x82c007807b015e) (w 0x4d40b5829300d2 0xfbc00b800b033a 0x25c01380030012 0x14003800d00ee)))))))) (q (w 0x358c000890f0007 0x44f88033002e 0xe1ae80018006 0xba003c35b0001) (w 0x4044881f000a 0x70006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h40 h59 h79 h86 h90 h92 h95 h107 h115 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4020,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z974 18),(R Z2008 u104 104),Z2977⟩,⟨⟨(R u86 Z289 86),Z4097,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u86 Z1222 86),Z2227,Z3434⟩,⟨(R u15 Z525 15),(R (R Z1495 u95 95) u125 125),Z2364,Z3668⟩,⟨Z713,(R u115 Z1782 115),(R (R Z2722 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u86 Z1057 86),(R u40 Z2029 40),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z336,(R Z4115 u107 107),Z336,Z336⟩,(R (R Z1286 u81 81) u90 90),Z2267,Z3495⟩,⟨Z590,(R u86 Z1528 86),(R u127 Z2416 127),Z3738⟩,⟨(R u15 Z779 15),Z1860,(R Z2778 u22 22),Z3917⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4056,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 (R u82 Z1120 82) 86),(R Z2114 u107 107),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z405 u104 104),Z4137,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u59 Z1357 59),Z2317,Z3561⟩,⟨(R u15 Z619 15),(R (R Z1631 u31 31) u64 64),Z2488,Z3800⟩,⟨Z814,Z1898,(R u127 Z2841 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1181 u95 95),(R u98 Z2157 98),Z3321⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1413,Z2339,Z3615⟩,⟨Z654,(R u34 Z1715 34),(R (R u115 Z2642 115) u123 123),Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u59 Z2914 59),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4024,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),(R u40 Z2014 40),Z2994⟩,⟨⟨(R u15 Z305 15),Z4101,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1233 u84 84),Z2232,Z3456⟩,⟨Z536,Z1500,Z2369,Z3684⟩,⟨Z719,(R u40 (R u34 Z1810 34) 40),Z2736,Z3903⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,Z2064,(R u59 Z3074 59)⟩,⟨⟨(R Z348 u79 79),(R Z4121 u107 107),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u18 Z1297 18),Z2276,Z3505⟩,⟨Z596,(R u86 Z1535 86),(R u40 Z2446 40),Z3756⟩,⟨(R u15 Z783 15),Z1874,(R u86 Z2783 86),Z3924⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4062,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1132,(R u34 Z2122 34),Z3220⟩,⟨⟨(R u1 Z414 1),Z4145,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2326 u125 125),Z3581⟩,⟨Z624,(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨Z818,Z1903,(R u127 (R u115 Z2849 115) 127),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4080,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1190,(R u98 Z2163 98),Z3328⟩,⟨(R u65 Z452 65),Z1452,Z2344,Z3620⟩,⟨(R Z666 u79 79),(R u98 Z1731 98),Z2647,Z3856⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1949 98),(R u59 Z2927 59),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4030,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1039,(R u40 Z2018 40),(R (R Z3015 u90 90) u114 114)⟩,⟨⟨(R u15 Z314 15),Z4105,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1248,Z2240,Z3463⟩,⟨(R (R Z561 u79 79) u107 107),Z1506,Z2375,Z3697⟩,⟨Z723,(R u98 Z1828 98),(R Z2750 u125 125),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u86 (R u82 Z1103 82) 86),Z2076,Z3111⟩,⟨⟨(R u40 Z369 40),Z4125,(R u40 Z369 40),(R u40 Z369 40)⟩,(R u18 Z1305 18),(R (R Z2300 u47 47) u61 61),Z3525⟩,⟨Z606,Z1542,Z2465,Z3762⟩,⟨(R u15 Z787 15),Z1881,Z2793,Z3928⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4066,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4158,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1395,Z2330,Z3591⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1666 1) 34),(R u115 Z2621 115),Z3823⟩,⟨Z822,(R u34 Z1910 34),(R u40 Z2875 40),(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4084,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,Z1200,(R u59 Z2180 59),Z3337⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1470 u31 31) u61 61),Z2355,Z3637⟩,⟨Z681,(R u98 Z1739 98),(R u115 Z2678 115),Z3868⟩,⟨(R Z941 u51 51),(R u40 Z1962 40),Z2958,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4034,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1048 u22 22),(R u40 Z2025 40),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z329,Z4111,Z329,Z329⟩,Z1277,Z2261,Z3488⟩,⟨Z569,Z1513,Z2379,Z3726⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1841 98),Z2755,Z3913⟩⟩,⟨⟨⟨Z172,Z4052,Z172,Z172⟩,(R u86 (R u82 Z1113 82) 86),Z2096,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨(R Z401 u104 104),Z4131,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1349,Z2307,Z3542⟩,⟨(R Z615 u92 92),Z1617,(R Z2484 u128 128),Z3773⟩,⟨Z792,Z1888,(R Z2800 u114 114),Z3935⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4070,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1177 u95 95),(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1406,Z2335,Z3602⟩,⟨Z650,(R u98 (R u65 Z1692 65) 98),(R u115 Z2630 115),Z3830⟩,⟨(R Z826 u79 79),(R u40 (R u34 Z1918 34) 40),(R (R Z2909 u104 104) u128 128),Z3957⟩⟩,⟨⟨⟨Z282,Z4093,Z282,Z282⟩,(R u86 Z1212 86),(R u59 Z2190 59),Z3372⟩,⟨(R u15 Z517 15),Z1479,Z2359,Z3649⟩,⟨Z701,Z1764,(R (R Z2699 u84 84) u114 114),Z3878⟩,⟨(R u115 Z963 115),Z2002,(R (R Z2964 u123 123) u125 125),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),(R Z2009 u104 104),Z2978⟩,⟨⟨(R u86 Z293 86),Z4098,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u86 Z1223 86),Z2228,Z3439⟩,⟨(R u15 Z529 15),(R (R Z1496 u95 95) u125 125),Z2365,Z3670⟩,⟨Z715,(R u115 Z1791 115),(R (R Z2724 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4039 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u86 Z1058 86),(R u40 Z2030 40),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z342,(R Z4116 u107 107),Z342,Z342⟩,(R u18 Z1290 18),Z2268,Z3496⟩,⟨Z592,Z1529,(R u127 Z2422 127),Z3739⟩,⟨(R u15 Z780 15),Z1866,(R Z2779 u22 22),Z3918⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4057,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,(R u86 (R u82 Z1121 82) 86),(R Z2116 u107 107),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R u59 Z1361 59),Z2320,Z3572⟩,⟨(R u15 Z620 15),(R (R Z1653 u92 92) u95 95),(R Z2512 u51 51),Z3801⟩,⟨Z815,Z1899,(R u127 (R u115 Z2843 115) 127),Z3943⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,(R u98 Z2158 98),Z3323⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1416,Z2341,Z3617⟩,⟨Z663,(R u34 Z1716 34),(R (R u115 Z2644 115) u123 123),Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u59 Z2916 59),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u40 Z2015 40),Z2997⟩,⟨⟨(R u15 Z308 15),Z4102,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1235,Z2233,Z3458⟩,⟨Z541,Z1501,Z2370,Z3686⟩,⟨Z720,(R u40 (R u34 Z1811 34) 40),Z2745,Z3904⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,Z2065,(R u59 Z3075 59)⟩,⟨⟨(R Z352 u79 79),(R Z4122 u107 107),(R Z352 u79 79),(R Z352 u79 79)⟩,(R u18 Z1299 18),Z2294,Z3517⟩,⟨Z598,Z1536,(R u40 Z2450 40),Z3758⟩,⟨(R u15 Z784 15),Z1875,Z2787,Z3925⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1150 u31 31),(R u34 Z2125 34),Z3222⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2327 u125 125),Z3582⟩,⟨Z626,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨Z819,Z1904,(R u127 (R u115 Z2850 115) 127),Z3947⟩⟩,⟨⟨⟨Z244,(R Z4081 u107 107),Z244,Z244⟩,Z1191,Z2166,Z3331⟩,⟨Z472,Z1453,Z2345,Z3632⟩,⟨(R Z670 u79 79),(R u98 Z1732 98),Z2664,Z3857⟩,⟨Z917,(R u98 Z1950 98),(R u59 Z2928 59),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,(R u40 Z2019 40),(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R u15 Z317 15),Z4106,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1259,Z2241,Z3464⟩,⟨(R (R Z563 u79 79) u107 107),Z1507,Z2376,Z3716⟩,⟨(R u15 Z735 15),(R u98 Z1829 98),(R Z2751 u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u86 (R u82 Z1107 82) 86),Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z374,Z4128,Z374,Z374⟩,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3536⟩,⟨(R Z612 u92 92),(R u86 Z1546 86),Z2468,Z3763⟩,⟨Z788,Z1882,(R u86 Z2794 86),(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4067,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4159,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1399,Z2331,Z3594⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1668 1) 34),(R u115 Z2623 115),Z3826⟩,⟨Z823,(R u34 Z1911 34),(R (R Z2881 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨Z275,Z4085,Z275,Z275⟩,Z1202,(R u59 Z2184 59),Z3339⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1471 u31 31) u61 61),Z2356,Z3639⟩,⟨Z692,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u115 Z2679 115),Z3873⟩,⟨Z960,(R (R Z1984 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4035,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u86 Z1051 86),(R u40 Z2026 40),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z330,Z4112,Z330,Z330⟩,Z1280,Z2262,Z3489⟩,⟨Z572,Z1516,Z2380,Z3730⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1850 u104 104),Z2756,Z3914⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,(R u86 (R u82 Z1114 82) 86),Z2100,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z402 u104 104),Z4132,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u59 Z1350 59),Z2311,Z3543⟩,⟨(R Z616 u92 92),(R (R Z1628 u31 31) u64 64),(R (R Z2485 u104 104) u128 128),Z3774⟩,⟨Z793,Z1892,(R u127 Z2834 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4071,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1178,(R u98 Z2151 98),Z3317⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1407,Z2336,Z3603⟩,⟨Z651,(R u98 (R u65 Z1694 65) 98),(R u115 Z2633 115),Z3831⟩,⟨(R Z827 u79 79),(R u34 Z1922 34),(R (R Z2910 u104 104) u128 128),Z3958⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4094,(R u86 Z283 86),(R u86 Z283 86)⟩,Z1216,(R Z2192 u47 47),Z3375⟩,⟨(R u15 Z518 15),Z1481,Z2361,Z3651⟩,⟨Z702,(R Z1769 u51 51),Z2700,Z3879⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2005 u104 104),Z2965,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4022,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z982 18),Z2010,Z2989⟩,⟨⟨Z300,Z4099,Z300,Z300⟩,(R u86 Z1224 86),Z2229,Z3451⟩,⟨(R u15 Z530 15),(R (R Z1497 u95 95) u125 125),Z2367,Z3680⟩,⟨Z716,(R Z1794 u107 107),(R (R Z2726 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u86 Z1059 86),(R u40 Z2031 40),Z3071⟩,⟨⟨Z345,(R Z4119 u107 107),Z345,Z345⟩,(R u18 Z1293 18),Z2269,Z3498⟩,⟨Z593,Z1530,(R (R Z2430 u79 79) u107 107),Z3741⟩,⟨(R u15 Z781 15),Z1867,Z2781,Z3922⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,(R u86 Z1126 86),Z2117,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1362 u31 31),(R Z2323 u125 125),Z3575⟩,⟨(R u15 Z621 15),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u115 Z2525 115),Z3803⟩,⟨Z816,Z1900,(R u127 Z2846 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4078,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1187,(R u98 Z2160 98),Z3325⟩,⟨(R u65 Z449 65),Z1418,Z2342,Z3618⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R (R u115 Z2645 115) u123 123),Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2921,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u40 Z2016 40),Z3003⟩,⟨⟨(R u15 Z309 15),(R Z4103 u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1236,Z2235,Z3460⟩,⟨Z546,Z1503,Z2371,Z3688⟩,⟨Z721,(R u40 (R u34 Z1812 34) 40),(R Z2747 u125 125),Z3905⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,Z2068,(R u59 Z3080 59)⟩,⟨⟨Z353,(R Z4123 u107 107),Z353,Z353⟩,(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨Z600,(R u86 Z1540 86),(R (R Z2458 u47 47) u64 64),Z3759⟩,⟨(R u15 Z785 15),Z1877,(R u86 Z2788 86),Z3926⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2126 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4149,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2328 u125 125),Z3586⟩,⟨Z628,Z1659,(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨Z820,Z1905,(R u127 Z2852 127),Z3948⟩⟩,⟨⟨⟨Z247,(R Z4082 u107 107),Z247,Z247⟩,Z1192,(R u59 Z2173 59),Z3333⟩,⟨Z486,Z1455,Z2348,Z3633⟩,⟨Z671,(R u98 Z1735 98),Z2665,Z3861⟩,⟨Z922,(R Z1955 u104 104),Z2947,(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4032,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R Z1044 u22 22),(R u40 Z2020 40),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨(R u15 Z318 15),Z4109,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1273,Z2242,Z3465⟩,⟨(R (R Z564 u79 79) u107 107),Z1510,Z2377,Z3719⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1839 98),(R Z2752 u125 125),Z3909⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,(R u86 (R u82 Z1108 82) 86),Z2083,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z396,Z4129,Z396,Z396⟩,Z1341,Z2303,Z3538⟩,⟨Z613,(R Z1549 u90 90),Z2474,Z3764⟩,⟨Z789,Z1886,(R u86 Z2795 86),Z3930⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4068 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R u34 Z2137 34),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1400,Z2332,Z3595⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1669 1) 34),(R u115 Z2624 115),Z3827⟩,⟨(R Z824 u79 79),(R u40 (R u34 Z1916 34) 40),(R (R Z2906 u104 104) u128 128),Z3952⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4086,(R u86 Z276 86),(R u86 Z276 86)⟩,(R u86 Z1210 86),Z2185,Z3341⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),Z2357,Z3641⟩,⟨Z694,Z1746,(R u115 Z2681 115),Z3874⟩,⟨(R u115 Z961 115),Z1995,(R (R Z2960 u123 123) u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u86 Z1052 86),(R u40 Z2027 40),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z332,Z4113,Z332,Z332⟩,(R (R Z1282 u81 81) u90 90),Z2265,Z3491⟩,⟨Z575,(R Z1525 u22 22),Z2381,Z3733⟩,⟨Z777,Z1852,Z2767,Z3915⟩⟩,⟨⟨⟨Z185,(R Z4054 u107 107),Z185,Z185⟩,(R u86 (R u82 Z1115 82) 86),Z2109,Z3177⟩,⟨⟨(R Z403 u104 104),Z4133,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u59 Z1351 59),Z2313,Z3553⟩,⟨(R Z617 u92 92),(R (R Z1629 u31 31) u64 64),(R (R Z2486 u104 104) u128 128),Z3793⟩,⟨Z796,Z1893,(R u127 (R u115 Z2837 115) 127),Z3937⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1179 u95 95),(R u98 Z2152 98),Z3318⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1411,Z2337,Z3613⟩,⟨Z652,(R u98 (R u65 Z1695 65) 98),(R u115 Z2636 115),Z3832⟩,⟨(R Z828 u79 79),(R u34 Z1923 34),(R (R Z2911 u104 104) u128 128),Z3959⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4095,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1217,Z2223,Z3397⟩,⟨(R u15 Z519 15),Z1490,Z2362,Z3661⟩,⟨Z704,(R u115 Z1778 115),Z2710,Z3881⟩,⟨(R u18 Z971 18),(R Z2006 u104 104),Z2966,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4023 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z984 18),(R u40 Z2013 40),Z2992⟩,⟨⟨(R u15 Z302 15),Z4100,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1228,Z2230,Z3452⟩,⟨(R u15 Z531 15),(R (R Z1499 u95 95) u125 125),Z2368,Z3682⟩,⟨Z718,Z1799,Z2732,Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R u40 Z2034 40),(R u59 Z3073 59)⟩,⟨⟨(R Z347 u79 79),(R Z4120 u107 107),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1296 18),(R Z2271 u107 107),Z3500⟩,⟨Z595,(R u86 Z1534 86),Z2435,Z3745⟩,⟨(R u15 Z782 15),Z1868,Z2782,Z3923⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4061,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1129,(R u34 Z2119 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1381,(R Z2325 u125 125),Z3579⟩,⟨(R u15 Z622 15),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2539 u81 81) u114 114),Z3806⟩,⟨Z817,Z1901,(R u127 Z2847 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1189,(R u98 Z2161 98),Z3327⟩,⟨(R u65 Z450 65),Z1447,Z2343,Z3619⟩,⟨(R Z665 u79 79),(R u98 Z1730 98),(R (R u115 Z2646 115) u123 123),Z3855⟩,⟨(R u18 Z891 18),(R u98 Z1948 98),Z2922,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4029,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,(R u40 Z2017 40),(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z310,Z4104,Z310,Z310⟩,Z1247,Z2236,Z3462⟩,⟨(R (R Z560 u79 79) u107 107),Z1504,Z2374,Z3690⟩,⟨Z722,(R u98 Z1827 98),(R Z2748 u125 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1075 u81 81),Z2070,(R u59 Z3081 59)⟩,⟨⟨(R u40 Z362 40),Z4124,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨Z604,(R u86 Z1541 86),Z2462,Z3761⟩,⟨(R u15 Z786 15),Z1880,(R u86 Z2789 86),Z3927⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4065,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4151,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3589⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨Z821,(R u40 (R u34 Z1906 34) 40),Z2859,Z3949⟩⟩,⟨⟨⟨Z262,Z4083,Z262,Z262⟩,Z1199,(R u59 Z2178 59),Z3335⟩,⟨Z498,(R (R Z1469 u31 31) u61 61),Z2351,Z3635⟩,⟨Z679,(R u98 Z1736 98),(R Z2671 u51 51),Z3866⟩,⟨Z934,Z1958,Z2948,Z3997⟩⟩⟩,⟨⟨⟨⟨Z88,Z4033,Z88,Z88⟩,(R Z1046 u22 22),(R u40 Z2021 40),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u15 Z320 15),Z4110,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1274,Z2247,Z3467⟩,⟨Z565,Z1512,Z2378,Z3724⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1840 98),Z2753,Z3910⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4051,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u86 (R u82 Z1109 82) 86),Z2088,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,(R u59 Z1345 59),Z2306,Z3540⟩,⟨(R Z614 u92 92),Z1606,(R (R Z2482 u104 104) u128 128),Z3765⟩,⟨Z791,Z1887,(R u86 Z2799 86),Z3931⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4069,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,(R u98 Z2145 98),(R u127 Z3260 127)⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1401,Z2333,Z3596⟩,⟨(R u15 Z634 15),(R u98 (R u65 Z1689 65) 98),(R u115 Z2627 115),Z3829⟩,⟨(R Z825 u79 79),(R u40 (R u34 Z1917 34) 40),(R Z2907 u128 128),Z3956⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4089,(R u86 Z281 86),(R u86 Z281 86)⟩,(R u86 Z1211 86),(R u59 Z2186 59),Z3352⟩,⟨(R u15 Z513 15),Z1478,Z2358,Z3644⟩,⟨Z695,Z1751,Z2690,Z3875⟩,⟨(R u115 Z962 115),Z1999,(R (R Z2961 u123 123) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u86 Z1053 86),(R u40 Z2028 40),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z333,(R Z4114 u107 107),Z333,Z333⟩,(R (R Z1285 u81 81) u90 90),Z2266,Z3493⟩,⟨Z588,(R Z1526 u22 22),(R u127 Z2411 127),Z3735⟩,⟨(R u15 Z778 15),Z1854,(R Z2776 u22 22),Z3916⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4055,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 (R u82 Z1119 82) 86),(R Z2112 u107 107),Z3197⟩,⟨⟨(R Z404 u104 104),Z4136,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u59 Z1356 59),Z2315,Z3560⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),(R (R Z2487 u104 104) u128 128),Z3794⟩,⟨Z797,Z1894,(R u127 Z2840 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4075,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1180 u95 95),(R u98 Z2154 98),Z3319⟩,⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1412,Z2338,Z3614⟩,⟨Z653,(R u34 Z1714 34),(R (R u115 Z2641 115) u123 123),Z3847⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1924 34),Z2912,Z3960⟩⟩,⟨⟨⟨Z288,Z4096,Z288,Z288⟩,Z1218,Z2224,Z3424⟩,⟨(R u15 Z524 15),(R Z1494 u95 95),Z2363,Z3665⟩,⟨Z706,Z1779,(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R u18 Z972 18),(R Z2007 u104 104),Z2971,Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
