import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s1864278 : Store4 := (node (node (node (node (node (lf 90119) (lf 12685107381) (lf 68727329415253) (lf 15369617486)) (node (lf 12013723795) (lf 58829979639883) (lf 3457353) (lf 12013723795)) (node (lf 1302685) (lf 16443416787) (lf 95667175669776) (lf 1302685)) (node (lf 1433647) (lf 860261) (lf 1335382) (lf 1433647))) (node (node (lf 188423) (lf 12685090993) (lf 1711436585663037500) (lf 15369764960)) (node (lf 47832447049751) (lf 5167996941) (lf 3490139) (lf 47832447049751)) (node (lf 1466531) (lf 14564368537) (lf 119856968712216) (lf 1466531)) (node (lf 16174686383) (lf 57731273269289) (lf 11677769774) (lf 16174686383))) (node (node (lf 11476885643) (lf 11953940565911115726914) (lf 3482023) (lf 11476885643)) (node (lf 50029725442059) (lf 13960339654) (lf 3457387) (lf 50029725442059)) (node (lf 95668720124038) (lf 53332555816989) (lf 119857237147676) (lf 95668720124038)) (node (lf 12685058227) (lf 1941613) (lf 835638) (lf 12685058227))) (node (node (lf 1187857) (lf 109964519030918) (lf 3309861) (lf 1187857)) (node (lf 8043618172539944263818) (lf 8855378520966094717072) (lf 3252619) (lf 8043618172539944263818)) (node (lf 102816082649227) (lf 8265136760400524181660) (lf 10604027934) (lf 102816082649227)) (node (lf 1531963) (lf 1657386792527921200) (lf 12483182650) (lf 1531963)))) (node (node (node (lf 9518817198302440800262) (lf 139100906021045) (lf 16980549845) (lf 15033172054)) (node (lf 14161436819) (lf 120410416455883) (lf 3359055) (lf 14161436819)) (node (lf 1286297) (lf 16443482325) (lf 13087408144) (lf 1286297)) (node (lf 11812593834) (lf 1908965) (lf 1335398) (lf 11812593834))) (node (node (lf 13356032135) (lf 12617973936) (lf 139104127525053) (lf 15033319520)) (node (lf 83573018345606) (lf 14027432139) (lf 3440993) (lf 83573018345606)) (node (lf 1384611) (lf 1794139) (lf 128653061865496) (lf 1384611)) (node (lf 16174686353) (lf 16175145129) (lf 131953073193006) (lf 16174686353))) (node (node (lf 24740957921293) (lf 1745097) (lf 3522833) (lf 24740957921293)) (node (lf 102815008792731) (lf 53331750412305) (lf 3375473) (lf 102815008792731)) (node (lf 7046897705) (lf 68725987057693) (lf 138548935098396) (lf 7046897705)) (node (lf 16443187381) (lf 68727060930605) (lf 16912449590) (lf 16443187381))) (node (node (lf 3288473609) (lf 7047028745) (lf 3309867) (lf 3288473609)) (node (lf 33537051025429) (lf 63227757764691) (lf 3375485) (lf 33537051025429)) (node (lf 8633859947400709554314) (lf 193520556802136) (lf 131951999451166) (lf 8633859947400709554314)) (node (lf 102816351084699) (lf 132507057856689) (lf 14631329882) (lf 102816351084699)))) (node (node (node (lf 1597575) (lf 16980091037) (lf 1908921) (lf 16107044950)) (node (lf 46731190542357) (lf 120410416439435) (lf 3424599) (lf 46731190542357)) (node (lf 1843353) (lf 1540279456911376406) (lf 128652524994576) (lf 1843353)) (node (lf 62125695688721) (lf 57731273252903) (lf 11677384750) (lf 62125695688721))) (node (node (lf 40133852274697) (lf 811075) (lf 3162371) (lf 16107044965)) (node (lf 10330428896601853558792) (lf 14832771277) (lf 3539297) (lf 10330428896601853558792)) (node (lf 1482925) (lf 121510733373595) (lf 86871887822876) (lf 1482925)) (node (lf 102816485367955) (lf 1630362445917470762) (lf 548918) (lf 102816485367955))) (node (node (lf 5301739531) (lf 1876181) (lf 3244315) (lf 5301739531)) (node (lf 120407194820755) (lf 62127843385361) (lf 3506545) (lf 120407194820755)) (node (lf 12416589993) (lf 123709890977997) (lf 10603642910) (lf 12416589993)) (node (lf 1515577) (lf 139104396091597) (lf 12482953274) (lf 1515577))) (node (node (lf 1204243) (lf 15638012103) (lf 3162431) (lf 1204243)) (node (lf 10478164998020038606860) (lf 63227757748243) (lf 3506557) (lf 10478164998020038606860)) (node (lf 4094042157) (lf 15101305049) (lf 11678277678) (lf 4094042157)) (node (lf 102816283967642) (lf 132506990543024) (lf 1597542) (lf 102816283967642)))) (node (node (node (lf 1335443) (lf 450607) (lf 68727329366077) (lf 15369715802)) (node (lf 47830433718291) (lf 8634058123378647646346) (lf 3359067) (lf 47830433718291)) (node (lf 352291) (lf 53332287348761) (lf 95667712540696) (lf 352291)) (node (lf 11879702701) (lf 1612345298024710182) (lf 113261375242286) (lf 11879702701))) (node (node (lf 352267) (lf 1859779) (lf 3260675) (lf 131957099724906)) (node (lf 10330573028832560971784) (lf 1695823) (lf 3211625) (lf 10330573028832560971784)) (node (lf 56628540203047) (lf 990912328639266970) (lf 102265050841116) (lf 56628540203047)) (node (lf 1482805) (lf 129758144512202) (lf 14630469686) (lf 1482805))) (node (node (lf 5301985297) (lf 56630151028807) (lf 3178789) (lf 5301985297)) (node (lf 120409073868947) (lf 123709085573321) (lf 3473779) (lf 120409073868947)) (node (lf 1400875) (lf 139103322218709) (lf 113260301500446) (lf 1400875)) (node (lf 1515701) (lf 9298226494919463764140) (lf 15369453626) (lf 1515701))) (node (node (lf 10134659219) (lf 1663051) (lf 3178821) (lf 10134659219)) (node (lf 1302559) (lf 1744981) (lf 85771570872336) (lf 1302559)) (node (lf 15906218155) (lf 1859683) (lf 12483584058) (lf 15906218155)) (node (lf 68723570860061) (lf 1666395641519816754) (lf 1597554) (lf 68723570860061))))) (node (node (node (node (lf 155655) (lf 12685107373) (lf 68727329415221) (lf 128656685744206)) (node (lf 14161207443) (lf 50033081278475) (lf 3162443) (lf 14161207443)) (node (lf 1302681) (lf 14295916693) (lf 9664118800) (lf 1302681)) (node (lf 3288719403) (lf 893029) (lf 14631067738) (lf 3288719403))) (node (node (lf 581639) (lf 1548473) (lf 1711436585662906428) (lf 15033221216)) (node (lf 87421443301523) (lf 6241787981) (lf 3318163) (lf 87421443301523)) (node (lf 1859747) (lf 15101272265) (lf 123155503644696) (lf 1859747)) (node (lf 16174686381) (lf 62129453998121) (lf 15369355310) (lf 16174686381))) (node (node (lf 13624369291) (lf 1679555) (lf 3211535) (lf 13624369291)) (node (lf 50031738724379) (lf 13893189830) (lf 3506539) (lf 50031738724379)) (node (lf 1384489) (lf 68725718605853) (lf 123155772080156) (lf 1384489)) (node (lf 12148170901) (lf 68727060930667) (lf 15704342582) (lf 12148170901))) (node (node (lf 1140957193) (lf 5973286983) (lf 3326245) (lf 1140957193)) (node (lf 8043618171440365453450) (lf 8855446076609772716176) (lf 3449251) (lf 8043618171440365453450)) (node (lf 129205167055019) (lf 9298167940976408625308) (lf 15369224222) (lf 129205167055019)) (node (lf 103916399648939) (lf 1657386792527724592) (lf 138550948364346) (lf 103916399648939)))) (node (node (node (lf 1138823) (lf 139100906021037) (lf 16980549813) (lf 1876054)) (node (lf 7748434236364146507923) (lf 129206509478091) (lf 3342675) (lf 7748434236364146507923)) (node (lf 1286289) (lf 14832803989) (lf 113259361976336) (lf 1286289)) (node (lf 11812593830) (lf 1941733) (lf 15704342563) (lf 11812593830))) (node (node (lf 891803995751907463) (lf 581699) (lf 139104597409980) (lf 138553498501216)) (node (lf 86871620378758) (lf 14832738507) (lf 3473761) (lf 86871620378758)) (node (lf 1417385) (lf 1558296054712647754) (lf 131951596797976) (lf 1417385)) (node (lf 8855234388183685070992) (lf 1080992018976014504) (lf 11677876270) (lf 8855234388183685070992))) (node (node (lf 42333143965709) (lf 1876169) (lf 3473689) (lf 42333143965709)) (node (lf 120407194837147) (lf 62127843434513) (lf 3408241) (lf 120407194837147)) (node (lf 11879653543) (lf 68725718556701) (lf 10603487262) (lf 11879653543)) (node (lf 16443220149) (lf 68726792233005) (lf 12482797626) (lf 16443220149))) (node (node (lf 26939175837705) (lf 99135754527527676485877768) (lf 3211569) (lf 26939175837705)) (node (lf 51131384569869) (lf 50033483997203) (lf 3391869) (lf 51131384569869)) (node (lf 8633913990596238000266) (lf 193520556802128) (lf 10604134430) (lf 8633913990596238000266)) (node (lf 103366643826858) (lf 132507057660081) (lf 15033172035) (lf 103366643826858)))) (node (node (node (lf 1204363) (lf 483383) (lf 1777849) (lf 933974)) (node (lf 954848893111279762) (lf 129206509461643) (lf 3473751) (lf 954848893111279762)) (node (lf 1843345) (lf 1540278906820018198) (lf 131951059927056) (lf 1843345)) (node (lf 62125695672337) (lf 1612345848116297798) (lf 102266258800686) (lf 62125695672337))) (node (node (lf 900803498022609030) (lf 1630403) (lf 3187075) (lf 1876082)) (node (lf 10330573011789929414664) (lf 15906513101) (lf 3359079) (lf 10330573011789929414664)) (node (lf 1876141) (lf 120960977617098) (lf 10469269532) (lf 1876141)) (node (lf 102266662445218) (lf 1630362445917274154) (lf 1597494) (lf 102266662445218))) (node (node (lf 5301739527) (lf 1026937276964864194) (lf 3277083) (lf 5301739527)) (node (lf 102815008776331) (lf 62128917192721) (lf 3539313) (lf 102815008776331)) (node (lf 11879653513) (lf 139103053766869) (lf 102265185058846) (lf 11879653513)) (node (lf 31339772813337) (lf 139104396091565) (lf 119859250413626) (lf 31339772813337))) (node (node (lf 1812127763) (lf 14564335817) (lf 3277119) (lf 1812127763)) (node (lf 10478164998020038557708) (lf 63228026183699) (lf 3539325) (lf 10478164998020038557708)) (node (lf 7315267629) (lf 15101305041) (lf 442403) (lf 7315267629)) (node (lf 1548349) (lf 132506722107568) (lf 15704342595) (lf 1548349)))) (node (node (node (lf 1597587) (lf 450591) (lf 68727329235005) (lf 14630568026)) (node (lf 47830836387863) (lf 1679437) (lf 3391835) (lf 47830836387863)) (node (lf 811043) (lf 53332287332377) (lf 10200989720) (lf 811043)) (node (lf 132503030849709) (lf 1908841) (lf 11677646894) (lf 132503030849709))) (node (node (lf 614411) (lf 630857) (lf 3293443) (lf 15704408170)) (node (lf 1269787) (lf 1504246261309063238) (lf 3309929) (lf 1269787)) (node (lf 88858040197222780681601030) (lf 120410617757850) (lf 10469531676) (lf 88858040197222780681601030)) (node (lf 4094074901) (lf 129758144512170) (lf 15033172022) (lf 4094074901))) (node (node (lf 5301985311) (lf 56630687899719) (lf 3195173) (lf 5301985311)) (node (lf 120409073868939) (lf 132505178595529) (lf 3506547) (lf 120409073868939)) (node (lf 90067113590792198824411146) (lf 139103322218701) (lf 10603905054) (lf 90067113590792198824411146)) (node (lf 12416524441) (lf 9298240007367613317292) (lf 12483084346) (lf 12416524441))) (node (node (lf 10403094675) (lf 50033081294923) (lf 3293509) (lf 10403094675)) (node (lf 2080595991) (lf 7852433491) (lf 86871082516496) (lf 2080595991)) (node (lf 12685025453) (lf 63229100089443) (lf 1597603) (lf 12685025453)) (node (lf 68723570810909) (lf 1666395641519685682) (lf 119860592590926) (lf 68723570810909))))) (node (node (node (node (lf 286727) (lf 12685107357) (lf 68727329169461) (lf 131955220676686)) (node (lf 12013756563) (lf 99739700883462732043010058) (lf 3342667) (lf 12013756563)) (node (lf 1302673) (lf 14832836821) (lf 102264245534736) (lf 1302673)) (node (lf 97318524510375) (lf 958565) (lf 15033172003) (lf 97318524510375))) (node (node (lf 11208417415) (lf 1548465) (lf 1711436585126035516) (lf 128657893703776)) (node (lf 87421443301511) (lf 5436448781) (lf 3375457) (lf 87421443301511)) (node (lf 335907) (lf 14564270233) (lf 15369175064) (lf 335907)) (node (lf 11879653521) (lf 13282128667113555558440) (lf 11677777966) (lf 11879653521))) (node (node (lf 13624500363) (lf 1745091) (lf 3244303) (lf 13624500363)) (node (lf 85231410240267290920763402) (lf 1712209) (lf 3539307) (lf 85231410240267290920763402)) (node (lf 3825541159) (lf 53332555767837) (lf 128653330300956) (lf 3825541159)) (node (lf 16443154611) (lf 68726792478765) (lf 16107044918) (lf 16443154611))) (node (node (lf 3288473613) (lf 7047028807) (lf 3211559) (lf 3288473613)) (node (lf 1286173) (lf 1728595) (lf 3187075) (lf 1286173)) (node (lf 129205167022219) (lf 1843297) (lf 10604036126) (lf 129205167022219)) (node (lf 103916399648923) (lf 1657386792259289136) (lf 13826023502) (lf 103916399648923)))) (node (node (node (lf 1204359) (lf 16980091061) (lf 16443416757) (lf 835670)) (node (lf 15944596496403) (lf 129207314784459) (lf 3359063) (lf 15944596496403)) (node (lf 1843357) (lf 1540279456911474758) (lf 9664380944) (lf 1843357)) (node (lf 11745444006) (lf 2007269) (lf 1335410) (lf 11745444006))) (node (node (lf 13745036271623) (lf 614467) (lf 139104597278908) (lf 15704342629)) (node (lf 13745439023113) (lf 15906480331) (lf 3490145) (lf 13745439023113)) (node (lf 1482921) (lf 1558296054712647706) (lf 10201481240) (lf 1482921)) (node (lf 1466419) (lf 1925227) (lf 138550143057966) (lf 1466419))) (node (node (lf 774704907479523466) (lf 1745101) (lf 3490073) (lf 774704907479523466)) (node (lf 120409073885339) (lf 62128917192781) (lf 3457393) (lf 120409073885339)) (node (lf 12416524455) (lf 68725718491165) (lf 10940039198) (lf 12416524455)) (node (lf 9002857885867424759956) (lf 139104396091627) (lf 13087752250) (lf 9002857885867424759956))) (node (node (lf 44531361882121) (lf 14027399367) (lf 3522871) (lf 44531361882121)) (node (lf 10478164980977407000588) (lf 63228026216531) (lf 3416479) (lf 10478164980977407000588)) (node (lf 3288703019) (lf 193520556769360) (lf 138549069316126) (lf 3288703019)) (node (lf 103366643826842) (lf 132506789224625) (lf 15033983072) (lf 103366643826842)))) (node (node (node (lf 1335435) (lf 483375) (lf 134155989614776) (lf 16912449622)) (node (lf 1237015) (lf 8043708269824413548682) (lf 3490135) (lf 1237015)) (node (lf 1008893188419813520) (lf 1777753) (lf 9664610320) (lf 1008893188419813520)) (node (lf 62125695639569) (lf 1612345848116297766) (lf 11677491246) (lf 62125695639569))) (node (node (lf 1812045835) (lf 1663171) (lf 3195139) (lf 16913309820)) (node (lf 10330573028832560988180) (lf 15906611405) (lf 3424615) (lf 10330573028832560988180)) (node (lf 1876149) (lf 120960977617050) (lf 95667980976156) (lf 1876149)) (node (lf 98968060313746) (lf 1630361895557480490) (lf 13825065014) (lf 98968060313746))) (node (node (lf 3154370577) (lf 1630279) (lf 3490077) (lf 3154370577)) (node (lf 120407194820747) (lf 123709085573325) (lf 3359091) (lf 120407194820747)) (node (lf 15637815465) (lf 139103053766861) (lf 10603749406) (lf 15637815465)) (node (lf 31339772715033) (lf 9298240007368016167084) (lf 123157785346106) (lf 31339772715033))) (node (node (lf 5570224147) (lf 15638077641) (lf 3350935) (lf 5570224147)) (node (lf 14832345243) (lf 102158438020455122562727954) (lf 3383707) (lf 14832345243)) (node (lf 11879686315) (lf 15101272273) (lf 1335350) (lf 11879686315)) (node (lf 33539064504349) (lf 64329148555347) (lf 15705071722) (lf 33539064504349)))) (node (node (node (lf 873787397950750854) (lf 385055) (lf 68726792364093) (lf 14630666330)) (node (lf 30238247673863) (lf 6241755211) (lf 3440987) (lf 30238247673863)) (node (lf 1368227) (lf 53332287234073) (lf 102264782405656) (lf 1368227)) (node (lf 11879702697) (lf 62129454243913) (lf 119858445107246) (lf 11879702697))) (node (node (lf 5033385995) (lf 696393) (lf 3326211) (lf 16107061360)) (node (lf 50029859676187) (lf 114363102478534) (lf 3359083) (lf 50029859676187)) (node (lf 96218610196615) (lf 1810525) (lf 113260167282716) (lf 96218610196615)) (node (lf 7852236853) (lf 129758144315562) (lf 827446) (lf 7852236853))) (node (node (lf 9961448981879765155846) (lf 56630687948871) (lf 3227941) (lf 9961448981879765155846)) (node (lf 8043492070650799079562) (lf 132505178595473) (lf 3277173) (lf 8043492070650799079562)) (node (lf 102816082665643) (lf 139103053717661) (lf 119857371365406) (lf 102816082665643)) (node (lf 1515689) (lf 1974385) (lf 128655343566906) (lf 1515689))) (node (node (lf 12013707411) (lf 58829174317131) (lf 3342661) (lf 12013707411)) (node (lf 10671579287) (lf 14564368595) (lf 9663963152) (lf 10671579287)) (node (lf 15906250925) (lf 125359560868002) (lf 13825064995) (lf 15906250925)) (node (lf 68723570745373) (lf 1666395090623021106) (lf 123159127523406) (lf 68723570745373))))) (node (node (node (node (lf 548871) (lf 16980091067) (lf 13724904574675183108148) (lf 138552290541646)) (node (lf 14161240211) (lf 99740291233316286277107722) (lf 3457357) (lf 14161240211)) (node (lf 1843359) (lf 14564368533) (lf 9664225296) (lf 1843359)) (node (lf 96768768688294) (lf 1876195) (lf 15033720928) (lf 96768768688294))) (node (node (lf 13355901063) (lf 1515697) (lf 139104664527037) (lf 131956428636256)) (node (lf 86871620378770) (lf 100344827939109294114947084) (lf 3408225) (lf 86871620378770)) (node (lf 10773348927599370633250) (lf 1008925627771322520) (lf 10201382936) (lf 10773348927599370633250)) (node (lf 16174686377) (lf 13282160193960214593576) (lf 128654538260526) (lf 16174686377))) (node (node (lf 15944059559947) (lf 1679561) (lf 3490065) (lf 15944059559947)) (node (lf 85232590957989897410068490) (lf 62128917192783) (lf 3285391) (lf 85232590957989897410068490)) (node (lf 7046832169) (lf 53332555702301) (lf 10469916700) (lf 7046832169)) (node (lf 12685090997) (lf 68727060930637) (lf 933942) (lf 12685090997))) (node (node (lf 5435957261) (lf 7047094345) (lf 3162411) (lf 5435957261)) (node (lf 15944730714125) (lf 50033618231379) (lf 3219847) (lf 15944730714125)) (node (lf 8633913991695816810658) (lf 1585320401323098192) (lf 128653464518686) (lf 8633913991695816810658)) (node (lf 103916399583387) (lf 132507057856721) (lf 1597526) (lf 103916399583387)))) (node (node (node (lf 1335431) (lf 16980091053) (lf 2007225) (lf 15704342614)) (node (lf 29139004497941) (lf 129207314800843) (lf 3408215) (lf 29139004497941)) (node (lf 1253521) (lf 1540279456911474710) (lf 123154966773776) (lf 1253521)) (node (lf 1450033) (lf 57731273482311) (lf 16912769148) (lf 1450033))) (node (node (lf 22541666230281) (lf 680003) (lf 139104060407996) (lf 15705350250)) (node (lf 48929945346069) (lf 13758980237) (lf 3514795) (lf 48929945346069)) (node (lf 1876137) (lf 1558296054712582170) (lf 138548666662936) (lf 1876137)) (node (lf 63225878470707) (lf 1630362445917470794) (lf 12482723894) (lf 63225878470707))) (node (node (lf 918828891648401546) (lf 1876173) (lf 3522841) (lf 918828891648401546)) (node (lf 102815008776339) (lf 62128917192777) (lf 3482023) (lf 102815008776339)) (node (lf 15637749927) (lf 123709890978005) (lf 95668115193886) (lf 15637749927)) (node (lf 11437233557518980268054) (lf 139104127639757) (lf 113262180548666) (lf 11437233557518980268054))) (node (node (lf 10035389090457605734408) (lf 14564270279) (lf 3244349) (lf 10035389090457605734408)) (node (lf 10478164998020038606868) (lf 50033618214931) (lf 3473789) (lf 10478164998020038606868)) (node (lf 4094009387) (lf 1585320401323098192) (lf 11677319203) (lf 4094009387)) (node (lf 103366643761306) (lf 132506990739632) (lf 1876163) (lf 103366643761306)))) (node (node (node (lf 1597579) (lf 483359) (lf 2072701) (lf 123159932829786)) (node (lf 30238247673875) (lf 8634004080183119200394) (lf 3539287) (lf 30238247673875)) (node (lf 319523) (lf 48934106603545) (lf 86871619387416) (lf 319523)) (node (lf 11215841098488869093392) (lf 1612345848116068390) (lf 13087653934) (lf 11215841098488869093392))) (node (node (lf 221195) (lf 1728707) (lf 3227907) (lf 933990)) (node (lf 10330573028832560988168) (lf 8707854109071898132620) (lf 3506535) (lf 10330573028832560988168)) (node (lf 1026919682631073954) (lf 120960977551514) (lf 10469425180) (lf 1026919682631073954)) (node (lf 102266595197074) (lf 130307900137643) (lf 704566) (lf 102266595197074))) (node (node (lf 5301854225) (lf 47834058006599) (lf 3522845) (lf 5301854225)) (node (lf 120409073901723) (lf 132505178595533) (lf 3424627) (lf 120409073901723)) (node (lf 8560118009301034123400) (lf 139103053766813) (lf 13087522846) (lf 8560118009301034123400)) (node (lf 12416622745) (lf 8855504637150434525356) (lf 12483076154) (lf 12416622745))) (node (node (lf 5570256915) (lf 15638143177) (lf 3547567) (lf 5570256915)) (node (lf 8117414155484147122316) (lf 116562394103954) (lf 83572547584016) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 123709823844560) (lf 12482723875) (lf 12684992683)) (node (lf 33539064438813) (lf 64329148424243) (lf 16107044931) (lf 33539064438813)))) (node (node (node (lf 1105927) (lf 1432176570965278750) (lf 1711436585663037532) (lf 138553095848026)) (node (lf 47832447000599) (lf 7315497035) (lf 3473755) (lf 47832447000599)) (node (lf 1400995) (lf 15101272277) (lf 113259898847256) (lf 1400995)) (node (lf 11879702673) (lf 62129454243881) (lf 123156980039726) (lf 11879702673))) (node (node (lf 13624254603) (lf 827469) (lf 3350935) (lf 16912449650)) (node (lf 50029725442067) (lf 13960339658) (lf 3441003) (lf 50029725442067)) (node (lf 92370185240710) (lf 68725987057755) (lf 10469687324) (lf 92370185240710)) (node (lf 12416622771) (lf 129207784521898) (lf 1876022) (lf 12416622771))) (node (node (lf 9961593105864873558022) (lf 113263121064130) (lf 3260709) (lf 9961593105864873558022)) (node (lf 8043618172539944263826) (lf 8265082710607389065360) (lf 3342709) (lf 8043618172539944263826)) (node (lf 129205167038635) (lf 139103053652125) (lf 123155906297886) (lf 129205167038635)) (node (lf 1515673) (lf 1657386792527921232) (lf 131953878499386) (lf 1515673))) (node (node (lf 10403111059) (lf 58829979623499) (lf 3424585) (lf 10403111059)) (node (lf 10671571094) (lf 14832804051) (lf 10939924496) (lf 10671571094)) (node (lf 15906349229) (lf 827491) (lf 13825761358) (lf 15906349229)) (node (lf 11658617006051033448476) (lf 2007157) (lf 13825253454) (lf 11658617006051033448476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a320c2c70575 0xb1415f464384e6 0xb0c13682be8c8b 0x12ce27a84b28c8f) (w 0x1182324c4e30951 0x904093847b0946 0x193612a82c28c97 0x1322327c2a90c85)) (q (w 0x12bc223465189ea 0x194e0b1818c888f 0x62232ac2d306d9 0x5e4215419b8336) (w 0x13b4253465782ee 0x160400e465989d6 0x12bc25645e78bce 0x197610985528cb7))) (q (q (w 0x129424cc4f50931 0x17a42c1801c8cbf 0x17a624c84e88b07 0x161e2c385ed0039) (w 0x15e62e685790039 0xd661ad835904a5 0x37e070801301bd 0xcca070c2d504a5)) (q (w 0x124216ac235046e 0x13d4246435b89c6 0x16cc2ba801c891b 0xd561aa82528aeb) (w 0x13aa2e6c48d0949 0x67409b45ed89da 0x182c2c0859b0402 0x4da330c17b0ba2)))) (q (q (q (w 0x9022c0c60b0b02 0xe34215466388f2 0x163c09b46658716 0x10fc231458f8c6a) (w 0x20c19a443f824e 0x18d610381ec88c7 0xef2333c0d301fd 0x684114466982c6)) (q (w 0x196632c836e8cd7 0x1294336c4f50911 0x123c276849a8cdf 0x9861198260891f) (w 0x126e2a782170b25 0x126c10e82150aa5 0x19c614883328937 0x18de31b82ed0c35))) (q (q (w 0x15c62b885970039 0x15fe2f2857f0039 0x17962b5837b0acd 0xfca339c1610311) (w 0x1332139c27304ee 0xd0c30b42778882 0xb8a220c5430c56 0x12f2266c249049a)) (q (w 0x138c26b467589ea 0x12f632884bc89af 0xeca26ac4f509a9 0xf6227ac3e3097a) (w 0x71c0f643d98716 0x5740c44677837e 0x193613c864c8cf3 0x116433dc4e50861))))) (q (q (q (q (w 0x2233ec1270012 0x982218c4330862 0x4c054443384da 0x5d4114467f8016) (w 0x6640b546818406 0x132a341c18b031a 0x19fc07f46858bda 0x1a2601382c08d0f)) (q (w 0x118e068846301fd 0xafa345c0d50d0d 0x5aa219c2c30866 0x47c0c6468d82ea) (w 0xcd2341c683023a 0xa3c1dc468f81ae 0x1a4e04a80fe8d23 0x1a56091838706f9))) (q (q (w 0x1a5e0208043077d 0x122234cc28f0585 0x58c0c444898ca2 0x1a6e10381ea8ca3) (w 0xd5234ec08301fd 0x714216435386a6 0x1a7e06c833486ab 0x622260c4cf0981)) (q (w 0x622350c17902fa 0x10bc351c17702f6 0x52c0c446a18d42 0x1a9e1bd86128d4b) (w 0x10aa354c2070859 0xfac1eb46ab840e 0x1ab61bd83b487d7 0x10ba306c6a70c19)))) (q (q (q (w 0x8dc19d46a78782 0x139424146af846a 0x1ac61e184248907 0xf8a359c02501fd) (w 0x138c25a46b58786 0x1ade1a88252896b 0x94a35cc0410311 0xd3c35b46bb8646)) (q (w 0x1ade02182be869f 0x382137c26f0581 0x8cc16142d985b2 0x19ec23c46bd846a) (w 0xb423cc2410012 0x2dc048808d0062 0x4a400e467b816a 0x1afe10181ee8253))) (q (q (w 0xcd2360c4af09a1 0xa5a361c33b0556 0x1b1619a83330086 0x1544363c0d703d9) (w 0x1b2610a821d0b5e 0xeba365c1a707dd 0x17341b646cd8786 0xb9c23c46cf8622)) (q (w 0xc7c35d42e785de 0xa0405e832e85df 0x7140e581ea8d77 0x1b4619f832e8397) (w 0xda2352c6a50319 0x12b2369c32d0cbe 0x19bc15d46c18d82 0x19241b446d586da)))))) (q (q (q (q (q (w 0xb1c1ef44918922 0x11f623e82408c93 0x13ac27684a706d1 0x13b610d859089d7) (w 0x153a24ac4af0929 0x11dc23646d7820e 0x164410d86d688db 0x12bc27884248daf)) (q (w 0x69c11444ad895a 0x1b6e32f836a8db3 0x1b762c980d70a9d 0x1b7e254835b061d) (w 0x1b72370c685083d 0xcca36ec2130436 0xd9a371c28d06a2 0x1b9e18886e58b9a))) (q (q (w 0x1282120c47b0481 0x36c19d447b895e 0x13b6276854e8943 0xb02374c1f30451) (w 0x8140f646eb85c6 0x97415d46ed8192 0x190612e86408ddf 0x50234ac2390d29)) (q (w 0x8cc12f4141823a 0x6d609081b484bf 0x5aa0b3c11f02cd 0x47c0b4416b823e) (w 0xa5611a829482d3 0x4fa11bc23705ed 0x4840db413f823a 0x6ce09081b2836f)))) (q (q (q (w 0xf5a14cc2350531 0x8d414b42f78716 0xf5e11a864e852f 0xf6a1d5c3890755) (w 0xe2c1ea43db8716 0x48e091837c87ab 0x1b721bec11f0d19 0x8b4143464f8432)) (q (w 0xa161168284850f 0xe9a1d2c3810749 0xe1420343a78702 0x45e08b813a880f) (w 0x56a09dc22f05e9 0xe2c1f5415b8232 0x8be11782e685eb 0x22173c43b0011))) (q (q (w 0x10d400443eb887a 0x10de21b8008886b 0x49a004c4390011 0x116c093443988b2) (w 0x10f622e81268877 0x49a22cc45f024d 0x11cc10f412788c2 0x87e238821e88b7)) (q (w 0x9aa22ec48104d5 0x121c153426b88fe 0x9ae271826a854f 0xa9a22ec4cf08b9) (w 0x12bc22642a7899e 0x11562578454889b 0x113a224c4770891 0x11dc22b444f88ee))))) (q (q (q (q (w 0x117e272846688af 0x10d210fc4e5043d 0x139c21d443589ce 0x10de27084368877) (w 0x2221ec4e10879 0x131c22c4009898e 0xb9e25182e688b3 0xfaa120c4a30481)) (q (w 0x47400e43eb88ea 0x47e08f801c823b 0x72090c1210039 0x162400e44618a9a) (w 0x11c62c6801c88cf 0x4da00ec4ff0039 0x5409b400f801e 0x6600c8136802b))) (q (q (w 0x48a09bc57b026d 0x17bc09b41238472 0x8e615982f4826f 0x119a17ac55708c1) (w 0x17e423844618be2 0x76284801c88cf 0x1bba238c2190d91 0x84c2c844738502)) (q (w 0x54007812088eb 0x106020816888ef 0xcba23fc289057d 0x1a1421044818bd2) (w 0x3c2b8448787c6 0x10ba251c0150032 0xb9418744af840e 0xcac23d84b6898f)))) (q (q (q (w 0x12de140825d0726 0x168c0ec81dd0945 0x11d623a8592899f 0x12261ef84890575) (w 0xefc270c17907b5 0x27c18744e38772 0x12ee12084ba89cb 0xc341d784c10925)) (q (w 0xbb4140825d06f6 0x13fe06b833689cf 0x14261e483c70c95 0xe4a271c28f09c5) (w 0x168c251439384ba 0x94a0bdc17b0947 0xfca1aec35d06be 0xa7415d435f8352))) (q (q (w 0x45c1cc429d8546 0xec01083ea822f 0x4ec24580218576 0x1d6186831100ea) (w 0xee15d803b050d 0xda209dc20703dd 0xd241b442878dbe 0xe660e081b48547)) (q (w 0x8da245c1f103de 0x1b8c2a6c337010e 0x15c61268351051a 0x7ba2bdc25d0619) (w 0xcda2c4c20302be 0x4c043858d852e 0xdaa043c6c5046e 0xad427045e98692))))))) (q (q (q (q (q (q (w 0x198a270c3b9077e 0xe92241c03b0906 0x12b41b545ef8976 0x94a2f8c34903f2) (w 0x190a2fcc3250642 0xcca321c3050562 0x824216454d8a9a 0x2140da464b8816)) (q (w 0x56a346c1eb03de 0x164222fc43908be 0x11e2364c519013e 0x197c1974035806a) (w 0xbb42bd46dd86d2 0x1b8e32d84c28dbf 0x8a2377c2b104a5 0x9342a646f18406))) (q (q (w 0x94a270c4e309c2 0x10ec235428b8516 0x1bce34a83b889c7 0xdaa272c31909c9) (w 0xa3c27046f585a6 0x1bde36083e289c3 0x9e437946f986d6 0x1bee12483608de7)) (q (w 0x126417686f30655 0x9c613882bc8de7 0x1bf61b486f30949 0x1bfe1ef86c106d9) (w 0x2ca26dc49509b5 0x1b041f24701805a 0x1c16176830e8e07 0xc4a383c2ed0619)))) (q (q (q (w 0xbba247c32b091e 0xd442a6447f88fe 0x5f4215470985de 0x1c360c782288e17) (w 0x11ac22e8069032d 0x100c284843b04b2 0x15bc2ca85a10802 0x9dc1ef83e502e6)) (q (w 0x404102849a82e7 0xd24256836884b3 0x1bc410084a28877 0xc5436f859a88bb) (w 0xba4241446b8b56 0x11ac2cd825d061a 0x16542d085a5073a 0x16b41e183c7062a))) (q (q (w 0x19b4235c2c70b56 0xf8c1f284a5091a 0xc541b684ab04ee 0x16a41638229031e) (w 0x40427644838b32 0x12b6379859c8937 0x6ac2cd84e102fa 0x8a42768695020a)) (q (w 0xe7c21f46df8b56 0xb34167847d0b4a 0xf8c0fd81fd0802 0xf0c1f08425083e) (w 0x9dc2f686df0b4e 0xda425284ab094e 0x168424d85350692 0x16b42d4856f0b2a))))) (q (q (q (q (w 0x16ac114818f062a 0x166c27084ac859b 0x14d41a48695059f 0xf0c2d384ed0202) (w 0x12ac13b83e30782 0x14041698655094a 0x16a42d582cd034a 0x8a40c783150b5a)) (q (w 0xb4c37b8654859b 0x167c16684828803 0x117622e8474859b 0x1172241c20108e9) (w 0x5ca0bdc48302f6 0x108c21285a508d6 0xd24336848d0bda 0x14d425284ab094e))) (q (q (w 0x16ac0f9825906da 0xc54163817b0286 0xb3a0b9c5a90b5a 0xf041e185a70246) (w 0x129425385ed084a 0x96429a834906d2 0x7cc2d685a90b46 0xc540b985990b56)) (q (w 0x5ce209859f059a 0x14220bdc2af009d 0xe741cf84e505d2 0x16ac2d2859b03f6) (w 0x10542c883ff0846 0x12342b785950b42 0x146425385ed094a 0x100408085350206)))) (q (q (q (w 0x140416983e50736 0x12ac13b84ed020a 0x16a4114818f06d2 0x5ce2d6859f02e6) (w 0x166437e84e10b39 0x166c1dc82790c82 0x168c09185ab0b4a 0xda4252866d0b52)) (q (w 0x10941e083c30b4e 0x129c2f6817303e6 0x16b42cf85a906d2 0x5ce18c859a8247) (w 0x96627681030a32 0x14d2091c59f0246 0x48c157c3490936 0x6d2091c59f0b5a))) (q (q (w 0x16240af81eb019e 0x11d411183c30b4e 0x86c2a781d9099e 0xfdc0e7415f8b22) (w 0x27c37384e50722 0xf7c2d585a50b36 0x14640e8815f083e 0x1234258846d03be)) (q (w 0x17b42558277094a 0x1404169836b094e 0x164410d854f020a 0x57e0ef851902e6) (w 0x16a20b9c10309d9 0x16b42cf812302be 0x48e2d6859f055e 0x7c20afc1890b21)))))) (q (q (q (q (q (w 0x32c2dc41cf82c6 0x32e1a4833f0a6e 0xcea0efc16503e1 0x7040f842af81ae) (w 0x15c28142cd83de 0xba611c842e859f 0x16fc00c80150ae9 0xf9602b85508723)) (q (w 0x1b4a1fbc1a1030d 0x3c1c844138682 0x117602b85b48723 0x7ba235c36d0b75) (w 0x4fc0c6446d82c6 0x6840c544838d4a 0xb0c15482988937 0x197c19544ad8582))) (q (q (w 0xab414a44e186d2 0xe422a7c3bf0776 0xc642db43918b7e 0x162601380a88adf) (w 0x16d22cac14f027d 0x8041c845a180b2 0x2140f546418406 0xf942da408583de)) (q (w 0x1b442dc828f01ae 0xf9624c82790176 0xd242dc80cd0a6d 0xf94252836b067e) (w 0x63c0c8815e87cb 0x140c16485ba82bf 0x171416585028da3 0xb4c32c86b08dbf)))) (q (q (q (w 0x1bce0e281b48cb3 0xcd237ec3c107c5 0x482387c253060a 0xbfc37741218102) (w 0x5aa377c33b066e 0x1a0c241813f0256 0x1c460b0848a8907 0x632387c6c30e1d)) (q (w 0x1bba389c11f023a 0x9b616182bf04da 0xdbe35a86c106dd 0x10b421582b506c1) (w 0x1c5615882e28ddf 0xdfe118837f0cf9 0xcea38bc39b07c1 0x34434e4719846e))) (q (q (w 0x8dc17f83368d3b 0x12433e44a18942 0x234077467d808e 0xab41df471b817e) (w 0x16c27d471d8776 0x154285405b80b2 0xaa02ac05b0ab2 0xb1c37f402b84be)) (q (w 0x87410c855080b7 0xd0436d832e84bf 0x56c17384688db7 0x6740cc800e82b7) (w 0x6740cc847688d3 0x3c08f81868dff 0x3c08e8137002a 0x3c2bc471f802a))))) (q (q (q (q (w 0x61a390c5d9002a 0x1c7a0c3c11f023a 0x84c2bc471f826e 0x84c2dc47238aea) (w 0x19742a847258ba6 0x1c9e08185628cbb 0x4dc0c34729801e 0xe4410d87290ce6)) (q (w 0x61c3938018830f 0x1b4a0c3c3910436 0x19e40c3472785da 0x5ca0c3c1db03ae) (w 0x61c0b9c10304be 0x86c10b85ae830f 0x76e0bb818883af 0x61c0eb81030cb9))) (q (q (w 0x1c8600c8720830f 0x1722276c25f09d9 0x1ca619e8343085e 0x7ba0c3c227030d) (w 0x75c32e472b81a6 0x1c7e00c871e83af 0xbd2396c5630cf2 0x642b1800f002a)) (q (w 0x1204358472f8ac6 0xacc1ec44818502 0x62a159c3ef07e6 0xcfc24043d9829a) (w 0xa0416486da8e63 0x1a8e35181ee8e67 0x1a320e3c1c703d5 0x574351420b8416)))) (q (q (q (w 0x71e0df81c68d47 0x1cd616482d30c09 0x152619f83410a91 0x175406980cf0b0d) (w 0x6460c884008b0f 0x140c0fc80cb0cb1 0x170c2e485bb0a6e 0x14e2065c2130b8a)) (q (w 0xfba0fcc5d50682 0x53409f4737879a 0x1ce604e867a829b 0x175239dc2810575) (w 0x414282473d820e 0x1b8e37183b48e7f 0x1d0619d86c3052d 0x1d0e0ec81dd001d))) (q (q (w 0x17621b844500b9 0x133a222c0d703dd 0x7740ec83910432 0x1d160da81ec899f) (w 0x1d123a3c12101fd 0x8642dc46778cee 0x8642dd47458b3a 0xd2430f47498b3e)) (q (w 0x16a22a4c5490a82 0x166a3a5c5c50432 0x19da3a6c5b70432 0x1c123a7c1ed0102) (w 0x3f43a744918922 0xdec2e0474f81fe 0x140410c85028ea3 0xa0c13d822e8ea7)))))))) (q (q (q (q (q (q (q (w 0x1d5e15a82f68eab 0x1cbc3acc13d0315 0x15d410d82f48eb7 0x1cbc10d839085eb) (w 0x1ad41ff86e08723 0x153e0b1854e8dc3 0x13d23aec163077d 0x1b3a27ac2810596)) (q (w 0xf04334475f813e 0x11062a484408ec3 0x15262af821b0b75 0x1d8e2e2821b0ad1) (w 0x10b23b0c7610acd 0x7243abc42b0eae 0x1d6e3ad811e8393 0x1d8635a876107c5))) (q (q (w 0xd823b2c0250315 0xd74158835906a6 0xb1c1b542b18612 0xd76103822886a7) (w 0xac621582b1085d 0x1d9e20582090855 0x8241f984110451 0x1da60ec84148413)) (q (w 0x158c2ab83e70c86 0x9bc273855887cf 0xd7c08a83570aba 0xc5418285f904a6) (w 0x15ac2b281d9082a 0x102c2b185570ab6 0xc8c3b4426f86ca 0xfa4137855f06b2)))) (q (q (q (w 0xf342b383e70412 0x192c3b382b50782 0x8262b185570816 0x69c137c1dd06b9) (w 0x82632e82090e5e 0x15621abc281065d 0xd0c165855d08fe 0x434089853109f6)) (q (w 0x158c2ab82c506ee 0x3ac224806f067a 0xe7c2b24359805e 0x15a41ac84d307c2) (w 0x13441f14359883a 0xb44018806f088e 0x145c1ac843f08fa 0x3ac0fe81fb0222))) (q (q (w 0x15542a5834d0696 0x3ae20e85690ac2 0x6221acc2ed091d 0x41c2dd435f8332) (w 0x146c0eb856f07cf 0x622223c21303c2 0xfb613a83ab07da 0xb86124824d05c1)) (q (w 0xdcc2a682a9010d 0x34406a811c810f 0x189418c852886e7 0x14b418c8628891f) (w 0x664107822889a3 0x111e081844689a7 0x78422382170cb9 0x14c416985e8842f))))) (q (q (q (q (w 0x111e087810909f6 0x139e0ee81d90e5d 0xbb438284db07f9 0x5540a7818a87fb) (w 0x91c14c864689b7 0x62410682e88aaf 0x4f4350816b001e 0xea4159413d8d06)) (q (w 0x86c083856685d3 0x17a612e86ce8ad3 0x190e08e86bd0afd 0x7b40f781610241) (w 0x8ac12b85ee8cbb 0x1a9c1f145ef8702 0x28c05285748d4f 0x91c12683268147))) (q (q (w 0x8e2052c67f0532 0xfc0bd423982fa 0x5ee014813e807f 0xdfa23bc01908ed) (w 0xb54362437f8236 0x56e08c815a8d8b 0x17ba174c12b05d1 0xe0c28445ef84ba)) (q (w 0x142618f87088707 0x2aa357c6af0e1d 0x11da053c0a7001a 0x4c38840ab826e) (w 0x111e081844688ef 0x29a384c17905ed 0xa62053c105021e 0x1c82387c0430662)))) (q (q (q (w 0x41c23547118bb2 0x1294235c213042e 0x104a390c1e103ae 0x1a4c367472f85da) (w 0x1da612e85c08ecf 0x1c842468217061a 0xf342e2430d8426 0x10e403783b9032a)) (q (w 0x7dc05685c90d2a 0x3c407685f10376 0xec14e829f0542 0x40c28d85bd075a) (w 0x41c2dd81050a06 0x115c22481010a6e 0x7840eb846b0962 0x121415d82790652))) (q (q (w 0x15cc390866d0042 0xe5a037c2130b62 0x10e405c81450292 0x3bc024806303ea) (w 0x198c1a2809101da 0x10c403785c304fa 0x97436782bb00a2 0x16c410b80bb0b82)) (q (w 0x146c25985bd0ae6 0x14dc08385bb0206 0x12c422b844f0202 0x414281805308d6) (w 0x784390866d03ae 0x1da43b340638426 0x41c2dd821700c6 0x18e0f081d70426)))))) (q (q (q (q (q (w 0xc3403182f10b8d 0x1d5419740638426 0x16e41a080c30da6 0x16f42b9821700c6) (w 0x14dc08385bb0932 0x41428180530202 0x1c8410981e103ae 0x123438385c680c7)) (q (w 0x85c03182570e42 0xdec08b406f8426 0x1d401d85c10742 0x10d4242846500de) (w 0x9ac02880990042 0x8f401882570d9e 0x85c02980630476 0x19b42b985b1042a))) (q (q (w 0x146c39084b3091a 0x16ec08285030206 0x11ac2548213020e 0x84c2db81e103ae) (w 0x85c06187268043 0x120c147826c8063 0x170a01dc6bd06e6 0xb0c13c828f0d5a)) (q (w 0x1c94345803b0052 0x6240ac85b70062 0x1c8433a85bf0316 0x14dc08385bb0206) (w 0x16d40f081d70202 0x171c10a85910042 0x4f201dc2130b82 0xb0435980cb0662)))) (q (q (q (w 0x5ec09f83bb0586 0x4142df8217030a 0xf040ce8101020e 0x63c0d085c507c6) (w 0x40c01085b50d16 0x164423584ab04ee 0x7840eb8213042a 0x18c348868280c7)) (q (w 0xf0401887250d16 0x6842e283e30b6e 0x40c34a803b031e 0x40429b81070b76) (w 0x75c23584ab04ee 0x164401085b503c2 0xc610985c7042a 0x1c8c0b580290d31))) (q (q (w 0x62434a80628077 0x1a2c2c886a10076 0x40c2da83490b92 0x14dc1a0872508c6) (w 0x8408385bb0202 0xc419e8213042a 0x1712010c1e103ae 0x63c0d082250d4e)) (q (w 0xd242e480210316 0x12ac13b8031067a 0x40423585bb0a6e 0x75c10a8591020e) (w 0xf9a010c21303c2 0x68428185c505a6 0xee0c58031833e 0x18e0cf81a10dbd))))) (q (q (q (q (w 0x75c10a803b0b21 0xee010821303c2 0x75c08281070da1 0x1be010821303c2) (w 0x16ea03ac0290b29 0x414083850305a6 0xb0403a83f30b8a 0x1bc2da8021058a)) (q (w 0xec0f081d70426 0x16440f081d70062 0x860108213042a 0xc61c4838b07dd) (w 0x129c01dc5ed0d61 0x12b42ab826080df 0x2b602284328133 0x13ea065c2c70bd1))) (q (q (w 0xb1c165855f0226 0x2e403580f281db 0x4f6110842a822f 0x17f20a2c3410db9) (w 0xf6a0a4c50f0596 0x1c4a0bdc3bb0e3a 0x11a40ddc0150032 0x7d60cc819d026e)) (q (w 0xed20fbc2770df9 0x68432842138502 0x1c7c24d814f0566 0x19ac378835d0402) (w 0x842a981a10062 0x85633c84e6829f 0x139c0cdc15d0335 0x53e0a780210aa6)))) (q (q (q (w 0x1d0a10bc1a10eb1 0x85c320866b0336 0x53c10d81a10062 0x136c09f414f83ae) (w 0x66e0a781a10316 0xacc1ae814d0315 0x75c0ae81a10336 0x19440d08189029e)) (q (w 0x1c7a0a6c1a103ae 0x7b20a7c2030402 0x534276407f80fe 0x85e0cc86788337) (w 0x170a110c1630775 0x5bc22f423b8ad2 0x10f423781fe847b 0x14c410d853683ff))) (q (q (w 0x100418c855a84af 0x66c3b1851709f6 0x4342a481090216 0x146c2b7840084d7) (w 0x1524135821b0a06 0x42c136c109021a 0x5c41e481fd04ae 0x19520b8c19b0ec6)) (q (w 0x6f40ff427d8ade 0xf0c35a841f032a 0x1bf433441bd8042 0x58c0f783e502be) (w 0x170a0afc1bd0b86 0x5640b182790766 0x16e406681ef0672 0x7cc19e833f083a))))))) (q (q (q (q (q (q (w 0x26c18782e502be 0x9dc2f685b70632 0x12ac253848d0cea 0x146c169827d094a) (w 0x15442b985bd0a06 0x7cc0cd876309da 0x1524084810b02e2 0x57e0eb8257021a)) (q (w 0x1d842ae8279065d 0x7bc0c780bb019a 0x6f42b381630ca2 0x129c24c82770bda) (w 0x13b41b584a50956 0x15842a5817103e6 0x57c10d84fb05a6 0x95c08685490216))) (q (q (w 0x6f60cd876303ae 0x3dc0e1807d0eb5 0xcdc01fc235007e 0x5840ae826b031e) (w 0x157406681ef03da 0x6f419e833f083a 0x4342a4815f0436 0x75c27682570216)) (q (w 0x86c2dc415f83e6 0x86c2e341bd8aba 0x135c1fd856b0387 0x9e417283b3097e) (w 0xcdc19a8159035a 0x7fe0eb81ef03da 0x3aa135c39b0829 0x9f611480eb831e)))) (q (q (q (w 0x57413e85630e85 0x13ec0f9819b09da 0x57c1a485490226 0x3ac0c4427d83ae) (w 0x66c27684fb04fa 0x36c06c82f50226 0xd242a4823b03fe 0x7cc19e841b083a)) (q (w 0x57c1a181bd03ae 0xf84284826a81d7 0xb941fd84d904ee 0x171c2df82d50666) (w 0x13043a886cc84d7 0xfe213ec21b09b2 0x9ac13c827d0ea2 0x89c37f81c50b8e))) (q (q (w 0x7ac0d68189031e 0x16fc06c82d50476 0xbbc1bb426b8436 0xf8c2da82c50512) (w 0xecc33a84c900ae 0x9f610d85bf04f2 0x153418183010399 0x89c234827d0666)) (q (w 0x44c28182d5031e 0x9f60ac821b0b7e 0x9f414ec7430451 0x16fc135815d03d2) (w 0x36417a80eb0436 0x1d8c27681ff01b6 0x106c19e81f30336 0x8ec1a181bd083a))))) (q (q (q (q (w 0x57c1a4854903ae 0x19a42b883da81d7 0x9ae34a83ba83ff 0x7fc146827d87b6) (w 0x3ac0b181890332 0xd241a18549037a 0x66c0eb84ed082e 0x66413e40eb82be)) (q (w 0x13b420b828d0312 0xfd436641ff8336 0x13242468675061e 0x156c1f18315013e) (w 0x156415482cb06ee 0x9f61e18279052e 0xbbc1bb83ed0829 0x15ac13e828d8512))) (q (q (w 0x13b428b84fb0aa2 0x444089819b0ec6 0xa3213ec23b046a 0x140c22e828d846a) (w 0x44c276827d0436 0x18e03185b484fb 0x18c10d80ed0ab1 0xa340cd876309da)) (q (w 0x107c277827707c6 0x714114818f04fa 0x13b40968135038e 0xf0c06d833101d6) (w 0x7ac0f781ff0476 0x66c3b181d703e6 0xd7c352839080c7 0xa72031c06309da)))) (q (q (q (w 0xa5c127815d08d2 0x13b40b0811f02c6 0x7320e3c23503ae 0xcd20ffc3ff0e86) (w 0x71c0ff81e9046e 0x3940f9811f0126 0x57411a811102be 0xecc33a84e9083e)) (q (w 0x8ec1e1815904f2 0x93c075819b0ec6 0x58c14b8351049a 0x75c276806302c2) (w 0x1a7c04481ec838f 0xa5c1a881c701b2 0x18c0b1816103e6 0x8a20e3c4ed03ae))) (q (q (w 0xe440ffc1dd033a 0x6c627681d70362 0xbbc0c787170829 0x6d433b81350452) (w 0xffc0cd876303ae 0xf0c0ae81e90362 0x1d8c0eb81630476 0xeaa146c4ed0336)) (q (w 0x10541bb829d84ea 0xe4409a81d905de 0xa340f6833103fe 0x107c1ff81c70512) (w 0xecc33a84c909d2 0x58c0ae823b0786 0x75c276806302b2 0x3ac0f9819b0ec6)))))) (q (q (q (q (q (w 0x372031c23504f2 0x7b40e6816100f6 0x8bc2ad41c783d6 0x2f406082670a96) (w 0xcbc19583e307c2 0x130c33a847b0992 0x8ec00f829b0766 0x5840b1811f0532)) (q (w 0x1d8c0eb84ed02b2 0x6f411a82790336 0x37602180dc845f 0x6c4117826783de) (w 0x764114818f038e 0x57c07281d70722 0xffc1c2806301d6 0x13b40f981ff0832))) (q (q (w 0x1afc04280dc8363 0x21413340dd82ba 0x13bc0d8841e838f 0x8ec1e183b30982) (w 0x3740e3815902c6 0x66c3b184ed00c6 0x3ac0af80e503e6 0x1c12031c27903ae)) (q (w 0x15442b5855b013e 0x86c2ac40dd8a2e 0x86c28141b18b6a 0x66c3b180ed0596) (w 0x99e10d82ce845f 0xe440cc81130e5a 0x8ea146c1d709da 0xa6e1e083c30cd2)))) (q (q (q (w 0x58c14fc695077d 0x6f435d80dc8543 0xc541b8831f0a9a 0x17941c940dd8222) (w 0xe4a178c55b0aca 0x171c2db85c106f6 0x10541cd82f10436 0x17b420f83ff01ba)) (q (w 0x132c24684990966 0x8a40c783e30992 0x1d8c14d80eb02be 0x18c150823b0336) (w 0x44c11784ed03e6 0x76414640dd83ae 0x13b40f981ff01ba 0x57434640dd8362))) (q (q (w 0x8ee27681d70722 0x9c61d5827504e1 0x38213ac375057d 0xb0c32382bf0466) (w 0x9c413a8415081a 0x37411d813503b2 0x7cc0cd84ed03fe 0x86c2e0406380c6)) (q (w 0x138c0cb40dd8aca 0x19241f180e1828e 0x19442e14197858e 0x1840cf81970786) (w 0x86c2b985bd04ce 0x7ec0b8825f09da 0xd4c255827702be 0x66c3b180eb03ae))))) (q (q (q (q (w 0x159a11dc0630a92 0x65c0cf83c30ca2 0x5c412f84ed09f6 0x12ac13b815f03f6) (w 0x1d8c07581d706a6 0x152c03185490336 0x15aa0cbc23b0ac2 0xeec0d6837907f2)) (q (w 0x10642b3816303d6 0x7cc27683c10786 0x75c1a984a509aa 0x15240cd876301d6) (w 0xf8a11dc23b00c6 0x61c11d82678e1a 0x9dc0cb8061022a 0x1d8c16383530956))) (q (q (w 0x57c07281f30336 0x65e031854901d6 0x13b40eb82150451 0xb4c37b421583e6) (w 0x67c08a84fb088e 0x1d8c2768215031e 0x15240af80e50336 0xb4c37c421580c6)) (q (w 0x8ee0c7819f0a06 0x7cc08a81870451 0x86c11d815f01ca 0x1d8c0318549042a) (w 0x9c607584ed0336 0x19141f180e107bd 0x58c2e183b304f2 0x9c4030818902b2)))) (q (q (q (w 0x1294255867504ee 0x57c0fd817104be 0x86c11d85bd0ae6 0x3ac0318549042a) (w 0x75c276819b0ec6 0x146a070c1970362 0x140c08781718ade 0x3841b4836b05a6)) (q (w 0x66c3b182150436 0x18e031854901d6 0x3862b3821b0b85 0x58c334828f038d) (w 0x18c1e083c301c2 0x57c07281970362 0x1d8c27681d703e6 0x58c13540638336))) (q (q (w 0x13b41e083c301c2 0x3960cd876303ae 0x664075c69502f5 0x57e276819b082e) (w 0xb1c11781130a91 0x13b20cbc19b0ec6 0x57e0af82158312 0x3842f2837b0385)) (q (w 0x66c13687628387 0x13b40cf818f01ca 0xb1413e8486845f 0x63401482c10586) (w 0x7bc0e580db05ea 0xd0c2a481bd010a 0x66c3b1833d0692 0x63c0af80e500c6))))))))) (q (q (q (q (q (q (q (q (w 0x4d40eb8225044e 0x13b40ce81990722 0x8ee10a822f04ae 0x634160802905e9) (w 0x75c04281ef0d6e 0x9dc1f182c509da 0x89411d86b109de 0x66c3b18215031e)) (q (w 0x57c07080e500c6 0x8c0b6815a842b 0x9dc15d83b307c6 0x30405f866d0cea) (w 0x1ac424084e909de 0x1d8c12f80210686 0x65c07280630336 0x38410a81b10502))) (q (q (w 0x1cc40de423b82be 0x7bc2a480bb019a 0x1d8c0eb8205021a 0x57c07080630336) (w 0x19f2135c2150362 0x3c4077808d011e 0x31c004845284db 0x9c4038848a84e3)) (q (w 0x14c13680bb006e 0x44c08884fb0a2e 0xf7c1a981470a92 0x115c13b865b07c6) (w 0x1ac427984ef09e2 0x66c3b181d70042 0x57c07080e500c6 0x152c10a81b1032e)))) (q (q (q (w 0x9ac12b823b0ac2 0x22424540718aaa 0x6f40eb81f1066a 0x95c038833d0476) (w 0xbc213ac55504d6 0xf7c26484b302be 0x1d8c10a81b1032e 0x2ca13ec0e50336)) (q (w 0xfac1f1808d00d2 0x124c028844f04ee 0x27c2f78311092e 0xe741cf847d0ab6) (w 0x3940cd876304fa 0x152c10a81b1032e 0xd2c1a685510ac2 0x44428b811309f6))) (q (q (w 0x95c03883490a92 0xc542b2855504d6 0xcf41a4854906ee 0x36c17a801f00e2) (w 0x8ec0de827501b2 0x75c2aa826b04ae 0xb540af808680d3 0xb8411d81bd067a)) (q (w 0xd242a4811300d2 0x1554135825700e2 0xb3a034c19b042a 0x86c10a81b10226) (w 0x1bc1a9406980d2 0x95c03485490692 0x38410a81b104d6 0x18c0cd876302be))))) (q (q (q (q (w 0x1be32281b080d3 0xecc1a9836b04f2 0x13a427886750cb6 0x18c0cd87630d62) (w 0x58c070815901ca 0x1c627681d700d2 0x16dc19c809b098d 0x123433a83b304f2)) (q (w 0xb4c2b7836d094a 0x42406685030a36 0xcfc12b81bd0216 0x1d8c038833d0692) (w 0x3840ac80e50336 0x13b40eb806902c6 0xb5423f40718aa2 0xcf41a18377037a))) (q (q (w 0xb1408682570b7e 0x44c28182cb0362 0x66c3b180710a92 0x115c03380f0810f) (w 0x21c0afc6b109e6 0x58c07080630176 0x43412b84ed00d2 0x1d8c0eb81130a06)) (q (w 0x85603885490336 0x95417283130b6d 0xecc13c82bd0676 0x3ec2468675037a) (w 0x1ac40af84e9017a 0xb2c0d88215010e 0x18c0cd8763058a 0x58c070815901ca)))) (q (q (q (w 0x95c2a884ed00d2 0x15240898503021a 0x1702043c1d700e2 0x3ee2db8313071e) (w 0x6f20afc06501e1 0xb940af80bd0676 0x15442db809b01f6 0x44c281810d04ae)) (q (w 0xf7c13c81110a36 0x9dc1d883b307c6 0x13bc22b848d0cea 0x1d8c35884f309d2) (w 0x56407280630336 0x13b4034816301c2 0x21c0eb80710a92 0x10fc20185c6817b))) (q (q (w 0xc4c187826308fa 0x6540c985b70136 0x132427483e30842 0xecc25f867506b6) (w 0xcdc19a827905ca 0xd341a1834b037a 0x66c3b180bd067a 0x3840ac80e500c6)) (q (w 0x1544276806902c6 0x95c2de85730b62 0x146c0898503021a 0x75c03885490222) (w 0x12f435a409b810e 0x8a40e1818f0762 0x66c3b1874301ba 0x3840ae815901ca)))))) (q (q (q (q (q (w 0x21c2df84ed02c6 0x1a40eb809b03ce 0x58404d80d905ea 0x2f60eb84ed00d2) (w 0x115c13b815f07c5 0x1ca435884f309de 0x18c3b180bd037a 0x5741ea80e101ca)) (q (w 0x105c0cd84ed02c6 0x44c281810d04ae 0x2ec04380710a92 0x1a40eb809b03ce) (w 0x145c04e826c80e3 0x1524086811104ae 0x15842a5855506d6 0x27c2ad40878436))) (q (q (w 0xd242a481110a2e 0x2f6038821b0137 0x6f406cc0cd066d 0x95c0868549067e) (w 0x654043833d017a 0x196c1d983e304f2 0x13c422b867504ee 0x1d8c27984e909de)) (q (w 0x56407280630336 0x75c034816301c2 0x7b2043c07109da 0x6f40668337007e) (w 0x4341178549067e 0x1a40ae8161040a 0x1c410d81d709da 0x26c12b403f867a)))) (q (q (q (w 0x66c3b186b1007e 0x1a40b180e100c6 0x1c410d84ed03ae 0x145c04f860c807f) (w 0xb4c1d885490222 0xfc27480870cea 0x3940cd876300c2 0x1a40b180e102b2)) (q (w 0x1c410d84ed03ae 0x13cc22b80ee80c3 0xd2421d86b1015e 0x43c2a482570a2e) (w 0x18427d81130216 0x394031819b0ec6 0x75c034816301c2 0x186038821b09da))) (q (q (w 0x3cc1b582a50069 0x13cc27884570cb6 0x1ac418e831b015e 0x145c1a4843b013a) (w 0x42c087854904ae 0x18c0cd87630226 0x1a40b180e101ca 0x152c2aa84ed03ae)) (q (w 0x1cc038821b0ac2 0x1834070403580c2 0x17e140805e810f 0x27421a82710886) (w 0x152c2aa825f0042 0xf4038821b00e6 0xfc27486750766 0x3840728159006a))))) (q (q (q (q (w 0x13b40eb806902c6 0x111c2a4406180c2 0x86c0cd87630222 0x18428b407380e2) (w 0xfc278865b00e6 0xd6038821b006a 0x3cc036806b07c5 0xfe22a844d0162)) (q (w 0x13a433a805f0765 0x66c3b180630d62 0x58c07080e502b2 0x110c27681d700d2) (w 0x97c2a58555086a 0x1ad202fc0710436 0x12c0ca8285032e 0x17c13880f104da))) (q (q (w 0x155401083eb090a 0x9dc22a85610a96 0x13a433a83b309de 0x66c3b180630d62) (w 0x58c07080e502b2 0x13ec27681d700d2 0xf8a02fc0710436 0xa140cb806180ca)) (q (w 0x74c0ea843f090a 0x3cc01f80490096 0x152c02f808d0e36 0x9dc22a80350ac2) (w 0x13a433a83b309de 0x66c3b180630d62 0x58c07080e502b2 0x86c27d84ed00d2)))) (q (q (q (w 0x3c202fc1d700e2 0x1ad201ec03d008e 0x9dc078806500ce 0x66c3b186b109de) (w 0x13b4034816301c2 0x13ec0eb806308aa 0x11f2023c0710436 0x1d8c1688087062e)) (q (w 0x1842b085550336 0x2cc0e981d5087e 0x39c024804b007e 0x15842a5819b0ec6) (w 0xfe016844d0436 0xb441ef839d0ac9 0x1144063827f0482 0x6540c9843d024e))) (q (q (w 0x15540cd87630042 0x6c2024c5610a96 0x1ad416280ed057e 0x3cc048808f0092) (w 0x17c0018047007e 0x1c410d84fb007a 0x13bc13b8455006a 0x19d41d982790762)) (q (w 0x1d8c03186b109d2 0x38407281590336 0x13b40eb806902c6 0xdac1a9806e8007) (w 0x66c3b181130a92 0x43437a8548807b 0xf427d800304ae 0x13a433a83b304f2))))))) (q (q (q (q (q (q (w 0x18c0cd87630d62 0x58c070815901ca 0x86c27681d700d2 0x139c114400380e2) (w 0x1a40ae8205045e 0x1c410d81d709da 0xffc14e8414807b 0x8a40ff818f090e)) (q (w 0x136c20a403f858a 0xaa414b82d90602 0x79c1c88335066e 0x1d8c273803f0402) (w 0x58407280630336 0x13b4034815d02c6 0xb54038821b0ac6 0xc5401fc37703ae))) (q (q (w 0x79c2648266808f 0x6c43578675032e 0x9e414482e50766 0xc8c2ad82b7061e) (w 0x139c01f837505de 0x44c16a804d008e 0xd241a18549037a 0x1d8c24a8003067a)) (q (w 0x3840b0815901ca 0x1a40b1815d07aa 0x105c0cd84ed03ae 0xd4038821b0ac6) (w 0xfa001c03d04ae 0x1c410d85630a12 0x152401ac1bd05aa 0x9e419e83490686)))) (q (q (q (w 0x130c27883b30d62 0x1d8c01e82570006 0x56407280630336 0x75c034816301c2) (w 0xd0c01a400389da 0xecc13c810d04ae 0xcf40ac84a50cea 0x129c2f686b101ca)) (q (w 0x1a40b180e10006 0x1d8c03184ed03ae 0x36412b40358336 0x152419f8349037a) (w 0x1ac413c833d006a 0x129c33a85ed0766 0x66c3b18003094a 0x3840ac80e500c6))) (q (q (w 0x13b40eb806902c6 0x129c1a4803a8007 0x424039854904ae 0x86c00185170222) (w 0x1a40b180e100e2 0x13b40cd876300c6 0x1a1435a400383ae 0x4c40e440358d62)) (q (w 0xec1ec872c8077 0x89c111856d0ca2 0x154c2768003029a 0xbcc218403b8042) (w 0xfe19881c6807b 0x7bc21680f5053e 0x81c0a681cb0eae 0xd740ce84d30722))))) (q (q (q (q (w 0x842a980030ada 0x1d5c0b184ed0076 0x134c0ce83910816 0x5342b6820706ba) (w 0x842a984ed0006 0x5f41dd403b8076 0xbb425b404782f6 0x13602282be8093)) (q (w 0x17e00c800f023d 0x6400a800f0afd 0xf4416f40618c02 0x15fa031c3ef07e6) (w 0xf3411c82bd00b2 0x6c00b82330022 0x742158597046a 0x7600880170036))) (q (q (w 0x11c2024c37b0091 0x1e407f4065836e 0x3443a380d1039a 0x19400680130032) (w 0x11438c406588ea 0x111406b81690026 0xc141b0811500ca 0x194080819a80cb)) (q (w 0x10542fc82ef085a 0xe2c1e683d107d2 0x1b64335801d0856 0x7611481a30352) (w 0x3c08f81eb0e45 0x2ac09b8019002a 0x1b6400e838d0816 0x1c4200ec2290346)))) (q (q (q (w 0x834103820f0042 0x120c0a04065803a 0x3439b803302ae 0x37c04540338026) (w 0xb7408280a70d8a 0x94c18382fd0066 0x10a420a82730bf2 0xfcc0d9842707a2)) (q (w 0x834108820707de 0x741d48737025e 0xce00d8065034e 0x19e20a832500c5) (w 0x19c034c4270d95 0x69c00e8211022a 0xff2033c0650752 0x160c1bd80a1035e))) (q (q (w 0x179c2ba846708c2 0x4400b85f50af2 0xc841eb85f90a9a 0x109c2148415062a) (w 0x19c1f982d707de 0x83c1038209022a 0x7439b812f0422 0x1941d48033034e)) (q (w 0x3fc2c482c28023 0x2c219401781c6 0x29407f4017802e 0x5e00b82990086) (w 0xd1c12d84bb074d 0x12d41368311072a 0x131425f845706b6 0xdec09c809f075e)))))) (q (q (q (q (q (w 0x176c28285d10a3a 0x172c29c85af0baa 0x17742f085770bae 0x62400f84750042) (w 0x9e40b581290176 0x5c1998671066a 0xc9c12282f905fa 0x109c2148415062a)) (q (w 0xb5c16d83ef0782 0x81c0f983dd07e6 0x1cdc0a18211041e 0xea400881030066) (w 0x4603281a7003a 0x1a420a827300c5 0xea40d3801d0022 0x4140cd401180ca))) (q (q (w 0xdd420a40118022 0x441f783f3084e 0x7403281a70752 0x47c1fb84ce8023) (w 0x640078137023a 0x7641c583d3002a 0xfba00bc01103ba 0x10442078017027a)) (q (w 0x1b9438240118022 0x1a9200bc09f0632 0x11c0c4401982c6 0x6240ac83b2803b) (w 0x1ac41a4853e803f 0x1742019c1f3040a 0x6fc33540638042 0xb641bb40658382)))) (q (q (q (w 0x191c38a82be80cf 0x1ae0ae82b280d3 0xba2036c33f0845 0xb1c289406f8ca2) (w 0x1722038c7350a16 0xe001803b0436 0x5609b801500bd 0x17e1dc82350515)) (q (w 0x1ce1a986c10c91 0x21e163870306a5 0x22e21b84510189 0xf0c302409b80ee) (w 0x5fc15940a18c06 0xf3c02f40a587de 0x5d400a405f84a6 0x4b409881aa814f))) (q (q (w 0x2f600a869a815f 0x31629e83490c0d 0x1092063c3190a4d 0xd52066c6070142) (w 0x1c2c3ab40d9841a 0x37e0fc85d281bb 0x183a070c17d0355 0xc642e840e5891e)) (q (w 0xaac38740e78a3a 0x3be010845a81db 0x1fa078c021043d 0x46411e407f8102) (w 0x4263a784ec81f7 0x3ca01fc03f03dd 0x9342c640f3811e 0x42e3a0823705fe))))) (q (q (q (q (w 0x1892055c0ab0179 0xdec1fe40bd8786 0x174c1a18538821b 0x80410184a2821f) (w 0x197c1ab411188ea 0x30e061834106a6 0x1b619f84eb00d9 0x1282089c3410921)) (q (w 0x7a06dc01301b6 0x439c411d8cea 0x4a604080fe8003 0x2d209cc69d046d) (w 0x2f431340b5811e 0x4f612386fa817b 0x26a050c0a1083d 0xcac1ab803700a6))) (q (q (w 0xb241b584a50932 0x6ea01bc0570502 0x2f4315400f801e 0xad4155866880af) (w 0x7740ec871e8137 0x5360ec868c8283 0x5020abc35d040e 0x5741ae82070cca)) (q (w 0x34c0ef415782ae 0xa8c2e6831081a7 0xaac14a415f8632 0x5a400580ac82f7) (w 0x5f60408398815b 0x59c0b4804501b5 0x46408d83b481b7 0x5fe19f836882cf)))) (q (q (q (w 0x16020cbc68702d1 0x6d20d3c2010406 0x102c3ab41a98112 0x1ad436086f48357) (w 0x16040d586150692 0x63c0ce86610332 0x183c0c083dd03c2 0x143416981010a7e)) (q (w 0x156c0838609020a 0x5740a641af8436 0x8a40ff81d90b02 0x1d340d780630e9a) (w 0x1bd20d7c0630b6e 0xcc1a484f10cb6 0x18240d782070c2a 0x414083853f0a1a))) (q (q (w 0x18c10d855b0202 0x3aa019c60f0b6e 0x6be10b8163040e 0x3ae0b1821701d5) (w 0x18c1ee874d0066 0x4f401486ea8363 0xfc0bd8107031a 0x1a5c1df85e70662)) (q (w 0x36407a809b0d2a 0x624346819f0362 0x6bc23681eb010a 0x1d341ee803302c6) (w 0x7fc00a403380c6 0x560ae8757038a 0x184204dc1310355 0x8a20d5c0330022)))))))) (q (q (q (q (q (q (w 0x5741748141034e 0x6240d0860b02c6 0xcc30880630342 0x7aa019c74d0356) (w 0x622020c1ed0082 0xfd4371406380d6 0xcc18c828706d2 0x3fc04a80a30a36)) (q (w 0x9e42dd833d0b8e 0x1140ac85c30662 0x28e081867e80d7 0x194c0e780250241) (w 0x65c03280dc8243 0xf3405740dd8262 0xd7421580dd0242 0x16cc33b81b50de6))) (q (q (w 0x81c0f680810276 0x3762d08590815f 0x2bc02281610586 0x4ec0f680810b12) (w 0x40c0828503040e 0x1d0403286ea815f 0x1963618131032e 0x194090828f01b9)) (q (w 0x1b0c34783630492 0xc3c2dc82e50676 0x6d42c480330922 0x140c04a85b30102) (w 0x129433f848d020a 0xd2428d856f0546 0x40429b81070b76 0x171c08180af0b92)))) (q (q (q (w 0x16d434c806a80cb 0x95412e833b0d1e 0xc442e085b905ca 0x108c2db8491061e) (w 0x25403281ed03e6 0x17b4252848d0692 0x146c2b782a3094e 0x14dc08385bb0206)) (q (w 0x2bc2e485c70202 0x7c40be81ee80cb 0x1c12032c0ff00ca 0x1ae18c836d0b9a) (w 0x2c04ac10101c5 0x40c2c440af801a 0x1a743a040dd81fe 0x19bc1b340e38216))) (q (q (w 0x7f421c416188e6 0x27c035417d83f6 0x174c2ea851d0bc2 0x8c41d785f2832f) (w 0x86c01d41a7845a 0x5960b2872a8357 0x16720d7c3050ddd 0x166c2d385a5021a)) (q (w 0x524313410d8b56 0x1b041b5414980e2 0x164c15787448363 0x27c0af41b38042) (w 0x4140d0806882bf 0xd3c2bc80290316 0xccc06a80d10bb2 0x1af4010833b055e))))) (q (q (q (q (w 0x1d7a06ac6470586 0x40c2ea851d01ce 0x9540108033020e 0x6d406b80dc836b) (w 0xb1416180d50d3a 0x27c18840d5857e 0x123401980dd8632 0x175428e836b094a)) (q (w 0x404083810301be 0xb1416182550042 0x37e01d80d5057e 0x14ba0dac02704c1) (w 0x374294852b0d6a 0x1294255848d04ee 0x1a4217844106d6 0x79c0c781a10472))) (q (q (w 0xcc0c6818b0ca6 0x199c06787130052 0x191c35e81b501fe 0xafc16282c304aa) (w 0x41c080810501aa 0x7320dac03b0206 0x110431580570dc2 0x1334313842f0126)) (q (w 0x8e4053862500d2 0x63c0d0819d044e 0x62c32981e703d2 0x33c2c38029031a) (w 0xafc16282c30042 0x18840818101020a 0x5041144057820e 0x6240a7815d00d3)))) (q (q (q (w 0x2660908098814f 0x15c07f80270cfe 0x35406f8103036a 0x15e01d86bd0586) (w 0x3560a784db00c5 0x1a3c1b1865d099a 0x48416084ad0552 0x1af432e40df8d7a)) (q (w 0x541b1868e829f 0x68426681ed0272 0x4840c684ad0552 0x1acc01386890eca) (w 0x41435e814f0016 0x2e07e81070202 0x62c33987650c85 0x92c12782e2804f))) (q (q (w 0x8940a7800b0d12 0x41c08280270342 0x57c30f400b81fa 0x262013c5410a42) (w 0x37a04cc6bd01fa 0xd8c124825104c2 0x81c04c82890d3e 0x4c041807f044a)) (q (w 0x41407e800b001a 0x14aa005c1070202 0x129406e84f70dea 0xcbc24e849906b6) (w 0xd643144027804e 0x9c2918617013e 0xa6415684af0882 0x62c32981a101da)))))) (q (q (q (q (q (w 0x9e412a80290066 0x36402340278176 0x58c0f586950dfe 0xb8c125813d0342) (w 0x58c0c481a1044a 0x9c16084ad0552 0x199c06b80cf0e26 0x41c081800b01fe)) (q (w 0x2e35e81050202 0xa4c2bc80af0d65 0x2a2013c021051e 0x1b6c05d80ff0d66) (w 0xb4c29c82790ba6 0x8428285df0baa 0x39c1a4836e808f 0xa2417b842f0bc6))) (q (q (w 0x14e42ea82d3008e 0x4040838103044a 0x6842ef8199031e 0x9c2ee819f0a0a) (w 0x942bc40838042 0x2660cb8032804b 0x41c08185d505a6 0x634022837d051e)) (q (w 0x14140d085df0106 0x174a041c021033e 0x8405d80d10db6 0xcc23181968153) (w 0x41c2ea82d30206 0x14140d085df0106 0x26a041c021033e 0xd841b182550d32)))) (q (q (q (w 0x734019830901ba 0x3fc246808100f2 0x1bd4054851d094a 0x40c113822505a6) (w 0x41c08085d50a72 0x177c2ec81f504f2 0x840cf85050342 0x1e604182ab067a)) (q (w 0xa3c14880250d05 0x1a2408f40258042 0x11c171818d009a 0x4040818025027a) (w 0x68435e810701fe 0x1e404182ab033e 0xcc40218094804b 0x960418079004a))) (q (q (w 0x19d41da837b0bc1 0x178c1a4836b094a 0x17541628539085e 0x41c2ed82c10202) (w 0xa40bc817701da 0x15e42ee816b0d66 0x62c13c8021004e 0x940c4804502b2)) (q (w 0x177c03a83f2804f 0x10e16282d30582 0x4ac0b5828f032d 0xcc0228021027e) (w 0x41408185050086 0x9c00681070baa 0x2c012818b0312 0x2e01d802100ae))))) (q (q (q (q (w 0x59422286950a9d 0x6c435a400d82c6 0x26c012c607018a 0x6740cc822500c2) (w 0x9e3018605031e 0xbec2fd8017080d 0xcc0ae84e5088a 0x11640ec84dd00c2)) (q (w 0x7cc0fd822903fe 0x12342f680cd0142 0x6540c984a5094e 0x181c062802506d6) (w 0x17fc301802702ae 0x142c2be80210b9e 0x40c28f81010a7a 0x17f408280710c0a))) (q (q (w 0x19442e74025820e 0x89400640278042 0x842e78025004e 0x9617480a6801b) (w 0x173c0d086010022 0x684328800d0042 0x8400585cf001a 0xea41f9400b8076)) (q (w 0xea41f7400d8222 0x129c2f684250782 0x44400682c506d6 0x361a4821903e6) (w 0xc640af864d0289 0x2ec06b80330b3a 0x146400682290212 0x167c080853502e6)))) (q (q (w 0x8640108593020e 0x9e24885aa801b 0x27c27282e50366 0x12341a481730a32) (w 0x40429a82a3094a 0x10e10c81070b3e 0x10c14780270b39 0xcc04f85ad0692)) (w 0x40429a81070b3e 0xc6410c81730a32 0x167c0b985190066 0x9e0088219020e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(1,2064542),(4,14794586003383372562438),(5,96212502372382),(6,72845418376557126130573367),(7,8412589094907057373352),(8,2072817),(10,5132043911673302609323570727608491),(11,284755528881373902947058376729),(12,129205167055017),(14,9298240006267967234218),(15,13356235439114648641610),(16,59),(18,76171219020332835691430063),(19,8892389103251567665207),(21,7600959369563341914247),(24,16175112368),(25,86),(26,37783101309053563100954672),(27,17780392065163277217908578819422519313),(29,1294366),(30,963152110539021030930667094022),(31,66800641758581733673123996),(32,8633923006042299809964),(36,284758551638698843234070356047),(42,113260302041135),(45,4169450606599229603919),(46,163421989087109479419942617094),(47,626468692683038006252437831874),(49,76171219020335034714685615),(50,102815008768054),(51,68917073743777711762563266),(52,1026924080946077868),(53,34760196392146288641253398),(54,4612208489316584456252),(55,9298244483475960094889),(57,4169450606599229636687),(63,103366643605651),(66,103366643761299),(67,4169432588352093806640),(69,1338782645162543749576811622776838),(76,67707889516588470091857975),(81,10671546507),(82,9298244509318241558704),(83,1026923531190263976),(85,9335079424828491792552),(86,1053956123936522411),(90,84628054252211733247762454),(94,8855491120847081283680),(97,34156102444244244965580829),(99,684603224963620951),(101,34155954870290006558760982),(105,1058448728715944075),(106,623994626214566591084444909743),(108,139102986346675),(109,1053962721006289067),(110,12618009843414642122777),(112,8855504605810728960144),(113,8634062628074833526922),(114,1053965468308422745),(115,837753100084912186),(117,1135039063264813231),(118,128657693171867),(119,219905949810718),(120,213858635857950),(121,85837127663793350608363532),(125,247606446115881703097323814922),(132,846779546699415706),(133,8634062628074497917066),(134,70730204011546661114724374),(135,8043618171438351753274),(137,34760196392146838866862102),(139,386607293668238145668766643469147292467217),(142,15237803334633022906442),(143,873792345753075846),(145,1135039062526509102),(147,14905419600110310195234),(148,98416962257043),(155,107214464712872),(157,139100771664026),(158,1008927827197239452),(160,1026922431678636204),(164,1080987069696835665),(166,103366643884202),(171,139100771713199),(173,163425616307353245215308726278),(176,2170472872558667260139255592779855),(179,199018785882147),(180,1053937981860438154),(181,1053944578930204810),(184,83569393999926),(185,1425561),(189,995415378242396298),(190,117270416639030957860732957),(191,1585335794821455960),(195,1515673),(200,4169450602750334590993),(205,1974430),(211,199027308986435),(212,14161445043),(213,1294391),(215,626471412618535671879473528988),(217,7748542333750923182126),(231,1058448728716075162),(235,1523870),(237,103915661418669),(250,125356406612143),(251,1914160141344309296),(261,1139513522142945450),(265,13355924648408021327914),(267,12550791341),(272,1062978719843836079),(284,130307833077937),(300,95664021905454),(311,139100771713193),(315,3481969),(323,3579082729849721864214),(331,1053955576194228362),(339,128452353245149422426865676),(343,986403780672577695),(344,76473265980763713637466300),(345,9298244509318241452204),(358,102816485294234),(371,14942159955973048975366),(375,1026944424662892738),(425,1585329197751697487),(427,12765628834750780792858),(429,3449175),(430,139100771778736),(447,29922832695026112912244742),(449,2535581007851665260734022372622370),(456,98967590600862),(466,1621353597059530792),(467,1621357445551554600),(501,15089733908562725388294),(512,4169450602750334599185),(515,1675403390463148084),(521,3579078226249758515226),(536,14351864145614343323654),(538,14499438098204019736582),(540,14315123789751604543522),(541,4612172460519363936285),(543,15089887040847405711394),(544,1135030266030686301),(546,986391685037899935),(551,3547417),(555,3547421),(566,1058449279075868826),(571,102816082509963),(572,2028448957264014187361744988487686),(574,15052993570294320398402),(580,34156139369251542462447686),(582,3383639),(588,3383643),(599,139104060407995),(608,3481963),(614,1080987070167130256),(616,1008889887065841751),(621,15637799081),(624,3579082731499056414794),(626,12618009843415447429145),(630,1425566),(634,279807093823638639888784769041),(639,990912328102273183),(695,53332287078425),(701,12618036865563303231567),(711,1135006073687965820),(756,31133418919791602235465750),(758,3416445),(794,139100771729562),(795,119853613244499),(801,752181411381821518),(803,13893189833),(805,139102986395829),(807,120408201453623),(808,129205167063215),(809,129205167055014),(811,139104596893867),(812,309519165923789313520106438673),(818,16980418748),(819,102815008735371),(821,132503769120943),(822,3383631),(825,102816149790859),(826,3383659),(829,3122240455364105195389349438561857214248787978),(832,102816686645419),(835,87421510418571),(838,103366643843242),(841,10671570967),(842,227),(843,129207784136843),(845,139100771729578),(849,102816082665626),(852,139104597278907),(853,139104597409979),(858,13577366650333239574576),(860,96768768565387),(867,986391685037965471),(868,783709903885025303),(874,3579064711052628934726),(875,15100919854),(877,3579078221851175133210),(883,29319845722928921377816598),(884,12349472829),(886,102816283877533),(887,76473561110659443088392348),(889,16443138194),(890,1585329197751697425),(895,68915929865480813361356946),(896,84628054112583101765001223),(900,1080994218401956011),(909,85837127803408787347546131),(919,34760196392146838866862106),(921,32342344752912628822786065),(925,12322906976431257542726),(926,102265252479034),(927,102265252167696),(928,8634062630277010899082),(930,14631157850),(932,15033811040),(933,16107552880),(937,11678122000),(939,9335151511563211866284),(942,1058470170803527855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1864278,get4 s1864278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1864278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xb943a2828f0365 0xcc2d584e5002e 0x146437a84a5091a 0x9c2d482d302e6) (w 0x41c2cf81050a02 0xa3c27f40278432 0x9c19e83410e8a 0x41c2cf81010a6a)) (q (w 0x9e10c80210b26 0x27c18c84450219 0x10401980ad035a 0x68c2cf81730a32) (w 0x16b40068027044a 0x8642c981070246 0x3610c85990042 0x10e08382590b3d))) (q (q (w 0x111406d81090d01 0x16ac08987450c9e 0x81c0218033013e 0x14d42cf8027001a) (w 0x5cc28c8101020e 0x86400585930b32 0x14d2005c03b0042 0x164c05d80c90e5e)) (q (w 0x1942d7400d8042 0x9e01d800b0042 0x15bc2db872f0b8d 0x9c05d80d70b72) (w 0x41c08085bb0a6e 0x8408185af0a36 0xfa005c00b0076 0x1a6c09d80d901ea)))) (q (q (q (w 0x6140344027840e 0xefc3ab403b840e 0x1bfc0e28695004e 0xec34d80850312) (w 0xc10b82070336 0xafc11c82b08077 0xab4384403f8c8e 0x7b401f80ed095e)) (q (w 0x1d5c0c581f5038a 0x634103821702c6 0xc2df819b0076 0x16bc10e859101f2) (w 0x16d410d85b30042 0x82a005c00b0436 0x1ccc005403b8262 0x10e02184ec807f))) (q (q (w 0x2a022c4f50015 0x32c00540478bd2 0x3e09b800e809b 0x52000c0050001) (w 0x1c000400582c6 0x81c33280aa8003 0x560118430800f 0x194c06780290c85)) (q (w 0x170404f85268053 0x18ea02bc57b061e 0x18613c8281077a 0x6aa032c3c307bd) (w 0x60c0ad4069820e 0x8c06080bf02da 0x1cec1ab83b30d6a 0x19b424c867504ee))))) (q (q (q (q (w 0xf0c1a984a50956 0xae428385130292 0x30c140850f0692 0x172038c50f0a26) (w 0x1294336873b0046 0x1b6c1b580c1017e 0x474252405d8502 0xc6428640758502)) (q (w 0xfc41e0807506d2 0x40c27b805d058a 0x1d4c001821b0342 0x13f428385030432) (w 0x1c42878349082e 0x41c10d84fa80bb 0x188a02ec50300ba 0xd6c0058057018e))) (q (q (w 0x40c220832b093a 0xc19481070202 0x49a02bc2ed082e 0xe741cf847d080a) (w 0x41402c875280e3 0x1d620b80030016 0x146401980170b55 0x1d4c16480750b22)) (q (w 0x40408287490882 0xc1948173020e 0xa1a03ac00b082e 0x18dc03cc319013e) (w 0xca42e081030a4e 0xcc19f84170006 0x39c04f86e68103 0xb2408180210a3a)))) (q (q (q (w 0x16bc19f84170006 0x204019825d0042 0xc010873f0016 0x1a5400e4081882e) (w 0x760b186510342 0x20603a84170102 0x8403a801d0e79 0x7620b80030102)) (q (w 0x20620b81070005 0x58429c82c900b9 0x2c2ed8101020a 0xcfc019801d0bba) (w 0x61c04085d501ce 0x20620b80030042 0xb1c2d781030131 0xc005832906ca))) (q (q (w 0xc39e8021082e 0x19aa041c021082e 0x20c2ef81a1014a 0x7403a8021082e) (w 0x1ae434340838102 0x6240ed810302d6 0x1752042c1a10cd6 0x404087810700e6)) (q (w 0xe6c04285df0786 0x2c19480810106 0x177403a84170006 0xcba040c021003a) (w 0x12640ad832b00ee 0x5bc264805300a2 0xa0401a86b5008a 0x189405e850f0bd6)))))) (q (q (q (q (q (w 0x7403a81810042 0x52419481010882 0x2c15c810507ba 0xd620b8003020e) (w 0x14404b809108f1 0xbc1d180b70172 0xca022c3810002 0x14a42e1863b002e)) (q (w 0x12ac13b86b50206 0x404220803506d6 0xf740a4818f0652 0x41c00582b9020a) (w 0x5e00e84170006 0x22c0a381fb01f5 0x1094011803900ee 0x59c0d383b307c6))) (q (q (w 0x17b439d83570656 0x19b424c867504ee 0x8425284ab094e 0x7403a818101f2) (w 0x52419481010882 0x41c15c810507ba 0xa041c084170006 0x7a028c3c30016)) (q (w 0xa0400b80750982 0x2c200fc00b0786 0x5f4218809d005a 0x109403b80c101d2) (w 0x127c27783570656 0xd40ca801f0896 0x150c2dd85850bd6 0xf0c02883530a1e)))) (q (q (q (w 0x2c1c080e50502 0x11040818105003a 0x105c00181070202 0x1dc0ad402d8652) (w 0xcac1d980230072 0x126433a819306ae 0x1324115850f006a 0xf0c032848900e6)) (q (w 0x1d40c080210502 0x52419481010882 0x2c15c810507ba 0xe620b8003020e) (w 0x41c081801d01ca 0x1092032c4170006 0xf0c00f84ef0dd2 0x19401680e503a2))) (q (q (w 0x4042208103003a 0xca420b8003020e 0x14401c402d802e 0x74291852906d6) (w 0xca408084410206 0xae408283dd0292 0x105c00181070016 0x10c404e870080cb)) (q (w 0x304074817d00e7 0xcac212814700ee 0x16142f5803506ae 0x13bc28785430b76) (w 0x7c1a9844b093e 0x2c14083c300a2 0x41c0808441020a 0xb419484170006))))) (q (q (q (q (w 0x5200fc38100ca 0x1b5427080770182 0xf200ac00b0db6 0x137c17d840700a6) (w 0x2fc0748072806b 0x5414180350826 0x7ec0a38439087e 0x10ec200841f03fa)) (q (w 0x2c15c83dd0292 0x170c1c08065005a 0x12c422785f30b16 0x151437a84a70bda) (w 0x7c31281050a22 0x41c0808441003a 0x5619484170006 0x2e403882690749))) (q (q (w 0x5f40e9808f00da 0xb9c1f584b90872 0xd61c084350862 0x2cc17582690705) (w 0x23404b832d03f6 0x19401680bf0e36 0x113c2f9858b0b86 0x129424c84b108ae)) (q (w 0x41428885450dea 0x110400e801f0c4a 0x105c00181070202 0x1b6a01ec0150652) (w 0x14600582830182 0x170c016803d0069 0xf2422785f30b16 0x12c400a8053078e)))) (q (q (q (w 0x144419484410dea 0x1514312805100ca 0x52400e8101003e 0x2c15c810507ba) (w 0xd620b8003020e 0xf1c01a81d50089 0x1bd4258844f002a 0x17cc2a286250a22)) (q (w 0x7400f85c30b16 0x41419481010882 0x105c00181070016 0x45a00ac065005a) (w 0x10c421c817d011e 0x6000867b012e 0x7cc38d80530861 0x7440e984390452))) (q (q (w 0x65422784570002 0x21c25883c9078e 0x144437a805b00a2 0x17cc31685450c4a) (w 0x5401c85c30b16 0x52400b8065005a 0x7400582b907ba 0x41c0808441020a)) (q (w 0x619484170006 0x18bc0e880d50cd5 0x27c01940158342 0x144431c80150cf6) (w 0x5600181050c5a 0xdfc26d81b9001d 0xecc10982b3078a 0xc40c4815902ba))))))) (q (q (q (q (q (q (w 0x7403a84170342 0x5e00582810102 0x10e434981d30169 0x18c40be843b078a) (w 0x2ec05f8431002e 0x5439d83570046 0x7403a800b00a2 0xc08381010882)) (q (w 0x113c0008329082e 0x19d424c866d0962 0x56040817f094a 0x74005805d0a21) (w 0x7e20b8003020a 0x1cec011871b002d 0x16f42e285c302fa 0x19b433a801501e2))) (q (q (w 0x5fc25884a508ae 0x7403a818101f2 0xc08381010882 0x1440008329082e) (w 0x56005801f0592 0x3ca00bc3190065 0xf2c218843902fa 0x1b5415380bf0046)) (q (w 0x8fc13d804b0db6 0x115c2558051002a 0xb2400b836b0962 0x404220800b003e) (w 0x105c0018329020e 0x46c109858a802b 0x1cec2f9402d8232 0xb400a80318456)))) (q (q (q (w 0xdac252866d0cea 0x74005801f0592 0xc08381010882 0x151200ac329082e) (w 0x14cc29d84f9006e 0x1a4c0ea80b6806b 0x2ec05f800901de 0x2c39d83570046)) (q (w 0x29a004c12501f2 0x2431786390342 0x14401781430302 0x113c0108105006a) (w 0x129424c866d0962 0x110400582c906d6 0xca400181070202 0x5c252866d0062))) (q (q (w 0x7c00a82c906d6 0x1d40058021006a 0x4042208105003a 0x105c0018081020e) (w 0x15a00ac0010652 0x41c08084410092 0xa0419484170006 0x7431286290016)) (q (w 0x105c0018107002a 0x68401240158066 0x1d400a85250a56 0xc0408103003a) (w 0x18a00ac001082e 0xbc0044023882e 0x99421a84b9074e 0x1cec00b8053017e))))) (q (q (q (q (w 0x17dc31c852b007e 0x408180750302 0x12c42278051002a 0x19d401684990cda) (w 0x7c164836b094a 0x11040108105006a 0x105c00181070202 0x26005801d0652)) (q (w 0x1d400481a10045 0x541cd8081003a 0x189c0d080628013 0x400a839b0012) (w 0x1d400e8081020e 0x1962004c4170006 0xd2431d861309a2 0x48c3148515039e))) (q (q (w 0x8640348103020a 0xc37685c70a8e 0x7b40f983dd0c7e 0x7b410380210bc2) (w 0x16aa00ac0210bc2 0x78c2e380050432 0x842f083dd0c66 0x842f0813b002a)) (q (w 0x1d04044810a800b 0x8642d580eb08ee 0x18fc000861d0b8e 0x2c15c8015000a) (w 0x601085e107ba 0x1840c781f70955 0xd0436d82290dea 0x5242a385150c3a)))) (q (q (q (w 0x40408280d70c52 0x171c0a681ab00d2 0x2ec1ee800b0572 0x842f081e503d2) (w 0x58c34d40058002 0xfc004863b0c7e 0x18a42a385150c3a 0x40408285ab01ae)) (q (w 0x171c10c81ab00d2 0x178400080bb000a 0xfc31d40018042 0x2ec06b861d0ca2) (w 0x842f080690c52 0x41428a81010a8e 0x8642d581a10336 0x16000863d0b8e))) (q (q (w 0x1d0430982e500f1 0x18fc00483490c3a 0x19cc00281cf0c6a 0x18a429685470342) (w 0x1a408181010b56 0x842f085c70432 0x18f40cd800b0572 0x27c02340058002)) (q (w 0x5740a0866a802b 0x140d0863303c6 0x431e80210bc2 0x431e81a10312) (w 0x16ac10c85c68003 0x9c34640018002 0x81c002c1630eba 0x242904017820e)))))) (q (q (q (q (q (w 0xa4160401d8a5e 0x5ec37782b9099a 0x5c3ae80050662 0x81c23680f50d2e) (w 0x81c3ab86950d52 0x1c20581a1033e 0xea002c157033a 0x195a002c00502ba)) (q (w 0xec0ba8229081e 0x142764017840e 0xc2c03d8092803f 0x960ec81cc8047) (w 0x5440aa83050829 0x41c00386ef04de 0x7b43638023004a 0x6ba011c2070202))) (q (q (w 0xedc0838415055e 0x6a4137815102aa 0x1aac08080070d1a 0x9600882070eae) (w 0x6fc1ae810501c1 0x1aac0118025025a 0x7a409440238022 0xac08f40258de6)) (q (w 0xd8409e824300be 0x1b1c06980cf01fa 0x41c01281ed0082 0x1a34137814b02a6) (w 0x8c2058309000e 0x199434a801f0202 0x7e00b8005040e 0x1674021800d0b3d)))) (q (q (q (w 0x8640b88190801b 0x343a4874b0ea6 0x4401981070d8e 0x9bc0d283c10002) (w 0x1400b81ed000e 0x81c00f864b095e 0x452006c00509da 0x19c02a402381fe)) (q (w 0x8c08386d705de 0x5a41e7804f01ee 0x6c009807f00fa 0x69400686f303d2) (w 0x1024003868d04de 0x7c35484af0c96 0x5c00282070cca 0x169410c85c0801b))) (q (q (w 0x11c02c86c88027 0x4c08287530592 0x4e005819b0e92 0x1600281730019) (w 0x3630b80090c55 0x5e2dc80090b91 0xe0eb80050005 0x6e01080050bb5)) (q (w 0x16fa00fc0a30ccd 0xa5c27f402380d2 0xd8c30c8221003e 0x86408080090b46) (w 0x1c2df83910b1e 0x4cc0978387026a 0x8c1c58251049e 0x2c15c80210bb2))))) (q (q (q (q (w 0x29a004c00f000f 0xb340044007800e 0x260b180190d46 0xcc2ed825d01b9) (w 0xdac252848d0b5e 0xb242f185390692 0x2c28e85d50a0a 0x40c00881070202)) (q (w 0x3e0cd81050042 0x3c00281a100dd 0x1e0d0800f000e 0x5cc28c82190a35) (w 0xcc18c8012801f 0x3c083874902e6 0x2a003c19b000e 0x1d4c003812300b2))) (q (q (w 0x3e2768107020a 0x5242ea83190029 0x40c08281070a3a 0x1c00582b90036) (w 0x842d780330006 0x1342ed4005800a 0x177c08385d501ce 0x147404f8003000e)) (q (w 0x40c01085af0066 0xae407140118006 0x4400f80d70016 0xc06b80090006) (w 0x26002800f0022 0xc6403580470c35 0x5c00e800d013e 0x40c08381490012)))) (w 0xc0198005020a 0x4003800b0572 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h31 h55 h59 h61 h80 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s1864278 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1527 96),Z2971,Z4107⟩,⟨(R u65 Z446 65),Z1866,Z3656,(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z2151 98),Z3900,(R u96 (R u80 Z806 80) 96)⟩,⟨Z1129,(R u34 (R u18 Z2557 18) 34),(R Z3996 u107 107),Z1129⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1643 96),(R (R Z3199 u61 61) u64 64),Z4134⟩,⟨Z531,(R u34 Z1912 34),Z3739,Z531⟩,⟨(R u82 (R u65 Z864 65) 82),(R u124 Z2265 124),Z3930,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1217 96),Z2657,Z4026,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R Z1729 u2 2) 34),Z3335,(R u65 Z237 65)⟩,⟨Z627,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3806,Z627⟩,⟨(R (R Z969 u91 91) u115 115),Z2333,Z3951,(R (R Z969 u91 91) u115 115)⟩,⟨(R u82 Z1319 82),Z2753,(R (R Z4044 u91 91) u115 115),(R u82 Z1319 82)⟩⟩,⟨⟨Z353,(R (R Z1796 u107 107) u115 115),Z3495,Z353⟩,⟨Z668,Z2060,Z3854,Z668⟩,⟨Z1063,Z2377,Z3973,Z1063⟩,⟨Z1447,(R (R Z2881 u55 55) u64 64),(R Z4062 u121 121),Z1447⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1533,(R u124 Z3003 124),(R Z4115 u107 107)⟩,⟨(R u65 Z452 65),Z1880,Z3680,(R u65 Z452 65)⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z2160 98),Z3905,(R u96 (R u80 Z815 80) 96)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z4006 u115 115),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3223,(R Z4138 u121 121)⟩,⟨(R (R Z562 u91 91) u107 107),(R u98 Z1932 98),Z3760,(R (R Z562 u91 91) u107 107)⟩,⟨(R u82 Z901 82),Z2276,Z3935,(R u82 Z901 82)⟩,⟨(R u96 Z1228 96),(R u124 Z2691 124),Z4030,(R u96 Z1228 96)⟩⟩,⟨⟨Z261,(R u98 Z1736 98),Z3399,Z261⟩,⟨Z647,Z2020,Z3826,Z647⟩,⟨(R u18 Z985 18),Z2345,Z3960,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),Z2768,(R Z4049 u91 91),(R u82 Z1329 82)⟩⟩,⟨⟨(R u7 Z359 7),(R u34 Z1815 34),Z3524,(R u7 Z359 7)⟩,⟨Z677,Z2067,Z3873,Z677⟩,⟨Z1072,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3977,Z1072⟩,⟨Z1490,Z2898,Z4084,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1542 96),(R u124 (R u123 Z3106 123) 124),(R Z4120 u107 107)⟩,⟨Z472,Z1893,Z3719,Z472⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R Z2195 u47 47) u59 59),Z3913,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1192,Z2604,(R Z4017 u91 91),Z1192⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1669 1) 34),Z3317,Z4145⟩,⟨(R Z586 u16 16),(R u98 Z1942 98),Z3764,(R Z586 u16 16)⟩,⟨(R u82 Z910 82),Z2311,Z3940,(R u82 Z910 82)⟩,⟨Z1267,(R (R Z2722 u55 55) u61 61),(R Z4036 u91 91),Z1267⟩⟩,⟨⟨(R u7 Z304 7),(R u98 Z1742 98),Z3445,(R u7 Z304 7)⟩,⟨Z657,Z2030,Z3831,Z657⟩,⟨(R u82 Z1007 82),Z2357,(R Z3964 u91 91),(R u82 Z1007 82)⟩,⟨Z1394,Z2793,(R Z4054 u107 107),Z1394⟩⟩,⟨⟨Z406,(R u98 Z1828 98),Z3606,Z406⟩,⟨(R Z695 u16 16),Z2080,Z3878,(R Z695 u16 16)⟩,⟨(R u18 Z1087 18),(R u80 Z2474 80),Z3982,(R u18 Z1087 18)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R Z4092 u115 115),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 (R u31 Z1571 31) 63),Z3195,Z4126⟩,⟨Z516,Z1903,Z3733,Z516⟩,⟨(R u18 (R u1 Z836 1) 18),Z2230,Z3922,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 Z1210 96),(R (R Z2620 u55 55) u59 59),Z4022,(R u96 Z1210 96)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u98 (R u65 Z1695 65) 98),Z3323,Z4158⟩,⟨(R Z591 u16 16),Z1958,Z3794,(R Z591 u16 16)⟩,⟨Z935,(R Z2327 u125 125),Z3945,Z935⟩,⟨Z1288,(R (R Z2747 u119 119) u125 125),(R Z4040 u91 91),Z1288⟩⟩,⟨⟨(R u7 Z310 7),Z1752,Z3488,(R u7 Z310 7)⟩,⟨Z663,Z2042,Z3839,Z663⟩,⟨Z1023,Z2367,Z3969,Z1023⟩,⟨(R u124 (R u96 Z1433 96) 124),Z2804,Z4058,(R u124 (R u96 Z1433 96) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z1852,Z3632,(R u65 Z434 65)⟩,⟨Z724,Z2117,Z3896,Z724⟩,⟨(R u82 Z1109 82),Z2488,Z3986,(R u82 Z1109 82)⟩,⟨Z1510,(R (R Z2934 u59 59) u61 61),(R Z4098 u121 121),Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1528 96),Z2972,Z4109⟩,⟨(R u65 Z447 65),Z1867,Z3661,(R u65 Z447 65)⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z2152 98),(R Z3901 u91 91),(R u96 (R u80 Z809 80) 96)⟩,⟨(R u7 Z1132 7),(R u34 (R u18 Z2560 18) 34),Z3998,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 (R u80 Z1644 80) 96),(R (R Z3200 u61 61) u64 64),(R Z4135 u115 115)⟩,⟨Z539,(R u34 Z1916 34),Z3756,Z539⟩,⟨(R u82 (R u65 Z866 65) 82),(R u124 Z2266 124),Z3931,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1223 96),Z2666,Z4027,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1731 98),Z3384,(R u65 Z238 65)⟩,⟨Z628,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3808,Z628⟩,⟨Z970,Z2339,Z3952,Z970⟩,⟨(R u82 Z1322 82),Z2755,(R Z4045 u91 91),(R u82 Z1322 82)⟩⟩,⟨⟨(R u7 Z354 7),(R u34 Z1801 34),Z3496,(R u7 Z354 7)⟩,⟨Z669,Z2063,Z3861,Z669⟩,⟨Z1064,Z2381,Z3974,Z1064⟩,⟨Z1478,(R (R Z2883 u55 55) u64 64),Z4064,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1535,(R u124 Z3004 124),(R Z4117 u107 107)⟩,⟨Z455,Z1881,Z3706,Z455⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z2161 98),Z3906,(R u96 (R u80 Z817 80) 96)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),Z4007,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z139 u71 71),(R u34 (R u1 Z1663 1) 34),(R (R Z3225 u125 125) u128 128),Z4140⟩,⟨(R (R Z563 u91 91) u107 107),(R u98 Z1936 98),Z3761,(R (R Z563 u91 91) u107 107)⟩,⟨(R u82 Z906 82),(R (R Z2297 u47 47) u61 61),Z3936,(R u82 Z906 82)⟩,⟨Z1231,(R Z2696 u115 115),(R Z4031 u121 121),Z1231⟩⟩,⟨⟨Z262,(R u98 Z1737 98),Z3436,Z262⟩,⟨Z648,Z2021,Z3827,Z648⟩,⟨(R u82 Z997 82),Z2348,Z3961,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),Z2773,Z4051,(R u82 Z1332 82)⟩⟩,⟨⟨Z365,Z1824,Z3546,Z365⟩,⟨Z691,Z2071,Z3874,Z691⟩,⟨Z1074,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3978 u121 121),Z1074⟩,⟨(R (R Z1495 u95 95) u125 125),Z2901,Z4085,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 (R u31 Z1566 31) 63),(R u124 (R u123 Z3107 123) 124),(R (R Z4121 u107 107) u121 121)⟩,⟨(R Z507 u66 66),Z1894,Z3721,(R Z507 u66 66)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2196 u47 47) u59 59),Z3914,(R u96 (R u80 Z823 80) 96)⟩,⟨Z1198,(R (R Z2615 u55 55) u59 59),Z4018,Z1198⟩⟩,⟨⟨(R Z189 u66 66),(R u98 (R u65 Z1689 65) 98),Z3318,(R Z4148 u121 121)⟩,⟨(R Z587 u16 16),(R u98 Z1943 98),Z3784,(R Z587 u16 16)⟩,⟨(R u82 Z912 82),(R (R Z2323 u111 111) u125 125),Z3941,(R u82 Z912 82)⟩,⟨(R (R Z1283 u91 91) u121 121),(R (R Z2724 u55 55) u61 61),(R Z4037 u91 91),(R (R Z1283 u91 91) u121 121)⟩⟩,⟨⟨(R u7 Z307 7),(R u98 (R Z1745 u66 66) 98),Z3446,(R u7 Z307 7)⟩,⟨Z658,Z2031,Z3832,Z658⟩,⟨(R u82 Z1008 82),Z2361,Z3965,(R u82 Z1008 82)⟩,⟨Z1397,Z2794,Z4055,Z1397⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1836 98),Z3610,(R u1 Z417 1)⟩,⟨(R Z697 u16 16),Z2083,Z3879,(R Z697 u16 16)⟩,⟨(R u18 Z1089 18),(R u80 Z2476 80),(R Z3983 u91 91),(R u18 Z1089 18)⟩,⟨Z1500,(R (R Z2910 u119 119) u128 128),Z4093,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 (R u31 Z1572 31) 63),Z3196,(R Z4127 u115 115)⟩,⟨Z519,Z1905,Z3735,Z519⟩,⟨(R u18 (R u1 Z840 1) 18),Z2236,(R Z3923 u91 91),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1212,Z2647,(R Z4023 u107 107),Z1212⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u34 Z1719 34),Z3325,(R Z4159 u121 121)⟩,⟨Z618,(R (R Z1979 u47 47) u55 55),Z3799,Z618⟩,⟨Z938,(R (R Z2328 u111 111) u125 125),Z3947,Z938⟩,⟨(R u18 Z1305 18),(R (R Z2748 u119 119) u125 125),(R Z4041 u91 91),(R u18 Z1305 18)⟩⟩,⟨⟨(R u7 Z320 7),Z1754,Z3489,(R u7 Z320 7)⟩,⟨Z664,Z2043,Z3840,Z664⟩,⟨Z1044,Z2369,(R Z3970 u107 107),Z1044⟩,⟨(R u96 Z1437 96),Z2805,(R Z4059 u115 115),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z437 65),Z1854,Z3639,(R u65 Z437 65)⟩,⟨(R u31 Z736 31),(R u34 Z2125 34),Z3897,(R u31 Z736 31)⟩,⟨(R u82 Z1113 82),Z2499,Z3992,(R u82 Z1113 82)⟩,⟨Z1519,(R (R Z2935 u59 59) u61 61),Z4104,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z1529 96),Z2984,Z4110⟩,⟨(R u65 Z449 65),Z1874,Z3670,(R u65 Z449 65)⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z2154 98),Z3902,(R u96 (R u80 Z811 80) 96)⟩,⟨Z1156,(R u34 (R u18 Z2561 18) 34),Z3999,Z1156⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u80 Z1646 80) 96),(R (R Z3201 u61 61) u64 64),Z4136⟩,⟨Z543,(R u34 Z1918 34),Z3758,Z543⟩,⟨(R u18 Z885 18),(R u124 Z2269 124),Z3933,(R u18 Z885 18)⟩,⟨(R u96 Z1225 96),(R Z2671 u60 60),(R Z4028 u115 115),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1732 98),Z3385,(R u65 Z239 65)⟩,⟨Z639,Z2011,Z3809,Z639⟩,⟨(R u18 Z972 18),Z2342,Z3956,(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),Z2762,(R Z4046 u91 91),(R u82 Z1323 82)⟩⟩,⟨⟨(R u7 Z356 7),(R u34 Z1802 34),Z3500,(R u7 Z356 7)⟩,⟨Z671,Z2064,Z3866,Z671⟩,⟨Z1069,Z2435,(R Z3975 u115 115),Z1069⟩,⟨Z1479,(R (R Z2884 u55 55) u64 64),Z4080,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1539 96),(R u124 Z3007 124),(R (R Z4118 u107 107) u115 115)⟩,⟨Z460,Z1886,Z3716,Z460⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R Z2191 u47 47) u59 59),(R Z3907 u107 107),(R u96 (R u80 Z819 80) 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),(R Z4012 u121 121),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1666 1) 34),(R (R Z3226 u125 125) u128 128),Z4143⟩,⟨Z567,(R u98 Z1937 98),Z3762,Z567⟩,⟨(R u82 Z907 82),(R (R Z2299 u47 47) u61 61),(R Z3937 u121 121),(R u82 Z907 82)⟩,⟨Z1235,Z2700,Z4033,Z1235⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1739 98),Z3437,(R Z294 u66 66)⟩,⟨Z654,Z2025,Z3829,Z654⟩,⟨(R u82 Z998 82),Z2349,Z3962,(R u82 Z998 82)⟩,⟨Z1337,Z2781,Z4052,Z1337⟩⟩,⟨⟨Z366,(R u98 Z1826 98),Z3579,Z366⟩,⟨(R Z693 u16 16),Z2076,Z3875,(R Z693 u16 16)⟩,⟨(R u18 Z1077 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3980,(R u18 Z1077 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2904,Z4086,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 (R u31 Z1568 31) 63),(R (R u124 Z3123 124) u128 128),(R Z4123 u107 107)⟩,⟨Z512,Z1900,Z3722,Z512⟩,⟨(R u80 Z825 80),Z2223,(R Z3915 u121 121),(R u80 Z825 80)⟩,⟨Z1201,(R (R Z2616 u55 55) u59 59),Z4020,Z1201⟩⟩,⟨⟨(R u1 Z199 1),(R u98 (R u65 Z1692 65) 98),Z3319,Z4152⟩,⟨(R Z588 u16 16),(R u98 Z1948 98),Z3787,(R Z588 u16 16)⟩,⟨(R u82 Z914 82),(R (R Z2325 u111 111) u125 125),Z3943,(R u82 Z914 82)⟩,⟨(R (R Z1285 u91 91) u121 121),(R (R Z2726 u55 55) u61 61),(R Z4038 u91 91),(R (R Z1285 u91 91) u121 121)⟩⟩,⟨⟨(R u7 Z308 7),Z1746,Z3456,(R u7 Z308 7)⟩,⟨Z659,Z2039,Z3833,Z659⟩,⟨(R u82 Z1009 82),Z2363,Z3967,(R u82 Z1009 82)⟩,⟨Z1402,Z2801,Z4056,Z1402⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1837 98),Z3613,(R u1 Z421 1)⟩,⟨(R u80 Z701 80),Z2089,Z3881,(R u80 Z701 80)⟩,⟨(R u82 Z1103 82),(R u80 Z2479 80),(R Z3984 u91 91),(R u82 Z1103 82)⟩,⟨Z1506,Z2920,Z4094,Z1506⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 (R u31 Z1573 31) 63),Z3197,(R Z4130 u121 121)⟩,⟨Z520,(R u34 Z1910 34),Z3737,Z520⟩,⟨(R u82 (R u65 Z859 65) 82),Z2241,Z3924,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1213 96),Z2653,Z4024,(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1720 34),Z3327,(R Z4162 u121 121)⟩,⟨Z622,(R (R Z2005 u111 111) u119 119),Z3801,Z622⟩,⟨Z949,Z2329,Z3949,Z949⟩,⟨(R u18 Z1306 18),(R (R Z2750 u119 119) u125 125),(R Z4042 u91 91),(R u18 Z1306 18)⟩⟩,⟨⟨(R u7 Z321 7),Z1763,Z3491,(R u7 Z321 7)⟩,⟨Z666,Z2047,Z3847,Z666⟩,⟨Z1051,Z2374,Z3971,Z1051⟩,⟨(R u124 (R u96 Z1438 96) 124),Z2859,Z4060,(R u124 (R u96 Z1438 96) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z1855,Z3641,(R u65 Z440 65)⟩,⟨(R u80 Z751 80),(R u98 Z2145 98),Z3898,(R u80 Z751 80)⟩,⟨(R u82 Z1115 82),(R (R Z2538 u115 115) u121 121),Z3993,(R u82 Z1115 82)⟩,⟨Z1520,(R (R Z2938 u59 59) u61 61),Z4105,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z1530 96),(R Z2989 u60 60),Z4113⟩,⟨(R u65 Z450 65),Z1877,Z3675,(R u65 Z450 65)⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z2158 98),Z3904,(R u96 (R u80 Z813 80) 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),Z4000,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u80 Z1649 80) 96),Z3221,Z4137⟩,⟨(R (R Z561 u91 91) u107 107),Z1929,Z3759,(R (R Z561 u91 91) u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2271 u107 107),(R Z3934 u115 115),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1226 96),(R Z2673 u60 60),Z4029,(R u96 Z1226 96)⟩⟩,⟨⟨Z249,(R u98 Z1735 98),Z3397,Z249⟩,⟨Z644,Z2019,Z3823,Z644⟩,⟨(R u18 Z983 18),Z2344,(R Z3958 u121 121),(R u18 Z983 18)⟩,⟨(R u82 Z1325 82),Z2767,(R (R Z4047 u91 91) u121 121),(R u82 Z1325 82)⟩⟩,⟨⟨(R u7 Z357 7),(R u34 Z1811 34),Z3517,(R u7 Z357 7)⟩,⟨Z676,Z2065,Z3868,Z676⟩,⟨Z1071,(R (R Z2456 u47 47) u64 64),Z3976,Z1071⟩,⟨Z1481,Z2897,(R Z4082 u107 107),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1541 96),(R u124 (R u123 Z3101 123) 124),(R Z4119 u107 107)⟩,⟨Z471,Z1892,Z3718,Z471⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2193 u47 47) u59 59),Z3909,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1182,Z2597,Z4016,Z1182⟩⟩,⟨⟨Z158,(R u34 (R u1 Z1668 1) 34),(R (R Z3227 u125 125) u128 128),Z4144⟩,⟨Z569,(R u98 Z1938 98),Z3763,Z569⟩,⟨(R u82 Z909 82),(R (R Z2300 u47 47) u61 61),Z3939,(R u82 Z909 82)⟩,⟨Z1248,(R (R Z2721 u55 55) u61 61),(R Z4034 u91 91),Z1248⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1740 98),Z3439,(R Z296 u66 66)⟩,⟨Z656,Z2028,Z3830,Z656⟩,⟨(R u82 Z1000 82),Z2356,Z3963,(R u82 Z1000 82)⟩,⟨(R Z1365 u59 59),Z2787,Z4053,(R Z1365 u59 59)⟩⟩,⟨⟨(R Z379 u16 16),(R u98 Z1827 98),Z3601,(R Z379 u16 16)⟩,⟨(R Z694 u16 16),Z2077,Z3877,(R Z694 u16 16)⟩,⟨(R u18 Z1081 18),(R (R Z2461 u16 16) u64 64),Z3981,(R u18 Z1081 18)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z4090,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 (R u31 Z1569 31) 63),Z3177,Z4124⟩,⟨Z515,Z1901,Z3724,Z515⟩,⟨(R u18 (R u1 Z833 1) 18),Z2227,Z3919,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1203 u32 32),(R (R Z2619 u55 55) u59 59),Z4021,(R Z1203 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u98 (R u65 Z1694 65) 98),Z3321,(R (R Z4155 u115 115) u121 121)⟩,⟨(R Z590 u16 16),Z1955,Z3791,(R Z590 u16 16)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2326 u111 111) u125 125),(R Z3944 u91 91),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1287 u91 91) u121 121),Z2736,(R (R Z4039 u91 91) u107 107),(R (R Z1287 u91 91) u121 121)⟩⟩,⟨⟨(R u7 Z309 7),Z1751,Z3458,(R u7 Z309 7)⟩,⟨Z660,Z2040,Z3837,Z660⟩,⟨Z1021,Z2365,Z3968,Z1021⟩,⟨(R u96 Z1432 96),Z2802,Z4057,(R u96 Z1432 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1839 98),Z3620,(R u1 Z424 1)⟩,⟨Z722,(R (R Z2114 u107 107) u121 121),Z3895,Z722⟩,⟨(R u82 Z1107 82),(R (R Z2482 u111 111) u128 128),Z3985,(R u82 Z1107 82)⟩,⟨Z1508,Z2922,Z4095,Z1508⟩⟩⟩,⟨⟨⟨Z88,(R (R u31 Z1574 31) u32 32),(R (R Z3198 u61 61) u64 64),Z4132⟩,⟨Z522,(R u34 Z1911 34),Z3738,Z522⟩,⟨(R u82 (R u65 Z862 65) 82),(R u124 Z2261 124),Z3928,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1216 96),Z2654,Z4025,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1724 34),Z3328,(R Z4166 u121 121)⟩,⟨Z625,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3805,Z625⟩,⟨(R (R Z967 u91 91) u115 115),Z2332,(R Z3950 u107 107),(R (R Z967 u91 91) u115 115)⟩,⟨(R u82 Z1316 82),(R (R Z2752 u119 119) u125 125),(R Z4043 u91 91),(R u82 Z1316 82)⟩⟩,⟨⟨(R u7 Z326 7),(R (R Z1793 u107 107) u115 115),Z3493,(R u7 Z326 7)⟩,⟨Z667,Z2059,Z3849,Z667⟩,⟨Z1058,Z2375,Z3972,Z1058⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z2880 u55 55) u64 64),Z4061,(R u124 (R u96 Z1439 96) 124)⟩⟩,⟨⟨(R u65 Z443 65),Z1860,Z3654,(R u65 Z443 65)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z2148 98),Z3899,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2551 18) 34),Z3994,(R u82 Z1120 82)⟩,⟨(R Z1521 u32 32),Z2965,Z4106,(R Z1521 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
