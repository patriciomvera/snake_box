import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241942642) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653521) (lf 66526963769369) (lf 3227907)) (node (lf 95667109314694) (lf 103916399583387) (lf 139103053652125) (lf 3457359)) (node (lf 10478164998020038606860) (lf 963880284776317062) (lf 129758144315562) (lf 3441023)) (node (lf 15637881001) (lf 53331750363153) (lf 139104933028083) (lf 14630469667))) (node (node (node (lf 4764917767) (lf 15369715802) (lf 4764917767) (lf 4764917767)) (lf 8929043885775664726162) (lf 136904298930329) (lf 3375389)) (node (lf 10403094675) (lf 12685107373) (lf 63229100089443) (lf 3375457)) (node (lf 1843353) (lf 15638012041) (lf 139104127639725) (lf 126453501706256)) (node (lf 6862972516324592599178) (lf 63227757748243) (lf 1990871) (lf 11677491246))) (node (node (node (lf 2885804043) (lf 15705350250) (lf 2885804043) (lf 2885804043)) (lf 16443220149) (lf 120960977551514) (lf 3309867)) (node (lf 5838659591) (lf 1548465) (lf 1612345848116297798) (lf 3441003)) (node (lf 1482921) (lf 6241755211) (lf 132507057856721) (lf 123155503644696)) (node (lf 15906250925) (lf 14564368595) (lf 16712114361) (lf 14362787926))) (node (node (node (lf 918828892453707914) (lf 136355146301546) (lf 918828892453707914) (lf 918828892453707914)) (lf 16711622837) (lf 53332555702301) (lf 3309885)) (node (lf 6107144219) (lf 1745097) (lf 136905372803303) (lf 3309941)) (node (lf 8486322024707362447522) (lf 183623811153990) (lf 16443662547) (lf 123155772080156)) (node (lf 26941189365777) (lf 14430134423) (lf 139104597410012) (lf 126456320278586)))) (node (node (node (node (lf 1597575) (lf 119861129461846) (lf 1597575) (lf 1597575)) (lf 8855234388183685070992) (lf 119311441764505) (lf 3350935)) (node (lf 10035389090457605750792) (lf 103366643826842) (lf 53332555800657) (lf 3277139)) (node (lf 157231907782670) (lf 5973286983) (lf 68727060930667) (lf 3309953)) (node (lf 58827831877675) (lf 132505178579089) (lf 139104933028021) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 133055537627226) (lf 10134610055) (lf 10134610055)) (lf 4094074931) (lf 9150562459341049888920) (lf 3408159)) (node (lf 14161207443) (lf 139100906021045) (lf 827491) (lf 3514795)) (node (lf 352291) (lf 7181279307) (lf 9298240007368016167116) (lf 136349106503696)) (node (lf 1417261) (lf 120410953392339) (lf 1761463) (lf 123156980039726))) (node (node (node (lf 5033517067) (lf 16242221170) (lf 5033517067) (lf 5033517067)) (lf 12416639143) (lf 53332555817045) (lf 3506479)) (node (lf 963870386017198214) (lf 614467) (lf 15638257831) (lf 3244397)) (node (lf 1876149) (lf 7315628109) (lf 132506990739664) (lf 128653061865496)) (node (lf 1433647) (lf 16443449557) (lf 1121530463204868280) (lf 1876150))) (node (node (node (lf 3154255887) (lf 138554572243056) (lf 3154255887) (lf 3154255887)) (lf 9150418326558640242840) (lf 123709890978005) (lf 3195205)) (node (lf 3959644171) (lf 1876181) (lf 136905372803241) (lf 3424633)) (node (lf 2751782921) (lf 1712209) (lf 16309313747) (lf 131951865233436)) (node (lf 11216124826914660876304) (lf 66526426882133) (lf 1139544861982818492) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 11289668610479358230546) (lf 136903762043081) (lf 3383707)) (node (lf 11879456905) (lf 68723570860085) (lf 1585337444088905816) (lf 3424599)) (node (lf 157231907782670) (lf 99135754527527676485877768) (lf 68726792478765) (lf 95667175669776)) (node (lf 90068884532266470469812234) (lf 1008921229187940496) (lf 9150688575524852891828) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 15369764960) (lf 13356032135) (lf 13356032135)) (lf 7852236853) (lf 1558296054712647706) (lf 3522847)) (node (lf 954848893111279762) (lf 16980091061) (lf 1876195) (lf 3457383)) (node (lf 1400995) (lf 99740291233316286277107722) (lf 1974385) (lf 10939990040)) (node (lf 4094042157) (lf 133605361344659) (lf 70926621122649) (lf 128654538260526))) (node (node (node (lf 13624270987) (lf 16913309820) (lf 13624270987) (lf 13624270987)) (lf 66524279119897) (lf 68725718605909) (lf 3277107)) (node (lf 31337759301641) (lf 1663171) (lf 66528037642343) (lf 3457393)) (node (lf 56628003266567) (lf 15906480331) (lf 1085497268139327664) (lf 138548666662936)) (node (lf 1360112928808026126) (lf 1761367) (lf 14020102025498824900668) (lf 16241836146))) (node (node (lf 122891) (lf 33539064422427) (lf 139103053766869) (lf 3342661)) (node (lf 120409073885339) (lf 6912811079) (lf 1630362445917470794) (lf 3219847)) (node (lf 7046897705) (lf 5436416017) (lf 1099011914909499570) (lf 11677319203)) (node (lf 97318524493969) (lf 53332287348761) (lf 8658067553) (lf 15033172035)))) (node (node (node (node (lf 1006706695) (lf 136353804124246) (lf 1006706695) (lf 1006706695)) (lf 133603213615283) (lf 123709622493337) (lf 3490065)) (node (lf 5570224147) (lf 68723570810909) (lf 15101305041) (lf 3391835)) (node (lf 15100780689) (lf 14564335817) (lf 139104396091627) (lf 117657408552976)) (node (lf 102816082649227) (lf 63227757764691) (lf 2040039) (lf 16912449571))) (node (node (node (lf 900812294115631238) (lf 133055940280416) (lf 900812294115631238) (lf 900812294115631238)) (lf 16443154611) (lf 121510733373595) (lf 3309861)) (node (lf 47830433718291) (lf 139100905971869) (lf 1892455) (lf 3309929)) (node (lf 10773348927599370633250) (lf 981896882577490058) (lf 13577380161132188991536) (lf 10201096216)) (node (lf 11879686315) (lf 1744981) (lf 13872528070710125068344) (lf 138550143057966))) (node (node (node (lf 15944059559947) (lf 136354877866086) (lf 15944059559947) (lf 15944059559947)) (lf 12416639145) (lf 68725718605853) (lf 3391803)) (node (lf 1269787) (lf 1646787) (lf 66528037642313) (lf 3391859)) (node (lf 127005338443943) (lf 15906480269) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 96768768688270) (lf 1540279456911474758) (lf 139104664527069) (lf 117660227125306))) (node (node (lf 96216999387271) (lf 1414163272302936090) (lf 139103053766813) (lf 3342667)) (node (lf 981870491076804746) (lf 98531217821732469624815622) (lf 130307900334251) (lf 3441021)) (node (lf 12416589993) (lf 62128917192781) (lf 66528306159669) (lf 12483584058)) (node (lf 132503030849681) (lf 53332287332377) (lf 14167680481138641338464) (lf 15436636262))))) (node (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 16174686377) (lf 66526426767385) (lf 3260675)) (node (lf 1187857) (lf 102816351084699) (lf 8265136760400524181660) (lf 3490127)) (node (lf 14832345243) (lf 1035937878814244998) (lf 1062978719843958954) (lf 3473791)) (node (lf 15637749897) (lf 62127843385361) (lf 139104664576213) (lf 14631067738))) (node (node (node (lf 4765048839) (lf 126458467762266) (lf 4765048839) (lf 4765048839)) (lf 8929061900174174208146) (lf 136903761928345) (lf 3391773)) (node (lf 12013707411) (lf 12685107357) (lf 8634112179769926238370) (lf 3408225)) (node (lf 1843345) (lf 8560262142083443769480) (lf 139104396091597) (lf 128652524994576)) (node (lf 8633913991695816810658) (lf 63228026183699) (lf 1990839) (lf 13087653934))) (node (node (node (lf 5033287691) (lf 16107044965) (lf 5033287691) (lf 5033287691)) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3359023)) (node (lf 10256777027746147745798) (lf 1515697) (lf 1612345848116297766) (lf 3457387)) (node (lf 1876137) (lf 7315497035) (lf 132507057856689) (lf 10201374744)) (node (lf 15906349229) (lf 14832804051) (lf 16712016089) (lf 14631223386))) (node (node (node (lf 1171471) (lf 138554169589866) (lf 1171471) (lf 1171471)) (lf 12416524441) (lf 68725987057693) (lf 3350935)) (node (lf 50031738724379) (lf 1876169) (lf 132506789404873) (lf 3252619)) (node (lf 8486285992611741450374) (lf 183623811153934) (lf 16443662515) (lf 15369207836)) (node (lf 62125695688721) (lf 972895731106496662) (lf 139104597409980) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 123159664394326) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 123709622509769) (lf 3482023)) (node (lf 9731956877) (lf 103366643761306) (lf 70925010313297) (lf 3342675)) (node (lf 19193348118) (lf 7047028807) (lf 62129722712141) (lf 83572547584016)) (node (lf 58827831894059) (lf 132506252353737) (lf 136905641074869) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 7852171315) (lf 9150593986187708924056) (lf 3440927)) (node (lf 12013756563) (lf 139100906021037) (lf 860261) (lf 3539297)) (node (lf 417827) (lf 7181393995) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 3288703019) (lf 133605361361107) (lf 1117025763931635894) (lf 11677769774))) (node (node (node (lf 80396297311661228071944203) (lf 16643981413) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12282290327) (lf 53332555817037) (lf 3522863)) (node (lf 963870385950048390) (lf 680003) (lf 15504007335) (lf 3285391)) (node (lf 1026919682631073954) (lf 7315496973) (lf 132506990739632) (lf 131951596797976)) (node (lf 26941189316623) (lf 16443482325) (lf 2072701) (lf 15436529766))) (node (node (node (lf 139279) (lf 136355683172466) (lf 139279) (lf 139279)) (lf 1531963) (lf 123709890977997) (lf 3227973)) (node (lf 6107127819) (lf 1026937276964864194) (lf 132506789159081) (lf 3449251)) (node (lf 7046766631) (lf 6510223437) (lf 16309313715) (lf 133051376877596)) (node (lf 11879702701) (lf 48934106603545) (lf 3129472) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 128657222615126) (lf 1597587) (lf 1597587)) (lf 11289920812058490978322) (lf 119311441666201) (lf 3391755)) (node (lf 7674638247921714299016) (lf 33539064438813) (lf 1585337444088905808) (lf 3473751)) (node (lf 10537345169) (lf 14027399367) (lf 68727060930637) (lf 12214992912)) (node (lf 102816082665643) (lf 1080978823225868432) (lf 9298262528114529304756) (lf 16241680498))) (node (node (node (lf 7305658333200028598407) (lf 126458870415456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416622771) (lf 1558296054712582170) (lf 3178789)) (node (lf 954862087519248530) (lf 12684992669) (lf 1908965) (lf 3506535)) (node (lf 1466531) (lf 129207314784459) (lf 62129722695761) (lf 95667712540696)) (node (lf 7315267629) (lf 8043744303020015894674) (lf 70926621024345) (lf 131953073193006))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 66524279021593) (lf 51133398294557) (lf 3309875)) (node (lf 48932092846103) (lf 1728707) (lf 62129454243881) (lf 3482023)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 1990771) (lf 10940022812)) (node (lf 97318524510375) (lf 48934106587159) (lf 14020102025498824769596) (lf 16644489336))) (node (node (lf 3154239495) (lf 32439015923739) (lf 121510733455517) (lf 3211591)) (node (lf 120409073868947) (lf 6912925767) (lf 1630362445917470762) (lf 3375485)) (node (lf 11879653543) (lf 7584096337) (lf 2007157) (lf 11678277678)) (node (lf 132503030849705) (lf 66526426882121) (lf 8658034801) (lf 15033983072)))) (node (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 133603213631667) (lf 136903762026649) (lf 3391763)) (node (lf 5570256915) (lf 68723570745373) (lf 15101272273) (lf 3490139)) (node (lf 1843357) (lf 15638077641) (lf 132507057873101) (lf 119856431841296)) (node (lf 129205167055019) (lf 63228026200147) (lf 2040023) (lf 16912769148))) (node (node (node (lf 900812294652559497) (lf 136354475212896) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685090997) (lf 120410684874907) (lf 3326245)) (node (lf 1677910023) (lf 9298010295745849426076) (lf 57731273482311) (lf 3342697)) (node (lf 1384611) (lf 1053954476615417994) (lf 13577312604388730732592) (lf 13087473688)) (node (lf 12684992683) (lf 5973385299) (lf 13872496542763149099064) (lf 12483739706))) (node (node (node (lf 24740957921293) (lf 138553901154406) (lf 24740957921293) (lf 24740957921293)) (lf 12416639129) (lf 68725987057749) (lf 3473723)) (node (lf 1946378259) (lf 1679555) (lf 66528037642281) (lf 3424627)) (node (lf 100617059360903) (lf 5436432455) (lf 1666395641519685682) (lf 13087506460)) (node (lf 96768768655502) (lf 1540279456911474710) (lf 139104664527037) (lf 119859250413626))) (node (node (lf 79174434898054) (lf 1414162721943142426) (lf 139103322218709) (lf 3359055)) (node (lf 1286173) (lf 118210990497927) (lf 130307900137643) (lf 3359103)) (node (lf 11879653513) (lf 53331750395921) (lf 68727329415221) (lf 1597603)) (node (lf 11879686289) (lf 66526426865689) (lf 3162371) (lf 15705071722))))) (node (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 132503030800529) (lf 123709622509781) (lf 3293443)) (node (lf 10035244958226898321416) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3539279)) (node (lf 14832345229) (lf 1646665) (lf 129207784521898) (lf 3506559)) (node (lf 1400875) (lf 62128917192721) (lf 139104664576181) (lf 15033172003))) (node (node (node (lf 9597689991) (lf 128657491050586) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 9150593986187843240136) (lf 3522845)) (node (lf 10403111059) (lf 16980091067) (lf 8929260084949279064226) (lf 3440993)) (node (lf 123155772539024) (lf 1663051) (lf 139104396091565) (lf 131951059927056)) (node (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 1892567) (lf 117659421818926))) (node (node (node (lf 2885902347) (lf 16108003440) (lf 2885902347) (lf 2885902347)) (lf 101717107957927) (lf 120410617757850) (lf 3408175)) (node (lf 100615582834835) (lf 12617973936) (lf 1612345848116068390) (lf 3506539)) (node (lf 1482925) (lf 6241787981) (lf 132507057660081) (lf 15369175064)) (node (lf 15906218125) (lf 16443416787) (lf 16712016057) (lf 15033876576))) (node (node (node (lf 1140973579) (lf 133057014022256) (lf 1140973579) (lf 1140973579)) (lf 16711622825) (lf 68725718556701) (lf 3547567)) (node (lf 3959644179) (lf 1745101) (lf 132506789404841) (lf 3375481)) (node (lf 8486322021408760414342) (lf 183623811121166) (lf 134706483716275) (lf 126454307012636)) (node (lf 62125695672337) (lf 1777753) (lf 139104597278908) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 14362124374) (lf 1335435) (lf 1335435)) (lf 63225878454323) (lf 136904298930391) (lf 3514795)) (node (lf 11879456911) (lf 102816283967642) (lf 12987084341976316444752) (lf 3359063)) (node (lf 19193348110) (lf 5973352521) (lf 62129722712109) (lf 85771570872336)) (node (lf 58827831861259) (lf 132505178546321) (lf 139104664330421) (lf 15704809578))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 4094107701) (lf 1794139) (lf 3473695)) (node (lf 14161240211) (lf 139100906021021) (lf 893029) (lf 3408231)) (node (lf 811043) (lf 6107521035) (lf 9298226494919463764140) (lf 85772107743256)) (node (lf 4094009387) (lf 120410819158163) (lf 2039929) (lf 15369355310))) (node (node (node (lf 10403045515) (lf 16644874360) (lf 10403045515) (lf 10403045515)) (lf 828762948696850582) (lf 68725987057755) (lf 3178801)) (node (lf 1253401) (lf 811075) (lf 1044962122311188646) (lf 3375473)) (node (lf 1368103) (lf 14027432139) (lf 132506990543024) (lf 133051108442136)) (node (lf 1360113478899417102) (lf 14832803989) (lf 68727329366109) (lf 15704965226))) (node (node (node (lf 3154255887) (lf 138554706460786) (lf 3154255887) (lf 3154255887)) (lf 33539064487979) (lf 139103322218715) (lf 3260741)) (node (lf 6107389979) (lf 1630279) (lf 9150634525732254580904) (lf 3539321)) (node (lf 3825606697) (lf 5436448785) (lf 16309182643) (lf 136349911810076)) (node (lf 132503030849709) (lf 53332287348809) (lf 8658067577) (lf 14362001475)))) (node (node (node (node (lf 873787397950750854) (lf 131955757547606) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816619602099) (lf 136903762043033) (lf 3244301)) (node (lf 1812127763) (lf 68723570860077) (lf 1585337444088873040) (lf 3490135)) (node (lf 1286297) (lf 14564270279) (lf 68727060930605) (lf 102264245534736)) (node (lf 129204361732267) (lf 1728595) (lf 9298276040562678857908) (lf 16643981347))) (node (node (node (lf 22541666230281) (lf 128657893703776) (lf 22541666230281) (lf 22541666230281)) (lf 12685058227) (lf 1558295504352788506) (lf 3195173)) (node (lf 1237015) (lf 16980091053) (lf 1941733) (lf 3539303)) (node (lf 1859747) (lf 120410282221707) (lf 70926083956785) (lf 12215058456)) (node (lf 7315365933) (lf 8929188018558074372242) (lf 13872528070710125199448) (lf 133052584837166))) (node (node (node (lf 13624369291) (lf 131956831289446) (lf 13624369291) (lf 13624369291)) (lf 1405154423310975000) (lf 68725718605901) (lf 3211577)) (node (lf 10330573028832560988168) (lf 1859779) (lf 66527500755017) (lf 3506545)) (node (lf 100617059377319) (lf 15906513101) (lf 63228563054643) (lf 95667980976156)) (node (lf 792729753094504590) (lf 48934106488855) (lf 14020102025498287898684) (lf 16912924796))) (node (node (lf 122887) (lf 1414163272303001642) (lf 139103053766861) (lf 3424585)) (node (lf 120409073868939) (lf 5839052807) (lf 1630362445917274154) (lf 3391869)) (node (lf 12416524455) (lf 6510223377) (lf 68727597867123) (lf 1490979)) (node (lf 11879702673) (lf 66526426882073) (lf 8658034785) (lf 1876163)))) (node (node (node (node (lf 1543626759) (lf 123159932829786) (lf 1543626759) (lf 1543626759)) (lf 133603213598867) (lf 136904298930377) (lf 3211543)) (node (lf 5570453523) (lf 11658900734476825231388) (lf 123709823844560) (lf 3539291)) (node (lf 1253521) (lf 14027399305) (lf 132507057873069) (lf 123154966773776)) (node (lf 129204361715851) (lf 63228026216531) (lf 2039991) (lf 12215238702))) (node (node (node (lf 2885787659) (lf 138553498501216) (lf 2885787659) (lf 2885787659)) (lf 16443187381) (lf 120960977617098) (lf 3260711)) (node (lf 5838675991) (lf 12685090993) (lf 57731273482279) (lf 3359083)) (node (lf 1417379) (lf 1679437) (lf 13577380161132188794928) (lf 117657945423896)) (node (lf 15906218155) (lf 6241820755) (lf 13872528070709319761976) (lf 1491011))) (node (node (node (lf 9887797121270329483274) (lf 131957099724906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16711622839) (lf 53332555767837) (lf 3506491)) (node (lf 1946378251) (lf 1745091) (lf 108807456308923179341512744) (lf 3473779)) (node (lf 127005875364007) (lf 5436399631) (lf 1666395090623021106) (lf 117658213859356)) (node (lf 96218677297294) (lf 1540279456911376406) (lf 139104664395965) (lf 123157785346106))) (node (node (lf 95667176464522) (lf 103916399648939) (lf 139103322218701) (lf 3408207)) (node (lf 51129237020685) (lf 127007083520135) (lf 129758144512202) (lf 3383707)) (node (lf 15637815465) (lf 62127843418129) (lf 112434676543674628493180980) (lf 14362001443)) (node (lf 16174686381) (lf 66526963769417) (lf 3187075) (lf 16107044931))))) (node (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 16174686353) (lf 136903762043093) (lf 3326211)) (node (lf 10035389090457605750796) (lf 103366643826858) (lf 1843297) (lf 3162451)) (node (lf 1812127759) (lf 5436416071) (lf 1941613) (lf 3539327)) (node (lf 25841543503883) (lf 132506252353741) (lf 139104933028053) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 131956025983066) (lf 13355786375) (lf 13355786375)) (lf 3825639475) (lf 8265118743802991411352) (lf 3359007)) (node (lf 12013723795) (lf 103916399665309) (lf 8929278099347788546210) (lf 3490145)) (node (lf 319523) (lf 6107537483) (lf 139104127393965) (lf 133050571571216)) (node (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 1892535) (lf 119858445107246))) (node (node (node (lf 5033385995) (lf 16241279077) (lf 5033385995) (lf 5033385995)) (lf 12416639155) (lf 1810525) (lf 3457327)) (node (lf 963870386017198226) (lf 581699) (lf 1612345298024710182) (lf 3539307)) (node (lf 1876141) (lf 7315529805) (lf 132506789224625) (lf 126454038577176)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 136905641238745) (lf 1491045))) (node (node (node (lf 1140973575) (lf 136355548954736) (lf 1140973575) (lf 1140973575)) (lf 16711622809) (lf 68725718491165) (lf 3178821)) (node (lf 6107127827) (lf 1876173) (lf 136905372803273) (lf 3408249)) (node (lf 3825541159) (lf 183623408467982) (lf 134706483585203) (lf 128653330300956)) (node (lf 62125695639569) (lf 53332287348821) (lf 139104060407996) (lf 133053390143546)))) (node (node (node (node (lf 1597579) (lf 15369683030) (lf 1597579) (lf 1597579)) (lf 63225475784723) (lf 123709622509721) (lf 3547567)) (node (lf 14026940559) (lf 1548349) (lf 1585320401323098192) (lf 3408215)) (node (lf 19193315342) (lf 7047159881) (lf 68726792478797) (lf 10939924496)) (node (lf 90067113590792198824411146) (lf 132506252353681) (lf 9298276040563618513076) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 15033213024) (lf 11208417415) (lf 11208417415)) (lf 7852204085) (lf 1558296054712647754) (lf 3490079)) (node (lf 14161436819) (lf 12685058205) (lf 958565) (lf 3424615)) (node (lf 1368227) (lf 58829979607051) (lf 9298240007367613317292) (lf 10200834072)) (node (lf 7315234859) (lf 120410953375891) (lf 70926621122665) (lf 126455514972206))) (node (node (node (lf 11476787339) (lf 16912449637) (lf 11476787339) (lf 11476787339)) (lf 1515577) (lf 53332555816989) (lf 3244337)) (node (lf 31337759301653) (lf 1630403) (lf 1908841) (lf 3441009)) (node (lf 56628003282983) (lf 14832738507) (lf 132506722107568) (lf 136349643374616)) (node (lf 1360113478899384334) (lf 9003002018649834406036) (lf 14020102025498824900700) (lf 16107618416))) (node (node (node (lf 3154239499) (lf 138555109113976) (lf 3154239499) (lf 3154239499)) (lf 33539064487963) (lf 123709890977949) (lf 3293509)) (node (lf 102814874558611) (lf 5839069255) (lf 1925227) (lf 3187075)) (node (lf 7046832169) (lf 6510223433) (lf 133605898215603) (lf 138548935098396)) (node (lf 11879702697) (lf 66526963769431) (lf 8658067569) (lf 14631329882)))) (node (node (node (node (lf 1105927) (lf 133055269191766) (lf 1105927) (lf 1105927)) (lf 102816485367955) (lf 136904298930389) (lf 3457297)) (node (lf 3422740499) (lf 68723570860061) (lf 15101305049) (lf 3539287)) (node (lf 1286289) (lf 13490512009) (lf 110016824868412175078228012) (lf 13087408144)) (node (lf 129205167038635) (lf 50033618231379) (lf 2040051) (lf 16644333688))) (node (node (node (lf 40133852274697) (lf 131956428636256) (lf 40133852274697) (lf 40133852274697)) (lf 12148170901) (lf 121510733439131) (lf 3227941)) (node (lf 1677910035) (lf 16980091037) (lf 2007269) (lf 3211625)) (node (lf 434221) (lf 129207314768011) (lf 13577380161132188991568) (lf 102264782405656)) (node (lf 7315234829) (lf 8929206032956583854226) (lf 13872528070710125199416) (lf 136351119769646))) (node (node (node (lf 13624500363) (lf 133056342933606) (lf 13624500363) (lf 13624500363)) (lf 12416639157) (lf 51133398229021) (lf 3326265)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 66527500754985) (lf 3539313)) (node (lf 96218610196615) (lf 15906611405) (lf 1666395641519816786) (lf 12215091228)) (node (lf 96768768688294) (lf 47834326425623) (lf 14020088509751603462204) (lf 13087752250))) (node (node (lf 385039) (lf 1414163272303001626) (lf 121510733389981) (lf 3244363)) (node (lf 837755303000948874) (lf 6912794631) (lf 1630361895557480490) (lf 3416479)) (node (lf 15637749927) (lf 7583965201) (lf 66528306159701) (lf 1491107)) (node (lf 16174686383) (lf 66526963769429) (lf 8657969249) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 14630559834) (lf 4764852231) (lf 4764852231)) (lf 8929061901273753084066) (lf 123709622395033) (lf 3424537)) (node (lf 82814444134824463330082835) (lf 12685107381) (lf 1859683) (lf 3318163)) (node (lf 15100747921) (lf 15638143177) (lf 139104127639757) (lf 15369109520)) (node (lf 129205167022219) (lf 50033618214931) (lf 1990887) (lf 102266258800686))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 12685058197) (lf 120960977617050) (lf 3244331)) (node (lf 5838659603) (lf 1548473) (lf 57731273252903) (lf 3391851)) (node (lf 1417385) (lf 5436448843) (lf 13577380161131920359472) (lf 119856968712216)) (node (lf 12685025453) (lf 7852499029) (lf 16712114393) (lf 1597622))) (node (node (node (lf 918820095555379338) (lf 133056611369066) (lf 918820095555379338) (lf 918820095555379338)) (lf 12416622745) (lf 68725987057741) (lf 3522875)) (node (lf 3959660571) (lf 1679561) (lf 108807751488355205353373736) (lf 3178869)) (node (lf 127005338427527) (lf 5033746447) (lf 16443662563) (lf 119857237147676)) (node (lf 1450033) (lf 1540278906820018198) (lf 139104127525053) (lf 15369453626))) (node (node (lf 95667176464518) (lf 103916399648923) (lf 139103053717661) (lf 3440975)) (node (lf 10478020865789331144716) (lf 1035945575462789314) (lf 129758144512170) (lf 3408255)) (node (lf 12416524425) (lf 62128917192777) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 132503030833297) (lf 53332287234073) (lf 3195139) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c638e81e30f51 0x1302439c37306c1 0x130a43ac2c7059a 0xbaa43bc127025a) (w 0x1a40e648798632 0x21f637e862690f7 0x21fe41984d11075 0x219c41b84010e95)) (q (w 0x220e076810a9103 0x1b3a442c6eb0dd1 0xbaa367c6e90dd6 0x1bf432144138826) (w 0x1ba437586a48c87 0x1ba62dc84950d4b 0x1a82443c4d10b69 0x1bec2f5488990fa))) (q (q (w 0x1bf437d488b8c22 0x22362f586a10df7 0xe14390488f892a 0x182c358489190aa) (w 0x1b92449c4c70d63 0x22562f586fb8df6 0x18c244bc6fd0d99 0x1b8c36446318c1e)) (q (w 0x145e16b85170cd6 0x77230cc6a90c31 0x1c142f546c98336 0x226e317860d1133) (w 0x227632386d30c59 0x227e16882d509f9 0x432450c3850929 0x62c0e648a381da)))) (q (q (q (w 0x4cc10e8014914b 0x22a61898302914f 0x22ae0ec80510a01 0x178a456c89d0219) (w 0x1522457c1bb037a 0x97c0a548b18a32 0x1bd437b86a29167 0x22de35486a6916b)) (q (w 0x1c0c45cc6d30d01 0x1a0a45dc5eb06ca 0x183432e46838d52 0x22f637b86588cbb) (w 0x197434d48bf8c52 0x1fbc3c180148cbb 0x1e6c40380148f07 0x1e1c3f980148fdf))) (q (q (w 0x1f5c3bc80148f0f 0xb5c30486708ef3 0x1c042f547d78c76 0x11f423d82ea8e03) (w 0x22ce13188b29183 0x191a204c4090825 0x4c07b44138c16 0xb4c21e4647801e)) (q (w 0x12dc2f048c385a2 0x1bac34848c5896a 0xf74463c62b0d23 0x232e37e868c9193) (w 0x32a313c8970c4d 0x1ddc00a48cd814a 0x183c32547778f7e 0x19fe348867e8c97))))) (q (q (q (q (w 0x1f4a467c47505d5 0x23463e287c107de 0x18ba469c6f70de9 0x1e6c459460d8c1a) (w 0x235615082a510a2 0x1e6c3dc81eb0295 0x232408448d790a2 0x235c0f787b891b3)) (q (w 0x203c3bf814a91af 0x236e33382d68eff 0x23760988133050d 0x237e25a84b70bc5) (w 0x52a459c8dd1166 0x22cc3cdc8510f36 0x18ea46ec25f04c6 0xf72304c1390c12))) (q (q (w 0x2a421f463b8d1a 0x238615282888d1b 0x1402471c19b03ad 0x7dc16248e58336) (w 0x19ee37e867a91cf 0x1a62474c38b1181 0x23b634788eb8dee 0x1f243ea88e90f9d)) (q (w 0x22e431648e98f7e 0x20ea478c36511df 0x20ea479c5f10bda 0x1f4a47ac5f30bee) (w 0x1a4a47bc7c50bea 0x23c408748f98d62 0x23f6464810e91f7 0x134426248ff8f4a)))) (q (q (q (w 0x1dcc3d180149203 0x240e25088348ee7 0x73c482c89d021d 0x58e0978162920f) (w 0x15342a5831b09d9 0x5540f781da9213 0x1f8406f87649217 0x1c163548704921b)) (q (w 0x226c087462f8c5e 0x20dc2fa8866921f 0x85414348f591ea 0xc7c2a74911853e) (w 0x182c36849138632 0x1e941f787b68c17 0x20f422c881c8da3 0x1bf435e49158ec2))) (q (q (w 0xa5c0c58278922f 0x4fc0a282689233 0xbb41ca83e29237 0x247e37586da923b) (w 0x152a44bc8970d79 0xd5429649218a0e 0x50c0c0854f0a96 0x225e44b84f29247)) (q (w 0x16f2492c17502c1 0x12d429649278dca 0x8cc11d82889253 0x1b9e46986e69257) (w 0x18cc496c6ef0bf5 0x16e2497c1390002 0x1bdc36c49318aee 0x24d60c581d09267)))))) (q (q (q (q (q (w 0x1ab636c86f70d59 0x1b6642c85a51031 0x1b642cc859b1021 0x165c2cd88168db3) (w 0x21ac2d08818926f 0x168c40b4937926e 0x16843e849398f82 0x24e649c893b8b52)) (q (w 0x17ee2fe85fb0001 0x17f630886bd09e5 0x582308c5750ab5 0xaec1624161825e) (w 0x4fc0a086bd8406 0x1fa40c587b6927b 0x183e307865e927f 0x197e09a84b10949))) (q (q (w 0x250602980550a09 0xe424a1c5070ba1 0x25162a5854d0636 0x251e02780510a09) (w 0x17824a4c51909fd 0x66c0ec494b8ae6 0x13441c2853e929b 0x254628c85e0929f)) (q (w 0x254e3e2859d1075 0x25562ce859b0f81 0x255e2cc85970949 0x25662d185a70949) (w 0x10f4467c471119d 0x25761e4859092b7 0x252e2ab85071295 0x1b0a4afc0f3087d)))) (q (q (q (w 0x196e32d86c38da6 0x25862f382410bc1 0x6fe0dd81bf03b1 0x17924b1c17303b1) (w 0x13d24b2c5730562 0x196c13c49678316 0x1afa4b4c4f50cb7 0xf141da46bf8dee)) (q (w 0x25b612c82c492d7 0x24da4b7c5450a55 0x1b0249bc6d90942 0x155c27886db0dd6) (w 0x1b6e30782748d83 0x179a4b8c2a50515 0xb4c22249738796 0x1bbc343497585a2))) (q (q (w 0x1bbe15285e48d0f 0x17524bbc1df0a79 0x1bac35749798a12 0x25ee23582ea8d5f) (w 0x15242a6817d09d9 0x101420582ea92fb 0x260620e82ea92ff 0x16e24bdc46912f5)) (q (w 0x252c278498387ea 0x26160ce81dc9297 0x524c3c6c309e9 0x199a398c73b0e62) (w 0x199e16b8001125a 0x16562ee82410b29 0xbaa09dc13b0029 0x86c146473b8716))))) (q (q (q (q (w 0x24b6150828a8437 0x17823ebc7d70271 0x12c425149898792 0x1b5635486d48947) (w 0x1c4a4c5c46d0bc9 0x263e3ce898d80d2 0x2646222834f087d 0x18a24c9c0bd0215)) (q (w 0x1bec2dc49958dee 0x265e2ba86fb8bd6 0x1bfa4ccc88d0921 0x17ac217899b91d6) (w 0xd412980d4933b 0x16842d284a481ab 0xc9c1968666894b 0x268645f8278933f))) (q (q (w 0xcea4d1c0df1326 0x269621f843d00aa 0x159e11c85670b21 0x152a296c3570a59) (w 0x142427849a78406 0x1a664ca86989353 0xe5e1cf83970ccd 0xe7e20f841905d5)) (q (w 0x1cea4c0c4171301 0x384219473b870e 0x90414349958656 0x222424a49ab8472) (w 0x26be06f810a935b 0x264c05e83f11191 0x258e4b181dc9193 0x18be2f5862f0219)))) (q (q (q (w 0x1b5435349b180ee 0x1b561b984928d4f 0x1b4c381c7030bd5 0x226c08546818d02) (w 0x26d628c87b89367 0x1eca4dbc06b121d 0x26d62f985ed136a 0x26e61ed88c7021d)) (q (w 0x12524ddc3730a6d 0x1c1434a49bd86de 0x17aa382c3dd0bd6 0x118c4cc49bf8dfe) (w 0x1ee415687549383 0x18ea4e1c44d089e 0x11344cc463b8dfa 0x1bd437b86fe8dfb))) (q (q (w 0x173c37fc5eb0deb 0x271e33882d6938b 0x1a524e4c6f30ba1 0x1bd42ea46958d52) (w 0x183c38346f58bd6 0x1e724e5c5eb04f6 0x1bdc4df49cd8b46 0x274610182c4939f)) (q (w 0xf6244ac895110d 0xd5424e49d385e6 0x134426049d586ae 0x276634883da93af) (w 0x1962335c66b05ad 0x9ea32cc279139e 0x3b421949cf81da 0x19be33782d693b7))))))) (q (q (q (q (q (q (w 0x137a0d9c1b30a2d 0x5ae26084c702d6 0x1112263c6a90d35 0x15c19c451781ea) (w 0x178234dc4ff09fa 0xb5a354c58308f6 0x124a338c6710a26 0x266c21849dd911a)) (q (w 0xa8c144499b8bd6 0x2786179836093bf 0x4324f1c4e10a91 0x23c408649e580d6) (w 0x1ac38849e780d6 0x197e16a865e93d3 0x88a251c1350945 0xb4c1d942238266))) (q (q (w 0x164625b85908767 0x129a2c9c4b70b25 0xb3c17f44a7826a 0xc06167830085ff) (w 0xeda110c1330441 0x4c40d043b785a6 0x68e09881a28343 0x6920d3c131034d)) (q (w 0xb4419c41a58262 0xed616983b48673 0xc0a0b2c12f02c9 0x12dc2c74303859e) (w 0x87e099821e8b1f 0xcea295c4b50a55 0x12d4297433b85a2 0x14a625a85288a5f)))) (q (q (q (w 0x2492276c4b309d9 0xb4c4b54925825e 0x257625b895c85a7 0x25624abc13512ad) (w 0x12dc2b34959826a 0x16561e585948acf 0x221a252c1350949 0x12ac26e48878be6)) (q (w 0x15f6257857c89bb 0xcc217cc2c705f1 0x4a40c843318592 0x137e25584de8323) (w 0x84a2bfc4af0afd 0x4ac10842138256 0x54e09381528423 0xe921d3c2cb074d))) (q (q (w 0x4a40c743a58596 0x25ae25a896e831f 0x22a24b7c5f71141 0x235446e48a9859e) (w 0x2376164899e91ab 0x21cbc2cb072d 0x181c00046058c0a 0x17fe2ff80008c0f)) (q (w 0x2300c6010001 0x184c02540018c06 0x27e30d809e8097 0x4e2301c6330271) (w 0x18dc09c46138c6a 0x4e631c81388c37 0xb5a319c66905ad 0x19d418842d78cda))))) (q (q (q (q (w 0x17ae38385ea8623 0x188a2fcc7090bf1 0x1bdc02546238dee 0x27e37b809e8097) (w 0xc4230fc6eb0c3d 0x1b4c30b43118dd6 0x189633286248c2f 0x184a2ffc6f10bfd)) (q (w 0x1bc431946138de2 0x180637186008c67 0x19aa30dc6e30c35 0x1b2c31e46358dc6) (w 0x636580008c6f 0x181216bc6cb05ad 0x1a7c33746058d3e 0x18f633186568c73))) (q (q (w 0x52303c6630c0d 0x4d400a412f825e 0x4c60988014826b 0x52099c1330029) (w 0x1e2c00a413d827a 0x198e3c980148caf 0x52332c7910029 0x1e5c00a46698ea6)) (q (w 0x19b63c680148cd7 0x52a00ac70f0029 0x340a54007800e 0x46008814a801b) (w 0x128a0a5c77b0295 0x12c425344a385aa 0x19be16a8956894f 0x159a33ac2d512b1)))) (q (q (q (w 0x12dc2ca4567878a 0x129616a84a4896f 0x52a09ac2d50269 0xd544b5414b8fea) (w 0x195e3fc86568b2b 0x1992331c8010cc5 0x1d6c33446658ffe 0x19ae402866a8cd3)) (q (w 0x52336c7fb0cd9 0xa9445940158e2e 0x1b2e2f886fc8d3f 0xd9a369c8f90981) (w 0x22e421a83df020e 0x1c0438188eb0d22 0xcac4f046e3937e 0x4fc276854e8dd7))) (q (q (w 0x4ca378c9290382 0x10d237bc00d000e 0xcac4ce46fd8656 0x1c2618687d68e0f) (w 0x1c3e26a84d70fad 0x3e238bc0530349 0x6923a9c28900a6 0x2b414682890376)) (q (w 0x1ac087475b8016 0xd9a3c5c0bd0ef7 0x148c4be467f8cfe 0x1e46477810c8f1b) (w 0x1d5403580e106ce 0x1e4e091811b0e22 0x24a23cbc8ed0869 0x1fd62a4854f0382)))))) (q (q (q (q (q (w 0x1fe62f281c30a55 0x43c06080bf0c0d 0xe3c4f483629167 0x1ac08448f986d2) (w 0x256622c899492af 0x1dca4b5c6070d15 0x1dce0068011000e 0xddc3c8c79106c5)) (q (w 0x3844c9499d80d6 0x46c3998755133f 0xfd44ec49e18242 0xa942f349d98c56) (w 0x27ae1ca843e93d3 0x23724f6c89b1325 0x10c421989ef8746 0x10c447683da93e3))) (q (q (w 0x27ce1ce83f5017a 0x1eb413082650ee5 0x264c34c843093eb 0x27de090873301c2) (w 0x4224bbc50712ed 0xf142f249f9918e 0x27f60de852e93f7 0xe744f080bd13b1)) (q (w 0x4ba4ecc1210e66 0x2f44dc49ff8056 0x24cc2ab4a0187ea 0x18be070862e9407) (w 0x1a4a502c5a50f5d 0x12841ec84f10d86 0x281e1ce832b05e6 0xe4c24e4a098f5e)))) (q (q (q (w 0xbcc03588d89417 0x18b445c88f891b3 0x23e61c7871113ca 0x484399806b1401) (w 0x283e44d89e4941b 0x2372508c3951419 0x1f5a05cc2ef0172 0x22ea28ac5150a26)) (q (w 0x2f448748bb85e6 0x1fe63fc85e09427 0x285607084590861 0x164250bc2410bcd) (w 0x82c1444a198482 0x28642f34a1b81b2 0x1eb43b94a198bc2 0x111c4e185e68ee7))) (q (q (w 0x28762c287729387 0x10d402280950c0d 0xbe250fc32b09ea 0x5c426e4a21803e) (w 0x288e37d84dd8b6a 0x1ec419584a109e1 0xbaa512c5070a32 0x262223fc47f0902)) (q (w 0x7fc3b94481878e 0x289450241ff840a 0x26262408a18840b 0xd8c1b086731441) (w 0x12261fe84890c66 0x1cca502c5090b9d 0x113c2008755022a 0x226445b8493092a))))) (q (q (q (q (w 0x27c2510c7b706e6 0x3844d9810d003a 0xdd438881130eaa 0x1ccc3b887ab0926) (w 0x18341fe83f70802 0x1edc44c88b7098e 0xcac2444a279332 0x1eac28c8a250f62)) (q (w 0x1ee4224844b0f42 0x228a244c3ef089a 0x44c3cf871100d6 0x1d5422687b91386) (w 0x1edc2008733089e 0x183434186bf0912 0x289c3db8899137e 0x1ee2089ca210f66))) (q (q (w 0xb8450c4205840a 0x1c44103854c8913 0x270e24a836906ea 0x81644c88b7040a) (w 0x141c28c8a1f0f61 0x271c4e187710f42 0xf6c1ec82f505de 0x1afc10287a5073a)) (q (w 0x26fc34a84c7116e 0x112c3d087ab1132 0x289c22687b90892 0x44e0898a210f66) (w 0x8162a6831b0a95 0x153a224c35b0981 0x27343da49c3840e 0x8bc2be41138226)))) (q (q (q (w 0x1eba2bec5b50b7a 0x26922dec7b50b3e 0x287e3d185190a46 0x13140b4801902a5) (w 0xdbc26a831106ca 0x1e843d5863705ae 0x2f439940198d5e 0x1ee42318755022a)) (q (w 0xe5422387a7143e 0x1c0434883d907ba 0xd041b0415385e6 0x7fc1c84169868a) (w 0xb8417285490a96 0x9042da84cf1432 0x1edc2f385e10ae6 0x10c033860683ff))) (q (q (w 0xe341b283610e22 0x1dc43d0854906d2 0x1eb41b4897c80cf 0x7430343118972) (w 0x18de1b283610086 0x26431b80670621 0xbcc36883dd07b2 0x271c3d087710f4a)) (q (w 0x15d42da84cf09aa 0xe9c2a981ff0f72 0x54c0b480190d12 0xf641ee83bd0132) (w 0x226434888850d06 0x1e843d582f30e02 0x111c08984870f6e 0x1dca00cc6d10f4a)))))))) (q (q (q (q (q (q (q (w 0x133c27285b512ca 0x1c4422382070a9e 0x1c0444287af0a4a 0x2641d3406786d2) (w 0x265a089c3d907ba 0x1adc2de857509ba 0x19c3dc845b0c66 0x1eac1b7836b06ea)) (q (w 0x14c436887b70f42 0x125438088850032 0x19e44c88b70da2 0x288a0a9c3510675) (w 0x18cc35b8701110a 0x1ee422f8575137a 0x1eac2de855303fe 0x111c24387b70f42))) (q (q (w 0x221400c85310da2 0x19c44c88b70e02 0x1ee42cf81fe8623 0x2214033831108b6) (w 0x1b4422384870e02 0x223a00cc0190f5e 0x643d9806786e6 0x2741d240198da2)) (q (w 0xcc20ffc5590aae 0xc461b283610086 0x1e7226ec3730929 0xd240d945bd8b52) (w 0x6ce26885370a7e 0x664cc85bd0031 0x179c14081bb0341 0x16f43684965887e)))) (q (q (q (w 0xcdc22040198032 0x8e42c846d181ea 0x28861928362943f 0x2592511c4390511) (w 0x254427f8a19078a 0x157c27f49658a32 0x28a611a8220944f 0x22c2515c28d0516)) (q (w 0xed2516c319063e 0x10f2517c441015a 0x1e2c3884a31876a 0x1e9409081230e66) (w 0x17ac31880190f52 0x1d6e057875a8033 0x14ba519c2f307b9 0x28d628284fd032e))) (q (q (w 0x1fd2289c5130a6d 0x623fac2df09c6 0xc9422040198b7a 0x28de2918a188b7b) (w 0x2b451cc33b0881 0x28ee4d283b50016 0x22c434d84e30cbd 0x2d45194a3d8a32)) (q (w 0x287650e85e29467 0x1eba51fc8ef06c5 0x11cc1754a418b32 0xd5c4fe447388ee) (w 0x1e9223bc4fd0a0a 0x22d42ea49fd8b36 0x118c14b8493116b 0xe54192894a9487))))) (q (q (q (q (w 0xf7a4a5c43f0882 0xbaa522c3a1017e 0xbaa203c411080e 0x1e72208c4230836) (w 0x6600c841b8b3a 0x108e1e3835310f1 0x10f243cc51b0a91 0xadc2f34a2f945e)) (q (w 0x162415485e4948f 0xa2c05582209493 0x181c33c4a4b850e 0xd94188807100ea) (w 0x155a526c2f3148a 0x164a527c701123e 0x16243b94a518482 0x295639d88b094a7))) (q (q (w 0x27ba4fec2f313f9 0xe744e949ef8736 0x21e639d887894af 0x178a52cc1c30bc9) (w 0x14942f14a5b8a0e 0x297e15082c494bb 0x178a530c58705d5 0x3744594a638a42)) (q (w 0x11cc2204a65821a 0xbac28f8a1888e7 0x28b4240842494cf 0x15d42e94a698a32) (w 0x1a96352849094d7 0x29b615a82b10ee5 0x1792537c2e10905 0x12041754a7194da)))) (q (q (q (w 0x1092240c519145a 0x1bc2212c2df05ca 0x269a378c97d06a2 0x8741464a7389ca) (w 0x29de328821094eb 0x1252370c6390dc1 0x1252353c5370d4e 0xb9451b4a7987de)) (q (w 0x29ee172852a946f 0xf6253ec39d07b5 0xe744dc4a7f873a 0x23b41ef49b9817a) (w 0x197413c48ed885e 0x2a0605e810e8cbb 0x178a533c8c114cd 0x146427485c714da))) (q (q (w 0x171c5384a839162 0x16242f24a7189d2 0x1494101877314da 0x29c653885490a9e) (w 0xbac53683570bc5 0x1e8c18f84e90b8e 0x2822542c3c70f5a 0x148c20387a50b32)) (q (w 0x29c454285490a0e 0x1e8c1f28a830f62 0x1ecc2fa87b70f5a 0x28262f887b90bee) (w 0x179c2f2852314c1 0x1e8c27384e914da 0x16242e44a618f5a 0x149410189f50ee6)))))) (q (q (q (q (q (w 0x294a541c5490a9e 0x29b42a685e303fa 0x150c4fa82c494a7 0x13a45368a530a4a) (w 0x165c3da4a539506 0x17d43db8a531412 0x17c43dc85f70f66 0x179c4d38a6c9413)) (q (w 0x165c50387b4950b 0x1ec43d285990f5e 0x141c2918519080e 0xf942118a61150a) (w 0x17d43db87ad0f46 0x17c43dc85f70f66 0xf2c17544079412 0x298453683530bc6))) (q (q (w 0x1e8c18d854109d2 0x16242f1431b8f5a 0x269c0fe8a6d0ee6 0x176c1624a618a96) (w 0x151429289f50b92 0x2824203831b14c2 0x17dc3d985f50f6e 0x1e9c3d485f10f72)) (q (w 0x1a5c31889e08637 0xf9420687a514ae 0x13844e687b50f5e 0x17bc3d985ed0f6e) (w 0xe744fb44078032 0x111c3aa859b0f4a 0x1ed4203849d0236 0x642f687b7139a)))) (q (q (q (w 0x1e9450387b0880f 0xf944c0840d0a36 0x17bc3d987ad0f46 0x290428385ed0f6e) (w 0x17b43db89cd0f6a 0x46c2c584848a37 0x146c24e85c913aa 0x7f410189f50ee6)) (q (w 0x1e9c20385490a9e 0x1edc2f787b30636 0x101e00c87b90bda 0xbdc17888eb13e1) (w 0x3844f289e70c52 0x1eac08d875508b2 0x1ed42cc87af0ee2 0xe3c1dc89cd0e22))) (q (q (w 0x1edc20383690e76 0x1ee42f785ed0f66 0xc6c3d387ad0f46 0x147c2f042f18032) (w 0x101e4c085c7092e 0x279c2cc89fd0f5d 0x1d5438880e106ee 0xc6c3d3811b0246)) (q (w 0x121600c85f30f6e 0x1eca28dc5bf0bc1 0x12843694485890a 0x1ebc3d882f314ae) (w 0x152426784e1080e 0x273429187a50f6a 0x1e8c1f28981081a 0x139c54144078f5a))))) (q (q (q (q (w 0x1e8c203849d1182 0x101e18d87a70f5a 0xbe402d801b0109 0x271c12986730c12) (w 0x114c1b885bb0c66 0x10cc1b182250ae6 0x22e43c987730bd2 0x12e447588850c2e)) (q (w 0x77c0be81fd0582 0x18a4315862d0656 0x27943d8854d12fa 0x384533833d0a46) (w 0x1c44202897f00d6 0x48c3d287330eaa 0x1ed44ec81210236 0x133c18f89cd1182))) (q (q (w 0x1e843d587ad0f46 0xbe61f287b70ee2 0x27643da85850bc9 0x29b43b987a5092e) (w 0x148c292820312fe 0x1e8c17c85490a9e 0x178a17cc7b70f5a 0xb0450e433d8b0a)) (q (w 0x28f42a684eb0372 0x1ec44da8a550a02 0x23ac2198995064a 0x1c4407089e50c52) (w 0x11ec460847d0eaa 0x127408d8123088e 0x1e8c20387b705f2 0x6418d87a70f5a)))) (q (q (q (w 0x1b1217cc48505e2 0x28943d886eb0d06 0x166c2f089510f4a 0xda42c385990f5e) (w 0x1eb43d1873b08f6 0x197a203c9cd0f6a 0x1a6c5428a6d09ca 0xcac3d889b50bce)) (q (w 0x46c3aa80e111f2 0x11ec4e684070f6e 0x121417c873b070e 0x1e9c3d687a305e2) (w 0x1a3a178c0190636 0xd5c2a442f99406 0x106c3db431b85d6 0x2692242c5f5080f))) (q (q (w 0x148c28c82eb0782 0x1216242801889c3 0x2f447f82f31481 0x1e94399871100d6) (w 0x1edc20684210246 0x26722ddc3e50bda 0x1c443d9879f01be 0x48c53882a50eaa)) (q (w 0x2bc1da45bf8236 0xd442df85e68bd3 0x105c4e68a2f064a 0x1eb43d18981081a) (w 0xbc42dd87b908da 0x16fe24287a90032 0x1e8c4e684e11311 0x1e92270c46d0f5a))))))) (q (q (q (q (q (q (w 0x102c51689a51422 0x48c38884e105be 0x16fc3db85f30f66 0x16ec3dc846d0f46) (w 0xbc400c84850f52 0x105c1a68a2e8b7f 0x1eca206c981081a 0x10343db84e10be6)) (q (w 0x11b42df8319139a 0x12143d485bb0f72 0xbc400c87ad0f46 0x1ecc52987b88633) (w 0x17d42fb85f10f6e 0x1ee42f68406881b 0x1ea424e846d0032 0xc641788019081a))) (q (q (w 0x101e17988fa8633 0x18b421e88b91441 0xda45068a81072a 0x11b403581210e66) (w 0x1c4417885ed0f72 0xc642f987b3071e 0x106c3db85f50f52 0xcdc4b2440d8032)) (q (w 0xea425289a5087a 0xe1c4e6840d0f4a 0x1ee43d9846d0e76 0x17d42f685f30f52) (w 0x1e8c18c841b0f6e 0x6617880190f5a 0x148c2f085c70a91 0xc660e085e285e3)))) (q (q (q (w 0x14fa206c8b50921 0x38c218441b86e6 0x13862b28502890b 0xa32281c5970441) (w 0xcac21945658336 0x16fe1ba84928b77 0x136e26c84db0a29 0x171e07280e90c0d)) (q (w 0x182614582350519 0x1f24008800d0eed 0x1a3e23d85e68ce7 0xa2a34dc3750e25) (w 0x7dc0eb46c581e2 0x19ce00386728dd7 0x76a399c4c903ad 0x7e40ec475580f2))) (q (q (w 0x1e4e0cd828a8ee3 0x10f23cfc2350bc9 0x75a3d0c441015a 0x2f447e47a3834e) (w 0x105c43c89808f4b 0x1e9e0fc81da882f 0x13da3d4c4970f89 0x19fc52b47ab8656)) (q (w 0x1e5c52b467f85e6 0x8641434797873a 0x13fc1a883388f5b 0x1b842be47af8a0a) (w 0x19ce3e486728afb 0x1f4a370c21d0511 0x1ec620083f112aa 0x75a3d9c17702c9))))) (q (q (q (q (w 0xa7c33947b582b2 0x2ac14347b98542 0x78c0e648b58516 0x97c131867291f3) (w 0x23f6070810c91f7 0x23fe2b083c50b21 0x10fa4b2c14d03b9 0x1ab42ab49b5919e)) (q (w 0x273611c82208d5b 0x276609f81ed1211 0xe424f0c64b0399 0x29c09949f1869a) (w 0x27de0cc8a2a93eb 0x27f6098812f03b9 0x24ba501c3570a5d 0x1c52504c151029e))) (q (q (w 0x141c2804a0d83c6 0x2876499855a9423 0x172510c1fd14bd 0x294202ec6010c2a) (w 0x70c29745dd8bba 0xed41e184408c2b 0x1b9c2e84a258a2e 0x28b61e183b48dcf)) (q (w 0xb8423889fb1369 0x149c2f3447192ea 0x290628485d093f7 0x24ba111c2350445) (w 0x1562528c05900b6 0xd442824a538942 0xddc4f34a6189fe 0x29c6179836494db)))) (q (q (q (w 0x1a9a540c3770a7d 0x243a353c5f706e6 0xddc38e4a8380ee 0x21a44e08768950b) (w 0x2a262fb84dc950f 0x2a2e3f280df0ed1 0x13fa546c4630921 0xdcc1b14a8f8a3a)) (q (w 0x26ee2fb89ba9523 0x298427f86150515 0x1b6e36d85ea8c2b 0x63e0c786050c81) (w 0x212400680070cc5 0x141c22389e89527 0x7bc0f58006952b 0x1c09881d6952f))) (q (q (w 0x1c097814b001a 0x1c3bc412f801a 0x4ba54cc7df001a 0x13403d412f8296) (w 0x75c02689fe9537 0x4454c49ff83b2 0x2a7645a89fe9533 0xa2a097c011025d)) (q (w 0xf0c1db4a9d953a 0xf2c2c843b7886e 0xa1a54fc5e70bc6 0x9240eb4aa1848e) (w 0x153c1aa89289547 0x1a942dc43558a96 0x2a9605784448d4b 0x91c27f81c3050d)))))) (q (q (q (q (q (w 0xa1a553c1970cea 0x5d40eb4aa98476 0xaac5254aab82f2 0xece1e183b2955b) (w 0x2abe22289910675 0x25cc2c84ab1815e 0x296652c85e092e7 0x13fa559c52513b1)) (q (w 0xa2a55ac1950a42 0x2aa255bc193037e 0x25cc2c74aa98466 0x1134227876e8b1f) (w 0x2ae6172839092e7 0x2aee3b684010e59 0x2af641584010e7d 0x152a55fc73b0a9d))) (q (q (w 0x5d40b24ac18a32 0x2b161d78aae9587 0x2b1e1308265000d 0xa22564c3750929) (w 0x20b2565c92b0442 0x25ce4b9875f08c6 0x217a566c3750e51 0x15d43934acf8aea)) (q (w 0x16042f14ad18e56 0x18ee179863a95a7 0x2b56179859f0f95 0x1f2a56bc4a10f95) (w 0xc9c1cb4ad98b4a 0xd5c2954327865a 0x17942f1819b065b 0x1ebe0cd87ae872f)))) (q (q (q (w 0x245256dc19b0a09 0xcb42f2491592e6 0x2b7611e832d8bc6 0x2b7e0eb819b06a9) (w 0x15c42d084370765 0x10de0ab87548767 0x1d56014802f03b5 0xd4c46088cf0905)) (q (w 0x2a3a570c3cb08fe 0xd143844ae3832a 0x14dc0d8816d045a 0x17bc29c85d10b9e) (w 0x173e1708ab88363 0x69a384c2f302d5 0x4fc55581db009e 0x14e2555c17902ea))) (q (q (w 0x25c1084ab989a2 0xa941624ae5844e 0xb6439d87f495cf 0x285c4a847f585c2) (w 0x2b842f34a178a32 0x18c0ec4ae18bc6 0x3de02a80f695d3 0x1272575c26515cd)) (q (w 0x80c5734aed8e76 0x2bc628c85e295df 0x10fa579c38d05d5 0x1ab42604af581e2) (w 0x2bde0c584f28d5b 0x21ba57cc6cd1501 0x23ce479883d0bea 0x113c4cf8889091d))))) (q (q (q (q (w 0x224c381488987e2 0xe7447648938942 0x1fa41fa873691db 0x1cd42d4873c95f7) (w 0x1f4c1fa873495fb 0xfbc1fa874095ff 0x1d3c1f8883a9603 0x100439e4b039602)) (q (w 0xb941c94b059016 0xc0a1c9c49d05c2 0x2c1440c430385c2 0xad41624b079606) (w 0x13c0eb4b0983d6 0x2c2e1b4849c809f 0x76a455c19d1155 0x5dc0ed404f809e))) (q (q (w 0x13a41aa4b0d82fa 0x2c4625f81ce961f 0x270c24783750e45 0x217c52b88cb0d42) (w 0xf942cc859710a6 0x10fc48a431f863e 0x7f4339448f888e 0xdcc3e74a578406)) (q (w 0x2c5603b810e9627 0x1cd258bc0770219 0x16341754b19817a 0x129e16a84a69637) (w 0x19d2337c4b10cdd 0x12c425246758962 0x16560e08594894b 0xeda2eec3cb0bb9)))) (q (q (q (w 0x12d429643b7815a 0x23ee12d88fa8a5b 0x1bda580cb011609 0x17b453546f78022) (w 0x25e62f7897894d7 0x2a9a559c1471565 0x17dc36a4aa7828e 0x2c1646189a48dab)) (q (w 0x11c20c7c129031d 0x4fc587447185d2 0x22562f98894961f 0x14524cbc5ed132d) (w 0xb6451e4515895a 0x136e25584da947b 0x1c3a093c1271411 0x230c51d470f8956))) (q (q (w 0x1f4001807e9413 0x31c00280c880fb 0x13fc02b833880ff 0x52c37b40c789fa) (w 0x1bde0a389d88193 0x290a4ecc00b13ed 0xb7c51e49f78be2 0x6ce2f981b29477)) (q (w 0xd9251ec1bd0a55 0x290e179837500da 0x2c76265856b0cbd 0x287a58fc91b14bd) (w 0x1f7c54c4a1f8ac6 0x2a662cc87ca8fbf 0x1f42590c447087d 0x12842614ad595aa))))))))) (q (q (q (q (q (q (q (q (w 0x2c9648d82c49647 0x2c9e12b82b10589 0x1c32594c3750e55 0x6f40d34b2b86ea) (w 0xb12596c1d7009e 0x2cc60978b2f84ae 0x19fa494c2df1251 0x12d42a54b338656)) (q (w 0x169c37b4b358966 0x2cde179885a8def 0x76a59cc08f00f5 0x2cf60278b3b80f6) (w 0xa412685a30445 0x2cfe59e8223800a 0x13b25a0c94700f5 0x234c4bc44ed9252))) (q (q (w 0x14c4ff49298d46 0x216c268886e9687 0x2d1e2d48814968b 0xb8417283c31415) (w 0x13f402b81a09417 0xaf42f141a189fe 0x2d2614b8a6a857b 0x14be27f8a610a5d)) (q (w 0x2d2e42b84d110d5 0x344fec01113f9 0x7ac0f7814b152e 0x340088656969b) (w 0x2d3e0f781eb152e 0x1c00680110cd5 0x29f44054b51909a 0x206a5a9c839103a)))) (q (q (q (w 0x215a5aac8170aea 0x10e427e4b5785e6 0xd343784b598a32 0x1861ac8060869b) (w 0xd66150829f025d 0x1bc641d89f31039 0xa224f9c24911cd 0xa7c0a289110e2e)) (q (w 0x2d7612987d696b7 0x1405281630499 0x2d7e23689e882c7 0x155a4b6c20312d9) (w 0x163c52e4b61873a 0x189c0844b638a4a 0x2d9614d81388c4f 0x2134424857510a1))) (q (q (w 0x1fbc2ba8a9296cf 0x1c00680110cd6 0x66c27f47ef96ce 0x34008813496cf) (w 0xa1a09ac4b1000e 0x85406444b1830a 0x297e0f58a5e96d3 0x2dae434857510c9)) (q (w 0xa7c48881d30589 0x2dbe2ba87d296db 0x2dc613281ef0589 0x22d4145805501f1) (w 0x2dd605e8a7c96e7 0x140e14388b50a05 0xa225bbc4d10b6d 0x2a72552c0f3154a))))) (q (q (q (q (w 0xb6c51a4b798336 0x181a51ac2d505a2 0x181a5bdc0dd01b6 0x3c42204b7d8176) (w 0x11c02c810096ff 0x2e0e19b85169703 0x2e1615382150509 0x2e1e0fd820116d1)) (q (w 0x29f256ec14515b9 0x29ec2c84b8987ea 0x2dca53dc32d153e 0x70454f4b8b8872) (w 0x2e3e5738b8d94f6 0x2e4629781c109fd 0xd525c9c6750a09 0xc9422244ed89da))) (q (q (w 0x2c861ca8b20972b 0x2e5e2f686ff14d5 0x27fa5ccc1ef0f69 0x66c5cc4b9b81e6) (w 0x177424b85c8973b 0x2e861548288973f 0x1d1400680110e61 0x19b2398c745000e)) (q (w 0x2104008800d000e 0x1d1644d88a28cdb 0x4c25d1c1931169 0xe425d2c011000e) (w 0xe462a5854f0a46 0x3c004859d0eed 0x37c3af4ba78026 0x2eae08688a31753)))) (q (q (q (w 0x43c2798b19126d 0x191432486bf0c1a 0xc7c4094937839a 0xc7e2cd8835104a) (w 0x1f6c3ec89b90e6d 0x6140c5828b0fce 0x6403b831f126e 0xbac09284790206)) (q (w 0x26042f28447078e 0x166c2ce83e50822 0x16542a185c90b2e 0x12d428385190a46) (w 0x239c2d68ba70bc6 0xc7e162820703be 0x16242cac59d0ce5 0xb140fe89d1063e))) (q (q (w 0xad41588594863f 0x2ccc3ec4595863e 0x1f8c3f387e10fb6 0x27462ed89a6926f) (w 0xe424b4c18b12d1 0x208a1c8c5c91226 0xcac40e4b198942 0xc7c4e883909667)) (q (w 0xe462ca84e90406 0x165427489d1063d 0x204c17988c893a3 0x37c2cc859b10a6) (w 0x20d43f187670e92 0x47456082b7054a 0x165410184e90722 0x23244aa4ba7863e)))))) (q (q (q (q (q (w 0x1cf41958796975b 0x20723cbc73f0e9a 0x2ebe41c880b140e 0x2ebc5d682f312a9) (w 0x208a3cbc59b0f2e 0x1b6441987471112 0x1b662d687970eca 0x1b643cbc0ed1751)) (q (w 0x1f6c50387d88db3 0x2c1436c87e70fc2 0x177c1b484270782 0x153c48985070a46) (w 0x17242cd83e50a96 0x2b0415b82a50b32 0x13a41c8811d0b2e 0x2e9c18f85950406))) (q (q (w 0x126c2e4439193a2 0xe442a5854f0bb6 0xc7c2ca820309d2 0x9842928672863f) (w 0xe4618f826504ba 0x17041c882bd0a95 0xa1a15ec31f0b8a 0xa942f1431f854a)) (q (w 0x1eec0c587cc8723 0x16562fa89dc884f 0x3400880070f0d 0x22262fa888e8db3) (w 0xc01581a703b1 0x281e070875893a3 0x1f625d3c9d102c9 0x1f025d4c737017a)))) (q (q (q (w 0x228a5d6c735017a 0x1b6244ec1cd113a 0x1c32b46d99062 0x2ebe41f800d0022) (w 0x13d2549c0111525 0x22725d8c507064a 0x17bc381489d80d2 0x2ed603b83669767)) (q (w 0x1a545a94bb785e6 0xbcc195885296a7 0x1f325dcc36506c6 0x19742194bbb914a) (w 0x2ef60ab81da8cbb 0x22725dfc0690219 0xde42894bc18316 0x2f0e0e18a9c8a27))) (q (q (w 0x2f1622f845b138d 0x26f25e3c3370a09 0x85c14449bd87fa 0x17f62fe86e49793) (w 0x17ea5e5c6c309e5 0x19c40a4bcd81d2 0x2f4605a890e979f 0x2eca5e9c0df0eb9)) (q (w 0x24825d9c5091796 0xdd44ee4921899e 0x1c625eac75d08c6 0x4845d6494f929e) (w 0x9e445f811097af 0x2f6623189dc917f 0x2f6e2f7880b070a 0x2f7611a823311cd))))) (q (q (q (q (w 0x153a5efc4e51581 0x1ea18ec321063a 0x1a644ca4be18eaa 0x233a5f1c9e5132b) (w 0xac3d94be5840a 0x2c2e1f28b0a8f67 0x2afa5f3cb070df5 0xe1429e4be989ce)) (q (w 0x2fb62c085e497d7 0x17925f7c0df13c9 0x2b045554bf1847a 0x17cc5bb4aab8302) (w 0x1aac31889e496ef 0xad43bf4bf38926 0x2f360728bcc97eb 0x2fd236dc18b0db5))) (q (q (w 0x1bc3024bf58562 0x17dc20d4bf780e6 0x2fe628c854c8837 0xece2b880ad0765) (w 0x1402088c89b0221 0x2bca5fdc1b90382 0x8ec2f143898712 0x2aae0f98aaa95e7)) (q (w 0x1e8a579c23d15e5 0x153a3d1c155009e 0x13da1c6c4e3071a 0x12845fec9bf0d7e) (w 0x228e03b88a297ff 0x2bda600c59d0f81 0x13ac1754c038d7e 0x259e1958966980b)))) (q (q (q (w 0xd2c01e81b700b9 0x9e42ea80b70176 0x183c46989af0202 0x1aac35186310c4a) (w 0x1dba01ec0df052e 0x184202ec76b0aea 0x11344154101873a 0x64c1aa41b790de)) (q (w 0x189636a88668697 0x1f3a049c3690125 0x62351c67309d2 0x5340e58c0783b6) (w 0x2f120e5c1df00c6 0x302624884950702 0x239a605c3e501ad 0xfbc3944c0d86b2))) (q (q (w 0x29e22dfc5bf0922 0x29e2607c76d1656 0x303c231886f1652 0xc8401c45bf8b7e) (w 0xdd41b987248643 0x303e14f814a94f3 0x243c34183d506c9 0x2852608c899111e)) (q (w 0xfbc4334c13873a 0x30562498491070a 0x2c5260bc5ef106d 0x345d24c19817a) (w 0x3407c4ba58296 0x1a43944c1b8022 0x219c28c8860983b 0x1c9428c8722983f))))))) (q (q (q (q (q (q (w 0x2c0d288b49843 0x21245494c238442 0x309653c888e9527 0x54e02b84fb02a5) (w 0x309e395844d0e35 0x30a60648ba50519 0x271a615c99511f9 0x26ca616c46108ba)) (q (w 0x12ac2da4c2f81da 0x39c3334c31895e 0x23ac19f84329867 0x30d622589bf13ba) (w 0x30de001800501f1 0x218261cc0ed0f75 0x1874061493f927e 0x10cc4f784308187))) (q (q (w 0x30ee10c82888c3b 0x3400380110cd1 0x1c0088664987b 0x1ff43eb4c3f801a) (w 0xd523ebc78f1086 0x28ea620c54b0386 0x2b41444c438b0a 0x110e2238442988b)) (q (w 0x273a623c3990ccd 0xcbc21a49cf8316 0x29e46084c4981d6 0x322608c11d00ee) (w 0xa9446f8a7b0406 0x313615a8b629897 0x206a627c0df0219 0x26725eac71917aa)))) (q (q (q (w 0x313a628c32b01c2 0x314e3f1876700ee 0x31563ed80771755 0x223c59489c11655) (w 0x315647e8c549657 0x315e2fb85f110d1 0x31660a081450411 0x1d82506ca0d0fc9)) (q (w 0x1d6262dc11517de 0x2a0262acbab18aa 0x2f6c38c4c5d90fe 0x2f6e40a875d1036) (w 0x78c38a80df0e19 0x2f4c3ec4c5f9516 0x2a142f788ba97a7 0x20dc405883d1066))) (q (q (w 0xb4419b813a9177 0x318e0fe82c498c3 0x4400680070f05 0x319628c8a728f07) (w 0x319e16282070249 0x2c5a422c845187d 0x20843c14c3f97a6 0x1ca4200870a8f07)) (q (w 0x2086248849306ea 0x2da4634cba5063d 0x10044374c6b91be 0x118c3b64c6d8ea2) (w 0x12442268b2898df 0x1a40874b29892a 0x21a4231876898e3 0x20842268c6c98e7))))) (q (q (q (q (w 0x31be637886e98eb 0x31c2594cc751651 0x1a43854c75817a 0x1c6263bc10d1326) (w 0x1dc47e4c79977e 0x267c3b74c7b8ede 0x220263ec7511036 0x121c248849306e6)) (q (w 0xfc61f887469103 0x174a63fc9971525 0x320640d881916aa 0x320e08686990b75) (w 0x1c3c2a482951285 0x16d24a1c5b5099e 0x1c0444289c50a66 0x321605e8a828a67))) (q (q (w 0x15f2643c2f30f49 0x51462643bf877e 0x313628c81a08afb 0x169c644c57d0cbe) (w 0x323603b8c869917 0x2d6c50b810318cd 0xa1c1448ba504ae 0x237c15e857d16d2)) (q (w 0x15bc23b4c8f854a 0x17a22b7c441088a 0x11e457a828908e2 0x2af4564447181e2) (w 0x17a64108b29184e 0x243a215c2e50855 0x31fc5a84ac980d2 0xdcc6394af58f36)))) (q (q (q (w 0x309e1ba87269653 0x20544088b551129 0x1d9263fc819160e 0x250a648c05d110e) (w 0x1b94379825108b6 0x1bec4cc8369068a 0x31fc2ba888f1116 0x1f6440c8b071022)) (q (w 0x24e440d877d0fda 0x121c2d4859d0b4e 0xd162d18c85019a 0x20624a1c5750ba1) (w 0x1004649c5a90b3a 0x31bc08b87288803 0x3256447899906ea 0x2d6a58bc0d9162d))) (q (q (w 0x19c4224b5b842a 0x1c945688886992f 0x20fa64cc7291122 0x2d445b487ef112a) (w 0x124264dc215108a 0x217c3b584631252 0x80c5b4485f90da 0xa8c07882c50512)) (q (w 0x118c4048a210eba 0x2664365824f102a 0x20445aa86fb112a 0x169c649881b101e) (w 0xd142d18c850b52 0x1b2e0cf8504868b 0xd1664284010689 0x1ca2494c2b518c5)))))) (q (q (q (q (q (w 0x222c493489d913a 0x2bbe12c8aee924f 0x12244be4c63991e 0x1afc1b484f30a0e) (w 0x223c0c584a1088e 0x1f644098999137e 0x203c4088c63189a 0x169c49c86750afa)) (q (w 0x121c0e485a90b46 0xd1415e8c85019a 0xcb21a2cc850802 0xad453143198632) (w 0x203e26889268913 0x164429383c51609 0x1222531c5e50bce 0x163e15a85210b1e))) (q (q (w 0x321420085a9179d 0x13941aa4345868a 0x323e09f82030803 0x226445b85330919) (w 0xde41bf83be891b 0x22244cc88950dca 0x8221bcc4d11116 0x2f4c63c43bf8382)) (q (w 0x222603b8c548a67 0x13441c281e30a7d 0x2c1c4598c0898ab 0x43407485a915fa) (w 0x222c44c86a10c1a 0x1cdc3a8870b00d2 0x121c3a1872f0e72 0x16fc2994afd868a)))) (q (q (q (w 0x2264350860d022a 0x167457e85a91116 0x2664231872c95fb 0x121c3a88117160e) (w 0x167457e85a9023a 0x2dac5294afd868a 0x2b3a529c86510ba 0x15d45204acf8a12)) (q (w 0x215442d885710a6 0x32762d48be69813 0x45c0ef887b0e15 0x1cc243dc2b7058a) (w 0x21ec12b82590afa 0x1d240c585eb0c96 0x72439b85a31916 0x21ee57e82bd068a))) (q (q (w 0x222c3a386cd18a9 0x327e2ce874f0b4e 0x21ec3a581170e16 0x26c243dc345022a) (w 0x21ec3968ca181be 0x1db2651c3450e6e 0x21ec2ce87e91942 0x18346088c3e9943)) (q (w 0x4742994c119132 0x322c2d48c10987f 0x328c43d8afd0392 0x30462d18ca10b5a) (w 0x36448684a11295 0x1dc4448c27021a 0x223c08e844718a6 0x16a461f83ef1332))))) (q (q (q (q (w 0x26fc30686bf1266 0x32842d38c111132 0x168c651887b15fa 0xd142ce874e90f7) (w 0x1a8426e8a869113 0x31bc36a44dd9116 0x277408e8acc9267 0x222408a859d18de)) (q (w 0x80c5c287309113 0x1d2c06c81851442 0x192c62a810d039a 0x22642f586cd0c1a) (w 0x77c38580691116 0x21ec15182c5022e 0x22024a5c3450e8e 0x222c14786a118ce))) (q (q (w 0x118c2d1874d172e 0x16b4243894b0e5a 0x22241a285a70ea2 0x1d342ba8c9c9297) (w 0x22242d684870b46 0xd144a5824f0ea2 0x1a842df8bd49297 0x2bf62d68acd9116)) (q (w 0x2bf25c2c8ad0399 0x4742d48889022a 0x1d8c61e48899296 0x32641c28c728ec7) (w 0x222c3728999111e 0x252c1f78bda9297 0x25c24a5c5ad090e 0xefc0dc89e90206)))) (q (q (q (w 0x2b9c2d18c630412 0x327c3a54afd824a 0x7243858afd0406 0x22245738345090e) (w 0x2d6407c4afd90f6 0x58c0298b5b142e 0x2da418f8289174a 0x2d6615288df1442)) (q (w 0x31641df859d153d 0x168c2d3865f16b2 0x4541528ae70392 0x2bf643d888915fa) (w 0x2f563948beb10cd 0x6145edcb1712e1 0x1b5c3258631039a 0x1ca45ea806917d7))) (q (q (w 0x20525eacae703be 0x304624a853d07de 0x21f453c860b0d42 0x2b9c0ef8bdb0c5a) (w 0x22dc3668c1097b7 0x1dc0e686490c86 0x2f545ed818514f2 0x16a42ce8a9f0a0e)) (q (w 0x2bf40a082030b46 0x22241528ae703be 0x1dc5c24afd90f6 0x2f6e0c280d917ab) (w 0x2bf45c3831f0512 0xa9446f8ae703be 0x2c5a57ec88910f6 0x6f444c89710c1a)))))))) (q (q (q (q (q (q (q (w 0x96439885a3153e 0x2bf412b825b04ba 0x21ec1a28889054a 0x80c32f8b5884bb) (w 0x1af21a2cae70b4e 0x1b447c46bd827e 0x22264bc882690f7 0x23e63af89670ecd)) (q (w 0x1fd2030c1c500c1 0x20fc5a741c585c6 0x1fd611d8adc85c7 0x163a2bec2bd0af9) (w 0xb9c43c458f828a 0x88e0158222907f 0x2ae2289c5ef0a25 0x2cd448448798be6))) (q (q (w 0x259e0a28b629213 0x58a505c3c11415 0xb845f441638156 0x11ce4ba84729573) (w 0x11c2374c5f50dd1 0x2e2c14542ad855a 0x20fe16d883e88e3 0x2ae24dec5f51379)) (q (w 0x95c5b64ab985b2 0x2bf60908c5a95bb 0x32258bc37506c5 0x244427f8287096a) (w 0x2a9c5d28286969f 0x2152123cb35048e 0x28e2529c86714a6 0x2abc1da83c305ca)))) (q (q (q (w 0x20545b589828787 0x2e9251cc74b10ce 0x3246344aa7837a 0x179451b8b1a96b3) (w 0x2cba5b1c149119e 0x6925b5c2b118b2 0x142441a4b6d8372 0x16d426d85d0970f)) (q (w 0x94444288d308ca 0x265c38089bf172e 0x19fa26dc575052e 0x2b9a33fc81d1666) (w 0x2bbc36c4b8b84b2 0x2bbe152896716b6 0x17ac3188c190e81 0xfa41f9867097d3))) (q (q (w 0x20cc532889510f2 0x21c43b085a700d2 0x2fa408e81150e3a 0x222c2f586cd0c62) (w 0x20bc3c287f10392 0x19c612e883b0aea 0x14441cc820d0e1d 0x2bdc52785590a1e)) (q (w 0x1c0c36185750942 0x1b62287c701123e 0x28845ad83550406 0x72441a850f0fba) (w 0x1bec12787850fe2 0x1b942ba85b5099e 0x143e12e883d1116 0x15640c884bd03a1))))) (q (q (q (q (w 0x194412a8ae5026e 0x180400086550c7e 0x4543b080dd0bfe 0x2fc06080bd0e82) (w 0x1e143f8890f021a 0x17ac31887030826 0x14460b88701123e 0x37c3a081150ec1)) (q (w 0x4342888601817a 0x143c2778077121e 0x1b942ba86fb0b6a 0x20f42f586311116) (w 0xa64108450f84ba 0x156c5cb86510a23 0x37406f84670002 0x271c05f80c107a6))) (q (q (w 0x1a4532890f021a 0x47408a871d0ec2 0x143c58383e907e6 0x17ac3808631123e) (w 0x19c441b85a71066 0x202c41e88390aea 0x1fc441d8785105e 0x284c3a8450f84ba)) (q (w 0x18fe568857500d2 0x19c63a58c750e49 0x1cb4438c0691425 0x21c43a34ae58e1a) (w 0x30448748718e42 0x1944329800117ee 0xb2c09582270422 0x1c0448f8a4f0ab2)))) (q (q (q (w 0x19040f081908423 0x181438581d1039e 0xf7406080bd020e 0xb3425084bb097a) (w 0x169c4388211025a 0x31dc06d80dd01be 0x1a4437d85b515ca 0x18fc37284130c62)) (q (w 0x222c38185eb0e02 0x644642874c8323 0xa241478b968323 0x37c4e38afb08ce) (w 0x31dc532820b01b2 0xf4c306891f0ab6 0xfa448788990e02 0x1cbc3a1873907e6))) (q (q (w 0xfd438580690aea 0xfd4396874d0ea2 0x37449741918322 0x29440428c7903c2) (w 0x2dc06886190c1a 0x226412882530176 0x20343be8997121e 0x21638c80690fda)) (q (w 0x119c2ad85111901 0x1a2c4e38653074a 0x37406f8b7b0c0a 0xfec2018c7911fa) (w 0x2dc30686f3123e 0x222c38080850176 0x1c64034890f1132 0x1fb45aa875d102e)))))) (q (q (q (q (q (w 0x1cf440d877d101a 0x321440c40858322 0x48c09080850e9e 0x277a042c50f0236) (w 0x168c04240d181e2 0x6461fa8750810b 0x96412b82c3048d 0x2e3a108c2a5068a)) (q (w 0x1f741528aef16b6 0x96c08a876101be 0x243c08680bd0e82 0x202c03b88990c1a) (w 0x2e2a113c25d0392 0xa2455381bd1896 0xa9454f88df12e2 0x183463b8c78848f))) (q (q (w 0x2d6c12380d91132 0x89c09081230392 0x2b2438a42cd810a 0x31dc57280df1752) (w 0xe9644c860d0a66 0x46c0918121059a 0x2072113c085044e 0x1d0409289b9055a)) (q (w 0xab641c880b160e 0x21fc2838beb0a71 0x77c62c8837153e 0x96c08a8ae7068a) (w 0x72438e8069055a 0xab604282a504ba 0x4745838c8d0e81 0x202c2d38833055a)))) (q (q (q (w 0x180408642ad84ba 0xb3644c860d121e 0x1a438e811d17d1 0x202c15687dd059a) (w 0x21e460e42ad84ba 0x96457381df039a 0x3644b88185154e 0x192c366867118ee)) (q (w 0x17ac44588710c1a 0x2dac15288df1132 0x16421a2c5070392 0x11b44c5895d0726) (w 0x2dac1a28a9e8727 0x18ba1a2c2a50392 0x1d7438c880900d2 0x8445b58393068a))) (q (q (w 0x89c0e482a50b4e 0x484091811b010a 0x48c09083a5055a 0x2162d182ad0236) (w 0x212108c0bd135d 0x2bec3ec40858b3a 0x1dfc1fa86fa844f 0xab639887ef16a2)) (q (w 0xd1649389971689 0x1daa1d2cc7d1059 0xf4e3a68817133e 0x20b43b7806911f9) (w 0x96415644bb8e56 0xacc5a842ad849e 0xfd43bf450f855e 0x2d42288caf50e62))))) (q (q (q (q (w 0x1b12299c2a1053e 0x14445a845398546 0x208a288c24f04ae 0x156e1ee8a7d05e6) (w 0x21e2300c64712e9 0xddc53846198a12 0x2c0443f89268c7f 0x191e0e1852e8c83)) (q (w 0x194640983f50e91 0x19c643c86cf110d 0x20ca345c1ef0031 0x202c41c88350cfe) (w 0x9f45e8824c8cff 0x75c03181a70d8b 0x640aa890b009e 0x21434582c5027e))) (q (q (w 0x1b9c44346cf84b2 0x1bee07089f88dcf 0x75c13e8be10499 0x21c60aa890b009e) (w 0x1ea4bac0850d15 0x66c15d8223022e 0x5540ed81d7009e 0xb1409f81410032)) (q (w 0x554471499f84b2 0x1b3c042899e93bf 0x18c44ab46cf92ea 0x14242ba867092af) (w 0x20f44cb883892eb 0x4f403c8124933f 0x76414580f501e2 0x2d3a09ec1931746)))) (q (q (q (w 0x45458049f98336 0x299653c8acd111e 0x299441b8c5d0e39 0xb140ef888b0d9a) (w 0x2c0c08a8c6e9593 0x1ca41c2888f13ba 0x2b2441d881910ce 0x2a72564c2c503ea)) (q (w 0x137251ac19b146a 0x93c4cf8a65022e 0x64564825b160e 0x325441d44dd810a) (w 0x2b2412d8b0709ba 0x13762d380850032 0x4241ee835f09e9 0x1b3431888cb122e))) (q (q (w 0x1caa1afc8790dae 0xd7e1af850911b2 0x1ac1bb86270a79 0xd7c42d87210a12) (w 0x12842fe435f816a 0x205c40888870a12 0xd7e1af8b551036 0x1c92000c00114ed)) (q (w 0xd7c42a881511b2 0x2364429435f816a 0x2d41af88130e46 0x142444b887886bf) (w 0x1d343a885fd8942 0x17f440846278e8e 0x189c1fa881b102e 0x20541fa874a8bfb))))))) (q (q (q (q (q (q (w 0x3641af824c8c4f 0xa1c144818503a6 0xb8a0e9c1df1936 0x61448888d70c32) (w 0x194431381df0bfa 0x2140f582c303a6 0x2d2a0e9c88b0d9a 0x1d1a171c927068a)) (q (w 0x20a21a2c81107ea 0xd7e1d2857507a6 0xfd43a685750ea1 0xd1426885b716aa) (w 0x93c1d2ca3905c6 0x222c37281d3058a 0x48400c81230d9e 0x1b1a0e9c08509ba))) (q (q (w 0x61406c84f312ae 0x297c5b482870512 0x1d3c05e8509109a 0x64c57443d39032) (w 0xf4c1618511121e 0x1d3c39484a1017a 0x21bc433886110b2 0x640e9886b1032)) (q (w 0x48c09086cf010a 0xfd44ba41d389ba 0x1fac3f387e50fc2 0xf4e3f187370fb2) (w 0x2d54288c2110ea1 0x17f643c88950a12 0x186642d82971811 0x22542fe8acf10c5)))) (q (q (q (w 0x17f6648861910f2 0x21e428481911035 0x6462fe8651068a 0x20543a58a8b1325) (w 0x1bcc30681910bfb 0x222c44c86cd0dca 0x1b941d2419187a6 0x77c162824f1116)) (q (w 0x37c4d943a58322 0x18663b680bd07a7 0x1b1e40c874f0fd2 0x48408d81d3074a) (w 0x7ac51a41d389ba 0x1b921d2c01913f2 0xfd42ba88870c76 0x1f9c3f287e11752))) (q (q (w 0x1fa439b87d90fd6 0x222c57c8ad08c77 0x1c8236bc4d1112a 0x1b5e36b890d141e) (w 0x1d2c54580bd11b1 0x1b5c42a88150e4a 0x1d345a487508daf 0xa5c64048978e5a)) (q (w 0x225c1fa881b0eba 0x14fc1b4849d088e 0x134444586cd0de6 0x1b5c1a2862707ca) (w 0x65455146d78c76 0x77c59782c5055a 0xab604280190dae 0x186640c86190e9d))))) (q (q (q (q (w 0x74c1d2863b055a 0x46c36780850cbe 0x169c26e81230242 0x1d8426d87dc83a7) (w 0x20f441c88370e82 0x1232156c7f10f0a 0x1e6c422846307de 0x1b643b1877f0fde)) (q (w 0xe96151829f0542 0x1faa246c85f1071 0x12342ba87510422 0x20da246cc91112a) (w 0x2c1c63f848d150e 0x302444c860d0dca 0x16da246c88b0de6 0x142423288950362))) (q (q (w 0x20d443f8b970aea 0x20f441c88370ec2 0x252c41787f10f0a 0x1bcc604848d023a) (w 0x6c644586cd0dca 0x2c1c246cc970db1 0x6c408a82af0566 0x1bd20d8c28f074a)) (q (w 0x143c437883b18de 0x21bc43388610a12 0x14ba0d8c28f0362 0xab21d2c2a10336) (w 0x1d02156cb0714ca 0x1fc43c2883909b6 0x183464885111382 0x137644588990dca)))) (q (q (q (w 0x1da4231803d0921 0x1e3c3fe88690e96 0x20c31d84dd106e 0xf65838c7f055a) (w 0x299445d806b0e39 0x1b6201ec03d023a 0x45c15782b314ca 0x24cc433403d807a)) (q (w 0x143c44586a1055b 0x6c41d2803d1076 0x21400c85a70cbe 0x2eba01ec1d30d9e) (w 0x174437c8885110e 0x2114398850907ea 0x19b43bf87ef0f36 0x6c6147829f0542))) (q (q (w 0x142457d85750dcd 0x1fac3f387e50fc2 0x95226ec7e30fb2 0x79430986550422) (w 0x5b45aa8ad1045e 0xb8c44a8c311922 0x2264306888b0dca 0x1c0435784d110ee)) (q (w 0x12841ea89d682db 0xfd4396874d135e 0x2d54520881a83cb 0x1bcc0b6865103ca) (w 0x183438086af1116 0x8443b442e39132 0x302417188150e96 0x222c44c86f30c1a)))))) (q (q (q (q (q (w 0xa3c0d8819109ba 0x14cc1e987e88323 0x20643b6874f017a 0xe943b941918322) (w 0x1d1a0d8c29f0542 0x1fdc42d885709b6 0x1b94648816d0f12 0x37c507416d9116)) (q (w 0xb8e1fa870b0e5a 0x9441fd84030a29 0x1cf42e885b703ce 0x21d45aa881b0e32) (w 0xd1426882e310ee 0x1b9437986af02da 0x5b631d888b0e02 0x20543a58a8b13d9))) (q (q (w 0x186436b816d03cf 0x197c0c881b10c76 0x48409185a7051e 0x1b3c0e9803d0236) (w 0x239c00c403d810a 0x267a0c8c25b02db 0x133c2a78369111e 0x284c3a741b1924e)) (q (w 0x76403181b11032 0x242459a812f037a 0x239c0fb824f04ae 0x644583896d0032) (w 0x6462d38085007a 0x242c0eb80630d89 0x6459a835902aa 0xb0415f803d010a)))) (q (q (q (w 0x13b448441b18322 0x20f44a1883883a7 0xb8e4458b2b0de6 0x20ec4378c6f0819) (w 0x1bcc02e85d0874b 0x1f7202ec88b1382 0x202c3a087611346 0x141c0ec818500ba)) (q (w 0x202c16687dc87a7 0x141c1e9806300ba 0x37c59b88c880bb 0x206c3b787510fd6) (w 0x141c1d2805d107a 0x64160828f1212 0x6c449e8b07010a 0x17601e8191057e))) (q (q (w 0x4bc0aa8b3f1215 0x17408b82af0566 0x642d382c1166a 0x64415f80850362) (w 0xb8c1d2405d807a 0x169c4848507051e 0xace06f88be855f 0x2d406287790cd2)) (q (w 0x9340c280630446 0xa3c0eb81db009e 0xb8e18e8038818b 0x56c171824b01ad) (w 0x8fc15783e5018a 0x24240e182bb17ba 0x17408e8115127a 0xb040d880190b4e))))) (q (q (q (q (w 0xf40428191057e 0x91454d828480bb 0x64c0eb81d902b6 0x25b44738b2f025e) (w 0x3160fb8b350246 0x31415f887106b1 0x3160fb8b350246 0x9240eb81bd0ded)) (q (w 0x25b44738b2f025e 0x21400c81f7166a 0x2cfc0ed4191807a 0x18341af85d08363) (w 0x91644588990de6 0x111c2ba87a10cc5 0x92637f85d50ba2 0x1d4459b806b0f49))) (q (q (w 0x1fa2125c81b0e56 0x20643b6874f1346 0x9161248244850b 0x1d44124c3f50495) (w 0xa14122824b9036 0x640c2819d09f6 0x762122c507010a 0x6c40ad82451682)) (q (w 0x197c48481c303a6 0xa3c15f85a7127a 0x640fb80c50322 0x17408d81210246) (w 0x1d9201ec085007a 0x20443f087470422 0x1fa4108876c80bb 0x18e2062c8190e9e)))) (q (q (q (w 0x25bc38a415b8706 0x168c01e41918fba 0x4e41be815a807b 0x6c655d876082b7) (w 0x9da122c9e50e49 0x1af2142c29701be 0x16ea157c14104b2 0x16a401e42e3898e)) (q (w 0x16a40428018807b 0x2d406c89b2810b 0x2e841618add049a 0x7bc0f58b69171a) (w 0xf415288df010a 0x1e1c26886a6863b 0xd7e33286570cd6 0x19ec40c8bb91055))) (q (q (w 0x12542b986a10dd2 0x19fc0818a790bca 0x2403c813d024a 0x2e8c1278b0706be) (w 0x298a09ec04d00c6 0x4f408d80f908da 0x2a9c5d181d9009a 0x2a7c63582470a0e)) (q (w 0x2b9c597825b04b2 0xf415288df063a 0x7bc4ef40f9810a 0x4f6152858f13f2) (w 0x197c09e85a901f1 0x2cc207cc03d010a 0x4f64b681f71566 0x21409e85a301f1)))))))))) (q (q (q (w 0x3e601e82a511be 0x20cc41a887f1645 0x179a123c8371072 0x296c43c431d9182) (w 0x1e8a1afc1df0582 0x6443f2438383de 0x56e286815a8323 0x21e4129853f0aee)) (q (w 0x190438e887f112a 0x1fc43c288350e82 0x20e4419883b105e 0x2c1c381860b184a) (w 0xf4e6128836874b 0xadc16281df074a 0x2c1c2468225024a 0x21401e8b090706))) (q (q (w 0x7d416243a581f2 0x2c1c24683a50562 0x21401e8b090706 0x18f461643a581f2) (w 0x130c0b3825506fe 0x223c248857910ea 0x30c444384d1101e 0x2d445d786d90942)) (w 0x1d8c549866d108a 0x1abc4428899116e 0x2558e02 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616528745694349412614150),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1425454),(30,138555109597312),(37,126033247002113479417102347),(39,96768768655499),(46,86446682568592477694132326),(48,130302598029450),(51,70376328274008),(62,11678122127),(63,117659959230615),(66,12282347648),(73,6493907013966452818001),(79,126033542186047456325828627),(92,16617195862012337758505627821839409158),(97,14462634676551925514246),(98,86447346651379131237990520),(99,1062978719844090060),(100,1026919683100868776),(104,120409074057373),(106,84629271881429188815798289),(123,914332989407846546),(124,1117019163975934080),(128,111830250545370408986271794),(136,70370489188366),(137,846853145309220565352855535686),(147,2089335797133173826439968242941962),(151,8412526042313250930856),(152,873792345753075846),(153,873796743799586950),(154,124806650757288),(156,14905419600110310195234),(157,873791246241448070),(158,626472622171585122907031265455),(165,107214464712872),(169,15906463915),(173,153825742750172195953230330061010273320977),(176,1035927981531660455),(177,69520023853914703256576147),(178,1035927981128999046),(180,183624683593798),(181,7302553858654636807934968194465862),(182,132503769120814),(199,163425616307353245215308726278),(200,106394327572151328735690810),(208,8707921672960638042284),(209,1053944579064430763),(210,1053937981860438154),(211,1053944578930204810),(216,9150593952648576835612),(217,4103505916690493054526937070523963172245274690),(219,9298276025712023183453),(223,103915594293390),(226,9298244509318174744777),(229,3288653839),(233,623996742093032377854448730280),(242,3992222713777050400699316605526306548263608379),(243,72543445221096600969937008),(255,916177787583101432530488442964),(258,132506990485680),(264,1288077326143430681),(265,1378164161628233746),(269,1094477526070542490),(271,1089973376620331187),(272,1089971177462849682),(273,6973707030560253272199),(275,9150548933144977547322),(290,1288161444487888922),(291,7261716729515651138198683255570470),(292,5111736737221432029928753654849561),(293,76170813101849437205921913),(298,22655974095507974266043734828627803928619307958296),(302,100613904670767),(322,1414199006430904349),(342,106394770402125176441340001),(343,9298244482926673993884),(345,2213875024314851573774),(350,16980582641),(358,8264717858556579635214),(361,1103514963975757970),(363,14794739153262386675778),(369,1932103070188789786),(376,76473745654662473696542925),(380,1544798451580813394),(383,126458200129735),(384,117661167575174),(385,126458133012614),(392,100957481266341228285886534),(396,9335151511563211866289),(397,596757225045801650684908077250),(398,76473265980772509730488508),(399,139100771729578),(400,1049431081818857606),(403,247615514129579596624601300998),(406,9335151511563211866284),(408,12175328519691929477130),(412,119860459298954),(413,128656552321162),(414,1139544312226742453),(418,8486466127797655748697),(421,623994626214584604382704558251),(422,5111781311226121239412233515655368),(426,9298244509318241452204),(428,8412566580757278351528),(431,111230510556022805084643431),(444,21270163250965454835942612282781663298),(449,8633913996643820470441),(452,8892357580805304238225),(454,1085494517279621265),(456,139104597409979),(457,5132063721132225703145775495020688),(459,626471413208682846405227020459),(463,8412728726838417309849),(466,337600322000801179797109143509567678906496),(467,12470512453668838203410),(473,9003105606939358675099),(474,1089988771796639890),(475,133055739748507),(479,8855504605810728960144),(481,73148646149317537614151818),(489,8855446040870543818840),(504,8486186877131357364311),(512,76171219020334484220641449),(515,463918595743858702),(516,8412692696941886718105),(520,9187505488733100589209),(521,3481903),(523,616566986015765833424005963970),(525,1657386792259428400),(529,1026942225639678146),(530,1117015867454570701),(531,1053944579600277547),(533,9150593986187239162008),(539,792729753027223687),(545,986403780672307293),(548,13208337187768711651403),(568,8154375214670621786268),(569,8412701696994047139994),(571,9298240006267967611082),(575,9335079443521531822237),(576,76473450479740094625972418),(578,12765561280206010277917),(580,139104597401773),(582,72543814128965274563510360),(583,9298167934925336166493),(593,15705358563),(594,1859799),(595,16242262243),(600,103366643826731),(603,136355885326525),(605,86447494243329625943932975),(611,3514715),(623,13282196226605859799080),(624,74055672631994578025996458),(641,9187325328253854843050),(649,13577366650333038387277),(651,986403780672577675),(653,1139547610761887961),(660,1135039063399416012),(661,1080994218401956012),(662,1135037413930541228),(663,9298240006267967209642),(665,1116996623987441784),(668,120409073991837),(685,103371644061172647422779414),(690,1058448728716075162),(691,136355885244595),(695,623995230898868868974619549850),(702,139104463233197),(703,13724936103172250435636),(711,1139547061408850093),(712,1117027414004367540),(713,1135041812513849524),(714,66526963794000),(733,1558304301117038618),(734,120960977158219),(735,871585959133831136442225270871),(739,15089733922307694616582),(743,123159598211216),(750,134706416558269),(756,871585959134110364018242748513),(757,3539072),(764,14905550244087023403104),(765,14351864145614343323654),(766,86447051503473951885164656),(767,14499438098204019736582),(768,120409610993820),(769,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(772,102816485294234),(773,3481969),(774,3514655),(775,3547451),(776,13651153631026661179442),(778,76171182131347188388020378),(779,3481873),(781,14647165183078376472610),(782,7017998479299053705291418459914246),(783,3449113),(785,3416349),(786,12987624852548561412188),(787,8855401009271846862937),(791,70374851321870),(792,3547423),(793,14499591248083033849922),(794,14647165200672710262850),(795,1012735900393173226457181380626),(796,14942313105852063088706),(799,12322934004626560786446),(800,41210733378203052683801998240185581624),(801,3383599),(803,76171182140359338062487722),(805,3547439),(808,8634040080387332194393),(812,576493741612023834),(813,1634839654044090394),(814,27808651491857247890653210),(815,16242229475),(817,1089951383434608754),(819,2028448957264014187361744988487686),(821,1116972981198831736),(823,2040035),(824,36574286196933771584536624),(825,100067639132328),(826,1859767),(832,2744448),(833,3514703),(835,3187027),(837,11879653422),(838,990912324880752787),(839,1139540463198052540),(840,3449175),(842,3514711),(844,2842911),(845,100065222598737),(847,1139513522478481561),(849,9187527987488173162608),(850,38690090862204860565749816),(852,1139544312227045589),(854,35063091988392191936053318),(855,3449191),(856,3481959),(863,3416427),(864,35063092006408789468790858),(865,3481963),(867,74961296860325859319349368),(868,1058448728514674830),(869,1058470170803527819),(872,1058466873409495179),(873,1544791853705740358),(874,193521630584924),(876,1008905284121591904),(877,4722848401019082522671),(880,1094478076094660755),(881,4722776358269995270214),(885,132502896591014),(887,139104597278907),(888,5030592244733914468032463946072089),(893,1544784701913481230),(894,1558304301049856026),(896,3440768),(897,3473536),(898,576509136654090262),(899,576519582350270546),(900,7302553858654636807934968194588744),(903,2454431560583041301546289728946210),(907,1053937981860438171),(920,810742502202212376),(921,1049465718582927530),(925,8892357587952331268290),(930,70374851567630),(937,65893393987040003142942866),(938,96768768532615),(941,1053958323832209555),(945,810742502202245148),(952,1085463728873414798),(955,100065357152390),(957,19193315345),(959,963869287847886934),(961,981883686357368922),(965,157236001447953),(966,626472622171585122908373622984),(968,43985431379982),(969,1058449279075868826),(971,119857236893723),(973,1135006073687965820),(975,1139544860908757171),(976,120960977551507),(977,70729023460506727251017897),(978,396364600662237198),(979,1085463728604979342),(980,121510598983776),(981,1630361895557619754),(982,1094478076094881962),(983,8670987648018593210506),(984,100062068416537),(985,1049465169229701263),(986,1040428282691272873),(988,103916399673512),(1003,594245071879327059109264850984),(1007,837768498281513018),(1018,1139542662825058485),(1020,9335151511563212128460),(1031,4722911480553876947000),(1040,106394622395774244099989596),(1055,8892389116998885998797),(1058,1080962878159519856),(1081,1504264404458881094),(1084,13577348635934797389872),(1085,1360149213027319825),(1086,3383583),(1087,9150621011627119288416),(1088,106394622792095409355104348),(1089,157236270161942),(1090,3449209),(1091,13872496542763753201752),(1092,940906973449409311594649436220),(1093,3383424),(1094,2891904),(1095,70375254458448),(1096,8855473062466563088465),(1097,4722884455657577693222),(1098,544999334170386520),(1100,3506304),(1101,2351232),(1102,614061785242683180695452770346),(1103,15839617219),(1104,12987084350772745011217),(1105,157236270161967),(1106,11142315338119512449038),(1107,8965991420966902775942),(1108,126457864577158),(1109,1062978716488294539),(1110,20334198798),(1111,139104596893867),(1112,1139543212648366288),(1113,123623216985055448723996682),(1114,103366643761299),(1115,3514721),(1116,3481935),(1118,3416379),(1119,2213875024314650247182),(1120,9335079445721964413122),(1121,14765744323),(1122,16980418780),(1123,2810143),(1126,963870386218524806),(1127,9335079443522806939842),(1128,1117015867252981849),(1129,3416445),(1130,842274846687830140),(1133,14315123807345938333762),(1134,247615514018863101733507317766),(1135,16980418748),(1136,139100771729562),(1137,1058448728581857446),(1138,1062978718233223343),(1139,132503769120943),(1140,8302030243598127038576),(1141,3416411),(1142,34760011924705551143452694),(1143,2744607),(1144,157785287868430),(1145,138555109933185),(1146,136355549806721),(1147,136354475720833),(1148,896339318646545811890508259356),(1149,12416549017),(1150,157236269916174),(1151,136355885244596),(1152,13208413754460270542886),(1153,8634085096041432768608),(1154,20334166030),(1155,216198623187353614),(1156,9150670557827942449320),(1157,100617059377294),(1158,1035930179346415643),(1159,8590114830),(1160,102816619602090),(1161,132505715417264),(1162,1135030266030686301),(1164,94905289007684416478355482),(1165,1116994424628682904),(1166,972895727079022663),(1167,3449203),(1168,132502963200105),(1169,76171219020309195453202601),(1170,1035929631336022183),(1171,576527279736946744),(1172,139104395657389),(1173,102816753819802),(1174,102815948423322),(1175,2028404384168011861222355525255174),(1176,113643749955256794804297784),(1178,11142315338119445266446),(1179,4908922549543368172693783256186894),(1180,933974),(1181,1761394),(1182,9298244482926741102748),(1183,9150639005139001606187),(1184,129207784136843),(1186,8892393616199057277072),(1187,129207784038539),(1188,1139543212648317098),(1190,1058448728581857422),(1191,61148828598326733016084066016172884016),(1192,1139544862318485724),(1193,15033368672),(1194,2039894),(1196,1558314197728321565),(1197,76472970792326687528386754),(1198,1117027414004408500),(1199,990912328639144083),(1200,139104060407989),(1201,96218677321870),(1202,96218677100583),(1203,9335169527061702738093),(1204,32644945066126123295170586),(1205,12507189738243388162054),(1206,132503769112745),(1207,1585329197751664657),(1208,139100771664026),(1209,1135026963334570077),(1211,13577871088677286715472),(1212,14020088508102268911676),(1213,8412728729038447247554),(1214,74962293209726508034818248),(1215,8412728726839155589314),(1216,9187505493132019597506),(1217,113643749955257344492765209),(1218,1058442130840731787),(1219,1914089222441615402),(1220,9335169527061367455961),(1221,1139544861244612796),(1222,100065222189071),(1223,100067236249615),(1224,120410617782426),(1225,157236001456153),(1226,1292591923102179357),(1227,563016481593032760),(1228,70375254491224),(1229,576511335945879578),(1230,62127373238289),(1232,1292566082363932698),(1233,3210003717241516040217),(1234,8634067138824709439682),(1235,132506990739625),(1236,13356005721448725102666),(1237,134702725243050),(1238,1292603468309790800),(1239,157234122432534),(1240,8590319642),(1241,8590147606),(1242,76472970792326687394119834),(1243,8590114833),(1244,4243161012903637884942),(1245,1657386792527921249),(1246,193522167455817),(1247,3408000),(1248,576529478290440221),(1249,132506722107537),(1250,576529479565672540),(1251,15052993570294320398402),(1252,15200693646216236204092),(1253,576493191252230170),(1254,1103514961828012178),(1255,11585037213481465954351),(1256,70729023428980979902242951),(1257,1540287703315832914),(1258,130307229155533),(1259,13208413754460270772294),(1260,8929066404873044705419),(1261,1558296054712582203),(1262,70375254491216),(1264,1950085030084952078),(1265,1121528814205984976),(1266,19193348113),(1267,43985162944529),(1268,139104060407995),(1269,120960977158227),(1271,284756435538809090376894529542),(1272,1008921229120831632),(1273,1085470876571656359),(1274,873796744135131270),(1275,4612172460518827057181),(1277,1139531665762648237),(1278,4624869764775942602002249773301894),(1279,7158129430352400441490),(1280,544983389170769934),(1281,1135039063399309484),(1282,114852675792886373922201692),(1283,837755298705260571),(1284,73148646153823890047664332),(1285,1080987619922960528),(1286,8855274904080005603375),(1287,8590147601),(1288,129206173646957),(1290,1558314196654506013),(1291,1139543212648267957),(1292,9335169527061367455956),(1293,103366642786331),(1294,1878064824006098994),(1295,136355885252787),(1296,132503702012077),(1297,8154447280511064170674),(1298,599229175598864247485581377675),(1299,1103515515208163498),(1300,1089975025887764626),(1301,8929066404872709161106),(1302,1089992620221554834),(1303,8929215044004330766538),(1304,73148129640483477639479442),(1305,1540314092601540695),(1306,76171182131326297667141807),(1307,9335169527061703000269),(1309,76473487400253688167137481),(1310,1080994218401956011),(1311,157785287901198),(1313,12322888965331752443921),(1314,1540294300318351379),(1315,139104060407965),(1316,1139547609687875765),(1317,8929070911221921120426),(1318,465561775549407417097021457150760245018658),(1319,576524531696156754),(1320,16616688715103144019930474951534026758),(1321,7505115550093248009750285254524978),(1322,626470506330048875623198916802),(1323,132503366434993),(1324,139104597278893),(1326,1139544862318100653),(1327,102816686661805),(1328,129207784546474),(1331,5132063721132041249219137427275970),(1332,76473708761182573084483798),(1333,14020088512500852293692),(1334,62127104802833),(1335,8265136760399987286172),(1336,1504258906229702670),(1337,132506990731433),(1338,1094477525197996179),(1340,131951059804241),(1341,626472622208523650349258932396),(1342,12618090910408166268950),(1343,12618090910408166268998),(1344,13577380161131920097297),(1345,8590319638),(1346,1008885488952279121),(1348,193521630584920),(1349,1080966175620202523),(1350,12987084357369814777885),(1351,1085496717980573866),(1352,1504264404458881038),(1353,1089970077414260850),(1354,139100771164253),(1355,1026919682966675591),(1356,16711598182),(1358,7158183480145401471146),(1359,9335169527061367193780),(1360,846779546699489450),(1362,986399381686542483),(1363,1067478468093370536),(1364,102816753819818),(1365,9335137971074227364009),(1366,76473487157030168680571050),(1367,1053962723422060682),(1368,8634062613231090950282),(1369,9335169526511208620205),(1370,1139539913509036205),(1371,842269349196808334),(1372,9187564041576979701936),(1373,9150287705671201398812),(1374,9150566928848098377817),(1375,72846340947976033335263408),(1376,1139543212648366256),(1377,1035929631335964806),(1378,8634062633022300250250),(1379,1121521663957368967),(1381,73146948904731627220058258),(1385,1139547611231781052),(1386,100063209250887),(1387,1035927977571737699),(1388,14429896806),(1389,1058470170803527855),(1391,623994626140594960057253593254),(1392,76473265980763713637466300),(1393,1085496717980590253),(1395,139100771778736),(1396,96768768688143),(1397,1139547607473193129),(1398,72846193360509896266252482),(1400,1139544862318485692),(1401,139104060121269),(1403,13355929156955920621615),(1406,1288113612510421009),(1407,1116992773347287127),(1410,1053963273782313164),(1411,1117015867252736089),(1412,139100570378413),(1413,123709822804049),(1414,128104850071694),(1415,9298280541963685331113),(1416,91277773661069779199713294),(1417,131953609941073),(1418,19193520150),(1419,1504255606821888014),(1420,8486484121854260568154),(1421,76473598022154291630325941),(1422,15235178663),(1423,9150427333757626589336),(1424,120406858768467),(1425,13208386729564038815782),(1426,9150431837357253959832),(1427,139100503318704),(1428,9298239962828600221777),(1429,9297861653864911741016),(1430,8744810635517526139046),(1431,103366375415984),(1433,1008926170479853643),(1434,16175112368),(1435,1135033558256771143),(1436,114908562800774),(1437,6494042135149681918086),(1438,792729752825888902),(1441,7158129430351393734795),(1443,131953677172822),(1446,1026919682966675598),(1448,1116991675178483832),(1449,1062225701984066208323351543830),(1451,1089997561311977543),(1452,9335079424828491792552),(1453,1053945129424298158),(1454,164713282643592123120496281013406914592793),(1455,1139540463198101691),(1456,13651113095330339184727),(1457,5132063721132262569601880192155829),(1458,1000293334364073782189368819741),(1459,1062978719843836079),(1460,8412557571359201657000),(1462,1053939631262097546),(1463,1116992771535577203),(1464,136901815558313),(1465,8043694750228364476572),(1466,12618090910408166268953),(1467,13872496542763753201720),(1468,8670843516337842946223),(1470,123615100178949695544115210),(1471,990912328102273181),(1472,85837127731351193309552651),(1473,1058466323049701515),(1474,216198623455821838),(1475,8634085101539662078048),(1476,103367622207080622914215958),(1480,9298240006267967250602),(1481,129206173753514),(1482,120410617364555),(1483,563016481593065532),(1484,127005338452137),(1485,66195846802871445708161179),(1486,1058472918575866025),(1487,75264561540101164989128888),(1488,1139513522210095258),(1490,1026919682631098536),(1491,4746653355894328173782950527434919),(1492,963872585039691799),(1493,1288149350664855566),(1494,117659959230487),(1495,1035926881885814886),(1496,1630433370859986986),(1497,563012083009732650),(1498,183623408468015),(1499,1504258906229653551),(1500,100953940049925980071526414),(1501,91282533276818569756532750),(1502,792729753027199111),(1503,157233317101585),(1504,3948013091778749390865),(1505,71636012991137276994363562),(1506,123315045737123898500644930),(1507,1058470171944239243),(1508,846779546430816403),(1509,1914089222441812010),(1510,14351864159359312551942),(1511,8855400996076096520278),(1513,963872585308356635),(1514,26391433527322),(1515,123709420912663),(1516,576529478290374685),(1517,94018646442031),(1518,132503299317935),(1519,9335137998015349260457),(1521,3948017612969287565329),(1522,626470506366924345523415040176),(1523,614085967227338116651662868536),(1526,1139547611231649980),(1527,157234122432529),(1528,1139531664621772981),(1529,4722803382616403951633),(1530,1139528366153859158),(1531,14942159963120948363279),(1532,1139543212648169648),(1533,129206173704365),(1534,576519582752784426),(1535,4722884455657577725994),(1536,16711860310),(1537,15385071005063971299375),(1538,72846377841457033391915177),(1539,96768164479022),(1541,6789090952341407989849),(1542,72846193189353316532215976),(1543,878305843736838312),(1545,12765709912188457246749),(1546,871584749912737490003192111121),(1547,1080987064529297504),(1549,68916815309192502525001883),(1550,1116971880478531599),(1551,9335169524304802873450),(1552,9335119933581074186256),(1553,4908922536848503224489126426689708),(1554,1080943083996848216),(1556,8412557569709464420506),(1557,481935743770664974),(1558,123314123386407213708361757),(1559,70374851567638),(1561,16617195854582279560451134473835200518),(1562,576514084724908058),(1563,119857237680263),(1564,102266795941915),(1565,1094478076094881946),(1568,9298244509318241558704),(1569,626471715477242924437071274165),(1570,950362888019001491),(1571,156546505898354161178027518096747805097990),(1572,1558304301049856011),(1574,76473450479738993033724076),(1575,157234122432526),(1576,508965587872096273),(1579,138554572284001),(1580,1080963428250927248),(1583,72542412068313880431288347),(1584,8670956114573656211590),(1586,1139543212648358057),(1590,9298275989428407902297),(1592,157233317068817),(1594,1288077325338091537),(1597,10552672603038190100527),(1601,481935743770640398),(1603,463919145969459214),(1604,626472622208528154501460738222),(1607,1135039612953878697),(1609,12281905238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fc2bb816702b5 0x21fc44a880f10f2 0x20ec41987030c16 0x20dc3c287f1105e) (w 0x20e441a82470e3a 0xac416281df184a 0x1c043578255044a 0x21401e8b090706)) (q (w 0xfbc36c415b81f2 0x20420b3c77f16a2 0x181a123c3ef129e 0x30405f8c2d00ca) (w 0x37c4d78c15021a 0x1fa43b6872907da 0x20643ca88031096 0xfbc123881484ab))) (q (q (w 0xf54260424784aa 0x1d8443f84a1135e 0x20dc41c8833106a 0x77c12387dd1016) (w 0x56c0b382b1058a 0xe94066811d022a 0x1abc44c88b70c1a 0xe0c381860b0e02)) (q (w 0x3e4042803d1612 0x15cc160831882b7 0x1f7c108873082cf 0x91e1588bf50ec6) (w 0x1c044428167110d 0x2c241c18247058a 0x48408d805d0bfa 0x1c620b3c8990c1a)))) (q (q (q (w 0x89c32881e51502 0x91c16281df02ce 0x17f4062805d09a2 0x56c08d81210246) (w 0x21401e8b090706 0x1c0435788990c1a 0x56e07c87030c16 0x17f4062880f00b9)) (q (w 0x203c4b7872082cf 0x2c1c44c88b70c82 0x223c1bd87d686ff 0x135426b89310af2) (w 0x215443288370e4a 0x22145f3892706fe 0x1ca21bfcb070e02 0xdfc433883b12de))) (q (q (w 0x12340d48167022e 0x226445b860d160e 0x1c645e98a0e86ff 0x59c113865103ca) (w 0x48c2fe80c500ba 0x96c12c837f0236 0x1abc0ad824f04ae 0x3e444c87010c1a)) (q (w 0x7965e7880a82b7 0x321c53883730e81 0x1a0c031805d03ca 0x123444c890b0c1a) (w 0x18342fe41e5960e 0xb14158889903ca 0x56c2c7812503ea 0x79601e80f9010a))))) (q (q (q (q (w 0x20ec44a857306bd 0x182c5838c251066 0xb1458383d30e06 0xf40f28117056e) (w 0x2d444078bae83cb 0x93c12b8259108a 0x56c2c78b0703ca 0x242c09741e5807a)) (q (w 0xb3416280630562 0x22542b9835f1016 0x3094418883b1066 0x1c0c305825b010a) (w 0x163c44c88b70322 0x79408e803d02b6 0x79408e83d301f2 0xe140d985948323))) (q (q (w 0x1fb440688110e32 0x9541fb83fd07de 0x182c44c88b70c1a 0xdf429f42558e06) (w 0x17ec48088db0396 0x7403283d5017e 0xfcc1f489af00cb 0x1d8438e887f059a)) (q (w 0x20ec41787f10f0a 0x9543ee880b1066 0x1c0435788990c1a 0x20da0e5c7030c16) (w 0x72c433881507de 0x79408e81150322 0xf427780f90b96 0x1bec5c4419182b6)))) (q (q (q (w 0x7965d4890e8397 0x9d41058a330499 0x75c031818503ca 0xa3c12381551216) (w 0x93c2b9835f058a 0x59c062805d110e 0x1a5430788850c16 0x17ac38087030c1a)) (q (w 0x48408d858f1132 0xb1414780fe80bb 0x2dc067835f14a2 0x15cc31086cd0176) (w 0x26cc127822f04a6 0x2f4c40788951116 0x20443ae87190e7a 0x1df43f6880d1032))) (q (q (w 0x48c090811b00ba 0x3e4090811b03ce 0x64401e815b010a 0x26cc032810c80bb) (w 0x37c30686af0c16 0x1c2c44c87010e06 0x1d0c39787390e5a 0xfa41a283f509a2)) (q (w 0x2cbc3bf406587e6 0x15cc485835f048e 0x34c08685b700c6 0x26cc30688850c16) (w 0x2f4c44c87010e06 0xd1403284d10e7a 0x219a032c2270d8e 0x48c02e80650c4e)))))) (q (q (q (q (q (w 0x163c0c8811b0242 0x21407c803d02b6 0x2fe202ec5a90b46 0xe0c02782231672) (w 0x4f412c81551216 0x2acc59a8b27025e 0x3e402e808503ee 0x11b421e403d807a)) (q (w 0xf62d3803c80bb 0x13a032c1931749 0x6745e3408582aa 0x31623c843e8177) (w 0x33e095812d0ab9 0x3e653e8b5707b9 0x21207fc78d05d5 0xd3c19c408583e6))) (q (q (w 0x7cc0aa81d68257 0x25240dd8c4c827b 0x59e173834c82b7 0x2cd40c8c5df17c9) (w 0x79611c879e833b 0x79e4a88a1711fd 0x88e18a831701ad 0x311a117c3951609)) (q (w 0x5e403242478742 0x2892032c1db03ba 0x28ba12ac00b01ea 0x110212dc2e506a2) (w 0x257a13ac33501ea 0x7f45d242cd875e 0xc5e5b98504862b 0x31a19ac9eb0c21)))) (q (q (q (w 0x17b443440c78a32 0x222441243398be6 0xd7e596854c869b 0xdf62f685ef10cd) (w 0x220c34c80ed0861 0xe861ba8bf286ff 0xd4e1a9835712f9 0x20da19cc33910dd)) (q (w 0x23ac2dd43a5970e 0xf761b9882687a7 0x8121f4c32b1351 0xb7c53743f38a32) (w 0x21842f9885c881b 0x20ac2f98826891b 0x135e2f987288987 0x62c49f85f51069))) (q (q (w 0x215226dc26b0032 0x1ca226ec8590be6 0x2302276c5f306ee 0x3845f1450d8816) (w 0x218c4ca8c7a8a1f 0xdf419c45118ede 0xcac50a87668673 0x64c064437d885e)) (q (w 0x4fc200442f8432 0xa2c21782888803 0x14560f98bbc885f 0x4c21d2c3a51079) (w 0x305c41e41318332 0x2234440453f98ae 0xcb418c8b1e8aef 0x1d4c18f4595854a))))) (q (q (q (q (w 0x80c18a45fd854a 0x1464570897c862b 0x76400c461191be 0x18662ce87d08c27) (w 0x153a310c6d307b1 0x1532313c49b0586 0x301a31dc51d17f6 0x13140318077029a)) (q (w 0xda445c86b114e2 0x165c30c463d85e6 0x1906071865c8c33 0x19563b282970fc1) (w 0x1f6c3f18c2b0eb1 0x197651f810e8caf 0x230c576858b14ad 0x73425886548ccb))) (q (q (w 0x18b446984130bae 0x12c642d810f0c52 0x2edc0d68049024d 0x1f1c2eb8a45039a) (w 0x104c45c87d50f7a 0x18ac31688d30d22 0xbcc08789070c52 0x141c03b84b10f82)) (q (w 0x164c2a482250472 0x199422384690932 0x18642a985c90ae6 0x77c08d8599057a) (w 0x2eb44738019058a 0x1262ce81210b36 0x2400780130eed 0x139c2a3849d12f6)))) (q (q (q (w 0x1262ce82c50092 0x153430081c3181d 0x2e7c24c897b09d2 0x12c61608ab90236) (w 0xf1421e83250cb9 0x166c5d684e90b92 0x279a2c9c0770b3a 0x5451582f301b2)) (q (w 0x2ebc3bf8ba5001a 0x28842c980070022 0x16642cd859d0aa6 0xbcc34983de802b) (w 0x62c4d145938c7a 0x1d1c3b287e110a6 0x133c1ca85d78b26 0x70c547854b160a))) (q (q (w 0x543e082bb0376 0xa3c2cc866f057a 0x16742cd8bad0582 0x2bb424e836905ca) (w 0x48c2a984b11186 0x1864024811b0242 0xe540d085d6802b 0xf3c3e084cf0a82)) (q (w 0x162c11f829f0b92 0x19bc0e48015028a 0xb0408d828f0b32 0x1674090859b175a) (w 0x12c424e88c315da 0x5630c85530092 0xf3c26783950b25 0x2e942c5823f0b92))))))) (q (q (q (q (q (q (w 0x101c03181d9037e 0x46c15e87c1127a 0x1f2c1b488c315da 0x12c424e80150032) (w 0x4842cd8bad0aa6 0x16742cc80490582 0x55c03d41a18c32 0x2c3c56f894d0da2)) (q (w 0xaf452f835909d2 0x48c00a80190342 0x154c02484b10582 0x96c4c040158c32) (w 0x126c24b85491186 0x18642a980150b86 0x99433940158b36 0x214a024c59d04c2))) (q (q (w 0x1d9448687e11232 0x22e41ef8a71166e 0x18ac31688bd0d22 0x2c141ca810f0c52) (w 0xaf403b80490a3a 0x99c5d6811b0b32 0x12641c383690a96 0x1f042e282c30a9e)) (q (w 0x5920d0c59b0b3a 0x1bac0dfc1d90056 0xa1c07a8132847f 0x684019892d116a) (w 0x6403e89250092 0x2a9c17f88c3047e 0x153c2a5803b0932 0xafc161807f1572)))) (q (q (q (w 0x16642cd859d0246 0x1714130826704ca 0x562ce87c9002a 0x1d9201dc1651679) (w 0x152a024c7e11346 0x6ec0de82c50b8a 0x27445638c0c80fb 0x59401581d900fa)) (q (w 0xaf45878599166a 0x69c1308c0c81eb 0x13c0eb807d025e 0x2cd415e8b0f01ea) (w 0x126024874680fb 0x2eb43dd8797117d 0x172207ac1850b36 0x8443ed41a1882e))) (q (q (w 0xf7c1ce875f0e7e 0x1ad435986310d2a 0x18c0ed814d098a 0x68417984cf01ea) (w 0x2eb4024803b0012 0xaec120859b0f82 0x46c0908123127a 0x2cd415e88e7051e)) (q (w 0x1f40cd81850b32 0x4ba024c619002a 0x1eba07ac26504c2 0xac0b2893d128e) (w 0x12408d81d703b2 0x197c59a82bd01ea 0x154c00a807d0b32 0x1ecc0ec40498c32))))) (q (q (q (q (w 0x6542a581a183ae 0x166403e80490a3a 0xcac5dc88128093 0x208c538880880fb) (w 0x1d744ac88128377 0x8fe288837d073a 0x90600a859d0f85 0xaee0858883140d)) (q (w 0x2cdc1798a150ec9 0x1a441ef837d873a 0xaec314862b11d6 0x186415e839d0b32) (w 0x16745d642bb8236 0x4841e882410576 0x22e41b242419802 0x9062cd82408577))) (q (q (w 0x18a4475823f0f85 0x29f43e1423f821e 0x1f04087862b0d22 0x101e60d8c28879f) (w 0xaec538837d1045 0x18a431688eb1172 0x153c03b8369021e 0xa7c59a840709d2)) (q (w 0x5415e811b0582 0x1864120859d175a 0xaee2cc859b0242 0x151c24e8447047d) (w 0x1dc1e783e50b92 0x292c5b982390a0a 0x5415e811b050e 0x18642a9859d175a)))) (q (q (q (w 0x904162859b0242 0x8fe48281cc802b 0x540c2837d80ee 0x2eb415d82c503be) (w 0x28842cd81210b3a 0x16743e0866f0482 0x152a00ac0190b36 0x17145258b35154e)) (q (w 0x99413082c3057e 0x154c120859d002a 0x7dc02440158c32 0x292a00ac59d002a) (w 0x12657382a504c2 0x3d2120c5ef0f9d 0x64c57382a511be 0xffc4e340498092))) (q (q (w 0x112c24942bb87f2 0x2dc30343cf86d6 0x8fe034823e87f3 0xffe58a83731359) (w 0x101e1de809b0ccd 0x258a20bc00b1685 0x62c4e5444b8336 0x131621489d48963)) (q (w 0x144627f851d0c29 0x16941f188a90939 0x15061ce899a8a3b 0xc7628c83f30639) (w 0xe1c41f84e501fd 0x295207fc2df05ca 0xe7421a4547980a 0x8ee11d85e48a93)))))) (q (q (q (q (q (w 0x27f22c5c06b0e49 0x1dea006c00d000e 0x20d22c9c06b11e2 0x292a2e1c71d1782) (w 0x6fc0eb45c59552 0x7760ee8018837f 0x15e0d2805704a9 0x6be0da81af04f1)) (q (w 0x28da0dac46d1411 0xbe41ec425588fa 0xf6c193836285f3 0xbd417786911172) (w 0x43c2c9862b0c5a 0x2f42c945d780d6 0x148c28c8b048b27 0x195644f87fa8c03))) (q (q (w 0x18cc35886b702d5 0xc3c16483290dba 0x1b042ab84ab0b66 0x128417986ad05f2) (w 0x230424c8a3a8593 0x23bc4f2430f88da 0x3643c8432986c6 0x16ce21e89b5064a)) (q (w 0x164a02bc0570345 0x22c442041a385e6 0xda41b144b38966 0x18b422388b9093a) (w 0x164e195810d1906 0x2b2a332cbbb0f75 0x233c2f24669986e 0x146444f8ae08cdb)))) (q (q (q (w 0x15602a812a8cf7 0x19fe1fa80bd07b5 0xd8a34cc69507bd 0x28744df407d80fa) (w 0x10d46248c328d4f 0xbbc475845508a2 0x1b8c4df870705ea 0x13c03d44358656)) (q (w 0x293a228c90b02aa 0x13da22ac4af0952 0x10d2094c129025a 0xe743718455058e) (w 0xcac4df86bf0252 0x1c343c5872c8253 0x1c0a096c1230242 0xa8c14542c7930e))) (q (q (w 0x11562268490886b 0x2a72356c4e50a9d 0x1ace0c982a103d6 0x272235ac02d0601) (w 0x17be28485ef1116 0x124a35bc0af0441 0x6f454f46bd870a 0x4745d646c18b8a)) (q (w 0x1af454a853c8d8b 0x10e4095453d870a 0x29ec5b88ba48257 0x1af60c9832d0472) (w 0x1b1e0a285890659 0x1b3e15489ab0bc5 0x2afa368c19b1291 0x11ee460847b09c6))))) (q (q (q (q (w 0x76c26683130d69 0xc4e27281590d5a 0x1ad62a58bc306a9 0x1c5a369c58d0721) (w 0x2bcc554892b0a32 0xb1e19582c68daf 0x1b761448717050d 0x2772371c1f70031)) (q (w 0xd2c35a444d889a 0x76420b807a8697 0x1ad612f88e6882f 0x1f0c3e6839d0df9) (w 0x23a46218a568dcf 0x179c18e88c108da 0x13bc28c86550bc6 0xc763ea87cf0f92))) (q (q (w 0x1b743898bc10f75 0x7dc0fe82070f3a 0x23a43e1854d03be 0x179c3478a1f08da) (w 0x1f3c2f687d50bc6 0x1f3447b87d30be6 0x48c28787128dd3 0x1f0c223811b0eae)) (q (w 0x1f543e688f708da 0x2e12287c7d30bda 0x1b43dd818b01be 0x1e7436e87130dd7) (w 0x295c0fb820703ca 0x1f3408d875703be 0x3842c946f58a4a 0x60458286270f86)))) (q (q (q (w 0x1c4c33988ff00d6 0x1bd41628123047a 0x1494291850f0bca 0x17b43ea811b0eae) (w 0x23dc3e985f30f9e 0x17b418e86e90f9a 0xc7647b87d30be6 0x197c063806b0b65)) (q (w 0x1c4c4a88583078a 0xe3c1c388e905d6 0xfcc5ef865506d2 0x1f24277851917f2) (w 0x1f0a287c7cf0faa 0x2c1406f806b0b26 0x1c4c2f0849b11fe 0x15341c7838711d2))) (q (q (w 0xa943dd811b0eae 0xad4339850f0f9a 0x1f5418e82b114ae 0x1f4c2f985ed0f9e) (w 0x1ac2c9438791ee 0x48c2a787130936 0x25a400c8b2d02ee 0x46c3ab832b01c6)) (q (w 0xe3e28387cd0f76 0x2eb403b818b0565 0x129c2d583130f3a 0x1f2439d83ab0752) (w 0x4843dd811b0eae 0x1f0c46189a50f9a 0x177c14782a5071e 0x19cc28783870a46)))))))) (q (q (q (q (q (q (q (w 0xc741588a57056a 0x17cc2f687cf0faa 0x10a2159c8f70fa6 0x12741e0891312fe) (w 0x1f0c46189a50566 0xa9414787c9071e 0xad4339850f0242 0x148c47b82b114ae)) (q (w 0xe1c2ef85f30f9e 0xc743e985ed0faa 0x1c4c5f787568567 0x199a18ec1230236) (w 0x276c04c83bb0086 0x742638c35090a 0x26cc44c860d021a 0x27744cc830d01be))) (q (q (w 0x740c4892e861b 0x26cc08682790082 0x26fc45e88990c1a 0xf9c1f689c6870f) (w 0xca60358328871f 0x4321d5c2bd0fa9 0xf9e162828f1342 0xfb62cf84a70999)) (q (w 0xc8a214c5f117b1 0xc8e24c88c1092e 0x1f0a242c2f30e09 0xdd4447449b8f56) (w 0x164e2ba89c48a1f 0x23921c5c38b12f5 0xe0446d45b38a32 0x48c2c5437b86f6)))) (q (q (q (w 0x20541fa8c868703 0xe043e788670b52 0x1f3a1c0c1210e96 0xe061c088550b4e) (w 0x1bbc21f85670511 0x20da2b3c46d054a 0x3dc21f43818702 0x138424440f7887a)) (q (w 0xa6c30144898a42 0x1fd453d42998532 0xa2425b843e8537 0x12de2cb85630ac2) (w 0x13860e185df0a59 0x254a296c5a30f89 0x15f447a45618b5a 0x14b441c458b91e6))) (q (q (w 0x162c01e87c48a5b 0x14b629685530ac2 0x158609f85251211 0x1ed217ec2fd0999) (w 0x13e418f458b83e6 0x157c2b584a30722 0x1864435455f8b3e 0xf8451746278bda)) (q (w 0x14c28085191416 0x198c19b8441087a 0x29434643e188da 0x19721f0c46d07c2) (w 0x21aa32ec49d06d2 0x197420e868d9402 0xbac40b874d017a 0xe541d683af0242))))) (q (q (q (q (w 0x1ac4008849087e 0x107623687a1064a 0xda440b8a7110ad 0x127428e82c117be) (w 0x120428c85e71526 0x219445c857d142e 0x2b44f2899d0c5a 0xc94199841d01b2)) (q (w 0x11b440088490f42 0x12944a040ad80d6 0x140428c8a0b145e 0xcdc220843d00a6) (w 0x11b41f080ad0cc6 0xaf434640ad8e4e 0x28bc192865c8667 0x2f403583331416))) (q (q (w 0x484091874d0e4e 0xe5449d881708da 0x1409180ac8667 0xccc1e083b5036a) (w 0x22c2056cb051276 0x2e12199cbf902fa 0x19bc27f43e180d2 0x106420f8a66883b)) (q (w 0x107e03489068833 0x1952252c1ed0191 0x240c419451d8a32 0x266459083da8cab) (w 0x27ea32ec7010d22 0x20da23ec47d0556 0x1a92331ca79150a 0xcac3c8468d8bea)))) (q (q (q (w 0x24fc44e46a5906a 0x9742fa87e91056 0x170c40e425d8032 0x77c103825d0fba) (w 0x97600c8b27057a 0x24fc26d85f50fb9 0x1ba603587128b87 0x1bd60ba892b1749)) (q (w 0x1ed426684f907d9 0xfb6539815909ca 0x11c2176c2ed11d9 0xc7c4b881e50206) (w 0x1e8c09744e5854a 0x1be62c083188def 0x107a37dc91512f1 0x1d7220fc7151752))) (q (q (w 0x1bf6386872d18ea 0x1e6a20fca0d083d 0x1bf237fcb510bda 0x192430686fd989e) (w 0x189c436470b839e 0x43c37e8ba88c4f 0x1c56479803c8dfb 0x204a1f0c0df07c1)) (q (w 0x2eaa38bc7191782 0x1a7421847218c62 0x1c5c1ce872101da 0x1f6411389b88863) (w 0x10c600c84310e6e 0xaf42d385a31911 0xabc28c86f68d3b 0xabe0fb8b350282)))))) (q (q (q (q (q (w 0x2f6a390c18517a9 0xb14144828703be 0xf1450447278032 0x2e6a396ca37160a) (w 0x7cc189472f8502 0x1cde0a28aac8627 0x2bb239ccc05157d 0x14aa39ec46d12fe)) (q (w 0x19b239fca3d0e6e 0x1242170c2e10b0e 0x12d4553458787de 0x19b6172883e896b) (w 0x2a320cbc197151d 0x11d451b47418be2 0x11562f8845488eb 0x96a170c2e905c1))) (q (q (w 0x4fc1c1425b86ae 0xd5e2ce850285d3 0xd4a1c1c8df15c1 0x50c2a3435385be) (w 0x3fe17380fe8a07 0x1b5a006c14b0019 0x108420c414b828a 0xabe09f82ae8833)) (q (w 0x2702294c73f0a51 0x2f40e545478be2 0xffe2fb83fe8397 0x91a203c2cb080d) (w 0xaac36042478596 0x1af60cd86bc8597 0xd4a16ec2dd05c1 0xb6c07f42e185ce)))) (q (q (q (w 0xb6e2f6859281ff 0x1442033c5f700cd 0x51416542e78336 0xd4e0f784508597) (w 0x97e131825f000d 0xeca131c4b70ae1 0xa9414486ef0abe 0x11461f7868c8767)) (q (w 0x11b421f839505f1 0x1dac3b084a105e6 0x3643b3890d17a6 0x11e439685e4896f) (w 0x8bc17c4511856e 0x1f84250846d05e6 0x1f9c3f187dd0fb2 0x20e423680ac845f))) (q (q (w 0xf9c06f84b6815b 0x1bdc00c818b00ee 0x15f42d382bf0582 0x1cb42f282b1118a) (w 0x169c23a822f0a22 0x233c160820485f3 0x11b42ef88310fe6 0xf8438e44b785f2)) (q (w 0x77c10380190b86 0x1b6412b8b2f11ce 0x25b417c846d0ec2 0x8bc288857d096e) (w 0xbe601e85a708ea 0x48431882110e91 0x2c141ca83d90d2e 0x214c3b3846d05e6))))) (q (q (q (q (w 0x8bc17c88351026 0x84628884750b4e 0x62c3ae80df07cd 0x89c1a282c9045f) (w 0x169c29882110ca2 0x2b409083950236 0xafc1dc803d0bea 0x1bdc00c80770a0e)) (q (w 0xac4462857d0bc2 0x6d439685e50582 0x11b42d68475160a 0x89e11787d8815b) (w 0xbcc31e869307b1 0x8bc5008746845f 0x8bc1138812845f 0x1dc05685af0b62))) (q (q (w 0xafc16086f70032 0xf042f2849d0562 0x169c01e81b50e5a 0xe54462811b0afa) (w 0x16b423a846d160a 0xea439e40ad8242 0x1cb437780ac836b 0x230c4628b05036a)) (q (w 0x2b62d6847508da 0xb242d785b10c41 0x19542f083b90a0e 0x14c441a872d1412) (w 0x11d4405883305e6 0x89e2fa883911e6 0x176c117c96d0db1 0x168c11342c98a4a)))) (q (q (q (w 0xf447981e7072a 0x196c3d542278b4e 0x1d8417484db01c6 0xa9415b86d90fba) (w 0xbe641a828f0562 0x79447386dd04b9 0xbe44b686d904ae 0x15f441c80c70caa)) (q (w 0x20742d1865f146e 0x9762d38715007a 0xf142c285a91411 0x146430085230592) (w 0x89a164c5e70bca 0x23d423a8b050b52 0x23c2e742278b46 0x2fe42d185911216))) (q (q (w 0x1b6411389510d3a 0xac415282b50582 0xf447a85f50592 0x17d412e42278e2a) (w 0x89e113803d11ea 0x97634286311145 0xd8c24580ed1905 0x97612e80770656)) (q (w 0xfcc27e808f13e1 0xadc0d382af0666 0x242c042813d15ce 0x2c9c097825912da) (w 0x169c0fb8ab30cea 0x300c33e40858e2a 0x12844a28a430a0e 0x168c43584751926))))))) (q (q (q (q (q (q (w 0x97441585a710b2 0x2143db869d10c2 0x1c5441d87e9109a 0x324a09ec729007a) (w 0x73432486831486 0x3074394813d03be 0x136c3db88591076 0x21434e803d0fd2)) (q (w 0x4f62d38715109a 0x53c30d864f03d1 0x9ec0e882290526 0x18b445e841304f2) (w 0x1dc6278b850c52 0x20c08b876d01be 0x1fa434e84db027a 0x2164298884b0f2a))) (q (q (w 0x1edc38a803d0b4e 0x259a09ec84d010a 0x10320d3c2a50b46 0x184427e81030872) (w 0x2e8432f8a170a32 0x2d445b485a316b6 0x4f4152896d034e 0x213438a85a7010a)) (q (w 0x23d401e413d900a 0x84209ec13d04bb 0x178c2b985a9160e 0x2bdc57e881d0a0e) (w 0x128435f860d0f56 0x73441c86450c92 0x1a742e188350b46 0xac42d3883304d6)))) (q (q (q (w 0x81c38e806d03be 0x21400c8715164e 0xf409e85f51062 0x10e4063421184ba) (w 0x1464170865f09fa 0x8545ad8ba10b46 0x1c5411382110fba 0x17d441880850b4e)) (q (w 0x84612e813d007a 0x1c5415281a7045d 0x4f412e803d0bea 0x14b436c41a78422) (w 0x4f401e85f50422 0x207459986408423 0xa3c15b87610322 0x20d4108896d0406))) (q (q (w 0x69c34e87dd0b86 0x17d441887f3010a 0x111c12e803d0e2a 0x2682042c13d044e) (w 0x4f603b8c4f01be 0x1d442d482491035 0xbac0e281210246 0x201c235846910a2)) (q (w 0xf423683390bda 0x6f44844191810a 0x17b412541a79542 0x48409185a90423) (w 0x80c2758550842b 0x69a113c53309c2 0x25b437f8a2103fa 0x7141c58b5b044e))))) (q (q (q (q (w 0x11ac234884d05d6 0x11b419c8191100a 0x4f20d3c085007a 0x69c3f4893f052e) (w 0x640c8886f0eda 0x4f6042846d08de 0x6f427089f303ad 0x1ce40e2820503a6)) (q (w 0x11ac234880512f6 0xce409e81f7166a 0x646042803d08da 0x201c4bd81c50429) (w 0x7dc59a81910bda 0xf42368339027a 0x484108413d810a 0x16a40c8c5a70246))) (q (q (w 0x21401e846d034f 0x2d4412b8726838b 0x1fa44b6819b16d2 0x14145c08285051e) (w 0xc9419885550c76 0x19dc1ef836702d6 0x1a4435788b90d72 0x18e431a8623117a)) (q (w 0xfac314862b0c5a 0x68c3d2810f06da 0x1d3c394806b017a 0xbcc18281210246) (w 0x2164649897b0e76 0x2014425886f0eda 0x197c0e2884d1006 0x13bc2d186270b4e)))) (q (q (q (w 0x11bc19c8531027a 0x10b4223846908da 0x1e9209ec085007a 0x1ac17981a31616) (w 0x169c42c8c9302d7 0x1ca4090874f027a 0xf40d380850246 0x168c16941a7810a)) (q (w 0x23142918601036a 0x4f44f486ef1186 0x69c042856701e6 0x54c2d48a30838b) (w 0x1bbc2c689110b0a 0x168c1c9421193d2 0x159c07981c50422 0x4f404281a7054a))) (q (q (w 0x282c2d483b4838b 0x4f40e2811b01ee 0x8462d180850246 0x8563c885350701) (w 0x1dc20f870b18be 0x9341a9814d0032 0x121c1d780a9015e 0x71408d8121007a)) (q (w 0xc9400282590246 0x21409e82110f42 0x107c10a870a8153 0x5340aa801900ee) (w 0x294055824d0b52 0xc94054843f01b2 0x121c12c82110f42 0x46c090813d007a)))))) (q (q (q (q (q (w 0x2960428123038a 0x3082054c4ed0701 0x13bc194815589ae 0x344b08351160a) (w 0x3642d381631612 0x2a405288c5087e 0x1403d8487007a 0x1e8419281230016)) (q (w 0x58e0d38085027a 0x2a2c0d185f30e9d 0x13bc0aa832917a6 0x286426e83510676) (w 0xebc1d883ad0b4e 0x71408d812102c6 0x121c01e81230152 0x4f43d083250016))) (q (q (w 0xcea0aac1a7010a 0x442f385210a4e 0x1e840aa8257057e 0x69c09e88c50016) (w 0x37c3f440a5814a 0x55654585f30eda 0x58e39485f30e49 0x1d2c433867f168d)) (q (w 0xbcc64985f3072a 0x18ac34885a709ba 0x5540b189e713ca 0x121c05480a501ee) (w 0x46c090813d007a 0x2960428123038a 0x3dc484800506a5 0x146434e81e703ee)))) (q (q (q (w 0x69c2d381c5027a 0x2c142d18a3682ab 0x6d40b588188347 0x11d43a7872910b2) (w 0x48446188c5015a 0x2940aa85a70346 0x4f40d3811b0246 0xdfa052c5a3010a)) (q (w 0x17b441640ad873a 0x114c31c413d9056 0x17b4394415588ae 0x23ac609416b8e56) (w 0x23f42d186290c4e 0x46c2f6876d1032 0x1ac2d480a5027a 0x214091803d02d6))) (q (q (w 0x4f40c8886e827b 0x4f6042803d0b52 0xfd405e85a701f1 0x1a442d188170e9a) (w 0x1daa07cc8fd0c56 0x168c414416b8b46 0x484052816b01f2 0x175a07cc0850236)) (q (w 0x210c3c783f5017a 0x2f62f981630e96 0x2f428c867509f9 0x48c0908363064a) (w 0xc3a05ec13d010a 0xb0444f85e70b46 0x2a42598bf90a32 0x214091848706d2))))) (q (q (q (q (w 0x4b20b5c13d09de 0x2f4342863111fa 0x2f60b580850236 0x2d1a07cc5a901f1) (w 0x17cc05284c3017a 0x95433a80c6817b 0x29404280bd018f 0x2f607c8553027a)) (q (w 0x1e0c3b181cb0e61 0x1f40dd412d8efe 0x1d240e5882480fb 0x23e413c818b1026) (w 0x262449b85070f2e 0x5ae2a9849d07ca 0xda40b585df0a99 0x22f435f88b900fa))) (q (q (w 0x29437e86290c5a 0x214091811b0242 0x6414782030b4e 0x4f44b682a505d2) (w 0x5ae2d480bd01f2 0x195c21888a51049 0x6437e862d0826 0x156c38b88088323)) (q (w 0x9341f280b5126e 0x64422381e5093a 0x73c03e814d06d2 0x18b434884131172) (w 0x645ad86fd0c56 0xac459388e703be 0x5ac2d4812d04ae 0x484052857d0b4e)))) (q (q (q (w 0x4f404281230236 0xe0405e80f90aa6 0x2f604284870be6 0x12344ce83251725) (w 0x48c394886718a2 0xa943f48279030a 0x18a445e828f027a 0x46c3b680e111fa)) (q (w 0x29405e882b010a 0x95c12c8b5081f3 0x2dc107809e825b 0x3f40aa88dd0272) (w 0x16c4f7861d08a6 0x21c00d8037006a 0x4b416281df0112 0x3e42d1886b0b1e))) (q (q (w 0x31444ce8a6d091a 0x4f424388670152 0x1d3c42587951006 0x38409187290242) (w 0x18b430b862911d6 0x21408d876d11fa 0x6e05280bd1056 0x29404280c70279)) (q (w 0xca41b88154806b 0xde070832b1906 0xdc43085a30069 0x20ac00d85310bf2) (w 0x200c425876d0e52 0x46c0528487017a 0x4f42e580850246 0x5742b0401b807a))))))))) (q (q (q (q (q (q (q (q (w 0x242c593812f03b6 0x1c7c01e816303ee 0x18c03b806b0e22 0x214091813d0036) (w 0xa9446f8b588037 0x1db42f98768806b 0x1f942f987e8806f 0x16e2ce801a807b)) (q (w 0x2161b9850913ed 0x112a03ec68100f9 0x7940644087928e 0x21e04387ae8113) (w 0xe204fcb9103b1 0x6fa052c0d7023a 0x2c03d40a9832a 0x25dc16240bd800a))) (q (q (w 0x113c18640c78bce 0x3f6352881c81f3 0x1e44415832b183d 0x43430688990bea) (w 0x26b4086412d8a62 0x5560f984a4827b 0x5762208a2d0889 0x2d720b5c22d16c9)) (q (w 0x6461fd840304a2 0x68e1e384230635 0x43a0d3c05b0f81 0xbcc3e541bb80ea) (w 0x2f120e5c3d9038b 0x79e248849506de 0x83e03b8b1106c9 0x1d5c3898c510f99)))) (q (q (q (w 0x16c3e842118f9e 0x89e1958362842b 0x226430689e50e25 0x8be0c58658845b) (w 0x140a124c2030d59 0x1f0a125c5190d52 0x30dc515424d9872 0x286c3534257800a)) (q (w 0x1d5a12cc39d0a82 0x19b44bf425d80b6 0x8ee11e823a84f7 0x66c16a82d10a09) (w 0xcfc1a384f0850b 0xabe56b87cc8527 0x137a15fc3ef111d 0x229c2b242c98d76))) (q (q (w 0x11417b866685a3 0xc1c1d1839b0f56 0x12842dd83670526 0x22e419582270e0e) (w 0x226426387030d86 0xb5614f8c3a844f 0xc82170c29f0f59 0x2d8440641838306)) (q (w 0x12bc254881f108e 0x1ca4080872a85d3 0x1a439241018e36 0x22644478b5280d3) (w 0x20ac5ba874e85ef 0x13fa17cc81910d6 0x31142fe43078c8e 0xfc4419430d854a))))) (q (q (q (q (w 0xb061608358861f 0x197a0c1c1830b91 0x7dc5a6809f05c2 0x113204fc19b129a) (w 0x2e4451a431b8be2 0x1d02183c19b060e 0x17b44e0432187de 0x8fe0f1823e8653)) (q (w 0xcc622385bd1521 0xa601780290d91 0x10a2017c4cb15c5 0x66c4d5433386e6) (w 0xd161f9867a867f 0x81610283830a99 0xd1e0c9805b0e6d 0x6fa1a9c3f90575))) (q (q (w 0xdc62958a3d027e 0x75a1a2c34517f1 0xbe0ca81ed005e 0x29aa1bfc5430341) (w 0x10fc2fd84470532 0x37406d801f072a 0x42c087867f01b2 0x1bcc318869504a6)) (q (w 0x17ac44c8705132e 0x1f1c3e187571116 0x16c1f287750f7a 0x43e14b8b96803f) (w 0x1cd2129c5750bdd 0x12841f4429780b6 0xe062cf82148533 0xe0e36686a10a79)))) (q (q (q (w 0x9a453d85a50625 0x3f21c5c4a70596 0x23c09280f1025a 0x152c2a78abf06d2) (w 0x8f42c182690302 0x1acc07a805b0766 0x36403182c511be 0xa945bc8a9d0506)) (q (w 0x1ca4450886681fb 0x23d458389831076 0x21f4350862b110a 0x14ac16f84c4825b) (w 0x2d7c61b807a8727 0x93c096811b0726 0x160c2b98a9d0332 0x1f045bc80fd065a))) (q (q (w 0xb1446f86b301ea 0x18c06c82a50212 0x442084c05b175a 0x18c084812311ea) (w 0x1acc07a80fd01b2 0x2eb415282c511be 0x17cc088410980b6 0x3f4084874b0e9e)) (q (w 0x237c35980f501b2 0x16c5d682a5058a 0xcb207ec0630b42 0x1e92084c2a50ac6) (w 0x4241f68111838a 0x1cd446f80f515fe 0xa9416285a10f82 0x10bc453802d00b6)))))) (q (q (q (q (q (w 0x2de403180fd11c2 0x237c3598a9d0332 0x16141d9402d854a 0x1bd40ba8283006a) (w 0x76a07ec2a511be 0x1acc54e80fd005a 0x1acc46a82a5058a 0xb615282c50b96)) (q (w 0xb6016805b0f7d 0xd41708585072d 0xb40fb81ef03d6 0x4ac56d402d854a) (w 0x1bbc15287931282 0x13458e898481fb 0xa940cd82870f26 0x1f141f2813c809b))) (q (q (w 0x198c2cc80d711ea 0x9412b846d024a 0xa40af86c900c6 0x3f432f804d0266) (w 0xa1c45a8237050a 0x1e4c0cd80d90206 0xa9402d86ef065a 0xd416181f5005a)) (q (w 0x8b2026c1f703de 0x16240fa805b11ea 0xa9411c828901b2 0x7bc01a804d03ee) (w 0xfd4108882a81fb 0x1ac4dc41098f82 0x8544d981630986 0xa5c5d68b5f0212)))) (q (q (q (w 0x3f408d81210726 0x7d402d87c1005a 0x16242c6833f03ee 0x13411c828901b2) (w 0x13615281ef006a 0x11ec4c580130bf9 0x3f637782a511be 0x20143f985f51331)) (q (w 0x264c46382f88213 0x26cc3788b070bea 0x2eb4092838d16c6 0x2c1c08482150f82) (w 0x1bbc223810301fa 0x2f74495823d01b2 0x172c46a82970716 0x1242e2819b0536))) (q (q (w 0xb402682c500b6 0x13402485ab054a 0x1cda024c02d00b6 0x16c01680490326) (w 0x1f3c2fb87c4805b 0x5142e08a9e8093 0x6f415281b9058a 0x13602d8737115e)) (q (w 0x3f6413823f0e35 0x22bc0dc85811649 0x1232084c2a500b6 0x42c4d9862907a6) (w 0x4ae2238bad0b02 0x16c09585970b29 0x134084892d01b2 0x2fb41df8b248257))))) (q (q (q (q (w 0x4fc152805b13d2 0x16c09587c2825b 0xb40268123025a 0x4ac23884888257) (w 0x48c096846d0206 0xa94084892d050e 0x2882084c04d005a 0x48408482bd1236)) (q (w 0x263c086410980b6 0x1bb40e2c6310257 0x1f142fa83ef0b72 0x474084802d0f82) (w 0x1f120edc05b049e 0x6f44f4844708a2 0x1f040ed80d912e2 0x76e02d824f0212))) (q (q (w 0x1f142c381c50d55 0x111c47a892d01b2 0x15cc3778a5d115e 0x42415287c103b6) (w 0x99c08e802d00b6 0x71602d82670fa6 0x16c09588f51135 0x7044968ad301b2)) (q (w 0x71457389290372 0x13401682a5023a 0x26643e2412b8212 0x2b4c2238b0711ea) (w 0x24a40fd81c1025a 0x424016805b15ce 0x426152804d0256 0x4ac084859704d1)))) (q (q (q (w 0x16c0a2813f009a 0x3f40248258809b 0x854152812508f2 0x42602d8019088e) (w 0x11b419182ed01f9 0x13f444f83250212 0x111c10a82bd0f82 0xb400c8bad0cde)) (q (w 0x5ec0be85d90ae6 0xd45758201030a 0x165c02d8a4b009a 0x3f62c482a511be) (w 0x1b740d2800b0441 0x16c2c48a4b01fa 0x165c026802d054a 0x12433182f681fb))) (q (q (w 0x17241f28497154a 0x5e40be84fb0402 0xd4525822115d6 0xe4402d8bad0b2e) (w 0xa9402680fd065a 0xcc3bb4109857a 0xa0c0ae840d05fe 0xce03f84fb033e)) (q (w 0x58401984e50a09 0x45c04680910b32 0x85c57383bf0246 0x165c08481410466) (w 0xe44016805b0cde 0xa9402680fd065a 0x2840584033857a 0x984121407f879a))))))) (q (q (q (q (q (q (w 0x172424b8124811b 0x2bac0bc817d0402 0x40c03f808d006a 0xa9407e80330512) (w 0x2eb41be4033809a 0x2bac0c281df0032 0xcc52480351496 0xb4152805b0b2e)) (q (w 0x31645734033809a 0xa9402d8a4b0b8a 0x263c088873480ff 0xb401987c115fe) (w 0xeca046c12300b6 0x16aa048c5850432 0x16c5d640a18ac6 0x1f0458384848163))) (q (q (w 0xcc04688f70162 0xcb2046c05b0f96 0x2c636e8a7b0472 0x1f1207ec5f50929) (w 0xc9c3e180fd00ba 0x1f1c3ba832506b6 0x1761ca82f505de 0x16402581870271)) (q (w 0x91c112863901ba 0x92410a80350732 0x46c12e87cf0b3e 0x1f141b4836d06ee) (w 0x35402e8b1706c6 0xbd430f88b90d42 0x18ac316887d05de 0x1dec3d28a010c52)))) (q (q (q (w 0x1dd4046804d175a 0x1f0457f87c70f7a 0x1b439a80330fa6 0x1c4c016805b0f3a) (w 0x92401a404b80b6 0x125416283690296 0x21f43e786a1040e 0x23dc5d68b1507fe)) (q (w 0x1e7402581230f8a 0xa9402d87c115fe 0x234019804d005a 0x12e27d84e48067) (w 0xd3c11c8a230905 0x12c4f485e30da6 0x22b40e7404b854a 0x146402584fc80b3))) (q (q (w 0x53403b80588097 0x1a7c57381df0032 0x364019802d009a 0x30dc17e8b6280b3) (w 0x29202ec4cd059e 0x17446682230346 0x1b3c2a184cd059e 0x1b7414181e5046e)) (q (w 0xd404885ab0096 0x237c02d82bd0406 0x1640908ae7022a 0xb4152804d0d3e) (w 0xc04266404b8066 0x6145c2405d8b56 0x1414630831680db 0x6403b806d116a))))) (q (q (q (q (w 0x284196406d81b2 0x1742cf806d0dba 0x4ec39088b480bb 0xb6416f852b1282) (w 0x17606c801900ba 0x6402e872106ad 0x5f462c80d903be 0x17642e4405d8412)) (q (w 0xed420884fb087a 0xd5c16e825b16da 0x5f462c88df0b2e 0xb4152811d0412) (w 0x134019869f15ce 0x256c16986ee80db 0x16c2d582fd119e 0x2400282a511be))) (q (q (w 0x23fc2ec843c811b 0xa0c27d808d0766 0x1b4104817d18b2 0xc0028009186e) (w 0x2b9c08e805900ba 0x1a7c025805b022a 0xcc01682a5009a 0x158c23886ee811b)) (q (w 0x2341438a4b0a0a 0x12c62c811500b6 0x1a7c08e8ae7005a 0x23601982a5009a) (w 0x1b7419685630161 0x2461b806d011a 0x16c02e8003000a 0x16408e8ae7022a)))) (q (q (q (w 0xb4152804d0d3e 0x2732025c04b0066 0xbaa02cc0ab0ac6 0x227c21c834f081a) (w 0xf2c02c86dd09fa 0x16c02589e90bc6 0x134090811511be 0x12e019802d054a)) (q (w 0x178c54f87211355 0x1a7c57381df0032 0xcc01682a5009a 0x146427c807e80bb) (w 0x157c253866f00ba 0xcc016811d0096 0x190c1c1404b81b2 0x16c38985f710f6))) (q (q (w 0x1f3c4b881850032 0x77c02d87c500b6 0x32c1e380a480bb 0x15c0018483081a) (w 0xe44578852316da 0x24411c8217046e 0x17410183150112 0x474025897111c2)) (q (w 0x45434f8ae70242 0x237c016804d0066 0x1f32019c05b054a 0x643ab87130dd6) (w 0x13602d87cc8097 0x201202bc59b0065 0x1f5202ec8070bda 0x23d2036c05b0482)))))) (q (q (q (q (q (w 0x1b203fc53f00ae 0x17cc3e9408980ae 0x25c2046c05b0f9e 0xce42ca831f00b2) (w 0x16c03f81210112 0x16602d8427030a 0x1fe02d80150565 0x1f1447b85f10755)) (q (w 0xe203fc05b00fe 0xf8c06b8223004e 0xe603f8058804f 0x16c3e285f10fa9) (w 0x22615e88f680b3 0x24615e805b0565 0x2863ea85ed0fa5 0x3162052c07f00d9))) (q (q (w 0x1be410f80cb8246 0xf840b140d580b6 0xf408d8123006e 0x77c01c81c901aa) (w 0x23201bc0a500fe 0x1fc01b80330b36 0x2c5b64037814a 0xc643638a4b139a)) (q (w 0x87a01ec6f900b6 0x23d437c803d0d8e 0x1fc0e4805b006e 0xb2c6114037814a) (w 0xf6119805b043e 0xf2044c05b0111 0x8cc02d821f00ae 0x3562cb808c807b)))) (q (q (q (w 0xf42a986190565 0xdc0e4805b058a 0xf602d80a0806f 0x28601e801500d9) (w 0x87a01bc0370149 0x8d402d82a501aa 0x87a052c03700da 0x11b421f40d58b2e)) (q (w 0x40e091870c81fb 0x28605080910149 0x22605080590112 0x23d429f82a501a9) (w 0x284044823500b6 0x16843e04037806e 0x1f34157849a8113 0x22604482148143))) (q (q (w 0xca052c2a50db9 0x16c47b40d58b42 0xb1409082688213 0x11b4461411180b6) (w 0x12c06c88e0824b 0x1f3c38981e3170a 0xdc01c81c900b6 0x16c3dd403780fe)) (q (w 0x21142fb86d88073 0x1c4c0f187ce8097 0xac4363412b839a 0x263c07d8036825b) (w 0x1d5a01bc1c900b6 0x12409180370236 0x1fc036805b00fe 0xc94508853a806f))))) (q (q (q (q (w 0x2674536835b041e 0xf840c280df006e 0x1f2c3dd871303c6 0x22e454c84b900b6) (w 0x313c316860b0826 0x1d5c4c780570f76 0x72402d87cf00da 0x5600a811b0246)) (q (w 0xf209cc2330589 0x2bc4046414b802a 0xac401b82c5047a 0x1cec51d415d802a) (w 0xcf4347846d1182 0x52428c8a17113e 0x32c0a582b1006e 0x32e0a5815d0392))) (q (q (w 0x1742f9851d0ffd 0xca02ec4ef100a 0x54046415d8b4a 0x4d401a8c4c82c3) (w 0xd120b1c0370392 0x58c0a381fd056a 0xf4065803702c2 0x3194046403d802a)) (q (w 0x5401b803d0296 0x92c1528c888197 0x50c10180ff068a 0xf40a580cb02c2) (w 0xdc0e4801500ba 0x5415e8058802b 0xdc02d8048806f 0x5600a8109002a)))) (q (q (q (w 0x6402d8ba71659 0xc41f14037802a 0x7dc02d81650eaa 0x432018c0150032) (w 0x2f4334403d80c6 0x23fc1728b0500f6 0x194027859111c6 0x46c091805b01aa)) (q (w 0x8f4088817511be 0x6416281090dde 0x2aac046404f802a 0x5400c82c50222) (w 0xb145f8804f0212 0x14c61b8b3a809f 0xc344958aa90062 0x640c0802d0b4a))) (q (q (w 0xda016c233002a 0x4bc016835f0992 0xd142a7854d0302 0x246c08d8123166a) (w 0x125c162805b0242 0x11b400a80190932 0xb60468109009e 0x6401681f70119)) (q (w 0x46c108402d802a 0xde15e80488063 0xdc2027c02d00b6 0x178c19683190a4e) (w 0x6402d85990b82 0x14e01682bd002a 0x4b40298b090ce5 0xb415e8b7100b6)))))))) (q (q (q (q (q (q (w 0x19ca029c0150032 0xb400a801916e2 0x2b43dd405980b6 0x1f040198bad0f86) (w 0x165c10a81210b36 0x1794223805b005a 0xb402c8589009e 0x16244c58048809f)) (q (w 0x13c02d802d057a 0x11b41da80f68093 0xd4008859b0236 0x13c16e80490096) (w 0xb415e8b710b2e 0xb646f80150032 0x414045834f00bd 0x71c45585010bce))) (q (q (w 0x7ac0ca852103b2 0x5400c8053005a 0xd651385e0805b 0x23da024c06b0c7d) (w 0x23201bc05b006e 0x1f2a025c09112aa 0x18b43da88b90092 0x1cd44d18993030a)) (q (w 0x48c38980df0096 0xdc09080910f9e 0x16c339875703de 0xad414780150032) (w 0x1eec01682b1056e 0x1b402d802d054a 0xb6242801580fe 0x28a201bc21b0fa5)))) (q (q (q (w 0xa2c002803700b6 0x12445a866a8093 0x89c0aa8ae88097 0x200c14c85cd10ce) (w 0x156442687951096 0x13c41058701123e 0x1c0c36184a10656 0x25c4437404f802a)) (q (w 0x1243358217009e 0x13e01b821510b2 0x21840278aaf1055 0x13e024866b015e) (w 0x111c2ef85d510dd 0xd9c1798819059a 0x70c5a8844b00c6 0x1ebc5b383250a0e))) (q (q (w 0x1a0c379804f15b6 0x197c42c88991116 0x1243358217006e 0x12600a804b051e) (w 0xdc024805b13b1 0x16c3e94037851a 0x12e53a82148093 0x2262027c0151361)) (q (w 0x544db4053802a 0x5a41a189c480b3 0x1d430386790622 0x1a0c1b083650086) (w 0x85202ec0151132 0x161410a405f8432 0x1b62b8821480cb 0x129a03fc8a70429))))) (q (q (q (q (w 0x15a410a408b8aa6 0x2462b58214811b 0x1252056c5530441 0x5424840cb802a) (w 0x3de00a85b481ab 0x85207fc0150b6d 0x15b410a41058762 0x44600a85368213)) (q (w 0x124a096c0150ba1 0x542e9412f802a 0x51e2a985aa8287 0x243a0a5c21d0429) (w 0x154c32f4161802a 0x5d62a9895c82c7 0x28620bcc0151331 0x54445417b8aa6))) (q (q (w 0x60600a85ea82fb 0x26fa0c3c0150e01 0x543814195802a 0x68e00a89ca833f) (w 0x28220e0c0151365 0x154c53341c38aa6 0x71e2a98988838b 0x28aa0edc015111d)) (q (w 0x154c4ec41e38aa6 0x7ee2a985dc83df 0x224a0fec553076d 0x1b8410a4203802a) (w 0x83e00a8a4e8413 0x2a7a10cc01513b9 0x154c53d421b8aa6 0x87e00a86da843b)))) (q (q (q (w 0x2a0a110c01517fd 0x5461a4223802a 0x89e00a8658844b 0x2082119c0150b7d) (w 0x541bc4235802a 0x9062a98b62847f 0x15f2121c56f0429 0x542f4424b8aa6)) (q (w 0x9662a98a5284af 0x96a130c015185d 0x154c23a425b8aa6 0x9a600a83a084cf) (w 0x266a142c5531451 0x154c12a4299802a 0xace00a83ce84ab 0xf0a15ac0150a81))) (q (q (w 0x154c2e242c38aa6 0xb3e2a98a4a8597 0xe1a169c5531399 0x5409442d9802a) (w 0xb7600a862e8253 0xb1a172c01517f9 0x5407c42c7802a 0xbb62a986bc81f3)) (q (w 0x1972177c0150b0d 0x154c29442f5802a 0xbe600a870485ef 0x2caa17fc5530831) (w 0x543534301802a 0x98e1318214861b 0x4f2188c5530e6d 0x5403e413d802a)))))) (q (q (q (q (q (w 0x8b600a822c80fb 0x12c218bc0150aed 0x545024319802a 0xc9e00a87448647) (w 0x31a0f3c01503cd 0xb5410a40c7802a 0xb86170821485ab 0xba2117c015045d)) (q (w 0xb4410a42e98aa6 0xcae2a986b685a3 0xd1a19cc0150a1d 0x5415f433d8aa6) (w 0x7e00a801e857f 0xa6a00ac0150d01 0x154c058429b8aa6 0xd601a82148163))) (q (q (w 0x248a10ac6710f9d 0x4c41454347827e 0xb8c02942098412 0x148c58d42e388b2) (w 0x5260a485e70bca 0xd3e0cf84a11795 0x1b0c1638b1909e5 0x169c3e142c7833e)) (q (w 0xd6e2688b2286af 0x1f3a1afc44702f1 0x19c3e2436180ce 0x7f449d43658f9e) (w 0x38c15a41fd87c6 0x1f141f2835e86db 0xd7e3df87c90a1a 0xd7c3ea85470f51)))) (q (q (q (w 0x2b621afc75707ca 0xcfc0c287cd069e 0x27a40ba85071356 0x18e40b5433f8dde) (w 0x94c26c846708ca 0xd520b5c1710646 0x5ac3e781f71442 0x1ef43ba87c70f9a)) (q (w 0x5ae267824f0faa 0x5c614785070259 0xc8e0fb88e70a96 0x2e7410587b9050d) (w 0xc1c24f81630ab2 0x133c0b5819b0646 0x1b94379891f01ee 0x265c0be8187049e))) (q (q (w 0xf9419f87d516de 0x166c3e9835f0eae 0xb3413a877682d7 0x48c4c782dd0f86) (w 0xa9412a80b084eb 0x2058c1c508fa 0x2efc2ac80dd01b6 0x3dc267827b055e)) (q (w 0x1b94306891f0f9e 0x14c0c3889504a2 0x1f545b7899702fa 0x9d438980170162) (w 0x102c20282970246 0x1ef43ba897f081e 0x1d5c1f287bf0f92 0x5ac00c835f04d6))))) (w 0x16943e5859b0fa6 0x2f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616528745694349412614150),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,335),(11,68010084208627617459568755),(12,1425454),(13,2031799),(15,4401669159068066013628762486415382),(19,4381532852081048213366829793575056),(20,1058448728514551943),(22,56630755123222),(23,1085496718316134573),(24,8855491121400662589531),(25,16980295867),(26,9335115480016474161266),(27,74961887160650264221007992),(28,1523770),(29,69519950035413760782499974),(30,19194306586),(36,2031736),(37,842266599142613106),(38,1917034),(39,385050),(41,428),(42,121510666264731),(43,16980582587),(44,180241),(45,183),(46,2535588434585428005264581382651922),(47,102816485367922),(48,130302598029450),(50,139104664068210),(51,7584096344),(52,1080943082922696719),(54,1099002567986659442),(62,8634112174271494750222),(63,7158178972145177116786),(66,4612194984015662899229),(67,8670987648018593210537),(68,12214747222),(69,15705333875),(70,15235440754),(72,15235178610),(73,6493907013966452818001),(79,76170997641389552667320462),(80,109416420787298209658462250),(82,9335106446426121814188),(84,71032878224385271357874344),(86,819754100241612915),(92,16617195862012337758505627821839409158),(93,1058470171944280203),(94,9866182799),(97,14462634676551925514246),(98,1139531116342124698),(99,111230510447942465569562704),(100,1026919683100868776),(101,193520556769360),(103,203417369329699),(104,120409074057373),(106,193520556802136),(122,9187505471139035340972),(123,1693419988130267224),(124,30226724568579882954801181),(126,1139534415481421978),(127,1693419988130267192),(128,7505115550092362133623752429551632),(129,123705527336976),(130,120410684416114),(132,14161436786),(135,4612231017210392829981),(136,1657386792527921232),(137,846853145309220565352855535686),(146,139103322202307),(147,2089335797133173826439968242941962),(148,563013182521303127),(149,91282754637794183448182798),(150,1711436585663037500),(151,193520556802128),(152,7158178969948368552070),(153,873796743799586950),(154,124806650757288),(156,103366241181872),(157,873791246241448070),(158,436897547735482382),(161,1711436585662906428),(163,1117019165787865203),(164,76473450412170705508991157),(165,102816350888050),(169,15906463915),(170,8892357563211104788655),(173,76473450479738993235148974),(174,16980435131),(176,180238),(177,15436898419),(178,1035927981128999046),(179,623996742093032377856395141320),(180,183624683593798),(181,65592158656318525456744563),(182,132503769120814),(184,1711498163213279348),(186,1117027412326383731),(188,6510313560),(189,9335169523761758765171),(190,413),(192,432),(193,75264635254997320633229446),(195,420),(199,163425616307353245215308726278),(200,2454419176951112886146214660423705),(202,416),(203,1085496717980688557),(206,76473450416684750496833712),(207,424),(208,8597218666330316988586),(209,32438948806682),(210,1053937981860438154),(211,1753174),(215,1414190210337841178),(216,9150593952648576835612),(217,4103505916690493054526937070523963172245274690),(218,5132046385739881909824718265483458),(219,9298276025712023183453),(221,19193315335),(223,8486322025807343861928),(224,213014),(225,70730278001254219290083443),(227,9335169523761758806131),(229,12618608874393092939858),(233,623996742093032377854448730280),(237,6510280784),(238,93469629595694),(241,6899902032168378056819),(242,139102986346675),(243,123323420671525002857349186),(247,6899902034917157068915),(253,134705007009907),(254,8154433776309922652310),(255,916177787583101432530488442964),(257,517972787932479526),(258,9335137998562622144688),(260,58639839069350577686233202),(263,63779392733266),(264,8855491097759417761883),(265,1378164161628233746),(266,594266229446409540354056060976),(268,6510313552),(269,9335169523759611019379),(270,626472622134709627167352127603),(271,481918149437308975),(272,517972787932512298),(273,385046),(274,53332421484570),(275,32989308600346),(278,12214992922),(279,481918149437284378),(281,106394770402078996147478615),(282,12987624804171660402780),(285,139102986379445),(287,2515318406800869481699318296150082),(288,5132063720829219372387287820574835),(289,623994324019964650324212531314),(290,1288161444487888922),(291,2332724718724998253256490438705158),(292,132506654998697),(293,139104395567219),(294,119859251167259),(297,4612231017211802509372),(298,9335169526510873321587),(299,106394770402113081545195617),(300,7505115550093174195750185911320626),(301,1067473522573025395),(302,1277980),(303,1026922431410020487),(304,6107389974),(305,68312389427989571186147442),(307,9335169526510470668403),(308,53332488175633),(317,596758131887771846591286796482),(322,851280397144834163),(329,1630361895557537869),(332,50583642456090),(333,626472622134709627167687671923),(342,106394770402125176441340001),(343,1053968768856645731),(345,193520556793933),(346,517964540790104090),(349,123314123386405014953541657),(350,16980582641),(351,66526963753040),(352,1026924631440089256),(353,70730241085215083955568755),(355,8486484121854327742506),(356,15053083657681976754216),(357,6936818046562150465651),(358,990912328974688403),(359,6936818044912748806259),(360,581890458266250536891381235826),(361,1103481976277581939),(362,102816485163122),(363,14794739153262386675778),(364,17780452848009836217045239751548026898),(365,563016481593196636),(366,6107144206),(368,102816485294194),(369,563008783400542234),(370,58830449360938),(371,76170997623352613364146330),(372,1666451723256750181),(374,5132043909858438135867732259070067),(375,1585333595798208599),(376,76473745654662473696542925),(378,8080367511959618904086),(379,72544293987523164351414387),(380,48384350666774),(382,8560329705973458714759),(383,626468692683033505400716730483),(384,1134992877668802648),(385,126458133012614),(387,9298240006267967332527),(390,63779392602162),(391,8486511163792654278743),(392,9334894774494520754291),(393,8892371099301103132841),(394,1085492866602901675),(395,1117024659184558172),(396,481917599077490714),(397,68725987041360),(398,157245263757371),(399,139100771729578),(400,12987070844371909402653),(403,6107389966),(404,563016480385073181),(405,950359589014364275),(406,9335151511563211866284),(408,100953386305342292403920910),(409,68727060832285),(410,916142128071627735384957280306),(412,6510280721),(413,128656552321162),(414,1139513521807401075),(418,9335137998015148032176),(419,9298244509315087335593),(421,623994626214584608231733461167),(422,940906974040123966614305194044),(423,517973337956999210),(425,16617317561419301641822431885672923142),(426,9298244509318241452204),(427,15503933530),(428,8412566580757278351528),(429,108203325485551235583762470),(431,995414829090390172),(432,131953609941080),(434,131956429209688),(438,4243165518152532975645),(445,117269494288329120636485649),(447,72846525437937515333279914),(448,1892466),(452,8892357580805304238225),(455,123314123386405015691821122),(463,8412728726838417309849),(466,9298240005718076661856),(467,12470512453668838203410),(494,1080983763846643793),(512,9298244509318174343337),(515,2028471242300489109506482273075206),(516,8412692696941886718105),(520,9187505488733100589209),(521,3481903),(523,58639396293446864416669830),(525,1657386792259428400),(526,136905037275306),(530,1117015867454570701),(531,1053944579600277547),(532,68725986951197),(533,9150593986187239162008),(538,102815746990234),(539,792729753027223687),(545,986403780672307293),(548,13208337187768711651403),(549,1058448728514699406),(554,1585335794821455960),(569,8412701696994047139994),(571,9298240006267967611082),(575,9335079443521531822237),(576,76473450479740094625972418),(583,9298167934925336166493),(593,15705358563),(602,130304208887976),(605,86447494243329625943932975),(611,3514715),(649,13577366650333038387277),(650,1085463728806281351),(651,986403780672577675),(653,1139547610761887961),(663,9298240006267967209642),(668,120409073991837),(675,68725987016733),(676,12765664862997775466522),(690,1058448728716075162),(703,13724936103172250435636),(709,1085494515534741673),(729,9335137998013403193519),(739,15089733922307694616582),(765,14351864145614343323654),(767,14499438098204019736582),(768,9335137999114123043026),(769,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(772,102816485294234),(773,3481969),(774,3514655),(775,3547451),(777,96768432914478),(778,76171182131347188388020378),(780,2039922),(786,12987624852548561412188),(792,3547423),(793,14499591248083033849922),(795,1012735900393173226457181380626),(796,14942313105852063088706),(805,3547439),(817,131956428898385),(818,91282533294900588231122958),(825,100067639132328),(833,3514703),(835,3187027),(837,11879653422),(840,3449175),(842,3514711),(844,1932092074401251350),(845,100065222598737),(849,9187527987488173162608),(855,3449191),(856,3481959),(857,106665178685613),(858,1085470876437438617),(863,3416427),(865,3481963),(866,117659959173143),(868,1058448728514674830),(869,1058470170803527819),(872,9335137998015013806255),(874,193521630584924),(878,8633923006042299809964),(881,16174686254),(883,104580717454776701725368346),(884,12214992911),(887,139104597278907),(893,7707939638875323974224144726057020),(900,7302553858654636807934968194588744),(903,2454431560583041301546289728946210),(919,66195846811884692344004763),(921,1049465718582927530),(924,596756016009261034817843495081),(938,96768768532615),(941,1053958323832209555),(952,1085463728873414798),(955,100065357152390),(976,120960977551507),(979,1085463728604979342),(983,8670987648018593210506),(984,100062068416537),(1020,9335151511563212128460),(1081,1504264404458881094),(1085,1360149213027319825),(1090,3449209),(1096,8855473062466563088465),(1113,123623216985055448723996682),(1114,103366643761299),(1115,3514721),(1116,3481935),(1123,2810143),(1128,1117015867252981849),(1133,14315123807345938333762),(1136,139100771729562),(1139,132503769120943),(1149,12416549017),(1161,132505715417264),(1166,972895727079022663),(1167,3449203),(1168,132502963200105),(1173,102816753819802),(1174,102815948423322),(1178,11142315338119445266446),(1180,933974),(1181,1761394),(1184,129207784136843),(1188,1139543212648317098),(1194,2039894),(1196,1558314197728321565),(1197,76472970792326687528386754),(1199,990912328639144083),(1202,96218677100583),(1205,12507189738243388162054),(1207,1585329197751664657),(1208,139100771664026),(1209,1135026963334570077),(1212,14020088508102268911676),(1215,8412728726839155589314),(1216,9187505493132019597506),(1222,100065222189071),(1223,100067236249615),(1224,120410617782426),(1227,563016481593032760),(1235,132506990739625),(1236,13356005721448725102666),(1239,157234122432534),(1245,1657386792527921249),(1246,193522167455817),(1249,132506722107537),(1251,15052993570294320398402),(1255,11585037213481465954351),(1257,1540287703315832914),(1258,130307229155533),(1259,13208413754460270772294),(1264,1950085030084952078),(1265,1121528814205984976),(1266,19193348113),(1268,139104060407995),(1271,284756435538809090376894529542),(1274,873796744135131270),(1279,7158129430352400441490),(1281,1135039063399309484),(1315,139104060407965),(1318,465561775549407417097021457150760245018658),(1323,132503366434993),(1324,139104597278893),(1328,129207784546474),(1332,76473708761182573084483798),(1333,14020088512500852293692),(1342,12618090910408166268950),(1343,12618090910408166268998),(1348,193521630584920),(1352,1504264404458881038),(1355,1026919682966675591),(1358,7158183480145401471146),(1362,986399381686542483),(1367,1053962723422060682),(1368,8634062613231090950282),(1370,1139539913509036205),(1371,842269349196808334),(1373,9150287705671201398812),(1374,9150566928848098377817),(1376,1139543212648366256),(1377,1035929631335964806),(1378,8634062633022300250250),(1386,100063209250887),(1395,139100771778736),(1410,1053963273782313164),(1411,1117015867252736089),(1414,128104850071694),(1415,9298280541963685331113),(1417,131953609941073),(1418,19193520150),(1425,13208386729564038815782),(1428,9298239962828600221777),(1446,1026919682966675598),(1459,1062978719843836079),(1463,1116992771535577203),(1467,13872496542763753201720),(1470,123615100178949695544115210),(1471,990912328102273181),(1473,1058466323049701515),(1482,120410617364555),(1483,563016481593065532),(1484,127005338452137),(1485,66195846802871445708161179),(1488,1139513522210095258),(1490,1026919682631098536),(1494,117659959230487),(1496,1630433370859986986),(1497,563012083009732650),(1498,183623408468015),(1502,792729753027199111),(1506,123315045737123898500644930),(1508,846779546430816403),(1510,14351864159359312551942),(1515,123709420912663),(1518,132503299317935),(1531,14942159963120948363279),(1532,1139543212648169648),(1539,96768164479022),(1541,6789090952341407989849),(1545,12765709912188457246749),(1568,9298244509318241558704),(1574,76473450479738993033724076),(1575,157234122432526),(1584,8670956114573656211590),(1590,9298275989428407902297),(1592,157233317068817),(1607,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c3ab83e50651 0x147c29380a48163 0x77c2408214814b 0x2940a28ae70dba) (w 0x5d411c8507047a 0xa9437789e90ae6 0x1efc3e480b10faa 0x5c3e287d307ca)) (q (w 0x5ac2cd85a50f96 0xf942a3401786be 0x183418e40a58eae 0x5c058c7bb00a6) (w 0x51616f842a81b7 0x6242bc870f0891 0xabc1a781ff09e2 0x247c35787750f96))) (q (q (w 0x1a240cf86c3030e 0x13bc3de87c705ae 0xf940ed83d10b4a 0x12041b0416b860a) (w 0x1f240b587cd02eb 0x5d20b5c3e50f7e 0x5d61f287bf0f92 0x1fe42788249055d)) (q (w 0xc9433981750f9a 0x179452c895b0562 0x5ac17583c90752 0x1f0c0e38507028a) (w 0x113c230845d06d2 0x76c36187d5088e 0x1f4c0cf854702f2 0x1eec1f287bf0f92)))) (q (q (q (w 0x36c3e280cd002e 0xaf41b040cd8eae 0x1f141f285470faa 0x336066875701b6) (w 0xd82087c463021d 0x35422787c304ce 0x5f4350810f0faa 0x1cd420484150fa6)) (q (w 0x1eec06d87c5019a 0xf943df87c9002e 0xf040e140178eae 0x109453480cd960a) (w 0x1f0c2238487002e 0x1c2206ac757089e 0x1abc4f187cb055e 0x1f1c066818704b6))) (q (q (w 0x16b43e780170f82 0x36e1788480819b 0xdbc31c86b90199 0x117423087bd0f8e) (w 0xda43e780d501b6 0x113c3e183e50196 0x1f243df84470eae 0x1a82066c3e51512)) (q (w 0x5e2066c0cd02fa 0x1cd2066c0cd07ca 0x843ba87c70172 0xbfc37340b98f82) (w 0x38c22985490172 0x29fc01987bb06da 0x14c34a84c714fa 0xf943df87c90f86))))) (q (q (q (q (w 0x1f1400b87c10eae 0x96c28d40b9819a 0x11b43df87c91302 0x5c06687c50172) (w 0x96c1cf8bac81ab 0x1efc3e480d5038e 0x3343e280b908da 0x26bc3dd40b9802e)) (q (w 0x1d5c029860d0066 0x70205cc0b9002e 0xf6c1ca843f01b2 0x1f243df898108d6) (w 0x14c34a8a7d0f86 0x33600b87c107ca 0x33406ac5470f89 0x2e43ea875707ca))) (q (q (w 0x1d5c1f280d4819b 0x10845d640d58faa 0x5c05c80cd01aa 0x35600b8bd6819b) (w 0x29605c80a50fa9 0x3343e9801f0e69 0x2943e280d514fa 0x2e43ea80530d2a)) (q (w 0x48400b87c107ca 0x46c00bc0a50f8a 0x2963488186803f 0x2eb205ccbad0445) (w 0x16945d640cd9276 0x36e358819e81ab 0x6fa071c7330031 0x31a087c13f0326)))) (q (q (q (w 0x67c10c860b088e 0x1eec19387c2818f 0x44c463810c828b 0x171c303868700e2) (w 0x2fc06089c711b6 0x234415f89bd06d6 0x1ef43ba87c70fa6 0x121c49d87c1085a)) (q (w 0x274a089c053116e 0x234408982ef077a 0x121c49d87c10fa6 0x186402988b70d2a) (w 0x44e3dd83810f96 0x44c3e2893b17ad 0x44e49d87c115aa 0x76c00b81170d35))) (q (q (w 0x5e1f2801f0f8a 0x20ea00fcb0d0019 0x16c3e4416b836e 0x716284834e82eb) (w 0x1c8a0e3c69900a5 0x26344f041ff98e2 0x5d417542158302 0x8f60ba897e8473)) (q (w 0x1a008c1750021 0x5d4208400782ea 0x9460ba847e8493 0x2a5a064c1750191) (w 0x5d45a6427582ea 0xb5e0ba8358852f 0x11ca16fc1751749 0x5d418a42eb82ea)))))) (q (q (q (q (q (w 0xbfe0ba838885e3 0x3d2006c1750019 0x5d417640f582ea 0xc160ba873885db) (w 0x97a0dac1750369 0x5d413d425f82ea 0x5560ba815484f7 0x27a160c1750581)) (q (w 0x5d41a2409f82ea 0x7e0ba801e862b 0x74a0bac05b0f89 0x25ac1d34323868e) (w 0xb40e383bb0136 0x70401f807505e6 0x541b3403f82c2 0x26e02d87bc802b))) (q (q (w 0x2de04d80b716f9 0x15320e3c2a71791 0x24742ae42ff85fe 0x112c0b243298982) (w 0x794056433f8d92 0x2adc304800c83cb 0x2a21a2c19b0896 0xc2407b40a9827e)) (q (w 0xca09fc4d50982 0x54c0bd43479276 0x5ee187881082a7 0x76a187c05b0f9d) (w 0x181217cc2f906ba 0x26c30343598136 0xd7e04d88b286bb 0x271a0d9c09b0365)))) (q (q (q (w 0x26c31943618136 0xdb604d85fa86cf 0x18da1b8c09b0bfd 0x26c52643778136) (w 0xdf604d85c686f3 0x49a0c7c09b031d 0x26c5e241278136 0xe1e04d8bf68707)) (q (w 0x8fa1c4c09b1799 0x26c15d423f8136 0xb6604d82d88577 0xdea1c5c09b071d) (w 0x26c07c437b8136 0x64604d819081f3 0x20f3c09b03cd 0x26c1a940018136))) (q (q (w 0x17604d805c86a7 0x295a01fc09b007d 0x16c18e409b80b6 0x49609281b4863b) (w 0xbb20dacab505cd 0x19c43442e7854a 0x36e06d8b2285db 0x1e9a17cc2f902c1)) (q (w 0xdb4301438d80f2 0x3fc4428186871f 0xe4e02d87768723 0x521cbc0d90219) (w 0xcbc1ae401585e6 0x10cc00e83a306c2 0xb740e08299044a 0x89602984c701c2))))) (q (q (q (q (w 0x52615c82510291 0xdac1b183410431 0x30a128c0530d06 0x15cc096429986e2) (w 0x7560ea80188573 0xbd2197c1f90031 0x113c0bc42f581b2 0x11402382e48683)) (q (w 0x2fc1ea8376808b 0xdde359801886e3 0x620c9c1930031 0xfc411439b956e) (w 0xd1400c403f8f02 0x2184094886e868b 0x7ac05441299056 0x11c00a40a980b6))) (q (q (w 0x274c1238071021a 0x1a4445c816906de 0x5e40ed80c10c62 0xb40c08187033e) (w 0x3bc0e3404785e6 0xbcc0b48378838f 0x43a0b4c6d506e6 0x248406d410f83da)) (q (w 0x7ae0c2814d069e 0x46c3e18c130ead 0x91e468836483db 0xbfa11fc3ef047d) (w 0x2143e741f983f2 0x2163dd87570f9a 0x1f0a179c3710715 0x1dd43dd875701f2)))) (q (q (q (w 0x194a07cc7c50f8e 0x4f217fc213070e 0x117c097413d80c6 0xdf41c5812f86d6) (w 0x5f40e080750d42 0x189217cc16105f2 0x12b44dd42ef85de 0xfdc0f3436b8956)) (q (w 0xd8609789bd06c2 0x6ca17ac2f50381 0x19c36a89bd07ee 0x2c12033c36b06e6) (w 0x496133846d024a 0x446149850b0221 0xcd20d9c96501b5 0xb6c096844704de))) (q (q (w 0x1f12137c0d90aea 0x7e400c42938236 0x1e603c801883f3 0x3a41be80b70375) (w 0x3a40728126816f 0xcd623b84408377 0x252462681b90629 0xe2c023415b82b6)) (q (w 0x6e61928bb4808f 0x2c4c17c812f05e5 0x1eec3ba87d506ca 0x1a0c0be86a10f8e) (w 0x16c058412f80a6 0x32c22a83dc8163 0xc9c08b86e88197 0xbce3dd87c301f2))))))) (q (q (q (q (q (q (w 0xfbc17a42f980b6 0xdd408e871285eb 0x16940d38bad057e 0x16c3e980b10f8a) (w 0x1ba408b87568163 0x18340588161135e 0x166402d87bb00a6 0x1d5c17a82928163)) (q (w 0x69c0e0824d01be 0x1f52149c7d30f76 0x1f343e784271766 0x11e452342bf855e) (w 0x313c283875705eb 0x16c3e58077069e 0xafc029860d0316 0xc9e02d80b1009a))) (q (q (w 0x83414e83590cc1 0x6bc039806f012e 0x3ec13089cf045e 0x1f0c1268145069e) (w 0x62c3e5877501f2 0x2c402d81810c1e 0x16c15f85cb064e 0x69a037c04d0162)) (q (w 0x1bc039c93b025e 0x3e602d80190f8a 0x3ee11f86190fa5 0x1f143e780f90b96) (w 0x24ec0d387cb0f8e 0x2c400c806f00b6 0xbd45d8844080df 0xe5422140f988f2)))) (q (q (q (w 0x9c4192855d12f2 0xabc0e289a904e6 0x13403980d90f96 0x5f437987cf02ea) (w 0x65435f8187123e 0x1ce02d87d50162 0x5d437481170109 0x1f54039810d00b6)) (q (w 0x1ce02d80530c1a 0x24ec30c88d112dd 0x9cc2b98713061a 0x3e42f28117072a) (w 0x1d5c23c82b7018a 0x5f435080d901be 0x21602d81950d7e 0xd74223838b02f1))) (q (q (w 0xd0c14780430bce 0xd3c11382210a0e 0x8c44eb857e818b 0x15742ac839907ae) (w 0x444023414584ee 0x514106860309a6 0x6241b6835d0dbe 0x1b3405f80c5031a)) (q (w 0x61c48f86af02fa 0x65435f81810c1e 0x1834086801d0b96 0x5e205fc1c100a6) (w 0x179c14c844706a6 0xd0c04b828f0086 0x68c11384f70a0e 0x16c3ba87c7069e))))) (q (q (q (q (w 0x43400e81950d7e 0x10e0e080530c1a 0x26411884d3071d 0x9dc2ae85590652) (w 0x183c0c3891f0d5e 0x6ca05ac0b50302 0x83413682d909a6 0x6340c480b5012e)) (q (w 0x2fc0d38043030a 0x2c43e582af002e 0x18c02d87750f8e 0x14c306810d003a) (w 0x3ec0d340438382 0x172c04280431276 0x1bc0ba804d00e6 0x1f3c3e380b10f96))) (q (q (w 0x10e02d82f300b6 0xc241ae83830da9 0xd94548807510e6 0x9343ea8335064a) (w 0x1a0c3e387750f9e 0x58c0be80530d42 0x36402180b100b6 0x91a037c0e501d2)) (q (w 0x1bc30c80739276 0x1ba41b1406f80b6 0x11043898325070a 0x1f3c3ab8479022e) (w 0x1a0c06f80d900b6 0x16c3e1806f00a6 0x1be02d87c501da 0x6441fe83670185)))) (q (q (q (w 0x3dc5bb851307ee 0x166c3e98b6f09a2 0x16c3ba87c7034e 0x89c04b8295025e) (w 0x14bc3ea81850346 0x1b9436681630152 0x1f3c3e5801d02fa 0x704029860d021a)) (q (w 0x16c021806f0162 0x255403387d2810b 0x2140b485cb09de 0x1a543e587750f9e) (w 0x14c35086cd0d06 0x13bc058805b02fa 0x702021c42d0086 0x1bc02d80430226))) (q (q (w 0x10e17c805b0f8a 0x93403b83310da9 0x1a0c027801901b2 0x640be80530d42) (w 0x88a033c05b0f9e 0x1f12037c24d0226 0x10e02d804300ce 0x94419c80b70575)) (q (w 0x1c4c3ba87c70dd2 0x1cd4033c0530c1a 0x16c06f8757022a 0x1c4c029860d13ca) (w 0x2eb4149408580b6 0x1d5c49d81150c32 0x1dc205ac05b01be 0x313c03187a703d6)))))) (q (q (q (q (q (w 0x14c30681170eae 0x7dc058805b0f96 0x16c49d86c4816f 0x21405b80b50382) (w 0x24d2042c04d0086 0xa6205ac01900ee 0x88c0f3804706a6 0xdf43ab80f90faa)) (q (w 0x37c07480e5049a 0x1a843ba87c701b2 0x1f2c1a7834302fa 0x16c0ca86bf0316) (w 0x2d40a8804f0162 0xabc0c082e50c96 0x2c43e580190316 0xe2c0ed40b580b6))) (q (q (w 0x50c22d845f06f6 0xe24148821f0456 0xd7c0f080c10376 0x263c3328161126a) (w 0x1f1c3e580190e26 0x5f437980e90eea 0x60432580530c1a 0xa54109821e816f)) (q (w 0x193432981e9026e 0x24d41c48359029e 0x1f2c08380c10cca 0x69c07280e90eea) (w 0x1f540c0864b1276 0x2c40ca86bf01f2 0x62c06c80df0eae 0x20c58a805b049a)))) (q (q (q (w 0x1afc07c87d5016e 0x69c02981950c1a 0x37c12687571276 0x2c4298805b01b2) (w 0x20e05a80190316 0x25c11482ff0219 0xc6411781c10c1a 0x1dd405a808300a6)) (q (w 0x16c02680850032 0x45c03340838086 0x37c3ab81150e6a 0xd843ea406780b6) (w 0x25c147835d062a 0x7640c281a304f2 0x434031801d00e2 0x604350860d0c1e))) (q (q (w 0x1dd43e3817d00a6 0x16c2cd87d30382 0x19c041804303ee 0x1f54231826880e3) (w 0x47438981150eae 0xaf40a3408580b6 0x2145d640b580b6 0x2d40e0808580b6)) (q (w 0x19c058804300e2 0xda409e801e80e3 0x2145608bf90562 0x16c5d688fb11ce) (w 0xb405880a903ee 0x186449d893911a2 0x16c3e5806700e2 0x7e02180830162))))) (q (q (q (q (w 0x13f2016c3d112a9 0xdf428380210372 0x11a033c36104de 0x1f4c01681a706be) (w 0x1dc111825100ce 0x1dd43e380e9049a 0x1f540be86f30d42 0x1a0c306816302b6)) (q (w 0x1f2c0c3891f00a6 0xb600c804f0032 0x7c016806f0031 0x20c02d80b10086) (w 0x5d400f8019009e 0x183401c831d0072 0x32c176401f80a6 0xb6177816b07de))) (q (q (w 0x76a01cc31b0f85 0x31b2021c17b1122 0xb92023c1db0852 0x247c2ae8395172a) (w 0x6c419c4067830e 0x118c11a406f8e1a 0x1be180806f18da 0x62038c1f50031)) (q (w 0x57c00c40838336 0x2a60ab8018810b 0x62058c1d70031 0x7240d240b583e6) (w 0x2fe0cc8018816f 0x62040c1c90101 0x7c400c40c182b2 0x3160e4875a8187)))) (q (q (q (w 0x62065c1ef0031 0x2a7400c40df84ea 0x3a64ff801881cb 0x62076c7af0031) (w 0x1dc400c40f9852e 0x41e3aa801881f7 0x62088cb0d0031 0x2ef400c411385ae)) (q (w 0x4de5cd8018825f 0x6209ecbdd0031 0x68400c40bb8176 0xee01d80188287) (w 0x62006c00d0031 0x3d400c41458aca 0x53e0da801881eb 0x620abc6b50031))) (q (q (w 0x2d9c00c4159882e 0x57e368801882b7 0x620b4c3130031 0xd2c00c416b837e) (w 0x6262d9801882f7 0x620c5c2e70031 0x162c00c418d8a2a 0x65639780188323)) (q (w 0x62043c0870031 0x10dc00c415582aa 0xbe01780188333 0x620cdc2c10031) (w 0xc1c00c41a185a2 0x27e04f80188347 0x62014c0290031 0xdfc00c41a5867a)))))))) (q (q (q (q (q (q (q (w 0xde01b8018834f 0x62098c1310031 0x82400c410f821e 0x6c619f8018835f) (w 0x620d9cb990031 0x1b8c0584019871a 0xe601c87d4836b 0x7a0dccb07132d)) (q (w 0xe5c0f141bb84d6 0x177c16641bf803e 0x543e081bf116a 0xc940ad81b100c6) (w 0x7c04181630a0a 0x10e40f2831e802b 0x68c00a800503c6 0x7c0b180830a0a))) (q (q (w 0xdcc16580c6802b 0x5442a8833054a 0x58c0d181810c62 0x79200ac01f0106) (w 0x25c418f80ab0872 0xd1c00f40ab803e 0x51419b82428363 0x2c409b80a90342)) (q (w 0xddc17081350d16 0x6c400f81a30106 0x141200ac05b002a 0x31c12240ab8156) (w 0x2b9c06c80710cc6 0x64c0c5829b11c2 0x31e00f82a502ea 0x22d409ac2d30659)))) (q (q (q (w 0xa940638311063e 0x604318818b803e 0x2dfa0e4c015037f 0xb6c27a8447064a) (w 0x128442c885b0a12 0x344105825900ce 0x247c0cf86c301e2 0x1f520ebc01f030e)) (q (w 0xccc42d41d9838a 0x79e3e781d903c3 0x1340ba81d704ba 0xe941a741d7830a) (w 0x14e400f41e99066 0x254022818e83d7 0x754031810d02c2 0x53401181df0356))) (q (q (w 0x13441ad89d70836 0x18c40be86cd0942 0x6ec0cf86b10302 0x8e3e781e703c2) (w 0x5d40f5825d055a 0x75c0be86a1009a 0x19a0a6c0150392 0x45c10580430942)) (q (w 0x7c078811501a2 0x15e02b801e8087 0x5d4026859b0085 0xccc3b24043830a) (w 0x1f3c0c287d5038a 0x5d402680570086 0x2aba00ac14d002a 0x182414680cb0656))))) (q (q (q (q (w 0xccc3ab4043803e 0x7ac02b87d50f9e 0x560a68175002a 0x7a033c1e91069) (w 0x17c00f40d1842e 0x53614f801e80bf 0x7a0d5c2a9003d 0x20c00f41c9854e)) (q (w 0x1fe03f801e8107 0x7a079c0f3003d 0xa0c00f40f181e2 0x75e13f801e83ab) (w 0x7a0f0c2a3003d 0xa1c00f40ef81de 0x7ae145801e83d3 0x7a0f7c289003d))) (q (q (w 0x64c00f41f1851a 0x2fe05f801e8327 0x7a0f9c2a5003d 0x52c00f41f58542) (w 0x7de13e801e8297 0x7a104c2ab003d 0x24ac00f420d8502 0x316062801e8427)) (q (w 0x7a10bc95f003d 0x22d400f404b8096 0x88630a801e843f 0x7a113c517003d) (w 0x25c400f40cb8196 0x63e0dd818e8457 0x7a117cae7003d 0x24b400f40e581ca)))) (q (q (q (w 0x3b6076801e8463 0x7a11ac39b003d 0x44c00f423f9706 0x90e552801e8227) (w 0x7a122cba1003d 0x4dc00f424d863e 0x946365801e826f 0x7a12cc2cb003d)) (q (w 0x51400f4261859e 0x53e0a7801e828b 0x7a134c435003d 0x57c00f415b82b6) (w 0x5ee0bd801e82bf 0x7a0c4c189003d 0xbdc00f426b86ee 0x9be166801e84db))) (q (q (w 0x7a0cac195003d 0x65c00f41e383c6 0x98e131801e832f 0x7a138c311003d) (w 0xb5400f4087810e 0x9d6470801e84e7 0x7a0cdc19b003d 0x6ec00041a18342)) (q (w 0x68e0d1801e8003 0x7a04fc09f003d 0xcc00f40298052 0x6960d2801e8067) (w 0x7a01bc037003d 0x4c400f41bb8c12 0x43e087801e8263 0x7a0d7c1af003d)))))) (q (q (q (q (q (w 0x71c00f415d82ba 0x7e1a2801e838f 0x25c04c82af0ab9 0x2665d68160812f) (w 0x4c403f810504c5 0x1f54190875680ff 0x30c0cc41058fa6 0x186400a80728333)) (q (w 0x1b141164015802a 0x1ce0c086310216 0x542ce801b0029 0x1f0446881ca802b) (w 0x2d40ce84408217 0x6ac13382df0676 0x8e20d5c0bf0106 0x5ec27582eb02ce))) (q (q (w 0xea40e482df016a 0x6ac05f8083155e 0x155a0b3c10f03de 0x72615787d516de) (w 0x302a003c14d000d 0xc04037825f004a 0x664059812f020e 0x59c0038141016a)) (q (w 0xebc1d483930356 0x14c35086950216 0x5d4557839502fa 0x2fc00a810f03de) (w 0x1b8c0e940078106 0x244c0fe823a804b 0xbec371816d020e 0x2fc07983930482)))) (q (q (q (w 0x2ce00a8147041a 0xb7c01ec03d0319 0x18c400a810f0166 0x2fc07983930302) (w 0x18c401e40b381b2 0x43c05980250302 0x2fc0798393002a 0x1e003808301b2)) (q (w 0xf61ca80a50215 0x128c003893b04c6 0x176430040a58106 0x19416f80b5040a) (w 0xcbc0cc81d280cb 0xe5403680650466 0x83449d87c10216 0x1a540be86a101e2))) (q (q (w 0x294079839300a6 0x43c2518007017e 0x1e3e28083002a 0x75405f8ab10261) (w 0x2b2032c083000e 0x194002806d827a 0xf2032c007002a 0x7540328aaf1276)) (q (w 0x1e04180bf000e 0x7a40f886e30329 0x19604789c2807b 0x29600f81e3017a) (w 0xf94350802700dd 0x1c72013c30102fa 0x604013863113ca 0x2d40148237028e))))) (q (q (q (q (w 0x4cc0568259065e 0x3cc0eb81370876 0xf405280d901e2 0x57c05d8505034e) (w 0x1c00a816302b6 0x8fc0468250804f 0x3a405481a118c2 0x52c0aa80c90162)) (q (w 0x43c013803d00be 0x4da013c007002a 0x5402180298dc6 0x89a013c027000e) (w 0x2a409d80510212 0x55406480b10c26 0x9c01e805f0296 0x1e00a810f000e))) (q (q (w 0x69c01480830149 0x5430c8083083a 0xd440e14027800e 0x13a40ce854b0f42) (w 0x166c1228011016a 0x8e201ec1ef0c32 0xec27381f904b6 0xf40028b0f02f6)) (q (w 0xb0c55780af075a 0x43c30c859b0196 0x9c00380150dc6 0x5406c8072802b) (w 0x1e02d80070b36 0x1c06580ed037d 0x7643e5401582c6 0x45408b8256804f)))) (q (q (q (w 0x79c01ec25d0077 0x19c026817d0d42 0x540c281630346 0x8c01e405f800e) (w 0xdc011c17d0d42 0x58c0d1804d02ea 0x56003801500be 0x2c4c01c40378362)) (q (w 0xf601680888073 0xdc0be86a1002a 0x2440d14015800e 0x5600a8174806f) (w 0x60431880c70071 0x3b202fc083000e 0x6dc36a40679282 0x1340c5802310ce))) (q (q (w 0x5f435081810c62 0x540b1806700be 0x4d40f44015800e 0x6c401e4023843e) (w 0x54003817d0d42 0x32c076401582ea 0x15c00a403d80ce 0x563e280070072)) (q (w 0x186402b81630345 0xd402a81448073 0x14640c481630122 0xf201ac0831292) (w 0x5640a2403d82c6 0xac043808f0122 0x27c0a1816b0a9e 0xd404186e3036a))))))) (q (q (q (q (q (q (w 0xd600a8007007a 0x1d5c3e188d10681 0x213c112876e80ab 0xff41fb8799105a) (w 0x1244b9817914d6 0xc8c0b6828f03c2 0x5f437986e3009a 0x3d4089816c80bf)) (q (w 0xb1a033c6e3161e 0x8140728507030a 0x1c00a81f3009a 0x6c400a86e3006a) (w 0x54087805e80df 0x5601a800700de 0x1a8401d893b00a9 0x1c037801502fa))) (q (q (w 0x1d41af401582ea 0x72c067838b06ba 0xe7407380eb0566 0x1a540be86a10f86) (w 0x1b9c0c3891f05d2 0x131c0c086310f82 0x18642cd87c500a6 0x1e01a8007002a)) (q (w 0x1e003859d0036 0x35a00ac44f0569 0x2b14098401b8306 0x30c18240358106) (w 0x1ec07e84691406 0x53c1d7826f0022 0x6ec00f8a6102b6 0x32c01a804303c6)))) (q (q (q (w 0xd60b18007028e 0xee23681530881 0x15600680df025d 0x1c1d4803b0391) (w 0x2abc0c3891f072a 0x32c0f180830586 0x2ea01ac035000a 0x2c201dc23f011a)) (q (w 0xec0d0802b01be 0x7e041801f0376 0x32015c0bf00fd 0x8d430981dd02e6) (w 0x4240f8400d8376 0x7c251802b0077 0x144006405f806a 0x7c4099805f088a))) (q (q (w 0x7c251802b0096 0x9cc02a402b806a 0xd401581930097 0x18c090809880a3) (w 0x1c01a893b00a2 0xac0018aaf0076 0x872001c035003e 0x7e13a80d103ee)) (q (w 0x5541f183030609 0x34405789f505be 0x9540a3823d04ea 0x1c01e8131003e) (w 0x4d200fc0bf0326 0x9d2015c275050a 0x7c002802b00da 0x7e0c98003007a))))) (q (q (q (q (w 0x301a015c2dd0f85 0x209201ac2c51586 0xee411882d038a 0x48c01a81e10421) (w 0x61400f830f0076 0xd60018007007a 0x3e403881c70421 0x4c4187803b006a)) (q (w 0xc01e8185003e 0xb7408c8756806b 0xec01a8063017a 0x61400f8131061e) (w 0xd60018007007a 0x48c1aa807b0221 0x301a012c6e3004a 0x1461aa81d302ee))) (q (q (w 0x2fc0c980250069 0xc003803d003e 0x53410982c4804b 0xec413403580aa) (w 0xa1409c80ac8077 0xd60c9803480ab 0xec01a80710061 0xc201ac03d030a)) (q (w 0x61401d803500f2 0xac3ab4031807a 0x46c02880630057 0x7c01280310dc6) (w 0x1c001803d0326 0x1a2c0b281dc803f 0x46c01540258c26 0x9601280630057)))) (q (q (q (w 0x96012800503c5 0x7e0018007003e 0x704070806b0205 0x1f045d6803f02c2) (w 0x4840d781e11276 0xc60038003003e 0x12c49d80630131 0x7c00381210062)) (q (w 0x24404340318326 0x7c40dd82090192 0x7c4001803703d6 0x1f5201ac01f0062) (w 0x46c3e6875712b2 0x1c02984c70f86 0xc01a822b006f 0xda403e40358062))) (q (q (w 0x50c03180870a9e 0x340b5893b0122 0x6ec0f8803502aa 0xe001801f0062) (w 0x363e680270f9d 0x179c136801713a9 0x14200fc00d08da 0x183408680630dc6)) (q (w 0x7c0a3812500a6 0x64c0c280d9000e 0x2840418003041a 0x614041819f0d86) (w 0xc60b180aa804f 0x15140a3827b0939 0x10e401881a3034e 0x1c282815b026e)))))) (q (q (q (q (q (w 0x794126403182c6 0x9c079800708da 0x94c3e740358006 0xee3e987cd0faa) (w 0x6b401d403f851e 0xfc00f8041031e 0x4340e08097003a 0x14c30680d9000e)) (q (w 0x9c0188187123e 0xc0148003006a 0x7cc011401d804e 0x7401e8027034a) (w 0x7401e8036803f 0x3ec374401d803e 0x183406c810d00c6 0xc013801d00a6))) (q (q (w 0x70408f8bac803b 0x24ec06c801f845a 0xe0038003003a 0xe40ad81a70149) (w 0x760b180030106 0x64c02b80670019 0x74006c003030a 0x92011c01d0086)) (q (w 0x1c00e8023001a 0x8b2001c0030c32 0xc06c80070246 0x40438c400380b6) (w 0xa3c0ae803a800f 0xe040a281ef0006 0xb40ba400d8006 0xaa00ec053116e)))) (q (q (q (w 0x1c4003801d00d6 0x16943e082c300aa 0x57400680bf0416 0x20c0c3891f0006) (w 0x58408e80d4800f 0x1a2c603806300f6 0x1406882df0182 0x3405f8193000e)) (q (w 0x1e00183810006 0x6ec0f1826b0021 0x1e00380030366 0x3613881bb0191) (w 0x1e00180070701 0xb7c0cd813d03dd 0x1c001815d191e 0x1f12008c0830326))) (q (q (w 0x2d4200401d820a 0x1d5c07082e28047 0x963e687d50f86 0xbf2013c0590e55) (w 0x340f8402989c6 0x6ec01780c8801b 0xc0038191028a 0x440f8402b8022)) (q (w 0x5540718c40805b 0x64400681eb0376 0xac01680030022 0x1e0018381000e) (w 0xc2d2801f048d 0xa006c00701b2 0x15d41c840118b4a 0x2eb42678049004e))))) (q (q (q (q (w 0x5b40ab817b049e 0xb7c12080190dc6 0x8340c985a502d2 0x3cc09880850052) (w 0x34041808b000e 0x543e240198006 0x563e083570eae 0x52409880850051)) (q (w 0x52014c00301de 0xb7c01480d9003e 0x64c00185a502d2 0x1c041808b001a) (w 0x6e401340158032 0x2eb401281170236 0x8340b68157049e 0x3401182df000e))) (q (q (w 0x1f0409481930006 0x20c00c80150022 0x192008c0030702 0x3a405e861301c6) (w 0x4400380030c26 0x169c00686e3001a 0xe00185990006 0x76c55d844f1579)) (q (w 0x5fc04940078432 0x1f14030822f000e 0x1e08e81170402 0x67c20980770255) (w 0x340918006801b 0x2dc27d82430102 0xc10d84b5037a 0x2c00281f3030a)))) (q (q (q (w 0x9d401980ad0b36 0xc5c5948046800f 0x48c12e811d0f8a 0x61408b800c8023) (w 0x614008800c802b 0x1e0018007002a 0x3408e859b0171 0x1e00381850006)) (q (w 0x3611581630441 0x1bec0264011800e 0x8ac01f8260802b 0x1f52008c0070022) (w 0x123c00cc30f12f2 0x5f43798123009a 0x6a00fc0c5051e 0x2eb40ff401b8492))) (q (q (w 0x7ec2cd801b0032 0x183410b8991088e 0xc0be86f300a6 0x1f02002c005051e) (w 0x14c263859b03da 0x1a416e87688033 0x642478015069a 0x99400f80050976)) (q (w 0xa3c06280a3014e 0x9840f181f10192 0x183411582690462 0x340be86f300a6) (w 0x1600180070022 0x2b418a800b016d 0x9d40f9824b05e2 0x1e00280030456))))))))) (q (q (q (q (q (w 0x2e27f817103d5 0x12fc2a7836900b9 0x1d5a006c4ef099e 0xb1414c81e101ba) (w 0x3fc07b824f01a6 0x2ed2008c0950eea 0x12fc006820f13de 0x54400884d5097a)) (q (w 0x14c34187c70eea 0x74404a817d0dca 0x1f4c1e88161021a 0x14c30687d516de) (w 0x61403b819f0826 0x2dbc0be86f30016 0xc3e5809b0faa 0x140a38163000e))) (q (q (w 0x4b41a484068017 0x2740008229172e 0x54401082028003 0x58408680450002) (w 0x156437980530c1a 0x1ac409f8187123e 0x1dc0be86e5033e 0xabc3e98b6f0f9a)) (q (w 0x1f1c3e581c90faa 0x2c0c3891f0eea 0xae2000c0070006 0xb142e48507051e) (w 0x1a8c04d8265134e 0x14c40cb800b8ce6 0x7ba006c17d0de6 0x15ec2ac820b03ea)))) (q (q (q (w 0x247c3e381a9024e 0x14c40054011830e 0xd74164400b8faa 0x73c010830b02de) (w 0x2a00ac20301b6 0x25c02280150022 0x16b42988161021a 0x183400b87d50eea)) (q (w 0x104c0be86f300a6 0x1f2c0c3891f033e 0x3403b87cd055e 0x1c00087d5002e) (w 0x600281630006 0x8bc0ef80770399 0x1ec42a34005830a 0x45c39a87c50eae))) (q (q (w 0x143ea811d0246 0x84c0c2887b0e26 0x1f3c0cf84130376 0x852002c0030002) (w 0x34402a81df040e 0x5340f581ef030a 0x600280010006 0x406c804f0005)) (q (w 0xa002c15d0003 0x45408240078446 0x14c45b87c50b32 0x88c2d28bad0f82) (w 0x16945d681210006 0x1400080030446 0xe30c800180b6 0x1600080cd000d))))) (q (q (w 0x12003c0010361 0x7408a800580b6 0x24ec3e0817d0d42 0x16c00380010006) (w 0x24000c0050242 0x1600780008007 0xc1c980130001 0xa)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h27 h31 h39 h55 h59 h61 h80 h95 h96 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4098,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 Z1225 96),Z2242,Z3321⟩,⟨(R (R Z352 u79 79) u103 103),Z1481,Z2375,Z3684⟩,⟨(R Z695 u16 16),(R Z1794 u103 103),(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨(R u82 Z1011 82),Z2029,Z2992,Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1285,Z2268,Z3451⟩,⟨(R u65 Z437 65),(R u96 Z1528 96),Z2499,Z3758⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z1841 98),Z2788,Z3912⟩,⟨Z1070,Z2080,(R u127 (R u123 Z3056 123) 127),Z4020⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4144,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨(R u15 Z530 15),(R u96 (R u80 Z1646 80) 96),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2897,Z3931⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),(R u123 Z3101 123),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4160,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1433 96),Z2344,Z3603⟩,⟨(R u15 Z622 15),(R u98 Z1736 98),Z2678,Z3848⟩,⟨Z965,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u123 Z2941 123),Z3952⟩,⟨Z1185,(R u123 Z2212 123),(R (R Z3224 u125 125) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1231,Z2253,Z3328⟩,⟨(R Z378 u16 16),(R (R Z1496 u95 95) u125 125),Z2446,Z3703⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1801 34),Z2755,Z3891⟩,⟨Z1032,Z2053,Z3004,Z4005⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1293 18),Z2273,Z3462⟩,⟨(R u65 Z447 65),Z1533,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1855 39),Z2800,Z3916⟩,⟨Z1076,Z2091,(R u127 (R u123 Z3063 123) 127),Z4025⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4148,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u123 Z1376 123),Z2330,Z3542⟩,⟨(R Z563 u79 79),(R u34 (R u1 Z1666 1) 34),(R u123 Z2629 123),Z3813⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),Z3935⟩,⟨Z1129,(R u98 Z2157 98),(R Z3123 u128 128),(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4164,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1444,Z2356,Z3633⟩,⟨(R u15 Z632 15),(R u98 Z1742 98),Z2691,Z3860⟩,⟨(R u18 Z973 18),Z2011,(R u123 Z2952 123),Z3957⟩,⟨(R Z1208 u32 32),Z2226,(R Z3229 u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1256 u27 27),Z2257,Z3341⟩,⟨(R u80 Z396 80),Z1507,(R (R Z2458 u16 16) u47 47),Z3719⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1824,Z2762,Z3900⟩,⟨Z1048,(R Z2059 u103 103),Z3015,Z4010⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1306 18),(R (R Z2299 u47 47) u61 61),Z3467⟩,⟨(R Z507 u66 66),(R u96 Z1539 96),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1877,Z2859,Z3921⟩,⟨(R u18 Z1087 18),Z2109,Z3083,Z4029⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4152,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1410,Z2335,Z3559⟩,⟨Z573,(R u98 (R u65 Z1692 65) 98),Z2652,Z3829⟩,⟨Z936,(R u98 Z1937 98),(R Z2911 u128 128),Z3939⟩,⟨(R (R Z1155 u31 31) u55 55),Z2170,(R Z3199 u61 61),(R Z4047 u27 27)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1455,Z2361,Z3641⟩,⟨Z654,(R u39 Z1752 39),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u18 Z985 18),(R u39 Z2018 39),(R Z2963 u125 125),Z3981⟩,⟨Z1214,Z2230,(R u63 Z3267 63),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4122,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1268,Z2262,Z3397⟩,⟨(R u1 Z421 1),Z1519,(R u80 Z2476 80),Z3735⟩,⟨(R u80 Z818 80),(R u98 Z1836 98),Z2781,Z3907⟩,⟨Z1063,Z2067,(R u127 (R u123 Z3049 123) 127),Z4015⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4138,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1323 82),Z2311,Z3495⟩,⟨Z516,Z1545,Z2594,Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u103 103),(R Z2881 u55 55),Z3926⟩,⟨(R u82 Z1103 82),Z2117,(R Z3094 u59 59),Z4033⟩⟩,⟨⟨⟨Z249,Z4156,Z249,Z249⟩,(R u96 Z1425 96),Z2339,Z3591⟩,⟨Z618,(R u98 Z1730 98),Z2664,Z3835⟩,⟨Z950,(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3220,Z4054⟩⟩,⟨⟨Z332,(R (R Z1471 u31 31) u61 61),Z2365,Z3670⟩,⟨(R Z666 u79 79),Z1770,Z2733,Z3876⟩,⟨(R u82 Z1007 82),Z2025,Z2969,Z3986⟩,⟨Z1218,Z2236,(R Z3290 u32 32),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1226 96),Z2243,Z3323⟩,⟨Z353,Z1490,Z2377,Z3686⟩,⟨(R u80 Z701 80),(R Z1795 u103 103),(R Z2751 u125 125),Z3884⟩,⟨(R u82 Z1012 82),Z2030,Z2997,Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1286,Z2269,Z3452⟩,⟨(R u65 Z440 65),(R u96 Z1529 96),Z2537,Z3759⟩,⟨(R u96 (R u80 Z823 80) 96),Z1850,Z2793,Z3913⟩,⟨Z1071,Z2083,(R u127 (R u123 Z3057 123) 127),Z4021⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4145,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1337,(R Z2327 u125 125),Z3536⟩,⟨(R Z536 u27 27),(R u96 (R u80 Z1649 80) 96),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),Z2898,Z3932⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),(R u123 Z3105 123),(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z300,Z4161,Z300,Z300⟩,(R u96 Z1437 96),Z2345,Z3613⟩,⟨Z628,(R u98 Z1737 98),Z2679,Z3854⟩,⟨Z966,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u123 Z2942 123),Z3954⟩,⟨Z1192,(R Z2218 u111 111),(R (R Z3225 u125 125) u128 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4115,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,Z2254,Z3335⟩,⟨(R u80 Z381 80),(R (R Z1497 u95 95) u125 125),Z2449,Z3706⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1802 34),Z2756,Z3895⟩,⟨Z1038,Z2054,Z3007,Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1297 18),Z2275,Z3463⟩,⟨(R u65 Z449 65),Z1535,(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1866 39),Z2802,Z3917⟩,⟨(R u18 Z1077 18),Z2096,(R u123 Z3068 123),Z4026⟩⟩,⟨⟨⟨Z218,Z4149,Z218,Z218⟩,(R u123 Z1387 123),Z2331,Z3543⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1668 1) 34),(R u123 Z2635 123),Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1924 34),(R (R Z2907 u119 119) u128 128),Z3936⟩,⟨Z1135,(R u98 Z2160 98),Z3177,(R Z4044 u27 27)⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4165,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1447,Z2357,Z3635⟩,⟨(R u15 Z633 15),(R u98 (R Z1745 u66 66) 98),Z2692,Z3861⟩,⟨(R u18 Z974 18),(R u39 Z2013 39),(R u123 Z2953 123),Z3958⟩,⟨(R u96 Z1210 96),Z2227,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1259 u27 27),Z2258,Z3363⟩,⟨Z402,Z1508,(R (R Z2459 u16 16) u47 47),Z3721⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),Z2767,(R Z3901 u27 27)⟩,⟨Z1051,(R Z2060 u103 103),Z3016,Z4012⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3488⟩,⟨(R Z510 u66 66),(R u96 Z1540 96),(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,Z2871,Z3922⟩,⟨(R u18 Z1089 18),Z2112,Z3088,Z4030⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1414,Z2336,Z3560⟩,⟨Z575,(R u98 (R u65 Z1694 65) 98),Z2654,Z3830⟩,⟨(R Z938 u27 27),(R u98 Z1942 98),Z2912,Z3942⟩,⟨Z1156,Z2174,(R Z3200 u61 61),(R Z4048 u27 27)⟩⟩,⟨⟨(R u15 Z317 15),Z1464,Z2362,Z3644⟩,⟨Z663,(R u39 Z1763 39),(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u82 Z997 82),(R u39 Z2019 39),Z2965,Z3982⟩,⟨Z1215,Z2231,(R u63 Z3269 63),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4123,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1274,Z2265,Z3403⟩,⟨(R u1 Z424 1),Z1520,(R u80 Z2479 80),Z3739⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1837 98),Z2782,Z3908⟩,⟨Z1064,Z2070,(R u127 (R u123 Z3050 123) 127),Z4016⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4139,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1325 82),Z2320,Z3496⟩,⟨(R u15 Z517 15),Z1551,Z2597,Z3800⟩,⟨(R u82 Z901 82),(R Z1901 u103 103),(R Z2882 u55 55),Z3927⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),(R Z3095 u59 59),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z261,Z4157,Z261,Z261⟩,(R u96 Z1426 96),Z2341,Z3594⟩,⟨(R u15 Z619 15),(R u98 Z1731 98),Z2665,Z3837⟩,⟨Z960,(R u39 Z1959 39),(R (R Z2935 u59 59) u61 61),Z3948⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3221,Z4055⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1473 u31 31) u61 61),Z2367,Z3680⟩,⟨Z671,Z1781,Z2736,Z3880⟩,⟨(R u82 Z1008 82),Z2026,Z2972,Z3992⟩,⟨(R u96 Z1222 96),Z2239,Z3317,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1227,Z2250,Z3325⟩,⟨(R Z374 u16 16),(R Z1494 u95 95),Z2380,Z3688⟩,⟨(R u80 Z712 80),Z1799,(R (R Z2752 u119 119) u125 125),Z3885⟩,⟨Z1023,Z2031,Z2998,Z3999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1288,Z2270,Z3458⟩,⟨(R u65 Z443 65),(R u96 Z1530 96),Z2538,Z3760⟩,⟨(R u80 (R Z825 u79 79) 80),Z1852,Z2794,Z3914⟩,⟨Z1072,Z2086,(R u127 (R u123 Z3061 123) 127),Z4023⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4146,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1369,(R (R Z2328 u111 111) u125 125),Z3538⟩,⟨Z541,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),Z2901,Z3933⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),(R u123 Z3106 123),(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4162,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u96 Z1438 96),Z2348,Z3620⟩,⟨(R u15 Z630 15),(R u98 Z1739 98),Z2680,Z3858⟩,⟨Z967,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2947,Z3955⟩,⟨Z1198,Z2223,(R (R Z3226 u125 125) u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1242,Z2255,Z3337⟩,⟨(R u80 Z387 80),(R (R Z1499 u95 95) u125 125),(R Z2456 u47 47),Z3716⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1810 34),Z2757,Z3896⟩,⟨Z1043,Z2056,Z3010,Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1299 18),Z2276,Z3464⟩,⟨(R u65 Z450 65),Z1536,(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1867 39),Z2804,Z3918⟩,⟨(R u18 Z1081 18),Z2097,Z3071,Z4027⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4150,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1388 u95 95),Z2332,Z3545⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),Z3826⟩,⟨Z917,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128),Z3937⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3194,(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4166,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1452,Z2358,Z3637⟩,⟨(R u15 Z634 15),Z1746,Z2697,Z3864⟩,⟨(R u18 Z981 18),(R u39 Z2015 39),(R u123 Z2954 123),Z3959⟩,⟨Z1212,Z2228,(R u63 Z3265 63),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4120,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1262,Z2259,Z3375⟩,⟨(R u1 Z417 1),Z1509,(R (R Z2460 u16 16) u47 47),Z3722⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1827 98),Z2768,Z3902⟩,⟨Z1053,Z2064,Z3017,Z4013⟩⟩,⟨⟨⟨Z158,Z4136,Z158,Z158⟩,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3489⟩,⟨Z512,(R u96 Z1541 96),(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,Z2879,(R Z3923 u27 27)⟩,⟨(R u18 Z1094 18),Z2114,(R Z3092 u59 59),Z4031⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1415 u27 27) u32 32),Z2337,Z3582⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1695 65) 98),Z2655,Z3831⟩,⟨Z948,(R u98 Z1943 98),Z2932,Z3943⟩,⟨(R Z1176 u95 95),Z2179,(R Z3201 u61 61),(R Z4049 u27 27)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1469 u31 31) u61 61),Z2363,Z3654⟩,⟨Z664,(R u39 Z1764 39),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u82 Z998 82),(R u39 Z2020 39),Z2966,(R Z3983 u27 27)⟩,⟨(R u96 Z1216 96),Z2233,(R u63 Z3270 63),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1280,Z2266,Z3424⟩,⟨(R u1 Z426 1),(R Z1526 u32 32),(R (R Z2482 u111 111) u128 128),Z3741⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1838 98),Z2783,Z3909⟩,⟨Z1065,Z2076,(R u127 (R u123 Z3051 123) 127),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4140,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3503⟩,⟨(R u15 Z519 15),(R u96 Z1643 96),Z2598,Z3801⟩,⟨(R u82 Z902 82),Z1905,(R Z2883 u55 55),Z3929⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),(R Z3096 u59 59),(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4158,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1427 96),Z2342,Z3595⟩,⟨(R u15 Z620 15),(R u98 Z1732 98),Z2670,Z3839⟩,⟨Z961,(R u39 Z1965 39),(R (R Z2938 u59 59) u61 61),Z3950⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3222,Z4056⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1478,Z2369,Z3682⟩,⟨Z689,Z1782,(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨(R u82 Z1009 82),Z2027,Z2990,Z3995⟩,⟨(R u96 Z1223 96),Z2240,Z3318,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1228 96),Z2252,Z3327⟩,⟨(R Z377 u16 16),(R (R Z1495 u95 95) u125 125),Z2435,Z3697⟩,⟨(R u15 Z735 15),(R u34 Z1800 34),Z2753,Z3886⟩,⟨Z1026,Z2051,Z3003,Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1290 18),Z2271,Z3460⟩,⟨(R u65 Z446 65),Z1532,Z2539,Z3762⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1854 39),Z2799,Z3915⟩,⟨Z1074,Z2089,(R u127 (R u123 Z3062 123) 127),Z4024⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4147,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u123 Z1371 123),Z2329,Z3540⟩,⟨(R Z561 u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),Z2904,Z3934⟩,⟨Z1126,(R u98 Z2154 98),Z3111,(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4163,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u96 Z1439 96),Z2349,Z3632⟩,⟨(R u15 Z631 15),(R u98 Z1740 98),Z2690,Z3859⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2948,Z3956⟩,⟨Z1201,Z2224,(R (R Z3227 u125 125) u128 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4117,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1245,Z2256,Z3339⟩,⟨(R u80 Z388 80),Z1500,(R (R Z2457 u16 16) u47 47),Z3718⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1813 34),Z2761,Z3899⟩,⟨Z1044,Z2057,Z3013,Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3465⟩,⟨(R u65 Z452 65),(R u96 Z1538 96),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,Z2805,Z3920⟩,⟨(R u18 Z1083 18),Z2103,Z3082,Z4028⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4151,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1394,Z2333,Z3547⟩,⟨Z568,(R u98 (R u65 Z1689 65) 98),Z2647,Z3828⟩,⟨Z924,(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128),Z3938⟩,⟨(R (R Z1154 u31 31) u55 55),Z2166,(R Z3198 u61 61),(R Z4046 u27 27)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4167,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1453,Z2359,Z3639⟩,⟨Z650,(R u39 Z1751 39),Z2700,Z3866⟩,⟨(R u18 Z983 18),(R u39 Z2016 39),Z2958,Z3960⟩,⟨(R u96 Z1213 96),Z2229,(R u63 Z3266 63),Z4084⟩⟩⟩,⟨⟨⟨⟨Z88,Z4121,Z88,Z88⟩,Z1267,Z2261,Z3395⟩,⟨(R u1 Z420 1),Z1510,(R u80 Z2474 80),Z3724⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1829 98),Z2778,Z3905⟩,⟨Z1058,Z2065,(R u127 (R u123 Z3045 123) 127),Z4014⟩⟩,⟨⟨⟨Z159,Z4137,Z159,Z159⟩,(R u82 Z1322 82),Z2309,Z3491⟩,⟨(R u15 Z513 15),(R u96 Z1542 96),(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨(R u18 Z894 18),Z1898,(R Z2880 u55 55),Z3924⟩,⟨(R u18 Z1095 18),Z2115,(R Z3093 u59 59),Z4032⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4155,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1421 96),Z2338,Z3587⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),Z2656,Z3832⟩,⟨Z949,(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),(R Z3944 u27 27)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2185,(R Z3202 u61 61),Z4052⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1470 u31 31) u61 61),Z2364,Z3665⟩,⟨(R Z665 u79 79),(R u39 Z1765 39),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u82 Z1000 82),(R u39 Z2021 39),Z2968,(R Z3984 u27 27)⟩,⟨(R u96 Z1217 96),Z2235,(R u63 Z3272 63),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4125,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1283,Z2267,Z3434⟩,⟨Z429,(R u96 Z1527 96),Z2488,Z3756⟩,⟨(R u80 Z821 80),(R u98 Z1839 98),Z2787,Z3911⟩,⟨Z1069,Z2077,(R u127 (R u123 Z3055 123) 127),Z4018⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3521⟩,⟨(R u15 Z525 15),(R u96 (R u80 Z1644 80) 96),Z2604,Z3803⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z2884 u55 55),Z3930⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R u123 Z3100 123),(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4159,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1432 96),Z2343,Z3596⟩,⟨(R u15 Z621 15),(R u98 Z1735 98),Z2673,Z3842⟩,⟨Z962,(R u39 Z1971 39),(R u123 Z2940 123),Z3951⟩,⟨Z1182,(R (R Z2196 u47 47) u59 59),Z3223,Z4058⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1479,Z2374,Z3683⟩,⟨(R Z692 u16 16),(R Z1793 u103 103),(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨(R u82 Z1010 82),Z2028,Z2991,Z3996⟩,⟨Z1224,Z2241,Z3319,Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
