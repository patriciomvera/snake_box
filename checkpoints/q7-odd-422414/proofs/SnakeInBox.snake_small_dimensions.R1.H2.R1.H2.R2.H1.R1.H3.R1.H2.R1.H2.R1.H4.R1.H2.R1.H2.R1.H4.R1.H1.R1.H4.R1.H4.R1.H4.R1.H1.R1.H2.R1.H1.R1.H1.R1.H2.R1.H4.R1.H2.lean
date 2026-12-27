import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117660227125306) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 2007253) (lf 3162391)) (node (lf 3154239495) (lf 12148170901) (lf 123709890977949) (lf 3277139)) (node (lf 10268893321) (lf 1745097) (lf 1612345848116068390) (lf 3416479)) (node (lf 53328528777233) (lf 15906611405) (lf 132507057856721) (lf 102265185058846))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 15101255833) (lf 3326245)) (node (lf 7674566190327676371080) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3318163)) (node (lf 50031738707979) (lf 118210990497927) (lf 132506789404873) (lf 117657408552976)) (node (lf 811043) (lf 7584096337) (lf 133605898215603) (lf 12482723875))) (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 12765570287955624935450) (lf 3309875)) (node (lf 12013723795) (lf 68723570860061) (lf 1585320401457348640) (lf 3260777)) (node (lf 8043618172539877081226) (lf 1908937) (lf 129207784521898) (lf 1245251)) (node (lf 1368103) (lf 1728595) (lf 1103514964915290292) (lf 16107044899))) (node (node (node (lf 95118293082253) (lf 16912449637) (lf 95118293082253) (lf 95118293082253)) (lf 1080961229026328744) (lf 68725718605909) (lf 3260741)) (node (lf 87421443301523) (lf 1433759) (lf 1876069) (lf 3506545)) (node (lf 18144022454295) (lf 128656552321162) (lf 130307900154029) (lf 102265050841116)) (node (lf 15637815465) (lf 133604958691475) (lf 139104597278908) (lf 131953073193006)))) (node (node (node (node (lf 1204363) (lf 15369453626) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 1761367) (lf 3359007)) (node (lf 87420906365063) (lf 16443154581) (lf 121510733389981) (lf 3408215)) (node (lf 17044376608787) (lf 1876181) (lf 127008828350631) (lf 3408255)) (node (lf 88521357631641) (lf 5436432399) (lf 132506990543024) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 15369683030) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 123159665344712) (lf 3309863)) (node (lf 7674638256168252833928) (lf 12685107371) (lf 6510338135) (lf 3490145)) (node (lf 120407194837147) (lf 126457260597382) (lf 1080992018976014504) (lf 15369109520)) (node (lf 1859747) (lf 62128917192777) (lf 133605831098546) (lf 14362632278))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 121510733373595) (lf 3473723)) (node (lf 14161436819) (lf 139100906021045) (lf 15101304993) (lf 3391851)) (node (lf 86322065875085) (lf 6107537483) (lf 68726792478797) (lf 1245285)) (node (lf 127005338443943) (lf 63228026216531) (lf 2072701) (lf 16912449571))) (node (node (node (lf 1171471) (lf 133056342933606) (lf 1171471) (lf 1171471)) (lf 1378164161560985618) (lf 53332555767837) (lf 3293511)) (node (lf 100615985504407) (lf 4094042145) (lf 958565) (lf 3277173)) (node (lf 10551960966121102983190) (lf 6241755211) (lf 9298240007368016167084) (lf 123155772080156)) (node (lf 32438747504683) (lf 133605361344659) (lf 3162371) (lf 1491011)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 1540282755446259734) (lf 3490079)) (node (lf 26940249612303) (lf 12282290327) (lf 139103322218701) (lf 3391835)) (node (lf 32437539397651) (lf 6912811079) (lf 127558852591782) (lf 3539327)) (node (lf 88521223381137) (lf 1504253957957566478) (lf 64329148555347) (lf 128653464518686))) (node (node (node (lf 84122371432583) (lf 133055269191766) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417102) (lf 123159531028632) (lf 3359023)) (node (lf 5570224147) (lf 12550824091) (lf 778331) (lf 3260771)) (node (lf 120407060603019) (lf 7047094345) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 1482915) (lf 123709085556881) (lf 68727329415253) (lf 15033720928))) (node (node (node (lf 13624254603) (lf 138553498501216) (lf 13624254603) (lf 13624254603)) (lf 11216124826914795126800) (lf 120960977617050) (lf 3375425)) (node (lf 99516339658901) (lf 139100905906333) (lf 63229100089443) (lf 3244397)) (node (lf 121508719730843) (lf 7181262859) (lf 110016382146554406048989228) (lf 16107372656)) (node (lf 127005338427527) (lf 102157552558725185994768402) (lf 1711436585663037532) (lf 11677491246))) (node (node (node (lf 25840603766799) (lf 133057014022256) (lf 25840603766799) (lf 25840603766799)) (lf 133602810945683) (lf 68725718556701) (lf 3342667)) (node (lf 118209782161559) (lf 614467) (lf 2007269) (lf 3424633)) (node (lf 720663361889681550) (lf 7315628109) (lf 1974385) (lf 128653330300956)) (node (lf 58827831894059) (lf 1744981) (lf 3260675) (lf 1491045)))) (node (node (node (node (lf 4764852231) (lf 1876035) (lf 4764852231) (lf 4764852231)) (lf 11611234445) (lf 118211594469526) (lf 3195173)) (node (lf 114908697059469) (lf 33539064487963) (lf 139103053652125) (lf 3539291)) (node (lf 32437673615371) (lf 6912794631) (lf 62129454243913) (lf 10939924496)) (node (lf 1335331) (lf 6510223437) (lf 1666395641519685682) (lf 11677319203))) (node (node (node (lf 92919001391241) (lf 15369715802) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 51133398212635) (lf 3522863)) (node (lf 10403094675) (lf 4094124077) (lf 778271) (lf 3457383)) (node (lf 120409073901723) (lf 15638012103) (lf 130307900137643) (lf 1245219)) (node (lf 1482925) (lf 132505178546321) (lf 139104664576181) (lf 15435874339))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 53332555817045) (lf 3547567)) (node (lf 47830836371475) (lf 1532079) (lf 133606435250403) (lf 3375473)) (node (lf 8117414157133615939724) (lf 120410282221707) (lf 132507057873101) (lf 10469269532)) (node (lf 11879653543) (lf 133605092925651) (lf 139104664527069) (lf 11677769774))) (node (node (lf 2080497675) (lf 6863008549520194945170) (lf 105181121531399715324264476) (lf 3490127)) (node (lf 118209782210711) (lf 696393) (lf 57731273252903) (lf 3187075)) (node (lf 2214846481) (lf 13758980237) (lf 1657386792527921232) (lf 10603487262)) (node (lf 90068884478223274941366282) (lf 1745107) (lf 3482023) (lf 16107618416))))) (node (node (node (node (node (lf 1138823) (lf 119859250413626) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 1745045) (lf 3211543)) (node (lf 3154370575) (lf 16443154611) (lf 139103053766869) (lf 3293523)) (node (lf 10268876937) (lf 1876169) (lf 1612345298024710182) (lf 3506557)) (node (lf 6509830173) (lf 15906480269) (lf 132507057856689) (lf 10603749406))) (node (node (node (lf 13355786375) (lf 119861129461846) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 14430052505) (lf 3162407)) (node (lf 7674638247921714299016) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3375457)) (node (lf 85232590957988797898440714) (lf 127007083520135) (lf 132506789404841) (lf 119856431841296)) (node (lf 1368227) (lf 6510223377) (lf 134156727894226) (lf 12483584058))) (node (node (node (lf 2885804043) (lf 138553095848026) (lf 2885804043) (lf 2885804043)) (lf 3288719405) (lf 12765570287405265141786) (lf 3326259)) (node (lf 14161207443) (lf 4094009373) (lf 12986944728738600452128) (lf 3309929)) (node (lf 1286173) (lf 1646729) (lf 1941613) (lf 14362542166)) (node (lf 56628003266567) (lf 50033618231379) (lf 1135041811574325428) (lf 16107462768))) (node (node (node (lf 112710479126669) (lf 16913309820) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 68725718605901) (lf 3293509)) (node (lf 100615582834835) (lf 102266796621982) (lf 827491) (lf 3391859)) (node (lf 18144022454287) (lf 128657491845258) (lf 139104396091597) (lf 10469531676)) (node (lf 15637749897) (lf 133605361377491) (lf 139104060407996) (lf 133052584837166)))) (node (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 47834326425623) (lf 3408159)) (node (lf 96216999387271) (lf 1098981675319574676) (lf 139103053766813) (lf 3424599)) (node (lf 17044376608779) (lf 125358554317000) (lf 127558852821190) (lf 3441023)) (node (lf 88521357631633) (lf 5436399631) (lf 132506722107568) (lf 10604027934))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 123159665344664) (lf 3326247)) (node (lf 1204243) (lf 103916399648939) (lf 794719) (lf 3514795)) (node (lf 102814874558611) (lf 1646665) (lf 1925227) (lf 126453501706256)) (node (lf 160535408902178) (lf 53331750363153) (lf 2007157) (lf 14630469667))) (node (node (node (lf 5033517067) (lf 128657893703776) (lf 5033517067) (lf 5033517067)) (lf 3288702993) (lf 120410684874907) (lf 3506491)) (node (lf 7748434236364146507923) (lf 139100906021037) (lf 15101206689) (lf 3457387)) (node (lf 103914386186389) (lf 7181279307) (lf 68726792478765) (lf 1876120)) (node (lf 127005875314855) (lf 50033618214931) (lf 68727329366109) (lf 16912769148))) (node (node (node (lf 17043571204107) (lf 138553901154406) (lf 17043571204107) (lf 17043571204107)) (lf 100617462112403) (lf 68725987057741) (lf 3424585)) (node (lf 118208171548823) (lf 401441) (lf 1876195) (lf 3309941)) (node (lf 10551960966121102983182) (lf 7315497035) (lf 8855504637150434525356) (lf 10469810204)) (node (lf 58827026571307) (lf 981902380739747986) (lf 3187075) (lf 14362787926)))) (node (node (node (node (lf 1006706695) (lf 138550948364346) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 12617996332616565440534) (lf 3522847)) (node (lf 44533509398543) (lf 100617260679318) (lf 123709890863261) (lf 3440987)) (node (lf 50031738724379) (lf 56630687899719) (lf 127008761233574) (lf 10201726992)) (node (lf 123705863938201) (lf 1504253957957533710) (lf 64329148555315) (lf 131951999451166))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899384334) (lf 1794139) (lf 3408175)) (node (lf 3422773267) (lf 12550758555) (lf 6376087583) (lf 3309923)) (node (lf 120409073885339) (lf 12101532530700077023240) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 1417385) (lf 132505178579089) (lf 8389566549) (lf 1876003))) (node (node (node (lf 10403045515) (lf 15435874405) (lf 10403045515) (lf 10403045515)) (lf 97318524526737) (lf 120960977551514) (lf 3473729)) (node (lf 117108525703317) (lf 851282596235411612) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 6936696433977169445004) (lf 58829979607051) (lf 110016824868412175078228012) (lf 16241590386)) (node (lf 127005875298439) (lf 102158438002440724053245970) (lf 1711436585663037500) (lf 117659421818926))) (node (node (node (lf 2080514063) (lf 138554572243056) (lf 2080514063) (lf 2080514063)) (lf 133603213631667) (lf 68725718491165) (lf 3359055)) (node (lf 118208171532435) (lf 680003) (lf 1892455) (lf 3449251)) (node (lf 1318945) (lf 14027432139) (lf 62129722695761) (lf 131951865233436)) (node (lf 58827026554891) (lf 6241820755) (lf 3293443) (lf 1876150)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 15101255893) (lf 3227941)) (node (lf 97316511015049) (lf 33539064422427) (lf 9298167940976811344076) (lf 3178845)) (node (lf 50029859659787) (lf 56630687883271) (lf 7047274569) (lf 95667175669776)) (node (lf 319523) (lf 7583965261) (lf 1666395090623021106) (lf 11678277678))) (node (node (node (lf 110511187435657) (lf 126458467762266) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 50033349713947) (lf 3211569)) (node (lf 12013707411) (lf 4094124061) (lf 1843297) (lf 3506535)) (node (lf 120409073868947) (lf 13490512009) (lf 129758144512202) (lf 11678187566)) (node (lf 1876141) (lf 132506252353681) (lf 134706483601589) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 53332555817037) (lf 3178821)) (node (lf 47830836371463) (lf 1532063) (lf 1053968771944571042) (lf 3408241)) (node (lf 8117414155484147122316) (lf 129206375243915) (lf 132507057873069) (lf 10940022812)) (node (lf 11342766217) (lf 118211795902611) (lf 139104127525053) (lf 15369355310))) (node (node (lf 3154239499) (lf 8929061901273753084066) (lf 123709890978005) (lf 3539279)) (node (lf 118209782145159) (lf 696397) (lf 56631493189671) (lf 3219847)) (node (lf 53328528793617) (lf 14832771277) (lf 1657386792527921200) (lf 10940039198)) (node (lf 129204361732267) (lf 14832804051) (lf 3514795) (lf 16241836146))))) (node (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 16443482325) (lf 3277079)) (node (lf 87420906365067) (lf 12685058197) (lf 121510733455517) (lf 3342675)) (node (lf 720660063086346376) (lf 1745101) (lf 128108608643271) (lf 3359103)) (node (lf 6509830161) (lf 8707854109071898132620) (lf 132506990739664) (lf 117658348077086))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 15101239449) (lf 3211559)) (node (lf 7674638256168252850316) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3408225)) (node (lf 87421711769747) (lf 127008023044231) (lf 132506789159081) (lf 123154966773776)) (node (lf 1400995) (lf 7583965201) (lf 134156727894194) (lf 1335363))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 3288719377) (lf 121510733439179) (lf 3359035)) (node (lf 12013756563) (lf 8389107757) (lf 1585320401457250336) (lf 3342697)) (node (lf 103914654638235) (lf 15638012041) (lf 68727060930667) (lf 14630977626)) (node (lf 1324083581831888902) (lf 63227757764691) (lf 958569) (lf 16241279011))) (node (node (node (lf 112711552966797) (lf 128658296356966) (lf 112711552966797) (lf 112711552966797)) (lf 63225878437907) (lf 68725718605853) (lf 3342661)) (node (lf 118207768879251) (lf 499761) (lf 860261) (lf 3424627)) (node (lf 18144022421519) (lf 1679437) (lf 139104396091565) (lf 117658213859356)) (node (lf 1044931881915957384) (lf 120410953375891) (lf 1139544861982818492) (lf 138550143057966)))) (node (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 1540282755446358086) (lf 3440927)) (node (lf 783713206178758790) (lf 12282388647) (lf 139103322218709) (lf 3490135)) (node (lf 32437673631771) (lf 1630279) (lf 127558852821158) (lf 3473791)) (node (lf 123705863954589) (lf 5033746447) (lf 1085497268139327664) (lf 15369224222))) (node (node (node (lf 13356032135) (lf 128657222615126) (lf 13356032135) (lf 13356032135)) (lf 26941189349391) (lf 117661972889752) (lf 3244331)) (node (lf 1812127763) (lf 103916399648923) (lf 6510338079) (lf 3539297)) (node (lf 120407060603027) (lf 5436416071) (lf 58830516477995) (lf 128652524994576)) (node (lf 1384611) (lf 101553901350691461164236816) (lf 8389566579) (lf 14631067738))) (node (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (lf 7583703085) (lf 120960977617098) (lf 3522875)) (node (lf 86321931657363) (lf 139100906021021) (lf 123709823778976) (lf 3506539)) (node (lf 103914386186381) (lf 7181393995) (lf 68727060930637) (lf 15436284006)) (node (lf 127004935774343) (lf 63227757748243) (lf 68727329235005) (lf 12215238702))) (node (node (node (lf 1140973579) (lf 131957099724906) (lf 1140973579) (lf 1140973579)) (lf 133602945179827) (lf 53332555702301) (lf 3244363)) (node (lf 100615582834823) (lf 175925887369248) (lf 1908965) (lf 3252619)) (node (lf 10551960966121102950414) (lf 6241787981) (lf 9298226494919463764140) (lf 15369207836)) (node (lf 58827831877675) (lf 1089988771796639890) (lf 3195139) (lf 14631223386)))) (node (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 14430134471) (lf 3293473)) (node (lf 79724190736521) (lf 1531963) (lf 139103322218653) (lf 3473755)) (node (lf 32437673615379) (lf 6912925767) (lf 1908841) (lf 85771570872336)) (node (lf 123705863938193) (lf 1504253957554880526) (lf 1666395641519816786) (lf 133051511095326))) (node (node (node (lf 110510650499207) (lf 123159932829786) (lf 110510650499207) (lf 110510650499207)) (lf 1360112928808026126) (lf 51133398278219) (lf 3457327)) (node (lf 5570256915) (lf 102816351084699) (lf 778327) (lf 3342691)) (node (lf 120407194820755) (lf 14027399367) (lf 1630361895557480490) (lf 10470227996)) (node (lf 1482921) (lf 132506252353737) (lf 13724936101522781798484) (lf 1335397))) (node (node (node (lf 11476787339) (lf 15436914790) (lf 11476787339) (lf 11476787339)) (lf 132503030849709) (lf 120410617757850) (lf 3506497)) (node (lf 954862087250813074) (lf 1135011022429913260) (lf 106994141352965631956762658) (lf 3342701)) (node (lf 8117288054694580748428) (lf 99740291233316286277107722) (lf 110016824881924623227781164) (lf 16912679036)) (node (lf 6715398561535624495238) (lf 102158438020455122562727954) (lf 1711436585662906428) (lf 119858445107246))) (node (node (node (lf 3154255887) (lf 138554706460786) (lf 3154255887) (lf 3154255887)) (lf 133602945163411) (lf 105180088500219139439820828) (lf 3440975)) (node (lf 118209782145171) (lf 811075) (lf 57731273482311) (lf 3506553)) (node (lf 2214846493) (lf 14832738507) (lf 62129722695729) (lf 133051376877596)) (node (lf 58827831861259) (lf 7852433491) (lf 3326211) (lf 15436529766)))) (node (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 14430150809) (lf 3260709)) (node (lf 114908697059465) (lf 32439015923739) (lf 8265136760400524181660) (lf 3244381)) (node (lf 50031738740763) (lf 98531217821732469624815622) (lf 7584161865) (lf 12214992912)) (node (lf 352291) (lf 6510223433) (lf 134706483716307) (lf 1490979))) (node (node (node (lf 900812294652502150) (lf 128657491050586) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452175) (lf 12765570287955625001034) (lf 3162419)) (node (lf 14161191059) (lf 8389107771) (lf 53332555735073) (lf 3178857)) (node (lf 120409073868939) (lf 1712329) (lf 129758144512170) (lf 1491096)) (node (lf 1876149) (lf 1008921229187940496) (lf 139104664330421) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 68725987057755) (lf 3195205)) (node (lf 1252017190627065862) (lf 1499311) (lf 1089997568963535010) (lf 3457393)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 139104127639757) (lf 95667980976156)) (node (lf 15637749927) (lf 133605361361107) (lf 139104597410012) (lf 126455514972206))) (node (node (lf 25840603750407) (lf 8929061900174174208146) (lf 123709890977997) (lf 3342673)) (node (lf 7896026205551422750854) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3375485)) (node (lf 6509830175) (lf 15906513101) (lf 1657386792527724592) (lf 95668115193886)) (node (lf 129205167038635) (lf 16443416787) (lf 3547567) (lf 16912924796))))) (node (node (node (node (node (lf 1335431) (lf 12483076154) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 16443416725) (lf 3244315)) (node (lf 96216999387275) (lf 16443220149) (lf 139103053766861) (lf 3359063)) (node (lf 1269787) (lf 1876173) (lf 128108608413863) (lf 3383707)) (node (lf 10625756950164884652048) (lf 5436432455) (lf 132506990739632) (lf 119857371365406))) (node (node (node (lf 11208351879) (lf 14362124374) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486540) (lf 15101141145) (lf 3260711)) (node (lf 7674638256168252850312) (lf 12685107379) (lf 6510338139) (lf 3440993)) (node (lf 87421711769739) (lf 117661167575174) (lf 1049465172316979368) (lf 9664503824)) (node (lf 1466531) (lf 62128917192781) (lf 134156727763122) (lf 14362001443))) (node (node (node (lf 2885902347) (lf 15369764960) (lf 2885902347) (lf 2885902347)) (lf 7583703087) (lf 121510733439131) (lf 3391803)) (node (lf 14161240211) (lf 8389107741) (lf 15101305041) (lf 3359083)) (node (lf 121506840682651) (lf 1663051) (lf 62129722712109) (lf 15033630816)) (node (lf 1324114368157466630) (lf 63228026200147) (lf 25233883240) (lf 16241680498))) (node (node (node (lf 918828892453707914) (lf 131956831289446) (lf 918828892453707914) (lf 918828892453707914)) (lf 1378133375235407890) (lf 68725987057749) (lf 3211591)) (node (lf 87421443301511) (lf 499745) (lf 893029) (lf 3178869)) (node (lf 17044242358287) (lf 5436448843) (lf 139104127393965) (lf 119857237147676)) (node (lf 1400875) (lf 133605092909203) (lf 3129438) (lf 12483739706)))) (node (node (node (node (lf 89070240874630) (lf 131953878499386) (lf 89070240874630) (lf 89070240874630)) (lf 4094042157) (lf 1540282755446358038) (lf 3473695)) (node (lf 1187857) (lf 100617327796375) (lf 123709890928797) (lf 3359067)) (node (lf 50029859676187) (lf 5839069255) (lf 1044962122311188646) (lf 3506559)) (node (lf 123705863954585) (lf 1504253957957566534) (lf 1990771) (lf 126454441230366))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417126) (lf 123159665246360) (lf 3309867)) (node (lf 3422740499) (lf 12550824107) (lf 6376087639) (lf 3162467)) (node (lf 102814874558603) (lf 7047028807) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 1417379) (lf 132506252353741) (lf 7852679253) (lf 15033172003))) (node (node (node (lf 11476770955) (lf 133055940280416) (lf 11476770955) (lf 11476770955)) (lf 7583703057) (lf 990912328639266970) (lf 3350935)) (node (lf 117108525670547) (lf 139100905971869) (lf 1859683) (lf 3178861)) (node (lf 121506572230797) (lf 6107521035) (lf 68727060930605) (lf 15704719466)) (node (lf 127005875364007) (lf 63228026183699) (lf 68726792364093) (lf 102266258800686))) (node (node (node (lf 1140973575) (lf 138554169589866) (lf 1140973575) (lf 1140973575)) (lf 133603213615283) (lf 68725987057693) (lf 3293515)) (node (lf 118207768879239) (lf 581699) (lf 1941733) (lf 3375481)) (node (lf 10551960965571011592206) (lf 7315529805) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 32438747488267) (lf 1089990970819895442) (lf 3227907) (lf 15033876576)))) (node (node (node (node (lf 2617368583) (lf 14630469699) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 14430134423) (lf 3178789)) (node (lf 97316511015053) (lf 33539064487979) (lf 139103053717661) (lf 3490139)) (node (lf 50029859659795) (lf 5839052807) (lf 7584161895) (lf 86871082516496)) (node (lf 123705863905425) (lf 1712209) (lf 1666395641519816754) (lf 138549069316126))) (node (node (node (lf 92919001325703) (lf 14630559834) (lf 92919001325703) (lf 92919001325703)) (lf 97318524510375) (lf 51133398278171) (lf 3506479)) (node (lf 5570453523) (lf 1548349) (lf 6376054815) (lf 3424615)) (node (lf 120407194820747) (lf 1646791) (lf 130307900334283) (lf 10604445726)) (node (lf 1876137) (lf 123709085524113) (lf 139104664576213) (lf 1876131))) (node (node (node (lf 13624270987) (lf 15705350250) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 1810525) (lf 3522881)) (node (lf 1237015) (lf 1532087) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 139104396091627) (lf 86871887822876)) (node (lf 8486285992611741450374) (lf 120410953392339) (lf 1711436585126035516) (lf 123156980039726))) (node (node (lf 25840603750411) (lf 133603213598867) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 118208171532423) (lf 630857) (lf 57731273482279) (lf 3539321)) (node (lf 53328528793629) (lf 15906480331) (lf 62129722499121) (lf 138548935098396)) (node (lf 90067113590792198824411146) (lf 7852499029) (lf 3350935) (lf 15704965226)))) (node (node (node (node (lf 4765048839) (lf 16241279043) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 15101255881) (lf 3309861)) (node (lf 6493974569610265067656) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3342685)) (node (lf 50031738707987) (lf 127008023060679) (lf 13282160193960349040712) (lf 102264245534736)) (node (lf 417827) (lf 7583965257) (lf 134706483585203) (lf 1491107))) (node (node (node (lf 1138699) (lf 131956025983066) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 12765570287955625000986) (lf 3277107)) (node (lf 10403111059) (lf 68723570860077) (lf 1585320401457348688) (lf 3211625)) (node (lf 6862900449933387776138) (lf 15638077641) (lf 129758144315562) (lf 12483493946)) (node (lf 1026919682631073954) (lf 1080978823225868432) (lf 1135041812513980596) (lf 15704809578))) (node (node (node (lf 86321394720907) (lf 16242221170) (lf 86321394720907) (lf 86321394720907)) (lf 797232803100295312) (lf 53332555816989) (lf 3227973)) (node (lf 1252047976952643590) (lf 1499295) (lf 1089999767986790562) (lf 3482023)) (node (lf 1302559) (lf 119860459298954) (lf 139104127639725) (lf 12215091228)) (node (lf 11879653513) (lf 120410819158163) (lf 139104597409980) (lf 128654538260526))) (node (node (lf 2080497671) (lf 12685058227) (lf 139103322218715) (lf 3162451)) (node (lf 10268893333) (lf 1679561) (lf 1612345848116297766) (lf 3391869)) (node (lf 2214830097) (lf 14027432077) (lf 1657386792259289136) (lf 12215107614)) (node (lf 129204227498123) (lf 1810645) (lf 3383707) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a43bc4e70aa5 0xe3a43cc24f048e 0x13fa43dc3a10956 0xc2a43ec19b0342) (w 0x1c1c304487f867a 0x2122440c6510c13 0x1c1c32848838a2e 0x221e08e8168910b)) (q (w 0x1bc232bc5fd0cad 0x47440248898de6 0x223626c850a9117 0x18c2447c4230615) (w 0x1bcc35348918e0e 0x12b426246a78de2 0x145c2e346f182fa 0x225630486a29127))) (q (q (w 0x225e2ff87050bcd 0x1a8c44cc7070e09 0x2276262889b8bce 0x1312322c7070c89) (w 0x17e435c489f830a 0x1bba451c5031143 0x18c244cc5e71132 0x7742944631910a)) (q (w 0x21fe1b9887e914b 0x184a453c7070db1 0x22ae0b588a98bfa 0x186c456c6ed0da1) (w 0x22b432f48af8aa6 0x1b622a9c2fd0aa6 0x117c3b948ad9122 0x1c3c2f348b1907e)))) (q (q (q (w 0x179c2fe87109167 0x1b7c30746138c26 0xaec3b948b58c6a 0x22e6186840c916f) (w 0x8c245dc11d02d5 0x22fe3c088bd83e2 0x23060be81790e49 0x3a461c6a30989)) (q (w 0x18f2462c1a704ee 0x6ac13486170df2 0x231e45a816a8c7b 0x1612464c6450ca1) (w 0x155c29f48cb8aae 0x13341fc887e919b 0x197a467c45308a2 0x11d417e869d0dda))) (q (q (w 0x234e0e7850c91a3 0x2356176888102d9 0x235e37f87010d49 0x195446cc6ab0d51) (w 0x237636f867691b7 0x1aac33c48df8e1a 0x1e1a470c6370cf3 0x4c400748e3895e)) (q (w 0x1c1c34748e5825a 0x192a474c6a311cf 0x1c04323464b8bf6 0x1a5a475c60b0c8f) (w 0x2394401464b8c96 0x1eb400748ed8f46 0x4cc095812f0f5b 0x239c37e48ed91da))))) (q (q (q (q (w 0x23c63e5800e91df 0x3a3d8c7b1001d 0x17dc33247a38f46 0x179a479c62105fa) (w 0x123418548f58e16 0x107444748f78922 0x236e46d82ec911f 0x8cc31ac5f90c69)) (q (w 0xb4c2ef46538ca6 0x6ec0de84ef09e2 0x12e425a878491f3 0xc2c3db800e91f7) (w 0x23f613182a08f6f 0x23fe27784f10bb9 0x1834480c6f30d15 0x240e38386868c1b))) (q (q (w 0x18e23cfc79f001d 0x121c18546398bfa 0x241e48186a2920b 0x1842484c7010dfd) (w 0x1ea40df45fb8bf6 0x196c17e46119052 0x13bc27885de8f53 0x218c3e581be9217)) (q (w 0x6ac2fb86208f97 0x13ac27885a48bef 0x22be45781aa8c43 0xbb2486c4d90a79) (w 0x1c1c33946538ca6 0x1a42488c6a3121f 0x237430746918e02 0x1622489c3930c1f)))) (q (q (q (w 0x12e43be49158ac6 0x238e4718784922f 0x238c25b84b31045 0xaf415d877691c7) (w 0xbb444287049233 0x246e16388858bce 0x247640582bb0edd 0x247e3ae82c70fc9)) (q (w 0x1e42490c79b001d 0x212a491c79509a2 0x12240aa492589a2 0x13ac27885a2924f) (w 0x75e0d181d69253 0x24ae0ec81dd0b15 0x16242c3833f0a4d 0x1e3c086876e925b))) (q (q (w 0x1aac387492f9016 0x24c6309816c8e1f 0x24ce19e83410b15 0x20d22fcc5f90db9) (w 0x24d63b4885108ca 0xa8a363c7070d8d 0x1e2249bc2c103e2 0x22b42bd49398972)) (q (w 0x1b9637986e49277 0x15b249ec3d70615 0x1be42f4456d89de 0x6ac0008617127f) (w 0x7ae0f581f31283 0x24e20f9c7010dc5 0x7c411a46e38956 0x250e2d687969273)))))) (q (q (q (q (q (w 0x18c6118863105d9 0x17a62f585e90001 0x16622f5c9090db5 0x1c0431946db8b5a) (w 0x232646482a28c67 0x13722fec5fd0c99 0x1bf226ec1a909d6 0x16c2a049458c8a)) (q (w 0x15c2a0494780b2 0x155c29e494980aa 0x25362d585969297 0x1772453c8a70ce5) (w 0x155c2ee494f8b56 0x2416241890492a3 0x10042e04953889a 0x16542a1894e92ab))) (q (q (w 0x1b2e36f86ca92af 0xa1c2ee49598c92 0x7c4299495b8bc6 0x14cc4ac82a292bb) (w 0x257e38086c892b3 0x178a4b0c3fd07d9 0x17f414f49638a86 0x259e290858492cb)) (q (w 0x1b22456c8ad0461 0x150c2c246338c66 0x25a6120858a8d93 0x19fa4b5c4050bc5) (w 0x25b632d867f8df2 0x25be3f082450e5d 0x25ba4b8c229048e 0x15142eb496f90f2)))) (q (q (q (w 0x240e48186d892e7 0x15f24bac3e308a9 0x1bcc35b49778a8a 0x24ee49d823292f3) (w 0x10624bdc47d0615 0xc2a4bec02b005a 0xdec19e897f87fe 0x260e19b83289303)) (q (w 0x149a4c2c37508a1 0x261e2c2858903c2 0xc2a4c4c4010615 0x13324c5c41b083e) (w 0xfec185498d831a 0x25ee23d897a931f 0x14ca4abc9570a5d 0x22b42be49918d96))) (q (q (w 0x17fc37e85d69327 0x449f865a8bff 0x6b4007493f85fa 0x26561da830a835b) (w 0x1632479c8f30355 0xcf426649978482 0x266e20085dc9333 0xa824cec4b50fa5)) (q (w 0x44c3b2499f8bfa 0x12bc3ea49a19046 0x13ac26d49a38fa6 0x269625587d689b7) (w 0x128246dc8db0981 0x1b8224fc49f060a 0xd5c22944a18d56 0x10142d146e1890e))))) (q (q (q (q (w 0x26a61ee8451134f 0x26ae26c83150fb9 0x1f924d6c3370831 0x261422a49af8bc2) (w 0x314156813e930b 0x26ce44d84c09363 0x10f44dac6910e11 0xd3c49f49b78bce)) (q (w 0xcd428849b98692 0x13642d149bb867e 0x113402d8360937b 0x167c2e049bf88a2) (w 0xa742cd49c18506 0x17fc34749c38a6a 0x171a347c43d0bff 0x271e28a89c58b56))) (q (q (w 0x14ba4e4c50b0b46 0xf0c49f49cb8a8a 0x1c342f349cd8796 0x1ae44e8c6df139f) (w 0x109c212830a8d73 0x26561d7899493a7 0x27561a6810f0881 0xe8c0b588950989)) (q (w 0x4340b4489580e6 0x276647484c093af 0x1aa24edc55d0a75 0x9cc2d244a18942) (w 0x14641d4857893bb 0x277e1d0857c8a33 0x169a4f0c3a10985 0x24441c749e384c6)))) (q (q (q (w 0x16ac4f14911898a 0x2796291850c93c7 0xe7426249e78396 0x27ae0ec81d693d3) (w 0x119415b815b0eb9 0x1a324f6c5d10ba6 0x221a387c5e70e1e 0x1c242f349ef8c26)) (q (w 0x27ce23789b293e3 0x1f944fac2cd0eb9 0x26bc4fbc45d08be 0x11744d949af88ba) (w 0x26be22b89ae93f3 0x179c37f87010e11 0x11744fdc5d10e13 0x27f62d585b70fca))) (q (q (w 0xe64332c66505f9 0x26e4315838f0c9e 0x140c1e5851b038a 0x1adc33b840d09fa) (w 0x133c37986df0d16 0x179c2d1870b0e1a 0x1f643cc87d113fa 0x174a315c31507e2)) (q (w 0x1c2e38386b78dfa 0x6fc2b781cd13c9 0x27fe016850c93cb 0x145c35cc6b909f9) (w 0xaf43e74a018fc2 0x281620e873a9407 0x5ba503c6ab0d19 0x18ac30980db00fe))))))) (q (q (q (q (q (q (w 0x150c258877d023a 0x1f3413982df0f9e 0x150c25889fd0b4e 0x27f610188c48c57) (w 0x179c38282bd0e15 0x16dc3f282d70f9e 0x1f5425885430b56 0x280650087dc8e17)) (q (w 0x1c4408e82bd133d 0x282616f85e70efa 0x1f3c50085570fca 0x169c267826304e6) (w 0x12c43e6870b0b46 0x1f5450287d3062a 0x17f4388470b8fba 0x28362f382a51417))) (q (q (w 0xb0415089450bad 0x314007813d0f9e 0x23943ae810704c6 0x10143f285a70f36) (w 0x115422684570906 0x1df2385c5430e16 0x10042d148e585b6 0x1c2c507c537128b)) (q (w 0x2846160875c8e17 0x28261398a090f9d 0x268c20085a704c6 0x284e3e687d5140a) (w 0x280e3be82db1405 0x28143e9862b0fad 0x4744cf462b8fba 0xb7c2f3877d0e22)))) (q (q (q (w 0xa9c13f87cf04f2 0x1e6c47b85e1056e 0x18ac153c2630fb6 0x1c2c2db85a7000a) (w 0x284c3f28a051346 0xffc226462b8faa 0x12fa315ca0f0c56 0x812385c5790942)) (q (w 0x5cc26642b5856a 0x18ac26c8944933f 0x283e1d084be8c57 0x5cc12080a50e35) (w 0x283a048c0690122 0x1a9637f87010d4a 0x1c1438386a3097d 0x283e1d087058bce))) (q (q (w 0x28243e64a138fc2 0x157425887e504c6 0x282631587db0616 0x16ac50ac8991125) (w 0x1f842588a090b4e 0x18ac18585590fba 0x16415a4a098fb6 0x282422687d4856b)) (q (w 0x18ac185838106ee 0xa0c2e14a098fb6 0x136450bc5a30b52 0xc2c2ae8a091433) (w 0x284a315c7db0c56 0x129c2ae87e508ba 0x284e1fc830a9413 0x282631587db1412))))) (q (q (q (q (w 0x15e436ec9d10db9 0x286e50487d693a3 0x240e2bc89030819 0x286c50ec5591425) (w 0x103250dc62b0fb6 0x2441c94a1f862a 0x1b6433a84c50afa 0x1a2c38386f30d46)) (q (w 0xe84254840d0d0e 0xe0c3f083150123 0xf8c3e987dd06fa 0x15642a183c10fae) (w 0x286c3ea83dd0616 0x1032254c7db0c56 0x1a2e18a86758e1e 0x108439d4a1b933a))) (q (q (w 0x1abc37c865a9443 0xe7c2d984d705fa 0x1aec2bc889309fa 0x1c1c35586d90dde) (w 0x145c20686870d1a 0x28843e9899d062a 0x1f441b2855d0fca 0x14ac2c787d90f32)) (q (w 0x12a431583c10a86 0x284a254c7dd0fc2 0x18ac254865b8fb6 0x12a631587db143a) (w 0x16d433186a10dd5 0x15e42e383a705fa 0x145c36c86ef0a32 0x1a3628b84fc8a33)))) (q (q (q (w 0x114a509c2050a81 0xe042b08541056a 0x13641ee830b06ee 0x15861fc83ea856b) (w 0xc9a32fc65f05f9 0x142c50ec50d005a 0x28960d985291447 0x144a513c5151445)) (q (w 0x27b2452c50b114a 0x2f43f285a50b56 0xe041c180c70192 0x1f6c18583eb0aba) (w 0x12a426c862b0a86 0xe0c04849ed8866 0xf743e9830b06fa 0x150c50487d507c6))) (q (q (w 0xc343f0862b0782 0x1f6c25484d9114a 0x282620a862a8123 0x1bfc38086890819) (w 0xc3431583c113da 0x282421989a30fa6 0x12a43ed84d9114a 0x1694153856e8d13)) (q (w 0xc141f083fd144a 0x10cc4d1862b0d12 0x229404887d71412 0x24625487db09b2) (w 0x6d4007852913fd 0x150422985c300b2 0xddc2ae83810b4a 0xf741f4830b056a)))))) (q (q (q (q (q (w 0x1e6c45280910faa 0x12a426c862b0fb6 0xa9e1af8a128123 0xc19381d50a25) (w 0x6fc136826f054e 0x169426c8a230a46 0xc2c1ee83d907fa 0x1e6c048855b0ab2)) (q (w 0x12a426c862b0fb6 0x3c072873a8123 0x47415242a78f36 0xf860c2871a856b) (w 0x12a61ab847d0899 0xe9426681950e35 0x474220462b872e 0x104448384be8d13))) (q (q (w 0x106407884308dff 0x198e33182fc8e03 0x187c27e86a10622 0x16cc2d181ab099e) (w 0x1bd435d88930b56 0x12fc2a786a90d56 0x1bd61d085170e16 0x11743ea83570899)) (q (w 0x1f5c4d286f508ae 0x1f743ec87990fa2 0x1f843ed830b06ca 0x241e26785a28e17) (w 0x1ae2385ca210e15 0x1f8428b84af062a 0x172450b84cf0fba 0x1ae638587d30fb6)))) (q (q (q (w 0x11f43eb899d0de9 0x1f541ab844d08ae 0x1e643e8870b0d72 0xc2c1b287dd0fb2) (w 0x253a35cc7e10fb6 0x1bbc25f889308ae 0x129c1d088970d46 0x1f743f080910fae)) (q (w 0x171a37ac6b90fca 0x17742d584b11132 0x1f6c04886f511ee 0x1f943ee87e10a2e) (w 0xd5c4a946f58d72 0x1c2c37a87d48e17 0x1f6c18586b90fca 0x1a9e35385c68d73))) (q (q (w 0x11744c383970e09 0x1ae404887d7094e 0xebc4c346f58fb6 0x1f6c18580910dea) (w 0xb7c3e646f58d72 0x474385c77d0e0b 0x1c4432c864d0546 0xaa415b87cf0bce)) (q (w 0x14fc4d285e303ce 0x261c1b9899506f6 0xc2c04886f50fca 0x1f3a326c6b90fb6) (w 0x196608e810f13ea 0x6c1e583c31371 0x140c1c7840d0a36 0x1aec339868709fa))))) (q (q (q (q (w 0x1aa435186ab0e0e 0x19ce18a84bf0dfe 0xdec10282150b11 0x261422682b300b2) (w 0x1a1e1ab853f0f36 0x1f52354c96d05f9 0xc2c35c864d0d0e 0x1a5a326c0910fb6)) (q (w 0x4f422a46878d56 0x1aae47287ce8d2f 0x1f8235cca0b0bcd 0x193235dc7dd142a) (w 0x223c39d46f58802 0x281432646ff8fb6 0x1f5c22e86728e0f 0x1cec4c38425072e))) (q (q (w 0x1f643cc87d11402 0x22663ee83150fb6 0x1b7c1cb8677071d 0x179c500870d130e) (w 0x22643ea844d068e 0x1f9438387d3062a 0x2443ed83ff0bba 0x168c26787dd0c9a)) (q (w 0x44c35546778dea 0x1ae415046ab821e 0x1b7e24185dc8d73 0x19dc4d2841b1339) (w 0x1741af464d8c9a 0x177233bc53d0a76 0x1c1e2db86f5891a 0x1174386c5dd0fc9)))) (q (q (q (w 0x1f44339889988ae 0x10fa339c7d90f32 0x1332472c5e7136a 0x23dc2ee494f87fe) (w 0x25b618a838e92a7 0xaae15582170409 0xc2c1ba85e3142d 0x17415587db128a)) (q (w 0x243426c85a90a76 0x19363cd80910c9a 0x288c3cdc5150b8d 0x237e46f85e6928b) (w 0x1f3a4d2c07302d5 0x244c0b549b58546 0x196c326491380e6 0x136e0d484da8cb7))) (q (q (w 0x75213ec1a704f9 0x13c42e041d58346 0x137e0d484de8b83 0x16fa102c1a50409) (w 0x69c13d45bf89e2 0x9e60d3827884f7 0x15aa2e1c4f10b85 0x13b4294456b89de)) (q (w 0x15be277856e8a53 0x149a2b4c4ef0ad1 0x13c44aa452789da 0x270627889c092ab) (w 0x7e2155c1a70555 0x139428f41f9833a 0x16d627485b48a3f 0xd5218ec2ef0639)))))))) (q (q (q (q (q (q (q (w 0x67c134435585e2 0x99e0cf826684d3 0x15520e2c19b0389 0x139c2a8455589ce) (w 0xf5617983d48aa3 0xf4a1e8c2f307a1 0x6740fb43d385e6 0x71e0cd81c683ef)) (q (w 0x134a26ac1a109a9 0x68426b44d38342 0x221e259888689af 0x7aa31ec19f0c79) (w 0xbc44dc41eb833a 0x244625589109373 0x27e244ac4b91129 0xbcc4e649ed894e))) (q (q (w 0x244e25c8912939b 0x24f2c00713c9 0x17d400045f38be6 0x17b62f680008beb) (w 0x22f7c5ef0001 0x185c0d540018be2 0x185e30c81aa8be3 0x6aa30cc61b0355)) (q (w 0x187c0d5461b8c3a 0x187632e82fc8357 0xcca17ec66105f9 0x1c442f343338cd6) (w 0xcce37983328bcf 0x180230fc6f90d5d 0x1be431146018df2 0x17b637d85ec8c47)))) (q (q (q (w 0x187230bc6fb0c2d 0x1bb42f7461d8df6 0x186637686188bdf 0x1ac232ec6ed0cbd) (w 0x1b5c313465f8dae 0x198636b86c08c4f 0x186a000c6d70001 0x1b5c17e461b8dae)) (q (w 0x1856350861485fb 0x19ba334c6a10cd1 0x1a84341466b8d42 0x17ce35085f28cdf) (w 0x190a331c6a10cc5 0x193c2fa46438c9e 0x68e0d1800e8beb 0x3a0d8c1b1001d))) (q (q (w 0x66400741a98352 0x6960d2800e8333 0x3a0d3c1a7001d 0x1e9400741af835e) (w 0x1a0e3da800e8c9f 0x3a350c77b001d 0x1f1c00746af8f76 0x1b063e1800e8d63)) (q (w 0x3a36bc75b001d 0x1c6400746ed8f7e 0x1e00381be801f 0x6fa005c00b037d) (w 0xbd426a400d801a 0x134e17a84d2837f 0x6fa26ac2f509ad 0x138c26941bf89c6))))) (q (q (q (q (w 0x135627184d489a7 0x270226bc4eb09bd 0x5ec44a44df87fa 0x1be627789e48de7) (w 0xc5432683c10ce9 0x19d63ee89a30fa6 0x239237dc69113e1 0x124c3ae87118d56)) (q (w 0x288433a471988ae 0x104c0b383948ceb 0x1a4448088dd0886 0x1d6e4f888f5139e) (w 0xe4c38d80731405 0x23741cb83b10546 0x27c44e783850c8e 0xacc3e782050432))) (q (q (w 0x114c0f38059020e 0x1f941ab853f08fa 0x26ac4ce859d12a6 0xf8c1ab87d30a76) (w 0x193404887db0cea 0xf741af465b8cb6 0x9e233ac05d0616 0x144c0dc877b83a6)) (q (w 0xabc1f58325040a 0x22aa3d2c0c9034e 0x1d7437b80730d56 0x64c2e3871b0efa) (w 0x10b428a8197031e 0x1bde0b984b11446 0x69428981d30f99 0x16ac37b83e7082a)))) (q (q (q (w 0x17426687a50b4a 0x1f541ba8373060a 0x1934486867506ae 0x24426c853b0fb6) (w 0xc941f5465b8cb6 0x25b233ac0c9034e 0x149c2c546f7869a 0x149e2b6821f0366)) (q (w 0x1e9632d84db0b45 0xfe43ed830b0802 0x69a3dac7db0616 0x1f523ddc00b000e) (w 0xdf426647bf8962 0x1f1e1a684428f87 0x28841f54895823a 0x196c26d85a50192))) (q (q (w 0x1e963d287b5060a 0x1692455c34d136d 0x16224b6c3eb0192 0x12c435d49ab8702) (w 0x28844d149b7875e 0x90417649a38d76 0x1bbc2e385150b1a 0x12c42f388970cae)) (q (w 0x268c2b185e3056e 0x12444db84cd02e6 0xc1426d87db142e 0x1e942d5865b0f6a) (w 0x146c47947a58faa 0x270650885d49347 0x15f24f2c8970ca1 0xb5c3e649f58dba)))))) (q (q (q (q (q (w 0x225416f877c93f3 0x27c434888958f9a 0x27e43e784b10782 0x1e9432d87df0faa) (w 0x4fc0c7873a8f4b 0x285c2f182ad028a 0x5162d480c50fb6 0x13324ffc2bd0541)) (q (w 0xd641bb8373028a 0xc1426d8985089a 0xd64229414588fa 0x281608682a09407) (w 0x286c3e94a098576 0x1f740a283c107c6 0x5163da87a50cb6 0x269a3d2c563130d))) (q (q (w 0xff42d447b587f6 0x183c0b549a78b4a 0x47c0fb460f872a 0xc2c212873a83ef) (w 0x87c2b64a0b8fb6 0x17a22b6c5850b16 0x198c3d4862f03ee 0xc5c187820d06e2)) (q (w 0x14d421e84430086 0x1a1c1c8838f0a5e 0x273c45988dd0d96 0xd343cc87d10fb2) (w 0x2846111856a83ef 0x17d237ac6f50bc2 0x284e0b680db01b2 0x110250dc2c50bed)))) (q (q (q (w 0x119408985d711de 0xc344524a258582 0xc5c187893e9453 0x28b623289d49457) (w 0x2292517c3c1120d 0xe3c297830d099e 0x15f436c890f0d8e 0x1b1e1cb83b110f2)) (q (w 0x239c37e82c70bad 0x28ce267852e9463 0x247c23285ff13a9 0x289a2ffc5c90eba) (w 0x30c1f54a27899e 0x28d60ca84cc8187 0x1df251bc4930762 0x28943e782db0bfe))) (q (q (w 0x13322ffc34d0286 0x1cc3be818d0d8e 0x28dc38d88df0722 0x17fc3ae84930c56) (w 0x282c0a287db069a 0x196c3ef87e10a8a 0x1aac51884408bff 0xf0445c462b88ca)) (q (w 0x1b1e30981688d57 0x5d426684930eb9 0x1d7245cc3af02e6 0xe0431584cd0326) (w 0x7b431e462b8a86 0xa8c15088df81b2 0x1944304864502d2 0x1f3c08e82bd05da))))) (q (q (q (q (w 0x162412087cd05ae 0x1df445c834d0c56 0x1f4c1d7858f0fb2 0x196c3ef842d0e0a) (w 0x17fc5108a0b060a 0x3400389208bff 0xf042d3462b8016 0x22e618789cc8e0b)) (q (w 0x103c08380d702e1 0xc3c3be89cd0886 0x1a4039801900da 0x19e45038391071e) (w 0x27c4459834d0d22 0xe5c1d884cb0e36 0x1f7c1b287990fb2 0x364161894080db))) (q (q (w 0x5a4176801500d6 0x225c2fd865102d6 0xb4a265c96f1166 0x1f342dc821d05ae) (w 0x158c4a985e30b12 0x1d7438d810f0996 0x63c0c981970efa 0x10b403684cd02e6)) (q (w 0x1e643e887d90fb6 0x282c248865b060a 0x1b62ff87e50fa6 0x1b22ffc3a50af9) (w 0xd343ef406d9442 0x103c057863c92a7 0xadc15088b3140e 0x15142a387e50bc6)))) (q (q (q (w 0x225c32386d90afa 0x21e44fc87cf13e2 0x196c3ef858f0fb2 0x282c03687d508fa) (w 0x15144fa4a31820e 0xf8c51887d293eb 0x113422987e10782 0xec41b9837d075e)) (q (w 0x1b43ea847d072e 0x25bc4424a319416 0xa8446f89d69473 0x179c32388a90546) (w 0xb5c3e7810d13e2 0x163c3ec891f0f9a 0x237e3ae877d0fbe 0xadc22983770bc5))) (q (q (w 0x11f42658a39020e 0x148c10e825e8997 0x158c2c285890bc6 0x1d7438d88df0996) (w 0x63c0c981970efa 0x1f443ec87d3085a 0xc140a2865b0f32 0x28c423e84cd02e6)) (q (w 0x2884505806d0faa 0x132e192841880db 0x245c09a892101ee 0xf8c4c2844d06b2) (w 0x1b43df847d133a 0x26fa036c1451416 0xf24388414587ba 0x1bc18c83928cb7))))))) (q (q (q (q (q (q (w 0x1efe38485d48e23 0x1a3a46fc8ef087d 0x1752347c545069a 0x237e160811311be) (w 0x55a48bc1930e75 0x43c2f0875d080e 0x103232cc1070cb2 0x281c2fd816b071a)) (q (w 0x27c434884431166 0x267610d856e923f 0x22943ee4a318a82 0xe4402084429473) (w 0x1b162fa86c49477 0x289e2ca8a270b8d 0x1df43ae810f123d 0x247e0b9818f0326))) (q (q (w 0x1b4e2a886630da5 0xc5451c4a3d8426 0x269251cc7db061a 0x4344d24a3f8c26) (w 0x63c12884750efa 0x17dc39d863b0d3e 0x8442a285490c2e 0xaf417685d50ba6)) (q (w 0x179c32886fd1152 0x12ec3cc87d9112e 0x237a23ac5ad02e6 0x153447948df88ca) (w 0x4d4490454d8a9e 0x41c2294a41826e 0x29161a3844c9487 0x10fa523c31509f9)))) (q (q (q (w 0x1c32524c10f08ca 0x178a386c5ab0b5a 0xa1c2e04a4b850e 0x293e0148418949b) (w 0x29462e385150b09 0x1f4a349c6931112 0x1c6638c83c91442 0x26dc3e983c9144d)) (q (w 0x282c47a88890dca 0x1334510806d0fc6 0x1f8c50587190b5a 0x2224513471980da) (w 0x26de35d88f50dca 0x178a349c6930879 0x1f0a513c5dd149a 0xc145138a0b0922))) (q (q (w 0x1f94505849100da 0x284238cc7d50e32 0x115c44c85e10122 0x1f0e3ed830b0b6e) (w 0xe4418b80431399 0xd340fb853510f6 0x257c1d087990fb2 0x7de459867913e2)) (q (w 0x6430e86670639 0x171c43d83910a3a 0x23d445988890cf2 0x1a41c84a4d8742) (w 0x9044b7834d014a 0x15741be857d0fbe 0x12fc44c85430706 0x225c33c88d90db2))))) (q (q (q (q (w 0x294e3f083a11166 0xbb252ac3750a75 0x161412083b307c2 0x178c15b83e18b0e) (w 0xe5252bc56308ae 0xe5c2c24a5980d2 0x195c2b18a57097e 0x295e45988d90bce)) (q (w 0x198c0df83130819 0x168c0d5861f0782 0x14bc0f684cf0be2 0x26bc2a187cf0a66) (w 0x1f443ec845b1132 0x147a52dc7e30f32 0x168c35f84db09e6 0xcc41cc83c10c3a))) (q (q (w 0x16dc52d84bf087a 0x145452b830b07e2 0x1a444af88d90b8e 0x27c445989011112) (w 0x1f6c3ef834d11ea 0x1f8c3ea87d10fb2 0x81429e4a578ae2 0x1d742ce89f705a2)) (q (w 0x115c22f88990bc6 0xd1c1b9869294b7 0x261c1cb86728d27 0x133c26c859d0fba) (w 0x19ce32680910fb6 0x14ec1ad8a5b0d25 0x19341e086730cee 0x1f8c3ea8a570122)))) (q (q (q (w 0x47c51546938fa6 0x98c1e082a1081a 0x7d426789a70b46 0xadc299852f0616) (w 0x17842a185630f9e 0x116c1fb8899135e 0x1f443ec87db08ae 0x28ae1a685ab0f32)) (q (w 0x295e297820d0aa9 0x133c3688a5b8a6a 0xe741cc85a30cba 0x10f425f83c10786) (w 0x1a444af88d91456 0x27c445985fd1202 0x1f641a685e711ea 0x16ac2b887e50fa2))) (q (q (w 0x254452a86769457 0x28ac3ef80910ce6 0x1f543e986930b56 0x28ca339c7e30fca) (w 0x236444f46938a86 0xf841d986550e36 0x1f6c315489f8b0a 0x16141cb889e8c57)) (q (w 0xadc168862b0a46 0x158c44c85e30b72 0x227e22f875d08ae 0xf4a52ec18311b5) (w 0x27dc2f146a98d52 0x136451c49f788ae 0xf0420683150fba 0x1c344db4a398c9a)))))) (q (q (q (q (q (w 0x11c05685f4936f 0x297e1a685330886 0x2bc4dc8a3b0be9 0x150c52f84d30b36) (w 0x198c33286b3136e 0xc5c22b845b08b2 0x103c25f8315061e 0x257c33c88d9081a)) (q (w 0x22cc48086e50d22 0x1f841d088f513e2 0xf243cc87d10fb2 0xe1c25f49b78fa6) (w 0x1a4446c840d087a 0x23d44f888b31202 0x6600c831c9477 0xc761d0839110f6))) (q (q (w 0x1f3c15b82090545 0x16ac4d785e10356 0x26be22b87990fb2 0x134c4d784350b29) (w 0x1acc18e834d0872 0x147430e86630cce 0x1f642bc857d0a2e 0xe8422c845b0fa2)) (q (w 0x23d437285e70bfa 0x225c36c88b30cf2 0x10c03f893e863b 0xc341c78395073a) (w 0x16442e385150a16 0x1c2c32c8443079e 0x14cc18584d10fba 0x1f6c2a185630a5e)))) (q (q (q (w 0xd343cc87d10fb2 0xf3e2c7852b09ae 0x12fa32cc5570fbe 0x147c2e349af91b2) (w 0x2224268859114c3 0x1b4452d8a6391ea 0xf1c30e865d0d7e 0x27c44af834d1156)) (q (w 0xd34268852e94b7 0x29962a185570fbe 0x299e24b84990615 0xf0421e4a698bc6) (w 0x14ec1a3843c94d7 0x29b632684d90782 0x29be3f08a0f0fad 0x26da538c5f70da9))) (q (q (w 0x1f843eb831d0812 0x22642008a26863b 0x1f5c2c7831d0a86 0x16ac526431d88ae) (w 0x1f6444b8a530a32 0xd343f087e50fa2 0x10242a180910fbe 0x79c48645198fc6)) (q (w 0xd3421c87df0546 0x1f642f38a4d0bfa 0x13cc22c845b0fa2 0x1f3c2d582b70d76) (w 0x14644fb88990bc6 0x1f0c18284290812 0x116c22c831d0fc6 0x1f5c3f08a6f08ae))))) (q (q (q (q (w 0xe641e7431d8fca 0x2364444895f097e 0x23d44f886790d0e 0x1f7c1f883ff1166) (w 0x1f6c2b185570616 0xb3c2ef43cf8fca 0x171c0c185ab0eba 0x97412d85150c56)) (q (w 0xe8c38d85890b0a 0x236444484bf072e 0x1f9445988f51366 0x1f0e1ff899a8a33) (w 0xf3e3eb83cf0a31 0x27c44af89070a5d 0xc2c2db83f9069a 0x150c04885630fbe))) (q (q (w 0x29b44c349078fb6 0xc3452c49b78fb6 0xf04083841902e2 0x1f7c1a688ab0882) (w 0x1df41cb80eb136e 0x19e446c817d097e 0x27c445989b30d22 0x97412d862a949b)) (q (w 0x10a44838a4c94a7 0x1f8c48387c30862 0xc743f287d7079e 0x257c32c43cf8faa) (w 0x27c433c86871112 0x289a32cc8b311ea 0x163c32c89078f86 0x158c37f86728cb3)))) (q (q (q (w 0x14541f046738fca 0x23d432b88890b8e 0x16ac18582b70bce 0x19cc44c87c30bc6) (w 0x115c22d84590cb2 0x1f5c3ed831d079e 0x296a18ec7e50faa 0xf3e25f839d0732)) (q (w 0x283a1f0c5450ba1 0x934479465988ba 0x15e42be851d0ce7 0x116c4e785f90742) (w 0x12ec18e46ff88b2 0x1312526c6590866 0x150c37f4a5982e6 0x2934180858f144e))) (q (q (w 0xe8445988d914b2 0x19643f28a0f08ae 0x19663ec87d10f32 0x142a2a8c6d10aa1) (w 0x293618f86ff8a42 0x14663f285570a31 0x171c2e885150d91 0x23d444485190b5a)) (q (w 0x12fc1cb89f11212 0x6aa28cc8b311b2 0x16b433185d10a96 0x1f7c45583cf078e) (w 0x12fc1ce83990a32 0x22cc4f888d91212 0x1f843cc87d10fb2 0xf0421f43cf8cb2))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c0c8873a8a33 0xc740b984c50746 0x135c3ee8a4d0d93 0x10cc25d855714ca) (w 0x22cc46c87e50b1e 0x29961808a2694b7 0x12ec0b98a6d863a 0x6445364a6f8fca)) (q (w 0x29bc26283a30e36 0x296c39d87e50976 0x22cc46c858f0866 0x155c52f87de94b7) (w 0x297e3cc87d10a86 0x199452f8a650d91 0x103c2068317061e 0x257c52d87d30792))) (q (q (w 0x27c4503868711b2 0x12ec3e887d91166 0x116c22b858f0866 0x1f9422f875d08b2) (w 0x19643f083cf08ba 0x136418f850a879f 0x1b2617f86768cb3 0x161252dc4d91499)) (q (w 0x161a52fc339066a 0x6aa536c589067e 0x296c0484a6f858a 0xf4c33786b294e7) (w 0x641c743d3837e 0x198c53740198722 0x12fc2d9839914df 0x242446c85d10bae)))) (q (q (q (w 0x1f9419589f11166 0x1f443ec85570122 0x29d62a187e30f32 0xc2c2e885630fc9) (w 0x150c3ed83f107ea 0x29e6211873a94ef 0xe741cc86a914ee 0x236422084bf016a)) (q (w 0x27c445986911212 0x29d43ef834d1156 0x29d620487d10fb2 0x236425f8397136d) (w 0x29d44f888b30d22 0x283c3f083cf0fc6 0xe5c1a08584936f 0x26dc45988d9097e))) (q (q (w 0xf3c50787e114ea 0x1aa41fa8a50936f 0x2d41cb839d0732 0x1a4446c8441097e) (w 0x23d44f888b31112 0x26dc3ef834d1156 0x1f443ec840914ea 0xfd650787e1079e)) (q (w 0x17a422080410729 0x1044281801b1372 0x198c3d486b309aa 0x19e446c84bf0732) (w 0x22cc48089790d22 0xf0c1e588f513e2 0x1f744dbc3151476 0x244180832b1432))))) (q (q (q (q (w 0x1f643ed852b0aae 0xf3c3f187990fa2 0x28ec1e08a0f0fc2 0xe52528c3f50fa6) (w 0x29d618b8411002a 0x11c1ce8399139a 0x23642208533097e 0x2404348895f0cf2)) (q (w 0xd3447a89f11166 0x1f642a18a510fbe 0xfd43e98a3b0f32 0x26dc26c87dc94a3) (w 0x193417f832b0cee 0x1e643e887d90a56 0x28ec1e087e30866 0x14d418a81be936f))) (q (q (w 0x17a40208047072a 0x198c3d486b314ea 0x110425f839d0732 0x1a444af867911b2) (w 0x23d44f888b31202 0x29444db87df069a 0x1f4c51d83cb0786 0x1e643e887d907ea)) (q (w 0x22343ef4041879e 0x26de26c853a87eb 0x24251dc2411109 0x641a687df0cb2) (w 0x145428e861d0cce 0x1f443ec85430af2 0x21ea32cc7dd0812 0x19dc1a382ff1452)))) (q (q (q (w 0x644a984d90a76 0x10cc3ed87dd0cb2 0x199c3f083a10812 0x19663e887d90c3a) (w 0x1ba432c85b51125 0x296418e832b05fa 0x222433c88d90bf2 0xe8447a88b3139e)) (q (w 0x12ec3e887d90fc2 0x117422c845b0866 0x19661e787e30082 0x1004333c3d90b45) (w 0x14bc2678a4d0616 0x150c53987df069a 0x11743f2889f0fb6 0x28a60e5851092a7))) (q (q (w 0xc2c29187cd063e 0xb4416785b70c56 0x257c4a985e31132 0x1d7422b87db13e2) (w 0x11743f2889f08be 0x10432c83cf0fc6 0x199e2db866692a7 0xc2a2dac5b50b8d)) (q (w 0x158c26d866714f2 0x1f943f187db0aae 0x29e418e4a5188ba 0x265a18ec4bb02e6) (w 0xc7426282ed072e 0xadc2d585c70a2a 0x236452885e31132 0x23d445986571112)))))) (q (q (q (q (q (w 0x10cc32c89530bce 0x10422e87e508ae 0x10d443d431d879e 0x7dc1fa4659881a) (w 0x1acc3f187dd037e 0xc543e887d90cc6 0xbf437485b50a2a 0x19e432c830d061e)) (q (w 0x23d445989011112 0x117422d87d10fb2 0x28ac4a241f788b2 0x6fc35986630656) (w 0x1f7c1a6852f099e 0x1f443ec85430aae 0x11743f2845908b6 0x7dc3f087dd0fc6))) (q (q (w 0xf3c020831d0fa6 0x27c44af88f51112 0x1f3452f8a2887eb 0x16dc315830b0a46) (w 0x178c44c82d1059e 0x1d7422b87db07ea 0x1f943f1889f08be 0x7dc3f087dd08ba)) (q (w 0xf3c020831d0fa6 0x155c29987de87eb 0xadc4da46598a86 0x10c32c85e313ee) (w 0xe3c1ca839d139a 0x103421a843714ea 0x17f4480895f0cf2 0x179c47a89f11166)))) (q (q (q (w 0x7dc3f083f5062a 0x1e643ec831d0fa6 0x11743f2845b08ae 0x1442020c3cf0082) (w 0x16e42d241f7863e 0x158c4df431d84da 0x4c0e243cf8aae 0x146c19983930a02)) (q (w 0x1f6431382fd073a 0x29ba009c9790fa2 0x16b42e385d30a36 0x11ac009868107aa) (w 0x1f642a183cf0fca 0x115c3ea87990fa2 0x19e44f889091112 0x2c41f983c11166))) (q (q (w 0x23d4480840d0822 0xda41c74333862a 0x294c1de43f586da 0xc0418285850b0e) (w 0xa1c2e38515144e 0x189e2f185dd0b56 0x1c6c022806f0be9 0xe5c1dc8393071e)) (q (w 0x1be3cc87d10b0a 0x13cc3ed8397130d 0x11400a85f490f7 0x21ea44cc393071e) (w 0x1034058889900de 0x1e643e983150822 0x145428d86650fa2 0x189c3f285ad0b8e))))) (q (q (q (q (w 0x4c34083d50b1e 0xfcc058833307ea 0x222433c840d0822 0xc5447a88b31202) (w 0x10425d87d10fb2 0x16d2009c7d308ae 0x198c35f86eb0a3e 0x23d4444806f8c3a)) (q (w 0xe1c519850a8667 0xc2c2068521061a 0x1f6c19983f107e6 0x1f742b887d10fb2) (w 0x27c44af88f51202 0xbb416181aa90f7 0xb0e3cc87d90482 0x82414f85930a61))) (q (q (w 0xb243e782ed04a2 0x18ac2d585e1056e 0x162c28a85230b8e 0x18ec34e84770586) (w 0x1f6430e865d0cc6 0x17242b884570fa2 0x1484186850a913f 0xfc41f9830b081a)) (q (w 0x163c26b889f128b 0x155c2b187df10f6 0x1f743ed85c90aca 0x24042f385fd0cae) (w 0x27c44af88f51112 0x223243dc3970a86 0x14842b68a190d56 0xf52355c2ff0602)))) (q (q (q (w 0x227e20684110162 0x2443ef852f070e 0x1f6c3f181bf0d56 0x1aae1cb85430fba) (w 0x19fc35585ad14c1 0x198c3d486bf0d66 0x21ec3f284670c3a 0xe741cc83a3097a)) (q (w 0x1f4c02087d10fb2 0x222448080130ae2 0x1aae4f8895f11ea 0xcac18583dd079d) (w 0x1f443ec87db0666 0x1f8c2b185c90ae2 0x254e06c870a90f7 0x1b0c29783510be6))) (q (q (w 0xc34285851f099e 0x10342e38521003a 0xfcc1fb830b081e 0x1f6c43d83f105f2) (w 0x15c422b87990fa2 0x23d444489010fba 0x158c2a189f112be 0x226217cc5570fbe)) (q (w 0xc3c2068411079a 0x11dc34e869f0cba 0x163c26b89450a3f 0x1f443ec87db05f2) (w 0x24043ee87d50f32 0x155c2e4867911ea 0x236426281830ac6 0x14542da42f99166))))))) (q (q (q (q (q (q (w 0x6fc30f850b0dce 0x298a34fc4cf0fba 0x5c2362c3cd0d8a 0x21ee0b2877d0252) (w 0x1a7c362840f01ae 0x14bc18680690086 0xfd41c88a750cb2 0xbe417b82fb06d2)) (q (w 0x155c3ef81830eba 0x1f543cc87d10b92 0x23d444489010ae2 0x150c33c89f112be) (w 0x22cc46c84c502e6 0xf5444c868485f3 0xf5620684110162 0x13643ef8a450a5d))) (q (q (w 0x23d444483c11392 0x1f8c3ea89f112be 0x14844464659861a 0xd4429740918122) (w 0x254c2fa80910fbe 0x1acc0df8659081e 0xc3c18b86630cca 0x1f643f183d5061a)) (q (w 0x24043ee87990fa2 0x19e44f8895f11ea 0x174a048c5431166 0x119c04885ad05ce) (w 0x131417c87e508d6 0x1f4c22b80410d56 0x23644f889090026 0x198a048c5431166)))) (q (q (q (w 0xf5217cc1ab073a 0xbb2342c39d061e 0x145412085c70b9a 0xe5c25e85850b12) (w 0x23d444485e70cae 0x23d44448a608b9b 0x5cc034887a8d57 0x254c2fa46c581ae)) (q (w 0xd1c4db87df06a2 0x196420786c50722 0x173426286ab0b96 0x6fc44f875d062e) (w 0x1afc359867f08de 0x198c33287a90666 0x15c422b87d90c3a 0x1f543f188d90fba))) (q (q (w 0x240445986790d0a 0xcce3e8879911ea 0x1b1434f8659081d 0x1d742628391061a) (w 0xdc41b6836907ea 0x1f54199846b08da 0x222448087dd08ae 0x22cc46c867911ea)) (q (w 0x187435f86aa8667 0x1044362839286a3 0xd441ce830f098a 0x11bc23585ad0eba) (w 0xccc2c786270fca 0x1f5425d87d10fb2 0x15c43e984570082 0x23d444489010026))))) (q (q (q (q (w 0x24445988d90cf2 0x14440ec862a8667 0x14542c382d1059e 0x10342e385e3061a) (w 0xfcc1fb875d0fca 0x244199846908ce 0x115c47a89011112 0x4e00987dd0fa6)) (q (w 0x246098835d08a5 0x1a04326832b05f9 0x1f64206889f0782 0x812199c7e30fa2) (w 0x133c29e821505b6 0x114c1e0835d0b2a 0x5f43be812908a2 0x16142c38397098a))) (q (q (w 0x15f410785d28b9b 0x147433181ab0a9e 0x23d444485ad0b8e 0x273c2fc89f11212) (w 0x15e42e585c68c57 0xccc186888c8cb3 0x1f443ec862b0fc6 0x1f7447a89010f32)) (q (w 0x1aae175857c8667 0x17e419987df0a8a 0x145428b87e1139e 0x222423584670cb2) (w 0x13144e785f911ea 0x1f841d088b311b2 0x19661b886aa8667 0x1f443ec81830a3e)))) (q (q (q (w 0x23d448083a10f32 0x13144e785f90cf2 0x147e1d088b311b2 0xc3451c83410a15) (w 0x147c3f183d509b2 0x23d448087990fa2 0x1f841d088b30cf2 0x1043e980130666)) (q (w 0x197434e847690f7 0xda434f852e88ef 0x1f640c1847706e2 0x1a141ea830d0fa2) (w 0x1f7443d87df0a3e 0x222448087990fa2 0x19e44f8895f11ea 0xe8445988d9098a))) (q (q (w 0x1f4c00983330fc2 0x16441ea43338082 0xc544498a01081a 0x1e643e8833309e6) (w 0x24041d087d30082 0x22cc33c88f51112 0x142a199c0130fc2 0x114a1eac595099e)) (q (w 0x1bc40e9877d1482 0xe441a385110f9a 0x171c18686c50a2a 0x1d74206840f0d76) (w 0xccc23483f307ee 0x222433c88d9098a 0xe8447a88b31202 0x1f543e980130fc2)))))) (q (q (q (q (q (w 0xf42009c4570082 0xcce2cb8595016e 0xf461f18a5b0c99 0x147e2ac83570a75) (w 0x2484192897d0a21 0x1134228835d025a 0x16442ac893c8b23 0x24822c8c7db0b9a)) (q (w 0x113422983e50262 0x164426b850b064a 0x1454197838f068e 0xd442e3832b073a) (w 0x1f443ec858f0b5a 0x19e447a88890dca 0x13cc2b888b311b2 0x173607784188b23))) (q (q (w 0x4b44908431064a 0x114417f830506b2 0xf8c1e889bf089a 0x115c25d85910fc6) (w 0x11ac02087d50026 0xf46237875d08ce 0xb142e9821105d9 0x1e643ec84bd0356)) (q (w 0xe3c02283548b23 0x13d4268864d8726 0x19b433f85910666 0x146c32e86630f52) (w 0x1f443ec85ad0b8e 0x222437285e70cae 0x19e44f8890911ea 0x1646233846b1166)))) (q (q (q (w 0x223c342c3790141 0x1064011873b0322 0x5ac0b4806901ae 0x1d743ed8397097a) (w 0x173439d469d88de 0x1c6c34e838f061a 0x4b43be89210de6 0xd1c083812900b6)) (q (w 0x115c1f1844d08a2 0xd4234ec46f0eba 0x1f641ce83a10b22 0x16b4233846b0fa2) (w 0xf442c887dc86a3 0x19e434e87e30812 0x4c2f388a91166 0x1f821e8c0410faa))) (q (q (w 0x1f8c1a883d10c56 0x1f6423584670d3a 0x1043ea87990fa2 0x179c45480130812) (w 0xba1a8c8b30cf2 0x3dc0448321006a 0x5ac0e0877d1482 0xe1c1c4871b0a06)) (q (w 0x41c0c184c50746 0xd1c1a5845308ee 0x13442ca852f0b5e 0xc2c1958a4d0fba) (w 0x135c4df83c107ae 0x150c2ab85630fbe 0x1f443ec87db0c4e 0x22a400984570976))))) (q (q (q (q (w 0x222437289790bce 0x23644f8895f11ea 0x1f541a887e51166 0x11da017c58f0082) (w 0x171c28e81830cb2 0x23d444487d10fb2 0x236426289cf0bf2 0x19a400c40359166)) (q (w 0xda412681ab0a2e 0x15f428e818308ee 0xd438685430af2 0x115c3cc87d10fb2) (w 0x13144e785f90cf2 0x6645988d90742 0xfc451385430d55 0x1f841d084c50032))) (q (q (w 0x102422b858f005e 0x17e445988d90026 0x1041a887e5139e 0x158c161858c8033) (w 0x16d428a88cb137e 0x1f6423b86630dd6 0x1f943ea84570fa2 0x8c0c880a0805f)) (q (w 0xbfc1bc84190862 0x5a44df806901ae 0x24843be88cb02d6 0x171c09681290a2a) (w 0xfc423483f70eba 0x12f43f0871b005e 0xe741d083990746 0x16c08384bb072e)))) (q (q (q (w 0x1f9422b8451089a 0xbe3ea87e307c6 0x106415380ef0e75 0x16c017838f061a) (w 0xf8c2268451068e 0x19e41a880190fc6 0x22cc32b88a91112 0x4c22b85e711ea)) (q (w 0x132a009c0410faa 0xda4297401981f6 0x5f4385402f86e2 0x1302009c0131366) (w 0xa44288403591ae 0x10618f8521135a 0x792153c5ad07c1 0xd1c1c842c38072))) (q (q (w 0x114c02c85408697 0xce4286435186ba 0xaec52e43d18a26 0x164614385c287c3) (w 0x13644db83750ced 0xab615685e28c4f 0xcf4315c3411195 0x19a606680ca8cb3)) (q (w 0x1a7622980c707d9 0xc1423e83570952 0x1aae213873a8d3f 0x1f5c3ed89d30e75) (w 0x1aac3eb46bb8026 0x1a7c35d46c58026 0x1c6235dc0130fae 0x1c2e00987d7122e)))))))) (q (q (q (q (q (q (q (w 0x1c2a386c9950999 0x4c3eb89171332 0x1f942d688df0eba 0x1c2e3e987d50792) (w 0x166421f82990ba9 0x27c437286911212 0xf24385845711ea 0x16b43e986bb0faa)) (q (w 0x1f722ccc7e50fc6 0xc3418a851507aa 0x11d41e2840d0b8e 0x1f4c3ed83050e1a) (w 0x222437289010b5a 0x4c3eb843311ea 0xf543628a0a87ab 0x4c3eb87df0fc6))) (q (q (w 0x11d615e85d287ab 0x16b41ea87e10a8a 0x1f7c4f889090fc6 0x115c24089c087ab) (w 0x16b400987d707aa 0xf564f889090fc6 0xf543ea83c91129 0x16643ef89f10d22)) (q (w 0x1f3c3f287e30fa6 0x1f5c355806c87ab 0x41c47e406d8026 0xf522ccc4510b4e) (w 0x16cc2a643d580da 0x1aee2eb85d50d57 0x2232385c2bd1109 0xd1c5354719866e)))) (q (q (q (w 0xd7c00483ea8e37 0x1f3e1e0840c8f33 0x15ba1eac9f907a9 0x1f662a0853b03fa) (w 0xf523eec41b0e19 0xf5600987d71442 0x1f7e17f85210ad9 0x289a3f0c4d30b29)) (q (w 0x282c3f2c37d060a 0x1f4a43dc999099a 0x1d743ea865b083e 0x115c47b849508fe) (w 0x1f5c1ea87db10f6 0xfb232dc7e30026 0x113422980c71442 0x1f5c1ea8a2706ee))) (q (q (w 0x247a1eac3050026 0xc143e9842d0792 0x1d7600987d71416 0x1d723edc563144d) (w 0x282c1ea87d51442 0x196c3f180130fae 0x31c1b0845287ab 0x1d764df83ed0012)) (q (w 0x15fa1eac6c507a9 0xf52362c3a5049e 0x4c3eb865b0992 0x2364262401380da) (w 0xf561d0889c80db 0x132624484850615 0x14ec2a083811339 0x186431681f88cb7))))) (q (q (q (q (w 0x1f5644d84c28c5b 0x255a016c02d03a9 0x114422983c1068e 0x1434016850a8faf) (w 0x21ee22b89b2805b 0x225628583371445 0x22cc46c817d0981 0x226e2ac85849133)) (q (w 0xc2a34ec69d0899 0x4b422848d78aba 0x245e15e82ec91bf 0x178a48fc35713b5) (w 0x1652490c55f0596 0x178a49ec8f50dca 0x254e2af894585a2 0x232a4abc21504bd))) (q (q (w 0x159c2f1497d932a 0x265e1e48a1e8acf 0x265a44dc9951135 0xfa42d4470f8e1e) (w 0x26d619e87de933b 0x11324e0c2230bc1 0x290a4e4c38106ee 0x15942ef49db88ae)) (q (w 0x25b64b685a293ef 0x27e626a861f0be1 0x812500c5590615 0x185c31d4a0b8436) (w 0x13242294a2184a2 0xc2c2ae8a269457 0x19643e184289467 0x16b42ea4a398aae)))) (q (q (q (w 0x290e180849c9483 0x25fa522c24d0bed 0x3142284a5186ea 0x19643e1830a94a7) (w 0xc142144a598aae 0xd042144a5b85fe 0x149e1bb852694bb 0x261a531c27f04f1)) (q (w 0x198c37545278a4e 0x29ce13185a494d7 0x29de2bc84a10989 0xfba46fc3e911bd) (w 0xd044524a7987f2 0x1bbc2e34a7b8a16 0x1a9e35384c494fb 0x28423edc3050fb5))) (q (q (w 0x28462f085dd06fa 0x103a250c4a10afd 0x4940b84a7f8792 0x2a0e1e4840c9503) (w 0x28ca325c64b0545 0x190c3324a3391ee 0x16e42ef4a8584ce 0x2a2633c86cc950f)) (q (w 0x17a2545c5fd0545 0xe842bf4a8d84ca 0xd040f08528951f 0x2a4e089843e9523) (w 0x1e7a54ac4d91149 0x13642a04a97824a 0x2a6e16387fc9533 0x153254ec34d0881)))))) (q (q (q (q (q (w 0x49c54b4a9f8a3a 0x2a86059863c952f 0x2a8e08a81190be9 0x245a552c2430be1) (w 0x17ca464c2bd1192 0xc2a553c1170236 0x2452554c493091e 0x90c0d549158766)) (q (w 0x34005879e9557 0x2a6c3af4aad8fe6 0x2abe1d1871c9537 0x168a556c0071559) (w 0xef2558c40107f2 0x13645584ab384b2 0x2ade05b863c956b 0x30a55cc1c90a19))) (q (q (w 0xd3429a40c387f2 0x1304474843c9577 0x14f41bb835e91d3 0x10ac180842e957b) (w 0x10be53585b48857 0x572535c7f31559 0x28c2556c1590172 0xc2a518c9b709b2)) (q (w 0x2ad444a8abf8682 0x28bc4e54ac189b2 0x43c259816a945f 0x2b1616087569587) (w 0x8ca563c90508a1 0x9544964ac98382 0x18e41184acb8366 0x25dc0f888ac959b)))) (q (q (q (w 0x2b3e1b983bc915b 0x2b4618583ff08a1 0x9e2569c0c1034d 0x2b562d485a30506) (w 0x106256bc54b0ba5 0x2b661f289839306 0x16a256dc3e30b51 0x2b761f185a30506)) (q (w 0x16a2105c20b1281 0x2b761f18add04f2 0x752568c98515a1 0x2b7e285851303ba) (w 0x2b8615d817f05d9 0x1fba571c9ad15a1 0x1b8e3718ae585be 0x282e2a08a0b0a75))) (q (q (w 0x1b8a319c6330a65 0x70c4a046e38956 0x2ba631c822e95cf 0xbd617a84e31281) (w 0x2bae01380290a25 0x2b4620c831f15a1 0x245a576c9330615 0x122c2294aef848a)) (q (w 0xe5c2be4af18252 0xc2c1ee8ac695e7 0x14f41bb854095eb 0x244e1d2891295ef) (w 0x2be603a80830e2d 0x29da57dc3a50afd 0x20c4984a778742 0x2bfe1d2872495fb))))) (q (q (q (q (w 0x203c3c9810d0ee5 0x156e2ad853c9603 0xd7c001832715bd 0x5cc05488c09607) (w 0x2c1e1d08390960b 0x18ba4b2c9650bcd 0x1c3584b098be6 0x1e8a585c85f0016)) (q (w 0x34404800b000e 0x2c3e18a878e961b 0x2c4622383fb07dd 0x1e34003800b0d41) (w 0xc9a589c78d001a 0x13642894b1587a2 0x2c6626c850c962f 0x17021fdc3fb07d5))) (q (q (w 0x27042ee496b92d6 0x111e26f84471383 0x1dda2dfc96b0b7d 0x162a4b5c45d08be) (w 0x117c3b04b1b932a 0x1ad40df4b1d900a 0xd341c74b1f8bee 0x2c8e1a683909643)) (q (w 0x262a592c3e71305 0x11bc4214b2786ee 0x1fd24b5c96b0ece 0xd244e64b2989a2) (w 0xe042b54349869e 0x1c162d587048ad7 0x178249ac96b1269 0x1e422b5c5df0ad6)))) (q (q (q (w 0xe440f3834d0a7e 0x2cae3be80750462 0xec61d883b70615 0xdec47b89050939) (w 0x156a1dbc40514ce 0x4c4229440583f6 0x2cbe28b857a965b 0x9745894b31848e)) (q (w 0x26543ef4b3384b6 0x292c4a847df8602 0xedc2f14a4b8aae 0xd2c59543b78bbe) (w 0x1ab43518639121e 0x1df457c81850986 0x1b8c1cb824104aa 0xee438b83b50f12))) (q (q (w 0x15942f1845714da 0x1d5c0c087d484ab 0x115c12a87870916 0x1b8c1cb85650bc6) (w 0xee438b83b50f12 0x60410e8a6c8303 0x266c4ca41818aca 0x1e342b2818111ee)) (q (w 0x1b8c44e878884ab 0x5fc1cb82550697 0xedc16887570e2e 0x9563c685650302) (w 0x60c1dac45f1365 0x4fe02d813e921f 0x16ac2c385150d4d 0x243c3c384830bba))))))) (q (q (q (q (w 0x1b8c3c4830b0306 0x1d5c12a83bb0766 0x6041db82d1043a 0x6062b2878d072e) (w 0x2a7212ac5570bbd 0xc2a241c9f10d22 0x4cc228490f8772 0x27462a289d09337)) (q (w 0x14c2595c2cf0bc1 0x11743c34b3583e2 0x1c661a08718966f 0xd6c35082750efd) (w 0x1e3450b855d136e 0x2ce626c85a9156a 0x72413c80091415 0xadc0ad4b3b8396))) (q (q (w 0x2cec2864b3d8eae 0x86c4fe8b130a46 0x13644db85411462 0x7ec294802c93fb) (w 0x2ce41af4b3b8366 0x2b443c34b398866 0x7241e883271672 0x13643c68b13040a)) (q (w 0xc1450b4b3980ba 0x2b44313835f0bc6 0x7ec0168339064e 0x30459c81b3042e) (w 0x3241388275018a 0x14e426c878d000a 0x8745894b3980ba 0x2cfe29185e30b12)))) (q (q (q (w 0x2d060d982dd0409 0x16e413c8b3f0a52 0xdcc33a8a1712da 0x1e34313835f060a) (w 0xc8c1928a230a72 0x136402e8b390d42 0xa7c0ad8ac48ceb 0x27c45068647020e)) (q (w 0x2d045898219042e 0x101c2db82790f2e 0x1ed41ee85a30b76 0x23ec33a83570616) (w 0x2ce435083250646 0x79c26c878d0f02 0x19d6157826300ba 0x2b16193800507d5))) (q (q (w 0x2ce619283e70d41 0x2cfe18583571589 0xc8c33b83e90d41 0x269c59c8b3f05fe) (w 0x14e402e86750b52 0x1a8233ac4d90f1a 0x1e663cc83e906ba 0x21e41ca88e10465)) (w 0x252402880a315f2 0x879868e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677712430),(12,1040449725516931207),(22,8560329705972183711912),(23,1630361895557636173),(26,1715924790651093024),(32,8892371093253520957623),(54,1932097572764778528),(55,62476231102966081477213610770302566466),(72,1058466873409249419),(97,119861130453143),(159,7490215850328657715346),(162,8966171583096624423116),(192,9335137983717805637662),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,222108060057634),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194621209362531),(226,161631296610310),(227,161635054706694),(234,819750800968704134),(235,1035923583082487942),(245,32342455320769489149247494),(249,3416435),(251,1044962121573015718),(252,10994736874783114616842),(258,837765199746654346),(261,247607957383796146830655438854),(298,1139544862318485692),(307,168229171781650),(308,168232929878034),(316,837769598330101906),(317,1089973376620331187),(318,1089973376486105234),(339,14020088509202183315548),(341,851278747542053002),(342,9335115471767922434203),(346,11584965138294637936671),(353,8560081976655523029137),(378,3652653503671001235462),(380,247617327407619547476204552226),(382,14794739153262386675778),(398,1139544311555612853),(409,916177787583101432530488442964),(420,247615514129579596624601300998),(421,1008893183318556702),(424,1058470172011749515),(426,12175328519691929477130),(472,1026944424327389329),(474,436900847008612381),(475,9335115476167445512380),(487,9335137999114123043026),(488,127008761258150),(489,34458149440711615975153682),(490,62128917299232),(496,3579091739246120534045),(506,1504253958830006342),(509,995415378779332754),(514,1085496717980590253),(533,15034138776),(535,7626493054560994085902751858491458),(547,9335038905625917890715),(570,1711436585663037499),(571,2515266406971510306941989988876316),(577,481936843349909530),(591,1135030266232520860),(592,1589832797848731696),(596,1058469622188753101),(612,1026942225773822109),(613,1040449725516660871),(617,194620672491619),(618,194621209395299),(619,16242262243),(621,15705358563),(622,16242229475),(623,16443400371),(652,12766097210211606159386),(655,1085496717980950733),(659,623994626214575619725585899720),(660,131957033337000),(678,309519165997589796214706552866),(680,14610325769466728251436),(681,2515288693821595292415957181939756),(682,13429788193594314162220),(685,1085496717980573866),(688,119861130453138),(691,1139531665762648237),(692,1135039063399415980),(693,9335151511563211866284),(694,9298244509318241714380),(695,1135039063399170220),(712,138554908508349),(716,777500098112323837167787278395),(730,13873626950668336824404),(735,1103514965451964596),(736,134706416484532),(737,138554908508340),(742,968389381894381703),(755,3539038),(756,14351864145614343323654),(757,3121521),(758,14499438098204019736582),(759,14647012050793696149510),(760,213311967035426),(761,14942159955973048975366),(762,15089733908562725388294),(763,224856839127074),(764,3481969),(765,3514655),(766,3547451),(767,1657386792527462417),(768,3186967),(772,3383583),(774,2810143),(775,28412487194336262801801230),(776,963869287847886934),(777,2351198),(778,3318049),(779,216060746104866),(780,218259769360418),(781,220458792615970),(782,14499591248083033849922),(783,3187043),(784,16309330098),(785,3186983),(787,8966180598543021744346),(789,1139543212648169673),(790,32040223775792190040850442),(792,2213825487468602064910),(793,1364650067902414890),(794,3481903),(796,3547439),(798,513465336524537874),(801,3350835),(802,3383611),(803,3416379),(805,1562782060006162458),(806,827043686533885362014318592070),(807,80273610948675),(809,2213825487468333629454),(811,3547457),(812,139104396075209),(813,9298240006267967611082),(814,14647165200672710262850),(815,3285347),(816,3285353),(817,14942313105852063088706),(818,15052993570294320398402),(819,1139544311555875029),(820,63475173277808086433841299),(821,3318091),(823,3318099),(825,279804675123381625398302744610),(826,601709892007907275256041291806),(827,1062978719844090060),(828,3514703),(831,3187027),(833,80273610948709),(834,62871706699349633019265160),(835,3514715),(836,104575551798932479471476767),(837,56631157776466),(838,1612350795918622790),(839,309519165923775802721425834044),(840,3416411),(841,1630433372470599754),(843,986403780672577675),(846,8929215044004330766538),(847,8929282601297611768013),(848,711649014735487006),(850,1715933586945458268),(851,4280113052794485342240),(852,2312442308819152052944432278290450),(853,309520375071023904626297028642),(855,1035908187906162790),(856,1089951383434608754),(859,1855551773738893372),(860,423371354281492506),(861,7707625168553300273467448931876898),(864,1080944184179867760),(866,202317723664401),(867,423355959239458838),(868,1062978719844090057),(869,3481963),(873,2271899778577775247328590166507564),(875,702641815480746012),(877,1666400589322010674),(878,3022942),(879,1139544861982810325),(880,1139539913039519898),(881,1835103),(882,3449203),(886,1053922586415644778),(888,193520556703775),(889,53328394534929),(890,626471413208890032881827225804),(891,100949254004975754705297488),(892,623993417178057513059625566343),(893,2842718),(895,1085494518957547718),(896,67707778953249512037597367),(898,133602609111123),(899,1139544312227045589),(900,3121246),(901,563001634427633696),(902,8892357587952868163744),(903,517970588305416279),(904,12322888963682014994439),(908,133606435250377),(909,12766097270135124099163),(941,28413114460223453268590623),(942,73148646153823890047664332),(957,69822329082286605218234503),(972,40380067268126095450029945103601156126),(973,25234841716),(975,100065357152390),(977,837749804301860922),(978,76473450457222095885148360),(980,14315123807345938333762),(982,981864992377716826),(984,1008886590141939808),(986,133605831188693),(987,7822338331537795268742),(989,8412526043962317013138),(991,563013731404709948),(993,16980476117),(995,12765628835850292445210),(997,1135006073687965820),(999,1540347077346385990),(1002,436900847076114464),(1003,7505387898412236316570225952514146),(1004,76171182131347189529133243),(1005,1139543762806735053),(1006,8892357587952868188320),(1007,76171219020334487710736585),(1008,111838699131638170830815314),(1010,1139543761397358797),(1083,13429788191944845393964),(1084,175868523033835377297657032642984449931962504498765862),(1085,121502545199136),(1086,196819561537571),(1087,125358554357963),(1088,2629919),(1089,1035951067181686880),(1090,51681073430560),(1091,10551947470165694996502),(1092,3449209),(1093,8264979067335235330075),(1094,1094503917638443206),(1095,125358755643545),(1096,3383599),(1097,206715971575911),(1098,127558852821206),(1099,3383390),(1100,53332622934047),(1101,72846451646456524242059469),(1102,53332622835744),(1103,846853145309238580850876645446),(1104,3481959),(1105,1914086473058533414),(1106,8855477612254001168582),(1107,3023183),(1108,3547423),(1109,481936843349909586),(1110,309519165923712734181814820878),(1111,37480722275698114281439266),(1112,8855419025868775497821),(1113,3506270),(1114,2482463),(1115,1080949679992578107),(1116,2028466291749516060051783729364998),(1117,86441664500191847218667534),(1118,11142315338119512449038),(1119,747772004608634805139475251214),(1120,123154966257695),(1121,1855536379099480096),(1122,1094477525801844870),(1123,11179150264627227738126),(1124,4611951757196500664346),(1125,1139543212648366288),(1126,1139543212648120490),(1127,8412728728488691105946),(1128,2028478672963555933725056765018140),(1129,1044962122311065775),(1130,28411970586423007132172302),(1131,9335119983616638746824),(1132,3514721),(1133,3579091739246187642912),(1134,3481935),(1135,1094495670428213395),(1136,2744623),(1137,119861130018911),(1138,423388948615282714),(1139,3383643),(1140,29319919527921813883011104),(1141,2580767),(1142,707150362641645626),(1143,3121499),(1144,1134987379708313724),(1145,30226244885683271100629026),(1146,3440734),(1147,1139536065151606984),(1148,139103590367388),(1149,14362591327),(1150,1414228693312036890),(1151,16980418780),(1152,3449175),(1153,279807093712971690645738094662),(1154,1139536064883155144),(1155,139104463192284),(1156,3416445),(1157,16980418748),(1158,1094504467595583658),(1159,8892357580805304320145),(1160,436893149286678560),(1161,4169279430226541232145),(1162,1139543210634641553),(1163,1441220604195110944),(1164,138548934582331),(1165,563001633689305117),(1166,1035930179346415677),(1167,1139539913509396685),(1168,1139539913106481325),(1169,8929278060856559296542),(1170,8634085096041432768608),(1171,66196252509633430609363084),(1172,16309330130),(1173,132505111175335),(1174,8892393619499202773160),(1175,8486340030308973068315),(1176,423355959239426062),(1177,16174882992),(1178,1135030266030686301),(1179,94905289007684416478355482),(1180,11142315338119445266446),(1181,34156139369233948128624654),(1182,522480785271013458),(1183,2028448957264014187361744988487686),(1184,30225580658760535538483206),(1185,1134993975368638494),(1186,1139540462862180509),(1187,129207784136843),(1188,129207784038539),(1189,1139543212648317098),(1190,1666466560019808306),(1191,123709354016928),(1192,1139544862318485724),(1193,1139539913106366621),(1194,16443654324),(1195,797232803033186448),(1196,32644945066126123295129626),(1197,139104060407989),(1198,13355929156954310008879),(1199,3416427),(1200,1103514963975757970),(1201,139102986403949),(1202,423371354281492522),(1203,1085497268072218825),(1204,132506722107441),(1205,1135026963334570077),(1206,9003105606939157643476),(1207,131953073455153),(1208,131951059410991),(1209,14020088508102268911676),(1210,1094495120404332698),(1211,13577366650333239574576),(1212,3449191),(1213,1026944424931451080),(1214,76473450479742294387597524),(1215,125359158296776),(1216,15302631633),(1217,1035946125889290374),(1218,120410617782426),(1219,8892393619499203035336),(1220,134705476894920),(1221,125359426822348),(1222,1013430876397363357),(1223,1026942225236984008),(1224,1914089222441615402),(1225,34156139261147557071765518),(1226,1085492869623087313),(1227,12618090917005638721623),(1228,123709823721632),(1229,990912328639144093),(1230,1094498968963268755),(1231,123709823778849),(1232,8043744272225300602907),(1233,259998541779512093326545616930),(1234,10551960966121102983185),(1235,133605831123122),(1236,1094498968963555482),(1237,1085489020191482032),(1238,118211594494102),(1239,1932097572764876880),(1240,6973675491067398676618),(1241,53332622934048),(1242,1135039612953878729),(1243,1094504467595583690),(1244,247615514018863101733507317766),(1245,127007620407462),(1246,1099011915513651410),(1247,1053963273782313164),(1248,139104597278893),(1249,7505387856700126030729720984199195),(1250,25234940008),(1251,25234940137),(1252,130306826453197),(1253,13356005721448725102666),(1254,2028466291749516060052333485178886),(1255,3473502),(1256,4612194984016132948048),(1257,125359426732185),(1258,104576031423286146070994973),(1259,86441664356061815668711446),(1260,1562802403320496160),(1261,120410079993883),(1262,1099011914909311159),(1263,1657386792527863856),(1264,12987016787982040137760),(1265,133604756594739),(1266,2629726),(1267,1085494518957400233),(1268,1585320401457192992),(1269,1035925232752582790),(1270,68725987041312),(1271,3468397745861227175958),(1272,3407966),(1273,563003286043754525),(1274,4612194984015461744688),(1275,1139544862318100653),(1276,4206335085348504567842),(1277,563013732344250460),(1278,343045005923616184809683548443502210760734),(1279,1414199006430904346),(1280,8892398125847609508040),(1281,990912328303329419),(1282,11584825526706189361181),(1283,3514711),(1284,1414162721943052317),(1285,8670987639222433071242),(1286,423370803921633306),(1287,62128917299292),(1288,9335151511563212128465),(1289,67962582286409492337299852447543574538),(1290,63779258556510),(1291,9298253513218558951634),(1292,76171292811814382176207058),(1293,1842040973782655010),(1294,8560329705974331408583),(1295,1540287703718486098),(1296,33853612518726032263757840),(1297,1044962122311319752),(1298,37782916783065480691146781),(1299,1139543762471190740),(1300,1044962120432017577),(1301,8412701696994047139994),(1302,104576695564620694282297373),(1303,896342341883292443312474710090),(1304,76171292834334579537576138),(1305,76473487373228242582012104),(1306,1013430876397346961),(1307,123708816728209),(1308,1139543212648300758),(1309,97313087782944),(1310,2271899778577775247328590166507581),(1311,423355959239458833),(1312,1711436585595797564),(1313,8265136760399987286172),(1314,1842034376712790050),(1315,1612345848116297815),(1316,104576695506072249255059485),(1317,1139543212648267957),(1318,1085494518957662409),(1319,968389378673074311),(1320,125359158288584),(1321,990912328639078547),(1322,1062978719844114637),(1323,7383693401798483610300883088785451),(1324,1139543212648333516),(1325,15034138829),(1326,128108138774740),(1327,132506990485703),(1328,13873572903074627633224),(1329,851282596369686674),(1330,1139543762471190729),(1331,1139536064882999453),(1332,9335115476166841434269),(1333,100067639132328),(1334,132506990485680),(1335,309515236066230751995881824290),(1336,200667583316002),(1337,134156727894067),(1338,12619077200375760633863),(1339,4169450606599229653024),(1340,133055538421906),(1341,1080990919464599750),(1342,27649802344),(1343,12618090912057635037206),(1344,5903674262249538740366),(1345,12618090912057635037254),(1346,247613398103517356857292644370),(1347,1139544312226742453),(1348,2974031),(1349,1950091627960025114),(1350,963152109616575732607795412998),(1351,1657386792259428400),(1352,16108036273),(1353,104575551798932480008347677),(1354,73451099037217024275710150),(1355,819742553893200006),(1356,1094503917571096746),(1357,138550680191037),(1358,12765628835850359627802),(1359,309519165997612323009741733922),(1360,513465336524537883),(1361,123615100291544634567647238),(1362,1747451634289860642),(1363,122407096840658888262115334),(1364,1026944424931295389),(1365,1819509228327788578),(1366,8117414157133615882380),(1367,100065222598737),(1368,16309305557),(1369,72846045714490915384860847),(1370,133606435250389),(1371,513465338672078892),(1372,1044962122311000233),(1373,1630361895557619754),(1374,8670987648019666911370),(1375,128108407193804),(1376,8966176092744169734348),(1377,10551947455322220896270),(1378,8043744303020015943879),(1379,9335079442422691332250),(1380,1360178899908419598),(1381,8892393619499202764973),(1382,1950085030084952078),(1383,1008921229120831632),(1384,69823878784448976383066262),(1385,98416425255046),(1386,8966135548799832473746),(1387,14020088509751536091181),(1388,8486488680432355401862),(1389,1094498968963571890),(1390,73450582456316567458594962),(1391,8523413684433464967302),(1392,1441184319573041169),(1393,8412701704141543784598),(1394,15033688160),(1395,2089335797132989345485683150700554),(1396,1950085030084952102),(1397,127008760782983),(1398,1085492868750606512),(1399,11806479189566281744401),(1400,1139531115805270173),(1401,1657439569421631536),(1402,76473524235186243397812378),(1403,129207784546474),(1404,86871082655759),(1405,1657386792259026961),(1406,423364205643816982),(1407,1008885488952279121),(1408,8855274911783164182555),(1409,4685796233235646154122844997861550),(1410,67707520536664406315245599),(1411,12322934001328496132110),(1412,11031450212346624032774),(1413,8929034874177625145458),(1414,8412553066109837049914),(1415,1035914781552861214),(1416,1089992620019769490),(1417,810742502202261534),(1418,8523413693230698774662),(1419,1094503917571063974),(1420,1094503917638443174),(1421,8892375604000980631728),(1422,8264979100320718872634),(1423,4206317070949995085858),(1424,12322906978081263190086),(1425,12322906978081263190030),(1426,8966153565944704819334),(1427,1067478471113629899),(1428,1035927977571737699),(1429,1139544860908757149),(1430,990912328102027403),(1431,1657386792527913008),(1432,1657386792527913007),(1433,8892141388778314014750),(1434,13355929156955920621615),(1435,8043492053604476100638),(1436,601708682491827879064307318814),(1437,594282251772298576948570202283),(1438,544741375537705883225316114460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e41af8a530d41 0x2c4c0ec81c90efa 0x155c2af85d90f26 0x168c2d48a170506) (w 0xf4447d81c10f32 0xcd418f83230676 0x14f4186878d0602 0xc8e26c867515ee)) (q (w 0x3140608ad1064d 0x156c294433b800a 0xc9437c8a230366 0x16ec2db833b0d42) (w 0x14f41ae83dd0b46 0x2bdc191830b134e 0xcee26c878d0cea 0x17442e984651679))) (q (q (w 0x16ac20388970dfa 0xf6433385a30f2e 0xc028805b064e 0xcec3c3835f0962) (w 0x150c191830b0f6a 0x1e3433a853d15ee 0x16ec4fe432389b2 0x269c1ec86670b46)) (q (w 0x285a19dc4d9060a 0xcec185855d082a 0x26dc3c68003064e 0x285a33ac4d90646) (w 0xc9459c833b11ae 0xc8c4db84d90f1a 0x2b142ae8a168677 0xcec55a84d90616)))) (q (q (q (w 0xc8c4db878d0cea 0x16ec2db86f88ceb 0x1be618283dd0b46 0x28c38b83a51205) (w 0x14a450b81e10782 0xe0c1be855d0f26 0x8c37c830b0a3e 0x288c193851515d6)) (q (w 0xc343c6878511f6 0x15044db821b0a86 0x8e33a84d90646 0x8c4ba80590675) (w 0x136419185410cea 0x14841854023866e 0xbfc51843238ab2 0xcee2dc83230a52))) (q (q (w 0x2c4c13685a5134e 0x8040ff89b715be 0x7743c6800300ba 0x8c44684d90a26) (w 0x1a840e882048707 0x168c2d280c904de 0x19d42dd833a8ceb 0x1e3410d85391626)) (q (w 0x223426c851303ba 0x81219dc3830046 0x1dfc33ac1cf05ae 0x8c28983830372) (w 0x1dec35046f989b2 0x170a3ccc0c90ef7 0x1e6443cc5a5134e 0x2c4c2e481fd0706))))) (q (q (q (q (w 0x136428981dd0df2 0x2b7a3ccc023111a 0x144c3bd800504ea 0xcec36485288ef7) (w 0x7ec3bd85a907d2 0x1be458981fd0706 0x223426c851303ba 0x6042c446c98046)) (q (w 0x224436c8afa8303 0x28c38b8249045e 0xcfc1a286a115d6 0x6043c985290d92) (w 0x1dec2d487990f2e 0x8640fd81fd0efa 0xcec37c8b13042a 0x70428a81e70706))) (q (q (w 0x223426c851303ba 0x155c53d41818046 0x60429e80230f1a 0xb6413c41fb89b2) (w 0x24ea0fec1b9039e 0x28c38b8af90492 0x223428a877b1292 0x150c01185130382)) (q (w 0x1df426c81810a7a 0x864139877e8433 0xd142e185a503fa 0x7742948301067e) (w 0x1e4c011888d0a26 0x15bc112821f0372 0x60429e81fb15ee 0x16c0ad41fd89b2)))) (q (q (q (w 0x2c0c0e886a100a2 0x1e1c4718a250eae 0x168c3c083d907ba 0x9b4137827f0502) (w 0x2c4c3da89a70b76 0x7f4290855b0646 0x7743c681fb0f2e 0x2bdc011888d0a26)) (q (w 0x14f42a18541068e 0x269a0fdc4d90302 0x156c1918b1304e2 0x223428981dd0f1a) (w 0x13640c0853d0046 0xc0454a41fd83f6 0x9c4589855f142e 0x144c0ee878d0192))) (q (q (w 0x60429e8023111a 0x7ee0fe81fb09b2 0x866589855f0b85 0x8640dc85b90add) (w 0x7f40fd85a5134e 0x7740c0853d15ee 0x1364011888d0a26 0x60602d81408047)) (q (w 0x7ee53382d10bc9 0x7f626888a3139d 0x1e1210cc6d90af1 0xbfc4e9422581e2) (w 0xa061dd8af884e7 0x1e0219dc0230f29 0x1e2219fc2d705be 0xd164608717030a)))))) (q (q (q (q (q (w 0x178a1c1c5b91655 0x124c26643d98aba 0x16ee1d087f88ab7 0x2a3a033c05100cd) (w 0x233a2e1c8970db2 0x20c0b646c98902 0x1dee041816a8df3 0x26223bec5bd0615)) (q (w 0x26041db85e106fa 0x107c4bd4799867a 0x384073879e9123 0x30e20b80c29147) (w 0x228a20bc0c71621 0x16dc36f40e981d2 0x1a2625986888dbf 0x29fa3ddc00d0f75))) (q (q (w 0x12c44ea48a3895e 0x1bde25886f69183 0x269246bc4b31491 0x12c451648e38972) (w 0x22ee25988ba9207 0x22ca49dc4b1132d 0x12ac53b44ad895a 0xbd60d082f49313)) (q (w 0x285a191c4ef0645 0xbcc35449979252 0x1c3e258870e8d53 0x29d20fdc1bb03f5) (w 0x139c2a649a5896a 0x27562728a9e8a9b 0x2b9a355c4e70d55 0x13944d149fd8336)))) (q (q (q (w 0x19d633a82929347 0x1d6a25bc4b71425 0x12bc541475b8972 0x285e2558b069427) (w 0x2b2a4f0c4ab13c1 0x12ac5074a2d8376 0x22ae25888aa941f 0x2c32524c2bb1109)) (q (w 0x945274a539012 0x29d622b8450949f 0x287644684d91439 0x13fa53bc5170ff1) (w 0x23642604a7f89a2 0x2a3e1d187329507 0x135254fc3a30e29 0xdcc1af4acb8d6a))) (q (q (w 0x2b9e277867695a3 0x2c0e27684ef0b0d 0x14a2583c31510d5 0x2122586c50d07a2) (w 0x24145014b118742 0x1741024a0395ea 0x71257ac53d0a76 0xc4c4e64b2b8c4a)) (q (w 0x14f457b856e9673 0x2cfe16985e0967b 0x20ca58acb150a25 0x1cda5a0c8310b5a) (w 0xf242ca4225844a 0x15942df89f69687 0x2d16249898a93ef 0x1c005800d0351))))) (q (q (q (q (w 0x340d14b4789d6 0x21cc2d688709693 0x2d361b983609697 0x17d25a7c3e30b45) (w 0x114a5a8c10b0212 0x180c06e4b538266 0xd7434b4b558bda 0x25cc2f589768d2f)) (q (w 0x137c20b85e08bd7 0x106419b897e882f 0x2d5e30b8b2a92ef 0x290253ac3c114e9) (w 0x1c142ea47098e12 0x1a1c37e8705887e 0x140a5acc8b3112e 0x8c3c84b5b862a))) (q (q (w 0x27542e340238f2a 0x22cc33c839496bb 0x16402e897496bf 0x1cc30988ba96c3) (w 0x3400381a48c27 0x2d96086876696c7 0x22f25b3c16b1176 0x2562319c1f10c66)) (q (w 0x134441d495983e2 0x2dae1a6883496d3 0x1fda5b2c11d16c9 0x20125b6c7e703e2) (w 0x1ec25b7c6e31366 0x2dc6005800d000e 0x2dce089811d0ead 0x1f1a590c4b11641)))) (q (q (q (w 0x2c8c3fb4b758962 0x8c445a88ba9647 0x2de6005800e96ef 0x1aba5b8c84716e1) (w 0x2154005800d000e 0x2c2e0068b0a96f7 0x2b8a574cae90bcd 0xd045284b7d87c6)) (q (w 0x2dfe1f1845112ea 0xe52307c4b90c1d 0x1e225c0c3150106 0x91c1764b838106) (w 0x54c031849a970b 0x22f43fb4b8782ae 0x2840ef82609713 0x10042164261814a))) (q (q (w 0x2e3618a83929717 0x562325c64b0881 0x1c40b54b8f88ae 0x16b44fc4b91823a) (w 0x2e4e233866293f3 0x2e5623584670cc9 0x16ac5394b979366 0x2e4e2358b9294e7)) (q (w 0x174c58fc5ad163d 0x142c19a8a229733 0x8c400b81c69737 0xae42fb4017845e) (w 0x2e7e1238b9d85da 0x2e862bd85c50ba5 0x5a5d1c3d10615 0x224a5d2c5f10c46))))))) (q (q (q (q (q (q (w 0x188c4d9801707ee 0x179c33285f10c72 0xbb40f88b9f0572 0x1b60368654974f) (w 0x14c22a9c3710aa5 0x17dc5cb46558d96 0x2e5e44b86a313d2 0x15425d4c1190bd1)) (q (w 0xeec2c445518c32 0x2eae2a186198e42 0x14fa545ca8b0bcd 0x274a5d6c55906ae) (w 0x1c843b28baf946e 0x5f40bc8175104a 0xfaa5d8c7431052 0x1c125d9c5a9134e))) (q (q (w 0x1842382c9090d22 0x299a5dac2cf05a2 0x2ede2b285e314da 0x1c82339c3a70ce5) (w 0x29b44824bb991c6 0x2ef61be89d29777 0x2efe30486a30981 0x13325e0c42711ed)) (q (w 0xa0c2f04bc38f32 0x16ac4a84bc584fe 0x133421283b0978f 0x2f2e52582d29793) (w 0x2cd25e6c2470e15 0x147c5604bcf899e 0xe041854ac189b2 0x2ea25e8c5891266)))) (q (q (q (w 0x7c44b24ba9822a 0x2f4e04187d292cb 0x2f5603e80770be5 0x9e25ebc1e9045d) (w 0x1142214bd98192 0x2f762ab858897b7 0x91441787210776 0x13325efc241048e)) (q (w 0x1c641854be18776 0x13642db8ba297c7 0x28d61dd8a349747 0x25325e8c3ff17a1) (w 0x155c4a585df099e 0xa940f381f1105a 0x241a4a6c64703e6 0x2ef623f84cd177a))) (q (q (w 0x1c1622e811d0e09 0x192a5f2c2dd0fd5 0xb7c3c24be7869a 0x2fae26c8b1497d3) (w 0x2e5e3858243172d 0x2e5a5f6cb931555 0x1f4c3d38827102a 0x1e140be86e317ca)) (q (w 0xb7c41988251002 0x23f43824b978fd6 0x87c29f4705823a 0xecc48748fd842a) (w 0xa8c550829e921f 0x1fac16e87d297df 0x2fce0be8be897e3 0xae459783a7115d))))) (q (q (q (q (w 0x225c44286d91186 0x8cc0e0829297eb 0x136418e4bf781ae 0x2fee1dc896697f3) (w 0x20aa5feca39172d 0x20043d3882717ea 0x14ac2e488250dc6 0x2ff44178247172e)) (q (w 0xe840364bf597e2 0x17842ae8ba280db 0xaec3b28a670bc6 0xf4403682ed056e) (w 0x200441486110396 0x1fac5fc84d9048e 0x18dc22b8a8280db 0x79c10b822f0bc6))) (q (q (w 0x157c586890d0382 0x91c26c806d0366 0xfcc260406d905e 0x199426985af127a) (w 0x2e7c1d383a90d6a 0x225c32886a31186 0x2fd4279806d1062 0x20542958bfd105e)) (q (w 0x1b8c40087a7104e 0x1b65f88b97104a 0x1a8c2f184570981 0x16040534637912e) (w 0x9740c8803903ca 0x70431b80750e42 0x8bc3b282b700d2 0x7c45248885117a)))) (q (q (q (w 0x18de40085e70c72 0x2a0e12182e517dd 0x7c441386110c6e 0x163c40085e70bfa) (w 0x22f403a87208c6f 0x1594496824104b6 0x179c31c88290366 0xc7431b4b9f9002)) (q (w 0x29c42aa46378fd6 0x2e8e44282b914e3 0x13f41f883110cb9 0x14541d9830b0da2) (w 0x162453687210aaa 0x90412282430b0e 0x14d42a1836b1746 0x18dc41884d1166a))) (q (q (w 0x20542b88743173e 0x17243d38829104e 0x27c44af882b03e2 0x200437188f512f2) (w 0xea45d34637904a 0x91c32ec8c3074e 0x19443778637105e 0x209c40a84db112e)) (q (w 0x200441286e30f4e 0xdac2aa4637905a 0x2fba368cb350a6a 0x7c417686510c8a) (w 0x2e7e15c8ba49187 0x179c4428ba38c72 0x7c437187a7104e 0x18f25d3c4f31002)))))) (q (q (q (q (q (w 0x44614f82a30222 0x44432486cb0da1 0x17dc26787650daa 0x1e9c413831d059e) (w 0x20040f885c90fd6 0xcc0f241118b1e 0x162c28889bb064e 0x162a019c5230396)) (q (w 0x263a193c5210772 0x169c2ef85e10ac6 0x184413685b90222 0x15c43f588290066) (w 0x16dc1854111864e 0x299c2f185e10ac6 0x20a415b82bb0eca 0x268422b8be68773))) (q (q (w 0x16dc36f85dd1046 0xedc1d982d10616 0xee408885650b12 0xc9c40081f11052) (w 0x1d940868be88223 0x55a1dcc7eb1002 0x2ed4533819101a2 0xa8c30881070772)) (q (w 0x7c43f588290066 0xa2a019c3271002 0x253418582630b7a 0x55c0ae810700c6) (w 0x20a4533880101a2 0xee4151428b8322 0x16f640082b7176a 0x184533819102b1)))) (q (q (q (w 0xa8c01981070772 0xc9c40081f11052 0x57420385c08067 0x18442b2806103f6) (w 0x1d9453381910516 0x279c2de80330576 0x179c4f887430bfa 0xc9c088883109ae)) (q (w 0x90412282430e42 0x1b8c3f58829174e 0x18dc400882d03e2 0x7ee12388848067) (w 0x225c32886ef0cb9 0x20b4019882f048e 0x1e9c413881500da 0x2e5c41286e31002))) (q (q (w 0x1b542aa403397e2 0x2cd429a85f706d6 0xa2e5fd8a6880db 0x13444f8895f0a69) (w 0x1fac5f980328773 0x6c5d44033904a 0x20c11a816b1262 0x273c31a88b30bf6)) (q (w 0x8ac4fc84fe880f 0x174c2d68bef03e2 0x16242c585430a2a 0x25e441787210776) (w 0x90412382450486 0x1c2c47a86fd0bfa 0x209c41588970bce 0x200415e80330f4e))))) (q (q (q (q (w 0x2f54320826889ff 0x221c45d82a1015e 0x18242c782bd023a 0x26a45f145bd8c8a) (w 0x147c5e9816b020e 0x205430485bd1046 0x8a440087a71052 0x1fac16f878509b2)) (q (w 0x2ac450085888b7b 0x90439083bb064e 0x16f4328891715de 0x136401988011052) (w 0x16f45e6882e8b7b 0x18622dec4ff1002 0x152c4618241048a 0xaf401988270a86))) (q (q (w 0x2e6459a45df9002 0x191412186cb0dfa 0xaf415188c90c92 0xf74216461983e2) (w 0x132446784510326 0x47408688230eca 0x186408382df0f0a 0x7ec41787df0bbe)) (q (w 0x209c2c785bd105a 0xcc3f587a71052 0x13fc2798801057a 0x174a27fc83317e2) (w 0x1bf412082451756 0x2f3441788970e16 0xaf401984ff1682 0x13fe5f888011066)))) (q (q (q (w 0x1fac2dec2df11f5 0x22ea27fc4ff0bbf 0x15741df46198106 0x13344cc8baf0aae) (w 0x1d0c24a81930bc6 0xbb415b82bb0eca 0x2ebc5dc43bf9052 0x20a452487650e86)) (q (w 0x2fa430486188c6f 0x1fac5ef83bf0ca2 0x2f943e984ff0066 0x2f5455543bf9002) (w 0x17ec13288bb0c6e 0x209c40a88b3141a 0x182608e81f10f4e 0xc2a31bc08316ed))) (q (q (w 0x2ac430886458a4a 0x4442b284db063a 0xeec2c4858b122a 0x914121882f0e42) (w 0x20c431b8241048e 0xcc3f588290c12 0xefc416880103e2 0x2fa427f8be50fa6)) (q (w 0x9d44ce41118fd6 0x1d0c0c98bc2877f 0xbb415b82bb0eca 0x274c3a146099052) (w 0x9144178721122a 0x27943048241048e 0x1f4c088882308fe 0xcc400882917ca)))))))) (q (q (q (q (q (q (q (w 0xb94597403389fe 0x13fe1a6895c8223 0x2f22019c5df0065 0x2ec45f445df832e) (w 0x1dda019c7eb0066 0x1442304c7750b5a 0x181c0914637861a 0x22d411a41238bde)) (q (w 0x2b342f3460782da 0x56e027815a8c93 0x235232ec45d0ba9 0x1cba368c24500e2) (w 0x1efa390c3a30742 0x20c3bf47a788ba 0x1f4e0e086368f7f 0x15fa400c00b16c5))) (q (q (w 0x9743dd48238dba 0x24a442f482584b6 0x20ae42f8b0a9053 0x18c2416c0750e61) (w 0x162a417c24500ea 0x91c4ef48318a4a 0xe8425089e09067 0x221e59b87968943)) (q (w 0x1992461c5e90d9d 0x206a236c46d08d2 0x232617988171156 0x17a246ac8a91585) (w 0xe24220843d016a 0x1ae205ac08100f6 0xcb444f48fb84c6 0x25762fd84ac929b)))) (q (q (q (w 0x25740b5829b0c91 0x13a427285c68c93 0x198c15c81aa92bb 0x267608b893e931f) (w 0x17442ea836f1479 0x26ee1b384409343 0x116c4f887d50d22 0x2796030815893bf)) (q (w 0x27e606989330851 0x2de2500ca1b1729 0x1eea51ec007001a 0x27b43fe4a698506) (w 0x2b3608e87e69587 0x2792577c06302a9 0x2ab40c049e585a2 0x34c0aa4b0b870a))) (q (q (w 0x3440824b37890a 0x34416781569683 0x19260be864896c7 0x37a5bbc31514c1) (w 0xa6c20340df8c06 0x19242fd8aa502d6 0x101e041817d095a 0x2f5455380d90d8d)) (q (w 0x2c2c0ac460380fa 0x2a9e26785028c93 0x14ca585c39d097d 0x10c2f9496392c6) (w 0x2e5e4c0815496f3 0x22725ccc1f11575 0x60c5244ba7873a 0x1eac40b88f29493))))) (q (q (q (q (w 0x20744794bab906e 0x20f2479c7c110b2 0x5525dac86f08ba 0x17ca110c2d50442) (w 0x1a4c2c341218242 0x48608f81208d27 0x2d5249fc3c5127d 0x2d56208840d0162)) (q (w 0x2ce62078b390821 0x19945dcc51b0b69 0x180c2fa84590dd6 0x59406c89ed1366) (w 0x1bbc03e80771672 0x180e47a8901112e 0x26cc25f81631375 0x1a8c348860308b6))) (q (q (w 0xad2301c89713e2 0x117c46042b583e2 0x228c0b0843e8dd7 0xd4c22148c18792) (w 0x85440043538236 0x219259cc1e11377 0x4340b54bc39276 0x5dc46a86989793)) (q (w 0x2e4439646998dd6 0x2c32375c80d0f22 0x1eec5d941d583aa 0x23561e088aa8f77) (w 0x2e4640781f110d9 0x1cb439988ad0e5d 0x22ec3cb48ad8e3e 0x20c3c04bd39026)))) (q (q (q (w 0x79c2a1899297bf 0x1bae375883c9327 0x1cda5f2c17d0e6d 0x1d1439f8be78c32) (w 0x345a387ba97d3 0x2fc618a88668f77 0x2fce4078619107d 0x10ba51ec7291479)) (q (w 0x155c57a442f87ee 0x2f4e5e9884297eb 0x210a284c5090831 0x10c25fec813023a) (w 0x3ec0d44bff860a 0x7c44374c0181ea 0x13b42854c039026 0x301e1018540980b))) (q (q (w 0x2d2600580071691 0x10c2532ca65130d 0x200a604c419066e 0xc343804b1d963a) (w 0x225c2e582188e03 0xe8428b8a15141e 0x302e1d087928433 0x1bbc1d383a9085d)) (q (w 0x225c44e89b3142a 0x43c401442f8a2e 0x1b7457d4c0d8ec2 0x145c41146dd8492) (w 0x303e4fe8ae89047 0x27ea3ebc4d10fad 0x7842864c118a8a 0x231c1184c138396)))))) (q (q (q (q (q (w 0x2a3c2378a9e918f 0x2a7e4b9883e951f 0x2dfa60ac5ad1429 0xc0c3ef4b7f89da) (w 0x2e3625a8b8c8fbf 0x226a1a9c4b306a5 0x12d45c044b3860e 0x27a625589e89137)) (q (w 0x1bd2496cb031259 0x6e44fb448d891a 0x1b4e27386d28deb 0x15424fbc1a1163d) (w 0x139c2a9455189ce 0x1b460bc86d08aa7 0x2bf2538c4e714e1 0x12c45af4afd8972))) (q (q (w 0x2d7e0dd8bb6963f 0x230251fc4b9147d 0x12c405a44af895e 0x1c162538704816b) (w 0x9ca1dac4a70769 0x12ac58542738606 0x23062588a9c8957 0x27da246c5b70919)) (q (w 0x2c0c5e849f789d2 0x129e25387a6953b 0x184a3d3c2d116bd 0x5dc1da44b18962) (w 0x184e1d18390876b 0xbbc40f8a131029 0x2c2e53c8a4e902b 0x171a5afc21b1001)))) (q (q (q (w 0x14542c64b8189ea 0x152c1e289a2976f 0x134459a893d0a92 0x2f464e786cb0b5a) (w 0x1d8260bc94f0859 0x1a7260cc80308ca 0x41260dc4cd10fe 0x10943864c1d81da)) (q (w 0x30861d28b8c983f 0x1822611c47f0999 0x18262eb85d308de 0x204c40289f30ec1) (w 0x309e217886a984b 0x230227bc4f715d1 0x30645204c298226 0xf8c254898a9833))) (q (q (w 0x30b61f1844c9857 0x244a502c2c11409 0xd343194913821a 0x1ddc5e487968c67) (w 0x1ed44cb4bc99026 0x30c60f88a0c985f 0x203c4058c151021 0x69459e4c339026)) (q (w 0x76e0ed81d6986b 0x309a117c247045d 0x30543cb4c279042 0x221260ac78f0f2a) (w 0x2e4c50d8c379556 0x198a61cc9b3172a 0xae40d58a150b5e 0x21ac43a83a70752))))) (q (q (q (q (w 0x22740fd87c91042 0xb7c60a43a7979a 0x1e4a1d3c3a702fa 0x30ee0be8c1585be) (w 0x2d2c2e3851b1872 0x1f0440e887310ce 0x4c619895d074e 0xe9e16b88970dde)) (q (w 0xd622e80350cb9 0x202a1d3c2dd074d 0x309c5e685cf1662 0x26cc36c86ef12ba) (w 0x19762c7889703f6 0x170a5a5c2df0f1d 0x5f45a585c38a2e 0x4c123865d1697))) (q (q (w 0x197616e82d7074e 0x2e441ae81311455 0x30e45f786c10656 0x1dcc41f824311be) (w 0x27cc4f6870b08ae 0x20743e0858f1366 0x17f415e885b10b2 0x4c61d880f0bce)) (q (w 0xb5c32e887305ba 0xed441d43a7874e 0x2d2a32ec78f0ede 0x2d2e00983d5048e) (w 0x309e06681910209 0x30ce4f581db0145 0xca2e1c2470b85 0x2fcc0094c3d881e)))) (q (q (q (w 0xe5261fc8b30bf6 0x14d4041823509f6 0xd1c1ae886d1722 0x29241168a8a89f7) (w 0x31063b9816b0576 0x13ec229848b1602 0x257c16f8793187e 0x27c42fd86790c72)) (q (w 0x203c00988b30bce 0x2d2c43382d7074e 0xb7c5f98792874f 0x22cc2fd801309f7) (w 0x4c4620879297e7 0x22cc2fd8bf3026e 0xe9c083880f0026 0x13ea1d3c2d71696))) (q (q (w 0xca27dc8b30bf6 0xd1c1f28bf39136 0x26cc22b845308a2 0xb7c3c988b30cf2) (w 0x22c227dc6c109f6 0x1e4a458c135024a 0x26cc2fd88b10ef6 0x1b0427d81071166)) (q (w 0x219c16b8013074e 0xe9e5a58c3b1696 0x89606b86c70449 0x1d5a27dc19102a5) (w 0x11423bdc18302fa 0x5f43c748b18916 0x30ee0be86a09697 0x1992095c77b0256))))))) (q (q (q (q (q (q (w 0x5406c85f5174e 0xeac4c78884987f 0x545bc40938126 0xb741d343ab8356) (w 0x146628c8982874f 0x263e0cf81a10b35 0x36418986650bea 0xf244518a1301b6)) (q (w 0x171c28d8c3896f3 0x310647a88890b5a 0x281c43a8b071425 0x311630188ba9887) (w 0x18643c74c478f2a 0x312e49d880b1893 0x21a440887c5188d 0x20544ae82df1896))) (q (q (w 0x22cc50385fb0066 0xb5c00988f51112 0x84c21c8a8a988f 0x134459a853514e2) (w 0x21d45da87c910d6 0x27c44af88131806 0x29c64d9845b13da 0x22cc2fd8be90025)) (q (w 0x2fa207cc0f901e2 0x1f6c47f82df111e 0x26cc22b88b30bf6 0xe9c2b8801314e2) (w 0x27325dac2d7188e 0x103c3e2831b065a 0x228c43488a30822 0x2fa64a98bf48637)))) (q (q (q (w 0x1972623c8750eea 0x284c49d8b0717d2 0x115c22f82df188e 0x22cc4f689b3140e) (w 0x260a32ec03309ba 0x2407c8be994f2 0xe9c16b8bb50cba 0x1f1461f88ba81f3)) (q (w 0x281c2fd8b791022 0x116447a86e51166 0x1cfa32ec9b308b6 0x35c078873713de) (w 0x24a61fcbe913df 0x1ccc5e9845908b6 0x218440987c91042 0x27b44d9889d0bf6))) (q (q (w 0xb7407c40939166 0x67c50687a081f3 0x26944e64733833a 0xcb421b84350e66) (w 0x10de0198411081e 0x180e3cb860317a5 0x1ef440d8c450f21 0x1b9c5dc87a89037)) (q (w 0xcfc06d80d90bd2 0x1b9e4ae87ff0f42 0x2ee643782b50f2d 0x283415b843912c5) (w 0x258e22b81f112ca 0x17ec3738bb91036 0x257c2f385fd1166 0x22244ae89ed13e2))))) (q (q (q (q (w 0x26cc22d845911ea 0xad43c7481b85be 0x98c40d880b10ca 0x116c21b82df1766) (w 0x17f44d9889d12ba 0x179c33c8a071112 0x2401988b311ea 0x4c26d858f007e)) (q (w 0x258e1318962856b 0x108c3d2c7a50615 0x311640488130e7e 0x1a4619cc330525) (w 0x24c5e9826300be 0x22cc2fd8bb90eee 0x117c4f685e70bfa 0x4c44e83971366))) (q (q (w 0xa4c4b186ea9773 0x15944f5800b04ba 0x1e941a085850b16 0x31145dc831d11fe) (w 0x22744f78457072e 0x136c1d389ed1366 0x27c44af88b30bf6 0xb7c55886eb8026)) (q (w 0xb5c07c82b509b6 0x149400540f985ba 0x292c4658953130e 0x115c58e83970aae) (w 0x27b44d9889d1026 0xad61d388090976 0x1f2443082df0c05 0x1e5a4a9c0131042)))) (q (q (q (w 0xb7c45985fb0c32 0x3e415a801313d7 0x232a58ec9ed05ae 0x115c1cb8951138e) (w 0x23d44d9889d1112 0x3e41d38b1d138f 0xcb454240f985ba 0x281c1e48a130b36)) (q (w 0x2a1647a86e51166 0xcc39f841d1889 0x116422d8397150a 0x1a8c26084c513da) (w 0x2ac3ff8807112e 0x2044405880d09a2 0x3723ffc3a70f46 0x7419687a90c02))) (q (q (w 0x20544ae88a31426 0x24ec30c8794950b 0xd4c373493b9892 0xf9c019833f081e) (w 0x203413a85a90782 0x163c26d880b0f46 0x2c7630c86a08dcf 0x2eca4a9c95310d5)) (q (w 0x2dda4b1c6ed12c6 0xcac177861d0d7e 0xf043d285ab081a 0x9d42d489a70b4a) (w 0xcc4a988ff12c6 0x163c26d83a70ae2 0x25744f8895f0bf6 0x1b9c262839708ae)))))) (q (q (q (q (q (w 0x1a8c260845908b6 0x22cc503868713da 0x2ed400988970dde 0x265a30ec2d701f2) (w 0x2c724b1c8f107ce 0x23fc3d289ad07ce 0xb7c55889ef12c6 0x116c1cb86e70c3a)) (q (w 0x13144f6845708b2 0x136c07c83a70982 0x225c37786a3176a 0x22cc3438a070bf6) (w 0x310a30ec2d70026 0x1bd2373c8b313da 0x258e5fa894b042e 0x6440aa8379111d))) (q (q (w 0x33416f8a0b0126 0x24d447888630eaa 0x12ec4d989ed08ae 0x1b9e373803309ba) (w 0xd62d682bd0069 0x3e426e89630dcd 0x1b9e1d3861d05ae 0x22cc4f685fb12a5)) (q (w 0x21e24a9c58f138e 0x6940d881a71296 0x254c01949ef8352 0x1b9c30e82d7074e) (w 0xf9c07a898292a7 0x187437389ef12a6 0x23c207cc0f9074e 0xd63d186b1006a)))) (q (q (q (w 0x155c29d87db06bd 0x1b9e1ba835e8c3b 0x3e230ec53b0c3a 0x7d415140f985ba) (w 0x161428a8a4692a7 0x134429885431076 0x25e44af839703e2 0x23d44f8889d107a)) (q (w 0x205c6208843138e 0x200c41d87ab106e 0x8444d14a479082 0xaf438585c70ba6) (w 0x1bf437784670b5a 0x22744d9836d112e 0x2dde16e8012963b 0x2ed61d38033148e))) (q (q (w 0x227422b839714c9 0x14c42a188391366 0x13444f8895f03e2 0x31044218963107a) (w 0x20dc3d588030026 0x20ec1d384dd102e 0x3c45f44a659082 0xb745324bb98e8a)) (q (w 0x2532532c2d701f2 0x119c5558c390cde 0x281c44e89b30e16 0xb9427b466f9166) (w 0x16ac2a185c7166a 0x1bbc15b85e10bc6 0x7c44f8895f112e 0xa8c1218aa089ef))))) (q (q (q (q (w 0x7c427b888512ca 0x19bc42189c7107a 0x179c4d985fd08ae 0x200c3d58837102e) (w 0xcb4280494d8b1e 0x1eac40b89a31756 0xcc4a68b768a03 0x8ac280494d9076)) (q (w 0x1c2c233824317de 0x23d44bc8837057a 0x22741b685e70bfa 0x101c51d422b9366) (w 0x1e943c383410b16 0x271c26d866705be 0x22741cb822b1086 0x20e43d58837102e))) (q (q (w 0x200c009883b0b1e 0xb74115c3a7129a 0x3e616b80f914ca 0x101e4a5821717e9) (w 0x6643278c410d61 0x2eea280c6830d5e 0xc2429345db8bb6 0x22741cb83ed0602)) (q (w 0x15b42768abe8a4f 0x241ac852707ae 0x22741cb83a701f2 0x1b6c0cf8c408a4f) (w 0x300c1dc886e8adb 0x2fb448b43b98ada 0x15b63dc880b10d6 0x204443a87c50cdd)))) (q (q (q (w 0xbbc196856d0772 0x22744d98033081a 0x1b944598a070ca2 0x225c377895d11ea) (w 0x140628088f08773 0xd1c29383b907ca 0x115c22884530782 0xb5c00984331366)) (q (w 0xc542b643b981f2 0x1034177832d0a4f 0x115c4ae84510782 0x227432886ef140e) (w 0xcc44b88b31366 0xd74280456d8026 0x21ec228845307ca 0xb5c00983b90ada))) (q (q (w 0x1d3a1dcc2dd01f2 0x14063a687530fae 0x15b606b80f11879 0x9f20ebc92b03ad) (w 0x75c14980c9178a 0x11441e085010ada 0x26cc44e8457072e 0x1b944598a0701f2)) (q (w 0x258c4f8895f11ea 0xb5c1d383b909ba 0x149c01943b985ba 0x1034196850185de) (w 0x19443778a0712ba 0x225c45989b3113a 0xb5c16e80130066 0xee422883c107c6))))))))) (q (q (q (q (q (q (q (q (w 0x25a2293c87b01f2 0xadc00588850a4a 0x137c2ee85e10aca 0x23fc50181d70526) (w 0x281c019840f01ae 0xf0416b83e31166 0x149626d831d08a2 0x14940d181a70525)) (q (w 0x103c4e3839701ae 0xcc4598a07113a 0x11441e083e907c6 0x3e41dc852705ae) (w 0x3e616e887b074e 0xee63d689ed11e1 0x20ec4208c411085 0x1bbc538895d102e))) (q (q (w 0xb5c0098733112e 0x3e408383a70ae2 0xd601a87ac8a4b 0x1c22292c2dd0a49) (w 0x1ac447882c708de 0x4cc09d813d0dae 0x300c4f98770827b 0x309448c8a8b03e2)) (q (w 0x15b65bb85278976 0x2c7236bc1070262 0x23c432786af0332 0x15b20ccc7a30d62) (w 0x41c36b8199025a 0x4f607c8525027a 0x4f426e894701f1 0x2de41e48bda8a4b)))) (q (q (q (w 0x116440a886b10ea 0x2c74476456d93da 0x205c41d88411086 0x494443816b0ada) (w 0x1b9449a836d12ba 0x1bbc2fd8a070d0e 0x22cc47a89b3113a 0x41c25d8733112e)) (q (w 0x82431e456d8066 0x14942b680348f5b 0x2fc4c180f905ae 0xb5c2928035018e) (w 0x2f545e4403581f2 0x182412888210f2e 0x185c0d585510c76 0x2a2c442808f0412))) (q (q (w 0xdb44ae8919151e 0x309437786fd0bf6 0x225c45989b3113a 0x4b429584bb0e66) (w 0x41c0cc80ab026a 0xb5c01a84dd128e 0x3e41d38571027a 0xf243e38bc2806b)) (q (w 0x21a432e8794827b 0x2ed418d8815027a 0x50401f81070066 0x22cc3438a0701f2) (w 0x25744d9889d06da 0xb5c16f88970dde 0xb5c16f8c3e827b 0x1dd209ec13d1772))))) (q (q (q (q (w 0x291c22f8459150a 0x4a0ccc36d0066 0x1bbc503819905c2 0x225c45989b3113a) (w 0x2fc4c1419982be 0x4940cc8251818e 0x3e409e80ab074e 0x24ec3ff419985ae)) (q (w 0x22cc50385fb0066 0x66409e80090026 0xe9c0098a4705ae 0x260c16e82d70066) (w 0x3e409e80bf018e 0x155c4a3861c827b 0xd426e80f9027a 0x13dc545413d874e))) (q (q (w 0x1bb43d186af03e2 0xadc3318c368333 0x10342f082ef065a 0x1a741e0896107e2) (w 0xcc0cc805b089a 0x281c22b81070e66 0x26cc44e836d1166 0x2ddc44b86ef12ba)) (q (w 0xb5c01a813d01f2 0x13de0eb82928637 0x26cc22b87db137d 0xe9c07c831b018e) (w 0xa4a18dc035027a 0x90444282b7082e 0x8941a081d70b16 0xf5c1858409020e)))) (q (q (q (w 0x1f6c16e82df137e 0x227422b839711fe 0x4f418d80f91366 0xb4a18dc3a7006a) (w 0x69452585e3025a 0x251c29d8a2d0892 0xc6c2ab894b12c6 0x137401a82d7027a)) (q (w 0x180a01ac0f9074e 0x25ac4358821024e 0x30c4432413d91e2 0x98c21b881b1016) (w 0x4f40cc8bb3007e 0x27b439984db0b1e 0x22a4480810713be 0x22744e788dd0bce))) (q (q (w 0x25744a689b308ae 0xcc00988f51112 0x31406385a88637 0xb7426d831b082f) (w 0xb5c01a80f9074e 0x8941318c328637 0x300c0938a0d0126 0xe5c02680531026)) (q (w 0x22741dc89ed0a4e 0x502026c013020e 0x13433382df0dd6 0x3e416b84090456) (w 0x105c26d831b006a 0xb7426d803501f2 0x1a0c327866e809b 0x1b5c39988f10f46)))))) (q (q (q (q (q (w 0x2cfa049c433020e 0x35c14984df088e 0x4c422683c1081e 0x115c0eb819900b6) (w 0x22744d98901072e 0x136c18e810711ea 0xb5c00980330126 0x3e401a858f009a)) (q (w 0x21ec2264093874e 0xf8c56d81a700b6 0x136c02684170126 0x13616e80f9006a) (w 0x179c4d988a90279 0x8ac4f687c910c2 0x16c02c853f0aae 0xb5c009803313de))) (q (q (w 0x1341d3858f01f2 0xe5c27b4093806a 0x2fc1d3813d913a 0x24e07c8093018a) (w 0x8ac15a89ed13d5 0x16c02c853f0aae 0xe9c16b801313de 0x94407c8035009a)) (q (w 0x24e16e80f90126 0x11345d385010f9d 0x240432b845712ba 0x23d42f389b31112) (w 0xffc25241998066 0x15640cc83e3089a 0x164098853f0aae 0xb5c00989ef00b6)))) (q (q (q (w 0x1341d380f90976 0x4f201ac093006a 0xe9c01a80c5017e 0x129a01ac2dd01f2) (w 0x1e5c3c08943057a 0x1360be87870f2a 0x248c3c88b990f01 0x5f44f8895f0f0e)) (q (w 0x2d2c16b804d12c6 0xd41d3801305be 0x4bc095404d89ba 0x2a8454540938ef6) (w 0x25740f889650a96 0x3e615e88970dde 0x1b4c0e1824317ad 0x3e418a84ab16aa))) (q (q (w 0x129c2eb85b306de 0x221c3cb84bf057a 0x240444b86fd0d46 0xfc2f3863911ea) (w 0x3e63bc87830f0e 0x47c17482b9181d 0x7c41318a0d12ca 0x1e1c26d87911766)) (q (w 0x1e0407c8a390f06 0x15c4019895d02fa 0x225c37784bb0b1e 0x146207cc03f1696) (w 0x152c31e412b88ba 0x14ea097c2bd12ca 0xd1c0e18319154e 0xf04255843d1372))))) (q (q (q (q (w 0x150c09787911306 0x129c2eb811f0b66 0x221c3cb82bd0256 0x225c37e86a30b1e) (w 0x27c434888f512f2 0x4ae3bc878b0f0e 0x17741c785ab1701 0x14d42a18457097a)) (q (w 0xf041a684ff1156 0x1bbc3c881f11306 0x23744f8895f112e 0x1e92097c787139e) (w 0x1074097890f0c56 0x5f43c687810256 0xe9c61d80f901e2 0x2d2c25d834517ca))) (q (q (w 0xca09ec03505be 0x32c1e083e7143e 0x4f413a80e3019a 0x2d2c16b88f51202) (w 0xb7c0098be50ef6 0x4ba09ec04d006a 0x5f43c0812b119a 0x60402c80f901e2)) (q (w 0x2d2c5f283a71876 0x412049c0350126 0x2fc05c829303b6 0x2f940098093018a) (w 0x5cc026813d05be 0xd64515404d806a 0x8ca049c423111e 0x2d5400a81c305d6)))) (q (q (q (w 0x1e0c01f83150822 0xca05cc17d0ef2 0x240431c80b90126 0x5f43c688f50bce) (w 0x2f943bd8c3b05ae 0x13416f80131696 0x81c57a4093806a 0x119c23585430da6)) (q (w 0x2f4438485d30f22 0x1e5c2e382bd0a36 0x1de43c185711286 0x4c44b86fd0dde) (w 0x1f5c3c840b98f02 0x3e63ca848b12c6 0x3e405c8ad90065 0x23d44f886e512be))) (q (q (w 0x38c16b817d0f2a 0x2f941d384dd0126 0x13416f8b4b0ef6 0x136c4cb4093806a) (w 0x114422a848b06ba 0xf8c34580328173 0x17c59b80b90782 0x12ec1a28be502e6)) (q (w 0x19a205ccb4b0ef6 0x30ec1f4827501c6 0x2f9404982d70172 0xd402682df0ef6) (w 0x4c40968c3a8127 0x13416f877b0126 0x1ed424d4035806a 0xd616e8034809b))))))) (q (q (q (q (q (q (w 0x24fa049c17d0f19 0xaf438240b9879a 0x19e444d40f98c8e 0x4be4e08b3e8257) (w 0x1cda09ec3f907d9 0x16f437184210972 0x23f4102418185be 0x1458541998a7e)) (q (w 0x9d41f385a883af 0x8961ac844c83b7 0x8ae27684ef0b09 0x26fa128cc0514f5) (w 0x1f944c54225844a 0x10840c0873c856b 0x108439e431b8dc6 0x516182814486bb))) (q (q (w 0x30d21dcc4b50fd5 0x17fa1e6c1a9035e 0x223c39e4437849e 0x60418d83b8888f) (w 0xc6e4bd81448303 0x20f21dcc5570ced 0x5d438a4449953e 0x22ac3c8445582f2)) (q (w 0x47421f44a58f0e 0x5f4425443f8302 0x12e60c28722896b 0xaf434488ef12e5) (w 0x20d44258b6b0f12 0x5f43c344df909a 0x140625a879089ef 0x14663c381750ecd)))) (q (q (q (w 0x60408982c10c95 0xa6c4b94525869a 0x1a1c37e85331182 0x273c45988970d96) (w 0x1122293c1810a8a 0x26bc3814449857a 0x20fc35284488a67 0x6044d944498302)) (q (w 0xe8429989728adb 0x60415e817d0f26 0x14ce25d856d0a02 0x16f60c088fb16b1) (w 0x2dcc2de45ff8226 0xaf42de4603857a 0x18762758ae68c13 0x126a315c1810e15))) (q (q (w 0x16f2180c2ff0602 0x1524354463b823a 0x13dc41a45498956 0x13641c0804c8c9f) (w 0xdec4d5404d8c4e 0x16cc2a485d68cbb 0x129c48488d9023e 0x27c445984a50b7a)) (q (w 0x6043c8878b0b1e 0x19a62678c2e8a93 0x120e0c084831095 0x19be1bd8381130d) (w 0x19761ba88fd0cb9 0x149a341c66f0935 0x6043474527869a 0xa8453985d48d17))))) (q (q (q (q (w 0x21b425586ba8d1f 0x175c273884b0f7a 0x17fe16085fe8d4b 0x60450c871b1461) (w 0x19ac188864c8d53 0x153c31381ab1076 0x175c17b839f0a86 0x22cc48486790d76)) (q (w 0x205c295845713e2 0x60415e87ab106e 0x1aa4437464d907e 0x218c4f888ab0d22) (w 0x1bec54946a98302 0x1b5e16f873c8d5f 0x1d1422b86030842 0x5d439a46038842))) (q (q (w 0x22ac30e88568dc7 0x124c41c89290782 0x180e22b8603168a 0x5c400980691711) (w 0xb8416f818901d6 0xaf42a446eb8302 0x41c08e86eb0f12 0x10242f386090c72)) (q (w 0x13424f84570302 0x2a7412083010862 0xffc301849b06f6 0x7c44fb85348a93) (w 0x175c352854b069a 0x257c48488d90baa 0x27c445988c9057a 0x604170801309e6)))) (q (q (q (w 0x182429984de8c13 0x180c02684570a92 0x13dc16f87ec89bf 0x115c54e824111b6) (w 0xaf422485338302 0xdec22b84df106a 0x180c02683ff0936 0x2134293884a8893)) (q (w 0x21b410c886489bf 0x261c26f88ab0302 0x21404481a689bf 0x41c2d581710b4a) (w 0x13dc25c868f0baa 0x26cc323890902e6 0x137c41a82bd13e2 0x265c1e080c307ce))) (q (q (w 0x14fa061c18109b6 0xb840428207040a 0x12ac0b8872f0da6 0x41c0c285b30bae) (w 0x129c40e890911b2 0x27c445985bd1366 0x6042958295141e 0x3ac4c382bd15ca)) (q (w 0xffc21884570312 0xaf431d87888313 0x27c407c87928957 0x12ac4f68b4b0432) (w 0x115c0c48181130e 0xe041bd8365060e 0x261c32640f986ea 0x127c22b80c301f2)))))) (q (q (q (q (q (w 0xe041bd83070602 0x112430183ff0936 0x3e650787508187 0x272a0c4cbe51365) (w 0x10843aa4219869a 0x1ff2255c0c30893 0x276434444b985be 0x1e5a26fc18102fa)) (q (w 0x21bc1a684df0972 0x21ca25cc84310a2 0x12e40268a0f130e 0xc04428898108ae) (w 0xffc24d838110c6 0x1dc2061c4ab0186 0x1a440c088ab1526 0x225a255c18113e2))) (q (q (w 0x26cc41a44b98302 0x13b401644df8302 0x1da2293c4eb036e 0x192a2a4c84b1852) (w 0x2dac0f881130576 0x16f60c0884b0ed2 0x1dec3b481750f11 0x2dac34487888c07)) (q (w 0x3042d446099096 0x2d9c3c8463b95aa 0x110426188c10712 0x1a442fd88d90c12) (w 0x6045b989f11166 0x192e12c83268c13 0x1272326c55714d9 0x189c26c83810cce)))) (q (q (q (w 0x1a3e17f8a428d13 0x1a960c086af0ed1 0x23da357c3b7130d 0x180c30446eb883e) (w 0xb743d286270fda 0x23e44c0845705c2 0x12741c0868f052a 0x27142d1460987fe)) (q (w 0x1e942c285150a0a 0xf0420c898107fe 0xe0444b86ef0956 0x10c40758457093a) (w 0x23e437583ff0d1e 0x180c0c080c3052a 0x182400985bd1366 0x30c14a88f90dd6))) (q (q (w 0x19ba218c18108ae 0x14ca255c68f0d12 0x10c441a87670576 0x2604375849d0956) (w 0x30c1ff829511f2 0x211c44787468863 0x10c4299c4950932 0x18ec4bb45bd8186)) (q (w 0x22ac29a83c1099e 0x223c3a781f1069a 0x27c44af8457052a 0x235442b46098302) (w 0xb7c304463b9252 0x115c31d82e10026 0x18ec44781890302 0x16f40c0849908ae))))) (q (q (q (q (w 0x29620c4c4310186 0x223c3a245bd8c3a 0x12642de81891072 0x15220c4c0c30862) (w 0x18ec4f886eb0d22 0x1baa218c18108ae 0x10c4061454991f2 0x283c0c187728863)) (q (w 0x10c42dec1811366 0x1ae2218c18908ae 0xaec1e08a1513c6 0x213435288490226) (w 0x1a242de81810ed2 0x15240c484570862 0x1fb2218c2950186 0x91c00985bd85ba))) (q (q (w 0x20d43b3883f07c2 0xa5422b85490862 0xf860c081890186 0x216a218c0c30a66) (w 0x10c407c888f141e 0xf8424c818908ae 0x60444240c38186 0x626267821881f3)) (q (w 0x1cda1f0c2d70e79 0x16ac51744318dc6 0x27c460888ab12be 0x108439f4533869a) (w 0xf822a4c0c3093e 0x127e24f85490842 0x10c22a4c1750eed 0xb5c3f646098842)))) (q (q (q (w 0x604299466f9006 0x1dc446b87908a67 0x1a3e0c0843d069a 0x2022352c2d91005) (w 0x124c3ef830b05b2 0x27b440946e3891e 0x1bee37186ed900a 0x1bec0be82e10f01)) (q (w 0x30c24f86e3100a 0x1a9606186a505b2 0x149a371c7df1551 0x124c3ef830b05ae) (w 0x9745294527891e 0x1b8c37646fb84b6 0x1bb6061849f1012 0x1fba381c181177d))) (q (q (w 0x1bb429387058ada 0xb5c22b849f0d4a 0x1b8c26f46ed8dda 0x127c22b86ed1072) (w 0x149c40486e289bf 0x1e0416f87e68a4f 0x1fba371c80502fa 0x5f43bf46ed8a4e)) (q (w 0x1b8c37682db0e17 0x1a9426f80c30a4e 0x137c37182d7093e 0x30c24f86a50a4e) (w 0x149e455880c89bf 0x12d2352c8ab1095 0x18ec5a244b59156 0x1a92371c457093e)))))))) (q (q (q (q (q (q (q (w 0x136c4cb83c10ada 0x12d625a84a48d4b 0x149c37186a505b6 0x30c22b89970782) (w 0x19bc26f84db0f6a 0x27dc2e844df8186 0x239c36586fd0432 0x1a2c21e82c50d2a)) (q (w 0x17460c08545069a 0x6041d089af0d99 0x1a5433482188d2b 0x17441e08b45100a) (w 0x20244068813101e 0x216a334c4f308ae 0x2d122e8c8570ba2 0x17445a2469589d6))) (q (q (w 0x124c27984570d52 0x123c34a89970782 0x212c299884c891f 0x1c2c4d9453390a2) (w 0x123c22b82db0a66 0x30c24f84df0cd2 0x137c33482d70302 0x144a247c0c3093e)) (q (w 0x1282289c32503a2 0x20e45a244a1848e 0x14cc50788348a67 0x127c247883f08ae) (w 0x115c293448f89be 0xb5c45587f689bf 0x265c1e084df08ae 0x30c24784db0f6a)))) (q (q (q (w 0x2d12247c0c30cde 0x22643c044df9012 0x30c402845705c2 0x30c24f84df0302) (w 0x149e5a2849e89bf 0x1a0a299c0c31012 0xc0440485d187fe 0x30c2478533009a)) (q (w 0x19a42e1880e8cd3 0x14cc02688051016 0x30c26f8013091e 0x5f44f044df8302) (w 0x123c30e85268a67 0x174224fc49f0926 0x123c24f804d0602 0x1fbc299877e809b))) (q (q (w 0x236416d84570ff2 0x13426f81811166 0xc2424d404d893e 0xb5c0264301860e) (w 0x13626f849f0602 0x1baa180c17911c5 0x123e061804d1012 0x126e402818316dd)) (q (w 0x126c3b08499111d 0x13440484570e7e 0x20e2061c0c3091e 0x60447a448f8c76) (w 0x115c24786ea8937 0xb643e6448f809a 0xb6c3bf86990106 0x1fdc3f687ef0ebe))))) (q (q (q (q (w 0x180a247c48f0186 0x13bc5f1449f85b6 0x1a2431386670922 0x1c5a26fc04d09b2) (w 0x1baa293c75702fe 0x123c02684910c3a 0x1fe428b84a08a67 0xc1c25587ef0fea)) (q (w 0xffc16c849d0026 0x137c061804d08ae 0x127c0c08533091e 0x1cf2247c5330186) (w 0xb344858a670846 0x136026848f0186 0x2392247c70b0fdd 0x155c357449d8302))) (q (q (w 0xb5c061449f9216 0x1154293404d809a 0x5a60c081688187 0x10320b6c18102d9) (w 0x604262440d8302 0x12860c084c088ab 0x5ba0b5c18102d5 0x604220416f8302)) (q (w 0x10f60c0843c8883 0x12fa255c1810985 0x60420844bf8302 0x104e0c084128823) (w 0x110a207c181081d 0x6041c844438302 0xe4e0c083928723 0xe521c7c181071d)))) (q (q (q (w 0x60449843958302 0x130e0c0891a8983 0x179a262c18113ad 0x6044f844df8302) (w 0x14ce0c088b28a4f 0x28322e1c181139d 0x60444f45d18302 0x18760c086c68bcf)) (q (w 0x1c4231dc1811449 0x6041fa46678302 0x4e0c0801287eb 0x2742334c1811139) (w 0x6040fe466f8302 0x1a0e0c0893c83fb 0x1f52344c1810d4d 0x60450a46958302))) (q (q (w 0x1a960c08b228d33 0x2d9a353c18113f5 0x60438446a98302 0x1ae60c086b88d5f) (w 0x27d2363c18112c9 0x6045e646cd8302 0x1bb60c08ae88dc7 0x2a2a384c18113bd)) (q (w 0x604368470b8302 0x1c460c08a488da3 0x10ba0fdc18103f5 0x604463442f8302) (w 0x1cce0c08c108e37 0x181a36ec1810db9 0x60430946078302 0x1be60c086f88c27)))))) (q (q (q (q (q (w 0xd23bdc18113e5 0x6041d340358302 0xf560c083d4874f 0x23a23c8c1811045) (w 0xb7400941818302 0x10423e3c0830f47 0xb8400947cf940e 0x1f5e18a84128fab)) (q (w 0x16061d785810ced 0x4a3f2c05f02a9 0x1f4c1c947ff85b2 0x2e143d147d38466) (w 0x18de31b83929023 0x2b8440ac88102d5 0x116c2554817821a 0x4340b5481b8732))) (q (q (w 0x208e1d084549043 0x2b4023801b0415 0x5b40b582330462 0xb0a105c8a90c72) (w 0x21da161c1cb0a46 0xbb2432c1f1122e 0x1a8a105c6570416 0x21de25f88758972)) (q (w 0x21ee3ca82df0ff5 0x20c0b7488182fa 0x225e2fd8532910b 0x21a20a7c14f0141) (w 0xe4c0e084f90a22 0x924416823315f6 0x18540d542498e62 0x12e437e86ba89f3)))) (q (q (q (w 0x124c4e94615857a 0x217c0bf877510d3 0x22663988881109e 0x2ebc3ba817510f5) (w 0x226e440884f10be 0x242429348999132 0x55408180a8913b 0x922459c063113f)) (q (w 0x1b141c98515061a 0x170c36c863511ba 0xebc438882d0972 0x217c266839713a6) (w 0x1f8c44c8881109e 0x5e43ca817305c2 0x9263a9889b0e62 0x20b602f812702a9))) (q (q (w 0x1742440c1b50a51 0x83c2fb45d183e2 0x22663488442841f 0x127244dc8a70721) (w 0x148c3d248c78792 0xbfc18283af0966 0x1916322897c8f4b 0x1552464c3c90885)) (q (w 0x7d60fa81ed1186 0x230e109820d0545 0x1fe2466c4910fb5 0x241af48d585be) (w 0x236e4ca858491af 0x2b1c1a381070c1d 0x15944a2460f889a 0x239e5c487e691cb))))) (q (q (q (q (w 0x19da1dbc557076d 0x178a474c53b06e6 0x15944a5865d042e 0xf3e1e785dc8cbb) (w 0x17fa477c5f90b85 0x281c20945ff88ca 0x5bc205839491e3 0xd4c4ce48f58cf2)) (q (w 0x1a4423184610886 0x149c4558317061e 0x1a0a187c34d0eb6 0x14d21a9c4e909c6) (w 0xc3a231c19d0342 0xf243ad835305de 0xd34293895f08c6 0x5bc1c68412861f))) (q (q (w 0xb6c3c243538886 0x170a1c6cbb10066 0x124c57744639322 0x9cc5548c1e8eb7) (w 0xde01b8c1c8f0b 0x2e5a47cc45d0941 0x148c2c548fb8132 0x18c1d980a891fb)) (q (w 0x245e06681548767 0x15b248dc0830415 0x20c0b5492388ae 0x24ae36585c29253) (w 0x1ade2a284b90d6d 0x442498cbc10bbd 0x64c3c249358a86 0x24ee33c85328f0b)))) (q (q (q (w 0x1142231c34d08c5 0x2d4a158c59f0562 0x22742eb459f86ae 0x24fe0b980f8927b) (w 0x10c00a81ed1281 0x17ec30e816b0546 0x250629386470a66 0x1bda375c6eb120d)) (q (w 0xe6c33246f79276 0x1f3c2994945873e 0x24f24b0c315129b 0x16b4353493d857a) (w 0xbb412585f08d4f 0x25ae4e6840c92cb 0x140e26a81c30a05 0x4fe226813f08a1))) (q (q (w 0x14d2261c1750985 0x284c3f645359256 0x20fc08e880e9257 0x25f61b8855092e7) (w 0x26460d985651259 0x85e2f182170a79 0x25f24cec2dd0ff5 0x205417649ab8422)) (q (w 0x22a406b8168902b 0x226e44d857c82d3 0x232a342c3730d09 0x223a4d7cbdd03c2) (w 0x93c57949b385fe 0x12540c984cc9383 0x4141a1897e938b 0x10942138a3292ff))))))) (q (q (q (q (q (w 0x13dc24a8834938f 0x51c0a749cb8a32 0x53e0418394828f 0x276a4e6c6f90025) (w 0x2f943a349cf868e 0x2496492884893a3 0x24042b68a75081d 0xde403349d78936)) (q (w 0x1244165856680cf 0x159e12388728923 0x211a443c8870f11 0x2bfc42640938126) (w 0x20843cb47218e42 0x22ea4ecc8130eee 0xe941c94897912e 0x276e039871c8727))) (q (q (w 0x126a4efc0c50349 0xf0420649e39202 0x27c624387da93d7 0x27aa0e8c1d107a1) (w 0xad460d49eb862a 0x2d7a4f9cc230802 0x142426d49f589de 0x180a284cadb07c6)) (q (w 0xc1425949f79162 0x1236182848c8967 0x2632161c25d0585 0x62c41649fb892a) (w 0x1d6e0ca875a905b 0x261a292c4650a49 0x6dc322422b8456 0x1e9618387a48c8b)))) (q (q (q (w 0x205a316c19d0c59 0x644459481782ea 0x2e617980b89167 0x21920fac19d03e9) (w 0xc0c4d942f3841a 0xad626382b490cb 0x131e03882451029 0x114a15fc2bf15ad)) (q (w 0x1bae23f86eb164e 0xebc1fc8a59137d 0x205661188ff0e1a 0x110c21e8107171d) (w 0x280e49d8c209367 0x23a42c48b390b09 0x55a506caf70ab2 0x4745ba42218442))) (q (q (w 0x1aa4606816a941f 0xf9c13b85a88d53 0x2856029814084ef 0x1a5250fc05706c5) (w 0x180a0bdc17b0746 0xee2512c17302b2 0xcd41de4a0d941a 0x161c2c58563121e)) (q (w 0x14cc2fd8928945b 0x2be44b8871a9253 0x14bc54483908e37 0x1e4c1278716945f) (w 0x290e0728c269477 0x32a523c0830f25 0xb1c4094a4981ca 0x103248cc9190ec2))))) (q (q (q (q (w 0x27d42a04a65862a 0x107c11549f58a76 0x29c61e0840e94db 0x29ce20683150fe9) (w 0x128422a839d1729 0x175c10885f094eb 0x82431645d785da 0xa8414f804714f7)) (q (w 0x2a1609986c8808f 0x2a26213897b0999 0x1aba545ca371315 0x1e5c22b8a8f858e) (w 0x1e3447b8aa90eae 0x17fc3c04a938f2a 0x2a7c14a833e953f 0x1d5c4bd87870efe))) (q (q (w 0x1e3447b87971552 0x229c2bf42959526 0xe4219fc517171a 0x2dcc3b04a93869a) (w 0x1db447b4a9f821e 0x2a7c4014aa1892a 0x17ec47a4a9f96ca 0x17ec471871c91eb)) (q (w 0x7c43854aa78a66 0x155c3838644957f 0x2b5e0bc871c8c8b 0x1fb256cc1790e45) (w 0x5e41054ae1959a 0x216440e89710e5e 0x1a643b7481d8f82 0x224c3c74ae78ee6)))) (w 0x222457381750f26 0x5d43b94ae78936 0xae98f26 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(11,11143157534889330729002),(12,1040449725516931207),(17,1040418382992457758),(22,8560329705972183711912),(23,1630361895557636173),(25,14362820694),(26,126456119214177),(27,6752269527285920596103),(32,8892371093253520957623),(35,777458384895057663468281143342),(38,133605495619799),(51,111611974221965),(54,492749472607348386295151917373951203164194),(55,62476231102966081477213610770302566466),(72,1058466873409249419),(73,125909115060257),(90,7890714018136336801451453955981327),(92,2332724718724998253256490438705158),(97,86871888756769),(111,1765458334472880134),(116,87421443301514),(124,4026925088),(136,1657386792527913021),(144,122407096840672632358789126),(145,1825580289944514897476308764278790),(149,15827770333838136696863),(151,9335151500564874297500),(158,133055269986450),(159,66499000698567076326113426),(162,1094503367077224661),(163,66800826086393288456257672),(167,1504242962169978911),(173,66497856824778177679360139),(180,1950141653927059482),(181,1288047087694594062),(182,1288047087694561294),(183,1288046537603203086),(189,53332488216593),(192,3579082731498653696032),(196,13356465095208189386843),(204,71335294236807155986841738),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,222108060057634),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194621209362531),(226,161631296610310),(227,161635054706694),(232,1040455772226838663),(234,72544072590553387317395590),(235,1089990971020664967),(237,1094498968694874259),(245,32342455320769489149247494),(249,3416435),(250,20605305834445075151186452002658992134),(251,1044962121573015718),(252,10994736874783114616842),(253,62126433886240),(254,517972787932479526),(258,837765199746654346),(261,8782530966338077492384473463119886),(263,1842027227269963810),(267,9335115480016877224109),(268,13356005721448725102683),(272,623988277582909994478114914452),(274,1053963273782313099),(277,1085497268005109960),(279,1360149213027319846),(292,16241279009),(296,131956899332294),(298,1139544862318485692),(304,594274089419844137426158207116),(307,168229171781650),(308,168232929878034),(313,15101141145),(315,1094498968694907027),(316,837769598330101906),(317,1089973376620331187),(318,1089973376486105234),(320,8892344068353730928655),(325,626470506366937860168507170961),(330,1013431425616298014),(339,14020088509202183315548),(341,851278747542053002),(342,9335115471767922434203),(344,9039999091788108751027),(346,9335142497766283600081),(351,14020088509751536082989),(353,8892371075658583056529),(377,7383589410300383433029353218596896),(378,445880553573531654),(380,247617327407619547476204552226),(382,14794739153262386675778),(384,157232243359761),(391,4612203991214515216415),(397,73450877644759643230740680),(398,1139544311555612853),(401,8892398125847945208020),(403,1085494517279621265),(409,916177787583101432530488442964),(413,1058472916629209118),(415,4169428079254102736910),(418,123155906691105),(420,247615514129579596624601300998),(421,1008893183318556702),(424,1058470172011749515),(425,7018560560291902968519430714376214),(426,12175328519691929477130),(430,15101255862),(449,1139544311152943261),(454,14362001441),(455,183623811153990),(456,183623811153934),(457,1504264402646474766),(458,183623408467982),(467,1080990366688133217),(469,247607956756606848324866293775),(472,1026944424327389329),(473,72845344589573134576918664),(474,53332421107741),(475,76473450479740094089068732),(476,9335137998015014060236),(479,1094498968963309715),(486,9298240006262598221958),(487,9335151512112028410066),(488,127008761258150),(489,34458149440711615975153682),(490,7584096288),(492,1139539913106628796),(496,1532056),(506,183624683593798),(509,995415378779332754),(514,1085496717980590253),(515,76473450479738993235148974),(518,188022327492678),(519,188022327492630),(520,188022327394326),(521,1540278906820018198),(523,133605830647955),(533,15034138776),(535,307043588298061411508531249184),(536,86871888822305),(539,202317723697169),(542,1558296054712647754),(543,12765561280206010277919),(544,1558296054712582170),(545,1558295504352788506),(547,125358755643574),(548,138553566355580),(554,193520556703776),(561,59380809293866),(566,123314123386407213708361757),(570,1711436585663037499),(571,2515266406971510306941989988876316),(577,8634085085595334041626),(582,9335147007963584798933),(583,123157517418529),(584,1139534414541709485),(589,420),(590,50583642456090),(591,9335137998015282348220),(592,193520556802080),(594,8634058098082430205982),(595,563013731606028348),(596,1058469622188753101),(597,1585320401323032608),(598,28723388447),(599,856757874586225719177164103711),(600,409860003831472145),(601,1085496718383653069),(602,579423646274948423348705181729),(603,8296213655892576140887563882840074),(604,413),(607,193520556802128),(608,17594266599438),(609,68722698215453),(610,10551803340134145040406),(611,2213820975621899239441),(612,1026942225773822109),(613,1040449725516660871),(617,194620672491619),(618,194621209395299),(619,16242262243),(621,15705358563),(622,16242229475),(623,432),(635,981871586695659553),(636,158886141460514),(637,56825306493165181198278796),(639,13355929156955450859567),(640,1053965468711075873),(641,886472062269703258505560317959),(644,73450877604221746274427030),(649,1040455773166362759),(652,981871590655082529),(655,1085496717980950733),(658,4612167953619255377949),(659,416),(660,131957033337000),(665,428),(666,58830449360938),(676,1134992876326101023),(678,37783101318056363772362786),(680,4132561623149539852322),(681,307042076882487431396084695084),(682,13429788193594314162220),(685,1013424279126278301),(688,119861130453138),(691,1135039055814598703),(692,1135039063399415980),(693,9335151511563211866284),(694,6510313504),(695,1135039063399170220),(704,72846451650959024357851345),(712,138554908508349),(716,777500098112323837167787278395),(719,8670960626971792859293),(730,13873626950668336824404),(733,131953609941073),(734,14631166042),(735,1103514965451964596),(736,134706416484532),(737,424),(742,968389381894381703),(744,481917599077490714),(747,7870515857365382719099762496520224),(749,76473450448211049077776560),(751,1026944424863801489),(755,103375628089504463476916294),(756,14351864145614343323654),(757,37783101309053563100954672),(758,14499438098204019736582),(759,14647012050793696149510),(760,213311967035426),(761,14942159955973048975366),(762,15089733908562725388294),(763,224856839127074),(764,3481969),(765,3514655),(766,3547451),(767,1094443435035156509),(768,3186967),(769,123155906789409),(771,14206428078128464511811598),(772,1013428124262826017),(774,2810143),(775,42041460300847410784164049526129418254),(776,963869287847886934),(777,1504255606821888014),(778,309519165665512367493443182626),(779,216060746104866),(780,10551947470166701637663),(781,220458792615970),(782,17594266632214),(783,3187043),(784,16309330098),(785,3186983),(787,8966180598543021744346),(789,68723436552224),(790,3911160128880882573322),(792,2213825487468602064910),(793,32644945142686766466457614),(794,3481903),(795,12323470003356264169486),(796,3547439),(797,4612172457219889520669),(798,513465336524537874),(801,3350835),(802,76473524293741836055969961),(803,3416379),(804,321263112565330333312722423503567937839244),(805,1085494517279613073),(806,1139543212648112304),(807,1008926173902356513),(809,2213825487468333629454),(810,1914089222441812010),(811,3547457),(812,139104396075209),(813,9298240006267967611082),(814,9335137998015013953709),(815,3285347),(816,3285353),(817,14942313105852063088706),(818,15052993570294320398402),(819,1504258905759424519),(820,6510215200),(821,3318091),(823,563012083009781840),(825,2292159902540046377451316576657442),(826,69822218392811115683954826),(827,1062978719844090060),(828,3514703),(831,3187027),(833,63779392733266),(834,7564079388915934544008),(835,3514715),(836,522474737889837088),(837,37783101309053563839332412),(838,1612350795918622790),(839,856725235175804363596653879378),(840,3416411),(841,109416679050727388246532170),(842,53332488618016),(843,1058466323049701515),(844,7785554023),(846,8929215044004330766538),(847,8929282601297611768013),(848,711649014735487006),(850,12323478983612450865166),(851,68727195140188),(852,86446239720617418101612558),(853,37783248910037095853604898),(855,68727195009084),(856,1089951383434608754),(859,563013732679901244),(860,32989308665882),(861,7707625168553300273467448931876898),(864,1080944184179867760),(866,202317723664401),(867,481918149437308975),(868,8412728727934975844506),(869,3481963),(870,563012083009585200),(872,270241818246037521),(873,277331515939597768003812868140),(875,1302680),(877,1666400589322010674),(878,62129386676241),(879,1139544312226996437),(880,1139539913039519898),(881,563012079788089376),(882,3449203),(883,121510666264714),(885,76473487341701395520348314),(886,26391433527334),(888,193520556703775),(889,53328394534929),(890,1139543762806472877),(891,481941791085092944),(892,1288055334098952214),(893,8892168412026620747834),(895,1085494518957547718),(896,67707778953249512037474375),(897,157786428899360),(898,123157516877856),(899,1139544312227045589),(900,436899196801646618),(901,32989308600346),(902,8892357587952868163744),(903,63228831555671),(904,53330273763357),(908,133606435250377),(909,594258976739731295306709721114),(912,131956428898385),(921,563013732679901276),(941,8301958157414907936913),(942,73148646153823890047664332),(957,68725986557981),(958,9335156008563756302517),(962,1085492869622636697),(968,62129319837744),(972,139103523446972),(973,25234841716),(975,100065357152390),(977,1499182),(978,9335137998014946844841),(979,1139543208688459933),(980,14315123807345938333762),(982,4206308036809350012946),(984,1008886590141939808),(986,133605831188693),(987,7822338331537795268742),(989,73450656238788712510881960),(991,100066161713167),(993,16980476117),(995,12281176079),(997,1135006073687965820),(999,235851083202582),(1001,827035228702344553834146553870),(1002,1302574),(1003,1540287703248683030),(1004,76171182131347189529133243),(1005,1139543762806735053),(1006,8892357587952868188320),(1007,9298244509318174744777),(1008,111838699131638170830815314),(1010,66496823744058005491163275),(1023,1531950),(1024,1026919682631098536),(1032,1441252493656293408),(1034,9335137992517053276320),(1035,2176931990524217401358),(1037,1585320401255899168),(1038,130875075059018910893596686),(1040,10551803340134145040398),(1041,193521630584864),(1042,8892357563211104788625),(1044,15369650290),(1045,1089970077414260850),(1046,8117283551094550700171),(1047,270241818984316945),(1048,1085481872895901865),(1049,1657386792527863855),(1074,14430052505),(1076,1026944424930943129),(1082,353),(1083,6510313552),(1084,1135040711928217778),(1085,16241279006),(1086,196819561537571),(1087,125358554357963),(1088,131957033337013),(1089,1035951067181686880),(1090,1288055334031802390),(1091,9298167939323516395550),(1092,3449209),(1093,8264979067335235330075),(1094,1094503917638443206),(1095,125358755643545),(1096,1026944424931451095),(1097,206715971575911),(1098,127558852821206),(1099,409860003831472142),(1100,1878051077896093722),(1101,4169450593403546238990),(1102,381),(1103,4462645149058349939759838223540364),(1104,3481959),(1105,1540294300586926102),(1106,8855477612254001168582),(1107,3023183),(1108,3547423),(1109,58830046847058),(1110,41875550224941885146564326238527291406),(1111,37480722275698114281439266),(1112,1139531116342124698),(1113,544756488992145071750031548561),(1114,2482463),(1115,1080949679992578107),(1116,2028466291749516060051783729364998),(1117,10551947470165694996494),(1118,11142315338119512449038),(1119,747772004608634805139475251214),(1120,1558304301117038618),(1121,1414190210337841178),(1122,1094477525801844870),(1123,517964540790104090),(1124,12765664862997775466522),(1125,1139543212648366288),(1126,1139543762806776013),(1127,8412728728488691105946),(1128,2028478672963555933725056765018140),(1129,1044962122311065775),(1130,16107430000),(1131,119860459298963),(1132,3514721),(1133,8892393620598714802388),(1134,3481935),(1135,1094495670428213395),(1136,2744623),(1137,1288047087694594065),(1138,1139543211641249949),(1139,91282533294900588231122958),(1140,1062978719844090065),(1141,2580767),(1142,707150362641645626),(1143,369),(1144,1932092074401251350),(1145,8854941604723439501356),(1146,129660504260977257531785230),(1147,1139536065151606984),(1148,1585335794821455904),(1149,564563830191873523129261367439),(1150,1085494517749383337),(1151,16980418780),(1152,3449175),(1153,12765709907790410276893),(1154,1139536064883155144),(1155,139104463192284),(1156,3416445),(1157,16980418748),(1158,1094504467595583658),(1159,1085492868750647441),(1160,436893149286678560),(1161,34154737214013565804191761),(1162,1139543210634641553),(1163,66496823744058005826723980),(1164,138550948626493),(1165,1072086299601816100144589045791),(1166,1035930179346415677),(1167,1139539913509396685),(1168,1139539913106481325),(1169,14831853600),(1170,8634112177563386011744),(1171,66196252509633430609363084),(1172,25840670990362),(1173,12618554831199376433222),(1174,1085497268004847784),(1175,8486340030308973068315),(1176,1139536065151049873),(1177,16174882992),(1178,1657454962584379453),(1179,94905289007684416478355482),(1180,11142315338119445266446),(1181,335),(1182,68726725247035),(1183,10805018672),(1184,17780452848009836216964170560007520274),(1185,1134993975368638494),(1186,15053052125886106181698),(1187,129207784136843),(1188,129207784038539),(1189,1139543212648317098),(1190,5839044630),(1191,123709354016928),(1192,1139544862318485724),(1193,11585037196439035527179),(1194,16443654324),(1195,797232803033186448),(1196,32644945066126123295170586),(1197,139104060407989),(1198,3080293),(1199,3416427),(1200,6912925718),(1201,76473487400253688703828142),(1202,117277610869219154427379729),(1203,1085497268072218825),(1204,132506722107441),(1205,56826525286096902824425371630515077126),(1206,9003105606939157643476),(1207,131953073455153),(1208,131951059410991),(1209,8855419042361449373723),(1210,1094495120404332698),(1211,8412710711340798935190),(1212,3449191),(1213,1026944424931451080),(1214,4132561623150680703010),(1215,68916926097736737762754708),(1216,15302631633),(1217,1035946125889290374),(1218,120410617782426),(1219,8892393619499203035336),(1220,508966138500882464),(1221,125359426822348),(1222,1013430876397363357),(1223,203417369329699),(1224,1139543212312363181),(1225,71635164107590728847581198),(1226,1085492869623087313),(1227,1135040711928479954),(1228,123709823721632),(1229,990912328639144093),(1230,16241778802),(1231,123709823778849),(1232,517249969260297448407461202620828797698114),(1233,31738103172507354574192674),(1234,1540414696841625607),(1235,133605831123122),(1236,1094498968963555482),(1237,4132561623150680743970),(1238,118211594494102),(1239,1139543212648169641),(1240,6973675491067398676618),(1241,856711332602670283501880361034),(1242,1135039612953878729),(1243,1094504467595583690),(1244,247615514018863101733507317766),(1245,1026919682966642856),(1246,1099011915513651410),(1247,1053963273782313164),(1248,1657439569421631505),(1249,7505387856700126030729720984199195),(1250,1139534414742790297),(1251,9335142501614775705753),(1252,130306826453197),(1253,9335047916672053362721),(1254,1288125153087315990),(1255,120402764980251),(1256,123155906756641),(1257,125359426732185),(1258,37783101318067909449760802),(1259,8080367511959551344662),(1260,708177871660773688811612012558),(1261,100065222057999),(1262,1099011914909311159),(1263,806238351946498182),(1264,1585329197751697440),(1265,343),(1266,76472675437228434505547921),(1267,1085494518957400233),(1268,193520556646432),(1269,188030649163863),(1270,68725987041312),(1271,8966203116535453663366),(1272,1139543762806726861),(1273,626471715514104891236194934944),(1274,1058470170803470504),(1275,76472823218374094898806817),(1276,72846045736993517473046677),(1277,1139534414742806685),(1278,255045873673460613462607675402),(1279,1414199006430904346),(1280,309515236545922659105995464738),(1281,508963388580306958),(1282,11585118260681968443421),(1283,3514711),(1284,1414162721943052317),(1285,8670987639222433071242),(1286,76473450479740095230066868),(1287,12765628834200420835359),(1288,9335151511563212128465),(1289,1540294300586926150),(1290,8043618172539877081231),(1291,1504264404458881038),(1292,76171292811814382176207058),(1293,1842040973782655010),(1294,8966176093294126874824),(1295,128657491845263),(1296,33853612518726032263757840),(1297,1044962122311319752),(1298,67707963312575267686416417),(1299,1139543762471190740),(1300,1044962120432017577),(1301,8412701696994047139994),(1302,626470506219350394582536347824),(1303,3984978658962830868494),(1304,76171292834334579537576138),(1305,76473487373228242582012104),(1306,1085491220019650705),(1307,123708816728209),(1308,1139543212648300758),(1309,1080950781651591198),(1310,810742502202146832),(1311,17594266632209),(1312,1711436585595797564),(1313,7932807100959110078600),(1314,1842034376712790050),(1315,1080950779504091151),(1316,64987511238522682488291475),(1317,1139543212648267957),(1318,1085494518957662409),(1319,118211594018951),(1320,125359158288584),(1321,837768498281513018),(1322,1062978719844114637),(1323,7383693401798483610300883088785451),(1324,1139543212648333516),(1325,15034138829),(1326,128108138774740),(1327,132506990485703),(1328,13873572903074627633224),(1329,851282596369686674),(1330,188023401275474),(1331,1139536064882999453),(1332,1103507265045233832),(1333,100067639132328),(1334,8892393619499001766096),(1335,309515236066230751995881824290),(1336,188030649032726),(1337,1540357528612429906),(1338,123323420671525002857168928),(1339,131953610006631),(1340,133055538421906),(1341,3911160130530284232714),(1342,27649802344),(1343,13208386729564038815782),(1344,5903674262249538740366),(1345,94904883147789597610991658),(1346,8412728727936787808413),(1347,1139544312226742453),(1348,8412728727938197094553),(1349,1026944424528289937),(1350,963152109616575732607795412998),(1351,68727195009053),(1352,16108036273),(1353,1504261105521393678),(1354,73451099037217024275710150),(1355,819742553893200006),(1356,1094503917571096746),(1357,138550680191037),(1358,132505983910064),(1359,8043618172539943247899),(1360,1139534415615557660),(1361,123615100291544634567647238),(1362,1747451634289860642),(1363,819734299166367770),(1364,1026944424931295389),(1365,1819509228327788578),(1366,8117414157133615882380),(1367,100065222598737),(1368,16309305557),(1369,72846045714490915384860847),(1370,133606435250389),(1371,513465338672078892),(1372,1044962122311000233),(1373,1630361895557619754),(1374,8670987648019666911370),(1375,481918149437284378),(1376,73451135930705171694969046),(1377,1135007168165797920),(1378,8043744303020015943879),(1379,9335079442422691332250),(1380,1360178899908419598),(1381,224308023345251),(1382,837769592356200475),(1383,1008921229120831632),(1384,119860794843274),(1385,98416425255046),(1386,8966135548799832473746),(1387,100065222074399),(1388,981863889644036127),(1389,1094498968963571890),(1390,73450582456316567458594962),(1391,8523413684433464967302),(1392,981886985562218523),(1393,8412701704141543784598),(1394,15033688160),(1395,8855473070166768517153),(1396,1080950782457413665),(1397,127008760782983),(1398,1085492868750606512),(1399,66498483964537087903039633),(1400,1139531115805270173),(1402,8707921672960638042284),(1403,129207784546474),(1404,86871082655759),(1405,1657386792259026961),(1406,25840670990358),(1408,8855274911783164182555),(1409,16175112368),(1410,67707520536664406315245599),(1411,1135033558256771143),(1412,11031450212346624032774),(1414,1080990919329906854),(1415,1035914781552861214),(1416,1035951067181662289),(1417,810742502202261534),(1418,1040455773099180166),(1419,1094503917571063974),(1420,1094503917638443174),(1421,8892375604000980631728),(1423,50032745693198),(1424,1504261105521393734),(1426,8966153565944704819334),(1428,1035927977571737699),(1429,215507366371334),(1430,990912328102027403),(1431,1657386792527913008),(1432,1657386792527913007),(1433,8892141388778314014750),(1434,13355929156955920621615),(1437,594282251772298576948570202283),(1438,9298240006267967209642),(1440,6678442016945168629896),(1441,13651113095330339184727),(1442,1026944424931418269),(1443,124806650757288),(1444,1026919682631073959),(1445,1035914782559707169),(1446,128656887865482),(1447,1099011914909573335),(1448,123615100178952994481725446),(1449,990912328102273181),(1451,3689556004516642701318),(1453,1612345298024849446),(1454,930968692754622515673381224482),(1456,1094495120404078731),(1457,76472675473257231524511897),(1460,8486484121854260568154),(1461,1008926170479853643),(1462,1053944579600277547),(1463,1008908577286864928),(1464,1008905284121591904),(1466,1558304301049856026),(1469,1035926881885814886),(1470,8966144560948835467414),(1471,1094502817254269082),(1473,1008893184392421391),(1474,1441214007192444960),(1475,41875225666782005104206695762565955729),(1477,134704537338008),(1478,1504258906229702670),(1480,8855491099955487432747),(1481,122408351372412926619615298),(1482,123315045737123898500644930),(1485,1044962122311319761),(1486,123624471422195408778313760),(1487,6125540270296214944489640691056674),(1488,114861530230040104903606320),(1489,8782535928374583770026730609524770),(1490,747746615026334872448526532642),(1492,117570471193471488694116358),(1494,1085496717511073962),(1495,1026944420635943057),(1497,8966135553199758000274),(1499,1085497266528452713),(1502,76473487341701395519897753),(1506,139102986346675),(1507,1139543212648267893),(1509,626470506329994810984576155804),(1511,13356465085861937504303),(1513,708177872841491411418101317646),(1514,122406174417886809864421391),(1516,950361788171845811),(1518,1139543212648169648),(1519,837756396002205711),(1520,1085491220019675281),(1521,8966176092744169717964),(1523,86444025958170453308989472),(1525,8966176092743229816966),(1527,94904883147790148037869610),(1528,1080990361923018823),(1529,100953201982011244282241055),(1531,91280651690902605491527694),(1532,9335147005214604058805),(1533,1085497268072161425),(1534,9298140900131283918875),(1535,123159061266584),(1536,1022435325195247754),(1537,9298212957725321977899),(1539,1058470170803527819),(1540,8265109735504090431638),(1541,1080950778497736734),(1545,1040455771018895529),(1546,131953677172766),(1547,8301998717852187885720),(1548,940900323176949431902373642298),(1551,8892357587952867737753),(1552,12322934004626560786446),(1553,1139534415481405600),(1555,5792966772361025167496),(1557,8966176091094701007063),(1558,1094495670428688586),(1565,5829828728713110102049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c29988f51131 0x13244cc083069a 0xaec38548f592ea 0x1459249758226) (w 0x85e2af821695e7 0x1ca41a289d30e25 0x2bfe26c84168abf 0x2c2e40684d11015)) (q (w 0x263258ecb290fed 0x19e41ca498d9552 0x2c961f18a4e9647 0x25ea593c93b1719) (w 0x29541dc4b29884e 0x264c2a043b98aae 0x5e43c945418a76 0x2b5c3bf472f8e5e))) (q (q (w 0x1c4c39487849327 0x2f8a52ac1790e53 0xdec2264ad7956a 0xcf41f183bd159e) (w 0x2240738170877b 0x354142815881cf 0x15fa06ac00900be 0x1c4105428591de)) (q (w 0x4f42284071848a 0x2d0c413413d8902 0x13a4271883710ba 0x209e56c878689c7) (w 0xa143c88b4b1105 0x5f442648ef848e 0x137a477c8ef0f26 0x1b8c4284ad980e2)))) (q (q (q (w 0x56259bc805109a 0x19603282270702 0x180a113c1750ed9 0x89c3c646098c12) (w 0x2cc41cf86aa844f 0x1dbc5738773171a 0x1d8c3ac89b7130e 0x22e2355c5c30bf2)) (q (w 0xd3408d814f134a 0x1aac3b8868f1182 0x281c34384af0492 0x89c04185330cf2) (w 0x10c421387590ed6 0xf0436d468f8c06 0x12fc2b986a68d57 0x174a45cc4b90d46))) (q (q (w 0x1d643b585731436 0x174c107857c8ae7 0x14745ca857313aa 0x1d8c3ac876b0b8e) (w 0x1bbc36c84670b5a 0x83e3b484b90dfa 0x83c25c88b914f9 0x223a107c5ad0ed2)) (q (w 0xf143b387650952 0x134c34183c1078e 0x153c4ea85f70d6a 0x1d643b5876d0d4e) (w 0x16b439987710ec6 0x16b434c85c70e6a 0x1cce25c86ee8ae7 0x10da2b9c20f0ae6))))) (q (q (q (q (w 0x1c5412780f90b9e 0x12e436c8173032e 0x13344e087148ecb 0x115c2e7876d0bbe) (w 0x173e3b284b90db2 0x1d9c3b2c46113a9 0x274c21085c70d3e 0x173c35b85d30ee2)) (q (w 0x163c3b187590eda 0x15cc25c86fd0dde 0x83e39a85ad041e 0x62c093808502e1) (w 0x141406084188ae7 0x1a0a2e7c5a30b4e 0x26e435985b109a6 0x16c61a7834d0be6))) (q (q (w 0x1ef23b3c8a715f5 0x229e0ce81a11576 0x15de2ba85770d11 0x22aa45cc5b31289) (w 0x307a455c4610786 0x178a4d2c27312f6 0x1992165c2cb0aca 0x15b43348459073a)) (q (w 0x26e629988d91036 0x128a4e0ca9d0999 0x177c4a785890702 0x1e1449881971512) (w 0x91443887310776 0x1f8c42f8241048e 0x246c3ca44a38ea6 0x1f143fd84a305be)))) (q (q (q (w 0x137c3f1885d103e 0x2c422144a38492 0x14cc34381170c3a 0x7940698a5c8f2b) (w 0x2d04030882b006e 0x128c01880270152 0x227a0f2c7530322 0x794053482b8322)) (q (w 0x64406681030d62 0xfc418541e58ea6 0x414555803b0cc6 0x1fec415805f03ca) (w 0x35c42f88b3111e 0x207c105824115fa 0x41c42e87c509be 0x17ec3f1808302d6))) (q (q (w 0xe641cb87530322 0x128422b8669073a 0x92429988d9109e 0x17cc55541e58946) (w 0x42c056814f003a 0x1d4e49184528d63 0x43c42086b1068e 0x5ac08381e50eea)) (q (w 0x19e40418afd0416 0x1f1429984df0bf6 0x213c3f1885d103e 0x2b620f2c4a30492) (w 0x1f8c42e881f0f8a 0x21ec0f287310492 0xdbc45741e5933a 0x128e47588208493)))))) (q (q (q (q (q (w 0x230c0fc80af1611 0x2542151c2a30542 0x19341db45db8bb6 0x1ac621a838e876f) (w 0xd4e1e580d906a5 0x8aa398c3b717b9 0xe4a3bac2ff0ac6 0x4740b743938ece)) (q (w 0x114c1a389c28ecf 0x41c458848b0782 0xb7459880128f8b 0x150c25c873d0db2) (w 0x1fee16e873c8fc7 0x286c34c88b90509 0x1ce415b85e30eaa 0x91c28b87490e82))) (q (q (w 0x1cdc0bc8712903f 0x133416f83b11057 0x195c40f82ed02e6 0x4c123873d09be) (w 0x106c3a587e30ff6 0x1d343a58c2b009a 0x207e2d686988fc7 0x1d2c0f28a330eaa)) (q (w 0x1d3420d841f0fc6 0x26542ac8a6c8fc7 0x1d2c4c587e30ea2 0xf8457a47e38836) (w 0x136448682150472 0x1ccc2e342158ab2 0x28cc3aa85ad0473 0x145420f821503ca)))) (q (q (q (w 0x262c2ac85890966 0x1f8c3a5841b132a 0x189c54781e4842b 0x25ec1c087550e6a) (w 0x1d2c22b88f71552 0xf1c30f87e08967 0x16b410989d50be2 0x1a9c2308a6e878f)) (q (w 0x1d243a08739078e 0xf1e28e849b0dca 0xf1c2ea87650ba5 0x1bf42d687410e72) (w 0x133c12843c78972 0xf0420a859504a3 0x171c1e387450952 0x12e424d86ef0dca))) (q (q (w 0x262c1b281e50b5a 0x1f8c279852b0e96 0x28621e3c2150ea2 0x17241e38a95082a) (w 0x1f8c20d841f0e96 0x1fec1024215842a 0x243410b835b0552 0x15742f184d90a76)) (q (w 0x106c10a87551466 0x1d2c4c587e30966 0xf8c2cc4215883e 0x1d442a188da878f) (w 0x171c35b85d30a2a 0xf1c0f244a98e96 0x106c25485ab0b5a 0x107c3a5897b0e7e))))) (q (q (q (q (w 0x1bf437784df0bfa 0x8543a783e10972 0xf1e1f0873f057a 0x107c37583e3158d) (w 0x12ce3fd80128953 0x10dc389453b957e 0x150c2b18a8b0ea2 0xadc15d85e30e6a)) (q (w 0x262c25c86d90a76 0x8541f0873f0e9e 0x12a4083841f12f6 0xf1e3a583c70eaa) (w 0x170c18688dd1641 0x12a62b883a5114a 0xb7416f8be70e75 0x14ee26f88a90e7a))) (q (q (w 0x1c4c03986d70e6d 0x13341cb83b10722 0x170c46e853b02e6 0xd341f0873f0836) (w 0x8543a783c70e8a 0x14ee20f874b11ee 0x20bc39a8a8b0e25 0x1d3c3a581f10a4a)) (q (w 0x12ce25982bd042a 0xf1c3a283e10e7e 0x1f740b9853b0eaa 0xb0435745258e96) (w 0x13439a81e50b33 0x1d2c29284571552 0xf1c1f0873f083e 0x622292c53b0eaa)))) (q (q (q (w 0x1c4c2e184a90d96 0x151431d87351516 0x14ec3aa85250ea2 0x1cfc1e38745069a) (w 0x1d3c20f874b07c2 0x16b435b4189842a 0x19945228b2e878f 0x1a641cf86d90b66)) (q (w 0x1ce42a2866f0972 0x262c1b287490e82 0x145c10a874f0e96 0x1a62254c1890e9a) (w 0x28dc09745258b56 0x1b144ee831d0e26 0x1a6436c873d0b56 0x12a43aa88f70972))) (q (q (w 0x136c3a5898b083e 0x1d343a88517042a 0x291449f44a98312 0xad433282b7099a) (w 0xc4447b84910ad6 0x16b42d7868d0eaa 0x126c34c89790b56 0x107c3a487410e72)) (q (w 0x1d443a5898b06ca 0x1d3425481e509a2 0xad610a874f0312 0x17dc2a381ed0a61) (w 0x1b2c34683110cca 0x1a642e189790b5e 0x134415a873f0936 0x1ce43a884a903ca))))))) (q (q (q (q (q (q (w 0x262c1b287490e82 0x1d3410a874f0e96 0xfcc2ea42b58312 0x171c15f89a3057a) (w 0x12e434186ef0dfa 0x13443ba87550b5a 0xd943a0873903ca 0x150c53643118e9a)) (q (w 0x106c4ca82bd0ba6 0x12e437e874b056a 0x12ca20fc1890e7e 0x1d1402687dd02e6) (w 0x1d5420f85ab169e 0x265439f831109b6 0x1d3c0c482b50836 0x1dd43a5898b042a))) (q (q (w 0xad44ca81891316 0x6261f0874b0836 0x2c8210ac4390721 0xbac2bf42b59276) (w 0xf8612387a28623 0x155c32c87c30859 0x1cdc25887128837 0x107e0b989fb032a)) (q (w 0x1d0439c87951281 0x44c1a681730e92 0x1cda248c2b70e6a 0x2564009849105c2) (w 0x1f0c2f08543056e 0x62420d874f069a 0x107c3a287350226 0x23dc1fc83cf0e8a)))) (q (q (q (w 0x1d2c60b842d1716 0x232455b43cf8312 0x1a1c15082090886 0xaec4ba80f90bfa) (w 0x1cd408984df0a66 0x1d0c3a48173083e 0xa863a2834d0312 0x107e46086910a4d)) (q (w 0x115c24a87350226 0x1d3c3a282a1099a 0x1cec2a18bce8543 0x1d3416e8967112a) (w 0x281c365873d14ca 0x26fc1e085330b86 0xbfc1a082a108fe 0x1d0c20d874f079e))) (q (q (w 0x792150c7510312 0x12f422043cf962e 0x116c3d4441b871e 0x1ac425f449188b2) (w 0xd3428183488953 0x1ea430f80b5072a 0x12a41ce8399097a 0x170c34388d91142)) (q (w 0xc541e183c90a66 0x20b420180d4816b 0x150c49e40d5824e 0x12a656d81e48807) (w 0x29a2258c47f1029 0x11fc22844b389e2 0x12fe2d481e4897b 0x79218dc31b03c9))))) (q (q (q (q (w 0x20c3b345038c4e 0x15ae0398c208a77 0x3e22d4caf303c9 0x16ce40788b715d2) (w 0x177a1cfc39f0621 0x30c1138295852a 0x10c43018627884e 0x1b6428e839e8c77)) (q (w 0x15345d0439f8972 0x1aec23082eb0a9b 0x1b6437e839f05ce 0x1d643b1876b0972) (w 0x2a2428c817515d2 0x18ec49883b10a92 0x30c1138173084a 0xa522a4c6030862))) (q (q (w 0x1a3c009429584e6 0xd941c0858904b2 0x177c22b8a5113a6 0x1ddc28c838d04e6) (w 0x5d449889a50842 0x10c411381730c76 0x30c30185490776 0x15260bc872a84e7)) (q (w 0x2a9a31dc2110aa1 0x16b4341466f95c2 0x4744ff468f8792 0x46c1a784428d63) (w 0xd4e08b83528d77 0x1b5e407868d1015 0x9f21f1c3e303c9 0x9b40f2427d8b1e)))) (q (q (q (w 0x9be13781e484db 0x792138c27103c9 0x16940f245b98b72 0x168e2d181e48b4b) (w 0x7922d3c5a703c9 0x163c2e044d989b2 0x1bae46281e48b83 0x79226bc58f09ad)) (q (w 0x16740f245a18b42 0xfbe2c783ee8b3b 0x7922dbc5b703c9 0x163c1f643dd87ba) (w 0xfa61f481e487db 0x9ea1f3c3e703c9 0x9d40f2427b8b1e 0x13762c784dc84eb))) (q (q (w 0x792399c58f12a9 0x265c0f2473b9352 0x1c1e38381e48e83 0x792246c48d03c9) (w 0x163c51347439432 0x1d9644681e48ec7 0x7923b3c7b503c9 0x1b7c0f24775934e)) (q (w 0x1ed64db81e48dbf 0x1a723aec58f0eb9 0x25b40f2469d8b1e 0x1a7e2c7869e8f87) (w 0x1f6a3f0c58f120d 0x2a540f247db8b1e 0x1fee55881e48fc7 0x79240acab503c9)))))) (q (q (q (q (q (w 0x2b740f2482f91be 0x213e51881e49083 0x7922dfc58f0b7d 0x28740f2485d90f2) (w 0x21c65a781e490bf 0x79237ac58f0de9 0x2d840f2487995aa 0x22365bf81e490f7)) (q (w 0x2ef244fcb7d03c9 0x2fe40f248a18b1e 0xc7618e81e4915f 0x79245ccbb303c9) (w 0x26f40f248c19532 0x236e61581e4918b 0x7920edc1db03c9 0x163c4b143bf877e))) (q (q (w 0x23ae2c789f091bf 0x7920ebc58f03ad 0x105c0f2490793de 0x13602681e4882f) (w 0x7920a2c14503c9 0x17fc0f2490d985a 0x23362c788cc8bff 0x7923ddc7bb03c9)) (q (w 0xac40f2491b9632 0x24f62c78a788563 0x79249fc58f13e5 0x163c4e345098a12) (w 0x188631081e4929f 0x792322c64503c9 0xe0c0f248f591ea 0x9de13b81e48707)))) (q (q (q (w 0x79238cc71903c9 0x173c0f2495595fe 0x258e56b81e48b9f 0x4f2271c58f09c5) (w 0xef40f2413d8b1e 0x163e59281e4877b 0x7924b3cbeb03c9 0x2a1c0f2496d9582)) (q (w 0x265e59485de83cb 0x249a45bc8b7101d 0x134455d49278322 0x107e232841e933b) (w 0x94e12b82530015 0x1df20adc05902b5 0x6f42f185e10ac6 0x170c268865484af))) (q (q (w 0x118c5b4853088cb 0x200a32ac5c30d96 0x5040ac446388c6 0x145c53f477d955a) (w 0x19ce1d486729347 0x1fba4d3c3d50ff1 0x26de3fc89a987aa 0x20124dec3a11221)) (q (w 0x5ba4e1c80f07aa 0xb6c3bf49c780fe 0x10843f7417782ee 0x23ac22349d58e7a) (w 0x1ff43f683d50ff2 0x1fcc2b6846f08be 0x27543af81770ebe 0x19cc47587f893bb))))) (q (q (q (q (w 0x19a422f84690fda 0x1e743f887110ada 0x1d7c0c187e70fd2 0x27763fe89d513ba) (w 0x1dea4f7c7f3088d 0x27bc4ee875f0306 0x27c6210818893bb 0x2ffa4eec9dd13a9)) (q (w 0x11bc2cc49f385fe 0x26fc1fc875c8b33 0x277452d8a3913f7 0x117c3f684570976) (w 0x21d441187f90ebe 0x15b222fc75f0306 0x117e22f875f0306 0x1c720bbc1770fcd))) (q (q (w 0x150c21b48759262 0x1c7446687e10ff2 0x109c4e9893111ee 0x233625c86d90fe6) (w 0x117e39e845f0fde 0x1a7622683f90d39 0x11c43868b5d0ff1 0xb1c52085d308ae)) (q (w 0x1e7439e8425031e 0x1bf43af87f30fd2 0x1ff42d684b90dde 0xebc2c6470d88be) (w 0x9042ba85430ff2 0x145416384c30ba6 0x1c343bf873d13a6 0x1dec2cc8176875f)))) (q (q (q (w 0x5de22f87fd0ebe 0x1fba261c18f0e79 0x16b42e38177075e 0x1ff425c86ef0dfa) (w 0x5de3f9875f08be 0x17a45d4895309a5 0x153c53043af8c3e 0x174c1d786bd0be2)) (q (w 0xb141e343af857a 0x198430d84d314c2 0xebc133863f0cbe 0xcbc36d868309ea) (w 0x1fa43ce87f10816 0x17f424d86e50dfa 0x12e437785c709be 0xebe06c80db0b5a))) (q (q (w 0x1fe43f382bd0d6d 0xf043c2899b0fee 0x1fcc495840d0d3e 0x286c357440b8fd6) (w 0x103c1e2866511a2 0x102c19783af1146 0x274c3f58aa906ca 0x1e743f88421084e)) (q (w 0x5dc0a187f30fd2 0x14cc503877f0976 0x16b425c86ef0b8e 0x2a4c3f6432f8e7a) (w 0x1fdc4ed83970cf2 0x24c44e285331142 0x1ff439e8193129e 0x5dc3f9877f065e)))))))) (q (q (q (q (q (q (q (w 0x10f423082fc865f 0x2bc06e85b10c0a 0x228c50986db003a 0x1fa43ce87f10792) (w 0xd9421087eb02be 0x14cc3438a0713a6 0x147434c849b0dca 0x23343fe85ad0b8e)) (q (w 0x1e143fc84b90dde 0xebe3f9832f02ee 0x113c0aa80bd07d9 0xdfc1d787ed0252) (w 0x1094554898d06e6 0x1fcc210842713a6 0xcbe0bb832f031a 0x6360c681290d91))) (q (q (w 0x1cf21d7c9e31145 0x9045db432f865e 0x5f407c85c70ff2 0xb343fe85ad078e) (w 0x1fdc0ac86ef056e 0xd5c1bb83790972 0x108c2448a2b06e6 0xcbc3f787f3111e)) (q (w 0x102e39e81770266 0x10a406683430209 0x35c4cd83f907da 0x1fbc2b689d708ae) (w 0x1fac0bb8133065e 0x1cf419787ef02fa 0x114464440b8816 0x12442f4811b02d6)))) (q (q (q (w 0x36c334856d065a 0x1a1c2fd83af01b2 0x24ac0be80458a66 0x1fc43f58533140e) (w 0xcbc3f787e90f3a 0x1fba214c7ed0efe 0x117e197843d82fa 0x1fe227ac1030141)) (q (w 0x1ff422b87db1046 0x236422f89ed0ada 0x1fcc214888f0a66 0x1fb43bf832f0fde) (w 0x102e3bf840b0e7a 0x5f422b832f0e09 0x10a63bf832f0fde 0x199222fc32f136d))) (q (q (w 0xea61d48673173a 0x4742c987c50fd9 0x7b415c870b053e 0x1fe44a887f705f2) (w 0x16bc2d687fd0752 0x1e743f885c70b56 0x19443f381770fd2 0x17f424d86e50dde)) (q (w 0xdb42e186cb09be 0x12e435186f10ada 0xcbc3f7877f02fa 0x1a0c4658b1c85f3) (w 0x29841f987fd09e6 0x17dc35f8665172a 0x1fa43ce87f10c2e 0x12e4377832f0fde))))) (q (q (q (q (w 0x25a4176451d8ae2 0x171422f851d0572 0xdb417c85150662 0x5f4378856d072e) (w 0x1fbc25c86510d46 0x102c3f3877f065e 0x21d43f742f98852 0x102e3f9818302fe)) (q (w 0x6143f7445f8e7a 0x147622f875f092a 0x51e0738089028d 0x5c4050805f01d1) (w 0x24cc12088bc8aeb 0xe843fc8a590fee 0xb843e6857500d2 0x137c31c8147152e))) (q (q (w 0xb6c3f3898110ee 0x12543f7849908ae 0x51e3f98a670076 0x125428e871d091e) (w 0x5cc39e845f0ebe 0x1fcc498848e88bf 0x2a5c48b879e8a3b 0x26604c80850112)) (q (w 0x26604c80ff02e1 0x1fcc04c814b0f31 0x3fe07481048133 0x3fa04cc099105a) (w 0x2842ba805f0292 0x309c3cf40998132 0x264042808901d2 0x27945b18a6a8133)))) (q (q (q (w 0x2640188039152e 0x117c0b9851d01ff 0x1474205875e8a3b 0x14764c9840b8e7a) (w 0x1ed43e680750d49 0x145c33c87f505c2 0x93c3f682850a66 0x274c3fc8af106fa)) (q (w 0x10941cb887f065e 0x1fbc39e84cd0f0a 0x5cc3f9851d030a 0x117e205871d08be) (w 0x1c7422f817f0ebd 0x1ed43fa440b8816 0x1f9c19785fe88bf 0x265c3f687fd05b6))) (q (q (w 0x102c0ba877f0e7a 0x60c3f7817f0e3a 0x123a0bfc7f30ebe 0x5cc0c1c10501d2) (w 0x5242ba848e8a3b 0x18c02f89d30a3a 0x5fc0b987f30142 0x1e7c073848e8a3b)) (q (w 0x17c0b98149019a 0x17c0b9818302fe 0x1fcc1bf89d302fe 0x123c41680e881cf) (w 0x5cc3f981051302 0xb6c16a418382fe 0x26040ac4575843a 0x164e0bf81730fe6)))))) (q (q (q (q (q (w 0xc2c3fb837d0331 0xb8422e833d0bd6 0x49c09487ed15a2 0xb6c3f382bd0b26) (w 0x243c3fc848f0aea 0x1fbc0c180d301a2 0x39c04f8241175e 0x5cc3f9851d072e)) (q (w 0x39e0bf840b0ffa 0x49e04280890f3d 0x2fc247875b13a5 0x5fc3f980e90f3e) (w 0x39c0b98105004a 0x55421488f481d3 0x17c02b805301fa 0x940748009010a))) (q (q (w 0x39c0bf8173020a 0x1fcc5d7848e804b 0x94066812702fe 0x552012c17f01ce) (w 0x87416a4053809a 0x1e7c1ac838481cf 0x34c06682230616 0x11740aa81590fda)) (q (w 0x1ff40b987f308ae 0x14a074c17f0816 0x3ac093889f019a 0x1fcc15b86af091e) (w 0x5fc20587fd02e6 0x1e7c02a806480a7 0x54c06980cd0616 0x1960bf81730fe6)))) (q (q (q (w 0x14e4bf805314b5 0x49c07080cd02aa 0x1fcc0748065091e 0x1963f7817f02e6) (w 0x123c09380e100a5 0x34427d815508ae 0x5cc3f9806514d6 0x2a5c247405382fe)) (q (w 0xc401d817f00a6 0x25404d809d0072 0x5fc3f98baf004a 0x1fcc5d7817e80a7) (w 0x2a5c080817080cb 0xc40bf8173091e 0x960328053004a 0xa143fb851708bd))) (q (q (w 0xe5c127837d0d9a 0xcbc4e9842510fe 0x1fbc3c284cd0ff2 0x1ff40b987f3030a) (w 0x9438e817f0816 0x61443487ee80a7 0x9438e817f0fe6 0x18e426f402580a6)) (q (w 0x1963f9898c80a7 0x168a012c0250e79 0x2ebc39e40958782 0x26645c5409d8fe6) (w 0x1d417087cc81a7 0x1fd43da86a480eb 0x14cc501867901c3 0xdf403a818d0fda))))) (q (q (q (q (w 0x1fe43f5839706e6 0x109c3c2842100ca 0x1fcc197873d13a6 0x382032c09d0e3a) (w 0x120402640759406 0x19bc08386c881c3 0x1c7401287f3147e 0x3a6032877f013a)) (q (w 0x3a407ec1930e79 0x21fc1be807481d3 0x1e1426687f9072e 0x10843f584250e3a) (w 0x170c46e877f13b6 0x1fcc54287ed13a6 0x274032832f01d2 0x49e3f9878480eb))) (q (q (w 0x1a941c88347109d 0x170c59388dd0fea 0x276c07083a50fd6 0x125424981270ff2) (w 0x1c74032877f00ea 0x1fcc54287ed013a 0x3f439e832f01d2 0x1d655085e480cb)) (q (w 0x1bfa04ec1bf0a69 0x90407c40e194be 0x5d4087892881fb 0xe3406b83ae821f) (w 0xec0f28a43184e 0x9c42d34127859e 0x176425a83c10792 0x272c22b81270aae)))) (q (q (q (w 0x299c447838d0916 0x12644e883450126 0x96c03080a8824f 0x3412e883080c3) (w 0x243c01d812700c2 0xd1404989d114ce 0x36301849702e6 0x16e4402826f0b4d)) (q (w 0x1a1c24184af023a 0x9745b88533140e 0x108c2b0838d1266 0xec030817d0cb2) (w 0x27444e5830b121e 0x3422b8173068a 0x180c24c848b092e 0xf0c05a806e801b))) (q (q (w 0x129437783990792 0x14cc25c88770cf2 0x15c42e482590026 0x1e243bc87830f16) (w 0x19641a2832b0f0e 0x24cc4e88423071a 0x1264185848b08ae 0x24c0068603092e)) (q (w 0x1be16f8024801b 0x242a05ac3430141 0x12f44fb4127856e 0x105c060889e82ff) (w 0x27ba060c8410952 0x26120c1c3e3130a 0x1d0423e89c9055a 0x1fec25483e31316))))))) (q (q (q (q (q (q (w 0x12a41588870830b 0x1d020c6c7f30182 0x25da0ccc76707c6 0x128424386ad02d2) (w 0x1dfc0c287ef0332 0x3041f180250272 0x60c08384570fe6 0x261c3fc4139831a)) (q (w 0x1fbc48883970742 0xc9426d88db0a6e 0x9420c830d0642 0xd1c09c83e30fe6) (w 0x18743bf4169921a 0x5a406b802501ee 0x5a61f18451020e 0x16143fc89bd13a9))) (q (q (w 0xc2c4e483290a0a 0xc3419b840110fe 0x2fc06284190b4e 0xd1c02d81690f3e) (w 0x1fcc012890d08a2 0x15b205fc13907c6 0x22443f78457004a 0x1c7205fc7f3017e)) (q (w 0x1944cb875f1226 0x19a2062c7f3004a 0x5aa09cc3a1004a 0x19fc03c85e70c1a) (w 0x19943d48aa30bea 0xc2a0b4c0d901b6 0x147c2ab86df01c2 0x1fcc4b640e189b2)))) (q (q (q (w 0xe640b44183817e 0x1e743f8866913d2 0x1fac21980250fd2 0x5a629988d9017e) (w 0x5a425083f314c9 0x281c05f87eb004a 0x60c3fa853311b2 0x4e63f381390ff2)) (q (w 0x178c07089911795 0x28120b4c55708fe 0x191c0b487fd0c7a 0x205c30582410496) (w 0x265c38e89db11c6 0x1cf43f980250fe2 0x43405f87eb01b2 0x5a63f380650ebe))) (q (q (w 0x1fbc0b480c50ff1 0x31639e87e70272 0x1e41c582a30af1 0x43416088211252) (w 0x1fbc45480650ebe 0xf5426f85f90c8e 0x1e743fe85c30a4e 0x4e63f380250fd2)) (q (w 0x11141f48a630bc9 0x16ac3da88c50b4a 0xe844c486890a86 0x4e43f184270fde) (w 0x14ac3f980250ff2 0x145426c80db0e7a 0x1fac18a87f50eca 0x4e6062830d017e))))) (q (q (q (q (w 0x12cc002840515bd 0xf743ba88c510f2 0x4e428f85210616 0x13641e7876503ba) (w 0x31418683150fea 0x31605f87eb0fe6 0x198c09cc6c314c1 0x119c44485c70662)) (q (w 0x15b424d866906da 0x1fa43f884f30b5a 0x5a619787ef004a 0x1a0a0c2c3970cd1) (w 0x13f20c6c3c507ee 0xf1a0ccc3310626 0x198c3618a611402 0x119c2d685c70662))) (q (q (w 0x1fbc3f4879d0fe2 0x1ff20f2c36d065e 0xf543fc88eb02d2 0x5a619787ef004a) (w 0x1fc45c985ad0271 0x29344fd424b8fd2 0x11dc1f8830b04df 0x13cc26b81690496)) (q (w 0x1fb43f987e90fe2 0x222422b81770286 0x1fe42b6836d0936 0x1fbc012866907aa) (w 0xe743344169865e 0xcbc3f7802502d2 0x296412587fc82d3 0x19a40b48889073a)))) (q (q (q (w 0x13cc219856d0936 0xcbc3f787f3004a 0x47c15241698ae2 0x6ac06e81ed04ca) (w 0x1fdc24886630c02 0x284c52c801d065a 0xea43f587f9075e 0x1e743f8873d111e)) (q (w 0x116433487f30fd2 0x191c24d890108b6 0x57c25c86510a4e 0x27b43fe82db0fce) (w 0x9419787ef0ada 0x114495411f8fda 0x11422387ea808b 0x126c480811f0efe))) (q (q (w 0x1fa43ce87f10fda 0xcbc3f787f3004a 0xbe40c88aae808b 0x19a40bb89ef0856) (w 0x47e19787ef004a 0x1fd4125c9eb08a1 0x1fac1ea87f902d2 0x15b422b87f3111e)) (q (w 0x2404012832f0fde 0x47c0bb81290936 0xbe2022c73d008a 0x5dc24c819101fe) (w 0x2abc022832f13e6 0xcbc3f780250cd2 0x13440f240ff8ffa 0xcc417e86810666)))))) (q (q (q (q (q (w 0x1fc433488890b8e 0x126c37287e906ca 0x27b42d6856d08ce 0x296c20480250fde) (w 0x29da08fc32f008a 0x47c3fb84d30a3e 0x1acc3408333099e 0x171c1988b9305fa)) (q (w 0x1fb423388890dca 0x27b42b6849b0cd2 0x1fc452d85ad0812 0xcbc3f780250fd2) (w 0x11607f804506ca 0x26da07fc27f04f5 0x11fc47f411f804a 0xaec03a886282d3))) (q (q (w 0x13c418182b7057a 0xeec51e407589de 0x6f412082450b1a 0x13bc27681bb036e) (w 0x15e20bbc24710b6 0x13ac29e41e5872e 0x7c43d1427b89de 0x1c2c0f3827b10ae)) (q (w 0x20e4404811d00ea 0x6dc0dd82df1626 0x29aa13dc2d7037a 0xa8e0dd81b7037a) (w 0xb7c3f9427b84f6 0xab616b87f2854b 0x3e2158c2dd0fe5 0x1d4158801302ee)))) (q (q (q (w 0x1ae20bbc2ad1012 0x103c310816104c6 0x2f4210861107da 0xb5c404822100ea) (w 0x5dc0b983090e96 0xa8c0de81b702d2 0x11441e0849b1202 0x6ec13d845300ce)) (q (w 0x19c16f878c80cf 0xb540ac40678546 0x5cc16f822705ae 0x6ec13d816902ee) (w 0x19e1518067037a 0x7a42f88a8d0b49 0x1c2c008826303de 0x20243db80750d72))) (q (q (w 0xc0c2758133025a 0x1384184830709e2 0x1d608388190f66 0x1d4099c2df044d) (w 0xac4009817704f6 0x4c411340758546 0x9ec0338075026e 0x4cc0bb406782ee)) (q (w 0x1d4240806680eb 0xb4a033c27b0546 0xb6c04940758916 0x4de16f80928267) (w 0x6f43108bd91051 0x16145598b0282d3 0x13bc27683070606 0x20c318417780ce))))) (q (q (q (q (w 0x1fcc16f80931626 0x90457a885703e2 0x19c27784eb1606 0x1f2c1568809057a) (w 0x4c0de81bb036e 0xa94049417782ee 0x2c0c120806701f2 0x1bb2049c177024e)) (q (w 0x13ac28681278382 0x24c42d824709da 0x6ac090883882ef 0x1db40e185e50916) (w 0x174437682b70572 0x5dc5bd86c70e22 0x13ac57a885703e2 0x1ecc27784e109e2))) (q (q (w 0x202403388471032 0x4c123862104c6 0x216c0dd81bd036e 0xb740b441218126) (w 0x1d447f41218242 0x1d60dd81bd1216 0x7c4268834d0a69 0x2c820b4c8390026)) (q (w 0xc341d0822f11c2 0x2154286850b0382 0x13b4275883902d2 0x24c42d8067108e) (w 0x215c03a801303e2 0x13bc27582b115ea 0x1d609088090376 0x1f2c090c6e30f45)))) (q (q (q (w 0x24c42d880900ea 0x4dc0de81b70376 0x4ca03ac2a300ce 0x211a03ac07500ce) (w 0x24c42d806707aa 0x1d6498806780ea 0x552049cc3b0f61 0x14ca028c05100b6)) (q (w 0x6443f2405b91e2 0x5cc02886028267 0x4de22283fa80a3 0x2a2a0b4c3ef0099) (w 0x12240b4417780ce 0x19c18541b7860a 0x6f6033887e8377 0x233a113c067111d))) (q (q (w 0x19c4c0427b80ce 0xa9603389048547 0x2292156c0671315 0x19c4ca42b180ce) (w 0xbe603389d28583 0x2a17ec0670e85 0x19c003400b80ce 0xc0e03387dc800f)) (q (w 0x1f8a183c0670991 0x19c571430980ce 0xc4e0338a668617 0xec2190c067158d) (w 0x19c528433180ce 0xcde0338b1a8667 0x227a1a1c06712ed 0x19c145436580ce))))))))) (q (q (q (q (q (q (q (q (w 0xea603385de8517 0x20021d7c067175d 0x19c46d43b180ce 0xfb60338a2a878b) (w 0x25ea1fbc0671049 0x19c5a243fb80ce 0x102e0338aa8880b 0x183a20bc067121d)) (q (w 0x19c3dd442580ce 0x10a60338784884f 0x25fa215c0671375 0x19c47d444780ce) (w 0x117e0338b4888b7 0x24fa23bc0670d91 0x19c4a7447d80ce 0x124e0338a2c890f))) (q (q (w 0x258a24bc0671419 0x19c1db449980ce 0x129603389a4876f 0x265a25ac0670bb5) (w 0x19c18d44c980ce 0x13860338aec8637 0x1cc214ac0670529 0x19c4b644eb80ce)) (q (w 0x94e033825289db 0x2242060c0670181 0x19c07044ef80ce 0xbbc49d814e80cf) (w 0x1262070c7d105e2 0x1ed2177c4d90a3e 0xb7c3f442f18806 0x252c2158bdc8807)))) (q (q (q (w 0x10ae26c89e7115e 0x6e60dc826d0ce9 0x100c3c182dd01c1 0xdf43ec40e18fd2) (w 0x27d2201c4d90f6a 0x21e414182af157a 0x1d940ee85a3097e 0x74c26c80050006)) (q (w 0xd741f54283879e 0x74c0028283102a 0x2bdc24c4283879e 0x2b7c1e7823b055f) (w 0xaba11dc28309b2 0xbfc427428389b2 0xc743ba83230a52 0x1743da89f504da))) (q (q (w 0x1d940ee84d90506 0x282a157c23b079e 0x14a417f82d706be 0x73c3b281dd09b2) (w 0x73e15783cf0476 0xa3421581b910b9 0x13640e785810522 0xabc11d8765079e)) (q (w 0x6e455e88c08373 0x217a0dcc4d9055e 0x73e2b781b30a52 0x2b120eec55d0931) (w 0x19dc17f823b882a 0x13640dc81dd0e0e 0xb744e2873c851b 0x12fc15482ab05a6))))) (q (q (q (q (w 0xa342f1821712b6 0x1ed402e88e90a06 0x77614184d903ba 0x7740dc823b05f9) (w 0x136433b82ff042f 0x8ec18286768477 0x9b4016423b89b2 0x9e2146c4d9036a)) (q (w 0x246c14689f50396 0x205410b41cb89b2 0xb5c0048204842f 0x8dc259802d1172) (w 0x213c19b87c303b2 0xbfc1e88339063e 0x14e40ee81b909b2 0x2054141823b0436))) (q (q (w 0x46c0b541b9842e 0x105c2c441d980f2 0x85e180872a83bb 0xc2a10dc2430bed) (w 0xf5c0dd423787ca 0xa0e22283428477 0x10c4146c1771055 0x2172155c9d10523)) (q (w 0x247c24c42af89b2 0x1ff2180c4d905a7 0x1fb40c0830b88ba 0x255c2c441818fde) (w 0xd1c0c081730d0a 0xc242ac87b511d2 0x6060dc84d915ee 0x155c2f182a9080d)))) (q (q (q (w 0xf8c0b483090302 0x74c01081cd0782 0x12641e7841915ee 0x2bac2898719102a) (w 0x8626c8005064a 0x2cec57a81c90761 0x1f9a0b4c5071196 0x60635685fd053e)) (q (w 0xadc0c084550fdd 0x79c05183d90e42 0x197459d418195ee 0x8f40c041c985fe) (w 0x78c0f0810502e6 0x72457a83b10a46 0x9c405d81691236 0x76c25f841904c6))) (q (q (w 0x6944f983e704ee 0xdcc1bc835b06ea 0xbfc57b855d0f6a 0x136418084990372) (w 0x1fec17e41698042 0x72626c83e70303 0x76e13c88810395 0x76c42e81b503a9)) (q (w 0xbfc57b83770402 0x7241e684d90932 0xf341bb8c070042 0x72424c84d90ab2) (w 0x15044b941d58042 0x1c844b8871b15f2 0x304c0f18a250146 0x217400582d50396)))))) (q (q (q (q (q (w 0x4c26c89490372 0x22d435440a38676 0x28940ad8083046a 0x16940e085910512) (w 0x28c0da826d161a 0x15640ea82df0676 0xdf402788f50026 0x8040ff82030f6a)) (q (w 0x7240d2805900ba 0x2bdc0f383050042 0x5a40dc84d90932 0xd944ef84a8809f) (w 0x126457b804f10f6 0x1fe2027c4d90042 0x16625c8651170a 0x8cc0cd87f10415))) (q (q (w 0x170c31a84df0106 0x1ec2f4405d81c2 0x1e4a051c0e10102 0x62c540415b85b6) (w 0x69616b87f882d3 0x292a0e4c51b0b8d 0x2d6c3dc41cb8772 0x184a0d0c19b0342)) (q (w 0x14cc33c817b0872 0x72e0e5849683ab 0xf3a0edc34103ed 0x86010802b064a) (w 0x17ec015c22d1041 0x1e4c29985b30e16 0x2ba445b8773101e 0x4b409a813b020e)))) (q (q (q (w 0xeac410413b8026 0x1c2c2d985fb0412 0x21643e085330c3a 0x22dc3b9880f0f26) (w 0x4a0f0c0e115d2 0xb743fc41e39252 0x17f45f7413b8276 0x25341c5866883ef)) (q (w 0x122422341ff8982 0x1dcc45881910442 0x137c323881d1412 0xb740098a470a4e) (w 0x2ec131813b0f26 0x324002800915a6 0x1fe416f826b101e 0x5f43c940bb8ea2))) (q (q (w 0x78658081e08193 0x2132029c0531179 0x2bf43d14201874e 0x2ee0d280ba8407) (w 0x291c40e803b184d 0xee07187930026 0x291c40e8063124d 0xf7c009803b0376)) (q (w 0x78406680cb05ba 0x1d443fc80e309be 0x1e4c0d2813b0156 0x299201dc8d50176) (w 0x281c1c780bb886a 0x219c5f885330cf2 0xd3452b8aba81c7 0x69616e81e28277))))) (q (q (q (q (w 0x17ba0f1c0e103d5 0x38400041eb81c2 0x8f607085f28003 0x12da135c0e10be9) (w 0x3843d4426d81c2 0x9de070866484e3 0x17b2144c0e10bd1 0x384551429f81c2)) (q (w 0xc2607089fc85ff 0x1b4a18ec0e116a1 0x3845ae432381c2 0xd0e0708b928673) (w 0x2f521aec0e11729 0x3845d4437381c2 0xdde070855286eb 0x48a1bcc0e108d9))) (q (q (w 0x3844d0412381c2 0xe3e070842e8717 0x1852105c0e10415 0x3840fa43ab81c2) (w 0xec6070894083eb 0x29d21dcc0e11289 0x38456c43cf81c2 0xf9e07089b887b3)) (q (w 0x1242038c0e100e1 0x3842a643eb81c2 0x21340be815a81c3 0x101e0af8a9e82b7) (w 0x8c2100c4210401 0x5ac14dc2ed0536 0x137c2fd86570c72 0x295406142ed8a66)))) (q (q (q (w 0x4343854415868a 0x21841d8886e8857 0xf8c228442f8f92 0x11761448270888f) (w 0x2142236c0310d09 0x12463cb848982fa 0x11263cb84490911 0x17c20c7c18f0949)) (q (w 0x252162c0f9058a 0x2564498a650b56 0x1b1c55f80b30611 0x21341d787508613) (w 0x1e4c574872f02fa 0x125e14485f08913 0x1e02259c4d910f1 0x2c8c29944b782fa))) (q (q (w 0xc4c12b44bf862a 0xda434a4257859e 0x14cc33c83990722 0x13c612e88fc8723) (w 0x1a5227dcaab0f45 0xa241f54215842a 0x37e14f80de89fb 0xa1433c85150c6d)) (q (w 0x6243a345038a66 0x141e27485f08a0b 0x83e3bb820f0ee5 0x4a106c20d0aa1) (w 0x14c402450d95f2 0xdfc04f40539096 0x156c1564513814e 0x146e037827302e6))))))) (q (q (q (q (q (q (w 0x27441a2846d044d 0x1bc0b9890d0a36 0x108c4e8446d8b1e 0x11b4202851b860e) (w 0xc1a202c06f04e6 0x2744301846d90ca 0x267c28ec4ef00de 0x15f45978b108a6f)) (q (w 0x144422583850a86 0x14e60148027149e 0x122412e8b41000d 0x12e436c80ef0a72) (w 0x293c2258385043e 0x2a428e80a10482 0x5cc301822700c6 0x14dc1a289d10062))) (q (q (w 0x160c548421f80de 0x293c2258385043e 0x18c05080a90a3a 0xc40b98603044e) (w 0x1bc29b834513a2 0x14041e38448843f 0x180c2cf82cd02b6 0x3220adc2b700de)) (q (w 0xfb40298347142e 0x39c29986e10cf2 0x874003825d02b6 0x87c493815901a2) (w 0x1a404582410026 0x89c03180a10152 0x147420281730846 0x27441a280310c06)))) (q (q (q (w 0x2122064c06f0a6e 0x1b1c25b415b9696 0x168457b850100a6 0x874149820504c6) (w 0xc16b877d056e 0x4c120802700d2 0x5cc050808b0152 0x22e1a2860300c6)) (q (w 0x92054c4b71009 0x293c0eb81b70116 0x28407780c9000a 0x89c03181730062) (w 0x1bc21083450c06 0xd12045c06f0556 0x1bc41580c98842 0x27440bb8430836f))) (q (q (w 0x6de03781b70062 0x75e210806f0521 0x144c0ad82410f21 0xe5c0b98029064a) (w 0x105c2448227036e 0x75c1a289d1083a 0x2742014c06f0116 0x81603781d70b9a)) (q (w 0x145c10fc2eb0509 0x105c24483970523 0x75c1a289d1083a 0x13da1f6c06f0116) (w 0x133c5178b6b069a 0x1a401385290a1e 0x39c16a85130366 0x55428080d10a8a))))) (q (q (q (q (w 0x5cc1f78141009e 0xcf430181b7072e 0x107420b848906fe 0x56c0018449068a) (w 0xa8c1be85dd07da 0xa410280050116 0x75c4e880ef044e 0x944341402780de)) (q (w 0x56c013890d0b5a 0xf042ee844907da 0x6f41518029040a 0x107420b822706fa) (w 0x75c045834513a2 0x145411c402780de 0x10642ce81cd0a1e 0x1c34c815b064a))) (q (q (w 0xa1c2c885c105a2 0x3bc30180270b56 0x274420e84170912 0x1bc04581d7068a) (w 0x4c12386cc804f 0x56c20182d90a02 0x105c24483970522 0x22c20e81bd068a)) (q (w 0x9c4e882cd0892 0xa603781d70c06 0xa40ad893d0995 0x140138b530522) (w 0xa8c0778603072e 0x107420b8489037a 0x22c0eb834513a2 0x1a1c4d9402780de)))) (q (q (q (w 0x100c280834d0a66 0xc9420c83c107de 0x2d4c327829102b6 0x3bc1cb80050bc6) (w 0x105c244837d037a 0xa8c0138345083a 0x22c113837f02e6 0x1bc0eb89d10c06)) (q (w 0x14440e980248053 0x171c0ad8515064a 0x112437785ad0522 0x243439985e50972) (w 0x57406880290efa 0xdfc1be8489004e 0x10741138417037a 0x274430183450546))) (q (q (w 0x1bc045839703ae 0x113a013c1730006 0x24a014c3e5025a 0x180c0138029165a) (w 0x1122014c6030a36 0x180c1f2812d02fe 0x5061ac82268117 0x2744013808b0126)) (q (w 0x344073408b8052 0x34602f813302b2 0x882073c14113a1 0x2924236815704fe) (w 0x39c04980cd07ca 0x180c4e8802702e6 0x4b404940e78b92 0xa404580e70262)))))) (q (q (q (q (q (w 0x1084014c0270c06 0x30a045c029051a 0x22c061c4310992 0x4d411b40298052) (w 0x1bc014408b81e6 0x2940ef803c8053 0xb7c535403d8142 0x39e0d881af035a)) (q (w 0x1aba096c9ad0375 0x5e40074135857a 0x5e4396400f8d42 0x245c1f741418046) (w 0x566182837b06fe 0x2e16882cf0015 0xa432783970569 0x6b603789f1061a))) (q (q (w 0xbac23087af01c1 0x1abc25386d90dfa 0x16b4244839f0972 0x13c3f08491057a) (w 0x105c1be81ad0a02 0x3c4151841d044e 0x193c054834513a2 0xca403789f10052)) (q (w 0xfba0d6c335004e 0x920acc159018e 0x25643d141ad835a 0x15143458887023a) (w 0x193c0278501069a 0x56c01284910782 0x124415e84890522 0x804441821e835f)))) (q (q (q (w 0x6c64e88027074e 0x6c42ee859d0561 0x10640ac81af004a 0x108c301839702e6) (w 0x10741a284170546 0x5664e8822706fa 0x5640d7c0f10049 0x27440d680a90052)) (q (w 0xaaa0acc06f13e2 0x16b423a41ad80de 0x6de16e80248363 0x26740f881bd8026) (w 0x736293895f0a02 0x163412c825b15e9 0x171c34c85150912 0x16b41a284dd02b2))) (q (q (w 0x1bf40d881cd0a86 0x56c25c86ef0922 0x27c405480290c9e 0x17dc13b41cd80de) (w 0xd8c12980a483af 0x19241c282cf143e 0x14bc0f885430026 0x1404268834d133a)) (q (w 0x18c32780a902e6 0x1d8a0efc603068a 0x89c18981df0aba 0x257c0e6841d0846) (w 0x27c4301815b0a4e 0x6b40ac806f0052 0x77e07285a8839b 0x1224100c2eb165d))))) (q (q (q (q (w 0xd6c1c285430ab2 0x1dfa102c4b90db2 0x14045078789006a 0x1a1c0138227040a) (w 0xd1402f815b0a66 0x1340ac89830782 0x24c014864f0152 0x9cc01381ad03be)) (q (w 0x6b40d7806f039a 0x123a0d6c1ad0842 0x4d402641af85ba 0xc4c05481cd8922) (w 0x115c03780290816 0x14bc1f983d2840b 0x1a1c4af84410886 0xe142a185330a4e))) (q (q (w 0x25542808363069a 0x41c055800909e6 0x158c13040ab8c9e 0xb740d8808d0922) (w 0x88c29380251212 0x23601381730a86 0x19e4343841b1705 0xd1c0de8533163e)) (q (w 0xc34055808d070a 0x31c054864f0832 0x5540ae8421020e 0x108c0dd820500c6) (w 0x1bc01481730812 0x1074072800902b2 0x1bc06480cd035a 0x4a004c06f0c12)))) (q (q (q (w 0x13d2046c95904b2 0x5cc512815d142a 0x732055c3450c06 0x56405584570626) (w 0x17c01480a90846 0x180c01380090126 0x2ae0378421068a 0x115c1898a410921)) (q (w 0x13fc28040c78c06 0x22cc06885430aba 0x257c48480c7070a 0x17c05481730a4e) (w 0x18ca063c3450c06 0x22cc28085430482 0x31c02688c1070a 0x1540438a150026))) (q (q (w 0x6b40ac806900ae 0x6ec014864f0152 0x24c02f841d0846 0xd1430180270012) (w 0x2ac15b806f0842 0x150c046856880ab 0x14040838385069a 0x134027813300a2)) (q (w 0xd14301805f0c9e 0x150c44e81b080af 0x17c0288384810f 0x4a028c3450c06) (w 0xccc0a881af018e 0x124402b808700a2 0x404081821d0016 0x15405080a50072)))))))) (q (q (q (q (q (q (w 0x6ec02f80ab056e 0xd14054864f0126 0x108420e84230c06 0xa401381730012) (w 0xaac0d6815900de 0xb5c012400980de 0x51c04c40098012 0x27b43fe873d0062)) (q (w 0xb7c00487ed0fde 0x62c07b81710252 0x2bba005c0e70112 0x552013c35f0dce) (w 0xd040dd80630702 0xa620b81dd0b16 0x904014824711a9 0x18e40138a0b11ce))) (q (q (w 0x13741ed80bd09be 0x4c16f85a91306 0x4940c5808b000a 0x9e079816900d2) (w 0x55c5c381db0625 0x7ec11982b70382 0x235426f8639048e 0x22c17080130012)) (q (w 0x5a403481250316 0x14605e83db01e6 0xa404d8a430e79 0xb7c1ed80bd00a2) (w 0x3cc0b481250316 0xb6c170800b004e 0xfdc13f815280a3 0xa6096802900c6)))) (q (q (q (w 0x15606680cf1811 0x3fc04b85cf0b15 0xffc200815702aa 0x154065845b0052) (w 0x5a416d82df0316 0x2352014c0f3024a 0x9c02880291352 0xb8416d82df0012)) (q (w 0x2d401e400b8016 0x62c15180d4804f 0x214001818b004e 0x2c2b980eb00be) (w 0x91c10584de8017 0xa65388450804f 0xf60f5866d06a9 0x2732028c1e906ed))) (q (q (w 0x122c3b440559152 0x17e26c81ca80af 0xd241358acb0331 0x1d442b5874c80c7) (w 0x7fc42440858e26 0x19fc138408792c2 0xfd4233839d0bce 0x15b4334890111ba)) (q (w 0x12fa044c49b0b86 0x2e403c816b0092 0x23741fa839d14ca 0x19a406d88a91202) (w 0x137c24d85c30ada 0x20d2045c31512c2 0xae44b2408d9116 0x24e11e82890356))))) (q (q (q (q (w 0x195c454816d01b6 0x115408a81190d5a 0x276c38e83a30de6 0x22a04bc79d0fe2) (w 0xcc3c088070f42 0x6740cd82348133 0x286032875e8137 0x2963fa87f1071d)) (q (w 0x1f9a055c25903b9 0x22204bc033012e 0xe8c33440b58fe2 0x31e12181f6817b) (w 0x1e8a064c4cf0129 0xed43f640cb8c32 0xe2422040cd8ebe 0x3343f740cf8d2a))) (q (q (w 0x180c494801305ba 0x97a066c40702be 0x95414585bf036a 0x3462ab86f509d6) (w 0x356472895b168d 0x33a072c2dd0089 0x14cc2fd816b0616 0x2c7a075c7ef01cf)) (q (w 0x118c1a681e3003a 0x16245ee8543101a 0x27b45e940f3900e 0x854120839701e6) (w 0x23408b88070416 0x57c49486f91176 0x26c29986790bf6 0x18e407280130106)))) (q (q (q (w 0x2f1c24840f789be 0x1ad4269868f0d06 0x36c22b850104d6 0x14ec21f8a0f0d76) (w 0xe3405483c906a6 0x1a4427980f70012 0x281c2fd815f0a4e 0x4c041809b0a66)) (q (w 0x3de26f863901ca 0x6c14f8625038d 0xd5400e814e81ff 0x4060d5866b047a) (w 0x45412180ff1272 0x24a437c829b0232 0x20d432788030722 0x20c04d80f7106e))) (q (q (w 0x195c31c80e50026 0x14cc26f85fb0cf2 0xa2207bc4f302be 0x1fdc138834d0f2a) (w 0x14cc2fd81d90fe2 0x206c067845913d2 0x5ac03f88a711b2 0x1fbc067c5330bf6)) (q (w 0x257c34882dd159a 0x40e07b805f0a4e 0xc9c47e825714a5 0x85412083970f4e) (w 0x754403871f0416 0x20c4948619011a 0x19e445381030026 0x14cc26f895f0bf6)))))) (q (q (q (q (w 0x3dc066805f0a4e 0x3ac16e8acc8207 0x40c293869105ba 0x23447c8bfc81d7) (w 0x236407580131252 0x2ae2075c1030a66 0x148c12e80130d26 0x14042138899069a)) (q (w 0x3402f838311ca 0x257c20a8009071a 0x235a081c15f0a4e 0x79c45c88c115ee) (w 0xaf4358870b04c6 0x4c44c850109b2 0x191c0818491036e 0xe34054811d0a4e))) (q (q (w 0x3340af80eb0012 0x2a0c10540cd81ee 0xb74009808303e2 0x149c26f86470fda) (w 0x20dc3d5805f107a 0x3340af864f1006 0xd0c27d40eb81ee 0x15b44f487ed01ef)) (q (w 0x210c299862b11b2 0x20d4327880301d6 0x57c06687ab106e 0x3ae16e87e6819b) (w 0x1c7c12083bb01e5 0x2bf41ec820b022e 0x3ac00980831252 0x3ce26f87a1100e)))) (q (q (q (w 0x1cfc21489191831 0x149c48480f31026 0x39400940f3819a 0x396079811d1252) (w 0x12ba079c7f114f5 0x13343488a0708ae 0x10541dd85270a66 0x3940b98009071a)) (q (w 0x1cfa072c0cd02be 0x20c35481038852 0x14cc2fd80eb0026 0x1d439e4125819a) (w 0x1084019413393b6 0x1ff448180a0828f 0xb7409980a18fee 0x49444b86190026))) (w 0x149c29986910bf6 0x49606680e50372 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,1761313),(5,1008924524702572689),(6,9335137991967364071457),(7,5829828732011913723937),(9,1425454),(11,11143157534889330729002),(12,1040449725516931207),(16,1058472920454586482),(17,1040418382992457758),(18,1490977),(19,34155843964615892427595790),(20,12618563858742213533718),(21,708119535935069445070296178717),(22,8560329705972183711912),(23,1630361895557636173),(25,14362820694),(26,126456119214177),(27,6752269527285920596103),(29,131956093378672),(30,262470491963684835303855570950),(32,8892371093253520957623),(34,1491059),(35,777458384895057663468281143342),(38,121510666362994),(39,1058472920454709362),(40,2515288693821337037996725352390699),(41,70730425426523139070091278),(42,1950154298310778902),(43,9335061429124296605724),(44,1080963970153963552),(45,47834259308566),(46,819681523614875679),(47,9335137998015349604466),(48,72845455256526777952116872),(49,267897818497450872452845131512372643105661355336744966),(50,15100985501),(51,9335137998015349612658),(54,492749472607348386295151917373951203164194),(55,1302561),(56,130869909533786226404089873),(58,139103321661585),(66,100954161410888403516055583),(67,8486511128053828280342),(68,309519467896989799045887737888),(69,284757342565278251664850288671),(70,8265123232001669980187),(72,1058466873409249419),(73,6490618679009301973755977634234374),(74,113651645634597755288346711),(75,64684394357912384328433695),(76,529894557694443935794173788192),(77,166029410197518),(78,13060808273374600577066),(80,104581381609644593303478303),(81,1751926095852224527),(82,69519949801193041363214368),(84,1008908581716049953),(85,1085497266796880017),(90,450647957438035924678485786656),(92,2332724718724998253256490438705158),(93,12618036868312350777419),(94,6509821969),(95,120410953138290),(96,8338914727845095194738),(97,1013430323286081569),(98,71032472414033342697299991),(99,1072090532096617398152554995754),(100,113651645130194046595915863),(101,10552361818925411074079),(102,8892371098201860030495),(103,7343089001757965675816965938339866),(104,626470506330044350029915988083),(105,9039918026994480316568),(106,76473450484243144698560669),(111,3172993115710965235718),(112,7708226811039650006442056456994850),(113,72544035183605948539920464),(114,72846304009430442655309855),(115,856730676227170613892258979866),(116,123707541864605),(117,12483682362),(121,6715092251331900301322),(123,453123837000097852812677226530),(124,4026925088),(126,11878760480),(127,3763311450115457302538),(128,3724368744495364094901842957226462542555136010),(129,1085491217737949242),(135,50030933434397),(136,1657386792527913021),(143,16107962550),(144,824227458869321760),(145,222846737750257574251306500102),(146,72846304009430441044213791),(147,91812442529834),(149,15827770333838136696863),(150,968390482211733654),(151,9335151500564874297500),(153,1139534412996927503),(154,68727195009083),(155,995413179554685074),(156,14906662628796400451656),(157,901329760961728956335557140556),(158,68010157991083818116857971),(159,66499000698567076326113426),(160,70730683554865774146175009),(162,1053963273782337650),(163,123707541626966),(167,1504242962169978911),(173,1035951070201561121),(181,1288047087694594062),(183,1288046537603203086),(187,123709487816849),(189,53332488216593),(191,9335038905074752634913),(192,9298217486070807412850),(193,8892389116448727285874),(194,14026547232),(196,15101255832),(198,517967839459205205),(199,1085491219952558233),(204,13208332681419567013961),(208,196828017123363),(209,91819019944070),(210,100607461679130),(211,98416089710726),(212,124804368777350),(213,222108060057634),(216,1711436585595928635),(220,1058472921126355058),(221,14228750536),(222,376865),(223,194621209362531),(226,161631296610310),(227,161635054706694),(228,206715971493961),(229,1139543212648317146),(231,5111761502976603751697256352907378),(232,1040455772226838663),(235,3689727158896883499042),(236,1288079523354763275),(238,1085497266796888209),(239,1035946122064060530),(240,8855274911783164182546),(241,3948053617577990176774),(242,1657439569421631592),(249,3416435),(250,2515296122368783587787465577086982),(251,130870426281325365985378346),(252,10994736874783114616842),(253,62126433886240),(254,517972787932479526),(255,436896994758483990),(256,1657386792527912993),(257,100607461679126),(261,1072086298937728802744458010638),(262,4132561623149539844130),(263,1135039057962623004),(267,10552573517247841296410),(268,13356005721448725102683),(269,1842027226464641058),(274,1053963273782313099),(275,14430077081),(277,1085497268005109960),(279,1360149213027319846),(285,986406530055766216),(286,1823976541990764550),(292,37480722275698114616983586),(293,12618563858742213664855),(299,1139543210299138205),(307,168229171781650),(308,168232929878034),(309,1841990940500246534),(310,1012721393541430119660534218762),(311,4888640140242243132118420143284339),(313,10604478497),(314,100617327632498),(315,1837523629186318408),(316,837769598330101906),(317,1013430877135569050),(318,837768498751094899),(320,8892344068353730928655),(321,8154447287109207810198),(322,62129386946608),(324,1751918947952836614),(330,1013396787845799966),(333,792372901218956279758641651726),(336,9335065925572602232891),(338,139103053766856),(339,14020088509202183315548),(342,15101255884),(343,9298217486067720142962),(344,1080990919330169030),(351,14020088509751536082989),(352,132506252378321),(353,8892371075658583056529),(354,14315236406130836258848),(357,1139543211641364653),(361,9335110974218226589810),(374,2176931999320511864846),(375,1085496718316494962),(376,71032915207917369683574843),(377,7383589410300383433029353218596896),(378,445880553573531654),(380,15101165721),(382,9298217486069867888754),(383,15089702383366206349318),(384,1139539913844940914),(385,1085491220020125856),(387,121510733349021),(388,2170472873464180889091779112263690),(391,4612203991214515216415),(392,1657386792259289121),(393,139103053611165),(397,8634089656823047585906),(398,15089589791726120427526),(400,1139531116342476954),(401,33853944816845430664527916),(403,1085494517279621265),(407,15100985459),(408,123709286916241),(411,1085495068646342832),(412,113643639252273256307785762),(413,1058472916629209118),(415,4169428079254102736910),(417,14942425704640249831496),(418,123155906691105),(421,1008893183318556702),(424,1058470172011749515),(425,104584702257691367991140371),(426,12175328519691929477130),(430,15053106169082507141192),(434,986406526230118514),(441,14942074387581001416719),(442,14351832620417824284678),(444,15052993577442286829597),(449,1139531664151781490),(453,63140865388219903370051416335550390344),(454,14362001441),(455,37480906774665699647037472),(456,53331481591822),(457,4169432573505733533710),(458,183623408467982),(463,7583899681),(468,123709823328401),(469,37783101277528365172482082),(471,123705595469969),(472,2170465433734649974577452657360914),(473,72845344589573134576918664),(475,9335137998013872963760),(476,1837530777085706321),(478,8265127751551800180850),(479,1017933924591100018),(482,1058469622188793970),(483,563013182924087356),(486,9298240006262598221958),(487,15054128499942016950304),(488,127008761258150),(490,7584096288),(492,3689560502618242146321),(494,120410819158130),(496,12281847857),(497,120410953375858),(499,1837523630058856480),(500,120410684416114),(501,14315123814493904920648),(509,123709890977992),(515,981886983817388059),(517,123709890822301),(518,188022327492678),(519,188022327492630),(520,188022327394326),(521,1540278906820018198),(522,1085454381278830623),(523,132505379938449),(527,563008783400542234),(530,5131994389537595341749926045671438),(532,132506251927705),(533,270248416054075421),(535,5111746613537520787875681957789714),(539,202317723697169),(542,123157516394527),(544,1558296054712582170),(545,1558295504352788506),(547,990912328974418034),(554,193520556703776),(558,247613398103517339262421909510),(559,98967590600871),(562,517973337956999210),(571,1013430323420307610),(574,76473598008652290116026483),(577,8634085085595334041626),(579,1139539913441747059),(580,131951999451169),(582,9335133493865563725938),(583,123157517418529),(584,1135030262003892257),(585,76473450466227096385020080),(587,3689546991818420338694),(588,129208120082546),(589,420),(590,50583642456090),(591,9335137998015282348220),(592,193520556802080),(593,11621714496409299034126),(594,1085491219952566425),(596,1017933926738837618),(597,1585320401323032608),(598,28723388447),(600,1139543211977171104),(601,71032915243979706371031154),(602,76473561187229983072297136),(604,413),(606,1139534415481421978),(607,56630687907854),(608,17594266599438),(609,123707273257119),(610,10551803340134145040406),(611,2213820975621899239441),(612,123709756219537),(617,194620672491619),(618,194621209395299),(619,15705333875),(620,129208120270962),(621,15705358563),(622,15436898419),(623,432),(624,132505379897520),(625,1666451723256750181),(629,1139543212648005808),(630,8892389116448727548018),(631,123709890978007),(632,1085494517749325969),(636,158886141460514),(637,1819554861482909730),(638,2028481148843671343907465085403142),(640,1053965468711075873),(641,8523143421719732420622),(642,14429651040),(643,213313107886114),(644,70730241089731879131857010),(646,95668115996687),(652,981871590655082529),(655,1085496717980950733),(658,16442597479),(659,416),(665,428),(666,58830449360938),(669,10551947470166701629462),(676,1035907085977788447),(680,4132561623149539852322),(682,13429788193594314162220),(687,918821195066122256),(691,1135039055814598703),(694,6510313504),(699,4280153591788402516000),(722,134155586650226),(724,1035946121862733938),(730,13873626950668336824404),(731,139104664330354),(732,139104664068210),(733,131953609941073),(734,14631166042),(737,424),(747,7870515857365382719099762496520224),(760,213311967035426),(763,224856839127074),(764,3481969),(765,3514655),(766,3547451),(769,123155906789409),(771,14206428078128464511811598),(777,1504255606821888014),(779,216060746104866),(780,10551947470166701637663),(781,220458792615970),(782,17594266632214),(783,3187043),(785,3186983),(787,8301746487682597658654),(789,68723436552224),(790,3911160128880882573322),(792,2213825487468602064910),(794,3481903),(796,3547439),(797,4132561623149539893282),(798,513465336524537874),(801,3350835),(802,76473450479738444485828722),(805,1085494517279613073),(806,1139543212648112304),(807,1008926173902356513),(809,2213825487468333629454),(810,8486484121854327742506),(811,3547457),(812,139104396075209),(813,9298240006267967611082),(815,3285347),(819,1504258905759424519),(820,6510215200),(828,3514703),(833,63779392733266),(835,3514715),(838,1612350795918622790),(839,563013181917323351),(840,3416411),(842,53332488618016),(843,1058466323049701515),(844,7785554023),(846,990912328907702387),(847,8670983144970533838963),(851,68727195140188),(852,86446239720617418101612558),(853,1666447868993364018),(855,68727195009084),(860,32989308665882),(861,1558295504352436235),(864,1080944184179867760),(866,202317723664401),(867,481918149437308975),(872,270241818246037521),(875,108207716328594867174817850),(878,62129386676241),(879,1139540462795399282),(882,3449203),(885,842271545871089778),(886,26391433527334),(890,1139543209493766259),(891,481941791085092944),(892,1288055334098952214),(893,8892168412026620747834),(896,67707778953249512037474375),(897,157786428899360),(898,123157516877856),(900,436899196801646618),(901,32989308600346),(903,63228831555671),(904,53330273763357),(916,1085491215791685648),(925,1017933926604423282),(928,1135031365140103282),(937,986399379404103712),(942,70730278001254219290083443),(945,1139540462862499955),(957,68725986557981),(970,409868250168680467),(973,25234841716),(977,1499182),(978,9335137998014946844841),(982,4206308036809350012946),(984,1008886590141939808),(991,100066161713167),(995,12281176079),(999,235851083202582),(1001,827035228702344553834146553870),(1002,1302574),(1003,1540287703248683030),(1007,9298244509318174744777),(1008,139104060407923),(1023,1531950),(1032,1441252493656293408),(1037,1585320401255899168),(1039,68727195181159),(1040,10551803340134145040398),(1043,981871589849776161),(1047,990912325082046578),(1049,1657386792527863855),(1083,6510313552),(1084,8338874179505261527154),(1086,196819561537571),(1090,1288055334031802390),(1091,9298167939323516395550),(1094,1049459124130234482),(1097,206715971575911),(1098,127558852821206),(1099,409860003831472142),(1100,3948013107171844939802),(1101,4169450593403546238990),(1107,199027308847139),(1108,3547423),(1109,563008783401017429),(1110,41875550224941885146564326238527291406),(1112,1139531116342124698),(1115,1080966175620202557),(1119,747772004608634805139475251214),(1120,1058472919582457970),(1121,1414190210337841178),(1123,517964540790104090),(1124,12765664862997775466522),(1129,1044962122311065775),(1132,3514721),(1134,3481935),(1135,76473450479738993033724019),(1137,1288047087694594065),(1138,1139543211641249949),(1140,1062978719844090065),(1141,1139543211574403187),(1142,707150362641645626),(1143,72544035688044840194793505),(1145,8854941604723439501356),(1148,1585335794821455904),(1155,8892389069714046894194),(1162,1139543210634641553),(1164,138550948626493),(1165,1058473471284396146),(1166,1035930179346415677),(1168,1139539913106481325),(1169,14831853600),(1170,8634112177563386011744),(1172,25840670990362),(1174,1085497268004847784),(1175,8486340030308973068315),(1178,1657454962584379453),(1179,94905289007684416478355482),(1180,11142315338119445266446),(1182,119860928594035),(1185,1134993975368638494),(1187,129207784136843),(1189,1139543212648317098),(1192,1139544862318485724),(1194,1058472916428152946),(1198,3080293),(1199,3416427),(1200,6912925718),(1203,8671010163816297185394),(1205,56826525286096902824425371630515077126),(1207,131953073455153),(1209,8855419042361449373723),(1210,50031738830877),(1212,3449191),(1214,4132561623150680703010),(1223,203417369329699),(1225,100066162507809),(1228,123709823721632),(1233,13208386732862775025702),(1235,131953609941024),(1237,4132561623150680743970),(1238,118211594494102),(1239,1139543212648169641),(1240,6973675491067398676618),(1242,1135039612953878729),(1243,131956429209632),(1247,1053963273782313164),(1248,1085491219214500000),(1249,1080987068353953824),(1250,1139534414742790297),(1251,1288046537603203079),(1252,130306826453197),(1255,120402764980251),(1256,123155906756641),(1259,8080367511959551344662),(1260,708177871660773688811612012558),(1261,100065222057999),(1264,1585329197751697440),(1265,343),(1267,1085494518957400233),(1268,193520556646432),(1269,188030649163863),(1270,68725987041312),(1272,1843415),(1276,72846045736993517473046677),(1277,8634067138824977875059),(1283,3514711),(1284,1414162721943052317),(1285,8670987639222433071242),(1287,12765628834200420835359),(1288,9335151511563212128465),(1289,1540294300586926150),(1296,33853612518726032263757840),(1297,1044962122311319752),(1300,1044962120432017577),(1306,1085491220019650705),(1309,1080950781651591198),(1312,1711436585595797564),(1315,1080950779504091151),(1317,1139543212648267957),(1318,1085494518957662409),(1321,837768498281513018),(1325,15034138829),(1330,188023401275474),(1333,100067639132328),(1337,1540357528612429906),(1341,3911160130530284232714),(1357,138550680191037),(1362,1747451634289860642),(1363,819734299166367770),(1365,1819509228327788578),(1373,1630361895557619754),(1375,481918149437284378),(1377,1135007168165797920),(1380,1360178899908419598),(1382,837769592356200475),(1383,1008921229120831632),(1385,98416425255046),(1392,981886985562218523),(1394,15033688160),(1402,8707921672960638042284),(1403,129207784546474),(1404,86871082655759),(1405,1657386792259026961),(1406,25840670990358),(1408,8855274911783164182555),(1410,67707520536664406315245599),(1411,1135033558256771143),(1413,8634112156672665083962),(1414,1080990919329906854),(1415,1035914781552861214),(1417,810742502202261534),(1418,1040455773099180166),(1422,1053968768856645731),(1429,215507366371334),(1431,1657386792527913008),(1433,8892141388778314014750),(1434,13355929156955920621615),(1435,76171182081785596146475040),(1438,9298240006267967209642),(1440,6678442016945168629896),(1443,124806650757288),(1446,128656887865482),(1451,3689556004516642701318),(1461,1008926170479853643),(1462,1053944579600277547),(1463,1008908577286864928),(1464,1008905284121591904),(1466,1558304301049856026),(1473,1008893184392421391),(1478,1504258906229702670),(1480,8855491099955487432747),(1485,1044962122311319761),(1487,6125540270296214944489640691056674),(1488,114861530230040104903606320),(1489,8782535928374583770026730609524770),(1490,747746615026334872448526532642),(1494,1085496717511073962),(1506,139102986346675),(1518,1139543212648169648),(1519,837756396002205711),(1520,1085491220019675281),(1529,100953201982011244282241055),(1531,91280651690902605491527694),(1533,1085497268072161425),(1534,9298140900131283918875),(1536,1022435325195247754),(1537,9298212957725321977899),(1541,1080950778497736734),(1546,131953677172766),(1547,8301998717852187885720),(1553,1139534415481405600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133424a89b50815 0x5cc20a82730776 0x57c07281b9024a 0x6544e040e5819a) (w 0x49639182410776 0x57c28c84290e89 0x82c09286a882a3 0x20dc3d5808307b2)) (q (w 0x49629985fb09be 0x54409285bd0025 0x1c7a066c0cd01ca 0x148c51440e580ea) (w 0x23941c18a52824b 0x55647c880482a7 0x18aa0abc9ed0fdd 0x237a063c4df018e))) (q (q (w 0x203a06ac55701aa 0x4740d2415987aa 0x20fc1ea883482bb 0x5a606689c302ba) (w 0x5a41ea80cd0ff1 0x1e8a0b4c1690fde 0x6941018167004e 0x201c3d0880f02db)) (q (w 0x62e0ae80cd02e3 0x34a0d6c169065e 0x1c8c0ca807502ee 0x178c2f08543086e) (w 0xaf42038843092a 0x200c40881a5056e 0x1b6426f8657107e 0x6b43f680d38972)))) (q (q (q (w 0x1e8a0d6c0cd02d2 0x6de38f81af87b2 0x22120e6c15f0911 0xb740098b8317ee) (w 0xb9c17586b904c6 0x22a431c817d02be 0x23401281d589be 0x76e0be815f0152)) (q (w 0xc5c50941e9835a 0x1aec26986b3047a 0x1a1c187868f06a6 0x14cc40988a9140e) (w 0x1c7c39f807509be 0x11e20f5c3c90f42 0x1ad4269868f031a 0x36c144826b0d36))) (q (q (w 0x1aec16e80130a76 0x22a42798353141e 0x7cc4c78a0709be 0x1a1c22183690a4e) (w 0xe3446383c90a66 0x5d40be811d0012 0xe340bc81e903d6 0x7ae27981ad0012)) (q (w 0x7ce41383af0e89 0x6b40af81eb0a32 0x6b60d6802503d2 0x3344b981a50ff1) (w 0x9a411e864083d3 0x3340c580d283d7 0x4cc3fe40d382d2 0x9ac35a81bf0432))))) (q (q (q (q (w 0x1fc3fb834d0f2a 0x76445387e7112e 0x149c4af84df1152 0x62c06987ec8317) (w 0x7a40b481b901a6 0x1cfa069c1ad09e6 0x9cc054871f075e 0x5a6069817902be)) (q (w 0x230457b800306bd 0x8c40e081e712ce 0x20c26f86390466 0xb744268013048e) (w 0x5f400481b909b2 0x140444c87a28317 0x474004838d02be 0x5041d7874e83d3))) (q (q (w 0x4c44c815f04e6 0x4740c581e905ba 0x241c680cd02d2 0x193a066c0d3035a) (w 0x57c13980cd03e6 0xcc426640cd81a6 0x34c06680248283 0x5ec4e78612819b)) (q (w 0x201438f81a500e6 0x6ba069c5330cf2 0x5a638a87590ed6 0x57c41082dd0a19) (w 0x4020bdc4df1152 0x14cc33c8119022a 0x137c31c809b0982 0x4061c889290486)))) (q (q (q (w 0xbb412287250e4e 0x34c16e801315f2 0x334295843302be 0xe6423584aa8317) (w 0x6be46c83ce835b 0x6ec25a83fd0641 0x7a647584eb0c9a 0x1d8448c846f0d5d)) (q (w 0xd0c35341f39026 0x7a44098aab0aa2 0x82c1c882410486 0x41c16e801317be) (w 0x1e8440281a513d2 0x15c4295815f100e 0x80e25c86a309be 0x41c0b5822d0e15))) (q (q (w 0xff415b845101f2 0xa940dd89510bc6 0x22a4475855717f6 0x402102c01309be) (w 0x11ac2a8410190c2 0xaf42d686af0ba6 0x26c14d82430202 0x1bf426f86390cae)) (q (w 0x25f42e941018972 0x214415e85ad0d5e 0x26c14d81010486 0x137c31c86570106) (w 0x694080c4b90dfa 0x80c16e8013040a 0x14ac06684330316 0x18ac3fe418b8ae2)))))) (q (q (q (q (q (w 0x7e411e862e8407 0x62e0c5804483f3 0x270a080c1011251 0xbb400942058316) (w 0x85610287c705ba 0x1b04008823d09f5 0x454580848b0122 0x21643e0815f0232)) (q (w 0x33410a81a50076 0x269c1ea82050316 0xf5408042158316 0x10cc4d382dd0026) (w 0x8140c580cd0a56 0x1ebc0b64205842a 0x5b63f7884d108a 0x82a0c5c18b040a))) (q (q (w 0x137c2b6839d01ee 0x4c5ef80f78cd2 0x1e84403815f05ba 0x33403387e71026) (w 0x20140ac88050316 0x81608381a480cf 0x257404d83750be1 0x36c12186ef0c72)) (q (w 0x24a417684b909be 0x33210ac08303fe 0x7fa10cc18b05de 0x854019421d818a) (w 0x88618080cc843f 0x87c26c83e30301 0x33416e80130442 0xca033c0670316)))) (q (q (q (w 0x33403380c1043a 0x2a92033c18b09b2 0xbb406d80c186ea 0x6060418afd1252) (w 0x5b20c5c083004d 0x2232033c0670432 0xa3c569891b128e 0x136402780210952)) (q (w 0x8662ab8762809f 0x204a10ec3570559 0x120423f89190d5e 0x814229421f88ae) (w 0x81427780cc840b 0x19c10e80cd00ce 0x3f419b4205819a 0x120423f85211232))) (q (q (w 0x9ea07ec3fb08f6 0x41c39f871f032e 0x1e84403892907b2 0xb74009821f043b) (w 0x138210fc0cd00ce 0x41c120845107f2 0x3f4041892905da 0x1a7c16e8013043e)) (q (w 0x3f603380cd040a 0x91c3b9803b0279 0x24a41768107021a 0x19c3e382dd0026) (w 0x87c06680fd040a 0x1d438a403b808a 0x18b403c882081fb 0xec02784ec827b))))) (q (q (q (q (w 0x4dc17e4205819a 0x4de26c847b0cb6 0x2c340e781b315e9 0xf341ab81d307a2) (w 0x13641df804f1416 0x4dc1a881cf85ba 0x13c1df82050602 0xec26c80cd00ce)) (q (w 0xf744aa84b2809f 0x187209bc4d90e76 0x1f9c032875f021a 0x33401d804f018a) (w 0xaf4520403b80ce 0x13e22b800d0922 0x17ec44281070051 0x752014c533140e))) (q (q (w 0x13c014c02902c2 0xb7400984b90dfa 0x24054838d019a 0x1242027c03b02be) (w 0xc1c245832b0756 0x4a033c60308ae 0x213403382dd0052 0x2a41c680cd009e)) (q (w 0x5f442287af0012 0x5f43f7803b02be 0x111417840298076 0x121424582fd0922) (w 0x73a027c60308ae 0xac2033c4d905a6 0x16c18682e303a2 0x19c06284b30782)))) (q (q (q (w 0x24441787b109da 0x2a41c680cd009e 0x240be815f0c06 0xa601484d90076) (w 0x5cc0af8be10829 0x150c123889a809f 0xe5c00983470f8e 0x122416e869d0fc2)) (q (w 0x13c00481731846 0xa40af80c30902 0x157a062c0cd0076 0x2434f815f02f2) (w 0x73e01480cd0076 0x74624083a90e7d 0x1bbc2d6818d0671 0x91c11841d58972))) (q (q (w 0x14f400987c703ce 0x150c0ea84cf05ba 0x137c37e86390ba6 0xaf42d686af0972) (w 0xe343aa87510e72 0xa40618481009e 0xec004815f019a 0x87e24083a8840b)) (q (w 0x3140e781d1040a 0x33401d815f0186 0x87c39e40c58052 0x57c06180c51326) (w 0x31601480cd0076 0x24402780671325 0xec01480c30902 0x50406280cd02be))))))) (q (q (q (q (q (q (w 0x2440b98067026e 0xa40618481009e 0x314066815f0076 0x21dc37e838a8053) (w 0xbec23585ad0972 0x115c5b7403b85ee 0x24604182ec80cf 0x14845cd858b0482)) (q (w 0xb741528013149a 0x20c4ec40c589ae 0x17ec16e80130d5e 0x31448c815f0a66) (w 0x115c01480cd00ce 0x203c1d0869480cf 0x27843b440c5900a 0x57c0d2810d1602))) (q (q (w 0x19c06284b90d46 0x115c382406788ae 0x1284402406780ce 0x212c5c18938818b) (w 0x1a8c31c80c50942 0x70400984b909be 0x57c29083d111a6 0x316014870509ae)) (q (w 0x212c42882a71099 0x12e435186fd0942 0x19c2458307018a 0x19e22b8029019a) (w 0x5f4245813510a1 0x115c03380a90c06 0x9da033c0cd02be 0xc9c18e81bb07e2)))) (q (q (q (w 0x82c0a78241003a 0x2bf404183470722 0x34c00989e908a6 0xb7433c88d9020e) (w 0x7cc25681a511d6 0x1e84402876109be 0x7603380cd100e 0xbd414485070d05)) (q (w 0x74c0d18243007e 0x36c14980f9131e 0xadc37280d701b2 0x178424d8afd178a) (w 0xf7c1fe8033025e 0xfe1e080cd07ae 0xfc3ae8a4d0375 0x23ac16e89bf0026))) (q (q (w 0xfe01484d7019a 0x24e4054c09b01fd 0x6940418119022a 0x137c31c84f30202) (w 0x31616e801315fa 0x334219801d007e 0x2c5200ec57100ce 0x6ec22f800707ae)) (q (w 0x23944df826f04ae 0x4e2080c4d711d6 0x201c2798b6f0686 0x12e437785ad100a) (w 0x204c25688d913d2 0x279c0808571100a 0x454054412f89ae 0x10cc06240a98232))))) (q (q (q (q (w 0x135c4f381010ae2 0xa4033801d025e 0x8ec4df401d819a 0x31626b8a4d11d6) (w 0xafc3f8879d1441 0x24a2097c7fd0b5a 0x20c57e89390152 0x12e437e80bd025e)) (q (w 0x1fbc10184df0c72 0x13cc06287f70fce 0x742b88067019a 0x23ac4fd40a98052) (w 0x19a41d1812e818b 0x80c25c86fd042a 0x3143fb87e70fde 0x15c400e80a90066))) (q (q (w 0x760338029019a 0x91c43680ff1271 0xbb404d8119022a 0x13cc04181a515fa) (w 0x4c4e184df0c72 0x74033c02905ba 0xc8a00ec01d136e 0x14a054c4670422)) (q (w 0x4c041805385d6 0x5f43f7817d05ba 0x109200ec029003a 0xa9404181450e02) (w 0xf8c16e80410026 0x187408389d68083 0x1d843bd8812818b 0xe74234845c81ff)))) (q (q (q (w 0xe44084810b01b6 0x69457e86690ada 0x10400980330106 0x3343b080ff05ba) (w 0x20143d08807003a 0x15435640ff8052 0x35c22b84a105ba 0x644768365088e)) (q (w 0x34a02ac43307c6 0x148c09284930df6 0x122c1c1814502a6 0x59c07b801281a7) (w 0x204c0d281ff05ba 0x3fc02a803301a6 0x1e8440380cd003a 0x1e8a02ac029100a))) (q (q (w 0x91c10540d397be 0x1ab416e80130106 0x15440783a108aa 0x15640387a1100a) (w 0x20bc11281a90e81 0x1c0c37c40f7828a 0x115c18389ad01ae 0xf8c00c804101ee)) (q (w 0xd94078873481ff 0x3340d28107021a 0x4a084c055003a 0xa408482dd01fe) (w 0x24da07fc01d019a 0xb740098b830946 0x4260af8769021a 0x144406b81c10c0d)))))) (q (q (q (q (q (w 0x7c4290831f135a 0x3dc00983071706 0x104428810905ba 0xf8c00c80ff1096) (w 0x74066802902be 0x854009404180aa 0x154020803305ba 0x4260c087a281ff)) (q (w 0xcc07f87af108a 0x12a2020c0550082 0x20bc11281a70352 0x19a02ac3e30916) (w 0x2e0c02940418082 0x1040be82dd0026 0x1f9c020c02902be 0x192c48a81ba80a7))) (q (q (w 0x115c0a2809704b2 0xa402080bf0ada 0xec2033c0cd003a 0xaf41ae879d05fe) (w 0x1ff41ce80d901b6 0x1bbc3fb895d03fe 0x10438286690972 0x2fc03380290066)) (q (w 0x10400e80cd00a6 0x1fbc020815f05c6 0x10408f401d8082 0x133c2d2401d803a) (w 0x10421e801c80a7 0x66c11787c0803b 0x15942dc8a6a8083 0xfa033c5e30bc2)))) (q (q (q (w 0x74066847f0202 0xfe01484d713ce 0x1dda04bc2810f45 0x1d540d28429021a) (w 0x1bbc2e385ad1026 0x27c451185150972 0x7426b803f0fbe 0x2f7c013403f8052)) (q (w 0x57c40387a1101e 0xa6c04d80c0804f 0x3fe04180c182d6 0xcc4ae8afd01b6) (w 0x12e4377865113e2 0x137c31c85330bf6 0xfc16e8013004e 0x1424149403f803a))) (q (q (w 0x4fc4d880f50203 0x8944e480550bc6 0xf8c22389bf0032 0x9d4080405588fe) (w 0x3dc3a0813f1802 0x642778145044a 0x132457c401987c6 0x36c10e82a10182)) (q (w 0x17ec31c895d15fa 0x14cc26f86510dde 0xcc23f815f0972 0x57c02a82c10ae2) (w 0x4c014847f028a 0x33401f801d05ba 0x25bc03a875080ab 0x24407ac013048e))))) (q (q (q (q (w 0x154009801d004e 0x5ec0b4405585ba 0x87421684290992 0x1f7c009831b07f6) (w 0x660af801905ba 0x21645c882bd03ed 0xbb412385670486 0xb7400980270106)) (q (w 0xa402a84df0032 0x66066803f003a 0x12c423e8a111845 0x1f7c1fd402788fe) (w 0x4c45a6403f809e 0x120426684770d3a 0x9c0048175041e 0x334013803f02e6))) (q (q (w 0x640b9801d0052 0x52c01b8006807f 0xdf400785e305a2 0xcc40dd842d0262) (w 0x308c4cc838308ee 0x1204417800902e6 0x2be4456400784e6 0x133412383970662)) (q (w 0xb7400981730912 0x514003804f02f2 0x6401f82730902 0xa40af80cd003a) (w 0x2082007c7e7000f 0x14cc2fd875f0266 0x1c00e800f00ca 0xfe05783b08033)))) (q (q (q (w 0x282426287f10f3a 0x17ec48c875f021a 0x13e26f85fd0a66 0x643fb800f00ca) (w 0x94003801d0052 0x120c41a4007800e 0x20d45b588c8801f 0x4414486ce8033)) (q (w 0x76401a813b0f2a 0x1f9c585881b069a 0x200c3d08805101a 0x14cc2fd84b90d46) (w 0x17ec065883c803b 0x1be43d140558a66 0x8ac2a186548197 0x24f400989ad03e2))) (q (q (w 0xe5c01a800505ba 0x1fc0fa40cd8cd2 0x225c55d87950a5e 0x2345b5800f005e) (w 0x35c0668925106a 0x15c42e480550196 0x13740e585330bf6 0xcb44c784fc801f)) (q (w 0x225c50983c900ee 0x126c3728533140e 0x20ea03fc6690ada 0x4c03f87ab0116) (w 0x126c37284e305ba 0xcc04380d901b6 0x23400c407f800e 0x14cc343805500fe)))))))) (q (q (q (q (q (q (q (w 0x1c26e81cb0066 0x1c293895f001e 0x1fbc57080ce801f 0x257c00e800f0fda) (w 0x72c29985270d0e 0x15c42e4800709ba 0x137416e88de801f 0xaec2154019800e)) (q (w 0x22c4083870a803b 0x25442f183fd056e 0x743af848b0432 0x252c0f380eb0032) (w 0x1c26e855711be 0x41c3a94019801e 0xd8416e80131252 0x20143f380350006))) (q (q (w 0x24e4172830880ab 0xbb43b8876b0486 0x20c497810d0232 0x18e4003815f1252) (w 0x1543d1807f89be 0x1c00788eb0032 0xd840018034810f 0x22e494810708a6)) (q (w 0x2e0c49c81c30181 0x22c42588451092 0x21c24582dd0026 0x17ec25c865102be) (w 0x15426f86390a66 0x1c00788eb0032 0x8244718a20810f 0x1fc388810d003a)))) (q (q (q (w 0x1fbc29985fb0ebe 0xec203fc79d0fe2 0xadc2a18465053a 0x9942d585e10bba) (w 0x26fc1e0859b0b2a 0x1fdc58e807f0916 0x21c3fa87f10f3a 0x6424d86e500aa)) (q (w 0x15c4003800f11d6 0x4c16e87ee801f 0xdd441b85f08033 0x3c0ac4055823a) (w 0x4c52380c080ff 0x57c01a801105ba 0x14cc2fd84b90ca2 0x1fe442c84df0c72))) (q (q (w 0x3c1ea8087800e 0x59c25f407f80fe 0x114c1e0834700b6 0x4343b4848b1162) (w 0x5b202dc315020e 0x200a007c07f001e 0x1c2a03fc81313da 0xaf42e982ff041a)) (q (w 0x210c2d681ad079e 0x15c40ae87ab106e 0x4425c86fd0d46 0x2882045c07f006a) (w 0x238c0d8862b1186 0x1ebc42288510c32 0x1bf441a808d100a 0x17f429985fb0972))))) (q (q (q (q (w 0x39a065c00f09be 0x1fb42998687023a 0x15c4065807f0116 0x1aaa03fc00f000e) (w 0x41c056845104ce 0x282c1418afd1252 0xb7400180fb0026 0x190c3f384dd006a)) (q (w 0x204c4058099079e 0x12e4351815f100e 0x1c007849b0dca 0x22e31d85d28007) (w 0xb7404cc0ff0025 0x18e429985fb10c2 0x194426f80350022 0x2a42e940cb8972))) (q (q (w 0x6b415e862b0baa 0x14ac4f480cb0b5a 0x12e437e86a30ae2 0x174c3ce863a8153) (w 0x1ff42d681ad057a 0x15c400180a90406 0x3c25c86fd0d46 0x1374295807f0a3e)) (q (w 0x26ac2e94003800e 0x16b415e862b0baa 0xc40287af10a2 0x14ac00784b90dfa) (w 0x207c40540038ae2 0x21ca03fc80f1026 0x48404340a987aa 0xc003807f0152)))) (q (q (q (w 0x1a643fc407f801e 0x2a403f85ad0fea 0x1fe001800f000e 0xc03f8b370031) (w 0x190c1e74003801e 0x1b942cb80b704ce 0x14cc341849b11b2 0x201c4098b0b0b5a)) (q (w 0x1b3c12185548033 0x24a4041837505da 0x300c59a853506d6 0xd400882dd0026) (w 0x21bc26887c90ae2 0x1ff4293895f10d6 0x1c00780030032 0x1bf4235808a80ff))) (q (q (w 0xaf425c862b0ada 0x67c24b40838f7a 0x2afc3638119022a 0x84404182dd0026) (w 0x18ac37e85d309ce 0x15c401a80110972 0x7240eb4087857a 0xafc3fa87f10f3a)) (q (w 0x1bbc37e846b08ce 0x16b425c856d0106 0x15c403f85ad010e 0x1c00780030032) (w 0x20e2bb886c80ff 0xf1c43381c911e5 0x11ac23382110106 0x18ac2d6856d0ba6)))))) (q (q (q (q (q (w 0x1bbc37e80a9057a 0x1c00c807f0972 0x75a00cc003001e 0x72415f802f07e6) (w 0x1bbc37e895f0d5e 0x12e429382bd0d06 0x211442488510b5a 0x249442588050f5e)) (q (w 0x1c00780030032 0x7b410885308007 0x1dbc214874c801f 0xbe32c849e8033) (w 0x41c5ee81e911d1 0x155c07c870b0482 0xbc15b894b03ce 0x1c26e88df01d6))) (q (q (w 0x1fe2148754805f 0x10c53d40839232 0x1ddc4ec801d045a 0x20c07c87550852) (w 0x204c0af85330bf6 0xc295802f10c2 0x1aa447582f8805f 0x6da039c42900e6)) (q (w 0x1e843f3873f00ea 0x2582043c003100e 0xc540fe81c50036 0x62430b80330c4a) (w 0x643a787490e72 0x1cc38a401b8452 0x17ec00d842900ea 0x4a00dc0070a66)))) (q (q (q (w 0xc172801b0122 0x19200dc2b90576 0x7c4036407385ba 0x1dbc3ac876b09a2) (w 0xbc00d406d8ee2 0xb743af401b810e 0xb743f881aa8117 0x10c00a8265047a)) (q (w 0x2084504819d0412 0x17ec045801d098a 0x22e26f85fd0a66 0x90c036802b0039) (w 0x17ec2b8808b0026 0xa015c0f90a66 0x914394406d80e6 0x125451a806d0026))) (q (q (w 0x21c00d80f90056 0xc003852712be 0x994217401b805e 0x10a43bb810d1412) (w 0x137c2fe80830eaa 0xc017801b1026 0x15fc10982488037 0xae28b82e5165e)) (q (w 0x201c017c4b90db2 0x202c00d880f0f42 0x392036c52b000e 0x1ce07c873f049e) (w 0x1c7c2a383d916ad 0x1cfc1728075165e 0x1e8440384b90db2 0x268c36b801f00e6))))) (q (q (q (q (w 0x1cc036880d1616 0x6c001880b101e 0x1b6003849b12f2 0x1d2439c802b0e99) (w 0x1b6429584870ea2 0x4f400e40838972 0x792043c5330bf6 0x6543f084cd0a86)) (q (w 0x1c4c0438735092a 0x145c1278247049a 0x1b643a887490e9a 0x93c07e408b8972) (w 0x9940fc40918ee6 0x8b41048043002a 0x13144108a09033a 0x17f429985fb003a))) (q (q (w 0x121c045404389be 0x6c295808301f2 0x20e0368003000e 0x12542a185250bc9) (w 0x1d443a68735165e 0x18941ec81c48117 0x185c346801f0e2a 0x1dac26889a300ea)) (q (w 0x22dc48e87710eb2 0xb94045849b12f2 0x2a625c86d9056e 0x20ec03a811d042d) (w 0x20fc07188c68197 0x145c2bf40cd92e6 0x108401980cb019a 0x64c4e28027072e)))) (q (q (q (w 0x1b64172808b0152 0xadc29985fb0972 0x2caa045c2b90576 0x91c30b868d003e) (w 0x1d3426889a3001e 0x1d3c3a887490e72 0x7044d18852801f 0x4c11f81e10762)) (q (w 0x6740f3806904ca 0x20845048043157e 0x57c048810d003a 0x126c4bc85330bf6) (w 0x3e412084df0bfa 0xcc1f080cc8153 0x19401383970842 0x3c0548193138a))) (q (q (w 0x1b4041808b01f2 0x126c4bc801b0006 0x3e003852712be 0x1f24430802f10d5) (w 0x1ff2013c52b10e6 0x1c01381fb0f46 0x9e00d800f10e6 0x18941ba89290389)) (q (w 0x1f2443086170be2 0x268c40982b9003e 0x21ac43784d10d1a 0xbe439849b12f2) (w 0x3e40fd824d16ad 0x268c346801f005e 0x21cc013886f09a2 0x3c43588610f92))))))) (q (q (q (q (q (q (w 0x6c003849b12f2 0x174c239863a801f 0x24643b080f90d5e 0x17243d0873f0852) (w 0x14ac2d686fd0ae2 0x6e00784b90006 0x161c2a8851510f9 0x150c10883710032)) (q (w 0x1abc2e982410086 0x16b400d82bd0c56 0x12e424d86fd12f2 0xc2b8800f000e) (w 0x152c30d401b8a56 0x99c48c863f0ba6 0x201c2e4873f0852 0x1b942cb80b70f42))) (q (q (w 0x12e424d86830dfa 0x7e2d6880d1616 0xcc0e4818d04ed 0x1d340c484d10bee) (w 0x12e4377874f0e72 0xbe3de8550804f 0x37a036c79b0b19 0x1c5408c8b8d0cce)) (q (w 0x5ac05680190eb2 0x13c04b84c11042 0x19e42fd800702be 0x20e1dd83970a66) (w 0x6404b8b8d028d 0xe5c041814300ca 0x844013802f00da 0x174c2a184e706e2)))) (q (q (q (w 0x1bbc37e86790482 0x12e4299862b0d5e 0xaf42d685710b92 0x1c001801b003e) (w 0x203a00dc00f02be 0x7e2d6880b0d32 0x19409087c10aa1 0xdc42e48043041e)) (q (w 0x1bf42e982110d5e 0x18ac2d682bd0972 0x7241f988f2804f 0x151443384d10d06) (w 0x174c1b88211004e 0x18ac35786ef0dfa 0x7c15e85ad0972 0x3c003801b0006))) (q (q (w 0x114422b86ae8007 0x1a0c2cb83c10532 0x41c24d86e50b5a 0x6e3d28644801f) (w 0x4400fc26b07cd 0x1e844038acd006a 0x1c40181170236 0xadc49a85e2804f)) (q (w 0x1254081897300e6 0x12e436c8027100a 0x2ff420380071016 0xb740088098804f) (w 0x20dc5708639006a 0x17ec25c865109be 0x1c8a017c11d0a66 0xb7451a801307b2))))) (q (q (q (q (w 0x7ea021c8370f56 0x14ac16e80130056 0x305a015c4b90db2 0x5dc0ca83311332) (w 0x1c8a036c49500ea 0xac246806d0d8a 0x1254021883f0a2e 0x1b64570802f011a)) (q (w 0x20ec3d588370972 0x2ff42038027023a 0x2fca013c003000e 0x115c2298447068e) (w 0x202c16e80130942 0x14cc33c84b90d46 0xae00380030fce 0xf8c017ca650065))) (q (q (w 0xac40284bd0782 0x14cc503880b0006 0xca015c813000e 0x111c0b383c1081e) (w 0x257422b80c108a2 0xd400980110942 0x1a8c328810705ba 0x281c2fd84b90dde)) (q (w 0x10e26f86390a66 0xcc25084570495 0x10c3fa80bf00e7 0x281c25c86a3020e) (w 0x22c43b440438a66 0x644244083897a 0x15e23f80568033 0x6600c812b0a65)))) (q (q (q (w 0xb743af80e90fdd 0x114c1a380190026 0x20c1f1803300ae 0x41c00180070086) (w 0x248c2234019821a 0x12e4351810700e6 0x10e4358533140e 0x1ddc021807f10a1)) (q (w 0x41c015810d0032 0x660038003004e 0x22c422b89e10ee5 0x12e435183e3088e) (w 0xb7405287f88087 0x59c06d80c10026 0x10c019895d13ae 0x12e43778651021a))) (q (q (w 0x137c31c85330bf6 0xc01381070056 0x1c52009c019000e 0x145c03a809115f6) (w 0x1da43b9892f0e6a 0x12e436c810d02be 0x16e02d88488087 0x11dc03681930109)) (q (w 0x19e4003804300b6 0xc1f1803307ba 0x14cc083810d0106 0x9c083802b0026) (w 0xe3c43540138032 0x2582021c87310c2 0xcc02dc4bf02ce 0x12042298447068e)))))) (q (q (q (q (q (w 0x21ac3bb804310a2 0xac08680190026 0x41c0018007004e 0xd9407d80348027) (w 0x276c2db80aa8033 0x57c2ab895105c6 0x1fb45ba87f6804f 0x9c26d88790782)) (q (w 0x35c343804d0b52 0x187429985fb02d6 0x1c244f4896a804f 0x1d418a80790fde) (w 0x2a9c3fa87f10f3a 0x9c01987ed0e7a 0x5450384b90d46 0x187429985fb02d6))) (q (q (w 0x9e0038003034a 0x692015c06b0125 0x4cc3f740438026 0x269c29985fb02d6) (w 0x9e00980270086 0x9e01380430ff9 0x1ae2ab86590455 0x1e44f483f308b9)) (q (w 0x12841b684a114e6 0x1c7403a87ef0cd2 0x3643f8879d0056 0x1a8c05f80330e7a) (w 0x17ec0b58015140e 0x12e432887e70a66 0x9c02180130c3a 0x10c3fe80070006)))) (q (q (q (w 0x561de806a8027 0xd41e7801104d5 0x201c51a81b6804f 0x9c04681710f42) (w 0x12e408d81170d46 0x101c40387a11006 0x1084046402b809a 0x12e435180270e8a)) (q (w 0x46408a87ab106e 0x4c0d2802b023a 0x1c2a015c0070006 0x1f9c15e820301e6) (w 0x5ac295892900f2 0xac29985fb15c2 0x101a021c0130b92 0x32436b406d8206))) (q (q (w 0x55418a806d12e6 0x1bbc351880b1006 0x25e42998a070972 0x11a036c0330936) (w 0x25840c080db03d6 0x454315883b106e 0x1b415e811d0232 0xcc001852b0342)) (q (w 0x137c2fe849b12f2 0x11e00980070086 0x692036c22d0f45 0x3643d64047808e) (w 0x1fc430e86b90e16 0x1f9c15e820315c2 0xc0218033008e 0x203a021c0130b92))))) (q (q (q (q (w 0x16a023c3b90852 0x11a039c803069a 0x764455876104d6 0x1e8440386f7083e) (w 0x187406c80db0e7e 0x200c406815500e6 0x12e435180331016 0x25ca023c5330bf6)) (q (w 0x23402a8429049a 0x1a8c4b0802701b6 0x45408c84070c56 0x1d1441b87ab1076) (w 0x5aa013c11d0972 0x18ac013870b00da 0x14cc2fd8047057a 0x4c003802b0066))) (q (q (w 0x1940ab40278086 0x1fdc3f3804f0fda 0x4c2e48043004e 0xd94078873e804f) (w 0x115c16385d68057 0x36c22982890246 0x25841a38049015a 0x1bf4328843300b6)) (q (w 0xac01981070972 0xc0138013020e 0x1c40587a1100e 0xa2455582c48057) (w 0x5aa021c07706e6 0x14cc2fd802b01a6 0x12401e402b82be 0xf65c6839506ce)))) (q (q (q (w 0xd9407880190a09 0x36c01e4019820e 0x13a427385d2807b 0x25e40d08108808f) (w 0x12e437e80470936 0x1c00c8033057a 0x4c01580270006 0x824023863c8033)) (q (w 0x1ae438586fd015e 0xaf431584b90c3a 0x4c001802b0032 0x1032015c7e70033) (w 0x9b41e0835d065a 0x275c22b816708a2 0x1943f784a10cd2 0x43408c875f0f3a))) (q (q (w 0x281c2fd86a3020e 0x12e437e80470a66 0xac15e80bf0066 0xc00980270032) (w 0x187405787ac8033 0x11c00c86b90e16 0xaf431584b90dfa 0xe00180130056)) (q (w 0xba009c61f07d5 0x122c45884470782 0x9e0ed80028033 0x1dbc015c3af0e99) (w 0xc01381750a92 0x207c421402f800e 0x209c3a2883f00ea 0xe34017870f02a2))))))))) (q (q (q (q (q (q (q (w 0xc0af80270012 0x12fc0b28960809f 0x2ec02ac009071a 0xe342998a0700b7) (w 0xf0c2da406d8012 0x1ba425c86ef093a 0x14cc503805b0cbe 0x15202dc009071a)) (q (w 0x172c1004055869a 0xac2a440739126 0x12fc21d84128057 0xe340b08163062a) (w 0x242998a07005e 0x18c5c640778006 0x25841a7816501b6 0x14cc33c81a100aa))) (q (q (w 0xe341e5849b12f2 0x11044ae80638012 0x105451a8457093a 0x12e4377815f04e6) (w 0xc4203fc5330d0e 0x5cc24a84cd072e 0x16c26a40838a2e 0x20c583868d00aa)) (q (w 0x241c684890a2e 0x12e436c815f04e6 0x73202ac49b12f2 0x9c017807700fe) (w 0x16e0038003009e 0x1a1c22080630939 0x13c01780770a66 0xbc03680070006)))) (q (q (q (w 0x44402340638006 0x15402d806309ce 0x1fc25c86fd0db2 0x13c013802f00ee) (w 0xeaa023c0070006 0x1bbc36c839f00e6 0x1d4421804f8972 0x5444138745107e)) (q (w 0x11c40187ab106e 0xbc013800302be 0x244b0838c804f 0xbe0af815b02c2) (w 0x11e2fd88850f45 0x59425f83470d39 0x14cc3f7804700ab 0x9c0ba8057005e))) (q (q (w 0x57c003815b02fa 0x11e0018009071a 0x26fc0bf814d076d 0x1a41e080a7013e) (w 0xe340af816f0826 0xecc50385fb0012 0x524082405b82e6 0xe5c1a38b0508a6)) (q (w 0x35c0b28b8d097e 0x2dc401c825d00b6 0x5cc47280470706 0x180c4e885330cf2) (w 0x5d402b802f068a 0x56c0be8315004e 0x241c6815f000e 0xe6c18840398006))))) (q (q (q (q (w 0x271c20980790172 0x1b64004838d02de 0x14cc50385fb0972 0x21143d78055073e) (w 0x145c0be817500ae 0xe340af815b062a 0x1a3426780950012 0xe3418a8039109a)) (q (w 0x14cc50384b90dde 0x56c004849b12f2 0x5f4003802f02be 0x57c24880270006) (w 0x14b40cc40398006 0x19c433e8355075a 0x12fc1b3804b04d6 0x59406d80d9171a))) (q (q (w 0xe3418a804f0f9e 0x14cc33c81790012 0x57c0ad849b12f2 0x1c2c0be88450f5e) (w 0x20140178039057a 0xc013843302fa 0xac061402f800e 0x9c001802f02be)) (q (w 0x27ac2264007800e 0x10440b284bf068e 0x281c004838d062a 0x30c00384810a66) (w 0x9c001802f02be 0x18e404d820a8007 0x9e18c814e800f 0x1fda015ca5b0931)))) (q (q (q (w 0x6ea017c7ef0372 0xe626c81370a3e 0x272023c3d50f25 0xd0c1c383150d66) (w 0x27a433484a10112 0x97a025c53311b2 0x8a401640558452 0x15e1148af4805b)) (q (w 0x34202dc22901a9 0x8a407a40638452 0x1b6004838c80d3 0x1aa039c04d0605) (w 0x155c36f8015082e 0x11e0238788802b 0x189a035c2cf1625 0xc040dc40778852))) (q (q (w 0x6d413c82ae80f3 0xbf429083e9005a 0x1f5426c81370072 0x15ea014c0290676) (w 0xc023402d848e 0x11e00189428073 0x14a020c19d0081 0x150c3638b3504c6)) (q (w 0x16dc2f085dd056e 0xc9c48a83130376 0x3e4104808680a7 0xbca00ec2bb003a) (w 0x1714016828506de 0x1ad436a84d30b2e 0x1b945d285f7052e 0xae432886d90c72)))))) (q (q (q (q (q (w 0x7ec25c84df0936 0x2e8c0fd407f848e 0x16a041c24709be 0x31a006c603001a) (w 0x1e8c3bf405b857a 0xb7c02240858006 0xe416f89a6810f 0x21201cc03915ca)) (q (w 0xaec0fd40898faa 0x1fe43f380650ebe 0x1c5a045c0390112 0x145c36e8737052a) (w 0xe4001878f0f26 0x23604582df0112 0xaec30e803f0d71 0x1dfc3af801d021a))) (q (q (w 0x1f9c3ce87f100ca 0x763ea87a30072 0x20c0f8807f0045 0x1e043c5877909e6) (w 0x22c00e82df0006 0x22c0018c15011a 0xe61c98716803b 0x1e2460588ef0379)) (q (w 0x7201fc003003a 0x1d439b407f837a 0xfe01f80030107 0x7401f804f0f2d) (w 0x1e3c3c587790f02 0x2be401c403f8006 0x145c03f8247007e 0x740368b0f0f1e)))) (q (q (q (w 0x75402840398006 0x70426786ed031a 0x103418685110a16 0x1f4c03d80810172) (w 0x20cc14283710a2a 0x2374503807f048e 0xe7c43b86d90c6a 0xcec25c85c30a66)) (q (w 0x1e2c3bc87810a56 0x7403687891816 0x7c42a38ba4807f 0x18d403f82471066) (w 0xfc28085c30bf2 0x1de43c0801d0f12 0xe427980030f16 0x61c2a784f8807f))) (q (q (w 0xeac0708ba108e2 0x91c0418797057a 0xe7c36c86fd00fe 0x1de43c0801d0972) (w 0x12ec04780030f16 0x18d4564403f807e 0x1fc57c85c30a06 0x1c5c1d28a3b0072)) (q (w 0x9416f8003007e 0x940018c15003a 0x2d0413e401d803a 0x74c07680310526) (w 0x160128173000a 0xaf452083431555 0x89c4fc40398c56 0x6140308b13006e))))) (q (q (q (q (w 0x3b45a08b330766 0x10a43c480350062 0xc6001877f003a 0x95c2908a4d1129) (w 0x18c37a84d71626 0x74042877f0586 0xb4403540378006 0x27a401c8797006e)) (q (w 0x14cc25c88d90dfa 0x1e2c3bc8781010a 0xc416184290f12 0xde00e80030efe) (w 0x1e2c3c0805b0f2d 0x2e7c07c40398006 0x257c31a80530482 0x1de400e85270b86))) (q (q (w 0x8c0f884f30f16 0x1e8c0f880390f02 0xc43c080370046 0xc39b80030efe) (w 0x64400187368063 0xe8c1a540318062 0xde00187170f12 0x7401b84290e6d)) (q (w 0x15b2018c0030062 0xa543c489e906f2 0x91412187170bee 0x1de429980f911b2) (w 0xc3c082bb0f16 0x21401887570e6e 0x17dc1bc40318006 0xba4024870a806f)))) (q (q (q (w 0x7bc03d8231097e 0x2c406e86050002 0x2584503863914ca 0x44036853309be) (w 0x1e043bf8789006a 0x1e3c04280310ef2 0xc00e80770006 0x600187370062)) (q (w 0x135c0f881271629 0x3a004c0090a02 0x81c4618057099e 0x174c44385510a86) (w 0x124402386af0076 0x14004852b001a 0x1de43c0857105d6 0x17f425c86fd0f16))) (q (q (w 0xb0c3c4860309be 0x74001877f068a 0x2cc11e400585ce 0x2afc03d80810c52) (w 0xb9c45f80170d8e 0x1401181f105d6 0x18e427987790f02 0x7403b800309be)) (q (w 0x404280310006 0x21c000c0030e6e 0x1605e871c8007 0x409489e30031) (w 0x28c1ca40098006 0x10341f583cb086a 0x2c01983150942 0x237450389e9000a))))))) (q (q (q (q (q (q (w 0x12e42e185330d46 0x1fbc3f8879d0fda 0x1ff418a80b48017 0x10cc05f80090066) (w 0x22400180010016 0x90c01b40098fde 0x19a41ce87110ada 0x2243f8879d0017)) (q (w 0x1f9c004875f0fde 0x740c7873c8013 0x1fd4004800d8002 0x2dc3eb8032801f) (w 0x130c31e8073015e 0x3e435c8a070412 0x1fb44ba81130a66 0x1943af82bb001e))) (q (q (w 0x1f9c3f887f50012 0xb7c0018001003a 0xe5c27840098002 0x23945358669000a) (w 0xc00e848b0706 0x2db402540058012 0x7401487fd0fee 0x2fc01984330fe2)) (q (w 0x14005875e801f 0x2400187d5001e 0x43f8879d0fce 0x4c0df40058fde) (w 0x236429a89e90e0a 0x1fdc5b68533069a 0x13cc001805f0faa 0x43f8801d0012)))) (q (q (q (w 0x2b0c00287ed0fde 0xb7c3f780050fda 0x2e00680058002 0x1d7c0898abf0fa9) (w 0x2c3f6802f00ca 0x1f9c032875f0576 0x12ec00480030002 0x1bc00082df000a)) (q (w 0xe16480018002 0x2002c6eb0001 0x1ffc000400985ae 0x3616d80008017) (w 0x2007c2b30001 0x248400040118552 0x5e34b80008027 0x1fb2000c2cb0001))) (q (q (w 0x78c11a40198142 0x8e1ec871c803b 0x7a014c21b00b9 0x11200fc0ad0236) (w 0x71c00e402f8012 0x10a00ecaa50c46 0xc5401e403180fa 0xb442c4033815a)) (q (w 0x2b3a016c4e509ce 0x26bc32c853f082e 0x178c5a385b70022 0x134525800112a2) (w 0xbc2ab80150396 0x5601780788023 0xd94096800f1759 0x43c3f6400f87c6))))) (q (q (q (q (w 0x1cf201ac0650ebe 0x5c00240378012 0x13641f184a90042 0xbc0c14005805e) (w 0xbc002802a8043 0x16ec19f87ea800b 0x1fe43fa87bf048e 0xbc00587ef017e)) (q (w 0x1074007402b800a 0x77c00b890701de 0x3e01b802f07c6 0x90412281dd0e39) (w 0x155c36f805d0016 0x1ff200bc02f0016 0x1fd418a8017016a 0x3c3f5877f0fde))) (q (q (w 0xac0028433005e 0x244db40058012 0x5e017805e801f 0x15b44948439097d) (w 0x1fbc3f687f50f7e 0x5c00580110fd6 0x163bf800f000a 0x3e3f78ac30fd9)) (q (w 0x1ff42998029035d 0x2c3ce87f10fde 0x16004877f000a 0x4633d8033098d) (w 0x155c00d80551259 0xdc03a802f0016 0xe9419f4017802a 0x2be43fa871d0ff2)))) (q (q (q (w 0x4c00a801700d2 0x1d41e2847f0fd6 0x1401b802f0016 0x2c340d98b3c8027) (w 0x194c31881c103ce 0x1efc3af8247058e 0x843fe80650ff2 0x14017800b09b2)) (q (w 0x4436840158026 0xb1c264871d00e2 0x1943fa87bf0ebe 0x2c3ce87f10ffa) (w 0x27c43f58433006e 0x142958013002a 0x4401a800a8023 0x94004877f000a))) (q (q (w 0xb40c540058012 0x18d402084b90db2 0x4600587f90b86 0x13c4535800300cd) (w 0x115c1cb871d0002 0xbc382866907b2 0x1fbc3f8879d0022 0x7400340018016)) (q (w 0x18d406d80d90062 0x1fac2e184df018a 0x1fbc3fb87fd017e 0xbc005879d0fe2) (w 0x3c00084f3000a 0x273c49440018002 0x2c3df856d097e 0x1fac00087f50fde)))))) (q (q (q (w 0x7a001c02f017e 0x5ac260834d004e 0x23743f8879d0f7e 0x1fd43f687f70b86) (w 0x1fbc29985fb0016 0x1dfc0018001000a 0x6004848f0012 0x2c3ce87f10045)) (q (w 0x401b80750007 0x19454d40078efe 0x2c0cb84a500b2 0xc0038001006e) (w 0x149c34880188007 0xc0038001000a 0xebc13940038efe 0x264c00080370006))) (w 0x680090006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h32 h39 h55 h59 h60 h61 h95 h96 h97 h108 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4054,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,(R u108 (R u98 Z2157 98) 108),Z3422⟩,⟨(R u39 Z319 39),(R u82 Z1322 82),Z2359,Z3703⟩,⟨(R u108 Z600 108),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z792,(R u98 Z1948 98),Z2897,Z3965⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1119 82),(R u108 Z2256 108),Z3496⟩,⟨Z401,(R (R Z1470 u31 31) u61 61),Z2379,Z3756⟩,⟨Z638,Z1781,Z2679,Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2019 39),Z2958,Z3985⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R Z2300 u61 61),Z3560⟩,⟨(R u65 Z446 65),Z1510,(R (R Z2458 u44 44) u64 64),Z3797⟩,⟨Z670,(R u108 (R u98 Z1839 98) 108),(R (R Z2752 u119 119) u125 125),(R Z3926 u12 12)⟩,⟨Z917,Z2064,(R Z3015 u124 124),Z4009⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,(R Z1230 u96 96),Z2335,Z3637⟩,⟨Z539,(R u127 (R u95 Z1599 95) 127),Z2541,Z3831⟩,⟨Z725,(R (R Z1901 u97 97) u103 103),Z2789,Z3945⟩,⟨(R u82 Z1009 82),Z2100,(R (R Z3226 u125 125) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),Z2170,Z3460⟩,⟨Z331,(R u82 Z1334 82),Z2364,Z3718⟩,⟨Z619,(R u98 Z1742 98),Z2636,Z3882⟩,⟨Z804,(R u39 Z1962 39),(R (R Z2909 u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R (R u108 Z2270 108) u124 124),Z3505⟩,⟨Z405,(R u95 Z1475 95),(R u63 Z2388 63),Z3762⟩,⟨Z648,(R (R Z1795 u97 97) u103 103),(R Z2699 u124 124),Z3911⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,(R (R Z2964 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,Z2311,Z3594⟩,⟨(R u65 Z452 65),Z1533,(R u108 Z2474 108),Z3803⟩,⟨Z702,(R u39 Z1854 39),Z2761,(R Z3932 u12 12)⟩,⟨Z950,Z2076,Z3177,Z4015⟩⟩,⟨⟨⟨Z300,Z4155,Z300,Z300⟩,(R (R Z1259 u26 26) u27 27),Z2342,Z3649⟩,⟨Z544,(R u32 Z1620 32),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨(R Z747 u31 31),(R u34 Z1910 34),Z2801,Z3952⟩,⟨Z1025,Z2109,Z3317,(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R u18 Z1089 18),(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨Z361,(R u95 Z1384 95),Z2369,Z3735⟩,⟨Z624,(R u39 Z1752 39),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨Z814,(R (R u39 Z1982 39) u55 55),Z2920,Z3976⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,(R (R Z1153 u31 31) u55 55),(R (R u108 Z2275 108) u124 124),Z3536⟩,⟨(R u1 Z421 1),(R u95 Z1485 95),(R u63 (R u39 Z2396 39) 63),Z3771⟩,⟨Z653,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u82 Z903 82),Z2052,Z2971,Z4000⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4140,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1205 u20 20),(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z497,Z1546,Z2499,Z3813⟩,⟨Z707,(R u39 Z1868 39),Z2776,(R Z3936 u12 12)⟩,⟨Z962,Z2086,(R (R Z3198 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,Z1271,Z2348,Z3670⟩,⟨Z548,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨(R Z772 u111 111),(R u34 Z1922 34),Z2859,Z3956⟩,⟨Z1038,Z2117,Z3323,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1108 82),(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z383,Z1453,Z2375,Z3741⟩,⟨Z632,(R u39 Z1765 39),Z2653,Z3899⟩,⟨Z830,(R u39 Z2013 39),(R (R Z2935 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨Z184,Z4126,Z184,Z184⟩,(R u95 Z1157 95),Z2285,Z3543⟩,⟨(R u65 Z437 65),(R u32 Z1502 32),(R u63 (R u39 Z2402 39) 63),Z3789⟩,⟨Z660,(R u98 Z1828 98),Z2736,(R Z3920 u12 12)⟩,⟨(R u82 Z910 82),Z2056,Z2998,Z4005⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,Z2330,Z3620⟩,⟨Z525,(R u127 (R u95 Z1594 95) 127),Z2525,Z3826⟩,⟨Z721,Z1887,Z2782,Z3941⟩,⟨(R u82 Z997 82),Z2093,Z3220,Z4026⟩⟩,⟨⟨(R u39 Z315 39),Z1282,Z2355,Z3686⟩,⟨Z557,(R u34 Z1720 34),Z2604,Z3866⟩,⟨(R u32 Z785 32),(R u98 Z1938 98),(R (R Z2880 u55 55) u64 64),Z3961⟩,⟨Z1046,(R u108 (R u98 Z2145 98) 108),Z3335,(R Z4046 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R u108 (R u98 Z2158 98) 108),Z3424⟩,⟨(R u39 Z320 39),(R u82 Z1323 82),Z2361,Z3704⟩,⟨(R u108 Z606 108),(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3878⟩,⟨(R u32 Z793 32),(R u98 Z1950 98),Z2898,Z3967⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1120 82),(R u108 Z2258 108),Z3498⟩,⟨Z402,(R (R Z1471 u31 31) u61 61),Z2380,Z3758⟩,⟨Z643,Z1782,Z2680,Z3908⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2020 39),(R (R Z2959 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1184 32),(R Z2302 u61 61),Z3561⟩,⟨(R u65 Z447 65),(R u32 Z1514 32),(R Z2459 u64 64),Z3799⟩,⟨Z671,(R u108 (R u98 Z1840 98) 108),Z2753,(R Z3929 u12 12)⟩,⟨Z936,Z2065,(R Z3017 u124 124),Z4010⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,Z1235,Z2337,Z3639⟩,⟨Z541,(R (R u95 Z1600 95) u96 96),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z726,(R (R Z1904 u97 97) u103 103),Z2793,Z3947⟩,⟨(R u82 Z1012 82),Z2102,(R (R Z3227 u125 125) u128 128),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4059,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),Z2185,Z3462⟩,⟨Z332,(R Z1337 u92 92),Z2365,Z3719⟩,⟨Z620,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨Z805,(R u39 Z1965 39),(R (R Z2910 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,(R (R u108 Z2272 108) u124 124),Z3506⟩,⟨Z406,Z1478,(R u63 (R u39 Z2390 39) 63),Z3763⟩,⟨Z650,Z1799,Z2700,Z3912⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z2029,Z2965,Z3997⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4136,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1196 32),Z2320,Z3595⟩,⟨Z455,Z1535,(R u108 Z2479 108),Z3806⟩,⟨Z703,(R u39 Z1855 39),Z2762,(R Z3933 u12 12)⟩,⟨Z952,Z2077,Z3194,Z4016⟩⟩,⟨⟨⟨Z302,Z4157,Z302,Z302⟩,Z1264,Z2343,Z3654⟩,⟨Z545,(R u32 (R u28 Z1623 28) 32),(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨(R Z748 u31 31),(R u34 Z1911 34),Z2802,Z3953⟩,⟨Z1027,(R Z2112 u97 97),Z3318,(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1094 18),(R Z2196 u59 59),Z3467⟩,⟨Z363,(R (R Z1391 u92 92) u123 123),Z2370,Z3737⟩,⟨Z628,Z1754,(R (R Z2646 u119 119) u123 123),(R Z3895 u12 12)⟩,⟨Z816,(R (R u39 Z1983 39) u55 55),Z2921,Z3977⟩⟩,⟨⟨⟨Z173,Z4123,Z173,Z173⟩,(R (R Z1154 u31 31) u55 55),Z2276,Z3538⟩,⟨(R u1 Z423 1),(R u95 Z1487 95),(R u63 Z2398 63),Z3773⟩,⟨Z654,(R Z1824 u44 44),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R u82 Z906 82),Z2053,(R u60 Z2977 60),Z4002⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4141,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1211,(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨Z498,(R Z1547 u96 96),Z2511,Z3816⟩,⟨Z718,Z1872,Z2778,(R Z3937 u12 12)⟩,⟨Z963,Z2088,(R (R Z3199 u61 61) u64 64),Z4023⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4164,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1274,Z2349,Z3680⟩,⟨Z551,(R u34 (R u1 Z1668 1) 34),Z2594,Z3861⟩,⟨Z777,(R u98 Z1932 98),Z2871,Z3957⟩,⟨Z1039,(R u34 Z2122 34),Z3325,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R u108 Z2250 108),Z3491⟩,⟨Z385,Z1455,Z2376,Z3742⟩,⟨Z633,Z1766,(R u60 Z2655 60),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2014 39),(R (R Z2938 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z185,Z4127,Z185,Z185⟩,(R u95 Z1166 95),Z2294,Z3546⟩,⟨(R u65 Z440 65),(R u32 Z1503 32),Z2435,Z3791⟩,⟨Z663,(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),(R Z3922 u12 12)⟩,⟨(R u82 Z912 82),Z2057,Z3001,Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2331,Z3632⟩,⟨Z530,(R u127 (R u95 Z1595 95) 127),(R Z2537 u97 97),Z3827⟩,⟨Z722,Z1888,Z2783,Z3942⟩,⟨(R u82 Z999 82),Z2094,Z3223,Z4027⟩⟩,⟨⟨(R u39 Z316 39),Z1283,Z2356,Z3688⟩,⟨Z558,(R u34 Z1723 34),Z2610,Z3868⟩,⟨Z786,(R u98 Z1942 98),(R (R Z2881 u55 55) u64 64),Z3962⟩,⟨Z1053,(R u98 Z2148 98),Z3337,(R Z4047 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,(R u98 Z2160 98),Z3427⟩,⟨Z328,(R u82 Z1331 82),Z2362,Z3706⟩,⟨(R Z612 u92 92),(R u98 Z1739 98),Z2623,Z3880⟩,⟨(R u32 Z797 32),Z1955,(R (R Z2906 u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),(R u108 Z2262 108),Z3500⟩,⟨Z403,(R (R Z1473 u31 31) u61 61),Z2381,Z3759⟩,⟨Z645,Z1792,Z2692,Z3909⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2021 39),(R (R Z2960 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1190 32),Z2307,Z3589⟩,⟨(R u65 Z449 65),(R u32 Z1515 32),(R (R Z2460 u44 44) u64 64),Z3800⟩,⟨Z700,(R u98 Z1841 98),Z2755,(R Z3930 u12 12)⟩,⟨(R (R Z938 u20 20) u27 27),Z2067,(R u60 (R u28 Z3086 28) 60),Z4011⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,Z1254,Z2339,Z3641⟩,⟨Z542,(R u32 (R u28 Z1617 28) 32),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z729,Z1905,Z2794,Z3950⟩,⟨(R Z1021 u92 92),Z2103,(R Z3229 u128 128),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R (R Z2191 u44 44) u59 59),Z3463⟩,⟨(R Z352 u103 103),(R u95 Z1378 95),Z2367,Z3722⟩,⟨Z621,Z1746,(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨Z807,(R u39 Z1971 39),(R Z2911 u128 128),Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1132,(R (R u108 Z2273 108) u124 124),Z3521⟩,⟨(R u1 Z417 1),Z1479,(R u63 Z2392 63),Z3764⟩,⟨Z651,(R u34 Z1800 34),Z2719,Z3913⟩,⟨(R u82 Z901 82),Z2037,(R u60 Z2966 60),Z3998⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4137,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1197 32),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z486,Z1536,(R (R Z2485 u111 111) u128 128),Z3808⟩,⟨Z705,(R u39 Z1866 39),Z2767,(R Z3934 u12 12)⟩,⟨Z953,Z2080,Z3196,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4158,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1265,Z2344,Z3665⟩,⟨Z546,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R Z749 u31 31),(R u34 Z1916 34),Z2804,Z3954⟩,⟨Z1032,(R Z2114 u97 97),Z3319,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R u108 Z2198 108),Z3473⟩,⟨Z380,Z1447,Z2371,Z3738⟩,⟨Z630,(R u39 Z1763 39),Z2647,Z3896⟩,⟨Z818,(R (R u39 Z1984 39) u55 55),(R (R Z2933 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨Z174,Z4124,Z174,Z174⟩,(R (R Z1155 u31 31) u55 55),Z2281,Z3540⟩,⟨(R u1 Z424 1),Z1490,(R u63 (R u39 Z2399 39) 63),Z3774⟩,⟨Z657,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),(R Z3918 u12 12)⟩,⟨(R u82 Z907 82),Z2054,(R Z2990 u26 26),Z4003⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1212,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R Z509 u66 66),(R Z1548 u96 96),Z2512,Z3817⟩,⟨Z719,Z1877,Z2779,(R Z3939 u12 12)⟩,⟨Z964,Z2089,(R (R Z3200 u61 61) u64 64),Z4024⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4166,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1277,Z2351,Z3683⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),Z2597,Z3863⟩,⟨(R u32 Z780 32),(R u98 Z1936 98),Z2872,Z3958⟩,⟨Z1043,(R u34 Z2125 34),Z3327,(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),(R u108 Z2253 108),Z3493⟩,⟨Z386,Z1464,Z2377,Z3745⟩,⟨Z634,Z1770,(R u60 Z2664 60),(R Z3901 u27 27)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2016 39),Z2946,(R Z3983 u27 27)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4128,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u95 Z1169 95),(R Z2297 u61 61),Z3553⟩,⟨(R u65 Z441 65),(R u32 Z1504 32),Z2450,Z3793⟩,⟨Z664,(R u108 (R u98 Z1836 98) 108),(R (R Z2748 u119 119) u125 125),(R (R Z3923 u12 12) u27 27)⟩,⟨(R u82 Z914 82),(R Z2059 u103 103),Z3010,Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,Z2332,Z3633⟩,⟨(R (R Z533 u12 12) u27 27),(R u127 (R u95 Z1597 95) 127),(R Z2538 u97 97),Z3829⟩,⟨Z723,Z1898,Z2787,Z3943⟩,⟨(R u82 Z1000 82),Z2096,(R (R Z3224 u125 125) u128 128),Z4028⟩⟩,⟨⟨Z317,Z1286,Z2357,Z3696⟩,⟨Z564,(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨(R u32 Z787 32),(R u98 Z1943 98),(R (R Z2883 u55 55) u64 64),Z3963⟩,⟨Z1058,(R u98 Z2151 98),Z3339,(R Z4049 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u98 Z2163 98),Z3445⟩,⟨Z329,(R u82 Z1332 82),Z2363,Z3716⟩,⟨Z618,(R u98 Z1740 98),Z2630,Z3881⟩,⟨(R Z799 u12 12),(R u39 Z1959 39),(R (R Z2907 u119 119) u128 128),Z3971⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1126,(R u108 Z2267 108),Z3503⟩,⟨Z404,(R u95 Z1474 95),(R u63 Z2385 63),Z3760⟩,⟨Z646,(R (R Z1794 u97 97) u103 103),(R Z2697 u124 124),Z3910⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,(R (R Z2961 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4134,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1191 32),Z2309,Z3591⟩,⟨(R u65 Z450 65),(R u32 Z1516 32),(R u108 Z2472 108),Z3801⟩,⟨Z701,Z1852,Z2757,(R Z3931 u12 12)⟩,⟨(R (R Z941 u20 20) u27 27),Z2070,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z4012⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4154,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1256 u26 26) u27 27),Z2341,Z3644⟩,⟨Z543,(R u32 (R u28 Z1618 28) 32),(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨Z735,(R u34 Z1906 34),Z2799,Z3951⟩,⟨Z1023,Z2106,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4061,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1087 18),(R (R Z2193 u44 44) u59 59),Z3464⟩,⟨Z353,Z1381,Z2368,Z3733⟩,⟨Z622,(R u39 Z1751 39),(R Z2644 u123 123),Z3885⟩,⟨Z810,(R (R u39 Z1979 39) u55 55),Z2912,Z3975⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,(R (R Z1151 u31 31) u55 55),(R (R u108 Z2274 108) u124 124),Z3524⟩,⟨(R u1 Z420 1),(R u95 Z1484 95),(R u63 Z2394 63),Z3765⟩,⟨Z652,(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u82 Z902 82),Z2051,(R u60 Z2968 60),Z3999⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1202 32),(R Z2324 u111 111),Z3613⟩,⟨Z492,Z1545,Z2488,Z3810⟩,⟨Z706,(R u39 Z1867 39),Z2768,(R Z3935 u12 12)⟩,⟨Z961,Z2083,Z3197,Z4018⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4161,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1268,Z2345,Z3668⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R Z750 u31 31),(R u34 Z1917 34),Z2805,Z3955⟩,⟨Z1037,(R Z2115 u97 97),Z3321,(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4083,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R u108 Z2200 108),Z3488⟩,⟨Z382,Z1452,Z2374,Z3739⟩,⟨Z631,(R u39 Z1764 39),(R u60 Z2652 60),Z3897⟩,⟨Z821,Z2011,(R (R Z2934 u59 59) u61 61),Z3980⟩⟩,⟨⟨⟨Z175,Z4125,Z175,Z175⟩,Z1156,Z2283,Z3542⟩,⟨(R u1 Z426 1),Z1500,(R u63 Z2401 63),Z3787⟩,⟨Z659,(R u108 (R u98 Z1827 98) 108),Z2732,(R Z3919 u12 12)⟩,⟨(R u82 Z909 82),Z2055,Z2997,Z4004⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,Z2329,Z3619⟩,⟨Z512,(R u127 (R u95 Z1592 95) 127),Z2513,Z3823⟩,⟨Z720,Z1886,Z2781,Z3940⟩,⟨Z966,Z2091,(R (R Z3201 u61 61) u64 64),Z4025⟩⟩,⟨⟨Z314,Z1280,Z2354,Z3684⟩,⟨Z556,(R u34 Z1719 34),Z2598,Z3864⟩,⟨Z781,(R u98 Z1937 98),Z2875,Z3960⟩,⟨Z1044,(R u34 Z2134 34),Z3328,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),(R u108 Z2254 108),Z3495⟩,⟨Z400,(R (R Z1469 u31 31) u61 61),Z2378,Z3749⟩,⟨Z637,Z1780,(R Z2670 u20 20),Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2017 39),Z2948,(R Z3984 u27 27)⟩⟩,⟨⟨⟨Z194,Z4129,Z194,Z194⟩,(R Z1178 u119 119),(R Z2299 u61 61),Z3559⟩,⟨(R u65 Z443 65),Z1509,(R (R Z2456 u44 44) u64 64),Z3794⟩,⟨Z665,(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),(R Z3924 u12 12)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2060 u103 103),(R Z3013 u124 124),Z4008⟩⟩,⟨⟨⟨Z275,Z4148,Z275,Z275⟩,(R Z1229 u96 96),Z2333,Z3635⟩,⟨(R (R Z536 u12 12) u27 27),(R u127 (R u95 Z1598 95) 127),(R Z2539 u97 97),Z3830⟩,⟨Z724,(R (R Z1900 u97 97) u103 103),Z2788,(R Z3944 u27 27)⟩,⟨(R u82 Z1008 82),Z2097,(R (R Z3225 u125 125) u128 128),Z4029⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1319 82),Z2358,Z3697⟩,⟨(R u108 Z595 108),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨(R u32 Z791 32),(R u98 Z1944 98),(R (R Z2884 u55 55) u64 64),(R Z3964 u27 27)⟩,⟨Z1059,(R u108 (R u98 Z2154 98) 108),Z3341,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
