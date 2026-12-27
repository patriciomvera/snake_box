import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 83572547584016) (lf 90119) (lf 90119)) (lf 7046766631) (lf 14564270217) (lf 15906726059)) (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688270) (lf 63228026200147) (lf 136905641238745)) (node (lf 30238247673863) (lf 12148170901) (lf 66526963769369) (lf 3326245)) (node (lf 121508719730843) (lf 4094074909) (lf 53332555800609) (lf 3539287))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 129207314800843) (lf 132507057627309)) (node (node (lf 927837190347636870) (lf 128655746220096) (lf 927837190347636870) (lf 927837190347636870)) (lf 91882494649641645356941328) (lf 1089990970819895442) (lf 1711438234930479196)) (node (lf 963870386017198226) (lf 100617260679318) (lf 9150562459341049888920) (lf 3309873)) (node (lf 53328528744465) (lf 4228309039) (lf 15705358563) (lf 3342691))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 15906611405) (lf 1990771)) (node (node (lf 792721505079378060) (lf 133055269191766) (lf 792721505079378060) (lf 792721505079378060)) (lf 132504104607889) (lf 1761367) (lf 8657838145)) (node (lf 14563942553) (lf 16711491737) (lf 53332555817045) (lf 3522875)) (node (lf 368681) (lf 14228750536) (lf 127558852591782) (lf 3441009))) (node (node (node (lf 7453250302387237781643) (lf 1917034) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 113813011087502) (lf 7852679253)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 118761685926086) (lf 3490065)) (node (lf 120409073868947) (lf 12550824091) (lf 123709890928797) (lf 3211591)) (node (lf 10847144907794660253702) (lf 127007486173319) (lf 136904835915977) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 102264245534736) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 58829174317131) (lf 15772246187)) (node (node (lf 9961593105863866925062) (lf 119859250413626) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 35737416622125) (lf 12470512451469814947858) (lf 136905574121688)) (node (lf 47832446984199) (lf 16443220149) (lf 119311441764505) (lf 3326247)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 123709890961569) (lf 3490139))) (node (node (node (lf 11208417415) (lf 123155503644696) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 1053962173263995018) (lf 1974385)) (node (node (lf 2214731791) (lf 117661569302606) (lf 2214731791) (lf 2214731791)) (lf 106114751783081) (lf 5704933397) (lf 1056863)) (node (lf 48929945329673) (lf 12953510057) (lf 51133398278171) (lf 3326259)) (node (lf 106113677893785) (lf 11806492703664705601568) (lf 57731273482279) (lf 3457383))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 1695823) (lf 1666395641519816786)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 8855301943827363070096) (lf 52232775720983) (lf 3260675)) (node (lf 50029725442067) (lf 1116992775226982552) (lf 6241869909) (lf 3440961)) (node (lf 1482921) (lf 47834057990151) (lf 62129454243913) (lf 3391859))) (node (node (node (lf 86321394720907) (lf 100067235512366) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 6510206993) (lf 136905641320661)) (node (node (lf 29139004497941) (lf 133057014022256) (lf 29139004497941) (lf 29139004497941)) (lf 102816619585683) (lf 1777753) (lf 3375385)) (node (lf 981886983818403978) (lf 35738222026805) (lf 1008927827197264028) (lf 3440975)) (node (lf 127005338443943) (lf 1035945575462789254) (lf 136904835670185) (lf 3416479)))) (node (node (node (node (lf 1543626759) (lf 126453501706256) (lf 1543626759) (lf 1543626759)) (lf 1908905) (lf 58829979607051) (lf 7315742797)) (node (node (lf 113809185431687) (lf 131953878499386) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622097) (lf 120410819158163) (lf 1925339)) (node (lf 118207768879251) (lf 1396149973036711974) (lf 136903762043081) (lf 3326251)) (node (lf 1318945) (lf 106115557073053) (lf 15101296800) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 133051108442136) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 6241755211) (lf 13577380161132188991536)) (node (node (lf 82208726765350394861289480) (lf 128656685744206) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607919) (lf 14564368595) (lf 1056889)) (node (lf 84122774184073) (lf 16711606441) (lf 12765570287405265141786) (lf 3424567)) (node (lf 123708011454621) (lf 12953559217) (lf 1612345848116068390) (lf 3359083))) (node (node (node (lf 11476770955) (lf 1490998) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 43435743043599) (lf 16309313747)) (node (node (lf 5570453523) (lf 126458870415456) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 12617996333166656897046) (lf 3416479)) (node (lf 50031738707979) (lf 33539064422427) (lf 6510321741) (lf 3547567)) (node (lf 30239724216359) (lf 12027736546106405347334) (lf 66528037642313) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 123156980039726) (lf 95118293082253) (lf 95118293082253)) (lf 11142112670088899641358) (lf 7584096329) (lf 134706416484532)) (node (lf 99516071190675) (lf 1089973376486105234) (lf 66526963769431) (lf 3277083)) (node (lf 15944730714125) (lf 33539064504349) (lf 6510338127) (lf 3162451)) (node (lf 127005875364007) (lf 7047028807) (lf 1925227) (lf 3539325)))) (node (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 129206509478091) (lf 13429734148749316948012)) (node (node (lf 783705509597364358) (lf 117660629778496) (lf 783705509597364358) (lf 783705509597364358)) (lf 62125695672337) (lf 133605092909203) (lf 7852630109)) (node (lf 118209782145171) (lf 12282388647) (lf 123709622493337) (lf 3440943)) (node (lf 35736342732817) (lf 4362592311) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430763) (lf 7315628109) (lf 132506990739632)) (node (node (lf 97317584773263) (lf 123159664394326) (lf 97317584773263) (lf 97317584773263)) (lf 132503030833297) (lf 16443449557) (lf 8658034801)) (node (lf 10268876937) (lf 16711590041) (lf 14698569931) (lf 3359035)) (node (lf 123708011454609) (lf 178126521466952) (lf 128108608413863) (lf 3539307))) (node (node (node (lf 13624270987) (lf 1753174) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 113813011087502) (lf 2007157)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 63225878437907) (lf 119311441748167) (lf 3547567)) (node (lf 120407060603027) (lf 11584834533905444192282) (lf 123709890977997) (lf 3260741)) (node (lf 30239724199943) (lf 127008023060679) (lf 13282196226605859799080) (lf 3449251))) (node (node (node (lf 918820095555379338) (lf 105565330604086) (lf 918820095555379338) (lf 918820095555379338)) (lf 97318524477583) (lf 12396644405983100600336) (lf 13872528070710125199448)) (node (lf 99516339658901) (lf 7852236853) (lf 66526426882073) (lf 3178789)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 12913153249393756520526) (lf 3408215)) (node (lf 1035923583082487942) (lf 14564270279) (lf 1630362445917470762) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 7046832169) (lf 15638012041) (lf 130307900137643)) (node (node (lf 43433863536651) (lf 105565599039546) (lf 43433863536651) (lf 43433863536651)) (lf 96768768655502) (lf 63228026216531) (lf 16712114409)) (node (lf 47830433718279) (lf 1548469) (lf 66526426767385) (lf 3162407)) (node (lf 121506572181645) (lf 4094009373) (lf 6510321697) (lf 3359067))) (node (node (node (lf 10134610055) (lf 113259898847256) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 120410416439435) (lf 131957302051020)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 1089990970954113170) (lf 1711438234930479164)) (node (lf 963870386017198214) (lf 12953510069) (lf 9150593986187708924056) (lf 3162419)) (node (lf 53330676293657) (lf 1581121) (lf 16242229475) (lf 3359079))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 3020251149) (lf 14832738445) (lf 64329148555347)) (node (node (lf 792721505079378056) (lf 136353804124246) (lf 792721505079378056) (lf 792721505079378056)) (lf 8855301943827497320616) (lf 52232775721043) (lf 3162371)) (node (lf 7969714099905612644488) (lf 864791196094234776) (lf 53332555817037) (lf 3350935)) (node (lf 434217) (lf 1630279) (lf 127008761233574) (lf 3457393))) (node (node (node (lf 15944059559947) (lf 1966192) (lf 15944059559947) (lf 15944059559947)) (lf 8707709976289488486540) (lf 6510207053) (lf 7852679221)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 118761685926038) (lf 3211543)) (node (lf 120409073868939) (lf 12550758555) (lf 123709890863261) (lf 3162443)) (node (lf 10847144912192706764806) (lf 127008023044231) (lf 136904835915945) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 1450153) (lf 58829979623499) (lf 1062978719843958954)) (node (node (lf 96216999387275) (lf 123157785346106) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688749) (lf 120410953392339) (lf 1990891)) (node (lf 10256632912558071889926) (lf 1499191) (lf 123709622509769) (lf 3162411)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 15101296856) (lf 3539291))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 1053962173398212746) (lf 62129722695729)) (node (node (lf 3288473615) (lf 119860592590926) (lf 3288473615) (lf 3288473615)) (lf 97318524493969) (lf 6241853525) (lf 1056831)) (node (lf 10330320810210796666888) (lf 12953510041) (lf 12765570287955625001034) (lf 3522869)) (node (lf 123705863938201) (lf 96718788228421268288176160) (lf 57731273252903) (lf 3539303))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 5302214727) (lf 1666395641519816754)) (node (node (lf 5570224147) (lf 131956025983066) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 52232641470535) (lf 3293443)) (node (lf 32437539397643) (lf 1116998272919339160) (lf 6241869901) (lf 3473729)) (node (lf 1482925) (lf 56630151012359) (lf 62129454243881) (lf 3424627))) (node (node (node (lf 95117487743115) (lf 102266258800686) (lf 95117487743115) (lf 95117487743115)) (lf 34637770743847) (lf 7583948817) (lf 136905641320629)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (lf 133602945163411) (lf 53332287348821) (lf 3490073)) (node (lf 981886983751221386) (lf 35738222026797) (lf 995415378645057692) (lf 3457359)) (node (lf 100616656707719) (lf 1646665) (lf 1080992019110232232) (lf 3441021)))) (node (node (node (node (lf 2617368583) (lf 128652524994576) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 12175256455500821782538) (lf 7315742765)) (node (node (lf 113811198713999) (lf 133053390143546) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446959) (lf 133604958691475) (lf 1925307)) (node (lf 100615582834823) (lf 1396149973036711958) (lf 119311441666201) (lf 3522861)) (node (lf 18143888220177) (lf 864795044787683500) (lf 15101264032) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 136349643374616) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 5167996941) (lf 132507057856689)) (node (node (lf 88520417992845) (lf 133054732320846) (lf 88520417992845) (lf 88520417992845)) (lf 132503030849681) (lf 14832804051) (lf 1056881)) (node (lf 10805780631) (lf 16711606425) (lf 14832853203) (lf 3473719)) (node (lf 106113677861009) (lf 12953559201) (lf 1612345298024710182) (lf 3391851))) (node (node (node (lf 13624254603) (lf 1523770) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 12322848423038629232654) (lf 16309313715)) (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (lf 32439284424723) (lf 12617969311018801217558) (lf 3449251)) (node (lf 10404368996933625331722) (lf 11584834534455804051498) (lf 6510321693) (lf 3178821)) (node (lf 56628003282983) (lf 118211393167559) (lf 66528037642281) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 11142112669538808283150) (lf 6510157841) (lf 136355885252788)) (node (lf 117108257235091) (lf 1482805) (lf 53332287348761) (lf 3293467)) (node (lf 33537051025429) (lf 4094124085) (lf 6376087639) (lf 3277139)) (node (lf 127005338427527) (lf 729161) (lf 59930565173323) (lf 3359103)))) (node (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 113813212455051) (lf 132507057873101)) (node (node (lf 927820697673220230) (lf 119859653066816) (lf 927820697673220230) (lf 927820697673220230)) (lf 62126769446953) (lf 133605361344659) (lf 7852630077)) (node (lf 118209782145159) (lf 12282388631) (lf 136904298930377) (lf 3457327)) (node (lf 53328528777233) (lf 4362592303) (lf 194620672491619) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 105563585773596) (lf 756688309946753158) (lf 756688309946753158)) (lf 1053937981860438154) (lf 14832738507) (lf 16175169712)) (node (node (lf 97316510998665) (lf 126458199326806) (lf 97316510998665) (lf 97316510998665)) (lf 106114751733905) (lf 16443482325) (lf 8658034785)) (node (lf 119307280490633) (lf 12953395353) (lf 14698569883) (lf 3391803)) (node (lf 864779649611399312) (lf 1679561) (lf 127558852821190) (lf 3309933))) (node (node (node (lf 11476885643) (lf 1785946) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 113813011087502) (lf 8121131123)) (node (node (lf 12013723795) (lf 128658296356966) (lf 12013723795) (lf 12013723795)) (lf 11289668611578937106450) (lf 119311441748119) (lf 3383707)) (node (lf 102814874558603) (lf 12685107379) (lf 123709890977949) (lf 3293509)) (node (lf 56628540203047) (lf 118210990497927) (lf 136905372803303) (lf 3473785))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218744414351) (lf 1728595) (lf 1693423836756607080)) (node (lf 117108525703317) (lf 11363716799950764785684) (lf 66526963769429) (lf 3195173)) (node (lf 85837127663781805736280076) (lf 4362575925) (lf 1843297) (lf 3424599)) (node (lf 1035927981128999046) (lf 15638012103) (lf 1630362445917274154) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 1179664) (lf 155659) (lf 155659)) (lf 11879653543) (lf 1044953874296258696) (lf 15772442795)) (node (node (lf 43433863536647) (lf 113262180548666) (lf 43433863536647) (lf 43433863536647)) (lf 96218677297294) (lf 50033618214931) (lf 16712114393)) (node (lf 47832447000599) (lf 1482901) (lf 123709622509781) (lf 3211559)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 6510288929) (lf 3391835))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 10994520702001000833034) (lf 129206509461643) (lf 131957302050988)) (node (node (lf 1140973581) (lf 133053792796736) (lf 1140973581) (lf 1140973581)) (lf 97318524526737) (lf 5973385299) (lf 1711438234930348092)) (node (lf 1253401) (lf 12282405017) (lf 1794139) (lf 3277107)) (node (lf 53330676293649) (lf 35738221944865) (lf 16242262243) (lf 3408231))) (node (node (node (lf 5033287691) (lf 126454307012636) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 15906480269) (lf 64329148555315)) (node (node (lf 792721505079361672) (lf 123159932829786) (lf 792721505079361672) (lf 792721505079361672)) (lf 8855301943827497320592) (lf 48934106587159) (lf 3187075)) (node (lf 1269787) (lf 1116998272919437480) (lf 6510321755) (lf 3375425)) (node (lf 160532187676712) (lf 56630687899719) (lf 1908841) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 1982578) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 6510207049) (lf 8121131093)) (node (node (lf 7748434236364146507923) (lf 133056611369066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 118761685827734) (lf 3277079)) (node (lf 981870491076804746) (lf 846779546229620890) (lf 1008927827197329612) (lf 3244363)) (node (lf 100617059377319) (lf 963883583378350214) (lf 136905372803273) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 117657408552976) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 58829979639883) (lf 1941613)) (node (node (lf 113809185431691) (lf 126456320278586) (lf 113809185431691) (lf 113809185431691)) (lf 35737416622121) (lf 133605092925651) (lf 1990875)) (node (lf 10256777027746147745798) (lf 34638307680279) (lf 136904298930391) (lf 3244331)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 123709823844512) (lf 3318163))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 1679437) (lf 7584194609)) (node (node (lf 1140957193) (lf 123159127523406) (lf 1140957193) (lf 1140957193)) (lf 132503030849705) (lf 7852466261) (lf 778303)) (node (lf 10330573015638421454868) (lf 16711688375) (lf 12765570287955625000986) (lf 3359031)) (node (lf 106113677893777) (lf 11806492703664705503264) (lf 1612345848116297798) (lf 3211625))) (node (node (node (lf 9597722763) (lf 136349911810076) (lf 9597722763) (lf 9597722763)) (lf 90673421238059478307651596) (lf 5302181903) (lf 1666395641519685682)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 32439284441139) (lf 52232641470487) (lf 3326211)) (node (lf 50031738724379) (lf 1116998272785121432) (lf 6241869853) (lf 3506497)) (node (lf 12081004712) (lf 56630687883271) (lf 66527500755017) (lf 3506547))) (node (node (node (lf 112709673787531) (lf 105564793733166) (lf 112709673787531) (lf 112709673787531)) (lf 11142112670088899674150) (lf 7584096333) (lf 136905641074869)) (node (node (lf 46732801187861) (lf 136355683172466) (lf 46732801187861) (lf 46732801187861)) (lf 837769598330101906) (lf 66526426882133) (lf 3522841)) (node (lf 1286173) (lf 35738222026781) (lf 6510338139) (lf 3490127)) (node (lf 127005875314855) (lf 598087) (lf 1117020816129196200) (lf 3473789)))) (node (node (node (node (lf 4764852231) (lf 131951059927056) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 12175328513094859710474) (lf 7584194637)) (node (node (lf 113811198697611) (lf 136351925076026) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 133605361377491) (lf 1794235)) (node (lf 118207768879239) (lf 1396149973036613654) (lf 136903762043033) (lf 3359023)) (node (lf 35736342732825) (lf 851282596235411612) (lf 123709823844512) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 1277980) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 761933) (lf 16175169768)) (node (node (lf 88520417992841) (lf 136353267253326) (lf 88520417992841) (lf 88520417992841)) (lf 106114751766673) (lf 16443416787) (lf 1056865)) (node (lf 10268893321) (lf 12953493657) (lf 14832853195) (lf 3506487)) (node (lf 123705863905425) (lf 12953460897) (lf 128108608643271) (lf 3441003))) (node (node (node (lf 10403045515) (lf 1572928) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 113813078204559) (lf 16309182643)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 63225878470707) (lf 12617996333166656798742) (lf 3482023)) (node (lf 10404369013426299748362) (lf 11584834534455804051482) (lf 6241755165) (lf 3195205)) (node (lf 30239321546759) (lf 127007486189767) (lf 62129453998121) (lf 3408249))) (node (node (node (lf 112711552868493) (lf 136351119769646) (lf 112711552868493) (lf 112711552868493)) (lf 97318524510375) (lf 7583899665) (lf 2039929)) (node (lf 99516339626131) (lf 4094074931) (lf 66526426882121) (lf 3490077)) (node (lf 51129237069845) (lf 33539064438813) (lf 6376087631) (lf 3293523)) (node (lf 127005875298439) (lf 860233) (lf 59930564976683) (lf 3383707)))) (node (node (node (node (lf 79187223900077411688054791) (lf 1245208) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 32438747488267) (lf 120410282221707) (lf 132507057873069)) (node (node (lf 927837190414786698) (lf 123158187999296) (lf 927837190414786698) (lf 927837190414786698)) (lf 62125695639569) (lf 1089990970954121427) (lf 7852499005)) (node (lf 819738705199775878) (lf 12282290327) (lf 123709622395033) (lf 3522863)) (node (lf 53330676293661) (lf 4228341815) (lf 194621209362531) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 113260167282716) (lf 900812294115631238) (lf 900812294115631238)) (lf 1053944578930204810) (lf 15906480331) (lf 16175136944)) (node (node (lf 720655664502898824) (lf 128657222615126) (lf 720655664502898824) (lf 720655664502898824)) (lf 132504104607913) (lf 14832803989) (lf 8658034753)) (node (lf 14563877013) (lf 16711688361) (lf 990912328639266970) (lf 3473723)) (node (lf 1008894837687255184) (lf 1745097) (lf 127558852821158) (lf 3285391))) (node (node (node (lf 13624369291) (lf 1835104) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 13893189774) (lf 66528306159701)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 11289920813158069854226) (lf 119311441649815) (lf 3408135)) (node (lf 120407060603019) (lf 12685107371) (lf 121510733455517) (lf 3342661)) (node (lf 56628003266567) (lf 127008023109831) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768688294) (lf 50033618231379) (lf 1693423836756607064)) (node (lf 954862087250813074) (lf 1482931) (lf 66526426865689) (lf 3227941)) (node (lf 85837127663781805736230924) (lf 4362575917) (lf 6510338137) (lf 3473751)) (node (lf 1035927981531652230) (lf 13490512009) (lf 1630361895557480490) (lf 3506559))))) (node (node (node (node (node (lf 141838208024582) (lf 95667175669776) (lf 141838208024582) (lf 141838208024582)) (lf 1384615) (lf 1663051) (lf 129207851638955)) (node (node (lf 9961593089371192508422) (lf 117660227125306) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1450033) (lf 63228026183699) (lf 16712016089)) (node (lf 47832446984211) (lf 2007221) (lf 136903762043093) (lf 3309863)) (node (lf 8117288054694580748428) (lf 106115557187757) (lf 106390194929471084095537184) (lf 3440987))) (node (node (node (lf 13355835527) (lf 119856968712216) (lf 13355835527) (lf 13355835527)) (lf 10994736874783114616842) (lf 1053962173398221003) (lf 130307833036972)) (node (node (lf 26940249612303) (lf 136352327729216) (lf 26940249612303) (lf 26940249612303)) (lf 132503030849709) (lf 6241820755) (lf 1711438234393477180)) (node (lf 48929945346069) (lf 16711606453) (lf 52233044189211) (lf 3309875)) (node (lf 88521223381137) (lf 11806492703664705601584) (lf 1892455) (lf 3424615))) (node (node (node (lf 2885902347) (lf 128653330300956) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 1062970472097464460) (lf 64329148424243)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 52232775721031) (lf 3195139)) (node (lf 32437539397651) (lf 1116998272919437464) (lf 53332555816989) (lf 3408193)) (node (lf 1417385) (lf 56630687948871) (lf 66528037642343) (lf 3359091))) (node (node (node (lf 42333143965709) (lf 2031736) (lf 42333143965709) (lf 42333143965709)) (lf 26941189349415) (lf 7584096335) (lf 8121131061)) (node (node (lf 15944596496403) (lf 136355146301546) (lf 15944596496403) (lf 15944596496403)) (lf 133602810945683) (lf 118211594469526) (lf 3293463)) (node (lf 981886983818403986) (lf 1548349) (lf 1008927827197329564) (lf 3342667)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 136905372803241) (lf 3391869)))) (node (node (node (node (lf 9799024774) (lf 119856431841296) (lf 9799024774) (lf 9799024774)) (lf 1384585) (lf 58829174300683) (lf 7584194667)) (node (node (lf 96216999387271) (lf 128655343566906) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 118211795902611) (lf 1990843)) (node (lf 100615582834835) (lf 30239992635415) (lf 123709622509721) (lf 3309867)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 123709823844512) (lf 3342687))) (node (node (node (lf 13745036271623) (lf 131951596797976) (lf 13745036271623) (lf 13745036271623)) (lf 102815948431499) (lf 630859) (lf 7584161841)) (node (node (lf 3288604689) (lf 126457662455886) (lf 3288604689) (lf 3288604689)) (lf 106114751783057) (lf 7852499029) (lf 210015311609918)) (node (lf 10330573015638421454856) (lf 12282306713) (lf 12765570287955624935450) (lf 3408183)) (node (lf 123705863938193) (lf 11806492703664571285536) (lf 1612345848116297766) (lf 3342697))) (node (node (node (lf 10403029131) (lf 1425454) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 52232104534087) (lf 1666395090623021106)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 63225610018867) (lf 12617996333166656897094) (lf 3350935)) (node (lf 50031738707987) (lf 1531963) (lf 6510321749) (lf 3522881)) (node (lf 1368103) (lf 12027664488512367419398) (lf 66527500754985) (lf 3539315))) (node (node (node (lf 112710479093899) (lf 117659421818926) (lf 112710479093899) (lf 112710479093899)) (lf 11142112670088899674126) (lf 7583932433) (lf 136355885498548)) (node (lf 86321931657363) (lf 1089971177462849682) (lf 53332287348809) (lf 3244315)) (node (lf 33537319477275) (lf 4362575931) (lf 6510338135) (lf 3244369)) (node (lf 100617059360903) (lf 5973286983) (lf 1117024664621220008) (lf 3506557)))) (node (node (node (node (lf 2617434119) (lf 133050571571216) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 120410416455883) (lf 7584194605)) (node (node (lf 113811198697607) (lf 113262583201856) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446957) (lf 120410953375891) (lf 133056612221114)) (node (lf 118209782161559) (lf 11437260579116744491030) (lf 136904298930389) (lf 3408175)) (node (lf 53328528777241) (lf 4362592315) (lf 1859683) (lf 3473761))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654346) (lf 893005) (lf 132506990739632)) (node (node (lf 97316511015049) (lf 119861129461846) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607917) (lf 14832836821) (lf 1056833)) (node (lf 119307280507017) (lf 16711688373) (lf 14832853147) (lf 3522871)) (node (lf 123708011454617) (lf 106115489988768) (lf 128108608643239) (lf 3457387))) (node (node (node (lf 11476787339) (lf 1687630) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 13893189830) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 133055940280416) (lf 12013707411) (lf 12013707411)) (lf 63225610002451) (lf 12617996332616565440534) (lf 3514795)) (node (lf 102814874558611) (lf 11584834534455803985946) (lf 123709890978005) (lf 3227973)) (node (lf 56628540153895) (lf 113812943986823) (lf 13282160193960348811304) (lf 3424633))) (node (node (node (lf 774704907479523466) (lf 102266795671606) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524510351) (lf 7584096273) (lf 66528306077785)) (node (lf 117108525670547) (lf 7852171315) (lf 48934106505241) (lf 3522845)) (node (lf 51131384569877) (lf 4094124077) (lf 6376054863) (lf 3359063)) (node (lf 819750800968704134) (lf 7047159881) (lf 1630362445917470794) (lf 3408255)))) (node (node (node (node (lf 9597689991) (lf 102264782405656) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 129206375243915) (lf 130307900154029)) (node (node (lf 927837190414786694) (lf 126456722931776) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446929) (lf 1089988771796639890) (lf 7315628093)) (node (lf 963853893275631750) (lf 100617327796375) (lf 136904298930329) (lf 3211569)) (node (lf 35736342700049) (lf 4228341807) (lf 133606435250403) (lf 3309923))) (node (node (node (lf 900812294652502150) (lf 117658213859356) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 13758980237) (lf 132506990739632)) (node (node (lf 792713258540826760) (lf 131955757547606) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030800529) (lf 9003002018649834406036) (lf 8657969217)) (node (lf 10805780617) (lf 16711688345) (lf 1810525) (lf 3506491)) (node (lf 1008911880453030032) (lf 1745101) (lf 1044962122311188646) (lf 3375473))) (node (node (node (lf 13624500363) (lf 1884262) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 13893157006) (lf 66528306159669)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 118211661586583) (lf 3211535)) (node (lf 120409073885339) (lf 12550824107) (lf 121510733389981) (lf 3162439)) (node (lf 56628540137479) (lf 118211393151111) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 63227757764691) (lf 1693423836756508760)) (node (lf 1237015) (lf 12685058227) (lf 66526963769417) (lf 3309861)) (node (lf 88521223397517) (lf 4362575901) (lf 6510321753) (lf 3490135)) (node (lf 3288670247) (lf 15638143177) (lf 15906726091) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21b2477c49509c1 0x202a478c295053e 0x201e47888070526 0x1c623d1c7f50f45) (w 0x23ce3d388f18fb2 0x23d646885c711b1 0x1d1247bc5011055 0x140441748f98fea)) (q (w 0x26247dc8eb11aa 0x24c22e48fd80ae 0x19ec36a87da91ff 0x1b643a749018f52) (w 0x238447b88d08e9f 0x240e3ec87d691ef 0xeb433d89058e92 0x1f5c3ec87c0920f))) (q (q (w 0x2426011845e8f83 0xf02485c29f0759 0x1fd438a490d8a26 0x1f5c3ec8794921f) (w 0x24462e386788f2b 0x244e36d87f30d5d 0x19f248ac7f50fa5 0x1fca48bc6d30fae)) (q (w 0x1abc3c889198fea 0x24763d187d29237 0x247e2e389110b5a 0x204239cc7f50e71) (w 0x2012490c8dd08ee 0x2496431892388ee 0x7143ad878d0dfd 0x1b543d449278772)))) (q (q (q (w 0x1f6c495c5b31253 0x246648c87d2925b 0x24c6488892f8d5e 0x1c52499c7d30cf5) (w 0x2454396471591f2 0x240648085ae922b 0x115a49ac4df08ad 0xf7422b49378786)) (q (w 0x24ee10485ee9273 0x1efa49ec4771025 0x16422f493f8fea 0x250e02a845c9283) (w 0x117a4a2c41908b9 0x1e6c37049478122 0x25260ed826c8dc3 0x1aba4a5c2930759))) (q (q (w 0x8d4429494d8ffa 0xe7c436494f909e 0x254608a84e490db 0x254e1cb839910ed) (w 0x255642e856d10b5 0x214c4abc21f04dd 0xe5c4354959909e 0x1f84391486b8736)) (q (w 0x71416e86f90e47 0xfec2dc85ec92b7 0x257e20d845692bb 0x19ca4b0c36f074d) (w 0xdcc3514963860e 0x18c24b2c6b10cce 0x18c24b3c28f0ba6 0x183c2e3867f0f82))))) (q (q (q (q (w 0xbb24b5c6b112d3 0x1ce43a242ed85fa 0x25be0db859092db 0x16f24b8c7d10ead) (w 0xcd40e6497383e2 0x25de28e859292eb 0x25e63f387e90f25 0x1f924bdc51f0b25)) (q (w 0xe5c1d5497d8db6 0x1e663cd879892ff 0x1f143b549818e9a 0x217436088548ed7) (w 0x1db63cd876c9307 0x1d1a4c2c6d30e61 0xeac4c3c7e70fd2 0x262e2b9885a9313))) (q (q (w 0x3a4c6c39d10a5 0x1e0a4c7c15902ba 0x264e3c889918fea 0x1cea36bc6d70e7d) (w 0x1b5c3c449958fd2 0x265e4c788888daf 0x26660ab815b001d 0x26443f24997932e)) (q (w 0x2676367875c9337 0x25d23fcc7f90d5d 0x1424486499f8676 0x26860f8827c921b) (w 0x9c44d1c6d50e35 0x340b349a58e96 0x15dc42c416782d2 0x1fd4396416990ae)))) (q (q (q (w 0x269e482867c8e5b 0x1dea4d4c72d0e89 0x1fd43bb49ab8fb2 0x21524d6c7d30eef) (w 0x1f143fd49af872e 0x9c438dc6af0e36 0x1c7636c871c9363 0xa023b4c9ab0ed1)) (q (w 0xa8c1db49b38456 0x26de0f88320936b 0x7324dcc7e90fcd 0x1d4c1dc49bb8546) (w 0x26fe19d81cc937b 0x213c4e0c3a110a1 0x71436787009387 0x8cc04a82848d9f))) (q (q (w 0x271602a82848e03 0x21724e3c39910a1 0xaa44dd49c98ade 0x27364c083aa9397) (w 0x1cba4e7c49709c5 0x274618b8355132a 0x1de44e9c7e90f09 0x1adc35888a693ab)) (q (w 0x27661ee845e93af 0x276e35a86b111b1 0x2776432848310b5 0x1cc24efc09508bd) (w 0xadc1db473191e2 0x115c02c809891e3 0x10ec1e049e188be 0x21624f1c59108ae)))))) (q (q (q (q (q (w 0x1c64369877b09aa 0x15640b380608ef7 0xe7c42949e58876 0x262c42c49e7909e) (w 0x25420d845c93d3 0x27b60f885c093d7 0x17c4f7c1f10509 0x25422f845d07d2)) (q (w 0x237c24188c693e3 0xeac47c87f293e7 0x23e61bf87f38d5e 0x1c064298701001d) (w 0x277634a868f13b9 0x27d642a839b109d 0x27de31d825504f9 0x171c2d849f9854e))) (q (q (w 0x27264e4885893f7 0x21944fec59910c1 0x28062cc88d293ff 0xa02501c55f030d) (w 0x281e04a8a058466 0x1064116861f0c15 0x282624784e28c3f 0x1e6c3fe4a0b8a12)) (q (w 0x28361ff863c8ffb 0x21d2507c6d50f85 0x2312437c86f09e2 0x1012508c8430a9a) (w 0x1fd43d84a138bba 0x117a50bc7d3142b 0x171431e4a1987c2 0x28763e9867f1437)))) (q (q (q (w 0x287e1bc821f06ad 0xd1e1a581c9068d 0xd2e0e381cb0691 0xeb2510c3b50c79) (w 0x1f643e54a238522 0x18c449f87b08f97 0x1fd63fa87c68f63 0x19ea49fc60d0c75)) (q (w 0x183431b4a259436 0x28a61ef845e944f 0x261e35289870751 0x17dc515ca150fc9) (w 0x28be31d8862945b 0x1f1a518c7e90e5d 0x192c352897d92fa 0x28ce35482d506f2))) (q (q (w 0xe5251ac2110809 0x1f4c33f4a378606 0x1a9436987ea9473 0xac22f47d78fae) (w 0x28f64dc87d49477 0xc4251fc67b0d42 0xb5410f82730e62 0x1f8436147318d5a)) (q (w 0x71400386f91483 0x291610c82211487 0x219a523c5010cf9 0x1fa43e44a498cb6) (w 0x29363fa87d29497 0x13241894a4f8c96 0x1b443e9872f0cfa 0x1aa43e387c90db6))))) (q (q (q (q (w 0x245433e44c98d5a 0x193426684c30626 0x132635686a90992 0x9ca266c2870c75) (w 0x73c2d94a51843e 0x1f243f487a494a7 0x9bc38a83aa8f93 0x1b1436180068e2b)) (q (w 0x1b16211845c8d87 0x18f248bc9170fd5 0xb422f4a558562 0x296632d864c94af) (w 0x245618a89150cfd 0x1c5a52dc24f0479 0x1cee39d8a5d8fd2 0x21d644a821f10e9))) (q (q (w 0x297e35682d506b1 0x1a9236cc6d90e81 0xde435247418cb6 0x16ca530c6a90aa6) (w 0x1ce43f24a6383b6 0x1cce36a873294cb 0x132616a865b0991 0x28e2533c7950cfd)) (q (w 0x171c33f4a698b8e 0x1b5636a874a94d7 0x15c642e857110ad 0x1f0a536c9550842) (w 0x218a36ac3ad0daa 0xf4c22b47c388ee 0xea44d4831294df 0x1ede3e287b69353)))) (q (q (q (w 0x95c14047c58e7a 0x8141404a7184a2 0x1cce39987a894e7 0xd5a3d4c2d506a9) (w 0x1eca53ac5fb0f8a 0x1f142fc4a778fd2 0x1b641a947c586ae 0x297652e87b294f3)) (q (w 0x29ee35685fd04de 0x1dc253ec2870c79 0x16b23b8c7530fc2 0x1f843b14a7f8b8a) (w 0x1ab4354890a8ec7 0x21cc14888149217 0x29aa439c2650526 0x183c3534a6b8d52))) (q (q (w 0xf4c28283c09503 0x1392541c4e709c6 0x162a542c50b07a6 0x2a262588a878966) (w 0x1e9c2fe844f0b65 0x1c6436886d30f66 0x166410f82730e2e 0x14cc2c546d18d5a)) (q (w 0x1c663ec87a68da7 0x162a3d3c3dd08c1 0xf023d9c3c10ab2 0xb427347d98ab2) (w 0x12dc1e04a8b8052 0x18ec10685ec951b 0x142c1e04a8f8c6a 0xf7c2734a918a0a))))))) (q (q (q (q (q (q (w 0x2a5628d83c09527 0x1e1254bca4d0cf9 0x183426647859462 0x2a6616583209463) (w 0x192254dc1c70699 0x1f1e2cc86db0f8e 0x19c254ec4b30781 0x1f6254fc689060e)) (q (w 0x13e433e4aa18aae 0xb12552c65b1547 0x1f12162c2c7038e 0x166445042c78d5a) (w 0x117444b47c5913e 0x16c43998314954f 0x1a2410885ea9553 0x1aa451686a69557))) (q (q (w 0x2ab63db85fa945b 0x18c2557c02308b1 0x81c0fc4ab18b52 0x164a559c32103f3) (w 0xc0c1db4ab58a1a 0x1b6c3f286a6956f 0x1c52087528db7 0x2ae60178a418772)) (q (w 0x4bc07580e70062 0x290a018c193025a 0xb1a097c2cd05a6 0x14842c94abb843e) (w 0x164a55ec3bb077e 0x27342c34abf87fe 0x159c1df8568939b 0x15a648689508acf)))) (q (q (q (w 0x272a4a8c42108ad 0x6e42c84ac18646 0x1abc48c867c9587 0x161a562c65b1233) (w 0x274c3fb4ac79236 0x2b2e357852b1593 0x2b362b686b50a8a 0xb5429687850625)) (q (w 0x138a3c2c39d0906 0xdfc1d44acf8a1a 0x269c1d44ad18d6e 0x110431349a78d7a) (w 0x14ac36d878295a7 0x137c26e84be8db7 0x2b5630785f68f07 0x2b5e01083fd007d))) (q (q (w 0x176c31e4ad9841e 0xee44b8876e95b7 0x11f4520447988f2 0x14641e0447d890a) (w 0xa1c50d44858a3a 0x1dbe1d6867f0a33 0x2b4a4b8c5171529 0x2a5631e863504b6)) (q (w 0x2b76348868b0941 0x314060801f007d 0x2b861ee84e695bf 0xa12571c5450a5d) (w 0x944f04a7394e6 0x1744a14ae588be 0x14b44c985869287 0x116e03f845a95cf))))) (q (q (q (q (w 0x2ba60f685df0b79 0x1dfa575c5010b0d 0x1aba3fec6af0ffa 0x154c5634aed8fee) (w 0x1f9c3f48aec95df 0x2b1a579c6a115e3 0x1fa43fb4af58a8a 0x1d741dc47f78fce)) (q (w 0x2bde046845c8ebb 0x164a3bfc79b0efd 0x1b643ff4af9836a 0x2bf6357835915f7) (w 0x1ffc39bc7510e6d 0x41457fc6af0626 0x138401584e29603 0x117401384569607))) (q (q (w 0x2a4c1ef8aae960b 0x1abc3fb86a2955f 0x2c1e1bc83548fef 0x1a9a584c02b08c1) (w 0x16423f3c7e90fce 0x13a42c547e98322 0x2c0c1f384e09617 0x2c3e27484e0961b)) (q (w 0x2c4622b8b0507d1 0x162a589c50d1555 0x11042c54b158a1a 0x1e743f08752962f) (w 0x171c2d647538772 0x7b60f685bc8f3b 0xf923abc7570771 0x2c662dd85bd005a)))) (q (q (q (w 0x170a58dc3e10b85 0x1a2249dc5bb1276 0x10645884b1d8bb6 0xee2590c3c1163f) (w 0x2674384475b8eb6 0x1fec35747098772 0x26762868b0c8ff7 0x18d23b8c7710771)) (q (w 0x2c962d68b238b8a 0x1aba3c4c79b0f11 0x14145864afb95f6 0x2bee57d8354964f) (w 0x14b2594c4e90b25 0x164a564c6af1592 0x1382595c591096e 0x176c31a4b2d87ba))) (q (q (w 0x244635c8910965f 0x284a505c1111415 0x1aec5234a1387aa 0x2b8e2b68ae2948f) (w 0x25824b3c6b912cd 0x1ae448f4961872e 0x2cc61cc8310923f 0x27924acc9e712b1)) (q (w 0xe744e849e58ac6 0x273636089cc93a3 0x2b9a599c56d15e9 0xeec4f14ae78ada) (w 0x23e635b88f893c7 0x1a365c6cb000d 0x1b1c00346cd8d9a 0x1e36480068d8f)))))) (q (q (q (q (q (w 0x71200ec6dd0039 0x1bec0e246c98df2 0x1be637e81c48dbb 0x9320e2c6ff0389) (w 0x1cac17d424d8e26 0x1bee3aa83b885f7 0x15e21dcc7590771 0x1ffc35745798f1e)) (q (w 0x1bae3cd86ea8d5f 0x1bb237ac79b0de9 0x1d4437b46ed8ea2 0x9363a8824c8def) (w 0x1d7a17dc75105f5 0x1f8438146fd8fc2 0x1c0e3f0870a8dff 0x1b72363c7e30d8d))) (q (q (w 0x1f8c37d46dd8fc6 0x1be63e886f88df7 0x1a385c7d10ead 0x1ef41dc40078f7a) (w 0x1b9e3c686e68773 0x1dd2379c78d0de5 0x1e3436547138f1a 0x1cae3c6875a8d97)) (q (w 0x1ca2388c7430e21 0x1d0c36647298e86 0x1d0e104895c8d9b 0x287a3a8c6b712c1) (w 0x110c4f2439f873e 0x1d5e00489f08eab 0x1e123acc6b51665 0x13b4395475b8ae6)))) (q (q (q (w 0x10ec2c5475f89ea 0x71c2f6863c8eeb 0x2a3c3c2c62704b6 0x1e3e0a68b068f1b) (w 0x24ca3cdc60d151d 0x14fc2c847bd9226 0x1f861b683a88fa3 0x2b2a3f1c9d315d9)) (q (w 0x110431d47ff881a 0x249a4b0c3b512bb 0x2aca4f2c5cd0b9e 0x1d124f8c00b01ba) (w 0x1b2c3934a1f9226 0x19f44d684d09597 0x2c1e20b8b10935b 0x10a23b4c76908a5))) (q (q (w 0x117c22b8b3380b2 0x18f412d8626966b 0x28ac56a4b378c6a 0xdf61be86ce9673) (w 0x14ba59dc40708b9 0x15340a686a71336 0x19a458e4b3d86f2 0x2d061c883b6967f)) (q (w 0x16425a1c6cd0f41 0x8ea5a2c563035e 0x287c1d64b4780ae 0xeb4482867e9693) (w 0x18d414385c51697 0xadc0e64b4d8c76 0x2d460e785c0969f 0x176c54a4b538b8a))))) (q (q (q (q (w 0x2d5e23d84d096ab 0x4645acc11b001d 0x2d7624c84e696b7 0x19325afc3e309cd) (w 0x1a92186c4d7061a 0x266c2964b619372 0x26b608289ac9337 0xcdc5b1c33d0399)) (q (w 0x2d9e50f83a896cb 0x2da6143893f0d4d 0xde40a6899b0d49 0x2d865b08aec9337) (w 0x14ac32485f30d41 0x1d3c1d74b6b9372 0xfa422f43af8fe2 0x2dbe02c800916db))) (q (q (w 0x191c2964b718852 0x18ea5b9c6a50f1e 0x2d941da8b758c3a 0xdfc4c486a496ef) (w 0x249a4c4c65b0a9a 0x4142684b798ba6 0x2df6012800e96f7 0xdfc3ebc7d70cf9)) (q (w 0x19225bfc65b0a9a 0x1cac3dd4b819496 0x1eb42eb4b838c32 0x2d0c2cd4b858dba) (w 0x2e1e02c800e9687 0x16644888a1715a9 0x15344cd4a178cb6 0xe3e1c781cc9337)))) (q (q (q (w 0x185e30b8615124d 0xeda5c4c36f134d 0x138a5c5c2b7070e 0x187431b4b8d88f6) (w 0x15340a68b72971f 0x27c607189f096e7 0x139a5c8c69313cd 0x1dc42444b93804e)) (q (w 0x2e562cb864e8ee3 0x1a825cbc1a30751 0x3742504b998c1e 0x18625cdc4e509c2) (w 0x92e35086a50496 0x18661ec85dd0b75 0xeda5cec5970c95 0x1dcc2444b9f8582))) (q (q (w 0x2e861fd86348ee7 0x167424487130f3d 0x1c4e160863c8913 0xf2426a801108a5) (w 0x2e8e0d683b68793 0x2d7a5d2c43f0179 0xf0c2724b5f8236 0x10e421885f6974f)) (q (w 0x2ea636787ae8863 0x92e39587bb0495 0x16f23ddc65b1731 0x1c4a5ccc5c307f6) (w 0xf8c2724bab8b8a 0x2ebe1ed83c0975b 0x3925d8c7450759 0x6c42c84bb381de)))))))) (q (q (q (q (q (q (q (w 0x2ede1ff8b36976b 0x25fa5dcc29b0ea1 0x133a50fc36f143e 0xa6c1d34bbb878e) (w 0x1a9433386650c2e 0x143c2c64bbd8d4e 0xef41ec8b9a977f 0x2f0e2e28a269783)) (q (w 0x2cda5e2c50b0b15 0x2e325e3c3bb0bba 0x15741e04bc981fe 0x25e43534bcb8abe) (w 0x16ec01681f692f3 0xbf41784bcd8b7a 0x186c31a4bcf8642 0x2f4e2f283c097a3))) (q (q (w 0x2f5628885070781 0x2c625ebc5e10b75 0x2a7a5ecc5bb07f2 0x176c58e8bdb8976) (w 0xef42f28a9e97bb 0x2f861b783a897bf 0x2fa4bfc36f12fd 0x1c0c1124be380fa)) (q (w 0x1f2c32447038d92 0x2f9e2cc8be58ff2 0xc825f4c20b0c79 0x17142d84beb85d2) (w 0x2fbe29f858a97db 0x19c25f8c43b1629 0x2eea338c5eb0392 0x1ff63fe8bbb8906)))) (q (q (q (w 0x16725f9c0ff09cd 0x106422b47538ea6 0x2fde203893697eb 0x115a5b9c37916e5) (w 0x2fdc2954bf9880e 0x2fee3bb8991099e 0x2c425fec3dd0b75 0x13925ffc45707f2)) (q (w 0x1052484c3df1212 0x115a20ac9bd0ec6 0x13cc5bd47638846 0x24245c3845e96f7) (w 0x30061ee8939170f 0x300e33182cf0c95 0x1344267801907a1 0x300406e84e487a3))) (q (q (w 0x92a600cb2d07ba 0x2e6a125c6a1086e 0x392602c3bd07a6 0x1e542c340f381e6) (w 0x6c3b083ce8f2b 0x1b3a00dc5af0df6 0x16ba1e7c2970536 0x2fea37dc5cf03ae)) (q (w 0xf0c2d647618906 0x301e21d8a8c97f7 0x2d5a5a9cb530cfd 0xfec22b4b5781fe) (w 0x302e212845c9813 0x303624c811909c5 0x24e4607c43d0c69 0x136422b4c118bb6))))) (q (q (q (q (w 0xf042f28b369827 0x2c7e1dd8b1e982b 0x195c34780db05d9 0x2ccc22f4c1789c6) (w 0xc52599c3dd1272 0xf4c59a4b5396a6 0x10f43c24c198776 0x18ec12f83b68f0b)) (q (w 0x303c59b4c1b856e 0x1e163c28a8e981f 0x1a2c59a83fb166d 0x2a7260ec3bb0d1a) (w 0xf0c26a4a9d8876 0x3086497867e983f 0x16b4611c5c5166d 0x117c22e83c3082e))) (q (q (w 0x139c22a853c984b 0xfd61fa85ac984f 0x2c6a614c2230bf9 0xf842e04c2b83ea) (w 0x12c42504c2d83ea 0x139406e8b2c985f 0x3645704c3187ba 0xffc49d4c3381c2)) (q (w 0x1dfc3e64c358b76 0x2f5e1ea8bd6986f 0xeb261cc20503ed 0x240c3a2867f0c5e) (w 0x117a61dc7f91226 0x120c2684c3d87ae 0x310624184ce987f 0x13824d3c65b134d)))) (q (q (q (w 0x26b2621c3d30932 0x29a2622c65b0906 0x275426b4a699226 0x183457949d58a56) (w 0x312636b8356988f 0xf54625c53508ad 0x313e3208bde989b 0x2cd247ec0b911f9)) (q (w 0x1ca43ae4c5187f2 0x1de262ac2db18a7 0x1b641ab4b819702 0x316639b831498af) (w 0x316e1e084410c69 0x1cce18987330b59 0x170a3adc1050eb5 0x161a572c3dd15ca))) (q (q (w 0x7324bcc55312f2 0x1f5a62ec2bb056a 0x17ba3ebc6ab0cb6 0x185a62fc3ff041a) (w 0x14b2630c6670cca 0x3740074c63829a 0xf7c2724c658052 0x31a628784e498cf)) (q (w 0x27361bf85531399 0x1a9a635c5010eb1 0x10bc3954c6d86f2 0x17442e9861698df) (w 0x31c6066895a8c2f 0xea2639c09508b9 0xa343644c7586f6 0x24c1404c778512)))))) (q (q (q (q (q (w 0x158c2b083c098f3 0xea263dc58b0ac3 0xa340e24c7d86d2 0x106447f4c7f8512) (w 0x9413c8c389903 0x320e203845a9873 0x32161df868d1669 0xa0a643c54715cd)) (q (w 0xa9c1404c89811e 0x29cc0fd82849917 0x1f6625b87d8991b 0x323e1418a5b0509) (w 0x25c2173c2e70cad 0x7a42de4bd197a2 0x324e300863a9923 0x1a8264ac36f134d))) (q (q (w 0x325e3ea89b9127e 0x14aa51cc7771471 0x2eea4c9c5871326 0x2d023b4c3c70ed2) (w 0x2d142424c99856a 0x32760ab81889937 0x327264fc391071d 0x171c5a54c9d81ea)) (q (w 0x24742d84b4b8526 0x3540c7491d8cfe 0x8240fd40d58316 0x328e046800e9943) (w 0x7a413e4ca58122 0xe1c1c281cc994f 0x62412e807a9953 0x5341cf4cab830e)))) (q (q (q (w 0x32be1ea83c0995b 0x213a658ca5b0505 0x24e44e44cb3850a 0x66c41a4cb58ae2) (w 0x32e623b885c996f 0x14f465dc0d9001d 0x29242be891e997b 0x21922bec8670b32)) (q (w 0xde441a4cbf8d1a 0x3c16381591983 0x214c4ff860f043e 0x21840a28b051286) (w 0x1a4429e86950d1a 0x15c449c885f12aa 0x28ac2fc4cc39392 0xde4307821f1502))) (q (q (w 0x1a34429886113fe 0x255435486950d22 0x2aee1bc8aba998b 0xde41cf8a651501) (w 0x2f2c6628834998f 0x23fc4278cc30a7e 0x218c49c885f12aa 0x272453789c90ae2)) (q (w 0x2bdc2b84cc38ae2 0xf7c0488458998b 0x9bc51885f89993 0x1eac3d2871d14ee) (w 0x27fc2e2821f0b5a 0x1a4454a885310c2 0x1ab4346853d0d2a 0x1fc1e1893910be))))) (q (q (q (q (w 0x27242b8845708ba 0x24a45924ccb92aa 0xe7c55d873d0c1a 0x1a44346886113fe) (w 0x564429883512aa 0x213c665814502c2 0x115c22e83c30126 0x217c4aa84971986)) (q (w 0x2c964e485711272 0x33245928cc5001d 0x251a592c5711392 0x87c659494787be) (w 0x4642fe8ca1042a 0x141c3d284e314ee 0x1e1459b8c2510a6 0xf0434689ff0d2a))) (q (q (w 0x117c1ee83d310be 0x29b44308417080e 0x108c4a3800f092e 0x27244aa8571164a) (w 0x1cc40e785c29987 0x169434a88530f0a 0x105c1e08c8510ca 0x1fc5368861176e)) (q (w 0x13845ea8093109e 0x139c08c8851082e 0x3c24b8cc308aa 0x2c9421189c9128e) (w 0x2722398c57112aa 0xdfc41a4c8596b6 0x1a546588c8c9987 0x21440e781db109e)))) (q (q (q (w 0x138c38c8c850b66 0x15f456a85070f6a 0x125c346886513fe 0x115442f800f0782) (w 0xf0c1ee83df07a6 0x105c203885d1392 0x218c2b889550846 0x2c9453688610e62)) (q (w 0x219c50b8cbe8a0f 0x125c27084e917aa 0x15f44a3800e8afb 0x108c20b84071392) (w 0x29b4430857112aa 0x141c3988863164a 0x30d434685a48afb 0x251c0078c3117aa))) (q (q (w 0x251e4aa85711392 0x141c4a3857d10bd 0x29b420b84230e62 0x141e4aa8571164a) (w 0x2f542becbb70f09 0x15c422b89c909c2 0x27245578cbc8e63 0x218a4a3c9550ae2)) (q (w 0x201442e84770e62 0x115a398c5a70a0e 0x25542b88731082e 0x111c12c80768e63) (w 0x80437c4aaf8c76 0x16cc2d6870b01da 0x1bdc3d1876502f2 0x86c3f887e50826))))))) (q (q (q (q (q (q (w 0x28b416386a70446 0x10b42398aaf0c1a 0x154c23b88630892 0x201441a83790336) (w 0x1e8c52940ed8d52 0x298442887e50642 0x3b45ea8a491466 0x21944ff88350aa6)) (q (w 0x51406f815910a6 0x149429e86950d1a 0x2184283885d12aa 0x15c41ef800f0786) (w 0x3b64e4873109ba 0x21543d5874f12fd 0x171414382b10b5a 0x11dc43186350c76))) (q (q (w 0x1a344ff869510a6 0x20d404c84410336 0x12dc5e5845d0782 0x21744aa86a901da) (w 0xf4c1e18507100a 0x15c44e4873107be 0x1a242e2873281db 0xb5451986591492)) (q (w 0x21944ff869510a6 0x14fc5e5868d106a 0x3fc642894710a2 0x255435680ed09c6) (w 0x15c439883d30786 0x2f6c34440ed9392 0x218c665884e8337 0x3b422e8477012a)))) (q (q (q (w 0x141c402885d0ae2 0x3b607685711286 0x14f2111c6590f05 0x88c53047339286) (w 0x1e9427189b901a6 0x218c3c28c2517aa 0x154c1bc8a2d0c1e 0xf0422a84070b4e)) (q (w 0x192a111c3d3082e 0x1964428876585aa 0x138c25f8a4b190a 0x1e146128bd50f4a) (w 0xf0421185a71392 0x1f0c4aa8571082e 0x27fc111883501ee 0x1a3429a885310ca))) (q (q (w 0x11541e0800f0d2a 0xf4c07684170846 0x15c44e4873107be 0x141c402885d12aa) (w 0x19c455540ed90c2 0x1f0c42e4223953e 0x141e2838671900a 0x1c644ac85190b59)) (q (w 0x1cc63dc87b50e3a 0x87c398860d0bf1 0x254026884f088e 0x2c141e1807f001e) (w 0x29bc1e0845708ba 0x14cc29c88530a0e 0x125c43085710d2a 0x3b424a89ff0916))))) (q (q (q (q (w 0x1922026c9c912aa 0x141e2d980ed8f92 0x1364aa86910099 0x2f541e086191869) (w 0xf7453684170b4a 0x12542b8804d10be 0x18664aa89c90916 0x1cc62708c6509c9)) (q (w 0x19e44288c590fbd 0x219c52480ff190a 0x13a430c8bd515c2 0x170c2e281cf0e62) (w 0x1aa443285a50b76 0x13442f83dd0d5a 0x108c20b8a6d1392 0x2554346857112aa))) (q (q (w 0x136026885f196a 0x170c2e281cf1229 0x1a5444545718b76 0x1e0e153863a8c33) (w 0x1f0e4888a4d0c91 0x18c42d782670bf1 0x1aa450789290f6e 0x1aa44d447c98fda)) (q (w 0x139248ac36d0d5a 0x36c0074947985e 0x26a61fc83e692ab 0x125c4e4c4e709c6) (w 0x28ce2ed8a54945b 0x2f8a526c5db1941 0x17c6464a538396 0x298622f845d07ba)))) (q (q (q (w 0x16ec2e1820903ed 0x1cee39d835694db 0xf7c54984b109c9 0xc8419182f0955f) (w 0x297652e85fa964b 0x50a5dbc3dd0b85 0xf0c2d94bdb87fa 0x32161ee8a6c97c7)) (q (w 0x139a0fcc1f9179d 0x74c5214cb1928e 0x166432441d383ba 0x32f616a864c996b) (w 0x1932662c3d30445 0x1c741364cc99496 0x333616a83109997 0x1702667c4d908bd))) (q (q (w 0xfec2724cd187ba 0x29dc3d24cd387fe 0x26a266ac5b30bfa 0x26a627384e3004e) (w 0x335e0fc8025179d 0x170a5d3c4e9174d 0x19ea66cc025004e 0xdbc1d54cdb8cb6)) (q (w 0x28f43514cdd8522 0x2cdc1fd845e947b 0x33862ed85bc99bf 0xe74166837306a5) (w 0x339648b87ba99c7 0x2a6248ac2d51229 0x10ec2144a99839e 0x29fe53f868899cf)))))) (q (q (q (q (q (w 0x1a8a674c3fb07d1 0xfe41f44ceb8c1e 0x18c0328a4299db 0x524073817899df) (w 0x33c62cc864a8293 0x2012679c5e50c69 0x5a2040c8570102 0x9ca67ac04d0a1a)) (q (w 0x76c4d8471b8e36 0x33de3ac889a9363 0x33e642b846710b9 0x218a67dc5530b0d) (w 0x119c42b4cfd99f2 0x1aba680c86319ff 0x340e1b78a7994f2 0x341611286cb0e1d))) (q (q (w 0x341e13e82510479 0xe1c4c6c98d10a1 0x267c0db83b70656 0x161c3cc87cc9a13) (w 0x21644ee84f10c9a 0x154c52480e309c6 0x1a3c165886505de 0x219c35686ab06ca)) (q (w 0x27742788ae68f9b 0x30c442d88590a9a 0x154007809b02c2 0xa0413e802503f6) (w 0x20d43e681450d56 0x1f36114885d10ce 0xa0413e805516f9 0x6a40a087cc95cf)))) (q (q (q (w 0xedc0c881330366 0xcd419581cd070e 0x1f36684833b067e 0x26343e6832b1385) (w 0xcd44dd47cd8656 0x1f363e689bb8676 0x2df61b2868f05dd 0xcac3e6c7cd1385)) (q (w 0x271e4e388549a13 0x25c685c46b10ad 0x342a687c2851a1b 0xc641428d0d0e02) (w 0xa9c1b2880510c6 0x214c0e6824f054a 0xba412783648e03 0x1c064298701039a))) (q (q (w 0x6642a683af1501 0x7bc68743af86fe 0xebc41a815b001e 0x1a4c34a886110b6) (w 0xebc41a4d0d8d56 0x3434430885b02ae 0x201443186930d2a 0x95c15282a70e02)) (q (w 0x214c3558287049e 0x277436d4701839a 0x1534206837f10b2 0x216c41a89a90c1e) (w 0x1a540ab80e110c2 0x1ab435583650d26 0x215c0e682290502 0x27fc52489008db7))))) (q (q (q (q (w 0x1aac349868f10ca 0x219c2e3890190ce 0x9f40f8885f039e 0x14b24d4c1cd0452) (w 0x138c4c8885913ba 0xdfc35184e90fca 0x20d45248b7f0a9a 0x55c070886510b6)) (q (w 0x1a3c34a814515ce 0x18ec306825f06ca 0xc7418c89a910c6 0x1ab4355870104fa) (w 0x214c0e6822910ce 0x26a6527867a8e03 0x293e3558a3d0cf5 0x21525bfc46b1009))) (q (q (w 0xc944fa89af0e02 0x34244e3832f0666 0x34261538ae68e03 0x293e30785c7149d) (w 0x18ea686c35d04f9 0x1e5433e4d0f84aa 0x21b643688829a23 0x170a689cb9907c9)) (q (w 0x120c4cd4d158b3e 0x82c103827c9337 0x34661e185c29a2f 0x323a01ac0350285) (w 0x202268dc285045a 0x20e268ec89108ee 0x2cf268fc81f032e 0x1aac6434d21881a)))) (q (q (q (w 0x2134280881a990f 0x233c28088269a47 0x21ae435886c9a4b 0x21e2436ccd30bd9) (w 0xe764a98883073a 0x254e44585471071 0x334e36787a10b39 0x2722693ca910b25)) (q (w 0x7bc1904d298932 0x30c43438bfc9a57 0x34be2dc86889a5b 0x34c64558469101d) (w 0x34ce2a285531081 0x239269ac4691155 0x196c40b4d378cb6 0x1ab43558d10902f))) (q (q (w 0x32c63478cb09a73 0x13e435686ab1889 0xd9406d8b7c988b 0x34f623b88009a77) (w 0xd9269fc3630509 0xaa40e6838505ca 0x345a6a0c2770546 0x110c03d4d4386ba)) (q (w 0xeec1de856a80f7 0x28466998a109a8b 0x21826a3cd450b21 0x183c4304d498d26) (w 0x13a429f8ce49a97 0x196c35585930b22 0x2174347886519cb 0xcdc433886108ee))))))))) (q (q (q (q (q (q (q (q (w 0x218c15182a9039a 0x271c15788050562 0x2c0c08e42a99386 0x1a4c1544d4d89c6) (w 0x7340f38c888553 0x79e1148233001e 0x353e047808b001d 0x7320f3c1e70502)) (q (w 0xedc1c383851a86 0xaa64e189c70552 0x1a4c34785a50b79 0x8c01482829a87) (w 0xab415381cc8053 0x182c34585a29aa3 0x35562d7885e9aa7 0x2a026abc1910b25))) (q (q (w 0x15c11e4d5986ce 0x81c0e38d170506 0x171c3184d5b8416 0x7326afc2931abb) (w 0x50a6b0c2b9057e 0x6e42c94d638072 0x359e27381689acb 0x20126b4c5db0c6d)) (q (w 0x179c31e4d6b88d2 0x35be156863c9adb 0x217a6b8c40d10b5 0x10342974d7393fe) (w 0x1fd418689129aeb 0xc3635087e50eee 0xf9a076c0ed0b59 0x35de2508b9b0016)))) (q (q (q (w 0x1a1c10883ff0bdd 0x78c0e182dc9af3 0x33436587070e4e 0x9bc1a983570026) (w 0x1d14487873904da 0xd5a0e1c21f074e 0x243c39c826f0086 0x87c1d381c30e8a)) (q (w 0xb7610f85f88387 0x16f2393c54510b5 0x6346604d7b8bc6 0x26b627c89ac9afb) (w 0x25c26bfc05d02d5 0x21826c0c51b160e 0x183c42d8d838d22 0xfa421d8b349b0b))) (q (q (w 0x24ac3fd4d879622 0x120c4ea492b8b32 0x21be437887093ab 0x21c644a84f9103d) (w 0x362640e84f910cd 0x26326c5c02d0e61 0x97c31d4d8d869e 0x13c427c88289b1f)) (q (w 0x20cc27988d89053 0x14044124d919052 0x140440e4d939172 0xcb4433885d1b2b) (w 0x26bc6c68b291b2f 0x36446c988c29b33 0x140419688669b23 0x20740b381b110ba))))) (q (q (q (q (w 0x32e60d88cb89b37 0x36626cec47711b1 0x26bc1a78d8d1b36 0x367e68588629b37) (w 0x366c6cb85370b15 0x14de4d78d8d09d2 0x2c0c6cdc119001d 0x46c5924da189c6)) (q (w 0x125424b800f03de 0x107429e4b259b42 0x2cdc6cf4da18ab2 0xa126d1c3fb07a6) (w 0x155c29e805f00b2 0x36843488da30782 0x14f26d2c1b9100a 0xf0458685570846))) (q (q (w 0x36940f886911b46 0x2c9436984e11b42 0x216442e81b9100a 0x13a443384f90a02) (w 0x26bc6cc8d8d069e 0x2c3229bc81d0a6e 0x14da369c4e107f6 0x14de4d78d8d065a)) (q (w 0x2c9631d825f0399 0x218a6d1c05704f9 0x2de433d4da588ce 0x240c0bd806700ca) (w 0x1d043f887eb0dee 0x219c27e85031492 0x36a62038c729b4f 0xee40a4877318c5)))) (q (q (q (w 0x1f9420586f71322 0x183c5408b3d0fe2 0x1aac432868b10c2 0x5261bc854d0d5a) (w 0x1fc407482d105f5 0x52452487411b4e 0x140c27c814d0d56 0xde42a6886709fa)) (q (w 0x3c04a88568293 0x9f42068c0d004a 0x218434b8b3d0502 0x1e0c5ba860d04aa) (w 0x644274814910c6 0x6c441a81b9100a 0xca40e683b510b6 0x219c27c88590646))) (q (q (w 0x14dc6cb881d065a 0x1ab46c68d99135e 0xd3c4f3834f0d56 0xbee27888588293) (w 0x14de27884e310b1 0x248a0a4c7010291 0x45c42c47738366 0x298604a8a609b2f)) (q (w 0x164a6cccda30505 0xaf45a74da3890a 0x36ae19b81cc9b4f 0x193a6d6c68b10c9) (w 0x30de2418c3f186e 0x36be10682090505 0x117266fc3bb19bd 0xf26d8c3bb0852)))))) (q (q (q (q (q (w 0x69442e403d87fa 0x14c03e4db3900a 0x36de2ad85909b6b 0x1f626dcc5631b45) (w 0x36cc42a4dbb8a16 0x20a64148d929b67 0x32724bfc6b712fd 0x1ac43a04c9d8716)) (q (w 0x364e3598a808e83 0x322a61fc573187d 0x46c6954dbd845a 0x2eee2ba8bba9a57) (w 0x31f26dfc6b118e9 0x1ae46af4c7d872e 0x2e5e3608b969abf 0x1ff24f1c3bf13c5))) (q (q (w 0x2453047fd8aea 0x331e3598cc694c3 0x245266ec39b19b9 0x6744e64915832a) (w 0x24c635c8930939b 0xf22562c6b11589 0xeec58343c98aee 0x26263588988960f)) (q (w 0x31d24c3c6b7130d 0xe6c38a4c758d6e 0x287e1cb8a1e8e2b 0xeba1cbc3971a05) (w 0xe6c5a543af8d7e 0x340e35887bc9697 0x1dba5a6c6bd1699 0x2404f476f8d7a)))) (q (q (q (w 0x2c091409d813a 0x15bc5bd409f8242 0x48e2b98c408243 0x32c22b7c5111809) (w 0x1ae43dd4b7b8d2a 0x310635b8cdc8f77 0x1da23ffc5750ffd 0x1adc50f45778aee)) (q (w 0xe5e35b83968ed3 0x27521d7c29f075d 0x1afc5a549d58ae6 0x1d862b98760943f) (w 0xbdc16d80491595 0x14b429580c90206 0x120c61f864f0c92 0x2e4a081c6ad0b32))) (q (q (w 0x7bc5e74acb8046 0x2e4e2418c869697 0x1172643c5990b5d 0x16e46504cb18842) (w 0xca45924cdd805a 0x37066c683b7156e 0x1f742a987990b0d 0x1ab435589789b87)) (q (w 0x200c234883c92f3 0x371612a823c9007 0x3712301c60300be 0x216a6e3c27d1b32) (w 0x27fc2a28dc98d1a 0x1e8c3cc85af0b0e 0x219c33f87d30fba 0x73c0f8885f065a))))) (q (q (q (q (w 0x52435686ab1b8e 0x17141a789e71b1a 0x372e19181cc8fbb 0x372c0f2860104f9) (w 0x6446c687dd0c3a 0x279c31d863d1b82 0x33a422b47dd869e 0x373e1948dca9b9b)) (q (w 0x18ec6c68dd18c3a 0x37561dd86269ba7 0x162c3ea853f0fcd 0x17b443383ff0cfe) (w 0x17140a486ab065a 0x6c441a83790c1a 0x279c6e381f103ca 0x21746e98d8d069e))) (q (q (w 0x18ec31e8dc10fba 0x1f9e1e385b08fbb 0xa023eec7dd135d 0xf9c2724dc18c12) (w 0x375e6e3863a9ba7 0x26ba6eacdd50bd9 0xfa26eccd8d065a 0x17c22e4ddb9b62)) (q (w 0x377e1a789e69bbb 0x378642e81b916fd 0x16926f1c05b15cd 0x2e642f74de58c0a) (w 0x367c4024de78b7a 0x37a604780971b3f 0x8b42d282eb001e 0xc841948de71b9e)))) (q (q (q (w 0x36344d78dd90fba 0x37ae1418d9904fa 0x13542e283c313d9 0x1ed448189ab0cfe) (w 0x165c430860f0bf2 0x73442c8de7045a 0xca4191886310ce 0x3fc011800f0232)) (q (w 0x9f46cc82151bd6 0x52435686ab0506 0x26bc6ec87dd1b1a 0x16841168dce93db) (w 0x1f746f44deb84fa 0x12ec6be4de9801e 0x19644308673149e 0x195c116825104a6))) (q (q (w 0x218c43381cd10be 0xc8406c80dd01a6 0xca41918de905d6 0x9f41418dd90fba) (w 0x26bc4f68deb1b32 0x183c2fc40d39b1a 0x171c33f87d3142a 0x219c42f89ff10c2)) (q (w 0x1f740a486ab10c6 0x8544f6822d1bb2 0xc8c0e680d304fa 0x34e4d78d8d0652) (w 0x3782339ca3909a9 0x215c4d789ed88ce 0x9742858ade9473 0x217440283b709ca))))))) (q (q (q (q (q (q (w 0x16426bec46708d6 0x35f442c4de1980e 0x1e8c2d883c3078e 0x219c2e381cf0fa6) (w 0x217c3ee88631bb2 0x734380831d03e2 0x34c0f289af0646 0x351c6034d7d9b1a)) (q (w 0x115c2c98c9f0a6a 0x3026f4c3b70b22 0x2014049828104a6 0x215c6f4885d08ee) (w 0x26bc19181cd1afa 0x1e8c2d883c303ca 0x524355867f0fa6 0x376443385c7039e))) (q (q (w 0x7c442f87dd10c6 0x24726becd8d01a6 0x29244324de98d56 0x37b64f688569bd7) (w 0x1f744318a391af9 0x37be6e488649473 0x11dc402809308bd 0x171c0a48de90786)) (q (w 0x248e0d689229bd3 0x1a94351854d1b09 0x1aac48887d51372 0x15346c94d858292) (w 0x1a2c346886110b6 0x20d41bc8d851bd6 0x1f5442e89b90362 0x171c51c867f1bd2)))) (q (q (q (w 0x35f4431886710be 0x1aac06981cf03e2 0x37643ee8d8d0292 0x8da069cddf135e) (w 0x2540074149849e 0x28ea3eec097046f 0x2b046c64a39812e 0x34e6ef80d3135e)) (q (w 0x233a4d7c3790e81 0x171c4764a3b8d22 0x171c4734d7d91be 0x2b0444f4d8591b6) (w 0x344e68985c29b1b 0x37663528c610d4d 0x17f26efc65b1181 0x286c4804de9881a))) (q (q (w 0x9f40e781f110be 0xac46e7832d0452 0x9f2480c0d310a6 0x2936114834b149a) (w 0x219c52485011a71 0x216c2a2868f10ca 0x37c606988530d2a 0x2d94526ca4d0c79)) (q (w 0x1c0440e81911be2 0x217415880d310a6 0x8a46848b7c9be7 0x37c2684c00b0396) (w 0x6446f98d0916ca 0x214c1d98701103a 0x19fa6f9c85d01a6 0x342452647958f2a))))) (q (q (q (q (w 0x153464b867a949b 0x1a54432885b1492 0x34c42986ab0d1e 0x20d431e85c510ce) (w 0x37cc5268b650362 0x214c48087010766 0x373a480c2b101a6 0x325e1548a4d9716)) (q (w 0x18ea684c0d902c9 0x240464b4df395a6 0xfa480c0d310a6 0x14d42c544038806) (w 0x16926fac457192f 0xcb44e14df78d26 0xc8c4e14df99202 0x20726fdcda71202))) (q (q (w 0x24045c84d979b2e 0x270c52689e69723 0x373c4e14dfd9202 0x28342c54dff9202) (w 0x308e611867a9c03 0x292435087eb1206 0x219c355868f10ca 0x18ec30686210a9a)) (q (w 0x37ec4f381b1106a 0x2e444808dff1bfa 0x21725c8c85b1bf2 0x1c0440e8b911be2) (w 0x2e466fe81911bf2 0x34e26fcc1ad1069 0x2e426fdc5010aa6 0x240648089e70d2a)))) (q (q (q (w 0x19f433d850316f1 0x158c5484b798d56 0x188c03c82629723 0x98e23a872a80f3) (w 0x188e2c584e31b0d 0x7326fec1f11bcd 0x196c4744dff85be 0x21342a688ce9c07)) (q (w 0x5ec37b87f09c0b 0x1961c180651b26 0x20744328c4510cd 0x9043814c4590b6) (w 0x6b448089248483 0xaa44e381b110ba 0x382641a8e07931a 0x25c42c543838706))) (q (q (w 0x383668588049c17 0x1534707c69510b5 0x3824709c98d1c23 0x385e32d88809c2b) (w 0x1ab429589dd10b1 0x21640828c3e9c33 0x386e40e885110ca 0x1a3c70c87871356)) (q (w 0x1e1e4c6869510b6 0x2194433848116f1 0x2644481852b103a 0x37ac35087e50fd6) (w 0x162c274878717e2 0x1ab4355842d0876 0x385470483810706 0x216c3478407036e)))))) (q (q (q (q (q (w 0x1a4c430860f0d2a 0x2404431898d0552 0xed45034787938e 0x1a543c384270852) (w 0xaa44e389c30d26 0x311442c4427931a 0x263434a868f10a2 0x13f42378b788f0f)) (q (w 0x207440288670cfa 0x6e448088630d56 0x263415489c7036e 0x37ac35087eb1206) (w 0x38241c083830d56 0x2184307868f1c2a 0x2404431898d0d26 0x33640074381938e))) (q (q (w 0x24045898d2d0f4e 0x13dc55c4383938e 0x14b40b980310256 0x1de433086ed13a6) (w 0xc3420584110f02 0x1ab435589d509ae 0x1f7449b80c7020a 0x38240c889dd08ba)) (q (w 0x1a5442d84271c2a 0x218c34988610c1e 0x6dc40e89c31202 0x271c15481b9100a) (w 0x2634347886510a2 0x13de25d8222861b 0x109c49c8661962a 0x15bc28689c71202)))) (q (q (q (w 0x1a541c0830d10b2 0x1e9a376c98d0d1e 0x1bb45898383012a 0x270c18688590ade) (w 0x1a5421389c71202 0x2634349868f0b4a 0x218c4028d0b0702 0x263415481b91202)) (q (w 0x27b4154430d938e 0x271c4808863131a 0xe0e60485ea8703 0x19ea213c27708b9) (w 0x24046d246ed8b8e 0x1de6186885d138e 0x31e23d3c68f1319 0x1c045b281bd0452))) (q (q (w 0x270c4c682a9138e 0x27543d38dea93ab 0x5b4186877910ae 0x291c40e47a79c12) (w 0x1a843f589030ee6 0x1aac4ea88670f4e 0x2404431898d0552 0x3854704816d138e)) (q (w 0x1de442b830d10ba 0xabc3b981bc8ef3 0x263415489c30ef2 0x5b44e3890110c6) (w 0xc36186885d1c12 0xc343b9c60f1a91 0x271c4808863131a 0x218c3b9898c861b))))) (q (q (q (q (w 0x215a3b9c9c71202 0x1a4c4c647798702 0x894388875c8f4f 0x5e429682430952) (w 0x12c06986ad02f6 0x26341d982a88487 0x13a470d44a9938e 0x73403c83bf153e)) (q (w 0x24c5fe8787066e 0x7ec380868f0b4a 0x1ddc0b6827d040e 0x216c2a68d930fca) (w 0xa0404b84a90d2a 0x21844c689c3140e 0x2404431830d0f4e 0x2fe470c4079938e))) (q (q (w 0x1e46bc8cdd0e62 0x15346c987e51322 0x2184186890110c6 0x216c4e3827d0f4e) (w 0x26344e18a070d2a 0x35cc2fc40799c12 0x101c12188591272 0x1ab4296852f13ba)) (q (w 0x218415481911382 0x263434a885b0d1e 0xaa41da80788953 0x1e63bc89c7131a) (w 0x5e407380e919dd 0x1c378471182f6 0x20d23bcc1550de3 0x151470747879c22)))) (q (q (q (w 0xaa44e381b110ba 0x218c6c98787131a 0x218418689c71202 0x270c4c68079046a) (w 0x20d470984a88f0f 0x11bc42b885d0362 0x28544f6847708ea 0x1fc43f286f71322)) (q (w 0x240443182a90f0e 0x8d43b9830d138e 0x12a64e1898d00f2 0x49c3f886f702f1) (w 0x20742a989791b26 0x6b40d9885d106a 0x64425488050372 0x271c48088630552))) (q (q (w 0x8d44308773061a 0x49e4e1898d00f2 0x24e442f868f13fd 0x103442b8859131a) (w 0x34c08281010ef2 0x101c2fc88510192 0x1f9450a85fb0092 0x21843b982150f0e)) (q (w 0x270c4c68079046a 0x1f344e34101824e 0x49c080881c824f 0x201437580310203) (w 0x33bc14c824c8063 0x2b40be424d8d92 0x2b637a86eb0256 0x4a4058829d0499)))))))) (q (q (q (q (q (q (q (w 0xc4056817101d2 0x1b8408082a90322 0x102c36188050fe2 0x28542fd840d0112) (w 0x218c1868d930fca 0x1dcc10a89c71202 0x263403c823510c2 0x270436386df1386)) (q (w 0x1d742ea86308063 0x5e438880eb053a 0x644355840b0062 0x1fb450786f50552) (w 0x364c3f28a150bf6 0x271c4808863061a 0x8d44308773042a 0x20144e1898d00f2))) (q (q (w 0xe0420940318d9a 0xc43bc817b00ce 0x64406986cd0ece 0x28542fd86f50552) (w 0x218c1868d930fca 0x1dcc10a89c71202 0x263403c823510c2 0x2b2018c8051386)) (q (w 0x4040c8803101ce 0x26341548805061a 0x124031817a8063 0xf0c0ea801c80c7) (w 0x215c3ae84570d9e 0x3a44f68475014a 0x5e4032806701d6 0x101c4dc810102f6)))) (q (q (q (w 0x17ec0318031005e 0x218c6c987e5142a 0x1dcc10a89c71202 0x270c03c823510c2) (w 0xaa40c8830d0dea 0x764288805131a 0xaa40c881710159 0x102c1314065931a)) (q (w 0x1be40e286ef02aa 0x218c069829d0532 0x215a033c9c71202 0x2c44f6807f08ba) (w 0x5f407580e900ce 0xc017801d00ca 0x64440280630062 0x1bd437081010552))) (q (q (w 0x1f9450a85fb080e 0x2404431830d1b26 0x21843b98215138e 0x270c4c68079046a) (w 0x119c47f88568007 0xaa44e181b910ba 0x271c4808863131a 0xc65c8834803b)) (q (w 0x17ec203801d100a 0xaa46c987e5142a 0xc344e3890110c6 0x8d443082150ee6) (w 0x38444e1898d00f2 0xe7038835131a 0xc3f78e111b25 0x24044318e07106a))))) (q (q (q (q (w 0x8d4430830d138e 0xe4e1898d00f2 0xe00181271039 0x7636386e30215) (w 0x2192017c2b30501 0x55c1b240318d1e 0xca40e640638712 0x19e349885280cb)) (q (w 0xf3c3ae407981a6 0x29619381cc8113 0x294152822904f9 0x7c423588050662) (w 0x18f41938d50815b 0x27d405688630bb6 0x2b60698853065a 0xba45f580d906c9))) (q (q (w 0x2b442b80b18fba 0x7c44f7827d04ae 0xcc419381cd0452 0x2c2056c0d310a6) (w 0x8a413e828504ae 0x39e4ee84d08163 0x2c442b82a516fd 0x36402a800e8163)) (q (w 0x240c33d40e98046 0x27fc2e385f90f6a 0x3ae430860f0d56 0x214a080c2110b79) (w 0x4a606981278d1e 0x3fc42c84f90ce5 0x2945f5811910ce 0x4042e2800f0786)))) (q (q (q (w 0x1aac2de8cd90b86 0x207406988530d5a 0x29245c041018e02 0x21644ee84f909a2) (w 0x3fc014800f0232 0x20743568dff0642 0x217c4ff88650e02 0x8cc14185a50202)) (q (w 0x214c11a89c70452 0x219c09489f501a6 0x171c31b88628257 0x1f4c2fc867f0c1a) (w 0x1aac3be87770f6e 0x216427c80e710ce 0x1ab45f5811901fe 0x1c0440e8861042a))) (q (q (w 0x1694080885f13fe 0x271c11482330506 0x27d40698853046a 0x4ac10888670252) (w 0x3c1af8d2a81cf 0x27d406988530466 0x10347074101938e 0x19f20aac0d310a6)) (q (w 0x5c643386ab1492 0x192416d865d18a5 0x215a0bcc0d30c9e 0xf0c203815508c2) (w 0x1e8c50a85b30bfa 0x73c13d81710fa6 0x218410a810101ce 0x27d40698853046a)))))) (q (q (q (q (q (w 0x5544b9885e82ab 0x8d432085a5138e 0x5564fa80d310a6 0x73c0f887a31aa9) (w 0x84433f812b0fa6 0x27d44e386ab0b8a 0x734193815510ce 0x217c4ff822903ca)) (q (w 0x214c11a89c703e2 0x4ae32089f501a6 0x1e942058a4b02f1 0x125c2d98cd510b6) (w 0x139427183c308f6 0x219c09584e90a06 0x31c179832713fe 0xc7400781cd10be))) (q (q (w 0x73c0f781e503e2 0x8a410a88550732 0x214c11a88610466 0x1c0440e89f501a6) (w 0x402095c9c70c82 0x292080c12b01ce 0x271c080812b8662 0x34c42989f50452)) (q (w 0xa41af83208203 0x271c09580e7001e 0x34c42982330452 0x1834517402993ea) (w 0x28542d785f90b8e 0x13e40b887d30f46 0x217c19389ff10ce 0x73c0f281f1039a)))) (q (q (q (w 0x8a410a89c70052 0x34c429823510c2 0x1904380881d13ea 0x26a2014c10110b2) (w 0x6c467240e78d56 0x15342a2883510ba 0x218c3ea89b90f76 0x2a1c25041019202)) (q (w 0xc741b284e301c2 0x217442f8de70632 0x13e428085c710b2 0x40433e867b09d2) (w 0x21842d28a4910b6 0x1a3c43286930d2a 0x218c380881d0d56 0xe1c19688671202))) (q (q (w 0x34c4298323039a 0x20141ee8d0a8257 0x17140dc85bb10b2 0x19ec42e885f09f2) (w 0x4046f880eb0cfa 0x219442d81910cb6 0x1a3c34a8de5076e 0x207406988530d56)) (q (w 0x219c48088630e02 0x20d2075c861042a 0x55642d81018a9a 0x4ac127823101d5) (w 0xc8c0e68387065a 0x2baa075c0d310a6 0x2a32095c6ad0d56 0x5c627184e707f2))))) (q (q (q (q (w 0x35620bcc58b10b9 0x216c2a6840d1672 0x1aac347869513fe 0x34c429838d106a) (w 0xebc707417d8be2 0x5f442b8093100a 0xe3441a89f510aa 0x218a0bec0d310a6)) (q (w 0x1e4430817d164a 0x29c413e81f110be 0xc0c0e6822904ae 0x3ac4fa80d310a6) (w 0x24c1d7880480f3 0x3c0ab86db106a 0x1a4c430827900aa 0x34c429869510b6))) (q (q (w 0xebc4cc883482fb 0x5f414082a5100a 0x7bc18c831d06ca 0x8a40e5807910aa) (w 0x1a4c43080eb13ea 0x34c429869510b6 0x5f4058827c82fb 0x27d4114878310c6)) (q (w 0x2c6069885301d6 0x17e421983f10485 0x5ec29785af0b66 0x1bdc4c887a3142a) (w 0x153435387f10fca 0x55c41a819506fe 0xd940a28055001e 0xa040e781ef0632)))) (q (q (q (w 0x2c4306825b04fa 0x1ab4355885f13fe 0x21541cd8701103a 0x3ac4fa82290d1e) (w 0x216c349886100f2 0x2b406988530d2a 0x27d438081cb069a 0x13e461f40ad81d6)) (q (w 0xd9402a89ee8163 0x216408c800f0466 0x19ec3e987770162 0x170c07f85c50056) (w 0x1aac0f883210b7a 0x1c0440e80d310a6 0x8cc4e283648163 0x214c18e8119001e))) (q (q (w 0x2f8a0bdcd2b01a6 0x5ec19084e7039e 0x192423d89dd10b2 0x27fc43287a30fea) (w 0x34c429868f0d26 0x73c23d850682fb 0x139419084e30786 0x13a427c885902f6)) (q (w 0x27fc0be87d30cfa 0x216c52480b110be 0x1a3c34a88650b4a 0x73419388670d26) (w 0x1aac03c80ad1bfe 0x1c0440e80d310a6 0x219203cc0eb13ea 0x81c13e81290052))))))) (q (q (q (q (q (q (w 0x1e419489f50416 0x1e66958d9a8053 0x18ea001c0290005 0x45c40e40298c42) (w 0x2c614a8804815b 0x18f2075c2750c79 0x15c6ee41299baa 0x5f64be874082f7)) (q (w 0x7563588af10e81 0xaf4118c5df0c79 0x9360b08ae68487 0x2182131c3c710ad) (w 0xa7643282998d16 0x196c2e387c90d45 0xc4a154c60f0d66 0x2e1c22b430d85aa))) (q (q (w 0x7321afc4e101ba 0x1db422943818662 0x26941d343af929a 0x104e47982708817) (w 0x34c10f8a5d12ad 0x11862ed8bcc8867 0x11d6069821f14e9 0x2312254c599118d)) (q (w 0x9f2283c8ad081a 0x76c55445d5842a 0x1b6e07f84e28ce7 0x1b8635d8501158d) (w 0x1b8e026888b103e 0x13446b86e11061 0x1bbe0698ccc8dc3 0xa0237ac0091b15)))) (q (q (q (w 0x1bde0048025047a 0x215a37cc14d1069 0x332c35747118aea 0x34c35987fa8ecf) (w 0x1de60698afa8ee7 0x1b5614986d51abd 0xeaa25cc4b912c5 0xb4c18b47878526)) (q (w 0xd5402382268f4b 0x1592113c0d306a6 0x1e9e0c4818500e6 0x228a3e4c4831979) (w 0x236a3e6c873100e 0x9c44ab887d03b6 0x1fbe3a888a08fdb 0xeda403c60f05b9))) (q (q (w 0xd040e64873855e 0x36c27148f38672 0x25f615a83b692f3 0x14ba4c6c1cb1535) (w 0x96c06049a99892 0x73c6f3426184c2 0x271629f818a9383 0x1a924e3c54f0e55)) (q (w 0xdec1be49d58b02 0x94e129823c86fb 0x732517c55113c9 0x1d7252ec2a50556) (w 0x271a53ac5510a9e 0x199c66949c78aa2 0x7cc58d4a878cb6 0x2a6e2e8875c951b))))) (q (q (q (q (w 0x9b4137801303c5 0x9be238875283c7 0x379a3a9c01703c1 0x3a554c5bd1b5e) (w 0x1a40c24ab982ae 0x1b2437f81e295d7 0x2c6e2118af695f7 0x2812592c0911431)) (q (w 0x1edc2fc4a058116 0x2de604a82809673 0x244a5c0c42318c9 0x7a46bd4b8781a6) (w 0x183c59c877297c7 0x302662b86ae97f3 0x1a8a515ca2b0d45 0x328431e4bc39786))) (q (q (w 0x9f41408025188b 0x5a421089e89893 0x314e3068b2e8843 0x14ba62bcc9b0b25) (w 0x7322fac6a70bea 0x34c4a64c658722 0xedc1c889be98f3 0x9f264dc1a9066a)) (q (w 0x6dc3e84cb9839e 0x26ee4dd8c9a997b 0x2b1a64dc7d11b25 0x177431e4ccb9b22) (w 0x33560128ca0999b 0x32e2672cd911231 0x151c6314cef842a 0x1bfe37f86c89a17)))) (q (q (q (w 0x33926aac5e50c79 0x34c3d44ce5809a 0x356616a87788f53 0x1bb2364c3750d91) (w 0xa4c3b44d738d72 0x16cc1f885d89af7 0x18444f24d8b8b5e 0x283422083c09b5f)) (q (w 0x7441884dd58c76 0x381e5e383c09be3 0x1a92704c9710b25 0x87c53c4e0f8a8a) (w 0x15647044a7981a6 0x158c7044e118b22 0x9b270ac5911c27 0x12dc6ea4e19842e))) (q (q (w 0x38762a281d49c37 0x18ea63fc9c718fd 0xa341364e1f8566 0x2f4a710c95b03a6) (w 0x2f4e31d863d0c42 0x302711c21f06a5 0x16645fc4e2580e2 0x38a62cc864e9c4f)) (q (w 0x38ae6cc823d04f9 0x7b2716c10f001d 0x29dc2fe41ed8422 0x362a717c59915da) (w 0x164a718c6cf0f5e 0x37562c88b2b1baa 0x364a719c1af1c29 0x2c1c7054e3597de)))))) (q (q (q (q (q (w 0x38de0da85909c17 0x1cee10f873b12ad 0x212a71cc97d0399 0x1d64467484b8cb6) (w 0xe2c1c681cc9c77 0x38fe49f88ea9c7b 0x39061e3892b11cd 0x1c52721c283109d)) (q (w 0x1440c64e458522 0x39261bf883c9c8f 0x35b2725c3c714c5 0xacc56d4e4d857e) (w 0x97c12b8d689c9f 0x394e04b82849ca3 0x288a2f1c5e30b81 0x34d2511c9130e8a))) (q (q (w 0x2d8269ac5870a8a 0xa941404b618a8a 0x207272bc2291cab 0x7941414e59820a) (w 0xa4c3f94e5b8556 0x397e1e181229cbb 0x39064768e4111c1 0x203a730c5451195)) (q (w 0xdfc0ea480f8a8a 0x76c20985b09cc7 0x22ac0a6883c8827 0x399e10f8c089ccb) (w 0x14ba712c2b91c49 0x150c57689d3085e 0x39ae03880bc9cd3 0x39b6034808d0179)))) (q (q (q (w 0x39be004800b02c9 0x61a09cc1390189 0x3546bf4e7180e6 0x3ec0c34e73888e) (w 0x21d4473455d8aba 0x39d61498b4890eb 0x62a72ec6bf1cb9 0x10344234e739ce6)) (q (w 0x44c7164e77907a 0x28764898a1c8227 0x19fa3f3c1db0fcd 0x732716c6c109e2) (w 0x120c3274e798672 0x1fc0604e7b85aa 0x9740c34e7d850e 0x5443654e7f8726))) (q (q (w 0x118c23e4e81829e 0x3462741c4650ffe 0x32c00e4d19839e 0x9c200ec4d5099e) (w 0x88474144cd899a 0x10342a283c90bfa 0x29dc3fc89ab09e2 0x8863fd876b15da)) (q (w 0x73231bc25f0c6d 0x390445a4e83849e 0x3a160ed8c869c83 0x236c47186ed11cd) (w 0x224437688949d0f 0x2c44314e89911a 0x3a2e0d983b68163 0x111a746caef1005))))) (q (q (q (q (w 0x87c47140bb8176 0x32dc4024e8f9122 0x25f61c3897c996f 0x372a748c1a31039) (w 0x3a4e1db82b50576 0x20d2491c92310c5 0x22d274ac81d032e 0x225274bc8230a02)) (q (w 0x14044004e998a02 0x161c74b84691032 0x15ec5088ac69d2f 0x3a6674c881e9d37) (w 0x398274ec5531099 0x3a5a730c80f08ee 0x2b144664e9f8a8a 0x31ae63588669d43))) (q (q (w 0x332a751c63b1a01 0x68440e4ccb9422 0x2122753c8051d4b 0x22ca754c82f032e) (w 0x22a441e88ab1726 0x230c6ef86a49153 0x62c25e80fc9167 0xe445d144bd830a)) (q (w 0x246e001891a9747 0x2e8e4238ba30399 0x161a755cac510c9 0x1d8c007491b9236) (w 0x2d7c57083dd0232 0x203c6928d349d5b 0x182692ce971d3e 0x10f431d4e9f8876)))) (q (q (q (w 0x117a757cb331272 0x1ac05f4eb1811a 0x3ace61a84e480d7 0x24ea64cc1ad1931) (w 0x2b841ee8c190ca2 0x1a40604eb58d16 0x3ae6203853c9d6f 0x22fc45d8ddf1261)) (q (w 0x23a275dc8c31b22 0xf747594ebd958a 0x24642a9884a9d67 0x24e275fc5871d3a) (w 0x24ec5968bc11702 0x2e066f383dd186a 0x239c43a8e2711d5 0x389e44a88ed11c2))) (q (q (w 0x27c45e7802d03f1 0x3b0e75e88ea9d83 0x248440a88171221 0x1a545084ec59032) (w 0x3b261ee84e49d8f 0x37224a9c9531111 0x372675580030eb2 0x3aae5cf8329193d)) (q (w 0x3b2e31d843d1669 0x3722766c727158d 0xcb443385010006 0x3a9475588049b93) (w 0x4946e481911d2a 0x1a841bb8a869b93 0x26e440389671b26 0x1e5c3c98a15141e)))))))))) (q (q (q (q (q (w 0x1e5e30785870f22 0x2fe2755c4951d59 0x1e5c2a8854f04de 0x19043458861043e) (w 0x9be2d3886310ce 0x153e43385011589 0x9bc3cbca6910bd 0x1404001854f10ca)) (q (w 0x373a137c86310ce 0x3a5475288051932 0x4941968dc904de 0x2b14018426f90a6) (w 0x9bc19688670006 0x9be19688670a02 0x2fe43b385971381 0x380c678454f843e))) (q (q (w 0x34da4e0c8e911c6 0x196c6754bf98c1e 0x237446f88db19d7 0x37261bc8e669a6f) (w 0x9be137832b1039 0x221a6e7c60f15e5 0x34f2733c81f09e6 0x196c4984d3d8a02)) (q (w 0xadc31b83b69d4b 0x3ab606987588c6f 0x225441c865b1bf5 0x37ee069881f1126) (w 0x37ea478c39111e1 0x100a68fc0d31a3e 0x9943e642138426 0xd5606983548807)))) (q (q (q (w 0xd621abc0d306ad 0x34c1a9435981a6 0x1e3e069878e86a7 0x342a3e6c0d312ad) (w 0x1afc4a549578ada 0x342e35c8d5c9297 0x26a239dc0d30e75 0x69c62b49a981a6)) (q (w 0x26c61d089b098af 0x1b5257ec0d315f9 0x34c3f646d58d7e 0x102e1cd840a8fdb) (w 0x2d22339c3a10ce5 0x1ad45b043998732 0x2d860698c089693 0xaa25b9c0d316e5))) (q (q (w 0x15d41d742a98b32 0x30260018b66875f 0x70a612ccb11849 0x1afc5de41c38736) (w 0x40e0698102977b 0x252a186c0d30619 0xe846f8494b8736 0x37c635a8e0e9abb)) (q (w 0x388a2bac5751ae9 0x15cc61b4d7581a6 0x1b561cd86d48ae7 0x2f4a1ccc6bd0731) (w 0x15b45a44c378572 0x23ac4e088dc8adb 0x2d2623b8ec49383 0x23ac45f8e031545))))) (q (q (q (w 0x9c4a34dfb905e 0x9540e649479596 0x22fc5c988489c1f 0x40a5c9c8e91196) (w 0x1e443bb89910fea 0x207c44489530256 0x221c4468893112a 0x15ec6c880d3111e)) (q (w 0x4ae194886c8207 0x15da4a9c60f11a5 0x15de45688c50a0e 0x2daa711c24506a5) (w 0x27925b5c9d31496 0x1844309847f05a2 0x166416e8be50c96 0x1f2c3fd87b70cb6))) (w 0x47f8ff2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,63),(3,220453289410566),(13,59485062437019035034756677438475403335),(14,6936816843775835016753970621267974),(20,132504909906093),(23,1085463728873414798),(24,1532018),(26,65289410570967669760229511),(30,896308694488260742),(38,1835103),(49,7121285483450149871763),(50,106115154477228),(51,1925178),(53,6494033116405420875912),(60,7932924208295196156042),(61,995390085313699978),(64,113259361722383),(68,34155253799430815851380785),(78,113261375783055),(79,117659959230615),(82,136901479989416),(86,118209782145048),(88,131951059410991),(93,71334740848004539675189385),(105,516155),(106,8117414157133615882380),(115,36574286205938771480272946),(116,10403111055),(117,1085495065290563751),(118,35063091988392191936053318),(121,64383048328715367900954771),(128,10469744731),(129,22655974087340532602529647015762970275412795899936),(137,100615582834826),(144,12618009843415447429145),(145,12618090910408166268998),(147,1990714),(148,614091106010991057464523587752),(149,74961998034791482231546006),(151,17833685210871661313736710),(156,6493974574008781381772),(164,837766849148313738),(170,14631010397),(179,119859250954395),(180,14362984543),(184,995413729243398294),(188,14765719648),(189,13892935819),(190,1670901989926207548),(205,1121529363693281496),(225,21269960392203468670707772822600941615),(226,222104838832168),(233,31131758528153741401669642),(234,4464630031478080127036),(241,6126015639875800311292665824362536),(243,6899893028269067485329),(246,127008761110697),(252,599232499111764944048062873734),(265,128103306305670),(272,174244678607417233304173662399103211388975),(273,75264561576132710451806408),(275,777516413555760094553181634604),(280,132506654736553),(283,932341339932188806),(288,18438258805648117498970122),(289,132506654875817),(293,940873119763265763596097454152),(294,8080516174183870578843),(297,1053944578862850186),(304,1067448230181216398),(305,113256610586695),(311,7121267441558950232111),(332,1990762),(334,933994),(340,299616250293822049564072837167),(354,1080969475564880016),(355,267427390867306544109615136794),(366,13355929156955920621615),(371,9003105606938620502163),(374,102266796662930),(381,117655865139289),(390,1396179110363324438),(419,136352328237208),(421,136351657074840),(425,1414163272303001642),(426,1414163272303001626),(427,1414163272302936090),(428,1414162721943142426),(431,972895730905170071),(446,224854490456104),(448,136901480054956),(449,8855486620551492485288),(455,869298643475431581),(459,423374103060561962),(460,4464535439940503601184),(462,105565600006207),(463,11585037195888474431514),(471,38688983890914605919617038),(476,220457719136328),(484,103375480398456633684475911),(487,1842034374364004401),(488,6937391252185562137352696987500616),(506,1612345298024734790),(513,1080969473349263407),(517,38688024574640084908032014),(521,257522660594037597616292093966),(522,32039633624114613744893962),(528,129206979223647),(531,932356185419800747),(536,1630361895557636173),(537,32644945066125572801159182),(557,113813011087375),(560,75264524642109965081100456),(570,32644945066126123295170586),(572,3542153207406987378704),(574,27506272503542194532073478),(575,174244678769698795472277856769012268490799),(578,123709622419609),(580,34458149440711615975153682),(596,8486484121854260568154),(604,16645005529),(606,465519862336850895076083253388),(612,4464630032027500372023),(614,91282791774431630768521230),(635,616568195199875894981376540872),(643,8265123242997524987979),(652,16174096433),(667,7969939278235767152729),(679,2765619114074907510525019375648251204033970223),(686,66196547657538609962229900),(688,123709890822301),(691,123160135155868),(692,968386083359498375),(694,522470889196339260),(695,9187568539678377894089),(696,4685796227187843842207020829040662),(697,34760233285634986286137366),(698,12765628834750780792858),(699,37222805957337297256416767353769615374),(700,15052975561944064507982),(702,74962293200719308041846987),(746,96768768655403),(753,1121523314097201318),(762,63145347830451359732031829871780257818),(769,130305752514731),(779,4464621032526035189812),(780,123159999938618),(783,8670987641972487217325),(785,38884584388056541272163294952773828742),(795,1085495066498539680),(816,5050926655077383331689635646202056),(824,16107962512),(825,3837386676579804241942),(855,237503102304318),(865,213856219643910),(866,120410415939723),(867,216055242899462),(868,14314948153214964662301),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,2332742054721694262400277683683342),(873,8597218685024632193230),(874,36574175493948579860832288),(875,2842939),(876,3547451),(877,118761685925911),(878,216057524879400),(880,599230684468377668925912498208),(881,554653358258817627955743113248),(883,3318039),(885,3514649),(886,13872528070710125273191),(887,1396179110363324454),(888,155582103371782),(889,3318043),(890,118761685573767),(891,70729023428980979902242951),(892,85768014356507),(893,13208413748962376736809),(894,3187015),(895,162181455118376),(896,1253439),(897,17531343052985563827470346),(900,162183602864200),(901,218258695880776),(904,13825204315),(905,132506721984657),(906,316932297315451575566866841614),(908,3449191),(909,38689094494803009225408526),(910,3547439),(913,3186995),(915,14630527069),(916,3350835),(917,222656742391880),(918,3383607),(920,972895730300936330),(921,8117553796213210955915),(923,3547447),(924,3383611),(925,32340979549718945017839630),(928,1711434386572542012),(929,136355079839911),(935,3547457),(936,175926223003696),(937,10847144907794660253719),(938,68010231737543660301041803),(939,7896138818633998917771),(940,436899197540089888),(941,284754017687187866719820660761),(942,224306009833544),(943,1824024375511933004),(944,124829228345221518832894039),(945,120410416398475),(946,13651113095330338922551),(947,38689094494803559316799526),(948,423374103060545568),(949,3481935),(950,3514703),(951,931027632500050764523907825696),(952,34457559077345613054541842),(953,233104049160251),(954,123709555318987),(955,3383639),(956,4722789854223926706202),(957,11179690730671198224406),(959,3514711),(961,132506990272685),(962,9150670556728431042760),(963,792320314938127972792055226400),(964,3514715),(966,9150670556728431050952),(967,1414180314733232157),(970,316949223900460361085373579296),(971,69517957539321730818572350),(972,3514721),(973,1117025214175707245),(974,13208413754460270772294),(977,3383655),(978,93694038682141518159069203),(979,4543799557155107736773363735101585),(980,11585073225236054728730),(984,13392912720395093475376),(985,1013430327178854600),(987,3481963),(989,14020070494803673833564),(990,4722911482203211546686),(992,3088753),(993,299616552599090951114170499154),(994,8634112159971199967296),(995,15237533085669964701778),(996,111829918476942290041921591),(997,3449203),(998,11142315338119512449038),(1000,15100805213),(1003,4464630030378300071996),(1004,1013431426891849928),(1006,113811198722191),(1008,96718788228421268220936221),(1009,190773858123838),(1011,108202698242195238399959087),(1012,15101296673),(1014,747786514375139103323181146126),(1015,11806970155047148019760),(1017,38689094508322055652769824),(1018,3383667),(1019,4722888959806356832316),(1020,230906032537662),(1021,233105055793214),(1022,316947410474810426097557692478),(1023,38689574245281106435366974),(1025,927827294809759772),(1027,13355951674954057474095),(1031,981863890114289680),(1035,1089950282781990928),(1044,1008923974476701785),(1061,1089956879851757596),(1077,105565599940671),(1078,9150634525731381903510),(1079,9150593984535890436142),(1080,9150422813659485626426),(1081,869298093920878737),(1082,9150639005139001606187),(1108,329429556983299305219412325814804339228698),(1113,940909392186893088302765359164),(1143,1094495120471548102),(1144,1085473624679514269),(1145,16711516313),(1146,9150621011627119288416),(1147,9150621011629736509529),(1148,3468280653921256734749),(1149,9150666047626010296409),(1150,6530931122447393611910),(1151,113813010899089),(1152,16174817343),(1153,3449209),(1154,3088705),(1155,316949224343213728106862215200),(1156,118761685901447),(1157,11806425166163170557969),(1158,119311441690777),(1159,3383599),(1160,13872496542763753201752),(1161,227057741840446),(1162,284754923422195782868470538262),(1163,1715941834893459544),(1164,4722911482202540408894),(1165,4722803383716721393696),(1166,38690090808164963303604262),(1167,36574286196931022469922886),(1168,1080990364070625377),(1169,1080970024246812769),(1170,16107307105),(1171,3099395317540793450536),(1172,3481959),(1173,316947410622438425180156444710),(1174,1697913690944749606),(1175,207266532540478),(1176,36574286196931022201487422),(1177,1855553423341944936),(1178,968389932254576791),(1179,13893189703),(1180,127008023109834),(1181,9150666051479267770566),(1182,1053921485226066017),(1183,16174678125),(1184,113813078196363),(1185,13892804747),(1186,129206509478030),(1187,73148055835457595490033799),(1188,91277699689437103546294314),(1189,1441214007527989280),(1190,235304079048766),(1191,129204092354606),(1192,129207314800838),(1193,1053965465691201632),(1194,98416425255046),(1195,12765583798204147130397),(1196,11142671185715952746510),(1197,34456378341592113233592338),(1198,132505983885488),(1199,113813212414091),(1200,1085489019990057121),(1201,16645005524),(1202,1711434386102509621),(1203,13577348635934796931113),(1204,38690090848699559979974704),(1205,4464621031426389377072),(1206,2629947),(1207,123709823656089),(1208,136904298930380),(1209,1044962122311065775),(1210,106114416181401),(1211,123708548317337),(1212,972895731106341011),(1213,136904298463385),(1214,869297544030847121),(1215,1441187618846277664),(1216,2892097),(1217,15033958529),(1218,3449143),(1219,4280058992004623204384),(1220,299616249481976136593360289821),(1221,14630510679),(1222,136352328163480),(1223,120407060603014),(1224,3383643),(1225,2596388618048186549767876863672352),(1226,3416379),(1227,707150362641645626),(1228,102814874558598),(1229,316947713149000699972029997085),(1230,75264118786712700272099528),(1231,12953419929),(1232,1040432131049119914),(1233,3481903),(1234,11843088944889862602766),(1235,36574249190831991229480992),(1236,232760536037143348928926007322),(1237,3449175),(1238,316949224343168704206558650393),(1239,14020070494802264154141),(1240,38689426680315922522431502),(1241,792729753295634571),(1242,869298093920985248),(1243,1040432131183337622),(1244,3416445),(1245,106114617417881),(1246,213310893555784),(1247,106114953085081),(1248,916150591401302634678472015922),(1249,12215238719),(1250,6936696433977169379421),(1251,222657614946376),(1252,8486470663288824971398),(1253,106114953126063),(1254,29319919509893120379977757),(1255,986407080079573139),(1256,18136064257745605194104854),(1257,3416411),(1258,114852675752343530304405537),(1259,16644571265),(1260,127008023109774),(1261,16644833409),(1262,12550070355),(1263,113812742463627),(1264,932353986194964614),(1265,1013423729370775712),(1266,36573880323514957748928556),(1267,12483674175),(1268,14631485535),(1269,113813212225675),(1270,106113677533263),(1271,1040432130981970062),(1272,1035943925054292115),(1273,8929260079443331440723),(1274,12886327359),(1275,1085464278965002406),(1276,132502896615590),(1277,13208413754460270542886),(1278,128650578813027),(1279,133056611278947),(1280,8634085096041432768608),(1281,66196252509633430609363084),(1282,842269899086766219),(1283,932347939015483531),(1284,972895731307430035),(1285,118211795427475),(1286,132505715417264),(1287,3481969),(1288,123159933321309),(1289,8892371093803075444872),(1290,3383659),(1291,36574249303445074409619530),(1292,127007485706375),(1293,16174678121),(1294,72844274462222632604074046),(1295,36574175471422335386771488),(1296,132506721984673),(1297,38689094508322054780223505),(1298,13873037007705393274996),(1299,132506721845357),(1300,118211392684167),(1301,1634877041265180732),(1302,69521315270132641979064454),(1303,299613227610293090022374932524),(1304,16174129201),(1305,1121528813870129327),(1306,972888033719558280),(1307,103916332482716),(1308,113811198763143),(1309,136355213410394),(1310,1697927436048367676),(1311,4722911482203480064092),(1312,3099395317538511470598),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,1693419988130209817),(1316,16643956851),(1317,3416435),(1318,1085473625619226784),(1319,36574286196933221828517948),(1320,91277847263391892178780174),(1321,505134246415729269340753707144),(1322,132506721984687),(1323,113810661818503),(1324,1666398390298755122),(1325,1053944579265749130),(1326,98967926202513),(1327,94904920018759747295854618),(1328,968387731553378443),(1329,13208332681418425950255),(1330,3121467),(1331,1589841045326987352),(1332,38690090848697360352739390),(1333,13872496541113814605912),(1334,8523413684433464967302),(1335,118211393175753),(1336,103915594293390),(1337,96218677321870),(1338,224306882388040),(1339,3416427),(1340,38689574254271261716135983),(1341,264948790594866604011866636302),(1342,16175136817),(1343,108208048433055081740124230),(1344,14020102018901151023164),(1345,8302003222551797006486),(1346,1013428127551529110),(1347,4464639043075850993704),(1348,15101239507),(1349,118211594215559),(1350,1040455772629491847),(1351,1117025214578606280),(1352,123709622509772),(1353,968389382498336903),(1354,132506856521949),(1355,1670905838619754584),(1356,100615380688935),(1357,15053088161831360036940),(1358,121510196502728),(1359,1121529363693240532),(1360,123709890977992),(1361,13872528070710125060121),(1362,13872528070710057951257),(1363,909832687375204416),(1364,74962256293718159898493070),(1365,9187577558973267247304),(1366,1914089222441615402),(1367,968391031765778567),(1368,911162558709718156508953706535),(1369,8486326530506415587462),(1370,136904298913952),(1371,106115020226720),(1372,842259452384067718),(1373,267427390867306543559053910042),(1374,9150598488137598763160),(1375,128108205777056),(1376,106115154452655),(1377,123709823656081),(1378,544998783139381310),(1379,38689205319407381657403424),(1380,38689094629935189986885658),(1381,118211594018951),(1382,436899197137535038),(1383,1121520016703504534),(1384,1441187619047473181),(1385,130307833176236),(1386,1630365194696540234),(1387,109412682498185),(1388,13355909257),(1389,136905372786864),(1390,129206845071506),(1391,60452784991338113027678348),(1392,1040449725517127830),(1393,1558298803491651610),(1394,8523413693780991525008),(1395,792729753094414482),(1396,1085494518957400233),(1397,56825417187140972093513867),(1398,228707009282110),(1399,38689205319405180889071645),(1400,209465555796030),(1401,4722888959806357078078),(1402,38689205319406831901589536),(1403,113813010653323),(1404,123709554892945),(1405,50180425800181033961131493015947657256),(1406,4722789853673566847002),(1407,4722789855323169898518),(1408,38689094607401247119392793),(1409,118761685926023),(1410,13893189767),(1411,1035948325181448397),(1412,932356183674699911),(1413,15101296729),(1414,8486475169637500305608),(1415,118211594469465),(1416,1035945575932575944),(1417,75264635363109005894017224),(1418,136904298954967),(1419,130307229155533),(1420,8560329705974331457736),(1421,120410415964299),(1422,1121530463808970968),(1423,1058472370632253645),(1424,8671005660219757420744),(1425,16175169641),(1426,127007485730951),(1427,69521536631065378811396296),(1428,15100805209),(1429,15101239456),(1430,1040450275608510671),(1431,136905372827879),(1432,1396151622304153638),(1433,8634116677871190270156),(1434,1053962173465329862),(1435,132506856521932),(1436,1914089222441812010),(1437,13892698187),(1438,38689611147776452572176413),(1439,9187573055923462799573),(1440,869291496716894365),(1441,3911169165215450349574),(1442,123708816728209),(1443,1053937981860438159),(1444,7626800102381381187768048820166744),(1445,73146875099735434166681735),(1446,72846488039968136470446112),(1447,1085473625149415592),(1448,127558852591655),(1449,62480003920856322745138433435848073238),(1450,1121528814071767261),(1451,12618523288958145331287),(1452,968374535333232778),(1453,118209782145162),(1454,1094492920239800467),(1455,1040449725516931207),(1456,4722789854223926640666),(1457,136902151143596),(1458,16711688364),(1459,4722789856972907184160),(1460,14020610933904374202417),(1461,8458081752435895626034420575330386),(1462,8486466158039527440518),(1463,8486466158039729242251),(1464,579425459663930110101102878920),(1465,7708172398800219968447085843800093),(1466,132506923172013),(1467,1121528814138564769),(1468,932341891634380939),(1469,968382784086392978),(1470,56826413423925238221193362),(1471,9664602191),(1472,5030636817228700979763500968902807),(1473,33853944816845430664527916),(1474,33853797224871843798024232),(1475,227057741840443),(1476,36574286084320138648576032),(1477,1085473625619144864),(1478,118761685434451),(1479,1085496718383251629),(1480,1013431426757615773),(1481,329433212441437159193851501924512992329754),(1482,1666456664415027250),(1483,11806353092076257116185),(1484,127008761258150),(1485,8929206035155875692742),(1486,1666456664482406450),(1487,1085473625686147217),(1488,132506990485703),(1489,579414275697974966949033885724),(1490,7564079388915934544008),(1491,118207567044679),(1492,198465338834984),(1493,132504104345705),(1494,1040450275608019079),(1495,968390481809039495),(1496,15200693613227263000608),(1497,63475173277808086433841299),(1498,123709823656093),(1499,1040455773166624934),(1500,1441214007528087593),(1501,103367400792108542938767439),(1502,7708107967586952826349834320986172),(1503,1013430876867133593),(1504,8929264583050610270409),(1505,114856844986737210547839036),(1506,123709823836361),(1507,132506856513737),(1508,118761684885527),(1509,121510733349021),(1510,8560329705972183711912),(1511,8929061901822569136274),(1512,9187564045425740357849),(1513,1121528812594921645),(1514,136903762043084),(1515,1121523315976560841),(1516,8560329705974532849870),(1517,65289410746611903719719060),(1518,9187568552323835470040),(1519,1121529364297220297),(1520,11806492703664705593376),(1521,1121523315976298665),(1522,38689906390261073732845630),(1523,316947713149059253364725530686),(1524,16175136937),(1525,842273746773524627),(1526,1612416766616059942),(1527,15101263965),(1528,1121520016703463627),(1529,118211594469399),(1530,129206509478086),(1531,13892149319),(1532,8929278040516533821549),(1533,1612398074985767010),(1534,1044962122311327951),(1535,1035947225669820618),(1536,127008090284239),(1537,1666395090622799925),(1538,8929206035155875651785),(1539,121510599155912),(1540,576512433712496672),(1541,129206508961931),(1542,1094493471136735379),(1543,132506856521931),(1544,9187564043225576104141),(1545,977399330801049802),(1546,1121528814071611596),(1547,73753441132044479970820278),(1548,1053962174002225353),(1549,132504104575136),(1550,133606837706953),(1551,12618469214426132832278),(1552,4722911475605470642238),(1553,113647919428373142007914612),(1554,108207753172554966517997666),(1555,544759813907237043329574289551),(1556,13355924648406880313355),(1557,1040455772629557383),(1558,1044962121035997319),(1559,1089990971155439762),(1560,1040450275608486035),(1561,1040449725315375251),(1562,9150666051479267909830),(1563,1121528812594897041),(1564,100067437764751),(1565,316949224232488240312916361248),(1566,113812943519879),(1567,12618090910408166268950),(1568,11806208973588639514641),(1569,8966090515553747280019),(1570,8892366571509669748870),(1571,8744333215468614287422),(1572,8892366571509669814442),(1573,121510733406406),(1574,1040453024655990985),(1575,1121528812863561843),(1576,8634058130525741744329),(1577,136905372786797),(1578,207996898847108949220239237138),(1579,123705595469969),(1580,1950092727203184662),(1581,1085495068377907400),(1582,106114953126033),(1583,1117024664621359281),(1584,4464639049123836264488),(1585,104575551798932480008347677),(1586,869298644012302493),(1587,972895730904776839),(1588,1013428126947156118),(1589,9150021959755732615193),(1590,14020102016151365050397),(1591,222656742383688),(1592,34456378341592113233592347),(1593,113813010899083),(1594,1441187619047645216),(1595,1747432393037717551),(1596,235304079048763),(1597,123709555277981),(1598,11806492703664504217632),(1599,29319882544347378251866159),(1600,1058459725644292241),(1601,113812741644303),(1602,69823804979453883109982342),(1603,13208386729564038815782),(1604,792729752825897095),(1605,1085463729074946190),(1606,8486322025257252274310),(1607,8633913992245169733770),(1608,1044962122311000233),(1609,132506923172011),(1610,36574249190831991229472800),(1611,123709756735691),(1612,106114483200145),(1613,14020538893903931990076),(1614,8117409665079062012051),(1615,106115557032093),(1616,1049465169229701254),(1617,932325396946477190),(1618,113809252556943),(1619,1040428282691272873),(1620,106115557187752),(1621,544755278406032920444406988938),(1622,11585037213481465929757),(1623,1040448076048335047),(1624,129207314800782),(1625,93469629595694),(1626,13651113095330943262802),(1627,85771571437601),(1628,96768768688167),(1629,85222285721734),(1630,123708011389021),(1631,1794162),(1632,10469482555),(1633,10469515325),(1634,5050919226832315711663304863244487),(1635,34156102421708652494954522),(1636,1878064824006098994),(1637,337597330791548112486702564031189964275744),(1638,132506654941360),(1639,977399330801049742),(1640,1044962121573064870),(1641,4206317070397085155368),(1642,1049465169229701263),(1643,599232499111764944048062873743),(1644,127008760782983),(1645,1693423836756598888),(1646,128106460790951),(1647,1085496166949920910),(1648,1121528813870399654),(1649,1414162722278776874),(1650,614085967227338116651662868542),(1651,1053963823470960778),(1652,1049465171377447046),(1653,114852675774871425656905788),(1654,1035947225669755014),(1655,96768767647783),(1656,13651113095330943262770),(1657,136905372827849),(1658,136903761969247),(1659,65893541155619141151342624),(1660,15034073201),(1661,106390194929471083826642973),(1662,16107962574),(1663,13825351777),(1664,16107815009),(1665,544999333566332990),(1666,17531121683048928624328710),(1667,70729134154481968390389898),(1668,981870491076845706),(1669,13577348635934797389872),(1670,851283145722814630),(1671,132502963724459),(1672,316949224343182218854402818080),(1673,8523413693231168536710),(1674,1094503917571063974),(1675,11745444009),(1676,127008760193063),(1677,6862977020473640075402),(1678,1080966174814773306),(1679,74962329877993987053985855),(1680,316945295002213565533790887965),(1681,9150287705671201398812),(1682,58491062391922126438627389958469173280),(1683,123709488201888),(1684,73450730012249808406995078),(1685,968374537145409671),(1686,9187519004480523329683),(1687,9187577554024525258919),(1688,981897978128900186),(1689,119857237205085),(1690,7139947984606918928566407420706833),(1691,7707914884910832174155544377737276),(1692,36574286124867380446748704),(1693,56826413423925238221193367),(1694,5608458783282082619481),(1695,842269348727054478),(1696,58337570675922776699854991),(1697,127558852501670),(1698,121510666248348),(1699,1013429776415981724),(1700,1532010),(1701,15704399981),(1702,7969961829223346929810),(1703,96217066512527),(1704,132503232192687),(1705,1062978720112394410),(1706,136905372541104),(1707,15101263905),(1708,38689869402176441069002778),(1709,128655344132265),(1710,1396146124410445865),(1711,111225640025577860217970735),(1712,132503232192657),(1713,65289410570967669760229521),(1714,123709555220625),(1715,945869184734249055),(1716,1121528814205984944),(1717,9664471119),(1718,136905372336297),(1719,132506721837225),(1720,119853948723275),(1721,1693419988130340967),(1722,11585037196439035723823),(1723,4908912642396202648349303235002568),(1724,16108036313),(1725,4169387534761419202592),(1726,9150675058121249792105),(1727,981896331680506002),(1728,75264118786714899765182671),(1729,1794154),(1730,9150639029324163661929),(1731,579425459774628592790361669766),(1732,136349643120727),(1733,891425031574052344718489354278),(1734,8486326529956726489152),(1735,132503836164269),(1736,1117015867252736089),(1737,1711429987989159996),(1738,83571004678233),(1739,100615448084504),(1740,96768768655499),(1741,968374535333167238),(1742,1117015860944183313),(1743,16107815056),(1744,8302021236950171861131),(1745,123708749643929),(1746,16106922063),(1747,132504104632497),(1748,113811198664779),(1749,136902151078056),(1750,1925234),(1751,299614436683722691535803154476),(1752,8634058125027780444298),(1753,123158188392481),(1754,918845935957803149),(1755,123709756276893),(1756,1013431422931935385),(1757,1013431426891849943),(1758,1085496714558021774),(1759,11806461178467313950752),(1760,1058457524674879630),(1761,113945981302062516168556573),(1762,1067481767030907018),(1763,8744810635517526139046),(1764,316944992290999183177639239706),(1765,106115154411688),(1766,8597218683924583628934),(1767,38689906381258822280511550),(1768,1085497818096345271),(1769,69521204589668203077222534),(1770,132506252083360),(1771,8892384588107202551974),(1772,940873119947737700234896572456),(1773,4746653365566915461945481910894726),(1774,113810930253963),(1775,1089988765688963158),(1776,1013429226794713248),(1777,792729752087707787),(1778,16242204843),(1779,9150666051479267508390),(1780,13355924648408021327914),(1781,16644980853),(1782,113262650990705),(1783,933978),(1784,1711431636585504828),(1785,1085496167889240236),(1786,1013430327178813638),(1787,16242204859),(1788,106113677795356),(1789,931005871872727186976910868592),(1790,74962256293718160435437736),(1791,842273747646120104),(1792,1085491220020011184),(1793,1090003059340124272),(1794,1117012564825276509),(1795,1085496168560623820),(1796,136904298823840),(1797,75264118786715449655214287),(1798,13825605745),(1799,130304208887976),(1800,136904298946720),(1801,1121520017105748125),(1802,136904298463389),(1803,1116992770998689846),(1804,91276187042908412123127846),(1805,132505983983792),(1806,36574249231380332740591676),(1807,132506990272657),(1808,27587114687304245233149126810402886580355740090378),(1809,11585046203638290464813),(1810,8892109854235006476430),(1811,5030636817228811678226396602105950),(1812,13651108587333000773682),(1813,8633913992795529773222),(1814,13872496536165609562177),(1815,316947410622438425180424880170),(1816,7261399777570449922909246547361830),(1817,136904298438801),(1818,14020538924690257567804),(1819,123709823328401),(1820,7121289988149154676881),(1821,74961444137008433700782112),(1822,103916399558813),(1823,1116989472665108589),(1824,337600321879096811397787721985908256784422),(1825,96768164479022),(1826,316932297315447069217789190158),(1827,66497856824778177679360139),(1828,927827290380312637),(1829,108202661326189092844003375),(1830,136905372278929),(1831,1121528813869981841),(1832,1121528813870096557),(1833,932341341542989959),(1834,788225053955334286),(1835,842269349196734606),(1836,83568722632727),(1837,824254950418817166),(1838,34155622684767196247613472),(1839,12618469225971206258775),(1840,1080983767000817757),(1841,36574249217868432602021917),(1842,8043708243427744768027),(1843,7896044216647773003834),(1844,38689205319406831163392026),(1845,6383294111765278867592),(1846,7637672708777528352904),(1847,119857237680263),(1848,66498483964537087903039633),(1849,4787193425973100968219013121548428),(1850,38689795615202895211126816),(1851,8634004053787322966044),(1852,136900741759129),(1853,111829881506892948957519927),(1854,720655664367935503),(1855,4462605538907061055616509398958228),(1856,1824007880823758854),(1857,98967926169768),(1858,108203104088588605979025455),(1859,931005871798913197878790750314),(1860,931005871798895159291025457210),(1861,869298093987930257),(1862,4178562659170553455489269033844768),(1863,8855491099955487432747),(1864,83569393803297),(1865,869298094457749649),(1866,85772108308513),(1867,58491062362195244701993486051009331232),(1868,9150422813660022513722),(1869,539789009958194154110284447776),(1870,1116978477548707933),(1871,66800715464475091397607563),(1872,73148055412088440433082430),(1873,129756197945441),(1874,36574249303442874782384190),(1875,83572548182049),(1876,8855139800492855271457),(1877,8966158071747718013111),(1878,436899197540065312),(1879,72846414748459278966317232),(1880,113812742217867),(1881,74962256293718162583183510),(1882,614091710584567811828033904790),(1883,6493974576207536177291),(1884,990912328638873675),(1885,41210976806737216120976186143956189246),(1886,73148867068837579526438974),(1887,58491062451328135865925056876096503840),(1888,599232500034174211926862971030),(1889,74962330121164173783793726),(1891,123157852946525),(1892,1040450275608486038),(1893,72846414689906435691167920),(1894,65891179972381006474231840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2462762c26f10b9 0x219c43280031492 0x216427c881c9d9f 0x216a767c8671d9e) (w 0x266c4134ed196e6 0x3b140db8ece9337 0x98e131885e9d9f 0x1a344298cad10b5)) (q (w 0x1b6434588610d1e 0x3b3c41a80030d5e 0x16ba767cec50362 0x9ae2cc85f904d6) (w 0x29f2767c32d1d9d 0x9ac4894ed38bb6 0x342c3df87a3142a 0xb2c1b2426b8c1e))) (q (q (w 0x2cac2904ed5828a 0x3b666a38ed78b26 0x34c3eb8871110d 0x266c40d47d783aa) (w 0x266e32d84f910e2 0x20e276dc0d30fc5 0x318a76ec8890a9a 0x381444a84831db6)) (q (w 0x1f440ea4edb919e 0x3b6e76d884c9dbf 0x1f5c48c80d31db9 0x3b5a3ebc65b1336) (w 0x97c2c9863f07fe 0x18e17480628c7f 0x164c2748deb1231 0x9bc42e800310ce)))) (q (q (q (w 0x4040ea499b9d9e 0x7526f5c85b10ca 0x3b7646c88d71422 0x192770cb291589) (w 0x14fc5614ee38722 0xe3e64c838e9dcb 0x3b9e71b85591b45 0x3ba61db82b71b95)) (q (w 0x231a4cdc32d1335 0x3bae26a8c3f078e 0x3084469854f11e9 0x364444580d30d16) (w 0x3bb614388d911aa 0x17ec0f1842f0e11 0x78e069860f043e 0x1c262c98c511dad))) (q (q (w 0x34c55e846b110a 0x34c40488910d1a 0x11bc4934c518d16 0x199c33285d30ba2) (w 0x2024551867f08df 0x207c44a889110e2 0x3bbe48987d3110e 0x171c2e8866503c5)) (q (w 0x29dc61089190ba6 0x3bc63fd89a315da 0x2ac44034ef39652 0x1d9c77988e10c1e) (w 0x29dc48987bf043e 0x13e45344ab195da 0x239c41688db1de7 0x183c6854ab19562))))) (q (q (q (q (w 0x2ac446188bb117a 0x334a558c9130f7e 0x183c403896712ca 0x171460f85c099a7) (w 0x1fe44d584f91842 0x2a8c2378c20983f 0x22f4409882d09f2 0xc2c558854f11ce)) (q (w 0x3bbc43189130fa6 0xad4628868b08df 0x3bb41438dcb047e 0x3b3c1db832b0d1e) (w 0x153e137899b0652 0x234a384cabd0e11 0x2d5c1904c5199a6 0x3ba42a74b578cae))) (q (q (w 0x222a2a7cecf0652 0x238a774c8d314f2 0x153a776c89114f2 0x14fc6ec4eef8762) (w 0x3b621f5c3eb0b22 0xcac137888b0d1a 0x2adc19481cd0722 0x153c7678eef0d1e)) (q (w 0x20a47784dd99336 0xc2c23788d911a6 0x20a44b5446f81a6 0x2ac446888d911a6) (w 0x314446c4ab181a6 0x174c1f58ade98a3 0x22f441684f91842 0x244c3f287bf19a6)))) (q (q (q (w 0x31440698aed14ee 0x1f943df8ab10b4e 0x34c5768a771226 0x9bc185846f10ce) (w 0x372c12e823f0c82 0x266c3478dd90652 0x153c1b38eef0656 0x334a12ec8631d9e)) (q (w 0x203440088131de6 0x29dc48987e50f7e 0x31c21f5c0d315da 0x29e410f835712ca) (w 0x1554636446f8c1e 0x174430b872b1003 0x199c3328c21038a 0x2e8c4168aa309f2))) (q (q (w 0x1f4c1f5846f117a 0x2bb44ca89130fca 0xa3c145886701a6 0xd9c320830b052a) (w 0x3b3c1958329156e 0x256a145c99b0a9e 0x199c0668c210406 0x2a8c1ab823f09f2)) (q (w 0x3a3c77681cd105e 0x97414588eb117e 0x244c57687d3132a 0x19041858dd901a6) (w 0xcac1948ab706ce 0x153c7678eef0d1e 0x534663425d9336 0x20a447a8c208517)))))) (q (q (q (q (q (w 0x7142aa872a851f 0x266c345825c87d7 0x11be093899a84bb 0x19643b381cf16ad) (w 0x3ba4672821f0596 0x236445c88d31052 0x185e06987f91356 0x2af431f86270c75)) (q (w 0x974767899b0d16 0xec62a783b10656 0x80c3338c7116c1 0x339410f823f1842) (w 0x7344148ee90c2e 0x16841d888d911a6 0xd9c320826f0616 0x1a2c194868f0a9e))) (q (q (w 0xc8c23780d31336 0x32b442143b18656 0x234c0e688c511e2 0x22f427c882c8a9f) (w 0x153c5e38ed68c2f 0x2bb44ca83b10d1a 0x1a2c767832904de 0x11bc069899b04ba)) (q (w 0x244212ec32b0646 0x23421d8cd0b0f82 0x22e446b88d30aee 0x153e51e891088df) (w 0x222a2bbc0d310a5 0xba400741038206 0x40e06981028c7f 0x2b1c45484671725)))) (q (q (q (w 0xba41b2814508de 0x24c045808f001e 0x644114828100fe 0x2b14370446f9422) (w 0x644185846f0206 0x7344338a111b22 0x380a081c32b037a 0x398469c881708ee)) (q (w 0x1b862cc87c288df 0x2344462865b0906 0x22e446b88d511a6 0x1f0e3ac8ea08f83) (w 0x6b443387c108de 0xc8c1958d910206 0x213c1948191076a 0x1a5468e410384ba))) (q (q (w 0x1f4c5a447c181a6 0x36443e089131d7a 0xcac34a8d1e8f83 0x244c3c88ebe901b) (w 0x6443e081ad101a 0x18623e0c32b1b22 0x1f0446b8ac501a6 0x2d2230cc32b1b22)) (q (w 0x2b1c3e98e9d035a 0x1a5444a80d3170e 0x364430c88d911d6 0x37f40c881030656) (w 0x97442783290b4a 0x15145a488ca8207 0x6444898ac70fa6 0x3a9446846199b22))))) (q (q (q (q (w 0x222a3e0c8d711aa 0x11ba406c88709e2 0x1a4c445446f8d22 0x6b43498d1e9027) (w 0x644069881308de 0x1a4430c446f8656 0x204e56288d68c33 0x18640d686911995)) (q (w 0x36440c8846f1026 0x28ea237c1030656 0x225446c80d30eb2 0xcac6c8869308de) (w 0x19c2237c1030322 0x18144f7827d0172 0x40c23781f11bce 0x40e194825d109e))) (q (q (w 0x11be6108ac51af9 0x186645d84f91055 0x20c2409c65b10c9 0x20a66ef84f90cb6) (w 0x11bc30c85c70cf6 0xc48987d31bf6 0x40e4338103036e 0x24c2416c3791a6d)) (q (w 0x20c2454c85f1026 0x22ca4b2c81b135e 0x259427c883f06f2 0x244c3f2858b0a7e) (w 0x213a4b2c4e901a6 0x9f24cdc5a51bfa 0x7c46fe8605076a 0x974081899b109e)))) (q (q (q (w 0x196c2a741038652 0x2244446860f10e2 0x153e44788871126 0x222a081c3b30205) (w 0x230a4cdc0d31a3e 0x28744334a3b9c82 0x364442782b11202 0x28f612e81030656)) (q (w 0x18ea558cd0f0399 0x1d0c31e41298252 0x15404d842908ae 0xc6434a862106ca) (w 0xa04349863b03de 0xc8c0e6822904fa 0x2af615881b90652 0x28346fa4adf8766))) (q (q (w 0x283631e878d0e86 0x21c427c83791035 0x20fc1bc88869037 0x20a4351481b9036) (w 0x287448987e51036 0x187434b8a0d1476 0x18ec0f8860d0c42 0xc8c0e689f7039e)) (q (w 0xac40db81b10652 0x974480884f15be 0x18f2081c103147a 0x192414c45719d2) (w 0x27de55b83b7070e 0x974081884f1582 0x28ee65b885c941b 0x23644738e9d1501))))))) (q (q (q (q (q (q (w 0x244c76187e508de 0x1f0474a8cca947b 0x23b23e0c99b1b22 0x28f434887c11db6) (w 0x36444cd83671d76 0xe5419582511342 0xe565608ab7076e 0x2b0455b8ee3076d)) (q (w 0x213c50683950f83 0x22ca1cac10304ba 0x163c29f896510e2 0x213a438caf109d2) (w 0x302a4b2c25d1582 0x1a443eb499b812a 0x34c44388930a9e 0x11be2378ec28a9f))) (q (q (w 0x153e1b3854f10e2 0x1f943488c9b11cd 0x22540698edb1226 0x153c47688c311d6) (w 0x28341ca80650722 0xcac1db8367156e 0x9f21cac10312ca 0xe546fe81f11bca)) (q (w 0x97442789650652 0x153e55b81cc872b 0x1f5e194884f0562 0x97408183951836) (w 0x1a8c30788628207 0x19fc6e18838872b 0x223468e85c7035a 0x22540c888911116)))) (q (q (q (w 0x24840d6884490e3 0x171c147888795de 0x24866c88c210322 0x199411f8a2f158d) (w 0x23740e688d50cce 0x64461089191242 0x6b440c49219b22 0x23ac56384771d3a)) (q (w 0x21c4069892111b2 0x38d2438c1911b22 0x29a430b84e91036 0x217c43188670c2f) (w 0x6c42bb89130fca 0xc8c195832910e2 0x15de081868f0d16 0x20e64458aef1071))) (q (q (w 0x23543ac868d1195 0x64444388d090e3 0x219c60f881c910f 0xc8407f800310b2) (w 0xcac1948dfd0ca6 0x974427857703e2 0xd9c64d45778206 0xa1c3ea83b71372)) (q (w 0x24862e3896b0cfe 0x271c0e6823f0389 0x199c2e985d1158e 0xca4672867f051e) (w 0x364448987d30646 0x1d6434688ce92cb 0xc081896511b2 0xc08188711b22))))) (q (q (q (q (w 0xa3c46c48719b22 0x25965a081cc851f 0xc8c1948a691b1a 0xe3a4d0cd910746) (w 0x20641c7ce930652 0xa3c74a89a108ee 0xc2bb825d109e 0x32642a7428f90e2)) (q (w 0x3aa440a82af0652 0xa3c41788d50342 0x15dc12e884f10e2 0x31b411f83ea8343) (w 0x22344228c61039a 0x174c2e886670cca 0xca433f867d14d2 0x244c3f287d30646))) (q (q (w 0xa3e00181030d1e 0x213430787d118d9 0x18621f5c89511ce 0x1a2c1f5828f0c2e) (w 0xc48987e50aee 0x1f040d081030d1e 0x6862bb825d109e 0x8fc4f286111001)) (q (w 0x73433f86670cca 0x212419183291546 0xc48987e50fa6 0x1a2c471889111ba) (w 0x20bc27c81030d1e 0x6860d088bf11d6 0x682147c3911369 0x15dc12e884f0f82)))) (q (q (q (w 0xedc6cc8d068343 0x6821f5cac103e2 0x1a2c2bb83eb0656 0x40c12e868f109e) (w 0x153e6c781288343 0x287440d81550d4d 0x240448987e510ce 0xac431d860d0562)) (q (w 0x15de1048e2a82ab 0x287230bc63d0252 0x38ec46c46199b22 0x6c44808d910c32) (w 0x185c0aa88f10322 0x1a3c427868d0562 0x40c0d0868b04ba 0x22543ca888a82ab))) (q (q (w 0xac40f88dd68c33 0x9740aa868f109e 0xcac08181a10d16 0x234c47a826a8207) (w 0x235c46a88d111b2 0x2194135886082ab 0x219c431885f0b8e 0x11ba0d0c287109e)) (q (w 0x33ac469425d9652 0x24ba135c8d711aa 0x196c47a867b0006 0x217a3cac8d711aa) (w 0x2fe433d47c18b8e 0x1f4c3df87c10c62 0x205c37648019226 0x218c40082951022)))))) (q (q (q (q (q (w 0x6e400189130fa6 0x27dc433826f0f2a 0x1ef20d0c84f0342 0x235446c865b11ea) (w 0x1a4c0d0479591ae 0x25c00741a18d1e 0x38457347bd940e 0xc7418c84e306ca)) (q (w 0x13a408189cb04fa 0x734114838708de 0x68400183230652 0x221a0d0c68f10ce) (w 0x20b4422480191ee 0x9740aa4811911a 0x272c427826f13ce 0xed414383230342))) (q (q (w 0x5545608e2682ab 0x31bc2fd41558342 0x259c281821f038a 0x2fe441888e51126) (w 0x19ec256865b0cce 0x6c42c9425d8b8e 0xb446d782dc895b 0x224433d859909fa)) (q (w 0x380c471882f1382 0x12b4408825d11d2 0x292c27481cd047e 0x1efc3e987e514ee) (w 0x244c576846f0f2a 0x684427826f13ce 0x976194832b0646 0x342c0ff804b0e05)))) (q (q (q (w 0x283c2d785f70bf2 0x1f6c17a87a3142a 0x8fc74480e70fa6 0x171c3078599149e) (w 0x223c44681cd0cb6 0x39e06988931122 0x6c471a83791095 0x224c28087950b26)) (q (w 0x1f9432d883111ca 0x1f4c33d846f09d2 0x39c19585c71226 0xc8c194825d04ca) (w 0x12b440847038342 0x13a448987e511ee 0x18442aa8af28f2b 0xb4425689e51092))) (q (q (w 0x224447d867b09fa 0x380c471882f1382 0x8fc3ca870311d2 0x1f4c52584e9039a) (w 0x39c4898aed08de 0xc8c0d0825d04ca 0x249a073c3290656 0x1a8c21884af0cc6)) (q (w 0x367212ec37918da 0xedc256c8190362 0x97442683911932 0x166430785cb0b92) (w 0x1edc5c387e5047e 0x32e42d7425d8ee6 0x1edc2fc821504ba 0x1dcc30785991252))))) (q (q (q (q (w 0x22544738e27039a 0x39c47688eb11c2 0x684191832902aa 0x153434688c681cf) (w 0x164c4a9415598da 0x1efc5348d0b09d2 0x7040f1425d9226 0x3bc4669850309fa)) (q (w 0x97444688db1056 0x1c743df87e514ee 0x9bc357891315da 0xc2c4e5884f13ce) (w 0xc8c07386410342 0x78e1da82870656 0x210a12ec1a110a5 0x34f442e44fd9a46))) (q (q (w 0x31b427e4555835a 0x330227ec5551422 0x183c27e8e350362 0x319450844fd89d2) (w 0xedc2c983671b26 0x1f94274868d09fa 0x974069891314d2 0xca4195832301ce)) (q (w 0x200227ec86103c6 0x55442289650362 0x34c30789130fca 0x68427e888d11b6) (w 0xca4195832301ce 0x38120aac86303c6 0x78e4268c6d0d1a 0xca40e68c990959)))) (q (q (q (w 0x16a43b344ad8646 0x18c44278875100e 0x12b41db82870546 0xc8c19481cd0722) (w 0x283c3db87e503c6 0x225406987731226 0x238447588e70c1e 0x39e0d080e702aa)) (q (w 0x232a0aac4271aa5 0x21240ea854d0d22 0x1f0433d41e386f2 0x34c48987d31026) (w 0x34c0f1425d84ba 0x97447488911092 0x39c34581a101ce 0x6c447d891883c7))) (q (q (w 0x2352195c32b01a6 0x213c137846f1652 0xca40e6832b051e 0x380c44880d30646) (w 0x1a2c0d081e304ba 0x373a073c86701ce 0x234c46b865b1d8e 0x2e020d0c26f0d26)) (q (w 0x2ff45db8eb30412 0x6840dc8e0c83c7 0x1a4c2d281e30006 0x218c427810301ce) (w 0x6841948dfc8343 0x68607386930b4a 0x222c1bc8af104d5 0xde476e42099086)))))))) (q (q (q (q (q (q (q (w 0x20d212ec8431116 0x1a4412e426b9da2 0x78c70642098412 0x9ac429425d8b4a) (w 0x1b643f289d310ca 0x9ae357891315da 0x8240dc825d0d22 0x40c427826f13ce)) (q (w 0x9aa104c1a101ce 0x37f42d286910006 0x39c0d083290412 0x153414541a190c6) (w 0x214c430883510b6 0x8247558e0c8413 0x9bc345885d0372 0x39c0d0868f109e))) (q (q (w 0xc8212ec8630206 0x37f46cc865316b6 0x9740f88329076a 0x68607381030342) (w 0x1a4c2d281e31b3d 0x73212ec10301ce 0xc8c0d0825d12fa 0xde43fb425d8652)) (q (w 0x219441a860f1492 0x279c431885310c2 0xde46f5426b84ba 0x9ac3488853106a) (w 0x218a12ec25d13ce 0x213c345868d0412 0x170418e8eb484d7 0x9aa145c3dd1d56)))) (q (q (q (w 0x28da12ec25d0d1e 0xedc13e835d04a2 0x68412e81f11582 0x6c442e41a181ce) (w 0x213c13781a104bb 0x2174770886484d7 0x9ac427826f0006 0x17bc1dd8b328657)) (q (w 0x367c3458eab0516 0xe3c08180e70652 0x6860d0826b0656 0x16943028ac104f9) (w 0x39c0f883291bfa 0x36645ad426b8342 0x1a3c19083eb076a 0x37f4135859f0ca6))) (q (q (w 0x40c0d081f10652 0x18ea073c86701ce 0x13a45c641a1988e 0xa2e762884e84d7) (w 0x3ae2195c6f50641 0x28921c7c14508f6 0x219448987d30cb6 0xfae0738901076a)) (q (w 0x20d443283791dbd 0x23c46e5442790a6 0x13f62a689ae895b 0x109a1f5c3eb10cd) (w 0xfac1458901149a 0xfac19484ad01ce 0x1564703428b81ce 0x219a1f5c6910aae))))) (q (q (q (q (w 0x1be45b0428b8516 0x218442d8379043e 0x1a2c3468853106a 0xa2e145868f109e) (w 0x976427826f04ba 0x97419484ad0515 0x24e442b425d81ce 0x15344d48407081a)) (q (w 0x216c10f83790df2 0x213c429883510c2 0x219452481a084df 0x240434a82b11422) (w 0xd920d0c0e704ba 0xc643de809b02b6 0x9f4140806303de 0x18ec0d08e0f035a))) (q (q (w 0xecc1948abd0646 0x18e073825d0562 0x39c0318b8b0fad 0x18f2031c25d04ca) (w 0x18ec6e3831d0256 0x372a0d0c2b10257 0xac419481a116ea 0x18c08180e704ba)) (q (w 0x1a2c347812a80c7 0x974158810300c6 0xc8c558406381ce 0x18c0f8827d0652) (w 0x18e073825d0562 0x204073c95910c1 0x20d40c988048207 0x13c446a412b903a)))) (q (q (q (w 0x22520c9c8eb117e 0x197c4f2425d901a 0x193c54c85b28517 0x138c272847b0786) (w 0xece37c885a8647 0xa02213c5990645 0x3662256c45d00be 0x171c66d455583ca)) (q (w 0x23ec3e988310bdf 0x11bc489850111ee 0x181603880c488df 0x215237ac119139d) (w 0x68c40f47039d22 0x1a3444441a39106 0x22342e386190a8a 0x18662bd80d31122))) (q (q (w 0x117a3cac36f172d 0x1e5441747bd9bb6 0x11ba3cac8a31122 0x464559446f8af6) (w 0xc23747c185d2 0x18623ebc68f08df 0x18c0698e990346 0x151453488c68c33)) (q (w 0x2b1c3a287950d1a 0x186403187031226 0xf3a3cac7d708de 0x1d742c087691b7e) (w 0x1d143f2846d177a 0x23ec410836f1226 0x140427d84ff1d32 0x1f5c23786190f2a)))))) (q (q (q (q (q (w 0x22a2237c57b00c6 0x229230cc8630006 0x342a2f7c89f0bde 0x2fe423688df0112) (w 0x22627f84fb0cb6 0x1eea3cacd7d1a05 0xeb474383cf14ea 0x13fc6df80890f2a)) (q (w 0x1f943e987bf0e8a 0x45c21340899226 0x1a4c04485ee884f 0x161448987d300c6) (w 0x238c23d8be68113 0x64c349811709c6 0x22446e8e0311d2 0x15ec001861909d2))) (q (q (w 0x224a044c68f08de 0x196c0c9c3a906de 0x1a942a889268f2b 0x1da45dc836f052e) (w 0x13ec6df87951d12 0x1f943e9874509fe 0x38c5e747d79226 0x196c4ea47db8642)) (q (w 0x223446f87d706de 0x1f9438c85ef13f6 0xf0c48987f90fa6 0x138c3ed81cf09ca) (w 0x13c442c811709d2 0x1864237800300c6 0x15b446545ef8112 0xdbc49588e30d22)))) (q (q (q (w 0x23744488e0311d2 0x1f6c0e785ef1146 0x45c27184e50786 0x186427484f110b2) (w 0x22423780630006 0x18660468c0a8bdf 0x3ada3cbc0030f2d 0x1e5c43147d78116)) (q (w 0x7740a786c28f2f 0x11b44fd852d137a 0x15144a689290f12 0x3c44d87730082) (w 0x39d23b9c89f1106 0x13ec42787730b0a 0xf0c23d8c0d09fe 0x45c271849509ca))) (q (q (w 0x13a427888590006 0x11bc04485ef0f2e 0x31cc44b477380c6 0x151456687ff080e) (w 0xeb23fbc89b1142 0x36fc236875d079e 0x13ec48987450b0a 0x1954190446d89fe)) (q (w 0x3c23687f69003 0x11ec60687730d16 0xc08b84e3092a 0x1e5c27484f110b2) (w 0x11b6031846f0bde 0x19dc35385f30b59 0x1fe42b687e50e32 0x1a2c4718acd1226))))) (q (q (q (q (w 0x2244465836f0a8a 0xc23688a311ba 0x139423d84950786 0x13c442c811709c6) (w 0x2242f7879709d2 0x273a044c06308de 0x140442c8821022e 0x14da236c4e909e2)) (q (w 0x67441a446f89d2 0x644575819d90aa 0xbc617882ff0602 0x279229bcab90339) (w 0x2e5c63e8c2106d6 0x2f22f7c9130e8a 0x22443345f38072 0x1dce04a86c48113))) (q (q (w 0x1e24563826b0a59 0x4f41a6426b929a 0xc8407281e5060a 0x4641758499181a) (w 0xd3627486da827b 0x288a25cc4b90cad 0x13c476646db8736 0x374a3cbc00310b2)) (q (w 0x1fde25083bd0962 0x13a428080ad0645 0x1fe456387190f96 0x1a4c432800313fe) (w 0x1e5c393832390be 0x10dc62a47978d1e 0x2dac579864b090e 0x2bb44598ddf06f6)))) (q (q (q (w 0x244c3f287f90f96 0x22c017480d9182 0x228421388209027 0x398a213c89f114a) (w 0x203240ac8411422 0x22ec45e880d8b32 0x2b1c27884fb09fe 0x3a40bc57b1422)) (q (w 0x1514406481b8f82 0x203645d88c1117a 0x92a40fc4831c51 0x203444c424b8a8a) (w 0x1d6427884fb09fe 0x229449588a0901b 0x2eec42b482b913e 0x21642788758905b))) (q (q (w 0x1dbc42a48438006 0x244c3a287f91206 0x7e2422c08900c6 0x2114424c501015a) (w 0x1e5c001800d1086 0x1fde3fb89c8908b 0x212600688490eb1 0x24ac41683c313bd)) (q (w 0xa12425c86110ca 0x20b40e7809502f6 0x25343bf88651096 0x20b642c84f110be) (w 0x215442985ef1039 0x150c2a0811710be 0xeb441545ef958e 0x117c14083c3050e))))))) (q (q (q (q (q (q (w 0x2f3c04a817b039e 0x20b400685ef0fee 0x12b22f7c9130e8a 0x244c3a283ad050e) (w 0x2b421387f7012a 0x1f2c2f784e90a02 0x20b400687f90e32 0x211403187970006)) (q (w 0x21642788af4895b 0x20c41b78e1c8bdf 0x1d6474c85011042 0x17bc4cd87f7022e) (w 0x18c0018845095a 0x1d62256c00d0f2e 0x216427885ef90d6 0x1e5c2f7482d80c6))) (q (q (w 0x1ffc430484580c6 0x1954559484b90ae 0x20b428080ad08de 0x20b64228797095a) (w 0x1ffc2038c731109 0x45c271847b159a 0x1d6437184e904ba 0x15ec44785450006)) (q (w 0x1b8e2788eac84bb 0x11ec5668da91095 0x140406980ad08de 0x1b8c42c8ead0a8a) (w 0x1a2c3cb882d04ba 0xab42aa425d895a 0x15560918864895b 0x2b42728ec108dd)))) (q (q (q (w 0x13a4278850110b2 0x3032371c797108a 0xbac4f8882d8972 0x21142788859001e) (w 0x211637185a104ba 0x1b8e422868b0dc5 0x224c32d85451a71 0x21c63ac884581a6)) (q (w 0x115c1dd843d151d 0x1e5c4384875966a 0x7341538b8e90e3 0xc4958325111e) (w 0xf0c44688931d32 0x34c5f0882a910f 0x1f94125482b8e8a 0x13ec2d886771226))) (q (q (w 0x34c3fc871909fe 0x92c5f0889e8497 0x244c3a2882b0be2 0xf0c314806301a6) (w 0x22408c84e909ca 0x73c0f28743110e 0x13a423784e50fb6 0x210c007811910e2)) (q (w 0x224371825d0f2e 0x19de00187588497 0x92c421813d001d 0x4f6031825d0dc6) (w 0x92e15681e504f9 0x31fa09ec13d10b5 0x1da46df81d509fe 0x244c3a2836f158a))))) (q (q (q (q (w 0x226c427825d81a6 0x1b8e466888900c6 0x1d0e1b780d316cd 0x1e5e44487599136) (w 0x1d6644480630eb1 0x22842cc870117c9 0x2f0c33c482b913e 0x21c634a813c9087)) (q (w 0x22344bf8dbf18fd 0x224c65a888e910f 0x1e54352836f111a 0x166412e888e9153) (w 0x1d0c449425d8c92 0x224c12e88869127 0x1d1427f87951152 0x1fe43e589130fca))) (q (q (w 0x1714607853c84bb 0x14fc5f2867908f6 0x244c56385990fa6 0x34c44f86911142) (w 0x20aa27fc65b1106 0x45c237847b0d22 0x13c428088591042 0x13fe452865b09fe)) (q (w 0x244c3a28ac50325 0x4f4438800309fe 0x3a620c9c0630112 0x11ec1b7846f022e) (w 0x13c442c88a90d4a 0x1d14348857f0f2a 0x1fe43e589130fca 0x21c427f81930006)))) (q (q (q (w 0x64e0318089027a 0x64a27fc9f103f1 0x138a09ec13d0d1a 0x13c428088591b2e) (w 0x34cc563819389d2 0x15fe031815b13ea 0x3c0ab89f51d35 0x23041cd88168d4b)) (q (w 0x21bc4cc8899116e 0xc2c40d86a509e2 0xd3c09e857b00c6 0x34cc19184a28d4b) (w 0x1a94006815b0afe 0x2b427f457f827a 0x13c4280819310b2 0x18c2bf886b0f86))) (q (q (w 0x11740018e8c8327 0x15402d815b1026 0x2240c9813d00ba 0x23344cb881489ff) (w 0x15ec001880d1136 0x34cc48d457f869e 0x4f427f800f02ae 0x20fc00188f889ff)) (q (w 0xa1c19184f11132 0x16c0ad8ae71a66 0x64c09e8063001a 0x32ec271419389fe) (w 0x18c18581930afe 0x64e27f84e9027a 0x3c0ad8d330645 0x4f40c980e10946)))))) (q (q (q (q (q (w 0x34c42288888327 0x128e05687f68647 0x3a0c9c1930d2d 0x20ea27fc16102c6) (w 0x2bbc423457f8aa6 0x15fc1b78b61043e 0x1a962bd8839158e 0x213c40989431d19)) (q (w 0x16c0ae80030d4a 0x2f842bf46a5828a 0x244c41c8ac70e8a 0xc00781590af6) (w 0x20ea2bfc4ff0d4a 0x97444188a11b92 0x1a9614383ac84bb 0x974427842715ce))) (q (q (w 0x1c643e5846f08f6 0x244c3fc8d970e8a 0x216428084e9028a 0x18c001805b09e2) (w 0x13c442c86f502ba 0x216437a800f09d2 0x13fc2bf84e909e2 0x4f404480630326)) (q (w 0x3b3212ec6930327 0x1b8a191c25d0646 0x13c442c80031092 0x128a12ec25d0646) (w 0x140442c825d1336 0x64c006832309e2 0x11bc070800e84bb 0x4f412e83231976)))) (q (q (q (w 0x1a3c0c9c1930d22 0x13c40018af484bb 0x974031879710b2 0x9742f787588647) (w 0x1514135442780c6 0x4f40a280ad04d7 0x1d64031886b0646 0x109e213850104ba)) (q (w 0x1e4440789431a69 0x2222251c913158e 0x2b4135889b0ed2 0xc251850100c6) (w 0x16c4098281050e 0x4f40a2800f00aa 0x97404484270646 0x37c070882c84bb))) (q (q (w 0x64c09e832304ba 0x1a2c0c9868d0b42 0x88442b413d8326 0x216c42f89ff10c2) (w 0x21842ba88568327 0x64e0c988588443 0x2f4030803916dd 0x1a40c9817b011a)) (q (w 0x15ec3818db3033a 0x3c4fa884f0322 0x215a0c9c063027a 0x216c42f88650ffa) (w 0x9ae5248be484bb 0x21d41f483f917b5 0x43c07784f104ba 0x1c0c0ce89f510b2))))) (q (q (q (q (w 0x64404480630326 0xdbc2b64193827a 0x219442a88531492 0x64c349825d90b6) (w 0x36ca0c9c06313ea 0x304192857b1ac2 0x3c3fb8069011a 0x6742bd8db30322)) (q (w 0x972191c703022e 0x27d40c983230f82 0x64e09e808900c6 0xc8e0ce815b0a6d) (w 0x18c0c989f504ba 0x27946104193827a 0xa2470c44278c26 0x119400e8b8303ba))) (q (q (w 0x218430c8857078e 0x199c3328437084e 0x1c9c1b7856d0d4e 0x1fe44d589130fca) (w 0x13c402086af0e3a 0x216442a885310b6 0x15ec6d986290616 0x18c42f8703024a)) (q (w 0x11ec57b89c8884f 0x1514571852d080e 0x29e43098e208947 0x199c14c836f043e) (w 0x128c2b686a7029e 0x1f94320872706de 0x274c357871d1226 0x214c42d804115da)))) (q (q (q (w 0x109c08b885509ff 0x1c0c044830b001e 0x4f442f857b1b66 0x544298453780c6) (w 0x1b9422b8007080e 0x216c429810b10ae 0x13441e183cd078e 0x126442c84f1099e)) (q (w 0x43c07780e508f6 0x274c29b80c705d6 0x1a3c3fc8aed1356 0x1c0c0ce885f024a) (w 0x18c18589f5109e 0x226a003c193027a 0x13fc08b80630946 0xc2c0078427022e))) (q (q (w 0x36cc38181450112 0x217c57689d30af6 0x42e031813d0646 0x42c06f80d91565) (w 0x64c00389f5109e 0x45c559400780c6 0xf1c3b188568217 0x190c33e41938786)) (q (w 0x133c00e81dd0b66 0x7602084f10326 0x1c6400e810b10b1 0x2e1c3fc87d31356) (w 0x1a54178886510a6 0x15ec6d9830b001e 0x213c42f8703024a 0x18c09e800713ea))))))))) (q (q (q (q (q (q (q (q (w 0x22942368ac4803b 0x1c00e89f50083 0x11fc6c1410b80c6 0x2e1c3e98a490cf2) (w 0x4962788853109e 0x14fc4e484170a79 0x75424b86f5121a 0x214c092836f10b2)) (q (w 0x43c34a810b10ca 0x27d442f8703003a 0x1a34031813d000e 0x1c0ce898f000e) (w 0x37a2003c13d00c6 0x6443eb401d8b32 0x18c6d982b3033a 0x27fc135410b8af6))) (q (q (w 0x39423d870110ca 0x43c42f869305d2 0x674381800f01de 0x494001825c824b) (w 0x22409e80070216 0x17b431c419380c6 0x97c0c385650776 0xc943d3839300e2)) (q (w 0x394190849303ca 0x3bc0c9868f05d6 0xacc085800f021e 0x18c3818db3033a) (w 0x1c09e81910af6 0x378c007410b8112 0x2b8c21789e48327 0x30844e986670cca)))) (q (q (q (w 0x73411f8aed1232 0xc840f2832510b6 0x37c06c80e108de 0x217c15980030326) (w 0x42c0a287031b66 0x1c09e857b00c6 0xacc3eb410b8112 0x64c34781248327)) (q (w 0x18c2bd8db3033a 0x22409e8191000e 0x1060318040824b 0xacc524836f1085) (w 0x21945c387e50fa6 0x3c001804110a6 0x36cc0ce81910326 0x49404480070af6))) (q (q (w 0x106031813d0216 0x10427486f505f5 0x36cc0ce8193001e 0x42c04481910af6) (w 0x106031813d000e 0x10424d82eb01c9 0x64c007810f01de 0x1c0c00381910112)) (q (w 0x42c0ce857b1b66 0x6744c78063027a 0x1e031813d0216 0x8c647404190ce) (w 0x1a3434a8691179e 0x1692085c00b0012 0x7bc085412592a2 0x4f620b89708217))))) (q (q (q (q (w 0x1aa4403860f0f61 0x25c464b8b048327 0x30ac0268169160e 0x5a434686910b4a) (w 0x122c1ed87b283bb 0x46c28684e309ca 0x27a40eec04d03ba 0x9ae388885a84bb)) (q (w 0x46c28684e507be 0x77602681dd04ba 0x26540e982d906b1 0x103c38b837506e2) (w 0x166453d87cd0e76 0xb220e9c6d1043e 0x30f43c2425d8416 0x171c0c942d9960a))) (q (q (w 0x166416c88630526 0x774433816910be 0x1694615886110ca 0x2154429868d0d22) (w 0xaa2178c84f02d2 0x1a44430883506f2 0x64a154c86510a6 0xaa42ad8ac30162)) (q (w 0x217c43285c70b32 0x774433885310c6 0xb64026869110c2 0xbc4348884f03ba) (w 0x1694615868d02d2 0x64e0b486910d1a 0x94011868d179d 0x64e085800b0326)))) (q (q (q (w 0x3b626184c701d9 0x11620c9c6950325 0x132154c41719ae 0x1a3400582a91522) (w 0x64c08d83df09ca 0x7bc04b8c8e8553 0xaa600482a905b3 0x2c0c272848b175d)) (q (w 0x218a178c04d1522 0x13427487e9143e 0x21545618d9e86eb 0x1342c5804d06ea) (w 0x213c42f81dd10ce 0xaa417885591696 0x64c08d800b009a 0x2c44b442a98d1a))) (q (q (w 0x1aa44318861109e 0x21845248cf086eb 0x1a5415443cd90ca 0x199410b89e48553) (w 0x9b433e867f10a6 0x1d143a4890f1206 0xbcc1da8855075a 0x2a3c1438621039a)) (q (w 0x73c0f5886d0c7a 0x2c35686a9179e 0x10b41dd885f10ce 0x1a342c8819109d2) (w 0xbc42ac858b03ba 0x213c0c9804d0236 0xdfc4d341dd8552 0x7720f5c865106a)))))) (q (q (q (q (q (w 0x170a085c10b0d2a 0xf8c24a81dd8b4a 0x64c08581f516be 0x64e4f4810b8d22) (w 0x64c08d88011525 0x85c0128cce842f 0x46c1ef84e51526 0x2c54984a10326)) (q (w 0x46c085826b155e 0x1284549410b8326 0x251a0c9c00b155e 0x35e42e042178016) (w 0xbc626e84568553 0x213c02681b10411 0x137c4a08934884f 0x11b663d81ba885b))) (q (q (w 0x11be26e895f1521 0x25404684270375 0x824427447f84d6 0x12ec32b831f050a) (w 0x31ec23f87550ad6 0x13842c5859307a6 0x45c026817b08de 0x3c216868b0d1e)) (q (w 0x826135810b0232 0x10b64e589b30399 0x218c34585a10411 0x258a104c68d13d2) (w 0x303432b850d0a0a 0x11be02682eb0932 0x19541e089eb1565 0x2341ba447f891a)))) (q (q (q (w 0x106c433845d012a 0x138c54184e90a1a 0x1684237800f08fe 0x2a14085885f0d16) (w 0x1a344f4804d0412 0x218a104c68d04d6 0x217c4328375942e 0x11fe30786d488df)) (q (w 0x247c3e984cb0f8d 0x27fc52480ed1222 0x218443385c710ca 0xf0c23d8b0e81db) (w 0x240c3ce8cb50cf2 0x1f943f587a30fea 0x12562e385990d52 0x122c58644a38f76))) (q (q (w 0x196c370448b8446 0x134274850d10ce 0x128e32d84a28987 0x171c263c6a9147d) (w 0x137e2858c048997 0x13fe28686611625 0x217c43180ed10b1 0x2472076c6910412)) (q (w 0x3c06f8321039e 0xf0c26c853d00aa 0x105c22e82f108ae 0x42c02686a91522) (w 0x2fdc48f453789d2 0x219c2e385368aff 0x14de026850b0fb2 0xc840e7892d0cf9))))) (q (q (q (q (w 0x309c02a800f01be 0x115c17883c309b2 0x1aa4548841708ba 0x1f64274810b009a) (w 0x238c70188e90b32 0x142c348853711d6 0x245c4084537809a 0x309c02a800f02b2)) (q (w 0x117422b82f109b2 0x1343548a91082e 0x13a434886950216 0x1f6410488df0cb6) (w 0x134285853711c2 0xf0229bc0ed0412 0x155c29984e107a6 0x162c02685ef8ab2))) (q (q (w 0x14de0768537009a 0x22144c783791079 0x11ec22784070a7a 0x13a4261891f142e) (w 0x1a8c2c5865b0b32 0x128c30784950a7e 0x218443288670cb6 0x3b429b885f10c6)) (q (w 0x824085804d0d52 0x132076c6910d2a 0x13458a80ed1c16 0x373454f444f81da) (w 0x138224ac04d12e2 0x14d424a850d198a 0x113c2ac85570a66 0x3b4104810b009a)))) (q (q (q (w 0x125629986d2889f 0x122c1de8a9f0b16 0x3b4227816919ea 0x139a076c209009a) (w 0x27a4085895f1b36 0x2fd4430444f84d6 0x27a423d84d9196a 0xdbc404448b84d6)) (q (w 0xca442a89a71216 0x1ab404c861f039a 0x213a261c00d0216 0x6e447f8855143e) (w 0xbf45e7845d0986 0x218419086930832 0x247c4fd8599039e 0x122c22783c309ba))) (q (q (w 0x1f4c3a787a30fea 0x64432d86790fbe 0x1aa42748a910b22 0x9ac4f485a3009a) (w 0x162c42f85c710ca 0x3b44318209009a 0x122e09584c2889f 0x122c47f81490189)) (q (w 0x73c1908ad905fa 0x1e8c02b800f13f6 0x1f4c1e18d530e9e 0x110c22e82f10fbe) (w 0x19e44f185630882 0x143c2c48a91180e 0x42c02686a909d2 0x354a0a4c65b0b8e))))))) (q (q (q (q (q (q (w 0x27c458b87db04f6 0x2b7422e83c10232 0x1a4c0268a9d0966 0x354c30684ca8887) (w 0x464007817b084a 0x52432d844309c6 0x14fc25188610d26 0x13426f810b089e)) (q (w 0x217c135886310ca 0x8242d180ed13d2 0x52427f88668293 0x3b44f4826b09be) (w 0x15f2076c209009a 0x2c1c4b88bff0842 0x37d40a4c9e9009a 0x2c1c3488b3719d2))) (q (q (w 0x3b4026810b13d2 0x2a3c220878c8413 0x18ea227c87507a6 0x9e430b448b91fa) (w 0x3c06f8ab30642 0x13643108c2700aa 0x115c22e82f1151e 0x142c3c687850ab2)) (q (w 0x3b4026810b0a1a 0x130e34886950412 0x155c29a8a6f0781 0x134261858b0ab2) (w 0xb8c03244c38412 0x1a5c1948dfe80cb 0x4a2032cab300ca 0x188403282b10652)))) (q (q (q (w 0x2a3c21e82f10c36 0x134548850d0a16 0x82408584c301da 0x2340c681ba80cb) (w 0x3c1c980fd1286 0x42c34782eb05c6 0x33c207ec04d0b22 0x3f4432865b152e)) (q (w 0x4a207ec6a90596 0x2acc19081e504f2 0x1174178806501fa 0x110421e844510c2) (w 0x219c547861b0c42 0x143c282850b1522 0x3b402684e90a1a 0x196085885f0412))) (q (q (w 0x2340e682b900d5 0x2b6419381bb001e 0x138c1968119022e 0x164c59a856b0966) (w 0x2a542f28c7b0bce 0x1ae026810b0b16 0x2e4199832d0375 0x2fc458b845d0c76)) (q (w 0x2a542f28c7b00d6 0x164c2618209089e 0x13407680650b16 0x6ec6e8860a80d7) (w 0x3c30c817b084a 0x110c2718119022e 0x1a2c2d184df18f6 0x1942c9858b00d6))))) (q (q (q (q (w 0x13408582090986 0x1ae0b4806581da 0x18207ec1191459 0x2f3c30b827504f2) (w 0x10746d084db03f2 0x20d40e9885283f3 0x2040948857050e 0x13407681b90652)) (q (w 0x1a34432886110be 0x7aa0e9c06504d6 0x74c42741eb8d5a 0x5740f588550342) (w 0x219c07681f9028a 0x3f40078a9109d2 0x1a3402681910216 0x1a54035806504d6))) (q (q (w 0x2a3c30d8621088a 0x162c2c8850b1522 0x9ac02680ed162a 0x2a5207ec06500d6) (w 0x2a4434885330da6 0x3b413580fd0ab2 0x1960358065009a 0x29241bc8a2b0bf5)) (q (w 0x214c4328835043e 0x3254432406b8d52 0x1ab442a80ed90a6 0x12c40a0852081fb) (w 0x74e21187328343 0x101c03581b101f9 0x219c0c884e9009a 0x1340dc80fc80d7)))) (q (q (q (w 0x1ac22e41f98322 0x7e40b4884f0132 0x37f2035c4e910ce 0x74c03581f983da) (w 0x30d430783d50342 0x1a4434685a510c2 0x19434a88630216 0x16442c589e902d2)) (q (w 0xdbc4294209809a 0x213c149840b05c7 0xcb40e781f110aa 0x127c06e80e30642) (w 0x1a3403f86950d52 0x269206ec06513d2 0x213c42a894b0526 0xc840e781f1065a))) (q (q (w 0x14f400780d901be 0x42c35680dd03a6 0x1fc28b85910322 0x162c4b8841708ba) (w 0x5a403289e9009a 0xf0206ec8630412 0x3742ac8557189a 0x1940b489e9009a)) (q (w 0x18ec1da80fc81bb 0x21840c8806b0c1a 0x74c34a886709d2 0x16443488bc70342) (w 0x13406e858b0d1a 0x42c0b489e900ca 0x9f415880fc80d7 0x1ac0f889f9047a)))))) (q (q (q (q (q (w 0x1a345e381a103a6 0x27a403286950d22 0x6440b4858b09d2 0x219c02680dd0b22) (w 0x3424f81d280d7 0x1a342d289730132 0x10f431e845d0172 0x176c28b897117a2)) (q (w 0x162c2c8806b165e 0x1940b489e90216 0x115a035c04d01ba 0xf045e383d50842) (w 0x37403585590aae 0x194026816913d2 0x376618800e80d7 0x16940078b5b16b9))) (q (q (w 0x3abc05c8ae481bf 0x24ec2c88bb703e2 0x301c20b8bf501be 0x374286850b1522) (w 0x24e41ee845f00b2 0x1ac032810b009a 0x1340dc8d9e81bf 0x1a5407640fd81be)) (q (w 0x1ab407e88550d1a 0x16440c884e910ce 0x1382076c04d0b16 0x2a441e083d90a66) (w 0x13407685590aae 0x66a076c06b00ca 0xf041ec85e111de 0x143458a85590aae)))) (q (q (q (w 0x1ac032804d01da 0x182076c0df04d6 0xa1c10a863b088a 0x1f7c38e827104e6) (w 0x13642dd85c50cf2 0x219c35686a91b42 0x2a4420e84e9162a 0x194026806b0b16)) (q (w 0x3f606f826b01da 0x26e43518cc110a5 0x18f414382710e2e 0x359c22385b90c1a) (w 0x20407e853b009e 0x73c0f8884f013a 0x1aa4006841d179e 0x1694432865b0d5a))) (q (q (w 0x7ac42a81b90d22 0x2a440c884e910ce 0x9ac34a8b150b16 0x19406f806b0b22) (w 0x73207ec04d01da 0xc8417083b50052 0x125c6b38a210b72 0x7ac42a80fd001e)) (q (w 0x13a42c8819110ce 0x2c54085858b1522 0x1a442d28ae900d6 0x19406f826b009a) (w 0x1ab45c440fd81da 0x87c38e82728217 0x19e442787df0102 0x17140e781f10343))))) (q (q (q (q (w 0x3f426e85bb0b86 0x42c42a81b10372 0x1a4443085a510a6 0x64435686a90d2a) (w 0x162c32d84e90b22 0x2c54433826b00ca 0x37c432806b009a 0xfac06f826b0d1a)) (q (w 0x13406f80ed04d6 0xe7c41b406580ca 0x1f7c0a286d914be 0x171426c86791b42) (w 0x213c5e68a6d043e 0x196c27480650d52 0x1340b48a910012 0xb541bc883680d7))) (q (q (w 0x1fd44dc8a590d46 0x359c3e987d508f6 0x18342e28cdd0cf2 0xac431d863d1b32) (w 0x24006811d00d6 0x143c27480650d52 0x1ae32d8169009a 0xde40a28a5f106d)) (q (w 0x183421e86a30a7a 0x26e43e682870c76 0x1f7c3ea871d0db2 0x20410f85c50cf2) (w 0x194354884f179a 0x42c42a81b90362 0x196c2c584e90322 0x16440b48b1510ce)))) (q (q (q (w 0x371431d40df809a 0x125c06f82b10502 0x6e4007809b1522 0x42c42a81b100d6) (w 0x196c27485910322 0x162c0b48b1510ce 0x1ae4298861009a 0x17140e781f30341)) (q (w 0x1aa41f185bb0b86 0x1aa06fc1690d5a 0x21540dc80df0486 0x196c2c881910216) (w 0x2c54433858b09d2 0x214c4308169009a 0x37e032885080d7 0x20d403583790729))) (q (q (w 0x1fd44dc8cf110be 0x19f40d887d30faa 0x64432d810b10aa 0x162c2c8886709d2) (w 0x5a402686a9162a 0x214c06f82d510c2 0x219434a86910b4a 0x17140e785be80d7)) (q (w 0x3f60dc885481db 0x2a420d0c74f0ea1 0xac430b41eb882e 0x215455d88690413) (w 0x16640ac810b106e 0x19443e800f10f6 0x196c0a286910d2a 0x1f4c3fa83cc85c3)))))))) (q (q (q (q (q (w 0xb8416a885f0cfa 0x64434886a90cb6 0x1a54429886510ce 0x2c142c881d30a7a) (w 0x188426c806b009a 0x115c547878d0c1a 0x1a4403581eb1272 0x134285850d09d2)) (q (w 0x1941a5862485c3 0x2cc1a5807685e3 0x14f4548844702fe 0x164403281eb08ba) (w 0x74c026850f0a1a 0x1ac170850f05e2 0x2ce026850d0d22 0x1ac05985391825))) (q (q (w 0x19426488508167 0x18f461c85bc82ff 0x52603281490bb6 0x18c416382870ba9) (w 0x134c35185c50c86 0x1dfc3f285bd0132 0x1ce40e781b9141e 0x274442a873d0e7e)) (q (w 0x20d41bc89150f52 0x14f4007814502b2 0xb5402686a903a6 0x2c1422e806510a2) (w 0x74e30784570786 0x134c3c087370619 0x218c1e181d308f6 0x20740a48bff08ae)))) (q (q (q (w 0x4f428f845d1cb2 0x2144432817f10ce 0x2cc42c885310c2 0x1ac032804d0b22) (w 0x13a434885a50d2a 0x2192035c04d0b16 0x2ce42c885302fe 0x2ccc21e8c390c75)) (q (w 0x4f649c8bb713b2 0x17dc02581db0481 0xb5416785b30d46 0xf0c30686fb0bf2) (w 0x21d4547859919e2 0x1fd44dc813d10be 0x1f4c3ea87a3142a 0x162c274850b0cfa))) (q (q (w 0x27a4032804d0d52 0x219c32d80df04d6 0x1694035886110ca 0x9ac2bf846e8293) (w 0x217c2cc88630cb6 0x5240f18b0b10ca 0x219c13589e9009a 0x5262d2806b10c2)) (q (w 0x2a420bfc4191521 0x5fc49c8a8f0c36 0x3720e9c58b0a16 0x24e4212817f1212) (w 0x2022163c04d03d7 0x9f2170c10b1216 0x183430083b1050e 0x21540d88077088e))))) (q (q (w 0x1d3c026869305c2 0x16440c889110fbe 0xf0c4fd81cf009a 0x24443e987a308ae) (w 0x117404a861f1902 0x2a444fd81db109e 0x115c3e983c30f46 0x134274817f1222)) (q (w 0x162c13580df13d2 0x218c163885f0b46 0x9ac4f4804d03a6 0x52443288670cb6) (w 0x7780d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,63),(3,614087779472288341232139903070),(13,59485062437019035034756677438475403335),(14,109412029908202684592807978),(20,132504909906093),(23,1085463728873414798),(24,1532018),(26,65289410570967669760229511),(30,896308694488260742),(32,74961887142613322904117342),(38,1835103),(49,1116998822741934174),(50,1499231),(51,1925178),(53,133055672705119),(59,136355683991647),(60,7932924208295196156042),(61,995390085313699978),(64,113259361722383),(68,614090803521052000414520320094),(78,113261375783055),(79,117659959230615),(82,136901479989416),(86,118209782145048),(88,131951059410991),(89,1089988770051072095),(93,71334740848004539675189385),(105,516155),(106,8117414157133615882380),(110,8523368657784717525126),(111,778294),(115,11142887365099632590862),(116,10403111055),(117,1085495065290563751),(118,1040455772024938535),(121,64383048328715367900954771),(126,123705863839808),(128,10469744731),(129,747786513489713465411993206831),(133,36574286115857980625215520),(137,100615582834826),(144,12618009843415447429145),(145,12618090910408166268998),(146,1089995919091949766),(147,1990714),(148,74962293200719305290121384),(149,85772108693537),(151,17833685210871661313736710),(156,6493974574008781381772),(158,596757829619414443738894295222),(170,71335294362919492103053487),(179,119859250954395),(180,14362984543),(184,995413729243398294),(188,14765719648),(189,13892935819),(190,1670901989926207548),(201,8929206034605582499975),(205,1121529363693281496),(206,105563586043937),(208,238048629973040),(209,7084387477404552478753),(225,21269960392203468670707772822600941615),(226,222104838832168),(234,4464630031478080127036),(238,1089999768187879590),(241,74962330121229603585056975),(243,6899893028269067485329),(245,1058472921126330575),(246,127008761110697),(252,9150666051479267631279),(260,614091105900292558283462795436),(265,128103306305670),(267,8929206034601757237383),(272,12766200854575686836250),(273,75264561576132710451806408),(275,777516413555760094553181634604),(280,132506654736553),(283,932341339932188806),(288,18438258805648117498970122),(289,132506654875817),(293,1085468127255675049),(294,8080516174183870578843),(297,1053944578862850186),(302,1080969475564863632),(304,1067448230181216398),(305,126457662332999),(309,14631419999),(311,579425761895389505811138183262),(325,299616854830509825973505589292),(327,869290946961080477),(332,1990762),(334,933994),(340,1080990918726172838),(354,1080969475564880016),(355,1058472920455176287),(364,70729798237272470224715911),(366,13355929156955920621615),(369,12482781245),(371,9003105606938620502163),(374,102266796662930),(381,117655865139289),(390,1396179110363324438),(401,7084391982655930638369),(405,7969961814379671502983),(419,136352328237208),(421,136351657074840),(422,118211593576471),(425,1414163272303001642),(426,1414163272303001626),(427,1414163272302936090),(428,1414162721943142426),(431,972895730905170071),(442,72540013806916376126488650),(446,224854490456104),(448,136901480054956),(449,8855486620551492485288),(455,990912320115400731),(459,423374103060561962),(460,4464535439940503601184),(462,105565600006207),(471,38688983890914605919617038),(473,119857236893723),(476,220457719136328),(484,103375480398456633684475911),(487,1842034374364004401),(488,6937391252185562137352696987500616),(506,1612345298024734790),(513,1080969473349263407),(521,257522660594037597616292093966),(522,32039633624114613744893962),(531,579421831964007943593706528863),(534,7121253956603356496011),(536,1630361895557636173),(537,32644945066125572801159182),(551,614091105900292573678773395663),(557,113813011087375),(560,75264524642109965081100456),(566,68010047247588222999658640),(570,32644945066126123295170586),(572,3542153207406987378704),(574,27506272503542194532073478),(575,36574175489444980233461792),(578,123709622419609),(580,34458149440711615975153682),(581,72846488278704552896749702),(586,70428415490241984489775310),(593,532350791142016963281033093212),(596,8486484121854260568154),(598,1085468127255666827),(604,9150679559528766914738),(606,465519862336850895076083253388),(611,4464634542775094468700),(614,91282791774431630768521230),(623,8929237561452778873033),(635,616568195199875894981376540872),(638,14020070494802197045277),(643,8265123242997524987979),(652,16174096433),(679,74962293200719306162569384),(682,12618662867560842321990),(686,66196547657538609962229900),(688,123709890822301),(691,123160135155868),(692,968386083359498375),(694,522470889196339260),(695,9187568539678377894089),(696,4685796227187843842207020829040662),(697,34760233285634986286137366),(698,12765628834750780792858),(699,70730757467960454830981289),(700,15052975561944064507982),(753,1121523314097201318),(759,8302030249097967624399),(761,7416311777693990502540),(762,63145347830451359732031829871780257818),(769,130305752514731),(770,6494033124652764766344),(780,129206508986507),(785,38884584388056541272163294952773828742),(795,1085495066498539680),(799,842273747645841542),(824,16107962512),(825,3837386676579804241942),(827,53332421574688),(850,11806713414681264373792),(855,237503102304318),(865,213856219643910),(866,120410415939723),(867,216055242899462),(868,14314948153214964662301),(869,222652312666118),(870,224851335921670),(871,224853617901608),(873,8597218685024632193230),(875,2842939),(876,3547451),(877,4722789856971900321809),(878,216057524879400),(883,3318039),(885,3514649),(886,13872528070710125273191),(887,1396179110363324454),(888,155582103371782),(889,3318043),(891,70729023428980979902242951),(892,85768014356507),(893,13208413748962376736809),(894,3187015),(895,162181455118376),(897,105563317608481),(900,614088989948012807706387939480),(901,218258695880776),(905,132506721984657),(906,316932297315451575566866841614),(908,3449191),(909,38689094494803009225408526),(910,3547439),(913,3186995),(915,14630527069),(916,3350835),(917,222656742391880),(918,3383607),(920,972895730300936330),(923,3547447),(924,3383611),(928,1711434386572542012),(929,576512433712488480),(935,3547457),(936,175926223003696),(937,10847144907794660253719),(938,68010231737543660301041803),(939,7896138818633998917771),(941,284754017687187866719820660761),(942,224306009833544),(943,1824024375511933004),(944,124829228345221518832894039),(946,13651113095330338922551),(947,38689094494803559316799526),(948,423374103060545568),(949,3481935),(950,3514703),(951,931027632500050764523907825696),(952,34457559077345613054541842),(953,120410416210059),(954,123709555318987),(955,3383639),(956,4722789854223926706202),(957,11179690730671198224406),(959,3514711),(961,132506990272685),(962,9150670556728431042760),(963,792320314938127972792055226400),(964,3514715),(966,9150670556728431050952),(967,1414180314733232157),(972,3514721),(973,1117025214175707245),(977,3383655),(978,93694038682141518159069203),(980,11585073225236054728730),(987,3481963),(989,14020070494803673833564),(990,579425459663930110096941596806),(994,8634112159971199967296),(996,111829918476942290041921591),(997,3449203),(998,11142315338119512449038),(1000,15100805213),(1006,113811198722191),(1008,96718788228421268220936221),(1009,190773858123838),(1011,108202698242195238399959087),(1012,15101296673),(1014,747786514375139103323181146126),(1015,11806970155047148019760),(1017,38689094508322055652769824),(1018,3383667),(1019,599232500292500697545736077446),(1020,230906032537662),(1021,233105055793214),(1022,316947410474810426097557692478),(1023,38689574245281106435366974),(1025,927827294809759772),(1039,111829881547431942942285874),(1044,72846267097939447437983878),(1061,70729761082525511001456702),(1081,869298093920878737),(1082,74962293200719308108980422),(1144,1085473624679514269),(1145,16711516313),(1148,3468280653921256734749),(1151,113813010899089),(1153,3449209),(1154,3088705),(1155,316949224343213728106862215200),(1156,118761685901447),(1158,119311441690777),(1159,3383599),(1160,13872496542763753201752),(1161,227057741840446),(1164,4722911482202540408894),(1166,38690090808164963303604262),(1168,4564020054038545698239963735056472),(1169,1080970024246812769),(1170,16107307105),(1172,3481959),(1173,316947410622438425180156444710),(1176,36574286196931022201487422),(1177,1855553423341944936),(1179,13893189703),(1180,127008023109834),(1182,1053921485226066017),(1183,16174678125),(1185,13892804747),(1186,129206509478030),(1188,91277699689437103546294314),(1189,1441214007527989280),(1190,235304079048766),(1191,129204092354606),(1194,98416425255046),(1195,12765583798204147130397),(1196,11142671185715952746510),(1197,34456378341592113233592338),(1198,132505983885488),(1200,1085489019990057121),(1201,16645005524),(1205,4464621031426389377072),(1206,2629947),(1207,123709823656089),(1208,136904298930380),(1209,1044962122311065775),(1210,106114416181401),(1211,123708548317337),(1212,972895731106341011),(1213,136904298463385),(1214,869297544030847121),(1215,1441187618846277664),(1216,2892097),(1217,15033958529),(1218,3449143),(1219,4280058992004623204384),(1220,299616249481976136593360289821),(1221,14630510679),(1222,136352328163480),(1223,120407060603014),(1224,3383643),(1225,2596388618048186549767876863672352),(1226,3416379),(1228,102814874558598),(1230,75264118786712700272099528),(1231,12953419929),(1233,3481903),(1235,36574249190831991229480992),(1236,232760536037143348928926007322),(1237,3449175),(1238,316949224343168704206558650393),(1240,38689426680315922522431502),(1243,1040432131183337622),(1244,3416445),(1245,106114617417881),(1246,213310893555784),(1247,106114953085081),(1248,916150591401302634678472015922),(1249,12215238719),(1250,6936696433977169379421),(1252,8486470663288824971398),(1254,29319919509893120379977757),(1257,3416411),(1259,16644571265),(1260,127008023109774),(1261,16644833409),(1262,12550070355),(1263,113812742463627),(1264,932353986194964614),(1265,1013423729370775712),(1268,14631485535),(1270,106113677533263),(1271,1040432130981970062),(1273,8929260079443331440723),(1276,132502896615590),(1277,13208413754460270542886),(1278,128650578813027),(1279,133056611278947),(1280,8634085096041432768608),(1281,66196252509633430609363084),(1282,842269899086766219),(1283,932347939015483531),(1284,972895731307430035),(1285,118211795427475),(1287,3481969),(1288,123159933321309),(1289,8892371093803075444872),(1290,3383659),(1292,127007485706375),(1293,16174678121),(1295,36574175471422335386771488),(1296,132506721984673),(1299,132506721845357),(1300,118211392684167),(1304,16174129201),(1305,1121528813870129327),(1306,972888033719558280),(1308,113811198763143),(1309,123155772473377),(1311,4722911482203480064092),(1312,3099395317538511470598),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,1693419988130209817),(1316,16643956851),(1317,3416435),(1320,91277847263391892178780174),(1321,505134246415729269340753707144),(1322,132506721984687),(1323,113810661818503),(1324,1666398390298755122),(1325,1053944579265749130),(1326,98967926202513),(1328,968387731553378443),(1329,13208332681418425950255),(1330,3121467),(1331,1589841045326987352),(1332,38690090848697360352739390),(1333,13872496541113814605912),(1334,8523413684433464967302),(1336,103915594293390),(1337,96218677321870),(1338,224306882388040),(1339,3416427),(1340,38689574254271261716135983),(1342,16175136817),(1343,108208048433055081740124230),(1345,8302003222551797006486),(1346,1013428127551529110),(1347,4464639043075850993704),(1348,15101239507),(1349,118211594215559),(1350,1040455772629491847),(1351,1117025214578606280),(1352,123709622509772),(1353,968389382498336903),(1354,132506856521949),(1357,15053088161831360036940),(1358,121510196502728),(1359,1121529363693240532),(1360,123709890977992),(1361,13872528070710125060121),(1362,13872528070710057951257),(1363,909832687375204416),(1364,74962256293718159898493070),(1365,9187577558973267247304),(1366,1914089222441615402),(1368,1085466478055350440),(1369,8486326530506415587462),(1370,136904298913952),(1371,106115020226720),(1375,128108205777056),(1377,123709823656081),(1378,544998783139381310),(1379,38689205319407381657403424),(1380,38689094629935189986885658),(1381,118211594018951),(1382,436899197137535038),(1383,1121520016703504534),(1384,1441187619047473181),(1385,130307833176236),(1386,1630365194696540234),(1387,109412682498185),(1389,136905372786864),(1392,1040449725517127830),(1393,1558298803491651610),(1395,792729753094414482),(1396,1085494518957400233),(1398,228707009282110),(1399,38689205319405180889071645),(1401,4722888959806357078078),(1404,123709554892945),(1405,50180425800181033961131493015947657256),(1406,4722789853673566847002),(1407,4722789855323169898518),(1408,38689094607401247119392793),(1410,13893189767),(1411,1035948325181448397),(1412,932356183674699911),(1413,15101296729),(1414,8486475169637500305608),(1416,1035945575932575944),(1417,75264635363109005894017224),(1418,136904298954967),(1419,130307229155533),(1420,8560329705974331457736),(1421,120410415964299),(1422,1121530463808970968),(1423,1058472370632253645),(1424,8671005660219757420744),(1425,16175169641),(1426,127007485730951),(1427,69521536631065378811396296),(1429,15101239456),(1430,1040450275608510671),(1431,136905372827879),(1432,1396151622304153638),(1433,8634116677871190270156),(1434,1053962173465329862),(1435,132506856521932),(1436,1914089222441812010),(1437,13892698187),(1438,38689611147776452572176413),(1439,9187573055923462799573),(1441,3911169165215450349574),(1442,123708816728209),(1443,1053937981860438159),(1445,73146875099735434166681735),(1446,72846488039968136470446112),(1447,1085473625149415592),(1448,127558852591655),(1449,62480003920856322745138433435848073238),(1450,1121528814071767261),(1452,968374535333232778),(1453,118209782145162),(1456,4722789854223926640666),(1457,136902151143596),(1458,16711688364),(1460,14020610933904374202417),(1461,8458081752435895626034420575330386),(1462,8486466158039527440518),(1463,8486466158039729242251),(1464,579425459663930110101102878920),(1465,7708172398800219968447085843800093),(1466,132506923172013),(1467,1121528814138564769),(1468,932341891634380939),(1469,968382784086392978),(1470,56826413423925238221193362),(1471,9664602191),(1473,33853944816845430664527916),(1474,33853797224871843798024232),(1475,227057741840443),(1477,1085473625619144864),(1480,1013431426757615773),(1482,1666456664415027250),(1483,11806353092076257116185),(1484,127008761258150),(1485,8929206035155875692742),(1486,1666456664482406450),(1487,1085473625686147217),(1488,132506990485703),(1490,7564079388915934544008),(1491,118207567044679),(1492,198465338834984),(1493,132504104345705),(1494,1040450275608019079),(1496,15200693613227263000608),(1497,63475173277808086433841299),(1498,123709823656093),(1499,1040455773166624934),(1500,1441214007528087593),(1502,7708107967586952826349834320986172),(1503,1013430876867133593),(1504,8929264583050610270409),(1506,123709823836361),(1507,132506856513737),(1508,118761684885527),(1509,121510733349021),(1510,8560329705972183711912),(1512,9187564045425740357849),(1513,1121528812594921645),(1514,136903762043084),(1515,1121523315976560841),(1516,8560329705974532849870),(1518,9187568552323835470040),(1519,1121529364297220297),(1520,11806492703664705593376),(1521,1121523315976298665),(1522,38689906390261073732845630),(1524,16175136937),(1525,842273746773524627),(1526,1612416766616059942),(1527,15101263965),(1529,118211594469399),(1530,129206509478086),(1531,13892149319),(1533,1612398074985767010),(1534,1044962122311327951),(1535,1035947225669820618),(1536,127008090284239),(1537,1666395090622799925),(1538,8929206035155875651785),(1539,121510599155912),(1540,576512433712496672),(1542,1094493471136735379),(1543,132506856521931),(1544,9187564043225576104141),(1546,1121528814071611596),(1547,73753441132044479970820278),(1548,1053962174002225353),(1550,133606837706953),(1552,4722911475605470642238),(1553,113647919428373142007914612),(1554,108207753172554966517997666),(1556,13355924648406880313355),(1557,1040455772629557383),(1558,1044962121035997319),(1559,1089990971155439762),(1560,1040450275608486035),(1561,1040449725315375251),(1562,9150666051479267909830),(1563,1121528812594897041),(1564,100067437764751),(1565,316949224232488240312916361248),(1566,113812943519879),(1567,12618090910408166268950),(1568,11806208973588639514641),(1569,8966090515553747280019),(1570,8892366571509669748870),(1572,8892366571509669814442),(1573,121510733406406),(1575,1121528812863561843),(1577,136905372786797),(1579,123705595469969),(1580,1950092727203184662),(1581,1085495068377907400),(1582,106114953126033),(1583,1117024664621359281),(1585,104575551798932480008347677),(1587,972895730904776839),(1588,1013428126947156118),(1589,9150021959755732615193),(1590,14020102016151365050397),(1594,1441187619047645216),(1595,1747432393037717551),(1596,235304079048763),(1597,123709555277981),(1600,1058459725644292241),(1601,113812741644303),(1602,69823804979453883109982342),(1603,13208386729564038815782),(1604,792729752825897095),(1605,1085463729074946190),(1606,8486322025257252274310),(1607,8633913992245169733770),(1608,1044962122311000233),(1609,132506923172011),(1612,106114483200145),(1613,14020538893903931990076),(1614,8117409665079062012051),(1615,106115557032093),(1616,1049465169229701254),(1617,932325396946477190),(1618,113809252556943),(1619,1040428282691272873),(1620,106115557187752),(1621,544755278406032920444406988938),(1623,1040448076048335047),(1624,129207314800782),(1625,93469629595694),(1626,13651113095330943262802),(1627,85771571437601),(1630,123708011389021),(1631,1794162),(1633,10469515325),(1636,1878064824006098994),(1638,132506654941360),(1640,1044962121573064870),(1641,517290349550164463064450039035320150122540),(1642,1049465169229701263),(1644,127008760782983),(1646,128106460790951),(1647,1085496166949920910),(1648,1121528813870399654),(1649,1414162722278776874),(1651,1053963823470960778),(1652,1049465171377447046),(1654,1035947225669755014),(1655,96768767647783),(1656,13651113095330943262770),(1657,136905372827849),(1659,65893541155619141151342624),(1660,15034073201),(1661,106390194929471083826642973),(1662,16107962574),(1663,13825351777),(1664,16107815009),(1666,17531121683048928624328710),(1668,981870491076845706),(1670,851283145722814630),(1671,132502963724459),(1672,316949224343182218854402818080),(1673,8523413693231168536710),(1674,1094503917571063974),(1675,11745444009),(1676,127008760193063),(1677,6862977020473640075402),(1680,316945295002213565533790887965),(1682,58491062391922126438627389958469173280),(1683,123709488201888),(1684,73450730012249808406995078),(1685,968374537145409671),(1686,9187519004480523329683),(1687,9187577554024525258919),(1688,981897978128900186),(1693,56826413423925238221193367),(1695,842269348727054478),(1696,58337570675922776699854991),(1697,127558852501670),(1698,121510666248348),(1699,1013429776415981724),(1700,1532010),(1701,15704399981),(1702,7969961829223346929810),(1703,96217066512527),(1704,132503232192687),(1705,1062978720112394410),(1706,136905372541104),(1707,15101263905),(1708,38689869402176441069002778),(1709,128655344132265),(1710,1396146124410445865),(1711,111225640025577860217970735),(1712,132503232192657),(1713,65289410570967669760229521),(1714,123709555220625),(1716,1121528814205984944),(1717,9664471119),(1718,136905372336297),(1719,132506721837225),(1720,119853948723275),(1721,1693419988130340967),(1722,11585037196439035723823),(1723,4908912642396202648349303235002568),(1724,16108036313),(1725,4169387534761419202592),(1727,981896331680506002),(1728,75264118786714899765182671),(1730,9150639029324163661929),(1731,579425459774628592790361669766),(1732,136349643120727),(1733,891425031574052344718489354278),(1736,1117015867252736089),(1737,1711429987989159996),(1738,83571004678233),(1740,96768768655499),(1743,16107815056),(1745,123708749643929),(1746,16106922063),(1747,132504104632497),(1749,136902151078056),(1750,1925234),(1752,8634058125027780444298),(1753,123158188392481),(1754,918845935957803149),(1755,123709756276893),(1756,1013431422931935385),(1757,1013431426891849943),(1758,1085496714558021774),(1759,11806461178467313950752),(1760,1058457524674879630),(1763,8744810635517526139046),(1767,38689906381258822280511550),(1770,132506252083360),(1771,8892384588107202551974),(1774,113810930253963),(1776,1013429226794713248),(1778,16242204843),(1779,9150666051479267508390),(1780,13355924648408021327914),(1782,113262650990705),(1783,933978),(1784,1711431636585504828),(1785,1085496167889240236),(1787,16242204859),(1788,106113677795356),(1790,74962256293718160435437736),(1791,842273747646120104),(1792,1085491220020011184),(1796,136904298823840),(1797,75264118786715449655214287),(1799,130304208887976),(1800,136904298946720),(1801,1121520017105748125),(1802,136904298463389),(1803,1116992770998689846),(1805,132505983983792),(1807,132506990272657),(1809,11585046203638290464813),(1810,8892109854235006476430),(1813,8633913992795529773222),(1814,13872496536165609562177),(1815,316947410622438425180424880170),(1816,7261399777570449922909246547361830),(1817,136904298438801),(1819,123709823328401),(1820,7121289988149154676881),(1822,103916399558813),(1823,1116989472665108589),(1825,96768164479022),(1826,316932297315447069217789190158),(1827,66497856824778177679360139),(1828,927827290380312637),(1829,108202661326189092844003375),(1830,136905372278929),(1831,1121528813869981841),(1832,1121528813870096557),(1833,932341341542989959),(1834,788225053955334286),(1835,842269349196734606),(1836,83568722632727),(1837,824254950418817166),(1838,34155622684767196247613472),(1839,12618469225971206258775),(1842,8043708243427744768027),(1843,7896044216647773003834),(1844,38689205319406831163392026),(1845,6383294111765278867592),(1846,7637672708777528352904),(1847,119857237680263),(1848,66498483964537087903039633),(1849,4787193425973100968219013121548428),(1851,8634004053787322966044),(1852,136900741759129),(1853,111829881506892948957519927),(1854,720655664367935503),(1855,4462605538907061055616509398958228),(1856,1824007880823758854),(1857,98967926169768),(1858,108203104088588605979025455),(1861,869298093987930257),(1863,8855491099955487432747),(1866,85772108308513),(1867,58491062362195244701993486051009331232),(1871,66800715464475091397607563),(1873,129756197945441),(1875,83572548182049),(1880,113812742217867),(1892,1040450275608486038),(1893,72846414689906435691167920),(1897,136905372786737),(1898,846779545691775003),(1899,9150598488137263218840),(1906,123708011323485),(1907,1013430323420274833),(1909,6937153602757642903437406078885910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da0a4c1330239 0x1ac4f4804d162a 0x216203bc68d00d7 0xac44f0417f9cb2) (w 0x18ec5a680b910aa 0x276421e86511596 0x1ab449c83dd027a 0x13a4035826b00ca)) (q (w 0x27a458a88671522 0x1342c8819100ee 0x24742e28a20827b 0x13a4354884f03b6) (w 0x217c433820901be 0x1a9c293885a83a7 0xb2c39c89b906aa 0xea432b87450e8e))) (q (q (w 0x2154085836f0cb2 0x1364306862103a6 0x168443a8a8f0786 0x9ac35686a9027a) (w 0x219c548850b09d2 0x16440c889e9162a 0x1ac3478853009a 0x240c5a9410b80ee)) (q (w 0x1ee43da80ff0e6e 0x165c3288ad515c2 0x24e41ee8c35080e 0x4f627486ad0d52) (w 0x371c13e8253088d 0x73c0ed884f14c2 0x19422b83c313f6 0x12645f9831483a7)))) (q (q (q (w 0x9f422a800f039e 0x87c4278281012e 0x101c20d85fb042a 0x1cdc3d18a1503a6) (w 0x25ac3ef87d3050e 0x183c09e885f14d6 0x1a3c429810b10c6 0x2184035826b0d5a)) (q (w 0x2c544338a9109d2 0x1dc06f89e9009a 0x2ccc20d80dc80ef 0x1dc2c5410b9272) (w 0x1a2c0354077809a 0x109406e406b80ee 0x19ea03bc9091272 0x1cdc481831501da))) (q (q (w 0x1eec07f87f10fd6 0x2f1c1ec886309ca 0x1ac29f86ad0d52 0x37632d886101be) (w 0x156454886d3166d 0x308a076c04d00d6 0x11ec65a87f50fa6 0x1aa4251886301da)) (q (w 0x13432d85590a7e 0x374430885f00d6 0x156454885570782 0x125206ec04d00d6) (w 0x3744338a9f0bc2 0x155c1e085a510ca 0x1ac02685591522 0x36ec03540dd8d22))))) (q (q (q (q (w 0x1ac06e85ef009a 0x2ca06ec68d009a 0xe0a059c0dd0d2a 0x17845ef85e90a6a) (w 0x2cc4338971153e 0x1ac2ab85590782 0x2ce06e804d02d2 0x2ca06ec29301f9)) (q (w 0x10ec59940b38d1a 0x27a4035844f1272 0x217a076c0b304d6 0x3b443181e30946) (w 0x219c29f88610b4a 0x1ac4f4826b10ca 0x24e454740fd8166 0x19a09ec43b0882))) (q (q (w 0x1fc40b4c737061a 0x2a3c07f860d0d42 0x2a44259807702e2 0x14fc354813d0782) (w 0x1ac32d80df13d2 0x2cc1358867009a 0x1b641d98358827b 0x2cc27489110fbe)) (q (w 0xc4c5e48a5883a7 0x1f7c3e987370fea 0x85416a81d30cf6 0x158c3498d5310a6) (w 0x1ab4354843b0882 0x1ac32d80df13d2 0x218c42f85c7009a 0x5a43ef41d38166)))) (q (q (q (w 0x3fc06f86a90cf6 0x74c1e084b302e2 0x196c163885f0b8e 0x4f4431886700d6) (w 0x27a413584df01fa 0x3f60598865009a 0x364c09ec36f10a9 0x1a3c4dc892110a6)) (q (w 0x24e442f8a6b0faa 0x1aa42748589180e 0x3f4433826b0a7e 0x3b4431886113d2) (w 0x5a6059804d00d6 0x213c213847f10a9 0x74e059819110c2 0x126431189550cad))) (q (q (w 0x1a3c0e98a61001e 0x131c32c85a100ca 0x3f4085885f0b8e 0x218430789e904d6) (w 0x219c02680ed10c6 0x2424035853f0166 0x2cc4f4826b02d2 0x306402681690b26)) (q (w 0x3b6059826b13d2 0x3b6076868b01f9 0xf0403f84410999 0x138c54e84b308ba) (w 0x1c7439b831501fe 0x1ab40ed85af0f56 0x143406f826b00d6 0x2cc4f4804d01da)))))) (q (q (q (q (q (w 0xac419c81ba81fb 0x2b4c31d81cd0566 0x31ec035859313f2 0x27a402680ed0a1a) (w 0x3f40b4c84f0166 0x217c43285990bce 0x66c65085c510c2 0x1434484810b00d6)) (q (w 0x27a413580ed009a 0x2aaa07ec0650166 0x1ac07e81d389ee 0x13428689090216) (w 0x2cc4f4826b01da 0x5a4356841281fb 0x18ec1e1807f050e 0x10ec220845708ba))) (q (q (w 0x17142f3885f01be 0x42c0358a951942 0x3b4026850d1212 0x19405989e904d6) (w 0x123425d8c1682d3 0x3b4286806b00ca 0x82605989e9009a 0x76c13880dd0161)) (q (w 0x218c06f804d0d5a 0x1b3c208857881bb 0x8fc10a85fb1486 0x9f40eb81df059a) (w 0xc5418981fb039a 0x1a3c429833d076a 0x138c07f81110376 0x25400780c70932)))) (q (q (q (w 0x285406e884f11fe 0x1fc43f2871d0e6e 0x183c32c866b0d42 0x11744318aab00fe) (w 0x8241e0843b02d2 0x42c42f85a101fa 0x15ec35686a91212 0x37c4c5853f00ca)) (q (w 0x31ec2c9826b0892 0x1ac4f480ed0a1a 0x3760598861009a 0x110422e848b0c15) (w 0xf0c33940fd8876 0x12cc27184e101fe 0x37c42780fd0782 0x168c42f89090b26))) (q (q (w 0x171413580dd00ee 0x27a4076850d0336 0x37e026806b0166 0x10ec22081550c75) (w 0xac4649827c81fb 0x24c1598a528217 0x3408581bb0686 0x138c099811d0426)) (q (w 0x37c07e83c10966 0x1940cd8ca10bce 0x1dc63d806b0b26 0x143413580dd1212) (w 0x2cc4f4804d01da 0x88a06fc0dd0d16 0x37c55584bb0d16 0x9ac03580dd00ee))))) (q (q (q (q (w 0x3b405989e90a1a 0x6ac6a24077809a 0x374484811c81bb 0x1dc6028c43150a) (w 0x9ac03580650b26 0x27a402680ed0a1a 0x96403e404d8166 0x364a032c0bd0186)) (q (w 0x176c5ec406b86fe 0x1f630785fa80ef 0x16f4059c2051ad9 0x267206ec4610bb6) (w 0x37e2868b3f091a 0x3b625984bb0cad 0x244a07ec2331919 0x1f8c2ba410b809a))) (q (q (w 0x225c358814d02d3 0x220c44d883b1142 0x75e026839d114e 0x1d14104c6b70751) (w 0x1cc2109c3570e72 0x2c5c547422399ba 0x12cc328856b0b86 0x9ba129cd4509c2)) (q (w 0x1a2c6a283e70d1e 0x88c129804d0056 0x3a135c68b152a 0x15ac58b8a8f175a) (w 0x351427184990966 0x26c05c8dd6858f 0xb1c015826b191e 0x2a54111868f04a6)))) (q (q (q (w 0x1da442a40b98d16 0xa1c1da8853009a 0x37c2b58b170c76 0x6446a2868f0172) (w 0x88e0268c088173 0x94e013802309c9 0x218c30786b31a41 0x216c42b8861106a)) (q (w 0xb1e345826b809a 0x1a3c05c82e190a6 0x88e35b82228173 0xca60c882f186de) (w 0x18ec12782b10471 0x12cc2b58b170eaa 0x93e00681b71a9a 0x14fc127832903ad))) (q (q (w 0x3662127c68f0d16 0x27427282b119ba 0x240db81b9023a 0xbc40eb409d801a) (w 0x1a3c29f824f013a 0x2763458a950322 0x2d541f3814909c9 0x1ac43f141498d16)) (q (w 0x52404e885283af 0x34004868f1a8a 0x27634782e10172 0x138c00786550655) (w 0x15d205ccc0d16b2 0x218443386f903ae 0x34c345885b10ae 0x45c0dd4149809a))))))) (q (q (q (q (q (q (w 0x7342728c37065a 0x2d5419385e707ce 0x1a2c54a800901be 0x27405c8d450292) (w 0x1acc475409d8a7e 0x27416340b98d62 0x2762c9868f10a6 0x367a06fcb7f10c5)) (q (w 0x212c42d4149835e 0x13844eb847b03af 0x2a542b083fb0bca 0x164c069853f0362) (w 0x164c345809d0292 0x1d4204ec68f10a6 0xdbc3a287e516d2 0x23c41608df28293))) (q (q (w 0x21540268742849f 0x2744c18191058f 0x1e640268c7885c3 0xca6026885d1d2e) (w 0x1b4c25989610ac9 0x1a2c54a809d16aa 0xca64ed83288657 0x64417081a90656)) (q (w 0xb8604e85670a7e 0x2746d98983058d 0xcd419b8328858f 0x3a9c42e43299b4e) (w 0xcac19a8da68657 0x23c4569863b0652 0x159c29f82e1058e 0x522163c68b013a)))) (q (q (q (w 0x13406988551226 0x27429f81499306 0x1a2c0d6824e85c3 0x2742b382c705c2) (w 0xb1e0698be0849f 0x214c04e824f19f9 0x26e42fa409d8d1e 0xb1c3a287471322)) (q (w 0x1adc2b08e650426 0x22ac44b850b06de 0x34c29f88ad1162 0x1343b44213809a) (w 0xa1c4bf8854849f 0x1be42ba878b0e9e 0x386c2b0885b10c2 0x84c42e853f0a16))) (q (q (w 0x9aa109c68b013a 0x1a2c135c50b0ac2 0x84e109885d013a 0x158441181951079) (w 0x22b444b850f0a16 0x103437c89a885c3 0x87c1b7885b009a 0xacc427885510c2)) (q (w 0x142c70d85610256 0xb8442e853f0a1e 0x9ae135885c85c3 0x274345821305c2) (w 0x5341bc89a88427 0x17b2170c40d009a 0x158415e82b104de 0x14342858a951c36))))) (q (q (q (q (w 0x84c04e868f0d16 0x1a2c135885d009a 0x15ec0a44213813a 0x84c68082130a7e) (w 0xcd434385228293 0x1a2c54a8e1b1b4e 0x84c2bd85650776 0x34040a4809d096e)) (q (w 0x27634788530426 0x1c6a0a4c66b1639 0x732109c04d03b6 0x18f431d85e70c3a) (w 0x22b40b488d284d7 0xcfc1954169809a 0xca60268b8684df 0x38521accd4b10c5))) (q (q (w 0x1f946f843838362 0xe762068ad4872b 0x21721cfc3db0ad1 0xacc14143b1833a) (w 0xfae1598ccc879b 0x102e07781110285 0x104e0c888730655 0x2132210c04d0fe5)) (q (w 0x65441a442586fe 0x164a213c855103a 0x12cc59344438a1e 0x11be1cd8786889f) (w 0x322223fc9791a99 0x7a42f1448b83e6 0xf8c0f985c2891b 0x21841ce886287c7)))) (q (q (q (w 0x128e5c88592892b 0x2c3225dc233001d 0x217a261c4b3096e 0x76c43f44c783b6) (w 0x1343fc44c991ba 0xe6602683988997 0x66641a81991009 0x2182266c04d1591)) (q (w 0x130c6bb44d39ae2 0x1e3a261c09d161a 0x344226dc4fd14ca 0x1e419044df809a) (w 0x133e02684ce80f3 0x14ba270c04d0b0d 0x13429644f7809a 0x13fe026852a89fb))) (q (q (w 0x135a26ac04d09a9 0x13426844d7809a 0x1416026853089a3 0x1dea229c04d08a5) (w 0x13447c4521809a 0x149e0268ac68a47 0x2bfa295c04d1589 0x134580452d809a)) (q (w 0x14c602689188a5f 0x2bb229bc04d0d5d 0x1344a64539809a 0x158e02687fa8aaf) (w 0x2bf22b4c04d1359 0x1345b94579809a 0x15fe0268b3c8afb 0xe5a1e8c04d07a1)))))) (q (q (q (q (q (w 0x1344e64397809a 0x16260268c628b0f 0x2f922d7c04d1255 0x13449845b3809a) (w 0x16fe0268af28b77 0x1de20eac04d03a9 0x1342fa45d5809a 0x17a60268a788bc7)) (q (w 0x38ba2f7c04d1af5 0x1343b345f5809a 0x187e02689b08c2f 0x2d82311c04d1cd1) (w 0x13472e4651809a 0x19860268d588cab 0x373a335c04d14d1 0x13477546a9809a))) (q (q (w 0x1abe0268cfa8d5b 0x3082368c04d1a49 0x13457746d3809a 0x1b860268b6a8dab) (w 0x1a031c04d00c5 0x13436d4007809a 0x22602680888db7 0x264a371c04d1875)) (q (w 0x13402046e5809a 0x2c4421e8b708083 0x2a84261404d8c76 0x1c063bf84d48deb) (w 0x36020bfc17f10a1 0x28842c847118a1a 0x117c04047178d0e 0x1adc42a471b80fe)))) (q (q (q (w 0x10ca38bc7170e67 0xadc5e94433881a 0x1c5e38b858a8e77 0x217c131867310a1) (w 0x2c440048ce68ce7 0x1a2c54a473d9b0e 0x7c202473f8bca 0x31643c04027804e)) (q (w 0x98c42884d703b6 0x23c2355c6ab10be 0x1cfc38b47438362 0x19cc427473f90ca) (w 0x340fd809b04fe 0x5fc39e82ed0016 0x15ac19680ed10b2 0xadc31d895d1c1e))) (q (q (w 0x2d542d0868f0396 0x3b63458a950b8a 0x12cc2d0847f0cad 0x3b42b58b550cd2) (w 0x1cfc19e81b10372 0x2574196833f0d16 0x1c5c4328733056e 0xcdc19e81cd0b26)) (q (w 0x3b6432868d0e66 0x219434586871529 0x162a076c71701da 0x940fd427f9542) (w 0x217c1e3852085db 0x5fc04088570fda 0x13a4286885910a6 0x11fe5ef827e8103))))) (q (q (q (q (w 0xcfc34886950102 0x3b432082c1050e 0x204388847e8103 0x2142040c0ed0c82) (w 0x13543be89290fce 0x5fc42b885f078e 0x1c4442c863d0b8a 0x355413f84e90a1a)) (q (w 0x169419f80dd0102 0x213c07686410d22 0x1c4413f4081865a 0xac46aa827e88ff) (w 0xac46eb427f8102 0x7ec39d86f68a43 0x9fc28b832d0a42 0xac419e86910d2a))) (q (q (w 0x2041588adb0102 0x9fe0068d4c8103 0x941408d0f16c9 0x14866b68adb03f6) (w 0x148413e8d0f1b55 0x335414045219ada 0x120c355456b84fa 0x19ce0bf885910b6)) (q (w 0x19cc58a844f1735 0x10a2227c64107ce 0x117c22e83e904fe 0x26402a8d3a84ff) (w 0x12cc13f8d871506 0x113c2c58c150d2e 0x213c04080ed0c82 0x2df434b4099867e)))) (q (q (q (w 0x1a1c04c800b1cde 0x97c1db81b90c7a 0x1694230863b0c42 0x72c0e3874316ea) (w 0x355404080ed0c82 0x27fc2b940818a42 0x2ac404081cc8133 0xcb419e8337076a)) (q (w 0x9fe35988628103 0x61a011c023042d 0xc1c1a1421780d2 0x176c0598d428687) (w 0x344c11685a48167 0xed6152848b04fa 0x7d41f0869303b9 0x113e08c8a0883bb))) (q (q (w 0x47a290c11b18cd 0x290208fc009001a 0x2b6a2b9c4a7019e 0x35a2339cb2f04b6) (w 0x42c3f246ab8c3a 0x359238bc6a70def 0x36e42c8473b8a3a 0x1d3c3f28bbc8e7f)) (q (w 0x34c1b785370216 0x42c3a247438d6e 0x3123acc3a70eab 0x1d8e03981870276) (w 0xfa32ac39b0ca9 0x87c2bc403f8802 0x11be1bf846e8803 0x117a11bce53046d)))))))) (q (q (q (q (q (q (q (w 0x7c42e1476784f6 0x1de624184cc8ed3 0x239a3bdc4830a09 0x2f4458e477d8b32) (w 0x24a45fd47818bb6 0x1e2e6de81cc8f0f 0x1e3e11d8b471bb9 0x33cc1e08b2f163d)) (q (w 0x1e5e3c485748f2b 0x1e76410810510f1 0x2c623d1cd770939 0x19cc0e647a78bb6) (w 0x1ec60858bb08f57 0x1fb4446861f10ed 0x1ed624184fc8f67 0x1a8a3dcc22d1ca9))) (q (q (w 0x1d541d447c18dee 0x1f0e14987b08eab 0x30a3e3ccc90a71 0x158a3ebc08f0066) (w 0x151427047d9955a 0x1f7e10580c48fb7 0x1a222f9c5f30781 0x1edc2b143438686)) (q (w 0x183c35987c08fc7 0xa04176827c8f83 0x14000810c85db 0x1607182ee8003) (w 0x1f0a086c51d15f1 0x151c27b47c38d7e 0x1fce0f98e528fdb 0x11723fac2031709)))) (q (q (q (w 0x1cfa3fccc0f1872 0x42c499473f8356 0xa1c2e289068ff7 0x1f4a400c63b0c6a) (w 0x2e2c5b248078216 0x1f6620687d8901b 0x1412407c6b110cd 0x21844328483081a)) (q (w 0x115a408c85710b6 0x13bc3ae48138876 0x1f4c3b744ef89d6 0x82c741476f8e8a) (w 0x1fb240bc3b7102b 0x1c042ab47ed829a 0x1c5a40dc3c70e03 0x196c2df482186de))) (q (q (w 0x11f623e84ce9047 0x117422f83f9180d 0x2c5428686f487f3 0x20b62f183569057) (w 0x2d400f813f0075 0x10142e0845f040e 0x146c2f083d50b26 0xee14387b0803f)) (q (w 0x75205accd913dd 0x20de2a684058006 0x20e639980030a71 0x24c41fc3f90b25) (w 0x153442348438b22 0x1f8e3f185fc908b 0x2152424c12310b5 0x212e00187330f62))))) (q (q (q (q (w 0x21362c9851d1bc1 0x1ccc42a8cc30841 0xdfc3ac48698006 0xa1c0018855106a) (w 0x361a3acc73318ae 0x21ae242850f163e 0x73432980f101c9 0x2f340b38697001e)) (q (w 0x36b415a82bb1a86 0x133c26a847b01fe 0x21642ab877f1092 0x21ac22b83c31386) (w 0x1174048808d1872 0x147c05c8c5f00c6 0xb042c984e90a1e 0x315c3ac873b1586))) (q (q (w 0x2e6421884d1dce 0x3c63258a4b1071 0x9b215ac2d50af1 0x1acc2ab426d8526) (w 0x194e1568ca68af3 0x358a39dc61b0f29 0x55c0c24759834e 0x210e381885c8f2b)) (q (w 0x18c2426ca0111a1 0x109a318c86306b2 0x21b60c8886b9c2a 0x2322437c43f1b69) (w 0x2152438c8cd19e2 0x21f639985570736 0x1936326848310e1 0x1282356c6ad1155)))) (q (q (q (w 0x195443144b5896a 0x21c6393885c8cab 0x219442f89ff01e1 0x42c3df863081e3) (w 0x137e35d84de910f 0x224e3a7894b10c5 0x13cc44cc10509a9 0x22a61148b64914b)) (q (w 0x30f459048ab8502 0x137626e8cec915b 0x7960e681e51c55 0x2172459c5b908bd) (w 0x203c03148bb8d6a 0x126408c84e680c7 0x224c42a411987ba 0x22f62f38d6e9127))) (q (q (w 0x138245fce010781 0x143c2c544e189e2 0x233675889e0918f 0x215246bc2931d1d) (w 0x20439948db8332 0x1abe35a86ae8103 0x1cca163c6b7058d 0xe844a448df96ca)) (q (w 0x1f6e35a87da91cb 0xb82003c6bb000d 0xeec1cf42e18a9a 0x11be35f846e873f) (w 0x2e235dc6b11549 0x34c3f040b9836a 0x9b61cd826c8fc3 0x138a1cdcb6f1621)))))) (q (q (q (q (q (w 0x34c41048eb81c6 0x233600488cc9043 0x1b52354c6b30d51 0xc0eb46b58d6a) (w 0xea635f83a883af 0x1b8a35fc1a70ec5 0x1af440046c18d82 0xe8c39983aa8d7b)) (q (w 0x137601584dc8757 0x19aa003c675000d 0xe84109466b8d72 0x36e06d88ea8427) (w 0x20821d0c6b11045 0xac442746b18d6e 0xaa61ee82a88d6f 0x137a35cc43d0851))) (q (q (w 0xa243fa44df89e2 0xcd40d488168dab 0x321466c89d88dc7 0x1fd6645884e8ec7) (w 0x20061518a71076d 0x141427f81451389 0x18e1968062902f 0x1f1c525864d13e5)) (q (w 0x68e0d1888a865b 0x2154326c06310a1 0x208e53387da9043 0x2172102c2050461) (w 0x23ae40e885b18d6 0x5ac0b3804f031d 0x59e73f8188809f 0x7da476c1a9051d)))) (q (q (q (w 0x2f416241f7840a 0x32441068ca6840b 0x8b611682ec858b 0x26a477c05502d5) (w 0xec247ac00b001a 0x219a47bc1910316 0x1942376c85f0dda 0x201c37648f98df2)) (q (w 0x218c14f8804900f 0x102a47dc855053f 0x44407248fd921a 0x13e02781889203) (w 0x28a211bc2370509 0xcd41954907812e 0x2fc0d38ad69213 0x2f14547490b8182))) (q (q (w 0x12de25b8c5a9227 0x3a267c263099d 0x2a6c36949158fae 0xe9c2a88581079e) (w 0x19944dc87451b26 0x1f0441c810b0cce 0x2154399800310c2 0x253c13e455190c6)) (q (w 0x844433863d0aa2 0xd3c1328341040e 0x29741b3833b10ba 0x24c751885c8683) (w 0x3c077818915a6 0x71c047808b0646 0x64419d83b110ba 0xdc1a080c30d26))))) (q (q (q (q (w 0x219a191c19114ba 0x38dc29f81d512f6 0xdfc347800310ca 0xcec42a8c57106a) (w 0x14aa191c1910646 0x38cc2c9886709d2 0xe2474a43418006 0x364a2a8c85d1086)) (q (w 0x218429c89b91dca 0x1996431880f0006 0x18f4332894f1a2d 0xabc0e6833d0422) (w 0xd3c1328385070e 0x81c71e466586ce 0x5fc27c881a922f 0x245c686481b90b2))) (q (q (w 0x1994213838b14ba 0xd0442145518aa2 0x644347887310ca 0xc040c243418aa2) (w 0x56c119806906ca 0xd0443984268603 0xeda1a0c1910aa2 0xabc2a8c33b1952)) (q (w 0x1bde37b8d928ccb 0x164c71b810d180d 0xc37b491791fe 0x18ec30687168def) (w 0xdfc2a686f710c6 0x1a4c42d88610006 0x1a5433288550e66 0x1c5e0c88341106a)))) (q (q (q (w 0x7261a081c90645 0x216a191c54d0ded 0x1ccc43083231dce 0x199442a837f10c6) (w 0xec438b82b30d26 0x6441a08665106a 0x199607787948647 0x29740e681e700e2)) (q (w 0x1aa443141e79c7a 0x2b4c19c8a490c76 0x21944308003193a 0x1a5462b88710d1e) (w 0xc0434989150396 0xe8419c88668603 0x79c18082b306b2 0x1a5462b886510e2))) (q (q (w 0xd0400186930d1e 0x7241918e3d0322 0x2074001881a8393 0xc065a28d2683cf) (w 0x158a191c3330375 0x20422b83418f0e 0x1bde2c585930876 0x16443bf80810aad)) (q (w 0x5fc42c873d187e 0x1bdc274851f0a1a 0x1664429869510b6 0x218442f800305aa) (w 0x1a0432b46f790a2 0x2c442688c0f08f6 0x147c286817f10b2 0x1a0634585a109d2))))))) (q (q (q (q (q (q (w 0x20d437c83791059 0x1c5e2c58c7b0a7e 0x1a040bf82cb0625 0x261438b851f0a1a) (w 0x1f944ca89d30efe 0x132c430885310b6 0x1a3408585390aae 0x2194076868b0d1e)) (q (w 0x216a340c8510006 0x5fc42c8b1f0132 0x13a428f850d0e22 0x215204cc64110be) (w 0x187c42782b10a46 0x20422e828700fe 0x10ec4ae88350322 0xc2c58c7b0b26))) (q (q (w 0x2c8a291c3bb10be 0x2c7c58886f7087a 0x2144291850d0132 0x2661dd86810776) (w 0x148e4328c1d0d01 0xc4ff83411669 0xde4330434190be 0x1a4c340c8530df2)) (q (w 0x171441a885b0682 0x2f7c0cd8c7b1542 0x164c04085230c82 0x214404c89710b16) (w 0xbac34286568133 0x87c7224341981a 0x329442788051b66 0x148e42a807f0fba)))) (q (q (q (w 0x4642d083410971 0xd0660682eb0932 0x143c54285610b19 0x6640cf881d015a) (w 0xa4429187150322 0x32944278805043e 0xe8c399807f0fba 0x12e614f8420815b)) (q (w 0x2b2076c0ed101d 0xd0442a885305c6 0x2b643080630d1e 0x218c03589b91071) (w 0x21542b088350a7e 0xc9c33983808a47 0x18c14c85230703 0x176c25b8bdc8b1b))) (q (q (w 0x1c5621387548def 0x1d141d48333084d 0xdfc39980030216 0x218c41a806310aa) (w 0xea62b0858d0dee 0x18c42a837f0809 0xe9a2c6c867106a 0x26e43a286a71462)) (q (w 0xc39988390216 0x148c41a885506fe 0xea42c688650532 0xea6031853f0ac2) (w 0x23e43f289d30bc5 0x148e37c810b0a72 0x3b4347885306f2 0x2a8442d853f0006))))) (q (q (q (q (w 0xa643208561106a 0x1f94636812681db 0x218c1ac86b30216 0x14fc001868b01da) (w 0xe72093c561106a 0x216c42b81d70c86 0x353214cc8610d66 0x120c42c850d1a5a)) (q (w 0x24dc26b458d88f6 0x190e596885902fe 0x13a4286817f0259 0x1284618849c8e2f) (w 0x101c38b86430966 0x13f427f816f02e6 0xcfc40e82990b1a 0x1dfc6c9806b10aa))) (q (q (w 0x1ba43f289d314ee 0x42c29c85571492 0xc43085a50d52 0x20d4550885b0a7e) (w 0xea409388650ac2 0x1ea2035c8630d66 0xde437c85890dae 0x5ce4bd842682df)) (q (w 0xb5426d42998322 0x274c2be806689b7 0x42c3f288650a72 0x14dc36c8aa110b6) (w 0x19e43186b30006 0x1ac2b08835024e 0x17143068a3e80d7 0x15a227ec63d0c76)))) (q (q (q (w 0x17143fd45698906 0x136c4298693152a 0x1bdc433880f1492 0x2144093886500d6) (w 0x2a8442d80030752 0xe82035c561106a 0x1ac29f80030f36 0x218a1d4c86510ce)) (q (w 0x1ac00183a9100e 0xea64328a49101e 0x6dc19a8da7076d 0x16341c289be8b1b) (w 0x215a1c2c1b71716 0x301c42c87fd17fe 0x216c00184e90a1a 0x2194035885f1542))) (q (q (w 0xccc38a458d8752 0xdfc39983a90006 0x158441a806310aa 0x1f946c98d4886ff) (w 0xc43186b30216 0x158403388348c87 0x1de476a881e80cf 0x196410a8b1310b2)) (q (w 0xd644ff86a90bf2 0x190c1b3806710c2 0x29dc525857d10a6 0x14e43c487e50db2) (w 0x1acc2bc810b0a6e 0x216c29f800310c6 0x21942b088351542 0x19e1d4806b10be)))))) (q (q (q (q (q (w 0x135c27f8bf703ad 0x216c42c817f0906 0x190c04c86f48c87 0x1dfc2be8853070a) (w 0x155c3f286d913a6 0xc08585370a72 0x20d4550885b0a7e 0xea403588650ac2)) (q (w 0x1a4c033858d06fe 0x20d4550885b0d02 0xdfc42888650ac2 0x5bc406885280d7) (w 0x20455a88590906 0x2a8442d853f00d6 0xea44328561106a 0x19e033837f10a2))) (q (q (w 0x19c399858d0b25 0x14dc3a78ad080d7 0x1ccc42a806b0322 0x158441a800300ce) (w 0x19a035c0ed00cf 0xc140a14099824e 0x49e27c876e81db 0x111a0b7c21f0ca1)) (q (w 0x12e442a437f80b2 0x8121c2c0030e66 0x6dc4bb420584b2 0x6e00d85ac8753) (w 0x34c225cc00b1a51 0x151e29388030a8e 0x163610e80830425 0x17da321c1070f49)))) (q (q (q (w 0x36ca217c42f086e 0x1cea340c1910b22 0x90c5a746b3877e 0x42c3a287508daf) (w 0x223c2cc888c8dd3 0x1c5610f88e48deb 0x73238bc76d08a5 0xf2c520473b864a)) (q (w 0x121c2408de9008e 0x15d4229842f07da 0x1dac20687ff0b32 0x155c3c485630f6e) (w 0x15d66ff832088a7 0x21523b5c65b0f91 0x18c421478780c6 0x1e962e28bfa8f2b))) (q (q (w 0x7723c2c78508b9 0x2afc2f641dd8d1e 0x1a1c709858e9007 0x6446d988db1006) (w 0x2cd22c7c21100c6 0x17ae2f583bb07ae 0x115c403c6930851 0xf5e00483bb07ae)) (q (w 0x2c1431d86210851 0x73401d880d8012 0xf5c2f683270d26 0x1e1c03187330006) (w 0x7742c782110d2a 0xec34985ea8077 0xee0ee82110d2a 0x1bb21ebc0631b65))))) (q (q (q (q (w 0x64470a458f9492 0x218c46d858f0bd7 0x1ec43e9886507ae 0x1ccc00184030216) (w 0x774347878700c6 0xa0c114825c83bb 0x213c04b81ef1ca6 0x14e20eec06303ba)) (q (w 0x207c430425d865a 0x201a196c85f10b6 0x2c1431a8403887a 0x77401d86950012) (w 0xc841088dfe8077 0x236450f88d483bb 0x91c257828a8ddb 0x2e5c3d8867d11d2))) (q (q (w 0x14dc3a7867f143e 0x149c21a810b0fa6 0x18c399878710ce 0x1b04417428b8006) (w 0x1e1c376828b1066 0xa2e6c887950006 0x238446e86c111a1 0xc3ca8d910516)) (q (w 0x197423c428b8f0e 0x357c48883c5086e 0x10dc23c43c58246 0x20bc27a84ed1abe) (w 0x19ac4314437904a 0x10dc1e2447989f2 0x219c23c8827105e 0x15ec42c886510be)))) (q (q (q (w 0x1dfc3df87d30516 0x18c399887d0216 0x213c01d80a30f0e 0x1a5434784490006) (w 0x30f42018a8e8517 0x24434a8009160a 0x1552145c28b0076 0x21f43bf885d09e2)) (q (w 0x18c22f83c310ce 0x1a5442d803b0122 0x18342a283a0878b 0x230445b88b9151e) (w 0x1a5461e8867078a 0x1a3c001884f0122 0x2e9403243c58076 0xf140da8b050e7e))) (q (q (w 0xa2c01980910012 0xcbc16140658076 0x24401980c3040a 0x1a943c3420580c6) (w 0xc39985370e9e 0x194102819100c6 0x2c12161c28b0076 0x10a458243c590de)) (q (w 0x2fc1e280750d26 0x2410281a70586 0x24401980650d2a 0x24450c828b0076) (w 0x28e42ba40658076 0x24472b81ef1cb6 0x196032803b00eb 0x21ac3ca42058666))))))))) (q (q (q (q (q (q (q (q (w 0x2032145c0630322 0xb0e15c863b0c3a 0x18c39988930a6d 0x1a5419381cd0586) (w 0xa2c001884f0662 0x19601d8065040a 0x192102c68f1bed 0x73201dc03b00ea)) (q (w 0x7bc004803b1a36 0x7bc141820b012e 0x2c12032c327012e 0xa4c43140758876) (w 0x213c03187330f62 0xa2e2ed8c2c8417 0x1d3c3c382c710a5 0xc03187330a6e))) (q (q (w 0x1dfc26842c38076 0x100e01d8852878b 0x30ac1f0868d0249 0x2d6c1548bac824b) (w 0x35e2154c1f50012 0x39a21bcc2d0516 0x1d144878a1900fe 0x1e1c01d82931296)) (q (w 0x213c1f081f51a2a 0xaa4199879500ca 0x11e614588630516 0x11e42c580751669) (w 0xf840fa8d15086e 0x25fc2014125824a 0x213c14985370e9e 0x1e1c199884300ca)))) (q (q (q (w 0x18c399828b0552 0x19614588630006 0x2cac0facc7b0645 0x2fd459283c112e2) (w 0x178409285a500ca 0x18c1f08c2d1856 0x244013846c80cb 0x36c439e40278b26)) (q (w 0x9c45681258012 0x19a434286830b16 0x9e199806500c6 0x323c145cc0f0415) (w 0x164401686870322 0x49422f8b050b16 0x1e1c0328003115a 0x1a1c14541258012))) (q (q (w 0x2c8439e8b050d02 0x1e1c03280630a36 0xc09280970122 0x15842f2820a8517) (w 0x164c2c581910376 0x24404b828b0d12 0xccc0318003024a 0x10a2013c0270f0e)) (q (w 0x9c1df8b050d16 0x2c5a540278012 0x323c3048b08824b 0x25c0f78e53024a) (w 0x2fbc35841258012 0x18ec590860d0a2e 0x19541438d55009a 0x14dc3a7836f12fe))))) (q (q (q (q (w 0x19403180030e66 0x9c092884f0f0e 0xccc031886d10a6 0x4962868520804f) (w 0x14d45824027804e 0x382c092803b004e 0x49401d8065004e 0xccc3ca82c2804f)) (q (w 0x2b46174027804e 0x2c145ea841717ea 0x46c1ef8a931452 0x9e00580270a42) (w 0xc94735832f0399 0xf5c04880330762 0xb62032c0630322 0x1943ca40ad8012))) (q (q (w 0x2404a80fc80cb 0x8a4153827c81fb 0x143c6ab411b83de 0x82e1d88427024b) (w 0x182145cd570761 0x250c20d806d02f6 0x18b43584061811a 0x8446f3406d849e)) (q (w 0x18ac35142a98b7a 0x260416342c3874e 0xb9e24c82e685b3 0x15aa191c5e717d1) (w 0x2df21ebc2511ca2 0x9404d88f500aa 0x8a41c3827d1916 0x25d2012c0630396)))) (q (q (q (w 0x9431e809b8422 0x217426f8866804b 0x149450888651492 0x219452486e087bf) (w 0xf86347886113ba 0x3b2434783df10b1 0x8a42b581330282 0x6a40c8863d00c6)) (q (w 0x9404d833f0aa2 0x140441140258c7a 0x2edc1ee87668137 0x219c04d881c8267) (w 0x9431e85c510ba 0xbb2012c9db0322 0x946b685db1152 0x732012c63d00c6))) (q (q (w 0x84655b8b8b0422 0x26c418865b0ff5 0x1a3c42e88670006 0x6442e28b6513b6) (w 0x18f410880250366 0xd2c2ed856a8137 0x6cc031809b0452 0x9631e8211004a)) (q (w 0xc0204dc0d30dd1 0x9f442740d3835e 0xc0627886ae835f 0x38dc2c980b91c35) (w 0x13c426a40b9836a 0xac401241b5878e 0x176c0758ce0804b 0xf7e27c88988697)))))) (q (q (q (q (q (w 0x26da201c1c70aed 0x17c6d8441b85fa 0x1d5202fc3e908ba 0x7c45f543e986fa) (w 0x7bc0f88006886f 0x11e60db8da288db 0x2632268c69b0c95 0x18c11e800f021e)) (q (w 0x140600185ba89bf 0x1f020eac37903a9 0x16641ce45178cb6 0x1bbc6778352873b) (w 0x148616a87370db2 0x26f229ac58309ed 0xd4a2a0c5410a86 0x150e16a86ef04ce))) (q (q (w 0x233a2aac60d0d61 0x135c241882709f2 0xffc54a44d789aa 0x22ec0408dd487ff) (w 0x1bbc4294081901e 0x20415b88de8aeb 0xfec43a40818e66 0x1be411045778bda)) (q (w 0x4bc1a945bb90b6 0x179e04c858a8bc3 0x9fa108c2110c79 0x16ca040c80f0102) (w 0x1edc2fb87ff0d32 0x20420680030ac6 0xf2c1fa870a84ff 0x1f8c1128d050e1a)))) (q (q (q (w 0x2042658719081a 0x1f642358e3e844b 0xfd604088e7119e 0x327225cc4b910c9) (w 0xe2c07a818500f6 0x4aa03dc1cb02ae 0x64403d88db0aa2 0x228428b88a280f7)) (q (w 0x215414f884a8c3b 0x236c0c88ee6853f 0x5240e64655884e 0x164c1d841498ce6) (w 0x19fe04c8e368cbb 0xa2e145851d11b6 0xe9a340c4270762 0x1d741e783a78102))) (q (q (w 0x1a164bb867e8d07 0x214a145c28b084d 0x2072344c8550ea2 0x8420cfc805033e) (w 0x361447142118562 0x120c32d85b28d17 0x18542df468d8102 0x219a2dfc0810a96)) (q (w 0x195c43246159b2a 0x167e2cf88648caf 0xeb22d2c6410b49 0x190417743ad8102) (w 0x128632084a085df 0x19e233ec0810cf9 0x20433d46798102 0x124e24988648cf7))))) (q (q (q (q (w 0x127a24ec6410939 0x126c432449f8c82 0x126624c88648937 0x1a9a347c0810d41) (w 0x20435146998102 0x1a5e32086968d43 0x2192337c6410cdd 0xbac43246698cd2)) (q (w 0x168e32085a285d7 0x149a351c641153d 0x20429645278102 0x14be040852e8a5b) (w 0x42a352c6411735 0x204298410b8102 0x14de04085368a63 0x14e2265c0810995))) (q (q (w 0x2042ab45398102 0x158e04085628aaf 0x15f2353c0810ffd 0x2042bf457d8102) (w 0x1abe3208bc08aff 0xca2374c0810ff9 0x19042b743298102 0x1bb660e88648adf)) (q (w 0x66a2b8c0810ae1 0x2042d7419b8c82 0x16ce04085b28b5f 0x37920e1c0810385) (w 0x204551470b8c82 0x175604085d48e1b 0x178a1d7c081075d 0x2042f445e38102)))) (q (q (q (w 0x108604084208bd3 0x185a2fac0810be9 0x20430f46178102 0x188e04086228c3f) (w 0x1982328c0810ca1 0x19040f146618102 0x1b4604086d083c7 0x1b4a399c6411381)) (q (w 0x20463646d38102 0x1b8604086e08e7b 0x22236dc0810db5 0x190401140898102) (w 0x64e32081928047 0x1b923aac6410fed 0x20402046e58102 0x27604e88648083))) (q (q (w 0x1332109c0810425 0x2040eb44cd8102 0x74e32081d283af 0x1ec23b3c0810ef1) (w 0x2043d947798102 0x1e8e32087a28f2b 0xad21dac6410769 0x2043f042b58102)) (q (w 0x1ece04087e28f63 0x20423ecc0810fb1 0x20427047e18c82 0x1c06040870089c3) (w 0x18c23f1c081110d 0x190461746318102 0x3c632080f08fef 0x12d23e3c0810f8d))))))) (q (q (q (q (q (q (w 0x46443244b58c82 0x151e04085468233 0x13f20f3c08103cd 0x20429144fd8102) (w 0x100604084008a47 0x19a2b4c0810ad1 0xd0443240678c82 0x1636040858c8683)) (q (w 0x219237bc6410ded 0x2040b742e785ce 0x5a6040816882df 0x26a229c08108a5) (w 0x20412e409b8102 0x2042c7425d8c82 0xf8604083e08b1f 0x12161c0810585))) (q (q (w 0x2041f440058c82 0x5260a488648103 0x12821f4c1a71405 0x1e5c2ab46419512) (w 0x19ea3cbc0030a9a 0x42c3e947fb8cb6 0x138c24786a28ffb 0xde42f183568d47)) (q (w 0xc320a6c14d0a9a 0x14b21abc7450e5a 0x16c72345e385aa 0x158c2cc8b388fff) (w 0xc45788b1100f 0x1f6425485f8901b 0x183400185630f6e 0x31146cc44a9842a)))) (q (q (q (w 0x203e00480630562 0xe5c1b786450d41 0x166437a880f113e 0x158c3f287b70bf2) (w 0x8e431280030216 0x18342548695047a 0x203412a8601042a 0x12a630682150c02)) (q (w 0x12a4322c60110c1 0x18cc1938dfc8953 0x25cc0f682831c1e 0x8e402b85a503e2) (w 0x6320f6c60104aa 0x1ff433d480d81ea 0x3ae07585bc8ffb 0x22023fec65b0ff9))) (q (q (w 0x240c3778e170cf6 0x204629b84cb0e6e 0xc40887fd1129 0x17143198d99039e) (w 0x18940f6834b01d6 0x95411c84a90b4a 0xc3ec41ed8c02 0x22143ec88888ffb)) (q (w 0xe8421286989023 0x284408587e510aa 0x10944638346884b 0x22d41fa8818868f) (w 0x141c2c584e90da6 0x3e448581910da2 0x1a541a3818b031a 0x1edc2fd85570f32))))) (q (q (q (q (w 0x1b4c43343478ac6 0x1b44283858b09d2 0xcd40c88ad7017e 0x1edc2fd8347076e) (w 0x383c2ab85630f32 0x17142ef86330006 0x7dc53685bd1a26 0x169410a860d01ba)) (q (w 0x16c00486450952 0xd7434a805700a2 0x7b43128ad30466 0x185a1a3c2550c02) (w 0xa1c3198d43039e 0xc0dd884f017e 0x8cc02b8051042a 0x162c01f859100c6))) (q (q (w 0x16941a38ae915a6 0x7b400486250952 0x383c192860104aa 0x12a42d2834715d2) (w 0xfe12a86010c4a 0x1a5430680030849 0x383c193803f00c6 0x954312834715d2)) (q (w 0x18042d284a903da 0xfc182818c807f 0x18941a38ae91c1e 0x1440f6835d15a6) (w 0x18042d2825500b6 0x153427e403f8952 0x22d43ec88ce80a3 0x183426589030ff6)))) (q (q (q (w 0xd2c34a8645042a 0x169411d80eb0b8a 0xfc11e86250952 0xfe00182550c02) (w 0x20ea02bc811111d 0x2fe450889705c2 0x2114075c7d91079 0x1a0410441bb8a9a)) (q (w 0x6ec34c87f10e9e 0x1ffc02b80bf05c6 0x383c1818ad3060a 0x8f411c80031ab6) (w 0xfc0188cbf04aa 0x2fe30682150c02 0x7b62c48e7709fd 0x1f9439e80eb108d))) (q (q (w 0x195c23d81ed1322 0x29540dd8d990b6e 0x15c05f880f0562 0xc31282150c1a) (w 0x189c1df8963197e 0x2b4c18287ff05fa 0x356c7078303047a 0xc430082550472)) (q (w 0xecc32840bf807e 0x2fc444884106f2 0x383c18183050ffe 0x2b4c11c82151ab6) (w 0x32fc12a8601047a 0x225a05fc03f0062 0x15c3f787d90ea2 0x42c3a240578006)))))) (q (q (q (q (q (w 0x2d94143805701d7 0x95431280bf15b6 0xfc0188cbf0006 0x6ee30682150c02) (w 0x371c3a7828700ad 0x6ec40781fb0a6e 0x8f400482150c1a 0x22f470783270006)) (q (w 0x189405f80310472 0x180401f8cbf04aa 0xdbc14383a680af 0x203c0fd889b1b8e) (w 0x1edc2fc85970696 0x222429b85630e9e 0x383c19380571192 0x2400180bf117a))) (q (q (w 0x32fc11e82390c4a 0x854306803f0062 0x16b201fc2550c02 0x158c494885f13fa) (w 0x18f42e283c30006 0xc411d845d04ee 0x10f422b817b047a 0x180401f82550c4e)) (q (w 0xc04274817880af 0xf843ea87930cf2 0x292441a88590a9a 0x203403d885b0062) (w 0xd2c11888671c1e 0x16942e280570266 0x1a54018835d0c7a 0x24c13b800f06c6)))) (q (q (q (w 0x1174582823d0476 0x189c21e844502f6 0xfc12a860115a6 0xfe30082550c4a) (w 0x217c43089fd05b9 0x3540b5818a80af 0x3562e38c86817f 0x155a099c20d0805)) (q (w 0xc2d9416b8006 0x2234742887682f3 0x3a1443c41bb911e 0x10020f6c89f1142) (w 0x65c35a41fb85aa 0x2b6c15880dc832f 0x8c62a981d4841b 0x8e661f89ab0995))) (q (q (w 0x1f3211dc13b0179 0x95c1c94255850e 0xb8e181834485c3 0xc060d884a31769) (w 0xd1e3a389b90d41 0x3374313843d08b1 0x24c141863d0c76 0xf865d086a48727)) (q (w 0x2de21fac4830f8d 0xa34718422b8456 0x71c11482ec8807 0xc4c3a98310884b) (w 0x11164848db28627 0x19aa15cc2b90c09 0x2a43e644a989e2 0x13f674a885c8153))))) (q (q (q (q (w 0x150437e848307a1 0x13fe258849c87a3 0x12720bec17d0ed5 0xc1c0e6449d8966) (w 0xc1e15682a7163a 0x229a075c0eb074d 0x1dc62743a78c3a 0x15343da40778f4e)) (q (w 0x364c4dc85388967 0x150630788068a0f 0x4aa2c4c0ad000d 0x20822d9c8db08f2) (w 0x218c42f861f08de 0x11be2d980b1106a 0x36ca2d9cca31b65 0x164c42145b78b26))) (q (q (w 0x22443e188828bbf 0x14c02e81868c03 0x1760d3821680a7 0x1aa20d3c69b06a5) (w 0x14c1d842178e4e 0x1dd421440538322 0x36b42d086568c0b 0x1286250809c8c3b)) (q (w 0x1be0378e9f0315 0x732322c8f1133d 0x157c250465191da 0x186c09444a1877e) (w 0xadc01441298c76 0x18ec31081288053 0xade07c81848253 0x17a436183710d91)))) (q (q (q (w 0x7ec16a814b028e 0xc521b8c1d103b2 0x356c0e64621820a 0x200411e4657956e) (w 0x170442f423d8502 0x73c1e185ab0b8a 0x207431083df0da6 0x155c3bf85370e6e)) (q (w 0x19d442c8d890006 0x6f4108892487bf 0x2b6c49241bd90ba 0xcf45b2822905da) (w 0x18c0de81571a82 0x6f604987dd10ba 0x24940de82af1155 0x1a5442d80251a02))) (q (q (w 0x6f6429833f10ba 0x1b5a2abc1c90331 0x195a2d5cd69066e 0x2f54600428f851e) (w 0xfc17646219822 0x143460046b58c76 0x139c1e984b88d93 0x123c07944e78932)) (q (w 0x71e0e3822c81e7 0x1ec2116c19f10a9 0x20c3614195832a 0xbe41fa4085810a) (w 0xfbc33c42f585ea 0x14da17cc5cd0b5a 0xc56643ef8006 0x300428a81e2891f)))))))) (q (q (q (q (q (q (q (w 0x6ac107840a8a6f 0xc08541ab8a1e 0x83e3d785d68217 0x14e2296c0030a59) (w 0x166447145398006 0xd5e1ab87b08baf 0x1d9a293c0030a4d 0x11ec5ca46c38006)) (q (w 0x20fc2c846d1990a 0x3de07b8caa8daf 0x9c237ec3c313c5 0xc13942718006) (w 0xeb600183ac84e7 0xc521d5c0030755 0xc10443158006 0xc4600183108413))) (q (q (w 0x2b4218bc003062d 0xc29547478006 0x14be001852e8a57 0x2622298c0030a61) (w 0xc26547538006 0x158e00185628997 0x2d32353c0030d4d 0xc4c347678006)) (q (w 0x1ba600186e88ed7 0x36fa3bac00318e9 0xc4d347938006 0x15c600185708f4f) (w 0x16ba2c3c0030b0d 0xc1d745af8006 0x10860018420875f 0x185a2fac0030be9)))) (q (q (q (w 0xc2b646178006 0x188e00186228adb 0x2bea335c0030cd5 0xc35447af8006) (w 0x1b4e00186d28d53 0x33da360c0030d81 0xc26647b58006 0x1de60018778899b)) (q (w 0x1dba35ec0030d79 0xc1d0476f8006 0x1f0600187c08743 0x15e23d9c0030f65) (w 0xc38045798006 0x1f1e00187e28e03 0x148a2a3c0030a8d 0xc32145238006))) (q (q (w 0x1f5600188ea8c87 0x1f0a0b4c00302d1 0xc22947c38006 0x976001825c88a7) (w 0x16fa161c0030585 0xc11245bf8006 0x1a0e0018682844b 0x145a346c0030d19)) (q (w 0xc09345178006 0x2060018080824f 0x12a2118c0030461 0xc2a044a98006) (w 0x85e00182168a83 0x65a0eac00303a9 0xc2f141978006 0x8e600182388bc7))))) (q (q (q (q (w 0x201a283c0030a0d 0xc52847d98006 0xe9e00183a68fc7 0xc4a075c00301d5) (w 0xc30043138006 0xfd600183f48c03 0x213a001c00305e9 0xcec32842f5920e)) (q (w 0x7de0fb81fc8ca3 0x2b8203dc00d00f5 0x23320fecc010fee 0xa4407347ef87aa) (w 0x39e4278855100a 0x1fc04a83ef0e3a 0x1a543628b1b00c6 0x15436247ff8d22))) (q (q (w 0x236c48b84269003 0x11e2403c1910762 0x2a8223cc96f0ab2 0x127a3f7c7730fde) (w 0xe444cf449f8962 0x162c26c849e8963 0x3429e8cbf119a 0x11ba24fc7730846)) (q (w 0xfbc1fd874f152a 0x1dcc42786911896 0x2a842ad808d00fe 0x1b1424f87ef0ab2) (w 0x1c6402b81ba88df 0x127e29c8a770996 0x127a26cc08d0161 0x18ec31e860d0b8a)))) (q (q (q (w 0x1c743ca828709b2 0x1a542d28c8507de 0x213c3ff80090d22 0x32fc362807f0ee6) (w 0xa1c41484d8893f 0x241f7871d0f2a 0x1fc3b9884f0846 0x127c34a86910d8a)) (q (w 0x23433844238ffe 0x219c278867889b3 0x42c3e9885d1492 0x7dc06e85bd0b8a) (w 0x32fc2d2842309b2 0x1b143b980090d22 0x1ffc24f885908de 0x7ec65f41f79002))) (q (q (w 0xb2c072442390a6 0x19ac5d389fa88df 0x321c4948562893f 0x5ac32383c489b3) (w 0x41608285310a5a 0xf321e2c30715b5 0x1a222acc1f10126 0x14643a8464791f6)) (q (w 0x1d144338d890da6 0x23c1e646c58216 0x103e2078c28879b 0xd561a9804706a9) (w 0x19123b9ca270d31 0x1e562bd832b0322 0x3a27fc4ff01c9 0x64406087d700d2)))))) (q (q (q (q (q (w 0x36cc6a7819d0e06 0x1604361419d8af6 0xf1c38b816a8b03 0x16a62d4864a878f) (w 0x1c0e3d4896d0411 0x36ca38bc5450741 0x32da3ebc2a50546 0x6441db82af1376)) (q (w 0x45401980ec8fdf 0x676159819c81db 0xcac0c88b9f1a01 0x21c43b947ff8af6) (w 0x34043f285c5197e 0x327c15d810b0da6 0x185429587ff06ce 0x15ec1958e9510ce))) (q (q (w 0x2b8429584988577 0x1c4c431866b10be 0x15ec19586d30b8a 0x1dce15d88670c2a) (w 0x19ac2e2871310c5 0x276442f87ff8da6 0x15ec1958773194a 0x1dce15d88670c2a)) (q (w 0x217c18a81cf19a1 0x1b4c3ff87370b8a 0xcac3b980ff07de 0xaec43386150af6) (w 0x2d9215dc06310a2 0x3a5419587739932 0x200639b83168fff 0xaee2bd87ff0575)))) (q (q (q (w 0x301c15e89391005 0x3754285850d096e 0x101215ec5930b22 0x136c41a41018202) (w 0x136e40083ee896f 0xaee06982bb10b9 0x359428580991585 0xaee15d84fd0a17)) (q (w 0xcac09581910945 0xaec19585910576 0x64422182bb8322 0x128e19d82ba8657) (w 0x128c64f8e8b0575 0x128c19a8c5c8947 0xd3418644a38576 0x3fc18a434d8a56))) (q (q (w 0x38e224fc1db093e 0x15ee15d81910676 0x32fc430852310b5 0x20d42a988531b5a) (w 0x219c4be88530462 0x64419d833f039a 0x21742bd83670576 0xcd425188350656)) (q (w 0xcd415d433b8576 0x12c62588a3a8947 0xd628981150069 0xaec0c884b1076d) (w 0x128c6d3833b0656 0x128e3ca8a3a8577 0xaec195833b0ce1 0xcae50d86d28577))))) (q (q (q (q (w 0x210c1d8839f1795 0x36ec2c9433b8576 0x1fa419dc1910676 0x2f429d8aca873f) (w 0x6441d8890d00e6 0xe7c6d988430066 0x1a5417044b18576 0x12c41f4818b01f2)) (q (w 0x6444868073018a 0x36cc01983b10676 0xcee15d839f1086 0xf040e683db1469) (w 0x2f21edc07300e2 0x3ec1ed825384a6 0xcc19d80ed0286 0x210c1d88db3022a))) (q (q (w 0xcee15d8191073e 0x16dc0c8803304a5 0x6442ef82bb0322 0x6442ef42538576) (w 0x60c01a439f8576 0xf6a01ac5950ac2 0xcc076814301f6 0xe7c08a80351b66)) (q (w 0x197415d819104a6 0x63a01ac2bb0322 0x73407c832505c6 0x31428a82b9057e) (w 0x243403981910066 0xd42878db30762 0x96c31240ed8576 0x3b46d6842b088e)))) (q (q (q (w 0x2456580230942 0x244062833b0016 0x1cc0c88033017a 0xaec6d983b1121a) (w 0x8b2019c0350a1e 0x210c213803581a6 0xce15d803301db 0xa1208ac58f10c5)) (q (w 0x14f20a1c283102a 0x4e20c1c49702b2 0x1740c580f905c2 0x60c007806902ba) (w 0xec442180330322 0x170209cc2bb1b66 0x187c42f85dd07b2 0x213c03f82871872))) (q (q (w 0x6440ce80bd018a 0xec4019800f00d2 0xaec6d988430072 0x215c42e8da50616) (w 0x45c299817082bb 0x2f2c2af815d10a2 0x3c09c81f71086 0x57615d83b10066)) (q (w 0x3bc5e5890d0eb1 0x4e42af815d0222 0xaec6d983b11086 0x62c07c82e08273) (w 0x17ca0aec06900ba 0x1a402c841d0aba 0x36cc1d888430322 0xe447e41718576))))))) (q (q (q (q (q (w 0x59a0c1c55f1796 0x24040c1818905fe 0x5c400780ef092e 0xec442180330322) (w 0x4e44c782bb1b66 0x4e601982bb0762 0x4e42ad8191177d 0xd609c82bb006a)) (q (w 0x4e401a82bb0ca9 0x4e62748c00806b 0x18720b3c3b30cc1 0xf4c1af41718cd2) (w 0x110c6d94183950a 0x67615d8191045a 0xba129c093109d 0xbe0498a8f0c06))) (q (q (w 0xa140bd860914b5 0x674049845d0506 0xbc43189fb039e 0x24c22e845f0786) (w 0x219c0ce84cb0e32 0x36c559402f90be 0x36c24f885081b7 0x2dc2f6863d10c6)) (q (w 0x16cc088840b006e 0x1cdc1d880330322 0x674265871907de 0x213c15d885f10ce) (w 0x5ee24c84e2816f 0x36c42881db0dde 0x36e42780330222 0x2144142c00710b9)))) (q (q (q (w 0x30443082870e2a 0x36c00780690c32 0x1cdc017884f016e 0xcc0c883ef0e3a) (w 0x219c42983b1033a 0xbe15d8d5710be 0xe473688fd001d 0x355c1d8802f0776)) (q (w 0x67401982bb0322 0x219c0198284805f 0x218a05bc02f0a1e 0x16c414385c50c7a) (w 0x1fc1e1861f13f6 0x132c38c894517ea 0x39f43f140db83b6 0x76c06d88610e2a))) (q (q (w 0xfbc38e80b710a2 0x217c4298191109e 0x144c28483c100e6 0xaec43383b1033a) (w 0xb9a05bc02f0a1e 0x2fc0e6830906ea 0x101c01b82b30fae 0x3041fc88610b42)) (q (w 0x24c64088ff017a 0x644030800f016e 0x217c27480350066 0x14241e0807310ce) (w 0x143c1d8819d0a26 0x109a017c2bb005e 0x674017884301a6 0xaec076402f8576))))) (q (q (q (q (w 0x227205fc125016f 0x196c38b86a106de 0x2a3c1de83e081b7 0x4946b98862824b) (w 0x36c306865b0fa6 0x219c42f810b0fca 0x2fc429803510b6 0x2a3c43141258576)) (q (w 0x49427485130a02 0x2dc32d80db0c1a 0x1f94433885b10a6 0xaec05f885f0216) (w 0x44425c4125806a 0x186c3358862833b 0xae6433841f088e 0x51435f828701d5))) (q (q (w 0x205c282885506ce 0x243415c8861081a 0x5ac3c4819109d2 0xaec6d9806910be) (w 0x2f4477815c8573 0xf9c1fe82bf818a 0x11ec15c82e389ca 0x216c04e81911392)) (q (w 0x3c0348857006a 0xcc01780b7033a 0xaec6d981250d02 0x1fc30f884e8573) (w 0x31405e828714ba 0x31603480f90262 0x216c23d88710999 0xb9c09b8b0c85cf)))) (q (q (w 0x51447780bd0072 0x45c42880c5030e 0x217c00780690572 0x1a0401981911b66) (w 0x67401a809d0576 0x2efc01780b7024a 0xbc05b8125013a 0x1aa2017c0350322)) (q (w 0x389455588630cb2 0x218401b8039039a 0x64404686191cda 0x14fc6d983b11086) (w 0x11b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252047977019793419),(1,517963990765641781),(2,950359589014364275),(3,1035928528602734689),(13,7261360160768925175141195976376392),(14,109412029908202684592807978),(15,1121523315909451977),(17,981902925864427635),(18,8892339555959957741659),(19,136903090692231),(20,132504910045357),(23,1117019165855006753),(24,1532018),(25,14429511713),(26,120410953170977),(29,963884132261617799),(30,896308694488260742),(31,1941675),(32,1117019163707097185),(38,596757829582484924594896044208),(39,544759510679549847462585991314),(40,8892123343590659940381),(41,67707963380147953391984673),(43,109416420787241579843117103),(46,66496713050082214595928203),(47,4746653365566915461945483857084550),(48,113813211979915),(49,1581239),(50,1008920128266493985),(51,123709890822259),(53,132506252452040),(54,508957339790303264),(55,507612241893141447603477659787),(58,121509928083591),(59,75264524642109967228846195),(60,7932924208295196278922),(61,6899897531866815791137),(62,1630365194696343594),(64,224854490284064),(66,1751943688910684175),(68,9150666050926625734753),(70,41376886877678285149638364566320668705),(76,15101305032),(77,4362559536),(78,995415378846400626),(79,117659959230615),(82,136901479989416),(84,91277847249875045982674961),(86,8634008573885799587975),(88,131951059410991),(89,1121528813870080169),(90,8523413676186657964167),(92,1085491219147202705),(93,71334740848004539675189385),(95,15101255713),(98,3245574296003587065323773148061751),(105,123709487816849),(106,108203325485551235583762470),(109,940902136786882151245664706619),(110,9187564043226314096814),(111,16107307087),(115,91282533321924393475112974),(116,10403111055),(117,4362567728),(118,118210386133025),(120,8634112159971267207218),(121,64987621918987124745617555),(123,4462657536921223530864991035064458),(126,8486434621845811880075),(128,702628070041542716),(129,747786513489713465411993206831),(130,4464630028179209642009),(133,413),(134,123708548259985),(137,100615582834826),(138,1693489815441162355),(140,8523364149785433104498),(141,8892172917275381571719),(143,117657945956491),(144,12618009843415447429145),(145,12618090910408166268998),(147,124528251295933721028591641),(148,9150670554527729844392),(149,85772108693537),(151,17833685210871661313736710),(153,1053970418393014441),(156,127008023109721),(158,12885401659),(161,98967791911054),(164,9187564043225642893426),(166,114860719424477891580616733),(170,71335294362919492103053487),(174,36557664567296283110920755034629218443),(179,8043483040905179914295),(180,70730425516595134570651674),(181,428),(183,481918149437284378),(184,9187514493733734596722),(185,9187491964187370029089),(188,63779392733266),(189,972895727079546994),(190,299616249518986732075791900727),(191,117659959230487),(193,1013428677844263113),(201,8043748803866770071667),(202,1441187618846122009),(203,53332219764761),(204,85771571175457),(205,1121523865396904051),(207,83572547919905),(208,238048629973040),(209,8265006138415116664865),(211,11585082259373344309290),(213,8302003200008452776083),(215,96768433111086),(218,103367622153040725921095702),(221,7261682063565781206096727329161263),(222,1121519465471008826),(225,2312459644814704246859858115428399),(226,222104838832168),(227,8671005642625155195053),(228,102816082436129),(233,75264487744115471537471603),(234,544998783004925981),(235,1053962173397303378),(238,8597025012095827361942),(241,74962256293718162583183475),(242,70729023460508926341406892),(243,7896026202250874249295),(245,1058472921126330575),(246,7261682063566002567025611843829807),(250,616562149611366965124239990928),(251,14698537099),(252,9150666051479267631279),(253,4243233054552609906714),(254,69823509831548701609443443),(258,1859771),(260,175926223011872),(261,118210386165793),(262,9187564043226314186934),(263,15053047625036465766440),(264,1085473625619161248),(265,463901001343385614),(267,981848498025357409),(272,12766200854575686836250),(273,4362567712),(274,1193230080741448620356065272052773300587347978),(275,777516413555760094553181634604),(277,932341891634405515),(278,105563317993505),(280,544998783340470301),(283,932341341542989970),(284,517963990832963606),(285,65590129361329886120231052),(286,579414275919335899682846130314),(288,18438258805648117498970122),(289,132506654875817),(293,1085468127255675049),(294,8080516174183870578843),(295,35738087718944),(297,113809185431598),(298,11142630616482445647886),(302,70730646931578211273465906),(304,1067448230181216398),(305,126457662332999),(309,1121528814138458288),(310,11142342363015744405542),(311,1121519465470754849),(312,1360113478899384334),(313,1360112928808026126),(319,4243233075995502854223),(322,1035951071879544953),(325,123707944304673),(327,70729281728434558066753693),(332,1121520015159558177),(334,933994),(335,131954281414688),(340,1117024664487215270),(346,517946396431958042),(347,56826191963904516446953612),(349,14429986849),(350,8892344071655555342496),(351,2453378729967568427121597788142077890540953736),(353,114859759302076631939031100),(354,1040455770481967273),(355,175926223003680),(364,194068164861984),(366,13355929156955920621615),(368,864795044787683505),(369,94627561081521389647411352447663298420117375780769606717309804678),(373,100617327632498),(374,8486322025807343861928),(375,819754100241612915),(376,4362559520),(378,118211392626734),(380,113652235457531251960594505),(381,117655865139289),(384,123709488111773),(387,9187564043225642967215),(390,1396179110363324438),(392,170427993702438),(393,93702598165046504173453352),(394,170427993604118),(395,1396146124410372118),(401,16712081577),(404,3383355),(405,132502963298392),(406,111834272426527463511351346),(416,8634044614227690414194),(417,75264192533143952200892568),(419,176479401771068),(421,9187564043226314039467),(422,93699684065907906066210871),(425,1414163272303001642),(426,1414163272303001611),(427,34759015656392787746856982),(428,16108044397),(440,34760565182894980355907613),(446,224854490456104),(447,8707854107418469433483),(448,136905372786871),(449,136904298733725),(450,1080969473349353504),(455,990912320115400731),(457,596757828733772546724802691217),(458,1855546824661360700),(459,35738087735338),(460,544971292731113504),(461,1035945575932559499),(462,109412029935226482185691215),(464,66528171884636),(467,74962256307210263055564860),(468,123708548587673),(469,1441187618913386528),(470,175926222913568),(471,409871001766641678),(472,123158188490785),(473,119857236893723),(474,571992983282041853086264336499),(476,220457719136328),(482,1121528813870317743),(483,463918595677175822),(484,103375480398456633684475911),(486,1085463728604979335),(487,1842034374364004401),(488,56826829549478661405584010258208637000),(491,616566985941785177053134708909),(495,117657945710647),(497,1040455773166362759),(501,1085494517279613073),(503,432),(506,522480784801194034),(511,1085496167889576137),(512,481917599077490714),(513,487304290122605574295806762269036482232358),(514,66528171753532),(517,65289927079803932852248712),(519,13355924648407215857675),(521,8265010643115799937057),(522,32039633624114613744893962),(525,1040432131384664214),(528,35738154827808),(529,8080511632643037978650),(530,8486344547104082747565),(531,105563586494497),(534,7121253956603356496011),(535,199018786078797),(536,1630361895557636173),(537,267427390608980068933149515790),(539,8523238035801190350995),(546,123157450194977),(551,972895731307700371),(553,34760565381073707878440974),(557,113813011087375),(560,75264524642109965081100456),(566,824254950284402785),(567,7748326147773932134451),(570,32644945066126123295170586),(572,123709756547225),(574,6936809416135599331503817682403334),(575,9187514500331408580808),(578,123709622419609),(580,34458149440711615975153682),(581,1040428282691068039),(582,1121523314097250473),(583,53332421525578),(585,117112149532786),(586,13356523701925722153039),(589,120410684416114),(590,995415378779332723),(593,8892339555957071421473),(596,544997684231807063),(598,1085468127255666827),(601,12765664862997775097882),(602,1103501769634365555),(603,5755929149780317921335),(605,842269349062525062),(606,465519862336850895076083253388),(609,69521389070625237620080840),(611,126447528566823),(612,8855473083357954695207),(613,420),(614,50583642456090),(615,12618608887587232473170),(616,13651108588432176685106),(617,128657490829387),(618,1540279456911376406),(619,846825948315481241548315213846),(620,517972787999858726),(621,30239925518358),(622,126458401448087),(623,614088988509009120326826672262),(624,12987052816778924843040),(627,8486470658337264525426),(631,1837521980254511180),(635,1558296054712582170),(638,123155772538913),(639,4422102624257213091369524367876211),(642,1558295504352788506),(643,62129588371516),(645,123709488111761),(651,544998784414605372),(652,16174096433),(656,130872714015390714659561527),(659,53332488683552),(661,8121114712),(662,3691397142),(663,47832447205401),(664,8121122904),(666,12765583798203610046490),(667,72544072590571531473723507),(668,416),(672,517976086736068650),(673,777520040665260331767813251119),(675,65894057930196371574030368),(679,74962293200719306162569384),(680,869297544232173721),(682,130298302439483),(683,842269348055228449),(684,8892371088853662294161),(688,123709890822301),(689,424),(691,123160135155868),(692,36574286205931623916429337),(693,8597218666330316988586),(694,63778184716348),(695,9187460451637516640371),(696,69823804902845404135481366),(697,28110587807869520008265734),(698,1396218146784206886),(699,614091105900306089425457766568),(700,3506289),(702,114860719424482289627127837),(703,486438792501616669),(704,34760196392147388622708762),(707,436897546729029661),(708,579425459257975626493840007265),(710,3800385095994014294027),(711,1693489814769131633),(719,129208120270962),(721,15436898419),(722,15705333875),(724,111829918476949987696984103),(725,1121528814205984961),(727,517972787932479526),(729,67707483715237151939543073),(733,104580717454789898616406075),(735,63779258458189),(746,32989308665882),(747,8855491060922825105507),(752,6368825186185023938097789209231366),(753,63225878470678),(755,15101264072),(756,481918149437308975),(757,136904298438689),(759,508942495980576800),(762,517972787932512298),(768,8855301948767513993248),(770,8634089656273493123210),(778,136349643186265),(779,26391433527334),(780,129206508986507),(783,463901001410535438),(784,1121528813870309583),(785,53332421484570),(792,1657456619972001840),(795,1085495066498539680),(799,842273747645841542),(800,1013429777086955635),(801,11437373171306787553299),(802,1085473623807074457),(803,1441283835040317584),(806,1581110),(808,869293695874343065),(809,1085494515534741673),(811,70729281728434558066852000),(816,517946946456313882),(818,56826413324833400894414988),(821,66528037625944),(823,136355884990579),(824,16107962512),(825,136905372786861),(827,53332421574688),(828,1693419988130267224),(829,206716307144808),(830,206716307144792),(831,123708481151121),(832,12886179873),(833,792315780396442806751290949684),(834,123705796796561),(836,175934746869808),(837,9150666053128802877545),(838,544998783407841367),(839,208914994790492),(843,128657491705971),(844,208914457788476),(848,208914994790460),(849,75264192533156594436956275),(850,8043753311868605218931),(851,481935743771099215),(852,63779258589276),(853,9187564045425672847533),(854,6937153602761000305435512970862614),(855,8523377665534265466995),(856,59379802447931),(857,9187564045424532250829),(858,8892366571509669814440),(859,132504104607790),(860,1067481769178652810),(861,1693419988063019033),(862,8892393559568301957152),(863,544759209075239204665674637457),(864,4464621025927824416800),(865,517964540790104090),(866,9150670511638856605755),(867,216055242899462),(868,1121523315909517519),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,61481480574048798025138995563043119154),(873,8121024600),(874,277330306866150151540777033775),(875,123708950970510),(876,3547451),(877,35737282281489),(878,216057524879400),(880,126034796857422979273547858),(881,869298093652418713),(882,29319845736440270149992480),(883,3318039),(884,4243215057748501389391),(885,3514649),(886,132505044328562),(887,1396179110363324454),(888,155582103371782),(889,3318043),(890,8634112156672665083962),(891,9187564043225978699891),(892,85768014356507),(893,13208413748962376736809),(894,1013423729370464327),(895,162181455118376),(896,48384350666774),(897,34759015660898587941011482),(900,614088989948012807706387939480),(901,15235113075),(902,1693419988130127897),(904,9187514500331408662735),(905,132506721984657),(906,91277847448039477437923375),(908,3449191),(909,108861315211279),(910,3547439),(913,3186995),(915,14630527069),(916,3350835),(917,222656742391880),(918,3383607),(920,972895730300936330),(921,916150591327488634579128811570),(923,3547447),(924,3383611),(925,100616858042521),(926,1711427238203187229),(927,15100780697),(928,1711434386572542012),(929,4464621023177971605563),(931,175926222782493),(935,3547457),(936,175926223003696),(937,36574249204342789171839005),(938,569518312461471699435135221875),(939,7896138818633998917771),(940,65289410557456870878118033),(941,284754017687187866719820660761),(942,224306009833544),(943,1824024375511933004),(944,124829228345221518832894039),(945,8523413693780991590574),(946,13651113095330338922551),(947,8892393559566422908960),(948,1040455772025577647),(949,522468138672422944),(950,3514703),(951,15201202550773226414112),(952,34457559077345613054541842),(953,136902150955153),(954,175926222954528),(955,3383639),(956,4362469408),(957,12765664862997775466522),(958,9150638968851158327395),(959,3514711),(960,9187577559523358728417),(961,132506990272685),(962,74962293200719307370725518),(963,1499200),(964,3514715),(965,8892389088408227872910),(966,9150670556728431050952),(967,1053956123936522411),(969,1441218405574549536),(971,481935193209544730),(972,3514721),(973,1117025214175707245),(974,7084369463005371957271),(977,569518312498392242719450267763),(978,1612416773058781282),(979,4464630028177733287968),(980,11585073225236054728730),(981,1121528813870022824),(983,6125540256393235927987932551790632),(984,1441187618846146589),(985,58830449360938),(986,8043645160598039691296),(987,3481963),(988,1058442131310518414),(989,14020070494803673833564),(990,579425459663930110096941596806),(992,63779258589244),(993,62126769430560),(994,8634112159971199967296),(995,131957099659312),(996,111829918476942290041921591),(997,3449203),(998,11142315338119512449038),(1000,15100805213),(1002,1117015867521171488),(1003,1008903635055517729),(1004,517973337956999210),(1005,1585320401255989280),(1006,113811198722191),(1007,761196307687768200),(1008,104580717454789895864901658),(1009,11142315338119445266446),(1011,108202698242195238399959087),(1014,12765583798203610259485),(1015,7121289985399368458273),(1017,1040445325121503367),(1018,1085462629361762350),(1019,981904029939548275),(1020,72846414752956829064896679),(1021,206716307136616),(1022,486447589735653418),(1027,932350687727288353),(1033,121509928083654),(1039,111829881547431942942285874),(1045,9187514500331140137160),(1051,544998782937825309),(1052,3408064),(1055,1013431426086076558),(1057,123158188458017),(1058,1053928081825964123),(1060,12618554794363924963398),(1061,12885295136),(1062,8634112177563386011744),(1076,105563585642528),(1080,15034171485),(1081,869298093920878737),(1082,74962293200719308108980422),(1106,12618009843414642122777),(1113,1049465720663236750),(1118,136905372328105),(1119,8892344074404670046384),(1131,72544183090809514660061227),(1133,105563586428961),(1138,11142297321521979711530),(1143,981886983751221391),(1145,16711516313),(1146,113259563843727),(1147,67707963330606158870315041),(1149,131954281414705),(1150,64987289796530653948436616),(1151,113813010899089),(1153,3449209),(1154,3088705),(1158,119311441690777),(1161,74962293209726507833589975),(1169,1080970024246812769),(1170,16107307105),(1172,3481959),(1180,127008023109834),(1182,1053921485226066017),(1183,16174678125),(1185,13892804747),(1195,12765583798204147130397),(1196,11142671185715952746510),(1197,34456378341592113233592338),(1207,123709823656089),(1208,136904298930380),(1209,1044962122311065775),(1214,869297544030847121),(1215,1441187618846277664),(1218,3449143),(1226,3416379),(1228,102814874558598),(1230,75264118786712700272099528),(1233,3481903),(1237,3449175),(1243,1040432131183337622),(1244,3416445),(1245,106114617417881),(1252,8486470663288824971398),(1257,3416411),(1260,127008023109774),(1262,12550070355),(1263,113812742463627),(1270,106113677533263),(1271,1040432130981970062),(1278,128650578813027),(1282,842269899086766219),(1283,932347939015483531),(1285,118211795427475),(1287,3481969),(1288,123159933321309),(1289,8892371093803075444872),(1293,16174678121),(1300,118211392684167),(1305,1121528813870129327),(1309,123155772473377),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1315,1693419988130209817),(1316,16643956851),(1317,3416435),(1323,113810661818503),(1324,1666398390298755122),(1326,98967926202513),(1329,13208332681418425950255),(1336,103915594293390),(1337,96218677321870),(1338,224306882388040),(1339,3416427),(1342,16175136817),(1343,108208048433055081740124230),(1347,4464639043075850993704),(1349,118211594215559),(1350,1040455772629491847),(1354,132506856521949),(1360,123709890977992),(1363,909832687375204416),(1364,74962256293718159898493070),(1370,136904298913952),(1371,106115020226720),(1377,123709823656081),(1383,1121520016703504534),(1386,1630365194696540234),(1389,136905372786864),(1392,1040449725517127830),(1393,1558298803491651610),(1395,792729753094414482),(1396,1085494518957400233),(1410,13893189767),(1411,1035948325181448397),(1413,15101296729),(1416,1035945575932575944),(1418,136904298954967),(1423,1058472370632253645),(1426,127007485730951),(1432,1396151622304153638),(1434,1053962173465329862),(1437,13892698187),(1441,3911169165215450349574),(1448,127558852591655),(1450,1121528814071767261),(1457,136902151143596),(1458,16711688364),(1462,8486466158039527440518),(1467,1121528814138564769),(1469,968382784086392978),(1470,56826413423925238221193362),(1471,9664602191),(1473,33853944816845430664527916),(1484,127008761258150),(1486,1666456664482406450),(1492,198465338834984),(1493,132504104345705),(1497,63475173277808086433841299),(1498,123709823656093),(1499,1040455773166624934),(1500,1441214007528087593),(1507,132506856513737),(1509,121510733349021),(1510,8560329705972183711912),(1513,1121528812594921645),(1514,136903762043084),(1515,1121523315976560841),(1521,1121523315976298665),(1526,1612416766616059942),(1534,1044962122311327951),(1535,1035947225669820618),(1536,127008090284239),(1537,1666395090622799925),(1539,121510599155912),(1543,132506856521931),(1546,1121528814071611596),(1554,108207753172554966517997666),(1561,1040449725315375251),(1563,1121528812594897041),(1564,100067437764751),(1566,113812943519879),(1568,11806208973588639514641),(1572,8892366571509669814442),(1575,1121528812863561843),(1577,136905372786797),(1588,1013428126947156118),(1595,1747432393037717551),(1601,113812741644303),(1606,8486322025257252274310),(1607,8633913992245169733770),(1613,14020538893903931990076),(1618,113809252556943),(1620,106115557187752),(1623,1040448076048335047),(1624,129207314800782),(1625,93469629595694),(1626,13651113095330943262802),(1627,85771571437601),(1630,123708011389021),(1631,1794162),(1633,10469515325),(1641,517290349550164463064450039035320150122540),(1644,127008760782983),(1647,1085496166949920910),(1648,1121528813870399654),(1649,1414162722278776874),(1652,1049465171377447046),(1660,15034073201),(1662,16107962574),(1663,13825351777),(1664,16107815009),(1666,17531121683048928624328710),(1668,981870491076845706),(1673,8523413693231168536710),(1675,11745444009),(1676,127008760193063),(1685,968374537145409671),(1687,9187577554024525258919),(1693,56826413423925238221193367),(1695,842269348727054478),(1696,58337570675922776699854991),(1697,127558852501670),(1699,1013429776415981724),(1704,132503232192687),(1707,15101263905),(1709,128655344132265),(1710,1396146124410445865),(1712,132503232192657),(1714,123709555220625),(1717,9664471119),(1718,136905372336297),(1722,11585037196439035723823),(1727,981896331680506002),(1731,579425459774628592790361669766),(1732,136349643120727),(1733,891425031574052344718489354278),(1736,1117015867252736089),(1737,1711429987989159996),(1740,96768768655499),(1747,132504104632497),(1749,136902151078056),(1750,1925234),(1753,123158188392481),(1755,123709756276893),(1760,1058457524674879630),(1770,132506252083360),(1771,8892384588107202551974),(1779,9150666051479267508390),(1782,113262650990705),(1783,933978),(1788,106113677795356),(1791,842273747646120104),(1796,136904298823840),(1800,136904298946720),(1802,136904298463389),(1807,132506990272657),(1809,11585046203638290464813),(1810,8892109854235006476430),(1814,13872496536165609562177),(1816,7261399777570449922909246547361830),(1817,136904298438801),(1822,103916399558813),(1825,96768164479022),(1828,927827290380312637),(1829,108202661326189092844003375),(1830,136905372278929),(1831,1121528813869981841),(1833,932341341542989959),(1835,842269349196734606),(1836,83568722632727),(1837,824254950418817166),(1839,12618469225971206258775),(1843,7896044216647773003834),(1846,7637672708777528352904),(1848,66498483964537087903039633),(1849,4787193425973100968219013121548428),(1852,136900741759129),(1853,111829881506892948957519927),(1856,1824007880823758854),(1857,98967926169768),(1858,108203104088588605979025455),(1861,869298093987930257),(1893,72846414689906435691167920),(1897,136905372786737),(1899,9150598488137263218840),(1906,123708011323485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234007811102f5 0x1454019809d0672 0xaec0c88ab51086 0x282c61b8e78816f) (w 0x3c19c808c824b 0x15bc0e98e4d024a 0x210c28a8db30066 0x2dc15d8191156a)) (q (w 0x45c2f18850811b 0x23f4092c75501fe 0x23426183bb0072 0x36cc1d88033016e) (w 0x64455a88430a2a 0xcc092408d8576 0x27243ac87a2816f 0x2dc08880ef1416))) (q (q (w 0x14546d983b10066 0x39c205bc2bb1086 0x282c27183c101c2 0x29fa092c11101de) (w 0x138c27284b50786 0x16642658719026a 0x3c30c8e6d10c2 0xcc05b856f024a)) (q (w 0x145442f8db30762 0x2ad4429808d1086 0xd401782bb0322 0x3ec05d83c0816f) (w 0x7340c78d7f04b6 0xdc01c82e102ba 0x16cc0348e6d0182 0xec44218191001e)))) (q (q (q (w 0x139c09240bb9b66 0x23bc06041358222 0x1a4027805d05c2 0x45c0628850826f) (w 0x1a409b82e30322 0xce409a800f0176 0xd4019808d016e 0x217c4298db30762)) (q (w 0x64455a88430a2a 0xafa017c02f0576 0x16d4351408d80d2 0xd1435388610c16) (w 0x94406080a1136e 0x61418181cd05c2 0xdc23d80e101c6 0x64420584e309ca))) (q (q (w 0x444006802f0066 0x215c01a885b01de 0x4f420240a18576 0x28428a8867016f) (w 0x110421d8939013a 0xaec1e0885300e6 0x14fc0178a0b006a 0x2ee28987588143)) (q (w 0x14142fb84a70911 0x20e43c48a7709ee 0x1034223860d02d6 0x169c6d688610856) (w 0x216c0a280c7001a 0x26e406d400d90ae 0x31615d860d1072 0x5ac3c4853510b9))))) (q (q (q (q (w 0x340628447080e 0x30cc429885b10ce 0x61c2878515028a 0xf040508073024a) (w 0xaec0c884c10176 0xbc5058111006a 0xf4205400d81de 0x36cc28781ab18d2)) (q (w 0xcc15d8191001a 0x3615d820b0222 0x101443386f71a01 0x14fc429836f10ba) (w 0xd4600809d0d5e 0xaec42a8d57005e 0x286159884e807b 0xc0c0e640bb88ea))) (q (q (w 0x2f4060803704ae 0x6440c3804f11de 0x340078069006a 0x355c6d983b10066) (w 0x232027c03d0576 0x3c01a81910262 0xf46d98033001a 0xaec6ab83b1009e)) (q (w 0x36e01b87de811b 0xb8412f837f0181 0xf641e080db039a 0xbc0c8808d09ca) (w 0xcc006800f00d2 0x3ec07c803d1b66 0xaec6ab83b1009e 0xf0412d8e72811b)))) (q (q (q (w 0x30401b8039039a 0x23447b88ef017a 0xf402780f901f6 0xec46d9800f00d2) (w 0xcc15d81911aae 0x8ea01cc00d006a 0x64447b818f11de 0x27201ecdb30762)) (q (w 0x14fc6038939016e 0x214c289802f007a 0x1a428a8867006a 0xec4019800d001e) (w 0xaec01c850f1b66 0x13e29f8740807b 0x26e4027815d0d7d 0x36cc1d881911072))) (q (q (w 0x18341438432809f 0x36b422386bf10c2 0x215c427804f013a 0x16cc02c808b11de) (w 0xd442d885300fe 0x219c28485130782 0x3400780690a2a 0x143c6d983b10066)) (q (w 0xf41b382bb0072 0x183405d862480b3 0x21840a28447081a 0x2746d6805d00a6) (w 0x36cc1d8806910b6 0x111a02ec2bb10ae 0x36cc1d8806900a6 0x14c0c0804e80a7)))))) (q (q (q (q (q (w 0x4ec12b805d018a 0x1644ec80bd0182 0x219c034803d06ce 0x214c42d800f0782) (w 0x144c28a83b11b66 0x3401c850f0a12 0xd401982bb0322 0x3615d80ed005e)) (q (w 0xbe07c838b0309 0x215c03f840d075d 0x2184030806f0786 0x1a4c42d856516f6) (w 0x3ec5be8695022e 0x56c117818b030a 0x1c41c68665001e 0x3401981910396))) (q (q (w 0xaec6d983b11086 0xdc0c887de806b 0xbc6d98035039a 0x3442183b102b6) (w 0x73201cc2bb0322 0x3c0ab802f01b6 0x3401981910072 0xaec6d983b11086)) (q (w 0xb94079402f806a 0x1d6401b83c1039a 0x23f40ab811101de 0x1a4039800f121a) (w 0xec46d98035005e 0xcc15d81911086 0xb0c33d400d801a 0x3605f800c805f)))) (q (q (q (w 0x18ea012c025109d 0x5dc3d44033807e 0x1bac4ca812d02ea 0xd618687350e5e) (w 0x4e00980150b5d 0xde02380490f65 0x210444d85871189 0xf6153884e8073)) (q (w 0x213a027c229109d 0x123442740538236 0x1761b787a680b3 0x88a037c2d90fb5) (w 0x1c629385310d3a 0x1dfc09183ed07a1 0x216a045c16b0a4e 0x216442f88570dd2))) (q (q (w 0x2de11c86ac811b 0x71a05dc45115a9 0x213a05ec0630546 0x28cc42740bf917a) (w 0x1cac7408622818b 0x292c73d859b0f3e 0x1b0443140db8a72 0x1b2076c85510ce)) (q (w 0xa9c212406d90e2 0x3e663b877881e7 0x216c430848304fd 0x141a07dc85913fa) (w 0x44642a887106de 0x45e26f82eb136d 0xc4a08dc8fb049d 0xa0442741258dfe))))) (q (q (q (q (w 0x9cc46b8270825b 0x7c420d81428263 0x34e0698858826b 0x7c419783b50e75) (w 0x36b408b800e826f 0x7c46cc848b04fa 0x4e442c41178566 0x4ee72f84568273)) (q (w 0x3a09ec8131669 0x1d9a0aec0ad13be 0x2cd42c5843d09d2 0x1f8a0bac13d08ae) (w 0x170c22f81cf00fe 0x25fc482867882ef 0x18ec31a82870b8a 0x146433c417b8cb6))) (q (q (w 0x1fac3a7890312fe 0x5ec30686a10fe2 0x10120bdc65b06de 0x5ec274858b0a7e) (w 0xf7408c815c8303 0x57639f87088233 0x24c1598e250725 0x169430389ee830b)) (q (w 0x62e47f81f90126 0x13a42788c0110b1 0xada0cec6c1031f 0x16c034811f0606) (w 0x323c4f7813514ba 0x16e04981f10506 0x1d02034c1f9109d 0x213a0d5c53f06de)))) (q (q (q (w 0x124423741c78ed2 0xd9c03983c10bd2 0x5dc0c4818707aa 0xfbc3f2871d0356) (w 0x16c087884f0216 0x214c00681910b4a 0x56442180ef10c2 0x7dc6d98b25001e)) (q (w 0x45c42740ef8762 0x824482867a822f 0x626274876e830f 0x213a0d5ca29000d) (w 0x9242fc41f98b12 0x99c3ec420b8436 0x18ec2e2860d09b2 0x82210dc2870c7a))) (q (q (w 0x2c2c0bd4229868e 0x6061b7818082f7 0x213a056c0ad109d 0x337c3c2408f811e) (w 0x1c04b81aa845f 0xbe333802e8477 0xeb20a4c3230291 0x396c0e642518536)) (q (w 0x144462742578f72 0x9ce21f818c84b7 0x1c2213ececb08ad 0x1694106427f8362) (w 0x1f34430420d80c6 0x2b0c28d8aa08503 0x1674105429b9aca 0xa9e0ed83148417))))))) (q (q (q (q (q (q (w 0xace00684a910b1 0xade16883730bd1 0x3b5a15cc2d5197d 0x164c708859107fe) (w 0x9fa15dc479057a 0x9fe1c1873f0602 0x4f441f845517fd 0x4f615e85930b22)) (q (w 0xaf64dd87730fa9 0xd44438862d0d31 0x42c3f2861f0426 0x1b1c36f42bf90be) (w 0x460088087810e 0x18ec30688710d31 0xafc143835110c6 0x213c008861f0426))) (q (q (w 0xecc42d8151057a 0x1124064885310be 0xafe051810b0fca 0x217c15e82a7109d) (w 0xecc15f83ef0e6e 0x39ea15fc8530d22 0x1b42161c1091686 0xb0c42c8ae10326)) (q (w 0x64e16a85a701fe 0x53c0a882bd061a 0xa74348885b0766 0x1cdc03185f1057e) (w 0x214c26587cb07de 0x24c157823c857f 0x10c0648010847b 0x76c109831505a3)))) (q (q (q (w 0x8f416cc84f043e 0x1124051885303ee 0xb62170c85f10c2 0x217c17083b3057a) (w 0x28c42983ef0e6e 0xb6615f88610892 0x1b2c150804900f9 0x338c36e81c50e3e)) (q (w 0x7641878d75048e 0xb444ac87e303fe 0x1c7422483a30192 0x14e453b83ef0db2) (w 0x1f6427821f0146 0x214c064c2b90a59 0x214c0fb823d00fa 0x2edc42c407d90c2))) (q (q (w 0xb72001c5a50006 0x714001859d0c5a 0x1e7c39082470542 0x7641878e811aea) (w 0x25643f181ff039e 0x1c7422483a305a2 0x14e453b83ef0db2 0xe42785a710c2)) (q (w 0x4bc16a879f0415 0x7fc0ec852d1d02 0xfbc38e89590fc6 0x213c0a8853914ee) (w 0x82e0ec8314825f 0x213c001812f010e 0xecc0a78151057a 0xb642d3807d10b6))))) (q (q (q (q (w 0xfbc39b82bf10c2 0xe22480a310a6 0x1ee455b82070399 0x1f604982af0506) (w 0x105403f821d0425 0xfcc20384a508ba 0x21c457187db099a 0x1e643c4844910be)) (q (w 0x188c42985f102d6 0xc348885b10ba 0x2162043c07d109e 0x64c063810703fa) (w 0xad410e830d01fe 0x1f44278087053a 0x1f2c1f7873700c6 0x216c42985f10996))) (q (q (w 0xd6203ec0030d22 0x108a043c60d0b56 0x8f442788610006 0x10b2097c07d03ee) (w 0x8f44398d5b0606 0x1f8a049c84f0126 0x1d7403f86cf03a2 0x101c1f984a508ba)) (q (w 0x2b8c3ed8377099a 0x10040b782cd10e2 0x214c42e885b0c46 0x1c740b587990f12) (w 0x4bc049886107de 0xbb2001c07d0006 0x30941588dd704f6 0x1c640318925067a)))) (q (q (q (w 0x292442f884f0996 0x1f2c42f85990c96 0x26ec40e407d8996 0x29241188a47106a) (w 0x834492412f90ce 0x1f4c427807d025e 0xb54430885d0216 0x1664268407d90a6)) (q (w 0x202bc85f00ae 0x17ec296869f09c2 0x1b9c37981530092 0x296452381c5019e) (w 0x1e644338a491aba 0x42c3e9873702d6 0x14e453b84cb0f96 0xddc1bc82b7043e))) (q (q (w 0xfbc36c82d51aea 0x834338400190a6 0x1f46ba80570002 0x1f2c1f786d905aa) (w 0x149429c8a770996 0x6430885d10a6 0x12638a80ab0425 0x1e6429384e10271)) (q (w 0x465f407d82d6 0x2492000c0030d22 0x213c1b383b70562 0x465f81fb0cc2) (w 0x214c42e869110c2 0x2adc13540018006 0x4bc23b88630562 0x214c08587d3109e)))))) (q (q (q (q (q (w 0x76c37740ab900a 0x81e429885f0327 0x14b4275810901b5 0x81c2d38c0110b2) (w 0x2ac3ed84e908e6 0x1cdc0b5879905aa 0x216c42e885307de 0x17c400188050002)) (q (w 0xac414740ab9b5a 0x213c0a68925106a 0xfbc36c816b0f12 0x2174429810b0fca) (w 0x12206dc86110b6 0x5244334049843e 0x13a4024885f00fa 0x36c43887db124a))) (q (q (w 0x201405588610d2e 0x1e64429885d10b6 0xc1f7871d02d6 0x303c22b40018002) (w 0x223453185c50786 0x2142001c6f50376 0x33f4000c0630002 0x20d4322881c8157)) (q (w 0x219c5248231148e 0x2d9206dc3290fa6 0x1dcc41a40bd817a 0x1b643f288050afa) (w 0x42c06d84690f12 0x216c42b816b07de 0x1a44055885d10a6 0xd3442c41498002)))) (q (q (q (w 0x29641fa847b0377 0xfbc39b82d50cb6 0x36aa103c4cb0f96 0x87619e85db0c6e) (w 0x4ce2de81331bcd 0x8c642782b10cad 0x36e42980db10b9 0xedc31e83d716c9)) (q (w 0x35d211ec0630562 0xb5411e884f00ae 0x1f2c53b80db10a6 0xfbc26585390db2) (w 0x87406d423d90c2 0x2ae0558149047a 0x1f2c16a80570bd1 0x15e29c8a770996))) (q (q (w 0x219a06dc0ab1b59 0x20143b8877309c2 0xfcc23484a5029e 0x19dc2dd81d70442) (w 0x118c65f885b0e4e 0x215c0b587890f32 0x406d885d10a6 0x1052000c64d0156)) (q (w 0x188c238804b0902 0x1be43f68957056a 0x248c0b58789106a 0x214c2f884490002) (w 0x12e42d886310ba 0x12a055c92310b9 0x154c39e404b8d22 0x36c055883481b7))))) (q (q (q (q (w 0x217408587e506b2 0x12e025800110a6 0x33f2055c60f01b5 0x37e2025cdad0096) (w 0x42c3f286710156 0x2184000885310c6 0x36a025c85d0096 0xb040d68835127e)) (q (w 0x219c30a852a8157 0x40258b770293 0xde43488166835b 0x214c0d681a9106a) (w 0x1f620d6cdad0002 0x35b41768215034e 0x213c32582b1025e 0x18c02b89fd05aa))) (q (q (w 0x1f4c1f786d910be 0x4be26587cb0216 0x69e41a814d1bdd 0x214c43080010352) (w 0xfbc36c816b0f12 0x8760d6810b0fca 0xcf442786b70d69 0x32fc3ea8049047b)) (q (w 0xfbc38e8063100a 0x2184429812f043a 0x2ac0d6885f0096 0x4429810b0fca) (w 0x18c62440498096 0x85410f884f0562 0x6cc30a832a8157 0x32fa097cd6b0582)))) (q (q (q (w 0x154c41a81a90292 0x4433807d10e2 0x369c56d407d8092 0x12403e8149866e) (w 0x4bc433407d8096 0x403e88570292 0x19ea000c04b0092 0xb5432d86ef0b52)) (q (w 0x6000885c8093 0x179a025c4f90209 0x45203ec50d0306 0x36b4082c10b0fa6) (w 0x27f45248764822b 0x1f2c097c85310be 0x6a665f81838996 0x6c42c984e90cd5))) (q (q (w 0x218442d814d106a 0x214c431885f10ce 0xfbc36c816b0f12 0x6a60d4810b0fca) (w 0x264285851d03cd 0x11ac2c88593100a 0x217c433885713da 0x6a20d6c06310c6)) (q (w 0x36b208ac001022a 0xde4348821d82ce 0xe0c41a4247906a 0x1a4442d857d04d7) (w 0x15e43c488531b5a 0x42c3f283ef0db2 0xde410e428390c6 0x1f4439e421d906a)))))))) (q (q (q (q (q (q (q (w 0xa3e1ac8383106a 0x198456a838f0c9d 0x132c3e589fd05aa 0x32fc430853914ee) (w 0xde439e885b0a7e 0xa3c0d88835029a 0x218c42f886106b2 0x1b640b5878910a6)) (q (w 0xa0c08587e507de 0x45600081150507 0x36b2147c2871ba9 0x1cdc3e987cb0092) (w 0x219c1f7810b0996 0x4f2024c85310be 0x6c40d3413d8576 0x5ac3c48853027a))) (q (q (w 0x1f941f786d910c2 0x132c3e5812f0216 0x79c04e8bb4834f 0x216c0a688350e7e) (w 0x4bc0d38857197e 0x1e2436c87e50f96 0x5ac1f7810b0996 0x214c42f886710c2)) (q (w 0x4024809d80c6 0x351c04c4049822a 0x26670a85911c22 0x2640d8824710a5) (w 0x91e3598e08834f 0x11fc2c585e51529 0x2ac1a942a18e22 0xfbc36c886105aa)))) (q (q (q (w 0x32fc429883506f2 0x1f9441a814d10b6 0x42c0d887890db2 0x218404c816b07de) (w 0x124055c1a710a6 0x20d2024c001022a 0x164429f855b03aa 0x216208ac8531b5a)) (q (w 0x1cfc180881d0ad2 0x292408a885b096e 0x4566d6886710a6 0x5fc6c480350eb5) (w 0x2074429806310b2 0xd40f58dec806b 0x20d4348885b0766 0x36b408a81b70362))) (q (q (w 0x218c42980490002 0x13a42958cbe806b 0x2c408141158b26 0x4544334103909e) (w 0x1cfc18083de822b 0x216c0d3c14d106a 0x1b6408587e5022a 0x21840b5878907de)) (q (w 0x4e208ac85310ce 0x32fa09cc5310e1a 0x42c3e981391492 0x219c08a81b7103a) (w 0x1bbc0e781328273 0x4e40818cbf0b4a 0xfbc39b871d10a6 0x216a081c1150372))))) (q (q (q (q (w 0x6c441a8103029a 0x1e2436c87e5022a 0x21840b583ef0216 0x1240008853006a) (w 0x4ce11a884e806b 0x213a09cc1ef109d 0x7cc4274097812e 0x7be156884e83ab)) (q (w 0x213a0f9c233109d 0x9ec42741f183e2 0x8d613c884e8467 0x213a04ac095109d) (w 0x7a4427427784ee 0x9e6155884e83d3 0x213a13dc2a5109d 0xa8c427427584ea))) (q (q (w 0xa96503884e8547 0x213a155c757109d 0x29cc42742ad94e2 0xac61328bcc855f) (w 0x213a15acc8d109d 0x34fc42742b78f06 0xaee6a8884e8573 0x213a15ecae7109d)) (q (w 0x34ac42742bf9a2e 0xb366a0884e8583 0x213a168c8ff109d 0x27bc42742d98fba) (w 0xb8e4b9884e85c3 0x213a173c26508c1 0x394c427424d849a 0xc0672d884e85ff)))) (q (q (q (w 0x213a184ce57109d 0x92c427415582aa 0xc366e0884e8497 0x372187c4ad109d) (w 0x104c42740dd84ca 0xcbe5f1884e8647 0x213a19dc3e3109d 0x1e4427434587d6)) (q (w 0xd1e3c5884e80f3 0x1e3a1a6c56b109d 0x26dc427435184ca 0x2d605a884e86a7) (w 0x213a176c2ed109d 0x1fcc427435f8ca6 0x7960f2884e86e7 0x213a1bac2650ec5))) (q (q (w 0x724427437f940a 0x8de11b884e8393 0x213a162c2c5109d 0x10dc42740fd81fa) (w 0xe4e290884e871f 0x213a1cfc46d109d 0x194442743a38976 0xece554884e875f)) (q (w 0x213a183c307109d 0x3cc42743b5951a 0xeee727884e81e7 0x213a115c22b109d) (w 0x844427434b8696 0xf464dd884e8423 0x213a0dec1bd109d 0x201c42743d38aae)))))) (q (q (q (q (q (w 0x39e13280e687ab 0x213a132c3c5109d 0x50c42743c58ab2 0xf5e3f7884e8287) (w 0x213a1ecc7d7109d 0x95c42743cd879a 0x4d609a884e84af 0x213a09bc137109d)) (q (w 0x62c42740bd817a 0x46608c884e8317 0x213a11dc23b109d 0x387c4274185830a) (w 0x16e02d884e87b7 0x1f221f0c00d10b1 0x1f2c6d683e39492 0xf84348885b0996))) (q (q (w 0x2f21f4c8530002 0xfbc39b885f0326 0x2f66d683e910a6 0x217c42e84a910c5) (w 0x64e433800107c2 0x21740c880930945 0x337c583878c87d3 0xfa40ed87e300fe)) (q (w 0x1c74430885f001a 0x442980bd07de 0x97c15b43eb8326 0x21740c8823107ae) (w 0xddc53a86988463 0x173c52186cd0492 0x1f9c2c68ce30b9a 0x424118821f0e2a)))) (q (q (q (w 0x133c0f381b50196 0x3403183eb10ae 0x42c3f2886110be 0x26ac1f786d90e3a) (w 0x214c05e84cb0e32 0xf8442e886709e2 0x33a20dac1930002 0x9f438980c30042)) (q (w 0xa1c03f80a7100a 0xfa40ed87150fc6 0x218442f800d0322 0x214c05e83ef0e3a) (w 0x860da81930002 0x8c4232808308f9 0x79c23183c70792 0x8442b8263081a))) (q (q (w 0x13c40c981b510b6 0x2174006806310ce 0x132c4d5886110be 0x41f0816b0eda) (w 0x24c1374021817a 0x15c65f40838322 0xa9a02bc86110a6 0x183c2fd80450022)) (q (w 0x1c543f18643052a 0x112404181db043e 0x1cdc38e886110be 0x2f429c8a7707de) (w 0x8400083e110a6 0x21744318cff10c6 0xe6c35c845c8107 0x1fc66f863b00ae))))) (q (q (q (q (w 0x76c38a87e3050e 0x218442f800d07d2 0x214c05e83ef0e3a 0x207202bc0830002) (w 0x98c4528083867e 0x132c4d5802100ae 0x8600083e110ba 0x14aa02bcbab0da5)) (q (w 0xc8a049c3e109e2 0xcfc5b284fd0722 0x217404980a790ce 0x20d2049cdad0002) (w 0x216c1ef814d07a2 0x1f94278852b197e 0x274c1f786d90216 0x3442980a70a72))) (q (q (w 0x2174430800107c2 0x1f2c16140938126 0x132c2968151029e 0x216c4388483099a) (w 0x169c00083e10d22 0x36b442982d50be2 0x14ac43340a78042 0x30e43384f1017b)) (q (w 0x32fc0a7c3e110ba 0xddc6c941518002 0x2bc054419399a6 0x64c4318057100a) (w 0x13c40a7815110e2 0x214c01085a710ce 0x1f943df886110ba 0x29dc1f7871d0216)))) (q (q (q (w 0xf8405380930a72 0x1dcc49240018002 0x36c2cb883501ba 0x2174031808705ba) (w 0x42c3f2885310c2 0x29c049853914ee 0x167a000c0210002 0x2142010c5971cf6)) (q (w 0x322000c0630002 0x384442c81b71cb2 0x214c00081030d92 0x83405e40578d22) (w 0x2a842c584e9197e 0x43488057178e 0x872043c04900af 0x7ac42c83e30706))) (q (q (w 0x132c3e5885310b6 0x21c02480011b5a 0x1e2436c814c8093 0x5ac1f788350fca) (w 0x218442d827f0216 0x4024808710a6 0x15f413583e28093 0x1f2c348829d10b6)) (q (w 0x132c3f287890db2 0x214c085816b07de 0x17c402483e10002 0x4f414181a8810f) (w 0xe0c43340938002 0x216c0a681a7106a 0x214c430809300ae 0x1e2408587e50322))))))) (q (q (q (q (q (q (w 0x21c1f786d902d6 0x6ea024c0490002 0x11ec23c881d0a5e 0xb541038a5910b6) (w 0x132c39b87cb1b5a 0x214c000886707de 0x21e055828280af 0x4049c29b16fd)) (q (w 0x385410e40a790c6 0x12442b8853014e 0x218c4f680570002 0xb9a053c04910ae) (w 0x1e040628659173a 0x36b416a833d014e 0x15c26587cb010e 0x15e000806310a6))) (q (q (w 0x402b809d0351 0xd40c88114810f 0xe4a01ac0570002 0x1cdc37783710d6e) (w 0x6c441a8379197e 0x2a841f788610b22 0x15c0008035178e 0x20d204ec853010e)) (q (w 0x1ac42d814d176a 0x1e2408587e510c2 0x2741f786d902d6 0x15c01a8bc710a6) (w 0x20d201ac0870002 0x216c269857f1c2a 0x27b41ac88630126 0x124429885710c6)))) (q (q (q (w 0x12601a800100ae 0x402481490155 0x60318851006a 0x214c1b782b30445) (w 0xf8201ac00110aa 0x216c438876b02fa 0x155431c404986de 0xa1c71685c50b06)) (q (w 0x88c07587d307c2 0xdbc01a88630216 0x2174433885f10aa 0x2eca01ac00110a6) (w 0xbc442940578936 0x1a0a043c00110aa 0x1f4c3a1802f086a 0x13b427a89b90e8a))) (q (q (w 0x217c33588390216 0x3aa049c85506de 0x218c1b78191051e 0x21c1f088550126) (w 0x219c0008853006a 0x2760008854806b 0x218a053c0010c01 0x29e053809d0bde)) (q (w 0x854203860d0c15 0x21c41cb848f0d62 0x216c241885510ba 0x1a44054c2d507c2) (w 0x21c2d1800110a6 0x15bc0e98b148157 0x17ac0b340af8a1a 0x38540b340bd86de))))) (q (q (q (q (w 0x2ac429869106de 0x21c0c8809d006a 0x55431d40ab9b5a 0x18f2062c61b0832) (w 0x1ce471140c984ee 0x3412340db9706 0x1bc40a940eb8322 0x17541aa81070212)) (q (w 0x40e1f786d90a5a 0x4564468e4b1109 0x207209ec25b1055 0x13c407641498e7e) (w 0x22a076c86710ba 0xbc442a408b89e2 0xda40ff8124829b 0x88c3bc86ef06d6))) (q (q (w 0x49616a83ef0e6e 0x1b1c36e836b06a9 0x197c2ba81e10e0a 0x1cdc08481070ba6) (w 0x14b43698531132a 0xb54000883907de 0x219c524804882a3 0x292c2628a588093)) (q (w 0xf8441c852d02a2 0x214c16a800110aa 0x2ac2d3886710c6 0x1a440244151810e) (w 0x10e406d404990aa 0x1dac3a284ab0a06 0xb1c1b7805d0452 0x17c439f881d1492)))) (q (q (q (w 0x36e16a88670c52 0x1c3c18981c1044d 0x2cc400b86cb0e0e 0x52c0a3872d0e72) (w 0x1ec41ab87030e8a 0x17c406d883506da 0x3b5a00bc2d50b4e 0x340c8819f068a)) (q (w 0x1cfc34288da81b7 0x5c0c8814781b6 0x2ac42988550092 0x1d4200bc1510002) (w 0x1d3c39b86d90a86 0x76418b404986de 0x1241f7414b8212 0x214c00b809d02a3))) (q (q (w 0x8442d40179b5a 0x132c3e583e10152 0x21c42980ab0002 0x17ac1ea40218d22) (w 0x1a4405e809c8153 0x21c00b802110a6 0xb4440440179b5a 0x8656a8477080e)) (q (w 0x2b54055c2531675 0x21541b78102817b 0x132c3e585991cf6 0xec40b683e105aa) (w 0x21c430885f10a6 0x9020a9c0170002 0x175c46e415586f6 0x226c1ce88a082cf)))))) (q (q (q (q (q (w 0x5f644f88a3112e 0x5c00080a9025d 0x77c2e485728327 0x16b43308d930812) (w 0x103c1b78ad50b5e 0x1664327885704c6 0x29dc38c810b0fca 0x1f2c16a83e10a72)) (q (w 0x218442f88630996 0x1f2c0a9819310aa 0x5c04388530996 0x18ac16e41938002) (w 0x22843e281ed0e2a 0x220c185889f1146 0x1c641f7871d0002 0x5c29c8a770996))) (q (q (w 0x116444241a78326 0xf0c203845100fe 0x76c5318ad50262 0x223437a888f1122) (w 0x132c38c83ef0e3a 0x64c00b853914ee 0x64c0d38049034e 0x49404e413187de)) (q (w 0x49609885a710a6 0xf8408185250221 0xb541b783b102da 0x4430809d10c6) (w 0x40e0928853002e 0x2184431836f1935 0x6444298103013a 0x5c08587e5024a)))) (q (q (q (w 0x290a053c0a70207 0xda41b5810703a2 0x17a402185e304da 0x2184140821f03f6) (w 0x1cdc16a814b0e3a 0xa4c1f0801707de 0x40c04e885310c6 0x32fc26940a7814e)) (q (w 0x218465f81108207 0x5c05388530002 0x174436940a790c6 0x2a1c218875f0eba) (w 0x1f041e781c5095e 0xbc6c985a7052e 0x24c3448bb906de 0x219c42a886310c2))) (q (q (w 0x20e44dc8a7710a6 0x42c3e987450002 0x17ac00b808707c2 0x21c05380010d02) (w 0x24e084820a805f 0x2392053cba90bb1 0x1de2083c2190512 0x5c0c141119da6)) (q (w 0x85449f87d8824b 0x1de41438d6d05da 0x8546b682ec8263 0x21541278397050e) (w 0x49442982d50616 0x100a0a5c001005e 0x1d14104877906f6 0x41c26587190216))))) (q (q (q (q (w 0x1bd444681db020f 0x18a4000888f1106 0x5c1f7871d005e 0x12602488548307) (w 0x49433a814b0306 0x4ba092c00107de 0x1f2c0a98099002e 0x4be0a581910996)) (q (w 0xc2c37a80030229 0x5c2658719005e 0x12409283e1025e 0xe00083ef025e) (w 0x303a024c03d17a5 0x117c22e83c317da 0x3040398626822b 0xf1c31d807f04c2))) (q (q (w 0x215c65f885b081a 0x36cc42f81850142 0x21841f081910d02 0xc017830b0002) (w 0x42001c087002e 0x31dc0218315010a 0x76c109816f05a6 0xdbc04d839719c6)) (q (w 0x1cdc6d9885f0146 0xc10f83ef0db2 0x4430809d10a6 0xd2001c087002e) (w 0x64400086811c2a 0x3752001c003010e 0x286c71640118142 0xa1c1f0810b0fa6)))) (q (q (q (w 0x1ce39f88da8087 0x51c42e408581b6 0xc43386890086 0xbc08587450002) (w 0x10e04e80870322 0x1782051c37d041d 0x1e842ce80370126 0xa24146816f0d9e)) (q (w 0x54404d836f19c6 0xc2d38853043e 0xf841f786d90e6e 0x5c430809d0086) (w 0x303c5534037810e 0x28461c880b08d2 0xc2c2d28ce115b6 0x32fc3da40438bb6))) (q (q (w 0x227456d830709d2 0xbc00180370086 0x10e000889d002e 0x10c049c3bb1b65) (w 0xdc001802f0002 0xf0c5a883148087 0x147c42c879d09aa 0xc1c5aa8b1509d2)) (q (w 0x176c18580430c7a 0xfbc39b8003006e 0xbc000816b0efe 0x314c16e4043802e) (w 0x10c06e85970137 0x220c450853914ee 0x5c017830b0002 0x444021c0370006))))))))) (q (q (q (q (q (q (q (q (w 0x27601b8003005e 0x272060c41708b9 0xdc00180010126 0x358456d4093805e) (w 0x68c0d283391012 0xbc02180011116 0x26c04e80370006 0x165c430853914ee)) (q (w 0xbc185809301ba 0x10e01b8003002e 0x1642049c2870ef1 0x10c04e819116aa) (w 0xbc0018017006e 0x176c3fc8ada8007 0x1dc2868264802f 0x1b4429402f8b4a))) (q (q (w 0xde000886310aa 0x7e442e40438d22 0x1b6001885110ce 0x67442e40778086) (w 0x4431886710aa 0xc428407780ee 0x222c37a80208137 0x14e453b888f1122)) (q (w 0x860218001029a 0xda021c22b03c9 0x19c2010c021197e 0xc9c741403784a6) (w 0x7c419882e11c86 0x1dc010809b006e 0x194044885c8043 0xde010800310a2)))) (q (q (q (w 0x210c129832504ad 0x214400080779b66 0x732044c0030042 0x854096832507b2) (w 0x94c22e84070bea 0x2766d9884310be 0xf64096805f08bd 0x27465f8327039a)) (q (w 0xdc6d982530602 0x34000808910c2 0xc010885100ca 0x36cc02d83b0806f) (w 0x214403b800d0322 0xdc02fc0010006 0xa1c42540218042 0xde000845d061a))) (q (q (w 0x94c429811b10a9 0x163a01bc001006e 0x218c044c3290fa6 0xdc00088530152) (w 0x3a01bcdad0042 0x23ec31840db8682 0x1b5a088c8630b8e 0x42c3df811104a6)) (q (w 0x644054886710be 0x401b80870223 0x169403440378042 0x19240d087ce8237) (w 0x292424188fb0b2e 0x1a4442d818b00d2 0x442980a91b5a 0x21443c383e10042))))) (q (q (q (q (w 0x8601b8003010e 0x1a043a7805b0c8d 0x340c8800107de 0xdc001808710a2) (w 0x32c442d40218042 0x216404b84f10cee 0x219c04d823b000e 0x5ec29f876a806f)) (q (w 0xdc42e8a4906de 0x4433885510a6 0xc9c1a340378042 0x26c010833100b7) (w 0x2f5422783c0824b 0x1cec733412f84b6 0x101c2ff86e5056e 0x51e34888890a8a))) (q (q (w 0x51c5ff8c4f1621 0x3c09788590906 0x222c4448125012a 0x1a4419880c5004e) (w 0x49604d8021006e 0x26c010812f05b1 0x2074279806e828f 0x216442a885b0666)) (q (w 0x1a440628001028e 0x26c01b833100b6 0x1be42e81250042 0x25c47048c4f03e9) (w 0xcc402d825300de 0x840008037018a 0x60442940378136 0x4433806d10aa)))) (q (q (q (w 0x2db202dc0370042 0x7dc0078cdf025e 0x2b4010805b0d2e 0x1a5c060809b006e) (w 0x2f2c07b406f806e 0x65a060c3bd02b2 0x217440e883509e6 0x4bc0df88590182)) (q (w 0x7dc0008c150666 0xefc02480a48183 0x1bc12982d90182 0x16c01b86970662) (w 0x1a5c150809b0042 0xde010803700b6 0x1bb465f83410099 0x1084117828705b2))) (q (q (w 0x2154429836f1b5a 0x26c01080370002 0x73401e8042809b 0x1ef2021c021061e) (w 0x124c0b8405b81b6 0x12405f81cc80df 0x1be19382eb00de 0xc9c021805b05b2)) (q (w 0x1340138dad197e 0xde04d8021006e 0x13a429f858b10e1 0x1a441b7805d0ed6) (w 0x1e1c43388531492 0xdbc0c3404d8136 0xb8c2e287871492 0xdc04d804d0b4a)))))) (q (q (q (q (q (w 0x1aaa026c85310ce 0x33840e685a5007a 0x134193833100b7 0x26c01b81f10042) (w 0x21741e18174809b 0x44c6c487db09aa 0x3c175835301fe 0x216c4338dad0f0e)) (q (w 0x4d4192811e80bb 0x1e6402e80950086 0xb1c3a2874d0eee 0x2164056878710a6) (w 0x1346d68cbf0232 0xe0401b809b0042 0xde010809b006e 0x67a026c0650509))) (q (q (w 0x442c98b1f090a 0x6444338855009a 0x1474035405d801a 0x442c98591033e) (w 0x17403680ad90aa 0xdc42881910042 0x1da02ec0010006 0x1b63c383c5010a)) (q (w 0x17c035c06b0b21 0x7c403685a51732 0x644010800100ba 0x1b6001803710a2) (w 0x218203bc0eb00ed 0x403b80a9013a 0x214403683310042 0x16a03bc003006e)))) (q (q (q (w 0xcc403b81f1064e 0xc428802100da 0x1ae5e3806a80b7 0x16c6d6819100be) (w 0x176010803700ba 0x2a402f806f001d 0x9c6d683270086 0xdc428805b00ba)) (q (w 0x8600180010042 0x218c6d6808910a5 0xa4c2e38630806f 0x218c433885510be) (w 0x8401b810b0f7e 0x34c40240378002 0x1cfc40e86db024e 0x42c000885510ce))) (q (q (w 0xa4405c88048087 0xdb40ca83ab103a 0x214c0108043106a 0x4085874510aa) (w 0x138434887268087 0x1e6443381ab10b2 0x2174001885102d6 0x201202dc0370086)) (q (w 0x214c02d80911882 0x1c085874510aa 0xdc010804310ba 0x4001885110ce) (w 0x101c3cd85fa80b7 0x20e453b8c3d160a 0xdc021885d000e 0x87c001885110ce))))) (q (q (q (q (w 0x214c010805b10c2 0x244073405d8002 0x1c02d805d00fe 0xfbc38e804310ba) (w 0x84001885110ce 0x1b1202dc0370002 0x1342c98b1f090a 0x4433885310aa)) (q (w 0x341f08191006e 0x176001805b10a2 0x1b5c6ea807f04a9 0x219c4298861009a) (w 0xfbc38e8191006e 0x16c428802100ba 0x1f0c43140378006 0x63c0388854809b))) (q (q (w 0x16e0008867006e 0x13402d804310b9 0x10e00088550042 0x29241b787610729) (w 0x1a440c7885b0e4e 0x2154429886710ba 0xdc6d6804307c2 0x1f943a0404d8002)) (q (w 0x216c29f836f0ec2 0x164c348859109d2 0x214c4338dad009a 0xf840c8800110aa) (w 0xa4c344404d8086 0x1d1442a886300b7 0x17600080210216 0x169409183c302ed)))) (q (q (q (w 0x215442980ef10b6 0x1c740b5877f07c2 0x84026886107de 0x63c021800310a2) (w 0x4433803710ba 0x3c089805680bf 0xa34344405783ee 0x1ac417b861312b6)) (q (w 0x15c42d87270ada 0xb2c0a280cd00be 0x21741b7839702de 0x215442183b100ca) (w 0x42c3a28853043e 0x10c010804d10c2 0x1ac000800310a2 0x10c0c8804d00ba))) (q (q (w 0x17ac14c4021806e 0x117c0308cae806f 0x136607845c8087 0x15e3888c4f08fd) (w 0x26c00083331085 0xdc043802100bb 0x860108001010e 0x3624335403799fa)) (q (w 0x43433f405f90ce 0x217c1f0805f00c3 0x215c06f8037010e 0x1c2c0d740378042) (w 0xc42881f1050e 0xc42880690ea2 0x214c194874510aa 0x16c00080371b5a))))))) (q (q (q (q (q (q (w 0x215442983290e8a 0x40c2fb405f8002 0x46c15483590b2e 0xc428885703e2) (w 0x842b187b710c2 0x17c085874500b6 0x218c01b800110aa 0x16e0108cf8806f)) (q (w 0x16c02fce1502e5 0x21c01b81910002 0xe7c1e6403790c6 0x18442e405b800e) (w 0x1cc6d9405b80b6 0x219c01b805b00cb 0x21c001800110a2 0x210c008822c80b7))) (q (q (w 0x460c880370002 0xdc0108137022d 0x2144008805b00ca 0x21c00680030002) (w 0x1cfc03081988023 0xa24146895a8043 0x5bc0e182f7019a 0x80430b405b8bd2)) (q (w 0xdac1b483a50f5e 0x1c7429886d300b6 0x53c14e821f07de 0x219c001885d09e2) (w 0x169c1f0885510a6 0x442a80210002 0x1b1401a8011010e 0x214c42a808707c2)))) (q (q (q (w 0x21a001c0370002 0x402f800300ba 0x604381910006 0xe0b5877f016d) (w 0x2008c34f0001 0x1a2c3fd40218d26 0xd608587d311ce 0x201bc1c9196d)) (q (w 0xdc000405b8d2a 0x17616f8000806f 0x202fc2e50001 0x4cc00040658716) (w 0x1b61b0800080d7 0x2037c1630001 0x57c000407182c2 0x1de0ad800080e7))) (q (q (w 0x2042c3630001 0x55c00040878712 0x2461b280008113 0x204dc01105b5) (w 0xd7400040318062 0x13e0278000813b 0x205bc1f30001 0xba400040b9870e)) (q (w 0x3061ad8000817f 0x2062c38d0001 0x277400040cd854a 0x36e0088d0481a7) (w 0x2073c2b90001 0x34ec00040eb96f6 0x3de5be800081df 0x2081cd430001))))) (q (q (q (q (w 0x37fc000410d859a 0x45e65480008227 0x208cc2050001 0xc24000411b849a) (w 0x48e4cc8000823f 0x2092ce3d0001 0x2cc000413392fa 0x4d61bf80008167)) (q (w 0x209bc1c90001 0x9400041478aa2 0x52e0ee8000804b 0x207ec0fd0001) (w 0x14c000403b8076 0x5361c7800080a7 0x20a7c0110449 0xe8c000407b80f6))) (q (q (w 0x3ce079800082a3 0x6f20a9c2110001 0xf4c00041578022 0x631f800082b3) (w 0x732008c01102a9 0x5b401b4155855e 0xee17a803a806f 0x2182047c08f053d)) (q (w 0x1df4470415b996a 0x5860ab8db282bf 0xb439887f71515 0x2e00580231c86) (w 0x8e06a8b3110f5 0x2152016ca49042d 0x17da0b1c8510732 0xd6449289fd0156)))) (q (q (q (w 0x158c3db885f10c2 0x217468080310042 0x5b61a6863c8157 0x20442a416f8d6e) (w 0x1bec17c84fb0eba 0x1f6c3478611004a 0x216c3938a4913fa 0x24a442f886710c2)) (q (w 0x158c3c887d30fca 0x16c01080ab0216 0x132012c03110a2 0x2182026c45f0f4a) (w 0x2d9442a885f0262 0x2ac0798021004a 0x36ca012c85d0062 0x6440a98081826e))) (q (q (w 0x102012c0ab004a 0x18441d040418076 0x26c39283b90a96 0x192c17c8481090e) (w 0xc2c32d879302f2 0x42c3e983ef0e9e 0x132c3e585631252 0x213446988c511a2)) (q (w 0xf82055c063113a 0x236442680ab0d1a 0x16c0108041118a 0x7bc0894041804a) (w 0x14c00482c10016 0x2417d808c8013 0x16c6808867000e 0xc442e8041004a)))))) (q (q (q (q (q (w 0x94c08f80a4800f 0x844318331127a 0x2e18180908013 0x1ef408980b71286) (w 0xcc4129811f039a 0x94c08f4041804e 0x27f405e892480a7 0x158c00487b710be)) (q (w 0x36ca004c02110c6 0x2ae031800d0082 0x94c1ed803f0259 0xefc02440bd8142) (w 0xcc43fa80a48093 0x292079c151012a 0x2182052c331009e 0x3cc007411f8042))) (q (q (w 0x1240e640f3804e 0xcc40798327025e 0x1362cc804c8093 0x26a024c0490011) (w 0x1dd440f84ef0e52 0x215439388590a4e 0x13404a800f018e 0xc2c2cc885b085e)) (q (w 0x24013802100c6 0x1edc49483ef0e9e 0x12426587cb0ac6 0x84055811f10be) (w 0x217402d8025000e 0x11c240814e800f 0x8843538245019e 0x1c9c00e84630bee)))) (q (q (q (w 0x216c42b89fd09a6 0x5ac3c4885f10c2 0x16c01085630f6e 0x1e018885d000e) (w 0x51a004c209074d 0x15044304025836e 0x854013c86310be 0x135a055c0210093)) (q (w 0xca067c85902fe 0x84055822f04ee 0x47e14383ac81e7 0x216a097c2fd05dd) (w 0x217c4308857003a 0x3cc2b187b7003b 0x3ce02d8021042a 0x218c42f80d510c1))) (q (q (w 0x158c49481af039e 0x4c4086800e8263 0xbfa098c0fd056a 0x4c404b814794ae) (w 0x840798867035a 0x47c0d74097800e 0x1ccc42a8023039e 0x241b380910596)) (q (w 0x42c3a28867006a 0x158c49483ef0e6e 0x8407984cb0f96 0x13a42954009812e) (w 0x8e2bb8a950b16 0x5bc0b6828702c5 0x2607988670012 0x1ff201ac16310cd))))) (q (q (q (q (w 0x218442b885b06b2 0x260048030812f 0x51c15a40f3810a 0x1a342a4801a8263) (w 0x171c3dd85bf05f2 0x2924431885b13fa 0x1f94494885f10c2 0x112408585630fa6)) (q (w 0x7bc011401b90ce 0x219c010801b02da 0x6e02d80f3000e 0x3ea011c64109c5) (w 0x17dc29f860d1226 0x216c269822113fa 0x41442f886110ae 0x5ac2b187890f6e))) (q (q (w 0x1c02d801b0042 0x260188009028a 0x6e42a87471069 0x217c52480d302b5) (w 0x841f084cb0f96 0x6440ae40098012 0x2401840d3801a 0x2b60c880ac8013)) (q (w 0x24079c04f16c9 0x217c07d8856828f 0x43419e82ec81f7 0x1252086c13105b2) (w 0x217c42b885b13fa 0x158c3db810d029f 0x8402d814702de 0x2162086c0310012)))) (q (q (q (w 0x2b3c42d88350966 0xe0c0b28d0901c2 0x1e240a2800701fa 0x16c004810d02d6) (w 0x842b187b7029e 0xc4004823d00b6 0x21546618384821b 0x442088ad4828f)) (q (w 0x218c1c289fd04a2 0x218442d802710aa 0x2ac098825310be 0xfbc3a7883914ee) (w 0x4602d810d0042 0xef40cd83fb0d49 0x3ec286882b162a 0x240038011004f))) (q (q (w 0x1a008c05b0042 0x10a203ec00900fa 0x162c6c38b1100ea 0x8e442d4075989e) (w 0x1d4274851f02fe 0x1c00480fd00b6 0x8403e88590022 0x4f401080fa80fb)) (q (w 0x1c004805b0022 0x4aa008c03100fa 0x147c55084271586 0x6446db8d570a36) (w 0x1c6ab801080fb 0xc37e870081fb 0x13a428f897102fe 0x1c00480fd00fa)))))))) (q (q (q (q (q (q (w 0x4400683e10322 0x392411140038062 0x1dec20688448013 0x1d1c42040118d86) (w 0x5ac3c480090022 0x20ea004c3ef0e9e 0x228444b889b0f2e 0xd9c11183a681fb)) (q (w 0x4c60188063021b 0x12601080490061 0x442a811f0199 0x18c09880490122) (w 0xc1f7874f0076 0x434048411f8042 0x294001410d80c6 0x2be05780308263))) (q (q (w 0x4c404883670709 0x16c00380af0082 0xc031811f0042 0x2fc18c8236829f) (w 0xc08f8131029e 0x8403180070222 0x8cc11741118006 0xec05b800100f2)) (q (w 0x33a4064411f8006 0xec05b811f0f7a 0xc8201dc8750006 0x8bc2c5823509ba) (w 0x18f401e8113152a 0x21d401d824b0aee 0xee003800300b6 0x14342b781f51569)))) (q (q (q (w 0x1c02b80bd00c6 0x303a05ec0030062 0x15c03a8bff0d0e 0xaaa02bc031000e) (w 0x2f402b809519be 0x8400181110076 0x4e418f87548077 0x2fc3bc8287035e)) (q (w 0x1edc0be800d021a 0x1d603180310ac6 0x32613c827b0225 0x4d40d781390001) (w 0x1d407d40018192 0xec02d80490062 0x9a024c0030042 0x124018802780b6))) (q (q (w 0x126010803b000e 0x85400ec05b0039 0xec01885630f6e 0xa1c2a740758042) (w 0xe82064c3670842 0x1e341de88bf0a7e 0xaec31d81290c1a 0x2154064809100ba)) (q (w 0x8403a88670496 0x1240188063015a 0x4f203ac003000e 0x1d400380310076) (w 0x8401d80fb0092 0x21401dc05b0062 0xc8407480e68093 0xec04982bc80eb))))) (q (q (q (q (w 0x3844e440c98092 0x32601d80c901b2 0xc2073ca4901e1 0x5d406440f1820a) (w 0x1a342d788590786 0x216c433886113fa 0x73c09c885f10aa 0xc401d807500b6)) (q (w 0x8403180f1015a 0xaf2064c0070006 0x32402e80bf0576 0xec001804901e2) (w 0x2bc020829e8093 0x124031800700b6 0x12401380030042 0x3ea013c0070042))) (q (q (w 0x9c00680a900fa 0x840018063000e 0x15a013c0310092 0xec01080bd1286) (w 0x3aa020c0270092 0x26741f380e1063a 0x1d409c80fb04b6 0x104036805b0062)) (q (w 0x8401d8049004e 0x33a001c003000e 0xf0c0f481cd066a 0x78c027845f0766) (w 0x8cc15440078b4a 0x842d2877f000e 0x2164076800782d6 0x9e01085a503c6)))) (q (q (q (w 0x20d404386e30645 0x9c040885d006e 0x1a013c00300b6 0xc52003c00300b6) (w 0x1cfc0bf80cf1a32 0x1d3c39b801b10a2 0x78c0b583ef0efe 0x16c01085a50006)) (q (w 0xaa2003c027000e 0x64404e83b704ea 0x16c06983d48037 0xc01380070036) (w 0x1e01880210b4a 0x85400dc05b012d 0x1e0108007004f 0xe9c111812502b1))) (q (q (w 0xc41b382c5022e 0x8400380910232 0xc4442840378006 0xb2c0018de7039e) (w 0xfbc39b85a5006e 0xc400382bf0042 0x1c35b8032800f 0x2edc119845e8067)) (q (w 0x22cc721403787ba 0x2154049863a8077 0xce0198007007e 0x6440a980ad0101) (w 0xce00380330083 0x292441a854d0ed5 0x45c092885510b6 0xd7c048805b06ce)))))) (q (q (q (w 0x1260198003000e 0x12fc50980290781 0x3a2c0a0856711ea 0xd2409f81b7075e) (w 0x38c06b81cd0cde 0x45c17e812d00b6 0xd7c0a986b7025e 0xa60198003000e)) (q (w 0xa1c18881cf035d 0x219c1f783990e6e 0xa4165885510a2 0x1c02080330092) (w 0x153436140078062 0x214003402990b6 0x1dc1b9800e8067 0xa441a40418112))) (w 0xc0f188590082 0x16940198007028a 0x20c05b0042 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,824257149509181486),(1,1884206),(2,950359589014364275),(3,136351656919086),(4,4746623651377054917269702962315290),(5,99517749084314),(6,1761313),(8,856725235101832721025060167706),(9,517972787932028935),(11,75264524655623514420068519),(13,131957100494890),(14,13356496678136182628394),(15,1121523315909451977),(16,235),(17,68010121106634755521265779),(18,123708011577497),(19,131957100495019),(20,981847946524074010),(22,9150566908508207145057),(23,616566985978867840026416144430),(24,114),(25,136351657058350),(26,1116998272918356000),(27,8523413693780991500334),(28,67707889543612267550670896),(29,8597223183673839435822),(30,132503030833198),(31,1941675),(32,9150666038282174750766),(33,8523350638984000815243),(37,544998782669348889),(38,886437914542972607927528808551),(39,11611234350),(40,8892123343590659940381),(41,113811064496174),(44,1121523314097201198),(45,219),(47,12148170899),(48,15100747921),(49,1581239),(50,12685058205),(51,123709890822259),(52,9150666051479267631150),(53,15771983918),(55,14698111115),(56,14698111123),(57,14698127515),(60,7932924208294592069678),(61,815248299443486753),(65,16711688216),(66,1400987),(67,12953559197),(68,10537361555),(69,299616249887948637348582506528),(70,8486484176286730051672),(71,8855301925133181370400),(72,103366039781530),(74,113809051181102),(75,1080992568060788778),(76,16711950496),(77,1378131176279400466),(78,1548459),(79,117659959230615),(80,132503030603822),(81,33853797224871844670578728),(82,136901479981102),(83,36271907132028932963270696),(84,9187491972435853819937),(85,131956831772787),(86,1085491218139693089),(88,131951059410991),(89,136905372786857),(90,8523413676186322133038),(91,11476754478),(92,12953559213),(93,109411956121223640170160143),(96,1548467),(97,136347160158295),(98,12684992669),(102,113811265773614),(106,108203325485551235583762470),(109,1697298636805591089158),(110,9187564043226314096687),(111,16107307087),(115,9150639029329465335858),(116,10403111055),(119,6936795525814429106327),(121,136902151069742),(123,6936795525814429106322),(124,1747432393037701152),(125,8634112174271495782515),(126,70730204155719030908911642),(128,702628070041542716),(129,15571148966),(130,136355549855859),(131,411081039932325263512699951423764585300000),(133,413),(137,100617327837352),(138,108207753240108960928555046),(139,12953559208),(140,227),(141,986385086827159598),(144,12618009843415447429145),(145,10537361542),(146,12684951709),(147,124528251295933721028591641),(149,85772108693537),(150,96768432914478),(153,106114483224721),(155,9731162145),(157,103370795438887662946811991),(161,98967187734574),(163,1080969474155348000),(164,15100780568),(165,1049439330035351702),(166,1040432129304059950),(168,94018043166766),(169,132504104468526),(170,810742502336348206),(171,136904231624750),(172,85766269419553),(175,9150639029324633497699),(176,1121519462181617697),(179,8855491124144945102947),(180,70730425516595134570651674),(181,428),(185,9187491964187370029089),(188,63779392733266),(191,117659959230487),(196,15201202603551999139872),(207,83572547919905),(215,96768433111086),(227,1040455772025577518),(234,127004801294382),(235,1053962173397303378),(248,127005875298350),(254,69823509831548701609443443),(260,175926223011872),(265,463901001343385614),(269,8891848616315936186415),(272,12766200854575686836250),(273,4362567712),(281,94019452526638),(283,932338592495321134),(289,132506654875817),(297,113809185431598),(302,70730646931578211273465906),(305,126457662332999),(310,11142342363015744405542),(311,1121519465470754849),(312,1360113478899384334),(313,66498484158208914511577236),(314,97318256042030),(315,97318255845422),(325,123707944304673),(333,1121520016971800721),(337,106114751766574),(342,103915459821614),(344,8560329705972183662639),(350,792727003308638254),(354,1040455770146414638),(369,1044962122311065646),(375,819754100241612915),(387,9187564043225642967086),(392,170427993702438),(394,170427993604118),(395,1396146124410372118),(405,132502963298392),(406,111834272426527463511351346),(407,1121523315976249390),(413,1040455773166034990),(417,75264192533143952200892568),(421,9187564043226314006574),(424,1053956123802296367),(441,1040445324785672238),(442,8523413693780991590447),(448,136905372786871),(449,136904298733725),(450,1080969473349353504),(468,123708548587673),(470,175926222913568),(472,123158188490785),(474,1040455772629164078),(482,8892371088853662048302),(495,117657945710647),(496,704545),(503,432),(531,105563586494497),(546,123157450194977),(553,34760565381073707878440974),(557,113813011087375),(583,53332421525578),(590,995415378779332723),(606,465519862336850895076083253388),(611,126447528566823),(612,8855473083357954695207),(613,420),(619,846825948315481241548315213846),(621,30239925518358),(639,4422102624257213091369524367876211),(645,123709488111761),(651,544998784414605372),(661,8121114712),(662,3691397142),(664,8121122904),(667,72544072590571531473723507),(668,416),(675,65894057930196371574030368),(688,123709890822301),(689,424),(696,69823804902845404135481366),(704,34760196392147388622708762),(722,15705333875),(727,517972787932479526),(770,8634089656273493123210),(783,463901001410535438),(784,1121528813870309583),(792,1657456619972001840),(824,16107962512),(825,136905372786861),(828,1693419988130267224),(829,206716307144808),(830,206716307144792),(852,63779258589276),(859,132504104607790),(861,1693419988063019033),(862,8892393559568301957152),(868,1121523315909517519),(874,277330306866150151540777033775),(878,216057524879400),(880,126034796857422979273547858),(893,13208413748962376736809),(905,132506721984657),(908,3449191),(909,108861315211279),(913,3186995),(923,3547447),(927,15100780697),(935,3547457),(937,36574249204342789171839005),(953,136902150955153),(955,3383639),(956,4362469408),(959,3514711),(963,1499200),(964,3514715),(969,1441218405574549536),(971,481935193209544730),(981,1121528813870022824),(985,58830449360938),(987,3481963),(993,62126769430560),(995,131957099659312),(997,3449203),(1004,517973337956999210),(1008,104580717454789895864901658),(1021,206716307136616),(1051,544998782937825309),(1052,3408064),(1057,123158188458017),(1060,12618554794363924963398),(1061,12885295136),(1076,105563585642528),(1080,15034171485),(1133,105563586428961),(1145,16711516313),(1146,113259563843727),(1149,131954281414705),(1153,3449209),(1172,3481959),(1207,123709823656089),(1208,136904298930380),(1218,3449143),(1233,3481903),(1260,127008023109774),(1278,128650578813027),(1287,3481969),(1288,123159933321309),(1309,123155772473377),(1313,1918659564040838266886),(1314,32340684347767820887670790),(1316,16643956851),(1329,13208332681418425950255),(1339,3416427),(1342,16175136817),(1377,123709823656081),(1383,1121520016703504534),(1386,1630365194696540234),(1392,1040449725517127830),(1396,1085494518957400233),(1457,136902151143596),(1458,16711688364),(1484,127008761258150),(1507,132506856513737),(1515,1121523315976560841),(1534,1044962122311327951),(1536,127008090284239),(1537,1666395090622799925),(1561,1040449725315375251),(1601,113812741644303),(1618,113809252556943),(1625,93469629595694),(1630,123708011389021),(1644,127008760782983),(1662,16107962574),(1664,16107815009),(1673,8523413693231168536710),(1687,9187577554024525258919),(1732,136349643120727),(1733,891425031574052344718489354278),(1736,1117015867252736089),(1753,123158188392481),(1802,136904298463389),(1816,7261399777570449922909246547361830),(1817,136904298438801),(1858,108203104088588605979025455),(1906,123708011323485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e5c19d81231069 0x216c42b87e110b2 0x1040b5878910c2 0xc01085a500b6) (w 0x3a020c007028a 0xc1b9807100de 0x292402888348093 0xc1b9812310b6)) (q (w 0xcc02088670092 0x1d4c42a4051800e 0x1adc091885b106a 0x219c0248051050e) (w 0xcc020800706e6 0x1adc01a40498006 0x1c08d8051850e 0xcaa02bc0330082))) (q (q (w 0x38406c84e309d2 0x36442b8405d857a 0x6cc0dc85b902fe 0x219c0d781530e26) (w 0x1b400480fc80db 0x23d4428805d10b2 0x4b415e88670112 0xcc00381450006)) (q (w 0x12401085a50082 0x26020805100ae 0x36ca024c13711b5 0x22415e4051815a) (w 0x2b402883b10142 0x240c8804102a6 0x1e0188033000e 0xc003811900d1)))) (q (q (q (w 0x135c3fd88c28013 0x1d143a487771206 0x14431d8287075a 0x43c1e2805b007e) (w 0x3c03c80ff1a26 0x17140a583c30056 0x2ba42de81c70226 0x1ac02780b70b4a)) (q (w 0x240f8878700c6 0x1af2015c003000e 0x4642de8a490c66 0x6bc43380a100a2) (w 0x7c43c380630056 0xc400180070012 0x27c27f8342800f 0x17c01d88f3060a))) (q (q (w 0x13c19781cd066e 0xc003805b006e 0x1f1a004c06b0b4a 0x94c2de85c511f6) (w 0x73419b80090466 0xc03585a5065e 0x25a004c007009e 0x24013402b842a)) (q (w 0x1ac015400980d6 0x260048150804f 0x117424e82730851 0x3d4479809f01ca) (w 0xae04e805b00be 0x1172019c15710d1 0x1dfc42484e90c0a 0x16c015803302d6))))) (q (q (q (q (w 0xcbc0e68151016e 0x170c1e18287009e 0x216403585a504ea 0x2413b800713b2) (w 0x16c01340098006 0xed400d40098012 0x1ac2d282150006 0x2a419c88428037)) (q (w 0x4dc03d4027800e 0x3cc0138d1304ea 0x6c0a88009001a 0x1ac2d2832f039a) (w 0x260278003000e 0x2200dc02910b1 0x14dc08e4009810a 0x254007402783fa))) (q (q (w 0xb1407b81cd055a 0xa600180090232 0x494015c2fd0121 0x34ba01bc119058a) (w 0x19b4019845f12e2 0xcdc1648043077e 0x2541438cb3006e 0xa40e5800f019a)) (q (w 0xc0038119058a 0x1457040298012 0x734062809101de 0x19c2019c3dd00b2) (w 0x73c26d403780a6 0x5fc0c68259035e 0xdc39f88510ac2 0x49404882cb01ae)))) (q (q (q (w 0x16941628bd7039a 0xc00380330042 0x19c2019c0290012 0x14c00180070d92) (w 0xd9c08b83848077 0xb1401b81cc807f 0xde00180090b4a 0x940bf852d10a1)) (q (w 0xfc04882cb028e 0xa1c1518868804b 0x14c01d8037004a 0x842d282c5039a) (w 0x9600480030066 0xa4012805f0015 0xa667e80258012 0x73405c820910a9))) (q (q (w 0xc2d282c506ce 0x2b3a019c3ef0e9e 0xcc04880ef000a 0x8400480070052) (w 0x2e411188548053 0xb140e6809106ce 0x2400180210b4a 0x1f8402380da8067)) (q (w 0xc5c0638109012e 0x8fc01982cb05de 0x216468981cf039a 0xfbc01487890e6e) (w 0x1694162885102d6 0x16c00480030042 0x1940154025804a 0x94181802a8053)))))) (q (q (q (q (q (w 0xae09180258012 0x20d2013cc33004d 0x16c01580270036 0x51400180210b4a) (w 0x1534110401b804a 0x1e24013c85b106a 0x514010812302d6 0x6e012805b0036)) (q (w 0x754659811919b1 0x14c1298154804b 0xce19f812a8057 0xac0b080a90706) (w 0xb2c188402b800e 0x73c42881250122 0xec201bc3ef0e6e 0x4cc019403b82ae))) (q (q (w 0x73401b80490322 0x1694162802b1a26 0x9400d800d0042 0xce00180070012) (w 0x48c42b801110b5 0x84015816b0f12 0xf84019814500b6 0xc00480250036)) (q (w 0x215401481588023 0x9400d8011066e 0xa600380030012 0xa409181730075) (w 0x6c0c88011066e 0xc0038009004a 0x2cc3d540098062 0x151c0b440118006)))) (q (q (q (w 0xbc01c84451422 0x2440a28123002e 0xc1c05084e905fa 0xc0c31e8b65050e) (w 0xd2c0ea80110396 0x842d2805b0206 0x1c00480310bb6 0x8c0df40098006)) (q (w 0x8dc12c84bd07ca 0xc840a580010182 0x2d41998063029a 0x16c3438b99038e) (w 0x6bc01085a505c6 0x7c419380a50062 0x60048003000e 0x418d81250121))) (q (q (w 0x2400380a50662 0x1d2c50786308003 0x17140008427075a 0xc401085a505c6) (w 0xa1c199878700c6 0x7c400380a5035e 0x3a000c0090006 0x38cc0cf400f811e)) (q (w 0x18c044800f1086 0x402a83330f0e 0x7c400383270286 0x592007c0030012) (w 0x3c074814d00b6 0xc9c0a1800100aa 0xc00481f1000e 0x401e81cc8003))))) (q (q (q (q (w 0xcc419380a5035e 0xc003800903e2 0x145c08088c88003 0xc41b88ca8007) (w 0xd9c043883510ce 0x138c27485308007 0x192c12e815f10b2 0x3bc16580051492)) (q (w 0x2ac02d80030122 0xe01084cb0f96 0xc42002c0b916c5 0x21442658985098e) (w 0xc00280910596 0x215a001c0010156 0x9c4203800588b6 0xa4c56a83c30896))) (q (q (w 0x21540ed89fd0b5e 0x268c42f885110c2 0x8441c856314ee 0x261678310800f) (w 0x840b3810711c5 0x132445185631346 0x4003887f11ba 0x1e08286750006)) (q (w 0x9c41e18c8304c5 0x76c2d7829315aa 0x217c430885513fa 0x158c53b89a30042) (w 0x21441f080011072 0xe001800710c6 0x19ec33e83f70145 0x1e3a287d30412)))) (q (q (q (w 0x3e2b189290229 0x4c30980451485 0x4610987d90f66 0x5400bca7d0c3d) (w 0x171416b8011148a 0x1bec531864b0012 0x21844fe81db1d0a 0x24a442f8a4910ce)) (q (w 0x132c3e589850ac6 0x8442880098002 0x86405340118006 0x5630f82130406) (w 0x3e03f800f10bd 0x54007844d10ad 0x3a1453183f11806 0x217c43089fd03b6))) (q (q (w 0x158c26589290f96 0x19d431480010042 0xe42880030022 0xb5c18b80cb0c9d) (w 0x9b430f8013148a 0x219c19b88550526 0x76c74280d50b96 0x217c431886113fa)) (q (w 0x158c49489a305e6 0x214426587cb130a 0x3e00180010042 0x2400183371095) (w 0x38c2008c00f0042 0x27f442a828d0512 0x2433a8011066e 0x3c314800305e6))))))) (q (q (q (q (q (q (w 0x76c01085631252 0x26428800110be 0xcb41a882cb0015 0x132c3e5805b01f6) (w 0xc0e580010042 0xe00483e1001a 0x2172003c65b000d 0xb5c52240098a16)) (q (w 0x5432d86fb0c96 0x132c3e58c030426 0x3a140ed85af07e2 0x5a005c5631252) (w 0x158c4948e850b8a 0x3a142e287130e36 0x16bc1e185631252 0x187a007c1db10c2))) (q (q (w 0x218474288630c5e 0x217c01085631252 0x101c22d80118002 0x1edc007886315aa) (w 0x16bc1e189fd0ac6 0x217c0ed802110c2 0x1134005400f8002 0x76c2d783cb0c52)) (q (w 0x2ec00840138002 0x3c42b801310c6 0x16bc4fe85630f6e 0x217c0ed802110c2) (w 0x6418a400f8002 0x16bc26589850016 0x9a43bc400b83b6 0x117c42b84510bfa)))) (q (q (q (w 0x1edc314800b00fe 0x16bc1e1856313fa 0x215442f81db10c2 0x101c22880048017) (w 0x218c1498ad50c3e 0xf0c00788550016 0x21844fe81db0b5e 0x842b187b710be)) (q (w 0x2072002c8510002 0x1a005c0610d76 0x42c42a8035051a 0xea4033400790ce) (w 0x2c42e400f92de 0x119c00488048017 0x2642b886308d6 0x33f42418ee503ad))) (q (q (w 0x4642b80df10b6 0x44233829b10b9 0x37c431800910b2 0x3404005401190ae) (w 0x44433800910b2 0x218c3e1885501be 0x84000810b0fa6 0x171433d400990ae)) (q (w 0x292443382430562 0x2431480dd000e 0x1f4c2d280050b4e 0x2601080010216) (w 0x20a005c06712dd 0x1dfc42e802d0242 0x4642d848302d6 0x171456180b10c61))))) (q (q (q (q (w 0xcf400f82b100ce 0x32f41ef40138b4a 0x4c52488670d52 0x1f0c42a805b0022) (w 0x16941ba885910c6 0x42c3df80050012 0x46000802110c2 0x2a009c4f10a61)) (q (w 0x2074009885d178e 0x292443380070096 0x2164008862901ba 0x2401085a506ea) (w 0x214400285a70002 0x18c3e18854800b 0x1e002800110c6 0x1f4c23286d50cf5))) (q (q (w 0xfbc3a787930216 0xe0400340098cb6 0x243bc400b800a 0x19c0c4858a8013) (w 0x2442e8021178e 0x169c00588670216 0x18c42a80070c52 0x260008857000a)) (q (w 0x16c42d852908a5 0x21c2008c86110ae 0x216c01384531c66 0x21840bc801100b6) (w 0xa44402816b0f12 0x2442f89fd0ef2 0x2154000802110ae 0x88a008c00500c6)))) (q (q (q (w 0x362c13387d90d36 0x19d433186dd0f5a 0xa3414484cb0e32 0x9a400e40138ef2) (w 0x29dc3bc80130022 0x8443089fd0a72 0x18c42a80070c52 0x2442f8001000a)) (q (w 0x26c39180f88023 0x1e4c073817901a2 0xfbc4fe874f0cb6 0x217c00888670042) (w 0xc2c00088550012 0x19e2004c00500c6 0x13a408587d30cb6 0x2ff443385c51802))) (q (q (w 0x842d280090c42 0x49c0a44011800e 0x1b8442e854d106a 0x16c42d84830116) (w 0x14e400588671492 0x1c00888590216 0x215400484490b4e 0x84430800500c6)) (q (w 0x215410d87788013 0x1c430885f00c6 0x400280210012 0x28ec09981cc8003) (w 0x19cc47940058322 0x216c2c0808c800f 0xf84006814500e6 0x101c2c2813a8013)))))) (q (q (q (w 0x5ac3bf885d091e 0xf8402d885b0906 0x30a005ccfd0002 0x210c42e83e1000e) (w 0x232003c00b0002 0xccc43384f100b6 0x217400680090006 0xf8400388430762)) (q (w 0x329402640098002 0xc010808910c2 0x1c6442183b10666 0x24003885f0996) (w 0x30c0008db30016 0xe00083e110ba 0x1cfc4338d890a55 0x644001828b1c2a))) (q (q (w 0x12001c00107c2 0x9ba002c337067a 0x217406180050ee6 0xc04c800587c2) (w 0x12003c0010322 0x160008003001e 0x219c002804b1039 0xc0318851000e)) (w 0x18800107c2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h40 h55 h59 h61 h79 h92 h95 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3895,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z974 18),(R u98 Z1840 98),(R u125 Z2735 125)⟩,⟨⟨Z310,Z4048,Z310,Z310⟩,(R (R Z1179 u95 95) u119 119),Z2070,Z3111⟩,⟨Z520,(R u82 Z1322 82),Z2242,Z3496⟩,⟨Z707,(R u62 Z1519 62),Z2448,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3925,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1892,Z2795⟩,⟨⟨(R Z352 u79 79),Z4074,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1208,(R Z2115 u97 97),(R u62 (R Z3198 u61 61) 62)⟩,⟨(R Z561 u79 79),(R (R Z1393 u95 95) u123 123),Z2273,Z3550⟩,⟨Z795,(R u63 Z1571 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2912⟩,⟨⟨(R Z403 u104 104),Z4121,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1228,Z2170,(R u63 Z3274 63)⟩,⟨(R u92 Z610 92),(R u92 Z1440 92),Z2330,Z3596⟩,⟨(R u18 Z890 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3828⟩⟩,⟨⟨⟨Z244,(R (R Z3976 u15 15) u79 79),Z244,Z244⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),(R u62 Z2971 62)⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,(R (R Z2217 u111 111) u123 123),Z3397⟩,⟨Z663,(R u125 Z1492 125),Z2368,Z3644⟩,⟨(R Z940 u17 17),Z1791,Z2681,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3902,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),Z1855,(R u125 Z2746 125)⟩,⟨⟨(R Z326 u15 15),Z4055,(R Z326 u15 15),(R Z326 u15 15)⟩,Z1184,(R Z2088 u33 33),(R (R Z3118 u123 123) u128 128)⟩,⟨Z532,(R u82 Z1332 82),Z2253,Z3506⟩,⟨Z720,Z1529,Z2474,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3931,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,(R Z1903 u97 97),Z2859⟩,⟨⟨(R u40 Z362 40),Z4103,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1213,(R u34 Z2126 34),(R u63 Z3235 63)⟩,⟨Z580,(R u92 Z1425 92),Z2283,Z3561⟩,⟨Z815,(R Z1629 u28 28),Z2598,Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1234,Z2177,Z3323⟩,⟨Z625,(R u92 Z1444 92),(R u62 Z2335 62),Z3616⟩,⟨(R u82 Z907 82),Z1764,Z2653,Z3835⟩⟩,⟨⟨⟨Z275,Z4017,Z275,Z275⟩,Z1132,(R u40 Z2020 40),Z2994⟩,⟨⟨Z471,Z4162,Z471,Z471⟩,Z1273,Z2223,Z3432⟩,⟨(R Z668 u79 79),Z1501,(R Z2379 u126 126),Z3683⟩,⟨Z950,(R Z1796 u97 97),Z2693,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3912,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 (R u82 Z1011 82) 92),Z1872,(R u62 Z2761 62)⟩,⟨⟨Z333,Z4061,Z333,Z333⟩,Z1190,Z2097,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z542,(R (R Z1363 u28 28) u59 59),Z2257,Z3525⟩,⟨Z777,Z1540,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨Z159,Z3937,Z159,Z159⟩,Z1058,(R u34 Z1910 34),(R Z2881 u55 55)⟩,⟨⟨Z374,Z4109,Z374,Z374⟩,Z1217,(R u98 Z2145 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z593,(R u92 Z1429 92),(R Z2302 u61 61),Z3575⟩,⟨Z819,(R u92 Z1643 92),(R (R Z2619 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3964 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),Z1971,(R u125 Z2955 125)⟩,⟨⟨(R u1 Z426 1),Z4135,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R Z2193 u59 59),Z3331⟩,⟨Z638,Z1455,(R u62 Z2343 62),Z3620⟩,⟨Z922,(R Z1769 u33 33),Z2664,Z3854⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,(R Z1154 u55 55),(R u40 Z2028 40),(R (R Z3016 u114 114) u126 126)⟩,⟨Z488,(R Z1286 u81 81),Z2229,Z3446⟩,⟨Z676,Z1506,(R u63 Z2390 63),Z3697⟩,⟨Z961,(R u34 Z1802 34),Z2700,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1881,(R Z2776 u50 50)⟩,⟨⟨(R Z347 u79 79),Z4068,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1198,Z2106,(R u62 Z3194 62)⟩,⟨Z554,(R u92 Z1369 92),Z2262,Z3539⟩,⟨Z791,(R u63 Z1560 63),Z2499,Z3762⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,(R Z1071 u81 81),(R u34 Z1922 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z387,Z4115,Z387,Z387⟩,Z1224,(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨(R u92 Z605 92),(R u92 Z1436 92),(R u125 Z2319 125),Z3589⟩,⟨Z823,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2630,Z3809⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3970 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),(R (R Z2006 u104 104) u111 111),Z2965⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1254,Z2198,Z3339⟩,⟨Z651,(R Z1473 u61 61),Z2357,Z3637⟩,⟨Z934,Z1780,(R Z2673 u50 50),Z3861⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4035,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1161,(R u40 Z2033 40),(R Z3092 u59 59)⟩,⟨Z497,(R u18 Z1306 18),Z2233,Z3488⟩,⟨Z694,(R u62 Z1510 62),(R Z2404 u15 15),Z3718⟩,⟨(R Z966 u81 81),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z983 18),(R u98 Z1841 98),Z2736⟩,⟨⟨Z316,Z4050,Z316,Z316⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R u92 Z3112 92)⟩,⟨Z521,(R u92 (R u82 Z1325 82) 92),Z2243,Z3498⟩,⟨Z715,(R u62 Z1520 62),(R u40 Z2450 40),Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3928,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,Z1893,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,Z1210,(R Z2116 u97 97),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R Z563 u79 79),(R u92 Z1421 92),Z2275,Z3553⟩,⟨Z796,Z1606,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3784⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1082 18),(R u98 Z1949 98),Z2920⟩,⟨⟨(R Z404 u104 104),Z4122,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1230,Z2171,Z3317⟩,⟨Z613,(R u92 Z1441 92),Z2331,Z3613⟩,⟨(R u18 Z891 18),Z1746,(R (R Z2646 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨Z249,(R (R Z3977 u15 15) u79 79),Z249,Z249⟩,Z1126,(R u40 Z2013 40),(R u62 Z2972 62)⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R (R Z2219 u111 111) u123 123),Z3424⟩,⟨Z664,(R u125 Z1493 125),Z2370,Z3661⟩,⟨(R Z941 u17 17),Z1792,Z2682,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u82 Z1007 82) 92),Z1860,(R Z2749 u119 119)⟩,⟨⟨Z329,Z4056,Z329,Z329⟩,Z1186,Z2091,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z533 u15 15),Z1341,Z2254,Z3517⟩,⟨Z721,Z1532,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,(R Z1904 u97 97),Z2872⟩,⟨⟨(R u40 Z363 40),Z4104,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1214,(R u34 Z2128 34),(R u63 Z3236 63)⟩,⟨(R Z586 u28 28),(R u92 Z1426 92),(R Z2297 u61 61),Z3570⟩,⟨Z816,Z1630,Z2604,Z3792⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),(R u40 Z1959 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2181,Z3325⟩,⟨Z626,(R u92 Z1445 92),(R u62 Z2337 62),Z3617⟩,⟨(R u82 Z910 82),Z1765,Z2654,Z3837⟩⟩,⟨⟨⟨Z276,Z4018,Z276,Z276⟩,Z1140,(R u40 Z2021 40),Z2995⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,Z1277,Z2224,Z3437⟩,⟨(R Z670 u79 79),Z1502,(R Z2380 u126 126),Z3684⟩,⟨Z951,Z1799,(R Z2696 u114 114),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3913,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R Z1874 u33 33),(R u62 Z2762 62)⟩,⟨⟨Z336,Z4062,Z336,Z336⟩,Z1191,Z2100,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z546,(R (R Z1364 u28 28) u59 59),Z2258,Z3534⟩,⟨Z788,(R Z1548 u126 126),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3759⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,Z1063,(R u34 Z1912 34),Z2898⟩,⟨⟨Z381,Z4111,Z381,Z381⟩,Z1218,(R u98 Z2148 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u92 Z597 92),(R u92 Z1430 92),(R u125 Z2308 125),Z3577⟩,⟨Z820,(R u92 Z1644 92),(R (R Z2620 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3965 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),(R Z1984 u55 55),(R u125 Z2956 125)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1247,(R Z2194 u59 59),Z3333⟩,⟨(R Z640 u15 15),(R Z1469 u61 61),(R u62 Z2345 62),Z3632⟩,⟨Z924,Z1777,Z2665,Z3858⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,(R Z1155 u55 55),(R u40 Z2029 40),(R (R Z3017 u114 114) u126 126)⟩,⟨Z489,Z1288,Z2230,Z3447⟩,⟨Z677,(R u62 Z1507 62),(R u63 Z2394 63),Z3703⟩,⟨Z962,(R u40 (R u34 Z1810 34) 40),Z2706,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,Z1882,Z2782⟩,⟨⟨(R Z348 u79 79),Z4069,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1200,Z2109,(R u62 Z3195 62)⟩,⟨Z558,(R u92 Z1370 92),Z2266,Z3540⟩,⟨Z792,(R u63 Z1562 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3946,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1072 u81 81),(R u98 Z1936 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z391,Z4118,Z391,Z391⟩,Z1225,(R u98 Z2160 98),(R u63 Z3270 63)⟩,⟨Z606,(R u92 Z1437 92),(R u125 Z2321 125),Z3591⟩,⟨(R Z824 u79 79),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3971 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),(R (R Z2007 u104 104) u119 119),(R u62 Z2966 62)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1256 u17 17),Z2200,Z3341⟩,⟨Z652,(R u125 Z1480 125),Z2359,Z3639⟩,⟨Z935,Z1781,Z2678,Z3862⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1167,Z2064,(R (R Z3093 u28 28) u59 59)⟩,⟨Z498,(R Z1311 u28 28),Z2235,Z3489⟩,⟨Z695,(R u62 Z1513 62),Z2435,Z3719⟩,⟨(R Z967 u81 81),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3897 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z997 82),(R Z1850 u104 104),(R u125 Z2744 125)⟩,⟨⟨Z319,Z4053,Z319,Z319⟩,(R (R Z1181 u95 95) u119 119),Z2077,(R u92 Z3113 92)⟩,⟨Z522,(R u92 (R u82 Z1328 82) 92),Z2250,Z3500⟩,⟨Z718,Z1527,(R u40 Z2453 40),Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1044 u17 17),Z1894,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u40 Z357 40),Z4076,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1211,(R u34 Z2119 34),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z565,(R u92 Z1423 92),Z2276,Z3559⟩,⟨Z797,Z1620,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3786⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3955,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u98 Z1950 98),Z2921⟩,⟨⟨(R Z405 u104 104),Z4124,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1232,Z2174,Z3318⟩,⟨Z618,(R u92 Z1442 92),(R u62 Z2332 62),Z3614⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1754,Z2647,Z3830⟩⟩,⟨⟨⟨Z261,(R (R Z3978 u15 15) u79 79),Z261,Z261⟩,Z1129,(R u40 Z2016 40),(R u62 Z2977 62)⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,Z1267,(R (R Z2221 u111 111) u123 123),Z3427⟩,⟨(R Z666 u79 79),(R Z1494 u95 95),(R Z2376 u126 126),Z3665⟩,⟨Z948,(R Z1794 u97 97),Z2690,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3907,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z1866,Z2753⟩,⟨⟨Z330,Z4059,Z330,Z330⟩,Z1187,Z2093,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z534 u15 15),Z1353,Z2255,Z3521⟩,⟨Z722,Z1534,(R (R Z2483 u104 104) u111 111),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z1905,(R u40 Z2875 40)⟩,⟨⟨(R u40 Z366 40),Z4105,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1215,(R u34 Z2131 34),(R u63 Z3246 63)⟩,⟨(R Z588 u28 28),(R u92 Z1427 92),(R Z2299 u61 61),Z3572⟩,⟨Z817,(R Z1631 u28 28),(R (R Z2615 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3959,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1100,(R u40 Z1965 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1236,Z2183,Z3327⟩,⟨Z628,(R u92 Z1446 92),(R u62 Z2339 62),Z3618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1766,Z2655,Z3840⟩⟩,⟨⟨⟨Z277,Z4019,Z277,Z277⟩,(R Z1151 u55 55),(R u40 Z2025 40),Z3007⟩,⟨⟨Z478,Z4165,Z478,Z478⟩,(R Z1282 u81 81),Z2226,Z3439⟩,⟨Z671,Z1503,(R u63 Z2385 63),Z3686⟩,⟨Z952,(R u40 (R u34 Z1800 34) 40),(R Z2697 u114 114),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3914,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R Z1875 u33 33),(R u62 Z2767 62)⟩,⟨⟨Z342,Z4063,Z342,Z342⟩,Z1192,Z2102,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z547,(R (R Z1366 u28 28) u59 59),Z2259,Z3536⟩,⟨Z789,(R Z1551 u126 126),(R (R Z2487 u104 104) u128 128),Z3760⟩⟩,⟨⟨⟨Z176,(R (R Z3940 u15 15) u79 79),Z176,Z176⟩,Z1064,(R u40 (R u34 Z1916 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z384,Z4112,Z384,Z384⟩,Z1222,(R u98 Z2151 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u92 Z599 92),(R u92 Z1432 92),(R u125 Z2310 125),Z3578⟩,⟨Z821,(R u92 Z1649 92),Z2623,Z3805⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3966 u15 15) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z1997,(R u125 Z2957 125)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1248,(R Z2195 u59 59),Z3335⟩,⟨(R Z644 u15 15),(R Z1470 u61 61),(R u62 Z2349 62),Z3633⟩,⟨Z925,Z1778,Z2666,Z3859⟩⟩,⟨⟨⟨Z289,Z4032,Z289,Z289⟩,Z1156,(R u40 Z2030 40),Z3071⟩,⟨Z491,(R u18 Z1293 18),Z2231,Z3456⟩,⟨Z678,Z1508,(R u63 Z2396 63),Z3704⟩,⟨Z963,(R u40 (R u34 Z1811 34) 40),Z2710,Z3881⟩⟩⟩,⟨⟨⟨⟨Z113,(R (R Z3919 u15 15) u79 79),Z113,Z113⟩,Z1037,Z1887,Z2783⟩,⟨⟨(R Z350 u79 79),Z4070,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1201,(R Z2111 u97 97),(R u62 Z3196 62)⟩,⟨(R Z559 u79 79),(R u92 Z1375 92),Z2267,Z3543⟩,⟨Z793,(R u63 Z1566 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3949,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1074 u81 81),(R u98 Z1937 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4119,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1226,(R u98 Z2161 98),(R u63 Z3271 63)⟩,⟨(R u92 Z607 92),(R u92 Z1438 92),(R Z2324 u111 111),Z3594⟩,⟨(R Z825 u79 79),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3972 u15 15) u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2968⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1259 u17 17),Z2205,Z3342⟩,⟨Z653,(R u125 Z1482 125),Z2362,Z3641⟩,⟨Z936,Z1789,Z2679,Z3863⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2065,(R (R Z3094 u28 28) u59 59)⟩,⟨(R Z509 u66 66),(R u92 (R u82 Z1316 82) 92),Z2239,Z3491⟩,⟨Z697,(R u62 Z1515 62),(R u40 Z2440 40),Z3721⟩,⟨(R Z969 u81 81),(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3900,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u92 (R u82 Z998 82) 92),Z1852,Z2745⟩,⟨⟨(R Z322 u15 15),Z4054,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1182,Z2083,(R u92 Z3117 92)⟩,⟨Z528,(R u92 (R u82 Z1329 82) 92),Z2252,Z3505⟩,⟨Z719,Z1528,Z2458,Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3930,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1046 u17 17),(R Z1899 u97 97),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z361,Z4077,Z361,Z361⟩,Z1212,(R u34 Z2122 34),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z569,(R u92 Z1424 92),Z2280,Z3560⟩,⟨Z814,(R Z1628 u28 28),Z2594,Z3787⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3956,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R Z1955 u104 104),Z2922⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1233,Z2175,Z3319⟩,⟨Z624,(R u92 Z1443 92),Z2333,Z3615⟩,⟨(R u82 Z906 82),Z1763,Z2652,Z3833⟩⟩,⟨⟨⟨Z262,(R (R Z3979 u15 15) u79 79),Z262,Z262⟩,Z1130,(R u40 Z2019 40),(R u62 Z2978 62)⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,Z1271,(R (R Z2222 u111 111) u123 123),Z3428⟩,⟨(R Z667 u79 79),Z1500,(R Z2378 u126 126),Z3670⟩,⟨Z949,(R Z1795 u97 97),Z2691,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3908,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u92 (R u82 Z1010 82) 92),Z1868,(R u62 Z2755 62)⟩,⟨⟨Z332,Z4060,Z332,Z332⟩,Z1189,Z2094,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z541,Z1355,Z2256,Z3524⟩,⟨Z723,Z1538,(R (R Z2484 u111 111) u128 128),Z3757⟩⟩,⟨⟨⟨Z146,Z3936,Z146,Z146⟩,Z1057,(R u40 (R u34 Z1906 34) 40),(R u40 Z2878 40)⟩,⟨⟨(R u40 Z373 40),Z4108,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1216,(R u34 Z2134 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R Z590 u28 28),(R u92 Z1428 92),(R Z2300 u61 61),Z3574⟩,⟨Z818,(R Z1632 u28 28),(R (R Z2616 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3963 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),Z1969,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1239,(R Z2191 u59 59),Z3328⟩,⟨Z637,Z1447,(R u62 Z2341 62),Z3619⟩,⟨Z917,(R Z1768 u33 33),Z2656,Z3841⟩⟩,⟨⟨⟨Z282,Z4023,Z282,Z282⟩,(R Z1153 u55 55),(R u40 Z2027 40),(R (R Z3013 u114 114) u126 126)⟩,⟨Z486,(R Z1285 u81 81),Z2228,Z3445⟩,⟨Z674,(R u62 Z1504 62),(R u63 Z2388 63),Z3691⟩,⟨Z960,(R u34 Z1801 34),(R Z2699 u114 114),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z1880,(R u62 Z2768 62)⟩,⟨⟨Z345,Z4067,Z345,Z345⟩,Z1197,Z2103,(R (R u125 Z3175 125) u126 126)⟩,⟨Z548,(R Z1367 u59 59),Z2261,Z3538⟩,⟨Z790,(R u63 Z1557 63),Z2488,Z3761⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,(R Z1070 u81 81),(R u40 (R u34 Z1917 34) 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z385,Z4114,Z385,Z385⟩,Z1223,(R u98 Z2154 98),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z600,(R u92 Z1433 92),(R u125 Z2312 125),Z3579⟩,⟨Z822,(R (R Z1656 u95 95) u128 128),Z2624,Z3806⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3969 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1251,(R Z2196 u59 59),Z3337⟩,⟨Z650,(R Z1471 u61 61),Z2356,Z3635⟩,⟨Z926,Z1779,(R Z2670 u50 50),Z3860⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4034,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1158,(R u40 Z2031 40),Z3085⟩,⟨Z492,(R u18 Z1297 18),Z2232,Z3458⟩,⟨Z690,(R u62 Z1509 62),(R u63 Z2399 63),Z3716⟩,⟨(R Z964 u81 81),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,Z1888,Z2789⟩,⟨⟨(R Z351 u79 79),Z4073,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1202,(R Z2114 u97 97),(R u62 Z3197 62)⟩,⟨(R Z560 u79 79),Z1381,Z2268,Z3546⟩,⟨Z794,(R u63 Z1568 63),Z2525,Z3773⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3950,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R u98 Z1938 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z402 u104 104),Z4120,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1227,Z2166,(R u63 Z3273 63)⟩,⟨(R u92 Z608 92),(R u92 Z1439 92),Z2329,Z3595⟩,⟨(R Z828 u79 79),(R u98 Z1739 98),(R Z2644 u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3975 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2969⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,Z2211,Z3384⟩,⟨Z654,(R u125 Z1491 125),Z2364,Z3642⟩,⟨Z937,Z1790,Z2680,Z3864⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,(R Z1178 u119 119),Z2067,(R (R Z3096 u28 28) u59 59)⟩,⟨Z512,(R u82 Z1319 82),Z2240,Z3495⟩,⟨Z699,(R u62 Z1516 62),(R u40 Z2446 40),Z3722⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),(R u125 Z2734 125),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
