import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12483076154) (lf 155655) (lf 155655)) (lf 106113677893785) (lf 7896134315035445444742) (lf 1693419988130267192)) (node (node (lf 25840603766799) (lf 16241279077) (lf 25840603766799) (lf 25840603766799)) (lf 15637881001) (lf 7852466261) (lf 3408193)) (node (lf 47832447000599) (lf 8929043885775664726162) (lf 14765670554) (lf 83572547584016)) (node (lf 10671579283) (lf 12550824107) (lf 136904835915977) (lf 126454441230366))) (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 1044953874296258696) (lf 2007277)) (node (lf 96217938911371) (lf 1417357) (lf 1540279456911376406) (lf 3440975)) (node (lf 118209782161559) (lf 1499191) (lf 15101305037) (lf 131951059927056)) (node (lf 10537312397) (lf 12953428125) (lf 7181262891) (lf 14362001443))) (node (node (node (lf 92919001325703) (lf 16241279043) (lf 92919001325703) (lf 92919001325703)) (lf 1876149) (lf 1695823) (lf 3244303)) (node (lf 1812111379) (lf 35737416622097) (lf 66526426882073) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 1035953273856082082) (lf 126454038577176)) (node (lf 1318945) (lf 614467) (lf 16175177905) (lf 11677491246))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 127005875364007) (lf 7583899665) (lf 3211559)) (node (lf 14161240211) (lf 132503030800529) (lf 136904298930377) (lf 3482023)) (node (lf 1269787) (lf 136901614297241) (lf 128108608643239) (lf 10469851164)) (node (lf 53330676293661) (lf 1876181) (lf 2007157) (lf 113261912113206)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 1646665) (lf 136905641238713)) (node (node (lf 43432789794827) (lf 15435907174) (lf 43432789794827) (lf 43432789794827)) (lf 58827026571307) (lf 14832804051) (lf 3522881)) (node (lf 30238650327047) (lf 7852204085) (lf 53332555767837) (lf 95667175669776)) (node (lf 12550627475) (lf 102816283967642) (lf 136905372803241) (lf 136350046027806))) (node (node (node (lf 11208302727) (lf 13826023502) (lf 11208302727) (lf 11208302727)) (lf 1859747) (lf 13893214411) (lf 3162371)) (node (lf 113810124955783) (lf 1360113478899417126) (lf 118211661586583) (lf 3162451)) (node (lf 100615985488007) (lf 1396146124410372118) (lf 14832738461) (lf 86871619387416)) (node (lf 17044242358287) (lf 1417373) (lf 15906480301) (lf 15436374118))) (node (node (node (lf 110512261177481) (lf 117661569302606) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 13893165199) (lf 3522841)) (node (lf 5570224147) (lf 62126769446953) (lf 123709622509781) (lf 3342691)) (node (lf 101715094462601) (lf 66524279136281) (lf 958565) (lf 136349643374616)) (node (lf 53328528793629) (lf 1663171) (lf 7852679251) (lf 123156980039726))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 1384489) (lf 14430150867) (lf 3457327)) (node (lf 10182981059645284720658) (lf 8855301943827497320592) (lf 9150593986187843240136) (lf 3342709)) (node (lf 32437673615379) (lf 106115288604825) (lf 15504007335) (lf 10940039198)) (node (lf 53330676293649) (lf 56630687948871) (lf 13724904574675183108148) (lf 15369420854)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (lf 123708011454609) (lf 860233) (lf 136905574121656)) (node (node (lf 81605370651179753903570950) (lf 16107044970) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 102815948431499) (lf 14564368533) (lf 3260741)) (node (lf 87421443301523) (lf 12148170901) (lf 15101305037) (lf 9664225296)) (node (lf 51129237069845) (lf 1581243) (lf 9150666052579048063144) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (lf 1384611) (lf 927853687049044106) (lf 3260675)) (node (lf 7600842271574581174406) (lf 11879702699) (lf 972895731106496662) (lf 3473751)) (node (lf 6715326495144419672198) (lf 101167352135846) (lf 123709890961569) (lf 102264782405656)) (node (lf 88521357582479) (lf 175926222979104) (lf 1974447) (lf 16107462768))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (lf 88858040197222780681601030) (lf 6510207049) (lf 3473695)) (node (lf 10134659219) (lf 132503030849709) (lf 136904298930391) (lf 3506535)) (node (lf 101715631349897) (lf 106115288719541) (lf 2007269) (lf 100066027552796)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 134706483716275) (lf 11677810734))) (node (node (node (lf 95117487743115) (lf 131956428636256) (lf 95117487743115) (lf 95117487743115)) (lf 11879653543) (lf 16309215443) (lf 3326259)) (node (lf 954862087519248530) (lf 102816619602099) (lf 9150593986187843141784) (lf 3449251)) (node (lf 102815008792731) (lf 7084382990303170461848) (lf 1908841) (lf 105563719991326)) (node (lf 123705863954589) (lf 118211393167559) (lf 16443662549) (lf 133053121708086)))) (node (node (node (node (lf 1105927) (lf 12885729344) (lf 1105927) (lf 1105927)) (lf 8265006124671490523280) (lf 13490512009) (lf 942187)) (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 837764100167843978) (lf 1761367) (lf 3211591)) (node (lf 100615985504407) (lf 16443187381) (lf 1810637) (lf 123154966773776)) (node (lf 10537361557) (lf 1532077) (lf 7315742819) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 868419) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482921) (lf 15906480331) (lf 3449251)) (node (lf 792713258540826760) (lf 792729753094504590) (lf 53332287348821) (lf 3318163)) (node (lf 7896026205551489900678) (lf 100617260679318) (lf 15101264032) (lf 113259898847256)) (node (lf 87971601793174) (lf 12953526433) (lf 131956832059566) (lf 16644333688))) (node (node (node (lf 9597722763) (lf 136353267253326) (lf 9597722763) (lf 9597722763)) (lf 100616656707719) (lf 7584096333) (lf 3195173)) (node (lf 10403111059) (lf 106114751766673) (lf 136903762043033) (lf 3342697)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 1612345848116297766) (lf 113260167282716)) (node (lf 35736342732825) (lf 1679561) (lf 134156727894194) (lf 102266795671606))) (node (node (node (lf 774704907479523466) (lf 868453) (lf 774704907479523466) (lf 774704907479523466)) (lf 12416589993) (lf 8929188018558074372242) (lf 3506487)) (node (lf 17044108140551) (lf 133603213631667) (lf 14832722075) (lf 3187075)) (node (lf 102814874558603) (lf 9150449853405299277976) (lf 66528037642313) (lf 117658348077086)) (node (lf 106113677910161) (lf 127007083520135) (lf 9150688575524852891828) (lf 13087752250))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369453626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938201) (lf 8486430125394151096454) (lf 1693419988130136120)) (node (node (lf 43432789811215) (lf 16242221170) (lf 43432789811215) (lf 43432789811215)) (lf 15637749897) (lf 7852499029) (lf 3440961)) (node (lf 30238650327059) (lf 8929061900174174208146) (lf 14765605018) (lf 85771570872336)) (node (lf 102815008776331) (lf 12550824091) (lf 136904835915945) (lf 10604068894))) (node (node (node (lf 4764917767) (lf 133053792796736) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 1663051) (lf 2007261)) (node (lf 113810124955787) (lf 1941677) (lf 1540278906820018198) (lf 3457359)) (node (lf 100615985488019) (lf 1396146674501828646) (lf 123709890863261) (lf 133050571571216)) (node (lf 14832345237) (lf 1581229) (lf 1941613) (lf 14362632278))) (node (node (node (lf 110511187370119) (lf 16241942642) (lf 110511187370119) (lf 110511187370119)) (lf 1026919682631073954) (lf 5302181903) (lf 3326229)) (node (lf 3422724115) (lf 62126769446959) (lf 66526963769429) (lf 3514795)) (node (lf 84122774184073) (lf 35737953558553) (lf 1089996469384528034) (lf 10201415704)) (node (lf 18144022470681) (lf 680003) (lf 132506990739632) (lf 13087653934))) (node (node (node (lf 11476787339) (lf 14362165334) (lf 11476787339) (lf 11476787339)) (lf 127005875298439) (lf 7584096273) (lf 3309863)) (node (lf 14161436819) (lf 132504104607889) (lf 123709622395033) (lf 3539313)) (node (lf 17044376608787) (lf 106115288703129) (lf 15638257863) (lf 131951865233436)) (node (lf 35736342700049) (lf 1026937276964864194) (lf 66528306159701) (lf 117659958689846)))) (node (node (node (node (lf 1597575) (lf 133053390143546) (lf 1597575) (lf 1597575)) (lf 106113677861009) (lf 598087) (lf 136905641107641)) (node (node (lf 25840603750407) (lf 131956831289446) (lf 25840603750407) (lf 25840603750407)) (lf 58827831894059) (lf 16443416787) (lf 3547567)) (node (lf 47830836371463) (lf 7852171285) (lf 53332555702301) (lf 100065222246416)) (node (lf 12550627467) (lf 12953542837) (lf 132506789159081) (lf 11677319203))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 434211) (lf 113813212455051) (lf 3187075)) (node (lf 113811198828687) (lf 1360113478899417102) (lf 118761685926086) (lf 3277139)) (node (lf 118208171532423) (lf 101717107957911) (lf 1843297) (lf 10939990040)) (node (lf 1288047087694594070) (lf 864793395117523100) (lf 1080994217999302828) (lf 868387))) (node (node (node (lf 110512261243017) (lf 123159127523406) (lf 110512261243017) (lf 110512261243017)) (lf 30239724199943) (lf 113813011087502) (lf 3391773)) (node (lf 3422773267) (lf 62126769446929) (lf 136903762043093) (lf 3359079)) (node (lf 119307280507017) (lf 66524816023605) (lf 1876195) (lf 86871887822876)) (node (lf 18144022437905) (lf 1728707) (lf 7852679219) (lf 11677769774))) (node (node (node (lf 13624500363) (lf 15369764960) (lf 13624500363) (lf 13624500363)) (lf 3825606697) (lf 133605092925651) (lf 3506479)) (node (lf 86321931657363) (lf 8855301943827497287824) (lf 8265118743802991411352) (lf 3252619)) (node (lf 32437673615371) (lf 136902151184553) (lf 127008828350631) (lf 95668115193886)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 16712114419) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 113262583201856) (lf 1335443) (lf 1335443)) (lf 7084274890716363292816) (lf 7047028745) (lf 136905573990584)) (node (node (lf 87420906365067) (lf 16241279082) (lf 87420906365067) (lf 87420906365067)) (lf 102816082649227) (lf 16443482325) (lf 3293509)) (node (lf 100615582834835) (lf 16443154611) (lf 1843421) (lf 13087408144)) (node (lf 10477894764999764770828) (lf 12550840477) (lf 8855486620552901755048) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 1876163) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 1679437) (lf 3293443)) (node (lf 1187857) (lf 11879702671) (lf 118761685827734) (lf 3490135)) (node (lf 7895918115861830975622) (lf 101167352135830) (lf 15101296856) (lf 105563317338136)) (node (lf 87421577519247) (lf 175926222913568) (lf 1892559) (lf 16241279011))) (node (node (node (lf 2885902347) (lf 13825294414) (lf 2885902347) (lf 2885902347)) (lf 88859811084653856798556166) (lf 7584096335) (lf 3490079)) (node (lf 10403094675) (lf 106114751783081) (lf 123709622509721) (lf 3539303)) (node (lf 119309428072601) (lf 101717107974297) (lf 1892455) (lf 102265050841116)) (node (lf 53328528793617) (lf 1646787) (lf 134706483585203) (lf 131953073193006))) (node (node (node (lf 112710479093899) (lf 133055940280416) (lf 112710479093899) (lf 112710479093899)) (lf 12416524455) (lf 14430134419) (lf 3359031)) (node (lf 1237015) (lf 133602945179827) (lf 9150593986187708924056) (lf 3473785)) (node (lf 10671595675) (lf 9150449853405433594024) (lf 66528037642343) (lf 10603749406)) (node (lf 88521357598865) (lf 113812943986823) (lf 16443662517) (lf 136351656640566)))) (node (node (node (node (lf 1543626759) (lf 15369502784) (lf 1543626759) (lf 1543626759)) (lf 319523) (lf 15638143177) (lf 942139)) (node (node (lf 113809185431687) (lf 136355683172466) (lf 113809185431687) (lf 113809185431687)) (lf 1417387) (lf 48934106488855) (lf 3342663)) (node (lf 118208171548823) (lf 1482901) (lf 1810589) (lf 15369109520)) (node (lf 121506572230805) (lf 1532061) (lf 7315742763) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 1597546) (lf 84122371432583) (lf 84122371432583)) (lf 1876137) (lf 13758980237) (lf 3482023)) (node (lf 792721505079378060) (lf 1450033) (lf 53332287348809) (lf 3375457)) (node (lf 7896026205551422750854) (lf 1515577) (lf 123709823844512) (lf 117657945423896)) (node (lf 87971601793166) (lf 106115221553312) (lf 1974385) (lf 100067235512366))) (node (node (node (lf 10403029131) (lf 123159664394326) (lf 10403029131) (lf 10403029131)) (lf 127005875314855) (lf 6510190609) (lf 3260709)) (node (lf 12013723795) (lf 132503030833297) (lf 136904298930389) (lf 3285391)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 1612345848116068390) (lf 117658213859356)) (node (lf 53328528777241) (lf 1745097) (lf 134156727763122) (lf 105565330604086))) (node (node (node (lf 918828892453707914) (lf 1876074) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653513) (lf 1744981) (lf 3522871)) (node (lf 30238650343447) (lf 133602945163411) (lf 14161633435) (lf 3219847)) (node (lf 10537361547) (lf 1531963) (lf 108807456308923179341512744) (lf 123155906297886)) (node (lf 123705863954577) (lf 127008023109831) (lf 2039929) (lf 113262180548666))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 106113677893777) (lf 8486466154191170060422) (lf 1693419987324829752)) (node (node (lf 43433863553039) (lf 16643981413) (lf 43433863553039) (lf 43433863553039)) (lf 8560118009301034123400) (lf 7852433429) (lf 3473729)) (node (lf 47830836371475) (lf 3825639475) (lf 14094516378) (lf 86871082516496)) (node (lf 10671579275) (lf 12550758555) (lf 128108608430249) (lf 131951999451166))) (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 1400995) (lf 58829174300683) (lf 1941725)) (node (lf 113811198697611) (lf 1433647) (lf 119311441748119) (lf 3490127)) (node (lf 118208171532435) (lf 1396146674501828630) (lf 15101304989) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 1581213) (lf 16175177933) (lf 15033720928))) (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 1504245711217672206) (lf 3424537)) (node (lf 1812127763) (lf 62125695688721) (lf 66526963769417) (lf 3539297)) (node (lf 101715631349911) (lf 66524816023607) (lf 827491) (lf 131951596797976)) (node (lf 18144022470673) (lf 811075) (lf 1990771) (lf 113261375242286))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 8486322024707362447522) (lf 1728595) (lf 3359023)) (node (lf 29139004497941) (lf 8855301943827497320616) (lf 136904298930329) (lf 3277173)) (node (lf 17044376608779) (lf 136902151184565) (lf 15638257831) (lf 133051376877596)) (node (lf 53328528744465) (lf 1630279) (lf 66528306159669) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 123705863905425) (lf 7047028807) (lf 136904835801273)) (node (node (lf 43432789794823) (lf 133056342933606) (lf 43432789794823) (lf 43432789794823)) (lf 58827026554891) (lf 14832836821) (lf 3178821)) (node (lf 47832447049751) (lf 12416622771) (lf 1567303803253391388) (lf 102264245534736)) (node (lf 6862900449933387776138) (lf 12953542829) (lf 136904835670185) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 434217) (lf 13758980235) (lf 3195139)) (node (lf 7600842263877932630150) (lf 1360113478899384334) (lf 972895731106496662) (lf 3359063)) (node (lf 118209782210711) (lf 100617327796375) (lf 6510321697) (lf 95667712540696)) (node (lf 1288047087694594062) (lf 1581121) (lf 1974503) (lf 1335402))) (node (node (node (lf 1138699) (lf 13825253454) (lf 1138699) (lf 1138699)) (lf 56628540203047) (lf 6510207053) (lf 3359007)) (node (lf 5570256915) (lf 106114751783085) (lf 119311441764505) (lf 3424615)) (node (lf 119309428007063) (lf 66524816023593) (lf 1908965) (lf 10940022812)) (node (lf 35736342749209) (lf 1859779) (lf 7718199347) (lf 15369355310))) (node (node (node (lf 24740957888523) (lf 126458870415456) (lf 24740957888523) (lf 24740957888523)) (lf 7046832169) (lf 16309199059) (lf 3522863)) (node (lf 99516339658901) (lf 1466419) (lf 9150593986187843240088) (lf 3375481)) (node (lf 87421711769747) (lf 136902151184537) (lf 15503777959) (lf 100066161770526)) (node (lf 88521357631633) (lf 98531217785703672605851654) (lf 136905641320661) (lf 12214681654)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 8265006124671624773784) (lf 14564270279) (lf 136904768684216)) (node (node (lf 113809185431691) (lf 16643981418) (lf 113809185431691) (lf 113809185431691)) (lf 837765199746654370) (lf 14832803989) (lf 3342661)) (node (lf 118207768879251) (lf 1515701) (lf 15101304989) (lf 113259361976336)) (node (lf 10805813403) (lf 1532085) (lf 9150634525732254580904) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 1482915) (lf 761933) (lf 3326211)) (node (lf 6493974569610265067656) (lf 96218744414351) (lf 118211594469526) (lf 3539287)) (node (lf 7896026205551489900690) (lf 828762948696850582) (lf 123709823844512) (lf 10201096216)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 1892527) (lf 16241680498))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 100617059377319) (lf 6510206993) (lf 3522847)) (node (lf 12013707411) (lf 97318524493969) (lf 136903762043081) (lf 3211625)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 57731273252903) (lf 105563585773596)) (node (lf 53330676293663) (lf 1679555) (lf 133605898215603) (lf 133052584837166))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 11342766217) (lf 133605092909203) (lf 3424567)) (node (lf 17044108140563) (lf 133603213615283) (lf 14832787659) (lf 3506553)) (node (lf 102814874558611) (lf 9150449853405433594008) (lf 66527500755017) (lf 13087522846)) (node (lf 106113677910169) (lf 127008023060679) (lf 16712114389) (lf 105565599039546)))) (node (node (node (node (lf 2617368583) (lf 126456722931776) (lf 2617368583) (lf 2617368583)) (lf 352291) (lf 14564270217) (lf 876603)) (node (lf 96217938927759) (lf 1450157) (lf 1540279456911474758) (lf 3342667)) (node (lf 100615582834823) (lf 2007221) (lf 15101305045) (lf 126453501706256)) (node (lf 10537361549) (lf 12953493661) (lf 7181459531) (lf 13825064995))) (node (node (node (lf 92918464454791) (lf 16107044931) (lf 92918464454791) (lf 92918464454791)) (lf 1482925) (lf 15906611405) (lf 3514795)) (node (lf 792721505079378056) (lf 35737416622125) (lf 66526963769431) (lf 3440993)) (node (lf 1253401) (lf 35737953558581) (lf 1859683) (lf 123155503644696)) (node (lf 87971601760398) (lf 1597507) (lf 1657386792527921200) (lf 102266258800686))) (node (node (node (lf 11476770955) (lf 14362124374) (lf 11476770955) (lf 11476770955)) (lf 127004935774343) (lf 7584096329) (lf 3309861)) (node (lf 14161207443) (lf 106114751733905) (lf 123709622493337) (lf 3375473)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 1612345298024710182) (lf 123155772080156)) (node (lf 35736342732817) (lf 1876169) (lf 1099011914909499570) (lf 12214362166))) (node (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 15637815465) (lf 6241820755) (lf 3350935)) (node (lf 47830836387863) (lf 133603213598867) (lf 14765670602) (lf 3416479)) (node (lf 12550643867) (lf 3959840795) (lf 108807751456828358694338600) (lf 10604027934)) (node (lf 123708011454623) (lf 118211393151111) (lf 66527500640313) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 12483117114) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 8486466157489704943750) (lf 136905641238745)) (node (node (lf 25840603750411) (lf 16644874360) (lf 25840603750411) (lf 25840603750411)) (lf 1400875) (lf 14564368595) (lf 3506497)) (node (lf 47832446984211) (lf 7852171315) (lf 1810525) (lf 10939924496)) (node (lf 12550660251) (lf 102816351084699) (lf 136905372803273) (lf 133051511095326))) (node (node (node (lf 10134560903) (lf 13825065027) (lf 10134560903) (lf 10134560903)) (lf 1466531) (lf 12175328511995280900106) (lf 16376496348)) (node (lf 96217938911367) (lf 26941189316623) (lf 119311441649815) (lf 3539279)) (node (lf 118209782145171) (lf 1396146674501730326) (lf 14832803997) (lf 85772107743256)) (node (lf 1302559) (lf 1482909) (lf 16175177901) (lf 1876131))) (node (node (node (lf 110511187435657) (lf 16644595832) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 13893197967) (lf 3490073)) (node (lf 3422740499) (lf 62126769446957) (lf 66526963769369) (lf 3309923)) (node (lf 119307817394327) (lf 66524279136297) (lf 860261) (lf 133051108442136)) (node (lf 35736342749213) (lf 1630403) (lf 7852679267) (lf 117659421818926))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 8486285992611741450374) (lf 12470512450370236071954) (lf 3440943)) (node (lf 46731190542357) (lf 8855234388183685070992) (lf 136903761928345) (lf 3309941)) (node (lf 32437673631771) (lf 136901614280857) (lf 15504007367) (lf 136349911810076)) (node (lf 53330676293657) (lf 56630687899719) (lf 66528305913909) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 12885450816) (lf 1335435) (lf 1335435)) (lf 123708011454617) (lf 4899528713) (lf 136905574121688)) (node (node (lf 43433863667727) (lf 136354877866086) (lf 43433863667727) (lf 43433863667727)) (lf 102816082665643) (lf 16443449557) (lf 3227973)) (node (lf 47832446984199) (lf 1482931) (lf 15101305045) (lf 105562780467216)) (node (lf 1286173) (lf 12953542813) (lf 9150666052579048063176) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370633250) (lf 13893197963) (lf 3227907)) (node (lf 7600842271574581174410) (lf 1360112928808026126) (lf 118761685926038) (lf 3424599)) (node (lf 118209782145159) (lf 828762948696850582) (lf 1585320401323098144) (lf 100065759117336)) (node (lf 1288047087694561294) (lf 175926222979120) (lf 1974479) (lf 16107044899))) (node (node (node (lf 1812062219) (lf 15369617486) (lf 1812062219) (lf 1812062219)) (lf 56628003266567) (lf 7583948877) (lf 3440927)) (node (lf 5570453523) (lf 97318524526737) (lf 123709622509769) (lf 3457383)) (node (lf 119307280490633) (lf 66524816023577) (lf 1941733) (lf 95667980976156)) (node (lf 53328528793625) (lf 696393) (lf 134706483716307) (lf 126455514972206))) (node (node (node (lf 86321394720907) (lf 15033253984) (lf 86321394720907) (lf 86321394720907)) (lf 7046897705) (lf 14295916691) (lf 3309875)) (node (lf 117108525703317) (lf 92487031319405306755432466) (lf 9150562459341049888920) (lf 3424633)) (node (lf 87421711769739) (lf 136901614182553) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 106113677910173) (lf 98531217821732469624815622) (lf 136905641320629) (lf 131953610063926)))) (node (node (node (node (lf 873787397950750854) (lf 123158187999296) (lf 873787397950750854) (lf 873787397950750854)) (lf 8265006124671624773776) (lf 15638012103) (lf 1121530463204868280)) (node (node (lf 87420906365063) (lf 133057014022256) (lf 87420906365063) (lf 87420906365063)) (lf 783720904639398026) (lf 16443416725) (lf 3162439)) (node (lf 87421443301511) (lf 12416622741) (lf 1810645) (lf 117657408552976)) (node (lf 121506840682651) (lf 12550774941) (lf 9150666052578913616040) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 1417385) (lf 14832738507) (lf 3350935)) (node (lf 720655664502898824) (lf 11745452175) (lf 1777753) (lf 3244381)) (node (lf 7896026202252887867526) (lf 101167352037526) (lf 15101296800) (lf 13087473688)) (node (lf 720663361889681550) (lf 12953526449) (lf 1695919) (lf 16643981347))) (node (node (node (lf 5033517067) (lf 133054732320846) (lf 5033517067) (lf 5033517067)) (lf 96218610196615) (lf 7583948817) (lf 3178789)) (node (lf 14161191059) (lf 132503030849705) (lf 119311441666201) (lf 3309929)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 1612345848116297798) (lf 13087506460)) (node (lf 18143888220177) (lf 1745091) (lf 134156727894226) (lf 136351119769646))) (node (node (node (lf 112710479126669) (lf 15436914790) (lf 112710479126669) (lf 112710479126669)) (lf 15637749927) (lf 16309182611) (lf 3473719)) (node (lf 30238247673875) (lf 102816619585683) (lf 14832787611) (lf 3539321)) (node (lf 10537361555) (lf 9150449853405433495704) (lf 66527500754985) (lf 113260301500446)) (node (lf 123705863954585) (lf 118210990497927) (lf 16712114357) (lf 12482797626)))) (node (node (node (node (lf 4764852231) (lf 12885770304) (lf 4764852231) (lf 4764852231)) (lf 417827) (lf 15638012041) (lf 16443613405)) (node (lf 113810124972175) (lf 11879686285) (lf 1540279456911474710) (lf 3359055)) (node (lf 118207768879239) (lf 16443154581) (lf 123709890928797) (lf 9664544784)) (node (lf 121506572230797) (lf 1581237) (lf 7181459499) (lf 13825761358))) (node (node (node (lf 110510650499207) (lf 16107724912) (lf 110510650499207) (lf 110510650499207)) (lf 1876141) (lf 1062970472097464460) (lf 3547567)) (node (lf 792721505079361672) (lf 35737416622121) (lf 53332287348761) (lf 3473761)) (node (lf 84628054252200188107210772) (lf 66524279136309) (lf 106994141370980030466244642) (lf 15369175064)) (node (lf 87421510402190) (lf 581699) (lf 16175177961) (lf 105564793733166))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 100617059360903) (lf 6510157841) (lf 3326245)) (node (lf 12013756563) (lf 132504104607913) (lf 136903762026649) (lf 3457393)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 15638257891) (lf 15369207836)) (node (lf 53328528777233) (lf 1745101) (lf 133605831098546) (lf 13087719478))) (node (node (node (lf 17043571204103) (lf 16108003440) (lf 17043571204103) (lf 17043571204103)) (lf 12416524425) (lf 7852433491) (lf 3375425)) (node (lf 30238247673863) (lf 6863008549520194945170) (lf 120960373571738) (lf 3383707)) (node (lf 102815008776339) (lf 3959775259) (lf 136905372803303) (lf 15369224222)) (node (lf 88521223381137) (lf 127008023044231) (lf 1693419988130267224) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2244ec4710955 0x1efa44fc719058a 0x1c3a450c2c50596 0x228645087090586) (w 0x228e1df83c50aad 0x229610d82210ab1 0x1b2a453c2cb0e49 0x1bfc32646cb8dfe)) (q (w 0x6ac454c67f0c9b 0x21b42b988749157 0x22be37f867e915b 0x226443884c70e89) (w 0x180431d86f29163 0x18fc34446f38d9e 0xed431e86868d13 0x1bc437748b38ca6))) (q (q (w 0x180445bc683116b 0x180c31f86f69173 0x135c1f148bb8caa 0x22fe37f8664917b) (w 0x1af2460c64d0dd9 0x17fa461c6ef0de2 0x193435d48c58ae6 0x232637f86ec918f)) (q (w 0x1bbe31c86ef0c05 0x1c72465c6cb0dd9 0x1c12466c88b08c6 0x1972467c78508c6) (w 0xf4411786930d72 0x234e378868291a3 0x1992367c63b0d9d 0x23243394665915e)))) (q (q (q (w 0x1bce37985589193 0x1c7a46ac33b0665 0xbec19948d788c6 0x195631f865491b3) (w 0xed246dc24d0551 0x1b8432848dd8586 0x3cc19948df8cd2 0x238e231870e91c3)) (q (w 0xaaa472c11f0965 0x74438c428b8516 0xbf400b48e783aa 0x7ec0de48e9844e) (w 0x23b609681be91d7 0x6b2477c3450645 0xc3417f48f191be 0x23d6289881691e7))) (q (q (w 0x176a47bc4d90c29 0x22a40d748f98bd6 0x138c29c48fb8766 0x23fe08d81bc91fb) (w 0x1f1c480c11b0371 0x2ac0dd49038ed6 0x20b43d18016920b 0x24261ae8154920f)) (q (w 0x1a1c360c6c30d81 0x1a8e37086a29217 0x221c1b684e50c2d 0xeea370c54d0aa2) (w 0x1b0c352490d85be 0x18e631c86748d4b 0x1e540bb817b002d 0x5a487c17d0ff2))))) (q (q (q (q (w 0x5a3ccc8110f32 0x5a3d2c7a51062 0x14da3cac7f90f2a 0x138c26e83e30a42) (w 0x14741f147f98a72 0x10bc40949118a42 0x146421485029227 0x22f626688bc922b)) (q (w 0x19a248bc5130a6d 0x1a1415686698c76 0x204c2db87be9233 0x4400a818c9237) (w 0x1e9e3d38016923b 0x247e1e483cb09f9 0xc9a339c6ff0ce5 0x22dc30149219192))) (q (q (w 0x2496339867e9247 0x18f433c4927864e 0x24ae32983271253 0x24b62a785510c4d) (w 0x193c357c6f10d5d 0x1ab2498c4a1125f 0x24d637689338dfe 0xca249bc6390c9d)) (q (w 0x5a49cc6531252 0x19b23c8c7df0f22 0x1abc350463f8c7e 0x1f8c1a288688cdb) (w 0x14641f1493b902a 0x1f8c25e87f2927b 0x24cc35d493f8fca 0x18f631e86529283)))) (q (q (q (w 0x1ab2329c4d90c25 0xd1443a46ad915e 0x6ea457c7e5102e 0x5a4a1c1830146) (w 0x1e8c12149458306 0x1a341e8494790be 0x8bc31b865e9293 0x197e05081ba8c6f)) (q (w 0x5fc4a5c1110371 0x253e2f58612929b 0x1e8e3d1882d1289 0x152c4a2c5510bb1) (w 0x254e48583b292a3 0x12ba4aac187037d 0x28c3cc495788e6 0x88c113833892b3))) (q (q (w 0x60c05081be92b7 0x25664ac881292bb 0x257e1e383cb0969 0x17624b0c0ab037d) (w 0x24641d949638bd6 0x259e0c081b892cb 0x14ca34fc6ff0d3d 0x1bfe30a85871222)) (q (w 0x19424b4c5eb0c1d 0x1b3c358496b8d46 0xc7413e824292db 0x25be14e86130c2a) (w 0x25bc11182270661 0xeec2fd84e50dc2 0x3c2370c359041e 0xc6e18d84950346)))))) (q (q (q (q (q (w 0x6ba202c3c70809 0x10bc27e496f9262 0x25ce2b9855a92e3 0x5a4bac8b3035d) (w 0x5a4bbc78d0f86 0x3c24adc95f12b6 0x66e06984950336 0x1e7e414879f002d)) (q (w 0x175a188c31101e1 0x6ba4bcc54b0aa2 0x99a4bdc2ad11be 0x154430842678446) (w 0xbdc199497d8a9a 0x18ec36f497f8226 0x1f1c25e87d68c77 0xddc11c83748dbf))) (q (q (w 0xdde16083b486eb 0x46c4c0c1eb0371 0x261613982649307 0x12b24c3c3fd0071) (w 0xf8a4c4c3c70796 0x49400b498b88d2 0x19fc1d8498d8256 0x264637c8628931f)) (q (w 0x264e11780030cae 0x180a146c289051a 0x12440784995898e 0xaac33283b2932f) (w 0x18ac31480029333 0x18ae0c087a48c53 0x232619388c90c09 0x266e1a183450e91)))) (q (q (q (w 0x1efa132c22304c9 0x14024cec7bb068a 0xd24301499f830e 0x26561a489949343) (w 0x6f24d1c24d0ab9 0x7d439e49a58152 0x21d419088af0692 0xed449288ee934f)) (q (w 0x26ae1a283b49353 0x18124d6c46310a9 0x178431349af8ae6 0x9c413d89869363) (w 0x26d61a287709367 0x26de4088345108d 0x24f24dcc4630e2d 0x26ee27e893d8a2e))) (q (q (w 0xc924dec0dd0371 0x27061d889bf924a 0x5445e81150959 0x26c62d189b09387) (w 0x24f24e2c1890a01 0xc7431349c787e2 0x189c18e85f89393 0x273624584789397)) (q (w 0x19d633a88d30761 0x234e1e483cb0a09 0x1a34354c6f90d51 0x27462b88556939f) (w 0x14ca4e9c1fd0371 0x2ac4bb49d58a26 0xb0439049d78152 0xa9416189d98fa6))))) (q (q (q (q (w 0x276645089d893b7 0x20924eec4870a65 0x11c428249df8692 0x1b3637886cc93c3) (w 0xf8a4f1c5110a65 0x248430049e58a22 0xcc01b84b49243 0x27a624683e293cf)) (q (w 0x27ae01780370895 0x256640980a912b1 0x6fa4f6c4570e1d 0x10741f149ef8302) (w 0x133c1f149f1891e 0xff425a49f38992 0x27de0f8853693eb 0xde24fcc4e107c5))) (q (q (w 0x27cc29949fb846e 0x27fe260860293fb 0xba6175823705d1 0xdc2175c2ed0711) (w 0xa042c94a01861a 0x99a501c60f0c26 0xce4502c33304e6 0x1cdc3958016940f)) (q (w 0xc4c8868c8e57 0xc3c17f468d87a2 0x28262da85409323 0x6ea118c231002d) (w 0x14f42ec4a0b8126 0x283e17c8338941b 0xf641ef84ef0a71 0xcec2b886109423)))) (q (q (q (w 0x285617c83889427 0x189a50bc2bb0b85 0x16343074a19891e 0x24c0fd81ba9437) (w 0x15062a58540943b 0x12611d804907c5 0x14ba200c4150801 0x11c4257495392a6)) (q (w 0x239645e88e4943f 0x11b428084930bad 0x28860fb894c8927 0x184a511c4bf0a5d) (w 0x12ba512c60f0502 0xed2513c4b5082a 0x1c2a514c325124a 0x24bc24f4a2b8102))) (q (q (w 0x231c2974a2d8356 0x58428381ab145f 0x11c44f08a3189fa 0x141421b85009467) (w 0x37c1c1818c946b 0x28e607e81aa946f 0x14da51dc2f90bbd 0x1a42184a3d8422)) (q (w 0x6ba51fc50109fa 0x17e2520c325126e 0xec2521c3130ba6 0x13741f14a459246) (w 0x136c4fc44dd89c6 0x291e0b381aa93f3 0x28e407e84bf1261 0x1c040e287269493))))))) (q (q (q (q (q (q (w 0x29361fd84b49497 0x1762527c1f30379 0x5cc0dd4a5185f2 0x295622987c894a7) (w 0x6d604981f30369 0x24a619289290d65 0x6ac52bc9370649 0x127c49781ae94b3)) (q (w 0x297622987d294b7 0x434498c9310355 0x1dac0b7874e94bf 0x2da530c1cf03b6) (w 0x9c41334a6380de 0x299e0e4874e94cb 0x2912534c1cf0e59 0xd7419b4a6b8676))) (q (q (w 0xf42537c25914db 0x299c0d546958d2a 0x6fa533c16102fa 0x1b0c3594a718146) (w 0x29ce34483b08d67 0x7040dd4a758d8a 0x19ee345867a94ef 0x29e62558035095d)) (q (w 0xeea53dc48f0a65 0x12dc2994a7d8502 0x2a0633d832894ff 0x2a0e53c84030955) (w 0x2a16384809f0ed5 0x14ca543c4b70a5d 0xcc1334a8989a2 0x6aa545c3310666)))) (q (q (q (w 0x10f42994a8d821a 0x1a4c35c86e6951f 0x155a548c3d10bd2 0x9e419b4a938ae6) (w 0x1af4357849e952b 0x2a661ab8330952f 0x183a347c68f07a1 0x83c3964a9b8afe)) (q (w 0x2a763dd899d0692 0x1daa54fc5eb0c4d 0x263408a8a6994d2 0x1e363e1878d002e) (w 0x1cb24c6c2770b25 0x4842794aa181fa 0xf42551c4ab096a 0x26741d846938d26))) (q (q (w 0x7540f48a84954b 0x119c4e783d0950b 0x2a9e0c58504939f 0x1efa554c10d0649) (w 0x145c3134aa5954a 0x2ab653a852e9557 0x2abe30288b70761 0x6e228ec51d0c4d)) (q (w 0x24443134ab181b6 0x2ad649a849c9567 0x6b255bc34f1489 0xd0c1da4ab98106) (w 0xc4606a83109577 0xc0a2a0c2290a81 0x15442fc4303844e 0x150e11485428bf3))))) (q (q (q (q (w 0xc02203c3c7080d 0x89414a4301844e 0xa661128298852b 0x11e214bc225052d) (w 0xf1c20144798796 0xbfe11382fe8807 0x10c22d5c54f0b55 0x15342c844318792)) (q (w 0x163e2a6858e8b23 0x165a2c9c54d0b25 0x15342ca45978a9a 0x23ce11388f28b2b) (w 0x275a4ecc3ad13b1 0x88c4c249d78146 0x27c62a889f0930b 0x28224e6c3cb1399))) (q (q (w 0xf1c2004a098452 0x290e2a88a428803 0x17a22bdc5470af5 0xefc1f745e98a92) (w 0x109e1e0842687df 0xbba2bec5470af9 0x86c12842ef843e 0x119e1e1846684a3)) (q (w 0xfb2129c21b04a5 0xefc1f543ed877e 0x886110853e87d7 0x264229fc11d14dd) (w 0x8741464991844e 0x1bfe4be86fe851b 0xa319c6330005 0x18b400146358c6a)))) (q (q (q (w 0x18be31780028c5b 0x8ba001c6310005 0x196411746318cae 0x196632d822e8caf) (w 0xf42117c65d045d 0x1bf432543d18d22 0x191637886448c97 0x1922323c6c30c8d)) (q (w 0x1be434b46498d16 0x18b637d862c8cb7 0x18ba32bc6fb0cad 0x1bac347462f8dd6) (w 0xe36d80028cbb 0xf4232cc6db0cb1 0x1ae431943d18db6 0x1a2e35c86928c67))) (q (q (w 0x19c2321c67d0c85 0x19f431a46718cfa 0x88e11180168c6b 0x5a11ac235002d) (w 0x89400b42298452 0x89e1138016844b 0x5a119c233002d 0x1ea400b467d8ed2)) (q (w 0x1a463da80168d1f 0x5a349c7b1002d 0x1ee400b46978e9a 0x1b0e3d680168d73) (w 0x90a00bc707002d 0x3c12140098012 0x4e0098242801f 0x882121c79b0485)))))) (q (q (q (q (q (w 0x1e9a110c545078a 0xf342a045459066 0x150e2a585428db7 0x290a375c54b1411) (w 0xf3411446f18916 0x90e41982428453 0x1a3a33ec7750cf9 0x210c348468f906e)) (q (w 0x1a4e41f86928d23 0x1ae234bc7570d2d 0x20ec36146b9908e 0x5e38980168d87) (w 0x231237cc1cf1491 0x29ec2eb46fb956a 0x1f341f1846d0a1e 0x99a37ec7c30a82))) (q (q (w 0x2411340298052 0x15dc4684707801e 0xb409b45758aea 0x1c06e8a068aef) (w 0x1da614d82968e9b 0x34070879b8712 0x1ea634483b28f4f 0x1cb2337c6330cdd)) (q (w 0x7f40fb87bf156e 0x1f5c1c18195031a 0x175c2f085df01be 0x14cc25b85eb0382) (w 0x175c27e842d0a6e 0x14443e18541146a 0x1ec621685028f5b 0x1dac0868929093d)))) (q (q (q (w 0x2a7425b84ef03ee 0xbe43dd85370a66 0x1bf428883df05da 0x1f5c23887c708ca) (w 0x180c49a849e8f6b 0x1eec54e810d0f73 0x7dc0a3876b0666 0x14cc25b84ef02a6)) (q (w 0x1ed42ec85e10a6e 0x14441ef87c30a82 0x1eb423887c708ca 0x1ef23dac7d70dfa) (w 0x1f443da88338c3a 0x23460fb84ee8f6b 0xd0c504c3910f7d 0x127c35a867b064a))) (q (q (w 0xbb417c87bb0202 0x1ef42f585d91487 0x12dc272872d0c3a 0x11c43e387b513c6) (w 0x15043e887ad08ca 0x177a37ec6fd0f86 0x6b23d6c5d90916 0x1f4a3dac44512d6)) (q (w 0x16cc3e249e38b5a 0x143c2208a3e9493 0x29243e187cd07c6 0xa8c2d54a6f8dfa) (w 0x29ba28ec51d14f7 0x1f341f1850f13ba 0x81c29b4a6f8f86 0xa5a55ac523153b))))) (q (q (q (q (w 0x22dc3024abd80c6 0x244bb48b7876a 0x1f1255fc00f0026 0x115c4f14ac188ae) (w 0x1f40d649e38f8a 0x28361768a0c9587 0x2b1617d81230665 0x278a563c5610661)) (q (w 0x13bc23884fd0852 0x1bf451e820f0e12 0x1444299853707be 0x1f4c2d98ac093c7) (w 0x13bc10687090b5a 0x14cc29b83df0dfa 0x25da37eca6f0a22 0x2912560c127025e))) (q (q (w 0x10e45598ac98bc2 0x11c439684fd069e 0x278c3df86fd09a6 0x14dc29981c1096e) (w 0x29bc28887cd0f86 0x9c419846fd8fae 0x1da63b48a1493c7 0x28b2565c5111511)) (q (w 0x61c4194acd81fa 0x5843e88acd0ed6 0x12dc272872d0382 0x140c29b853308ca) (w 0x1f1c54f843909fa 0x29bc28886fd1596 0x29be1ff84b48dfb 0xec23dcc1010f71)))) (q (q (q (w 0x40424f48a99152 0x1ee61a487b89597 0x130407e81cb14b5 0x2b4653986b4959f) (w 0x195e32b86d50af5 0x25da36ac0970379 0x13f428080d900d2 0x1f42569c4af14f2)) (q (w 0x1bf456ac7d50c32 0x2b660fb88fe95af 0xb9a56dc0f30379 0xec2173c3bb053a) (w 0x29ec3134add8676 0x140a56fc5f514f7 0x189a570c42302c2 0x108c27e4ae38bea))) (q (q (w 0x38c3a64ae588ca 0x2b9e18e85f88e9b 0x189a574c0310969 0xe943df4ae795ce) (w 0x2bb62f885d695d7 0x254a55fc7cd157d 0x250424e4aef83c2 0x2bc608d84ae9283)) (q (w 0x149e293852907c5 0x2afa575caeb0e9d 0x2bce1cf83bb06d2 0x2866573848d1431) (w 0x2baa57ac1e70761 0x12ca575c1e703b6 0xc242f44af78236 0x11ac2eb43098c0a)))))))) (q (q (q (q (q (q (q (w 0xc242ff4af98be2 0x2bee2f985d88613 0x127425080c908cd 0x1c241718af28193) (w 0x7040f081df0f7e 0x1432579caeb0e5a 0x3a286c65d0d6e 0x47c25a465d873a)) (q (w 0xb8c1dd46b787fe 0x2bfe21d80b695fb 0x1e34095811f14d1 0x29a60978a6e8f1b) (w 0x14ba537c47115a5 0xc440ad490b9216 0x2c06546876a95a7 0x6aa581c5c9093d))) (q (q (w 0x1e6a582c0f30caa 0x13ec21c86270ba6 0x16b452e4b078862 0x2c2e03584309613) (w 0x14ba586c6230bb5 0x18743e84a97952e 0x28ea588c7bd161f 0x1eea589c7c30a82)) (q (w 0x1dac0e48b1314be 0x5840be81870e9e 0x2c443e783e90a02 0x1f1c36f8ad51612) (w 0x150431185d69623 0x2c2458887c31627 0x2bcc1d84b1195aa 0xe443a787bf133a)))) (q (q (q (w 0x1ac50a83990736 0x140c22987d3160e 0x1efe35a86890882 0x142422880890d19) (w 0x41429781ad086a 0x1dac00c8a670392 0x5f40c389770e9e 0x1ef43df81610316)) (q (w 0x1f043e587d10c3a 0x1ad432a84770f16 0x119424e86af0d7a 0x2b543eb87cf07d2) (w 0x1f1c58486df1622 0x2bcc1cc87bc8d1b 0x1f4c28d874f161e 0x1a3428384530a5e))) (q (q (w 0x119424e86af0d7a 0x2c243e783e91622 0x12ca346c6df0f8e 0xc3c180478b87fe) (w 0x177a3e5c3890f7f 0x12d41ff85410706 0xf641ef84f3023e 0x1ef40c48977147e)) (q (w 0x140427e8069161e 0x1f0c56a847114de 0x299e346852b0882 0xbe43dd83490649) (w 0x16b42a04af385da 0x1b1433d8af30bbe 0x3cc3968aeb0a5e 0x1f0c25584b509ae))))) (q (q (q (q (w 0xfd45894aeb8a0e 0x12dc5754af388e2 0x1f0c49e8af30956 0x297423887d70f9a) (w 0x299c58787bd15aa 0xbd42ec468d8d1a 0x38423c4a678be6 0x37c1994aeb8a06)) (q (w 0x2c1e1f4849c95e7 0x11e43d3c0e30f4d 0x1a3448b87c8961f 0x1a3456b87c89623) (w 0x2c4e218850295af 0x28fc23c800d01c2 0xf6422087c3162b 0x14ca58bcad707b6))) (q (q (w 0x1f2456b8b17099e 0x1a343e485130d1a 0x138c550849e95af 0xbe41984aa1896e) (w 0x57c06880f0962f 0xe6455f40d182ba 0x290e2328a429633 0x2c2e2818b0b0711)) (q (w 0x5845854b1b830e 0x290c58d876b159a 0x18743de8a3f08ca 0x138c3e3872d0fa2) (w 0x1f0c29984b7099e 0x2b5c37e83d90882 0x2c440e0868d0f92 0x1a3634687c90a26)))) (q (q (q (w 0x1cb404981e50e11 0x6e448181bb0f1a 0x240e0e087c70ed6 0x189a521c3f70965) (w 0xc341814ad78b4a 0xf8a585c339066e 0x1e2a265c4d50996 0x137c1f144d5825e)) (q (w 0xdb41dd4b1189ce 0x2bae57584fc9637 0x184258ec1770a01 0x297258fc5f706aa) (w 0x1ec05c4a5d8b4a 0x2c8e17b83389643 0x160c592c35f0c29 0x2ca6022815c964f))) (q (q (w 0x1eea595c4371511 0xd7c1b7872d0202 0xe9c1d48abe965b 0x2cbe23b85de957f) (w 0x13f2598c93d153d 0x2a7a599c43d0872 0x2ccc2654b358a32 0x2cd62658b3508e2)) (q (w 0x1eec1928b2d1631 0xcec176830d05f2 0x2c2658487c8965b 0x24f41f18a5d153d) (w 0x1ef459686110836 0x127435a867b0c3a 0x175c2ec8465090e 0x2c243e7854107d2)))))) (q (q (q (q (q (w 0x17ac3e88b350f8e 0x2b543e687c3096e 0x6ea52ec7c90d1a 0x7543a7876b02fa) (w 0x2c623a7c1c103c2 0x169454f4b09862a 0x2c66236893d07c6 0x15fc2c385410bae)) (q (w 0x1f343e18a550fa6 0x2b5452e85eb0c1e 0x140984a558d1a 0x1bf427089d494bb) (w 0x1a3652a868d15aa 0x295604f81ed0375 0x6f2596c27d0b25 0x1c24530809f0f1a))) (q (q (w 0x73c0f2876b1206 0x2baa3c6c4990382 0x17d450149038852 0x2544bb4a6187b6) (w 0x12fc5654b378136 0x2b7e56f83e29597 0xf8a59cc3df1205 0x1d3a571c93d15c6)) (q (w 0xac0ad474f950a 0x140a542c405006a 0x8c1f64b3b8a4e 0x14ba011c49f093a) (w 0xb2431b48c39186 0x5840d642c9858e 0x2cfe08681ae967b 0x175a4cec3911339)))) (q (q (q (w 0x16cc2a08b4188e2 0x17ac34687c50f86 0x29225a1cad50fae 0x275c4aa4a498d1a) (w 0x1eec086876b13af 0x127c3de80f305f2 0x176423280e30c3a 0x24cc52485410bae)) (q (w 0x1a343e287c30d76 0x28225a2c7d10bd6 0x14bc30e87bd0e9e 0x2d0c3e38b450e9f) (w 0x1a343e287d70fa2 0x28ca504cad50f92 0x1cb4217876b0f1a 0x1f140908ac1025a))) (q (q (w 0x14023c6c0f30d1a 0xbe44ce4a3381be 0x18143de85e10bb2 0x1af445a861d118a) (w 0x1f442a0874f0ae6 0x1f0c5048a490f9e 0x2b543e4868d0f8a 0x49c257474f8fa6)) (q (w 0x17b42eb499d88ea 0x187458487bc8bdb 0x1d3c25b8a250c26 0x1f443eb8ad50bd6) (w 0x22744e38a6e9413 0x17ec36f87cd0f86 0x1f143a784b71412 0x16bc56a87c90d1a))))) (q (q (q (q (w 0x13a23a7c68d0f8a 0xe224e3c3d907be 0xe0c2804a0985fa 0x17c423685dd1583) (w 0x2a961c88aa49687 0x2c725a2c68b0dcd 0x16945734b1d88ee 0xdbc30a4b4787be)) (q (w 0x23044ca4b498b06 0x1e343b587bb0356 0x25dc25a812b01e6 0x13cc2f080df07e2) (w 0x150457c85d70bbe 0x58445e872d0b66 0x25c428087d70852 0x11c425b8b3509fa))) (q (q (w 0x1f243e687c314de 0x1f1456a874f0a0e 0xa8c1d5478d8d1a 0x2afc1b3836d1612) (w 0x2a7c51286130e5a 0x12dc36f84bf0bd6 0xe0c41946df8f8e 0x176415185ab122a)) (q (w 0x1f4434687c50c4e 0x61c58087ba8e5b 0x1f362808a3b02c2 0x10bc27d87691549) (w 0x1bec59b83e50896 0x19543e6846508ee 0x118c37b87090d12 0x1f5c30e88c50f7a)))) (q (q (q (w 0x1f4c39685e10bd6 0x1b7c3e885410b5e 0x1e343e38a490f9e 0x1a343e287c315aa) (w 0x14b43a785070f92 0x2bda296c7c90e9e 0x48c0dc46df917a 0x1c2608083268df7)) (q (w 0x27e4268851115d5 0x1dac07989d68e9f 0x119423b8aa1093e 0x1ef432a89330f9a) (w 0x231430e86f70dda 0x15043e9872d0bc2 0x1f1c2d985af0f9e 0x1bf427084cf0fae))) (q (q (w 0x12dc0e087d115aa 0x14b428985330a6e 0x14b63e1868d0f8a 0x24422a0c5f70c25) (w 0x1a3629c853709c2 0x88a37ec18d0a01 0x6fa396c03301ba 0xff4259478d8256)) (q (w 0x171c2cc82208f7b 0x171e231870a8b33 0x1e423e2c4530fc1 0x115c38547c982da) (w 0x114c3f247cd8fc2 0x114c3f747cf8fde 0x1f4e1a787f28fa3 0x1fba419c4570fc1))))))) (q (q (q (q (q (q (w 0x5bc3e447c58f8a 0x171e2e387ee8f93 0x25de263834f1559 0x18d24ebc6650555) (w 0xf8a524c16902d6 0x8ba28fc5230a3e 0x141215fc2bd057e 0xc3c1c44a6f830e)) (q (w 0x4c00787909543 0x84a552c0090fd2 0x121c2eb4abf89ba 0x12344f24ad5891e) (w 0x140c07084fc93cb 0x25be07e896e95ef 0x2c060b881f10375 0x13c2584c5070a5d))) (q (q (w 0xc22276c4ed07b6 0x1fa45524309968a 0x2a961b483ba89e3 0x15cc45b4b3785ba) (w 0x232c2ad48b78586 0x22d446248cb8c0a 0x26c04a8790968b 0x1e444748b2e9697)) (q (w 0x17bc2ec4b4d8fbe 0x7e41dd45ef85ea 0xd8c1b484f0969f 0xc1c37385e896a3) (w 0x2d560ef874a96a7 0x2d5e1fe809b0895 0x27ba5acc93d0a01 0x1ac28149ef824a)))) (q (q (q (w 0x2d76196838896b7 0x89a493c9270769 0xc4c17f4b5f81b6 0x259a5b0c5df0bae) (w 0x10542014967824a 0x2d9625a84af16c7 0x115c38c4b6788e6 0x2dae23885de96d3)) (q (w 0x11c42eb83130bbd 0xc4c17f85de8627 0xa4c3e54b6d88e2 0x249e1a1892696df) (w 0xff44fa84870965 0x18ae0c2862a96e3 0x1caa5b9c1250371 0x6ea092c73b024a))) (q (q (w 0xfd41f14b75830a 0x9cc181833296ef 0x2de658582670472 0x93e12782491325) (w 0xbaa162c2c50e19 0xbae1548329050e 0x2aea4c9c97d110d 0x19941544abb8586)) (q (w 0x106c20b84b28ccb 0x19fc339832296f7 0xc541dc837096fb 0x2d8a5bfc613144a) (w 0x2d8e25a84af0062 0x10e457386070c4d 0x2dec1f1893d0a06 0xbc4af85430ade))))) (q (q (q (q (w 0x6fa3c5c78b0062 0x140a5c0c18101ba 0x241a5c1c1730a36 0x140a5c2c1290246) (w 0x2e1e55384790912 0x3409b4b89885e 0x17844624b8b800a 0xcc40948b5e971b)) (q (w 0x1b6c2ec4b8f866e 0x11e45c9c6231723 0x2a9c28184890b66 0xa6c14b800d085e) (w 0x21b25cac1870712 0x11b45ac4b97849a 0x9141544b9987c6 0x2e7620b84049737))) (q (q (w 0x1c325cfc4150809 0x204a5d0c7fb08ae 0x2e9640b8ba388a6 0x1c125d3c4550e41) (w 0x1c525d4c085011e 0x2ea65d487770102 0x1f925d5cb691095 0xfa44b74b97972e)) (q (w 0x2ebe086849e975b 0x1c3a5d2cba51041 0x2ec640b877103a6 0x1ddc5d9c4530ef5) (w 0x2ede229885a976b 0x5c40dc4bb990ca 0x2ef63e787e09777 0x1fec3bb81670eb1)))) (q (q (q (w 0x2f0607d8974977f 0x29025dacbb50f09 0x114c3bb4bc3821a 0x21225e3c785178b) (w 0x1dc25e4c86508a6 0x1a425e5c813011e 0x2f36441800f0012 0x2f3e16982cd0011)) (q (w 0xb3616982cd0e0d 0x200c00780090f29 0x2f4e0c3838897a3 0x28fa5eac1811295) (w 0x11543864bd78b6e 0x2f460098bd097b3 0x1dda5edc4530ff5 0x3c33e4bdd88ae))) (q (q (w 0x1dfc009877f0012 0x2f8622b870497bf 0x2400780130f31 0x29c3cc4be39036) (w 0x4440bf81be97cb 0x2f960508be497cf 0x1c3c40b84551025 0x238e0f988e297d3)) (q (w 0x2bc657881530379 0x99a5f5c8c30c05 0x2fb60de89a50156 0x2fbe0bf81830f31) (w 0x2fc640e83e91029 0x10c25f9c1f30da9 0x2fd62828a350156 0xce25fbc2a30c4d)))))) (q (q (q (q (q (w 0x9cc15c4bf981be 0x11544d64bfb84f2 0x60c0bf87a4935b 0x118c3864bfd8ffe) (w 0x2bc2600c80917ff 0x1bac2ec4af18232 0x30160b68b729807 0x2dca603c9f30a71)) (q (w 0x28400b4b7382fe 0x2082604c0a7013a 0x114c3904c0b9746 0x1c7c1678706981b) (w 0x28d42184c0f90f6 0x29c0df4c118a0a 0x27ba60ac12b1827 0x3054112847317ea))) (q (q (w 0x27be149818711a6 0x22425fac45510dd 0x97c19c4c1588c6 0xd941b58008982f) (w 0x306e21c89f29833 0x4b4049809712b5 0x307e22a871e983b 0x1b6a610c4630e45)) (q (w 0xc041c44c238b5a 0x309e1f487e0984b 0x1040ae899702a9 0x118c3804997822e) (w 0x30ae13d81549853 0x2da64258b6910e1 0x26b64d68c0d0e29 0x26f46084b6996d2)))) (q (q (q (w 0x115442949bd801a 0x30b61b583ba981b 0x30be2578a790261 0x95c618c0990571) (w 0x106c4c64c3385aa 0x14e24c6c6110c26 0x1dd44884c358382 0x15cc2de4c378efe)) (q (w 0x2f7a61dc2c31873 0x14e261ec2db05c2 0x161c2e14c3f8422 0x310e034818c9883) (w 0x16562e185ad0b29 0x170a622c5871279 0x311e30a861f04f2 0x1dd448884e11436))) (q (q (w 0x2892624c5890efe 0x1c22623c589188e 0x1b143bc824d0cf6 0x14bc265876b0f02) (w 0x79c2d285b10b5a 0x1dc4394876d0b86 0xdac1b7835f04f2 0x1dec28385890676)) (q (w 0x1dd43bf84b71892 0x1ddc22a87048e13 0x187c2e185af187a 0x162462387090c22) (w 0x1e0a384cc490ef6 0x28fa3b5c7870c32 0x24cc56584650b5e 0x1de40f383b10cfe))))) (q (q (q (q (w 0x132c3b887290eda 0xcec1b5836f06be 0x1dd431386110b4a 0x1daa623c5890efe) (w 0x1c246238c498bd6 0xe6c109868c8e13 0x16942e18391187a 0x1c243bd89f909ca)) (q (w 0x1c262c4877f0eea 0x2f7c3848c491449 0x186c3c34709872a 0x1dbc30e8782987b) (w 0x1402384c709188f 0x106c2cb4c4982fa 0x1ee22cbc60d0502 0xd6c198460d8982))) (q (q (w 0x203426087308f73 0x1fcc260872e9897 0x313e1ad8614989b 0x314625e84c10e79) (w 0x31443a484bf10e9 0x216c263873a98a7 0x315e1ab83ba98ab 0x2fe437d4c5985a6)) (q (w 0x6141114bf98246 0x31544344c5b8302 0x256c4834c5d98a6 0x2f765ee878498bf) (w 0x13fe288842d09fd 0x318625584171505 0x318e43784bf0e85 0x31963a384bf10e5)))) (q (q (q (w 0xc0a633c6db0bbd 0xc0e19b833101b6 0x317a634c4dd0a71 0x4b4476818302fe) (w 0x3c00986c298d7 0xdac1b2887b1832 0x305660a871e9833 0xf842a684eb0c1d)) (q (w 0x1402636c3dd0aa2 0x7a43bd4c6f8a0e 0x1ea473c8e70e0a 0xb742784c7180be) (w 0x145429b4c7385b2 0x31de2918c6898eb 0x279263cc08f0fc1 0x45c3c849e5899e))) (q (q (w 0x7ec29b4c7b8222 0xf641ef84ea98fb 0x150e1e6854298ff 0x1cb2375c3cd0dd5) (w 0x4b45c2472d8796 0x2d461ac8b50970b 0x2cda473c8e71761 0x314462a4b378416)) (q (w 0x314608c8c7a9763 0x1c1a555c5f11555 0x172c5a947078026 0x2fce08b8bf296a7) (w 0x239260bc12f182d 0x247c51f48e58016 0x29861f08a6098ab 0x263258cc3cb1631))))))))) (q (q (q (q (q (q (q (q (w 0x8e44cb498d92fa 0x26f60c089bc932f 0x93a5a1c5171685 0x151c2ba424f8436) (w 0x303e41d8c0e8aeb 0x1d3a58ac91f1629 0xb43c544db89b6 0x2bc00280b08e9f)) (q (w 0x4d40038138815f 0x4d612187068163 0x265a09cc00d16dd 0x79c4bb4707800e) (w 0x200e4018bd08f17 0x6324bbc02d15d1 0xa624cbc005000e 0xfa42ad4ae980d6))) (q (q (w 0x2f46016833696df 0x263263dc16d0df5 0x1c3a640c33704c2 0x1d52641c45703f6) (w 0x115c3924c8583b6 0x48c57986fa990f 0x2e6449e87b095e7 0x4640dc47b18022)) (q (w 0x322e2b485d89913 0x2e3e5c7825f0445 0x2252475c09d11d5 0x1ae2646c8890ae6) (w 0x221c004800f0026 0x150c2ea8504991f 0x324629988168bab 0x170a649c1210665)))) (q (q (q (w 0x148c4f94c958ae2 0x1c8c22b8856992f 0x4c1144c99912e 0x326e2a58009001e) (w 0x88a64ec2f10269 0x31343f14c9f8026 0x328e2388a789943 0x32960b281630c69)) (q (w 0x128a653c17d0a05 0xb7464e4ca98d66 0xcc1994cab85b2 0xcca656c2f9162e) (w 0x32be0198259193a 0x12d44af841513d1 0x6241c449e9895e 0x32ce08e815a9963))) (q (q (w 0x4ca5e8c02f17a1 0x31ba65ac4d109ca 0x96c64e4cb788ca 0x1dda65cc333066e) (w 0x83c1dd4cbb87d2 0x4044644cbd86d2 0x1842464c3490982 0xd9464d4cbf86d6)) (q (w 0x326a65fc611197e 0x2942660c35506be 0x1ac4f04cc3863a 0x4ac092406780ce) (w 0x24641d741258932 0x3c009872a998b 0x331e39f80090e7e 0x1b0a664c7a70bb5))))) (q (q (q (q (w 0x21ec009800f0012 0x4c00482249997 0x3c004879e999b 0x1f82667c84f0026) (w 0x332a668c851049a 0x33564018cd38c3a 0x335e30c852f10e5 0xe4466cc61b1005)) (q (w 0x326c09a8963179a 0xe8c2fd89930026 0x18842e14cdb873e 0xb7c2c4861119bb) (w 0x17ac3084cdb99b6 0x1be61f486f899bf 0x153430485871565 0xe8c1db82430b86))) (q (q (w 0xede66d836b06ca 0x27e4307861f0a65 0x169c121854f0b4a 0x336c1b2836b076e) (w 0x24441dc853a99c3 0x90c4fc8ce10b0e 0xedc2a785a70b4a 0xede66d836b06ca)) (q (w 0x258c5e686191831 0x326c1ad839111e6 0x14ee66d836506d6 0x332c30c8b411105) (w 0x183c1f084eb1936 0xdb41db83dd0a9a 0xdac29d80130aa2 0x215a1b2ccdb06ca)))) (q (q (q (w 0x186440343b7810a 0x3ec39d453b8c36 0xe8c1b24c19821a 0x4c00487a486cb) (w 0x76c3804ce1801e 0x3f43fe4ce383be 0x1f8a672c7310ede 0x306660c872f01fa)) (q (w 0x339e0e581cf0e31 0x3382674c00f002d 0x243474ce190d6 0x21de43b800f0026) (w 0x223a5e6c0131799 0x1402675c7f3049a 0x33b62388a3513d2 0x33be20b841b1139))) (q (q (w 0xfa4678c08f0889 0x33d6086832699e7 0x283267bc10d1271 0x180447785590bc2) (w 0x283645a86390d9a 0xeca67cc02d0371 0x33f633f8cfb8586 0x33fe1a181cd0761)) (q (w 0x3406160808112e9 0x183a338c6710dd1 0x2082374c5510a9a 0x1372450c9db1142) (w 0x217c3ad8523105a 0x9ec17249db89a6 0x333a681c0bb016e 0x176a682c36706de)))))) (q (q (q (q (q (w 0x26fc55d4d0785f2 0x36c2574d098686 0x343637582969a17 0x27ea47ec1f711f9) (w 0x7f40dd49fb847a 0x344604087789a1f 0x18da689c11d066d 0x295268ac347067e)) (q (w 0x5b44a54d1782e2 0x34660798a0e9297 0x271268dc0f30355 0x2740dd4d1d88ee) (w 0x34860b78a0a9a3f 0x184a691c57f0c21 0x82429b4d2589ca 0x118c42d4d278a2a))) (q (q (w 0xf7c28889029a53 0x34ae12282b89207 0x33fa696c4571091 0x42431449bf937e) (w 0x1ff430e88629a5f 0x34ce26186949a63 0x14da69ac64d0359 0x291269bc5250406)) (q (w 0x162430b4d3994fe 0x160c36d4d3b86de 0x34fe1a189c09a7b 0x17ac30985191621) (w 0x350e2db88489a83 0x1812552c1f51549 0x40c6974d4594fe 0x148c4fc85389a5f)))) (q (q (q (w 0x1b942f44d478a6e 0x32fe2c18cbe9a93 0x352e04580870c65 0x1de26a6c0e305fd) (w 0x11dc17f4d4f9832 0x150c2b74d518bae 0x355646f82aa9aa7 0x2cb26abc113120d)) (q (w 0x2cb64a78cdf0836 0x17dc2c9841b0c25 0xbcc57d4d59963e 0x3576079815a9ab7) (w 0x180430284810bd1 0x160427386148903 0x141c3134d5f86c2 0xc3c18a83309ac3))) (q (q (w 0x35966a582be9ac7 0x189a597c2fb165d 0x9541814d67939a 0x35ae0fd87169ad3) (w 0x14da6b6c0f3066d 0x7ec48b4d6f841a 0x35ce0ee875a9ae3 0x35d616080850555)) (q (w 0x1d426bbc3450761 0x19bc1774d79868a 0x35ee33a88ee8cdf 0x26aa6bec8a9167d) (w 0x62c1c44d7f8582 0x6bc46f82ae9b03 0x360e2328d0691bf 0x22526c2c18b0445))))) (q (q (q (q (w 0x2044bd4d878c32 0xefc1e184a29b13 0x87c065866e9b17 0x363622d86948cdf) (w 0x295e0868a571519 0xafa6c7c08111f5 0x114c44b4d91867a 0x365602380b89b27)) (q (w 0x268a6cbc4531121 0x1140ad4d9987d2 0x36764548a8c9b37 0x32ca6cfc33d0c61) (w 0xb046c74cb38076 0x368625e852e9b1f 0x368e42b84550e45 0x14bc23184bd1131))) (q (q (w 0xd0c08089c09b4b 0x123420d84ea9b4f 0x1db26d4c6130c22 0x1f4c3974c7998f2) (w 0x277c39947d39336 0x40439449df9336 0x6ba6d5c4991832 0x36be07e8dad811e)) (q (w 0x3336121800f1999 0xd9e2fb83670c25 0x56a2fbc08b1949 0x254a6d8c04506de) (w 0xe546704db38586 0xb8409a4db58732 0xb043d442db85b6 0x36e6183866e9b6f)))) (q (q (q (w 0x2cfa6ddc9791105 0x215a6decbaf125e 0x114c6dfc8530c32 0x370e30c88969b83) (w 0x220c5e64dc59122 0x207a6e3c619179b 0x21ba6e4c8230c32 0x26626e5c8730c32)) (q (w 0x1c2a6e6c2c1010a 0xb046e7c725068a 0x242a6e8c3b30762 0x35f26e9c3b10a0e) (w 0x18643614d7d811e 0xbe46e24dd58d22 0x376611183309baf 0x21ea6edc2f91b95))) (q (q (w 0x361c44d4ddd8c32 0x34c24b80f09b0f 0x37861cc89469bbf 0x1a52699c44d1a65) (w 0x14ba6f1c50b0a12 0x18644314d339a66 0x378a6f3c8671bcb 0x18744294de98c6a)) (q (w 0x37b630e87ec9bd7 0x37be25e83451559 0x37c63fa861d103d 0x1ffc6f9c61d10dd) (w 0x37de12d83029beb 0x266433f837f1a69 0x187438f4d358766 0x37ee30e87609bf3))))))) (q (q (q (q (q (q (w 0x17fa6fec61d1129 0x2c5a6ffc5490a8e 0x19fc1d94e0184b6 0x24964928cf49c07) (w 0x2da702c1d5076a 0xe54007407580ea 0x62c0c4879e9c0f 0x240098ce89c13)) (q (w 0x1c8c30c871e99d3 0x1a4430d87949c17 0x545b08dd49c1b 0xf3400583cb0022) (w 0x384607681549c1f 0xcda6ecc2271bb1 0x18743614e1384ea 0x4400a8e158f2a))) (q (q (w 0x23c69a4e178016 0xfbe20583ee9a6b 0xec2594c35d1651 0x1b045844d919b22) (w 0xefc1e087b49c33 0x7840f487029c37 0x387e6c988569c3b 0x19f2710c4531011)) (q (w 0x98c1144e238226 0x9345b74e258db6 0x123424a815696df 0x35e66bc87669c4f) (w 0x38a63f0834510b1 0x38ae2788345191d 0x2ab2716c4530ec5 0x4c34b4e2f897a)))) (q (q (q (w 0x1fea718c00f0012 0x7845564e339c42 0xdbc2c186109c6b 0xea41d388029c6f) (w 0x6d60b781b49c73 0x3c00480130d25 0xa613a80289c77 0x1e7a71ec45310ad)) (q (w 0x162466f4e3f88a6 0x384e709815c9c83 0x112a654cca90cf1 0xbb41944e4380fa) (w 0x17462e886109c8b 0x1e62723c1c90ea9 0x7243a94e4982f2 0x202c30e88929c97))) (q (q (w 0x202e1c8853b8a76 0xd8c726c3a319a9 0x18745ec4e4f86d2 0x37ac3fd4bd9983e) (w 0x38826f5cbd9183f 0x394660f8d970c3a 0x394e1d1839f1935 0x39561d1839f19a9)) (q (w 0x1c0a6fecdfd1019 0x2bea72bc1c903a6 0x15fc36d4e59861e 0x37b66f687d88aff) (w 0x324a72dc61d0ffd 0x2bf2569c12115a6 0x2d543824afd8416 0xb144044b559cae))))) (q (q (q (q (w 0x324e0e48a46858b 0x1c0a72bc1c50eb9 0x37d272ec70d02ce 0x51c19b4e5f8722) (w 0x1d140f388209cc3 0x7540e787329cc7 0x7540f387289ccb 0x73c0e487269ccf)) (q (w 0x1ca40ed874a9cd3 0x1aec5844e699cd2 0x38ee43f8e3a9613 0x222a735c45310a5) (w 0xe447264e6d87d2 0x202430e88909cdf 0xd441ab8e6e9ce3 0x1ce426388589cdf))) (q (q (w 0x22c473ac4531ce7 0x15061aa85409163 0x1c0a38dc71b19d1 0x338e671872703ca) (w 0x14ba000c00108cd 0x1ca2458c52b1162 0x1c02674c1d303ca 0x33a66748705039e)) (q (w 0x26b273bc3571219 0x358c1814e7983f2 0x39f64c981349cf7 0x258a73fc39d1799) (w 0xe7c7298e81826a 0x13aa741c5eb17ee 0x337c4a78ad50b1a 0x3406c87689d0b)))) (q (q (q (w 0xbe465683330266 0x13ac7298ad49d0f 0x394e66f894f0836 0x230a728c5ad1ca1) (w 0xb450748c38a0e 0x3a2e2d986da9d13 0x39525d6c08f1759 0x11dc0994e8d8722)) (q (w 0x2a6419985df04b2 0x18744444a9986ae 0x25bc1f48e8f900a 0x3a462d68c1f011e) (w 0xa947488e510b71 0x14ba728c4bf039e 0x1aec2d58d619ac2 0x127c0b08933122a))) (q (q (w 0x3a4623286f1145a 0x175c31189710df9 0xbec74283a51d22 0x16cc2d786db1532) (w 0x73c09e852b1ca2 0x8dc07e84bf0932 0xe4429d8e8d06ae 0x12d401b8b648dfb)) (q (w 0x231c4584a99866e 0x13f40b085070356 0x231e2b485de9163 0x157c2e84e518f72) (w 0x313c2b1889c8ba3 0x3a462b684b48ac7 0x181c19684a70add 0x39442e88b410ac6)))))) (q (q (q (q (q (w 0x231c198456388e2 0x22c645885048ba3 0x6bc0d5808f177d 0x39464b88b5e918f) (w 0x13ca2b5c56b0969 0x15a436d4e9387be 0x49c09782289d2b 0x28d42168a309d2f)) (q (w 0x19761d0865c9463 0x1d34585803716f1 0x2c2e11c8df68e9b 0x15ba5bcc4390a05) (w 0x28c462a45978b2e 0x49c2388b6b044e 0x141c48f8d31025e 0x231c32686bb0a5e))) (q (q (w 0x11c454c4df781e6 0xd5c1d28df71a62 0x308c2d785ad1caa 0x2464f4df78722) (w 0x14ea64fc00f0486 0xe440e786fd1bee 0xe441b28dfc9bef 0xcda6fbcdf7098e)) (q (w 0x160c2b28e530ac6 0x1a45af456399be 0x11c42e888b10a02 0x141c09780f3123e) (w 0x231c32686bb0a5e 0x16cc0798bc9074a 0x4d22e8c52b0ac6 0x2be427983dd0746)))) (q (q (q (w 0x15b42b48bc90966 0xccc19b82f304b6 0x16cc29585630ba2 0x1944f880b88adb) (w 0x12ac2ed82d900e2 0x3a5c64d88b11462 0x2dac23883cd0ace 0x307a038c0f30b66)) (q (w 0x1c44d645d188a6 0xd442d9832b1792 0x1c62b6835706b6 0x10542b38af909e5) (w 0x2f2423884af096a 0x16cc2b6835b00e2 0x1bf40e7813d0a56 0xa942dc40719bee))) (q (q (w 0x188c48f8e508adb 0x4bc2388b6b1682 0x1bf42b686db1a62 0x13ca458c0711bee) (w 0x28c625784b5082a 0x2d042388af90bd6 0x26325e4c6db1a62 0x14ac5e4498d8bd6)) (q (w 0x22c403886fd027a 0x12dc4a78dfc80e3 0x1bf41ad8dfc8dfb 0xe4429d8071098e) (w 0x158e1ad856280e3 0x1c61c88071188d 0x1bf6398861d0e85 0x398458d407180e2))))) (q (q (q (q (w 0xd644a78b2d131a 0xf2c49e8e829163 0x160c2c0855f0bae 0xd6466f85eb1162) (w 0x2c6e2d78dea9163 0x2bf6038835915fa 0x82c1dd82dd1ca9 0x187444888d71793)) (q (w 0x235e57e807106b2 0x20242318bc90e19 0x2bf4038835911ae 0xd6466d88b080e3) (w 0x235e61e876e9163 0x38c2478c8f10555 0xe440384afd8ebe 0x2f2630c874680e3))) (q (q (w 0x30f61e4842f1bb1 0x336e3a284bf10c9 0x30a2631cc6310c5 0x24c5ba4c29898e) (w 0x37de09486d496eb 0x11c40c2897919d9 0x39460c086fa9c63 0x377a1dbc3b70e45)) (q (w 0xa94450431f863e 0x49608d81249143 0x38e26d5c3211b55 0x12646354ddf8736) (w 0x34860f68d2098d7 0x363a664c2fd1991 0x7446804d8f83a2 0x2cee4698b3a9a03)))) (q (q (q (w 0x294a184cdff0611 0x17c428e4e3983de 0x39560328b868a3b 0x892730c44b0b71) (w 0x2c4a74cc1290246 0x304423c848907be 0x200c30d8bcc9d37 0x30f661e85029d3b)) (q (w 0x3056600861d1829 0x3a7e038839103f2 0x1c41c881f91635 0x1b6c74240719d3e) (w 0xe4460a4b1b9ca6 0x315e16e8c569ca7 0x394c1d18e7719a9 0x394e0388391073e))) (q (q (w 0x394c1d18c5719a9 0x1c6038839f0722 0x1845798bd112b5 0x2bce09681b9037a) (w 0x256c4bbc47112ed 0x4b40dc81bd00c2 0x39de30d87fe9ca7 0x3a7e03881fd1cbd)) (q (w 0x311a65dccbb0f01 0x372a750ce9f0722 0x1c472f4dcb80e2 0x2b3c72e8acc9d47) (w 0x13f417d8c429d4b 0x3972753c5df0a02 0x13045668ea50102 0x37c06c83389cbb)))))))) (q (q (q (q (q (q (q (w 0x1a436d85690452 0x140427e8ea7132e 0x144c37e8e5d08ca 0x83c1c88d311bfa) (w 0x202c75182090422 0x397674f81c11d42 0x372c45885631635 0x158e72e835b12fa)) (q (w 0x2b32458c35b1d0d 0x2ccc281846502c2 0x10e462386fd1a62 0xf2c2eb4b1b8b56) (w 0x189c1518b1a9b97 0x253c2f584b70a62 0xa9440588b106ca 0x3974370835b0382))) (q (q (w 0x1e922b1c56303fa 0x4a44d248b19a42 0x312e62587fc9637 0x1ca272ec1cb0e05) (w 0x70c3b14a4b9496 0xe2c6474e878f0a 0x14446344e9f871a 0x70c72e45119ade)) (q (w 0x39dc4394e5d9496 0x362e6c5882a9cef 0x3a8643184c10e85 0xe44751c9171be9) (w 0x24b22b1c0710ac6 0xbdc1134ea98a26 0x1ff425e87fe9d57 0x218426087408ffb)))) (q (q (q (w 0x1c6472b877a9d5b 0x3a1c3a24b5596aa 0x3a1e0e1875c9caf 0xf5e1e383d71545) (w 0x35a2551c4570e3d 0xd5c5854d698472 0x3abe23884fc9617 0x3a9a758c3571ad1)) (q (w 0x278c5454eb38a26 0x3ace2388eb293c7 0x3ad603881fd1be9 0x3ad475bceb31be9) (w 0x14b42b180710db6 0x3ad64058391074a 0x1c457983a51d6d 0x1b6c1c8852d0ac6))) (q (q (w 0xd5e1ab8e4c95e7 0xe7c405839115e6 0x75c3824af39d6a 0x292e72e8a4b0e96) (w 0xe440fe8e791be9 0x2e3a726caf30b6e 0xacc12181bb030a 0x356c72683bb05a6)) (q (w 0xe8c4058ac50db6 0xd441ab42b395e6 0x3382159c3910566 0xd464a38c8f097a) (w 0x226443284bd10e1 0x2b165ed87fe86af 0x1874429845310dd 0x2e3e7388ac5958a))))) (q (q (q (q (w 0xae23fec7fd1019 0x58403e850315d2 0x28b475282d304aa 0x3a9c1d1846519aa) (w 0x311c37e851301fa 0x356c0e08dfd1a62 0x1b6c108820f0412 0xacc40585b7171e)) (q (w 0x3a82159c39115e6 0x2ba66258dfd0c3a 0x16dc5c7820f0566 0xeea159caf30722) (w 0x316466a42d385a6 0xacc5c7c3a3073e 0x3a9a159caf30722 0x26b4283820503f2))) (q (q (w 0x1b046fa81c10a5e 0x15cc2f085ff0dea 0x37f474784711682 0x16dc15986db0722) (w 0xe447388af31016 0x8165798391171e 0x106416682850269 0x100c1e383a319de)) (q (w 0x25e4257832b065a 0x11c45b58ca3113a 0x202c2db899d1ab6 0x12dc57982b30db6) (w 0x3acc4054205840a 0x7f415986db0722 0xe445c782050412 0x1c46fa420595e6)))) (q (q (q (w 0xb361c8852d0567 0x81610285b115e5 0x159c0348e970969 0x144c759850109fa) (w 0x158c40586f588e2 0x7f410483910a5a 0x2fe2579c2cd040a 0x4b472984751d22)) (q (w 0xe4429685630dea 0x202c166820515e6 0x16d41668af318ea 0xf2c1eb4205840a) (w 0x49c4ab42cd87a6 0xf5e1a788b687a7 0x1a3c3cc86930e56 0x399473387708ac7))) (q (q (w 0x9d613a82668deb 0x1bea4abc1e50e1d 0x7a46044af382fe 0x79c3954b8f97ca) (w 0x6ec0c18bef17b7 0x2bcc37a81c1171e 0x283a579c1c10dea 0x16e2502c2f9140a)) (q (w 0x7b437d4be5885e 0xbdc0938a0697f3 0x4645c781bc940f 0x7cc4a64b8f8382) (w 0x312e4a68b8e9813 0x312a62cc12118bd 0x2745274c4b8382 0x2cee0bd8b3a9c9b)))))) (q (q (q (q (q (w 0x244e2298913170d 0x2944729c6230a05 0x39761c486db00d6 0x2bca703c3991c0d) (w 0xa4c6c04e799896 0x3972748c2f91b03 0x244e4898e5d85f2 0x2fbc091812d0f32)) (q (w 0x3a96254844a9d2f 0x3a9e04a842f0a0a 0x3ace231870f1746 0x3ad63cc81330316) (w 0x3ade17b80d90f35 0x3a5e74b8eb5001a 0x3a5c75aca051b91 0xbdc0c4879a9d2f))) (q (q (w 0x244a75dc00d1d73 0x48408987990316 0x22f418d815a9227 0x3af621789150a06) (w 0x366a489c9131d69 0x5d47244d9b86ba 0x2fbc3b881c90eaa 0x8144898e9697df)) (q (w 0x118c1a787009227 0x23364668e49916e 0x342298b890e71 0x21425c4c8b7069e) (w 0x2e242298b87085e 0x2e26006812d1cba 0x2e240df80931199 0x3402466c9130a5a)))) (q (q (q (w 0x1d0438e8781069e 0x3a9c39c4b899c92 0x340645b834f08a6 0x34042298ea710a1) (w 0x3cc0998b899712 0x18643a14d01801a 0xd3c3a388b7069e 0x18644444e49916e)) (q (w 0x28147248e97911a 0x244c29688cd1a02 0x340617b879a919b 0x14b410288cd0ac6) (w 0x62c0c48562919b 0x23362968205119a 0x30a42298ea71ce5 0x62c2958c5d1853))) (q (q (w 0x3a9e1cd82189c93 0x3ad60df81b90126 0xfc61f8891507c5 0x1cfc39b84691cea) (w 0x317425984af098e 0x39240c584b70a56 0x131c62e8a070e56 0x1c9a466c52b119a)) (q (w 0x23340f081e70736 0xa1c4cc48cd9226 0x370273ac3891c93 0x3afe0068b87085e) (w 0x3b0646681211cba 0x26c646289b11875 0x140c569842d1179 0x254c54c850708d2))))) (q (q (q (q (w 0x9d411d839b1d7a 0xcec75f833704ce 0x4429682c3116e 0x23347608a05001a) (w 0x3b045028e971226 0x26c43d3868e9d7b 0x141c45a863b0a02 0xecc4a986830d0a)) (q (w 0x14b448982c31d7a 0x33f275ec18b1363 0x3b060d58ebf8c9a 0x3b040798a051ba9) (w 0x3af40c481870cfa 0x14b448989b102c2 0x114c21788489363 0x340908e5d170e))) (q (q (w 0x6fc05185b89d7b 0x37766ee88829d87 0x2b4e1ae804b15a5 0x146c6ee8e07127a) (w 0x2e1c553850308d2 0x3b16006801100d6 0xd747098d9b042d 0x366c6ee8e069b37)) (q (w 0x379c25784690622 0x3b0c76283890736 0x14ac1028ebd140a 0x26c425e84b7119a) (w 0x355e0908d569c27 0x19fc19788bf1735 0xa1c66683b306ba 0xe241ca885f0732)))) (q (q (q (w 0x355c62f82f7140e 0x14b448982c31c26 0x281e4d884bd119a 0x62c6ab818918bd) (w 0x23344d884bd140e 0x32241cd874a9363 0x7540f081c1119a 0x1d2a466c9131362)) (q (w 0x388a503c18302f2 0x5c434b4b9b8232 0x5d433e4c5f82fe 0x23345038c5f0e96) (w 0x244c4d881e103aa 0x233472e8dc4919b 0x199633283b29227 0x23344898d010d25))) (q (q (w 0x62c0c486929227 0x233646689131363 0x22dc489c34f0df9 0x4b462e8df11d1e) (w 0x2334296852b040a 0x3acc6148b889a03 0x14b41028d010266 0x1c0a5c4c0f3001a)) (q (w 0x140c283851b15de 0x2a5a614c715085e 0x141428184650a0e 0x2a5c21785d0952f) (w 0x48469884bd1a03 0x2e2646680f31712 0x34c2681c3a91a05 0xf944f0852f1282))))))) (q (q (q (q (q (q (w 0x112c29d84650a0e 0x10bc04a85050a06 0x118c2298c29183e 0x11c43a649418586) (w 0x34c4259c4af0966 0x14b44a084b7097a 0x250628389528e9b 0x8145c4874d1be1)) (q (w 0x254681474d919a 0x1d545d18b8980de 0x1c3c50587710392 0x1c025d1c1c108c6) (w 0x2f12614cc891416 0x30a4473874b1712 0x7840f481d503ce 0x2e260e0852b1746))) (q (q (w 0x282c4abc9570e65 0x1d325d1c1c11912 0x37c23a6c2051712 0x2f164668b89840a) (w 0x3ae07581ff02a9 0x8c4119823519a5 0x30a646981130f2a 0x334e11382230669)) (q (w 0x30a466988d90a75 0xcec1a788d30dfa 0x3a7246cc52d116e 0x8cc11a8d5719da) (w 0xf4c39585450462 0x12f42638d31059a 0xf4e29588d9096e 0x12dc25e899d1a61)))) (q (q (q (w 0x223423b85011282 0xf4c402868f0c36 0x2f14161874d119a 0x2e6c0dc43d38a5a) (w 0x2c722a2c72b0cfa 0x1d2c37d88d70a36 0x7540f385450df6 0x2f141e981c103c2)) (q (w 0x34c21e9c8cd0e9a 0x1a3e25b84bd095e 0x1d5408c81db0e65 0x1840e0816f037a) (w 0x235e72387708e9b 0x22dc1a78ec10e51 0x193458484fc91b3 0x311c51681ab08ca))) (q (q (w 0x3cc46c81211a62 0x25066fc8c0091b3 0x9d653282750171 0xcec46c8941066e) (w 0x1a40b088b708c6 0x37c4030818500b6 0xf4c102852d119a 0x1bf246cc8cd1d1e)) (q (w 0x131c69884b30242 0x233446c84b7097a 0x236606c8e148967 0x1e54669861d1075) (w 0x319c29d47958302 0x25060c680df01c2 0x5dc28d891f19a5 0xcec46c87951282))))) (q (q (q (q (w 0x1e562968e8f116e 0x23660c08b8512b5 0x250606c8d570e55 0x1a3c07084711c19) (w 0x12f42638d311282 0xf4c6f884b30f2a 0x1c9a259c205119a 0x1d2a3cac16f0232)) (q (w 0x1e540de494182f6 0x1a5a4a0c94100c2 0x1d2a584c1730302 0x2504584867d02ee) (w 0x7040f081d503ce 0x8141e98df10966 0x23347384177919a 0x371c607417782ee))) (q (q (w 0x86415c80b305aa 0xe6c1ca8399065a 0x341498e5d0712 0x2a5c2178ac487a7) (w 0x46462e83d31a62 0x6fc47681bb01e6 0x5dc29582050142 0xf4e2db8dc08143)) (q (w 0x12ce149838905f2 0x25cc1228add066d 0x2506022800e919b 0xb1c2ac85991871) (w 0x18c433086c904a2 0x18b431a834d0696 0x37fc46286050c52 0x18ec45a88a3114a)))) (q (q (q (w 0x1aec35f86bd0d96 0x10bc60f45998ae6 0x14bc22985070a06 0x42c08285988c63) (w 0x1666318804d1a02 0x12d4330c4710a75 0x1bf409088cd07ca 0x18141a785991a62)) (q (w 0x1a2415283210ae6 0x22d435d86cb0d8a 0x311c74786310d7a 0x198434745999be2) (w 0x131c69886fd0242 0x2842598599097a 0x176a050c177040a 0x16dc56244b388d6))) (q (q (w 0x5dc050818b0a56 0x16660938b228143 0xe22318cc590e55 0x19864698227044a) (w 0x8c411a813d06f1 0x126416686311bb2 0x1afe3308e148c63 0x154459182551999)) (q (w 0x228e51d8a5101ba 0x1e2c452cbc90e85 0x44c06e89c50a0e 0xcbc19d8aae8227) (w 0x372425e82f70226 0x379c6ee8ccd04aa 0xe5436d83991146 0x14ea089c2f70712)))))) (q (q (q (q (q (w 0x44c466c6db165e 0x228c6ee41138ae6 0x1b6c1cc8255199a 0xbdc5918389072a) (w 0x22324b9c8cd024e 0x22241cc86191146 0xbdc1c483950db6 0x1afc4b981131d1e)) (q (w 0x44e0508177040a 0x11941118d191459 0x1afe1148a3b0796 0x12f40c3867d1baa) (w 0x18c470a8161120e 0x14f437949738a56 0x177c2f082450676 0x14ec2ed83390666))) (q (q (w 0x178453546f38ae6 0x186c44685db0666 0x1a3c379881d100a 0x37c06c80e10312) (w 0x814050811312e6 0x7840ea874a8143 0x1bce1cd811391ae 0x140246bcaf31896)) (q (w 0x79c2a249738a36 0x7840f387268a8b 0x345c7874d02de 0x2b760ea867c958b) (w 0x5d60898bef02ea 0x385256ecadd0f31 0x2f6a579c6fb0cbe 0x2b140c08799171e)))) (q (q (q (w 0x2b160e08e7915e6 0x2bce6f881d5188d 0x8140508ac511ae 0x375c1c440a182ee) (w 0x370a46bce710526 0xe2436d88911146 0x1a4c17b83950732 0x2840bb88d71ce2)) (q (w 0x5dc4d88e7082ef 0x39746c340a18142 0xa5c1c441779bfa 0x226c1ca88a291af) (w 0x235c36d88950c32 0x1ae417b83890536 0x2846fe80a102ee 0x6240c586b882ef))) (q (q (w 0x2846fe81770142 0x5de0f58c888143 0x1e6a451c0450171 0x228c3a348d7844e) (w 0x10640ad48a38e46 0x2fc44094ac5882a 0xbe472e879a9613 0x189450b89529647)) (q (w 0x141c703858b142f 0xbdc3304b859bba 0x48445246618f36 0x12f42638de7095e) (w 0xf8c3308b85096e 0x28d428b8ddd1b92 0x28446982050a02 0x1eac41c8574970b))))) (q (q (q (q (w 0xa9c45186190ab6 0xecc22282bb057a 0x1a8c367834b069e 0x1ad43588ad10d12) (w 0x11ec24e8455089a 0x11946f3847907d2 0x1e0c6c7871e854f 0x1e1c6c78722889b)) (q (w 0x1084024844d0c32 0x11ee07984a9094a 0x37a22bac8bd1b35 0x11343c580f501f2) (w 0x20e43b087830e86 0x368a07cc7ab10f2 0x85405d80f90c32 0x1704204847b0aea))) (q (q (w 0x23b41f183110b7e 0x234c29582a708d2 0x37242818423125a 0x15d445240f99b7e) (w 0xf8c18885bf08f6 0x131c6f3846911da 0x189c74b80f9097a 0x381c1cd83890de2)) (q (w 0x194035805f085e 0x372433087a7009a 0x14b4469852b040a 0x24b45a38503170a) (w 0x141c50b40f98142 0x3774703858b1b92 0x131c56988a4854f 0x2e1c70382a7096e)))) (q (q (q (w 0x377433087a7127a 0x146c46980a1040a 0x2e1407c84f50a2e 0x3e605085b10a76) (w 0xfa413a8d6d0941 0x22d4301833b17b2 0x14bc35d86bd1266 0x28ba13ace8f097a)) (q (w 0x311c37e88c7098e 0x33b447680f30242 0x10bc60f82751a62 0x89c2f0806500be) (w 0x177c2eb85070a36 0x234c28089790a0a 0x2c8c466852d0db6 0xfa42d78c1e84eb))) (q (q (w 0x14bc35d8933093a 0x1082153c5030a0e 0x189a024c58b0092 0xde454585a70de2) (w 0x464276804919aa 0x2f646798c47037e 0xfa424e86b10d46 0x10b43d88c1f080e)) (q (w 0x234c2958065085e 0x24b4211852d1ab6 0x11c469882a709ea 0x8145918e8f08ca) (w 0x12636d84930142 0xa9e119823119a9 0x11c469884bd0092 0x234c59188cd04ea)))))))))) (q (q (q (q (q (q (w 0x16c436d80f91ab6 0x18c448340498142 0x6240c58dd481f3 0x2b1420242758092) (w 0x12640c288d8889b 0x9d613a853a88f7 0x38606f80e10bbd 0x3e433e84bd0d7d)) (q (w 0x14ac10281870316 0x3e613a804902c2 0x14bc232850709f9 0x193435786bb093a) (w 0x311c04781ad0c9e 0x38540b08069030a 0x16bc7478c1f07d2 0x34c425e80490142))) (q (q (w 0x311a07cc0f90a5a 0x14bc36286550356 0x124c26386fc8927 0x14644f480f30242) (w 0x89c03484fd0a0e 0x2dac23d8a3b12f2 0x14ac07c82cd08e2 0x9d436d80e102c2)) (q (w 0x12605085b10092 0x3e60f481e70e01 0x7045d181191416 0x9d42a2879884eb) (w 0x7040d386fb0372 0x60c0f08c5e84eb 0x79c3ca42cd97de 0x1843a681bd03c2)))) (q (q (q (w 0x5e40ba44938382 0x78434b41758226 0x124c3cc817302f3 0x9d60e08e5104ea) (w 0x12413a86f315e5 0x121c1f14049840a 0x1d540ef870e84eb 0x75440d44939c3a)) (q (w 0x2fdc1d544ed8efe 0x15d601a844a8a8b 0x245a2c5c42913f1 0x13ec22546318382) (w 0x1afe0c28a708cc3 0x12ca379c2930711 0x273453d44b38be2 0x340c58b868df7))) (q (q (w 0x1e5621684fc8e9b 0x12aa463c4691505 0x2baa46cc3cb078e 0x256a4bcc3df0872) (w 0x6fc281847300ca 0x285e096847b16ca 0x376419c811906f1 0x8d41188223044e)) (q (w 0x29c60938b66945f 0x2a0e216818b0a05 0x2b1646e82c31231 0x27122c5c3c90b15) (w 0x1e5462a4ad388e6 0xf2421489f28f2b 0x2c8e217874c95e7 0x353a5b3caf30a65))))) (q (q (q (q (w 0x211c1f14b859b56 0x2e1e26884cf110e 0x1fba5c7c4f50895 0x77438047cd8f9a) (w 0x1b5609586d49737 0x31525d1c9ef0711 0x1c0a5e2c3df08da 0x1c9a5e4c1d903c6)) (q (w 0x2e2c0df4b9b9736 0x269608b89a497b3 0x2dda5edc1e3002d 0x17625bbc89d11b2) (w 0x28063098a251402 0x1a4a5bfc5eb16fd 0x2d825f7c17f0306 0x2fc61e683cb002a))) (q (q (w 0x3c2600c1831439 0x303e0ab815d062e 0x1f6a5cdcbc91735 0x71c3814c2993be) (w 0x339c3bd470383a2 0x207a61ccce90e7a 0x1c52625c86f03aa 0x1c56425881303d2)) (q (w 0x1e0a62cc1e90e3d 0x70c3b84c5f9896 0x1c9a633c7550e66 0x79c3a14cd3839a) (w 0x114c7314ce7903e 0x11416e80be99d3 0x340e0958b5e9a03 0x22aa68cc1cd1021)))) (q (q (q (w 0x21ba6a7ccff01f6 0x78c38c4c5998b2 0x2c9207cc0f90e7a 0x1ba45014d578b12) (w 0x334e0e38cd29407 0xb4a6b6c45310e9 0xfdc47242d386d2 0x339e673886e9b0f)) (q (w 0x205c3ae81c70ef5 0x24ac0d541138226 0x290e0978a429b37 0x205a6e3c2c3075d) (w 0xed24abc0f912ae 0x30043804de98fa6 0x38360ec81dd0e56 0x1a5c5038a1d1791))) (q (q (w 0x281e0d38e0d0e4e 0x383639481d90e95 0x4ac0de80971735 0x3832503cb73140e) (w 0x14e2633cc6719a6 0x29f42e14cd389a6 0x93438545958b2a 0x342c6174a7d8e3a)) (q (w 0x3836474879a9a17 0x1caa4c1c1711305 0x242c55d4e139a42 0x21543f0873903ce) (w 0x36b2485c84b1026 0xa4c1124e1d81f6 0x28361a28a0c9c47 0x391e445824d0fdd)))))) (q (q (q (q (w 0x25d2495c92b1b59 0x1a0a73cc0830596 0x3ec4954e9d8c8a 0x1d2c0ee87049d67) (w 0x293e08d8a4e8e97 0x3af63f281d50ed9 0x2cb2759c24d1d65 0x326c7404b2d84f2)) (q (w 0x1d2e381874a9d03 0x289430983151799 0x16942d383e30bea 0x372a761c8431106) (w 0x16941f18dcb879a 0x3b164968a9f0bd6 0x2e1660c8b850ed9 0x25ba763c2f31cf9))) (q (q (w 0x24bc251496f811e 0x3b2e1f484a29d93 0x21843c08bc30fd5 0x2ea65d48bc29d9b) (w 0x1c5a48ec91d11a5 0x20c0d74d119a22 0x3b4622988729d9f 0x3b4e04182cb11f5)) (q (w 0x2a2276ac68919fd 0x115c44b4ed78a26 0x2c9c200856e9db3 0x107c30a44018b06) (w 0x1ef609787bc9db7 0xae276ec1270d21 0x2d76149818b16ba 0x1c8a76ec12f1db9)))) (w 0x35540d74edf8596 0x1400681329aab 0x237474e813e9dc3 0x1d3b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,846849518089030855946956030024),(20,126455515504777),(36,9150620989088540336225),(51,133605092581515),(56,106115153797167),(58,6383294111765278867592),(80,9150666050926625734753),(87,927837191354318991),(88,963870386419859607),(100,103375628089503363965288518),(104,534854176828936409132123234440),(112,133605830647955),(117,55616380669045303061651592),(124,1008889889078911009),(137,1008911880251736097),(146,968361341193633816),(154,1026919683100868776),(156,8929066404873044705419),(186,58035339135439730027274273),(187,824246153520562329),(188,47153494035810483368894497),(205,121508115734677),(218,5866771764703841624203),(258,16644579511),(272,194621209395299),(273,873790146729820294),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(289,107214464712872),(295,2089335797133173826439968242941962),(296,10846928735012546469894),(297,10847144907794660253702),(306,1035927981531660455),(307,1035923583082487942),(314,8412692694742863511746),(325,11142315338119512449038),(326,2170465435547780508135207559380998),(330,102266259734699),(331,95669055742090),(332,102266125508746),(339,7158174469095842463878),(345,1008912431886819375),(351,122105197422654854925770786),(354,8855274904080005603375),(356,123616834470152191827386402),(358,58035339139943329654644769),(361,869290946692645017),(365,8892357563211104788625),(371,72542670448848202592682128),(372,1080969475564880016),(373,6288294749438710112992674367979542),(375,11289920815357093109778),(383,837769598330101906),(384,1089971177462849682),(385,8929061902373466046630),(388,7626485626920758319577906935300162),(392,116560246309013),(393,133605831139509),(397,14832279698),(399,134700644655253),(424,74961665921321318558793817),(427,9150666047630171045977),(434,16712081601),(435,136903694655641),(442,1116998273120780440),(443,11806208971939372072977),(475,8929151952371149299727),(488,14794739153262386675778),(489,133052651937889),(491,299615645461891771488432029721),(501,12027664488512367419398),(502,12027736546106405347334),(503,1468229559387742214),(504,68916704772862491877720218),(512,5050891987919620723782104919621766),(513,1035941177416278150),(514,1035945575462789254),(515,1035945575865442438),(531,1486246156249423882),(536,113263389532298),(550,569517102945257196904988704902),(563,1522279351851835410),(572,1089988771796639890),(573,968374535870177414),(576,113652751966364216383176756),(585,864776900026572833),(601,133605092925618),(613,9187505488733838868674),(618,1040450275608289415),(621,75264561522086766211317954),(622,8412728726838417309849),(630,1031429878388105249),(632,819754099772031030),(639,1013425378637856907),(646,30226576963107594317611036),(648,8412728714191080464529),(654,1094506665947603148),(655,8412728729037172129949),(659,1026942224498704541),(662,1425454),(669,1982650),(671,100616656593031),(672,136903694672053),(673,1982691),(674,9003002005453882687644),(689,326709291443578763060133405436107263696928),(693,8523418197380820164758),(694,131956832059439),(698,932356183674699911),(699,7896026202252887867535),(701,13282160193960348811304),(702,13282196222757367775272),(703,136905372803299),(709,9187505493132019622091),(711,1117024664621465800),(712,1117024664621465768),(713,1080992019110232232),(714,74962293209710013011329184),(715,72544072590572630381633702),(716,968376736504135827),(725,131957301805228),(739,1080963975791517750),(744,113262180835425),(746,124808127209626),(756,1675403390463148084),(758,1121529913046376658),(759,1121529913046163637),(763,1012654901145611788609271324687),(764,1117027414004367540),(774,4464634531228745654297),(788,14351864145614343323654),(789,1008893738108371040),(790,14499438098204019736582),(791,14647012050793696149510),(792,1843233),(793,14942159955973048975366),(794,15089733908562725388294),(795,15089887040847405711394),(796,3449143),(797,3481969),(798,3514655),(799,3547439),(801,3350805),(802,3449113),(803,3514649),(804,3547417),(805,3416349),(806,3383583),(809,1121530462063755417),(810,3547423),(811,2271889873848535090615370251567138),(812,14794739135668052885538),(813,3187015),(814,1026926829188128907),(815,788217906391629963),(816,950373334117474446),(818,2398292928205697630240),(820,3481903),(822,2810191),(823,282270278373146871828672757766),(824,3055923),(825,3383607),(826,170978420654112),(829,3547447),(830,711649014735487006),(836,3547457),(837,14942313105852063088706),(838,1121521666641903776),(839,7748470262960195641433),(840,1089951383434608754),(841,1080944184179867760),(842,15052993570294320398402),(843,702641815480746012),(847,3383631),(849,3481935),(850,3514703),(852,3187027),(854,2810177),(855,3449175),(857,3514711),(859,1040449725516685447),(860,1116972981198831736),(863,113810125013131),(864,3514721),(865,80273610948714),(869,3383655),(870,3449191),(871,3481959),(874,968361891486376071),(877,1884387),(879,68916704736828746720600217),(880,1121520015226888345),(884,16711983320),(885,1859759),(887,1896081971361808440),(888,136355885244595),(889,842270998598467723),(890,864778000075071521),(892,31133418915283601272815641),(893,73148867514750025581822098),(894,12483493912),(895,9187564039927108223160),(897,702640711069343775),(899,55616823422433217888854151),(900,1121528809910419486),(906,8265069192107898028065),(909,810742502202146832),(917,684627416971264024),(918,116009685147786),(933,711654512695713825),(934,1089988771125354635),(935,599232802892890485976024080519),(948,8965959893570152513674),(949,16241639454),(965,544988887400325145),(966,968361341394993287),(968,819735405792378934),(970,120960373604491),(972,864771402066083904),(973,842270998531358858),(975,927821796849270862),(977,64684431147823790921138262),(978,1008886590141939808),(979,116011027513491),(980,238048629882912),(982,133605831123122),(984,1094500067199631499),(986,23879015370781403396653070),(988,1121502422369714342),(990,972895730905047175),(991,133053122240658),(994,1080977172481187894),(996,6715331001493094449206),(997,8929066404872709161106),(998,1080977172481572918),(999,1080987068085690422),(1000,1080963972637253686),(1001,1116992773347090489),(1020,1026944423119028377),(1022,9150593984536695742522),(1025,837768498281513018),(1029,1982657),(1049,927841586380193809),(1083,1035926881885814886),(1102,133605160050886),(1103,8264925050529462878257),(1104,1080969473349263407),(1105,599216177985826181769242804240),(1106,16241590296),(1107,9150233644884560453681),(1108,157784281120800),(1109,1445673074652561430),(1110,9150621011627119288416),(1111,9150593972441799458873),(1112,67705712670180088998838368),(1113,1292568830941724704),(1114,3449209),(1115,299615645461891771489036132384),(1116,1445722008624889912),(1117,1292599621294161976),(1118,8412692696941886718105),(1119,3383599),(1120,3088671),(1121,1697978562063826976),(1122,13872496542763753201752),(1123,69521204589672051770982594),(1124,4464580488031405129753),(1125,36573843430029008950460454),(1126,126456320942227),(1127,1080950781651984414),(1128,614086269569752754112901161119),(1129,1597594),(1130,100617260548153),(1131,58639802117304089702383750),(1132,14497276099),(1133,11142297321521979711530),(1134,11806425149669892284448),(1135,14206428078128464511811598),(1136,101167352135703),(1137,58034379909250395837046848),(1138,8412683683694915035271),(1139,1008911880251637793),(1140,8965991420966902775942),(1141,1013406134097330321),(1142,968374535870169230),(1143,11437526296992653131814),(1144,14508844018487257410519054),(1145,837771247731761298),(1146,121508920557632),(1147,1121523864993988761),(1148,136905506832562),(1149,2398292919958622093326),(1150,123708548309145),(1151,968361891486441614),(1152,968361891486449817),(1153,1089994819244777677),(1154,932341340871843994),(1155,963850593868234838),(1156,55314591967526261657600136),(1157,39881383643388025501506792008601681967),(1158,1085473625417785504),(1159,86322065752122),(1160,1026944424931295426),(1161,837753101695328313),(1162,13893214362),(1163,1843360),(1164,1445681871819423758),(1165,105558351282222),(1166,107214867251356),(1167,1802435),(1168,36574286156372784414244886),(1169,1445722008624758840),(1170,11843201539279130247199),(1171,19647073926779507122053142),(1172,1544765462205054998),(1173,195611453197918226425913270294),(1174,1876188),(1175,2810143),(1176,26599578080260235488083990),(1177,3383639),(1178,3088727),(1179,2547999),(1180,1292563332980850710),(1181,9150548936445525671993),(1182,125359158264002),(1183,9150593984536427307062),(1184,68915413320603656676008073),(1185,932347937941610635),(1186,133606032556210),(1187,963869287847886934),(1188,14315123807345938333762),(1189,720663362091032723),(1190,842261101920067731),(1191,136905506881720),(1192,16309330098),(1193,3579082729848245190688),(1194,102815008735374),(1195,1008911879848984609),(1196,7084265876919165763648),(1197,7932924192900087103622),(1198,842269348257251467),(1199,14430003350),(1200,932341340804694166),(1201,136905506963634),(1202,2398292928205429145614),(1203,118208238706835),(1204,136905507012824),(1205,2744607),(1206,2941271),(1207,217903743965704388027491803161),(1208,120960373612683),(1209,14094147738),(1210,19647110820264355939139598),(1211,133605092352135),(1212,1090001416717254861),(1213,14508844000472858901004302),(1214,16711983288),(1215,842274297670213779),(1216,716158662750707862),(1217,968376734893449369),(1218,1035929631336022183),(1219,64987400504012844940984455),(1220,118761685803158),(1221,8412683687543608770754),(1222,9187573055373639614631),(1223,226503757856800),(1224,102266796662930),(1225,15369437304),(1226,13872496542762679066649),(1227,837756402579759239),(1228,2398292928205697581070),(1229,1116976274834137143),(1230,1094493471136735379),(1231,120960373448863),(1232,13872496542762075086873),(1233,13208332681418425950255),(1234,932333094467477639),(1235,74961665682618988334882871),(1236,299601136617913825975664427040),(1237,11806461178466844147744),(1238,131955220938849),(1239,13872496541113814548536),(1240,1080966725309087856),(1241,64987400553562886739443847),(1242,7084261359569871495198),(1243,1116999922856960055),(1244,963849492678582358),(1245,1026936177319018690),(1246,113260436381843),(1247,19647110851799448935407638),(1248,2398328961401299927062),(1249,68916704763853643288092819),(1250,120960373448851),(1251,1117015867454570701),(1252,15839494325),(1253,9150675061427435962580),(1254,1103514963975757970),(1255,282280555201983913344918634514),(1256,1612416766616289350),(1257,1013416029702013078),(1258,1843416),(1259,1445681871819456526),(1260,1080959577744744497),(1261,8302030247994227081244),(1262,123709823819987),(1263,1116998270905163831),(1264,133605092835482),(1265,8486331036855090684078),(1266,8412728729038313152706),(1267,118211594215559),(1268,8412710711340798935190),(1269,113813010833543),(1270,864770300876283968),(1271,968376735967305887),(1272,1103501219409182857),(1273,8412728726839155589314),(1274,968389382498336903),(1275,123709823377565),(1276,9187505493132019597506),(1277,1116998273120706712),(1278,8412728728488423030978),(1279,13872496542762007986201),(1280,616567893005251421378190950552),(1281,9187577558973267247304),(1282,73450729886136376067539078),(1283,4564074531561704300151951996756001),(1284,1094477525197996179),(1285,720663361889640587),(1286,1042418959786412277015595376678),(1287,1094477526070509718),(1288,9150598488137598763160),(1289,136905573081145),(1290,1094477526070542490),(1291,69521352163620791612858502),(1292,1117025764334338265),(1293,1121530462131003561),(1294,1013397337668722827),(1295,133605160050838),(1296,1013412731167121555),(1297,12986944727638752886809),(1298,136905573990569),(1299,118211594494102),(1300,19647110851799450076315670),(1301,6715263390866586460175),(1302,26599578134303431016529942),(1303,614076899472173896322188918918),(1304,74961665925842512922214550),(1305,120960373383315),(1306,14094540954),(1307,806231205188165770),(1308,10551929440923711389721),(1309,1094498968359362743),(1310,123709823656081),(1311,990907380568522946),(1312,16926990841650492131688462),(1313,972895730502393991),(1314,4464634531777360625696),(1315,10551803340134145040406),(1316,123615100291544634567647238),(1317,711654513233231905),(1318,1040449725517127830),(1319,968361341327909006),(1320,1099011914909311159),(1321,87971601817742),(1322,932332544577454225),(1323,26296202859679909463449626),(1324,16926990841650492131721238),(1325,26599578134303431016497166),(1326,6715326495144419672203),(1327,26599578080272879938953242),(1328,1121528264047395029),(1329,5903665248452677296264),(1330,1035925232752582790),(1331,133605830910133),(1332,1040449725516931207),(1333,6825840306605026451488),(1334,824251651682672790),(1335,115462278439071),(1336,8486470661088258187398),(1337,238048629948448),(1338,194068164837408),(1339,87421510336545),(1340,118761685926023),(1341,134156526518476),(1342,8486322008206566809616),(1343,15101296729),(1344,1950088878576943126),(1345,120960037904523),(1346,569517707961641409315949715604),(1347,1585386372356341792),(1348,136904298954967),(1349,8486331036855090659496),(1350,10551929453568162258970),(1351,130307229155533),(1352,289712427268365160154757873716),(1353,13208413754460270772294),(1354,824256049930616982),(1355,61056435924611024069853206),(1356,69521167673662056447795350),(1357,1121530463808970968),(1358,123709823361169),(1359,136905507045596),(1360,102816485294234),(1361,79172421369935),(1362,869291496448450713),(1363,115462278439051),(1364,11437373169657520209951),(1365,16309387477),(1366,3579082729848245256224),(1367,4464580488581832179744),(1368,806232304901111955),(1369,9003074082841747325122),(1370,123708816728209),(1371,4464634531777360429081),(1372,10551893412126692425745),(1373,96718234826095207838384153),(1374,95669055742095),(1375,37887561959358563428460754992710779024),(1376,120960373448883),(1377,1288108110657085466),(1378,34154552733070276633559054),(1379,8597223194669492920498),(1380,9039449580055466278944),(1381,12618009843415447429145),(1382,26599578134303431016529945),(1383,36573216146123571549315086),(1384,188570606698528),(1385,120960708993171),(1386,133605831155925),(1387,134156593627341),(1388,1013428124329910414),(1389,87971601694743),(1390,58034269170230913495998497),(1391,75264487735107721721610434),(1392,14764564507),(1393,9187541523577433555138),(1394,14764630091),(1395,1117025764334338260),(1396,1117010367815549017),(1397,1089992070465749194),(1398,133605831123154),(1399,3579082729848245190685),(1400,64987511270063823201181838),(1401,8412728726839155613899),(1402,1441205211435040793),(1403,14765605011),(1404,133605831139541),(1405,133605830860978),(1406,810742502202245148),(1407,7564079388915934544008),(1408,1013412731167154318),(1409,12618099930801560543254),(1410,1950141653927059482),(1411,12618036865563303231567),(1412,8486466157489234174016),(1413,8929264569304701395113),(1414,133605495554226),(1415,8929188018558074314926),(1416,9187505488733100589209),(1417,990905181410640010),(1418,8929215041255417430220),(1419,1094477526137757862),(1420,9187573055923261432008),(1421,932345738918355079),(1422,133605428011155),(1423,136904768413877),(1424,505132735110880798464608911496),(1425,1089988771460898955),(1426,1121523865061089449),(1427,1121523315305275561),(1428,65288746528717261354746001),(1429,1121520016703463627),(1430,9187573055373639557289),(1431,133605830877331),(1432,9187573053174482272450),(1433,15906521293),(1434,9187573048775697686722),(1435,106114214731921),(1436,1089992070465708237),(1437,1026931779137937547),(1438,1288114707726852110),(1439,10551929453568162258958),(1440,134156727894231),(1441,133605831123131),(1442,15532703509397612847192),(1443,1117025764669882573),(1444,1121523315305160857),(1445,7637771781922016583734),(1446,73450582312183234219262006),(1447,869295894964723857),(1448,869296444452053046),(1449,222109201236019),(1450,1008893188419747873),(1451,968387732895309959),(1452,1026936177184751770),(1453,120957755932811),(1454,56524034368044643432644747),(1455,873796744135131270),(1456,8966135548799832473746),(1457,8486470663288824971407),(1458,8486470663288824971398),(1459,8412728728488423055563),(1460,131956429406352),(1461,133605831139506),(1462,8966135551548611543186),(1463,108202698242195238399959087),(1464,968391031765778567),(1465,968376734960574611),(1466,87971601719435),(1467,73450766964290252902662348),(1468,130306893521050),(1469,128107534688406),(1470,1445686270402904102),(1471,9187573042176278667416),(1472,116009148244110),(1473,13557293213),(1474,963870386419859479),(1475,8302012232500166361208),(1476,136351925592128),(1477,963870386017198219),(1478,13873054991866326212696),(1479,995411530018766990),(1480,134156727926962),(1481,133606099624114),(1482,7896138811486837784735),(1483,8486511180284925698087),(1484,8966144552701491953818),(1485,702645114417717281),(1486,1049465171377447046),(1487,1035947225669755014),(1488,927843787484307514),(1489,7932942222693705703578),(1490,1080987069697228864),(1491,1080943082923106383),(1492,34230825868731988208249214549339930655),(1493,1008919575893254240),(1494,255042247670909137507758366745),(1495,12617969311018801094687),(1496,1008923974476701785),(1497,1008893185533534238),(1498,1080987069696950302),(1499,1008923971859169359),(1500,1080987070233231439),(1501,842261101920100502),(1502,1080987069697146934),(1503,7600896314770914394139),(1504,160949132097932079029763121166),(1505,26296202859679909463449614),(1506,133605428469966),(1507,1080977170870575134),(1508,702640711069343769),(1509,7600923336362504347663),(1510,1089970077414260850),(1511,8412584591307564245127),(1512,101167351849095),(1513,102816283967647),(1514,87971601784979),(1515,990907380434223279),(1516,64684246680382504472526987),(1517,44131105699797613446176793),(1518,1080977170870026257),(1519,810742502202261534),(1520,711647913545687070),(1521,864790096045736000),(1522,1080990368030638219),(1523,842260551761551502),(1524,1008919579114733632),(1525,36574286124867380446691360),(1526,69520872336584250657857686),(1527,8855279415932480438384),(1528,133603750527158),(1529,87421443252359),(1530,123152416497681),(1531,16376365229),(1532,6752224489640446550161),(1533,833262149740863630),(1534,8264857502583775559738),(1535,837748703112208442),(1536,1013412731167056011),(1537,1099011912761753775),(1538,968361891486474387),(1539,8412728725738905682080),(1540,842260551761551505),(1541,1080977173152276544),(1542,113256811995153),(1543,534854175943384603354314457224),(1544,115462546604170),(1545,788217356300238983),(1546,131953878761569),(1547,968374537145409671),(1548,963870386016215063),(1549,71637267540893617756922050),(1550,7932924197847889485967),(1551,13825949774),(1552,1089950282312196193),(1553,1974499),(1554,73146911988722732079726738),(1555,7600878270131204579382),(1556,9150449851754151936057),(1557,55617118610871343442477204),(1558,1121502421899878560),(1559,65289927304997658451706002),(1560,6494042137350181625991),(1561,788223404620783751),(1562,15101263905),(1563,1013431425616298014),(1564,1008893188151312417),(1565,111225640025577860217970735),(1566,66498557859614067449282694),(1567,123709555220625),(1568,1121528814205739184),(1569,7490215850328657715346),(1570,9187564044325960261826),(1571,12483543070),(1572,120960373448861),(1573,1008911876761067551),(1574,9150404799260976144438),(1575,1121523865061171383),(1576,716156463526002742),(1577,1117015863091470423),(1578,120960373604556),(1579,869295344739156113),(1580,1008885488482263073),(1581,873790147602374790),(1582,1117015867252736089),(1583,1008911880251326497),(1584,70428415467721786926940354),(1585,1008923974476578905),(1586,8929233021562488823895),(1587,864778000343957537),(1588,8412728719690920362137),(1589,7932942225441410891910),(1590,1121522216330772632),(1591,14094123101),(1592,918845935957803149),(1593,7121262966551994310710),(1594,15100805277),(1595,68917073748269213271957657),(1596,7600878300365559554063),(1597,824246703410618515),(1598,123709823377553),(1599,1008925627905581208),(1600,75264635363083714307678358),(1601,68009161628214154310049856),(1602,7084252339176946802713),(1603,1116971880479072335),(1604,824246703410593945),(1605,1099011915244781735),(1606,1117019159009247337),(1607,1116991675178483832),(1608,990910678162997312),(1609,10551974491763392094230),(1610,132506990280809),(1611,68917073748281861346967709),(1612,1090003065044598898),(1613,124806650757288),(1614,8412557571359201657000),(1615,1026919682631073959),(1616,9150548930945954291766),(1617,133605160050823),(1618,123615100178952994481725446),(1619,120959836577949),(1620,1400667318371532822),(1621,68915893003520062491336849),(1622,1094477526137757831),(1623,68915671629080378624761991),(1624,102816283967635),(1625,65288783485251954930753671),(1626,75263934283211826116313222),(1627,10335526995),(1628,69823878640316744065187990),(1629,8486430102296889712670),(1630,1013416030842986649),(1631,75264635322574957832405161),(1632,1121521114201645228),(1633,1094498966815826101),(1634,2398328957552807952398),(1635,810742502202212376),(1636,1099011912291958931),(1637,98967590600810),(1638,1026919682631098536),(1639,927840490828922958),(1640,8486430115490425069607),(1641,123709487841433),(1642,102266662387880),(1643,106394401359084189374939168),(1644,837768498281513075),(1645,8855401009271242760281),(1646,134706349539504),(1647,136905507012792),(1648,1008905284121591904),(1649,702645114417979425),(1650,7896044219949998620695),(1651,1008911879848673313),(1652,8855301930078433828897),(1653,9150620988537844391975),(1654,1094500068206264470),(1655,133606300901577),(1656,12322780866295170981919),(1657,100949106358957323512569887),(1658,11437373169657520111647),(1659,10588822941716789379103),(1660,720663361889624199),(1661,1441214007527989280),(1662,1855545173246074912),(1663,1441187618577702937),(1664,7121204408760111603852),(1665,7932973748439779303562),(1666,9187406391946964574286),(1667,1099011913835569335),(1668,279794095952431733781381193750),(1669,65289927304997659861041304),(1670,124806113878154),(1671,1013416029702013070),(1672,7895918111459421577231),(1673,828762947891437703),(1674,123617129618052973334986786),(1675,932347937874485393),(1676,878307482668359705),(1677,1288112508703596570),(1678,133605428256915),(1679,788217906391629969),(1680,87421711687819),(1681,1121530463808970936),(1682,1121530462734844057),(1683,15101075613),(1684,1008923971859169297),(1685,792729753094307879),(1686,963883577538953233),(1687,117570471175457090184601610),(1688,14362820694),(1689,67797767492822911137718506662618742816),(1690,23878683279857277890461727),(1691,15100780697),(1692,68010194465714654228709408),(1693,9187577559522083152025),(1694,136904835883177),(1695,2398324455051685470230),(1696,75264598415572713063514265),(1697,117659488927822),(1698,13872964974300141256760),(1699,9187505493130475733149),(1700,1801504180029521972),(1701,122406174417886809864421391),(1702,950361788171845811),(1703,2398324445156013719577),(1704,73753441132027985081565363),(1705,1089998668676251814),(1706,14508844018487257410486286),(1707,1121528812863414441),(1708,75264487744095128357609640),(1709,133605830877365),(1710,7969822186296535220247),(1711,1121523314298642585),(1712,12987606835949485096992),(1713,12282405030),(1714,16616688747293212372292601788047179791),(1715,8929287102148124500114),(1716,8929061902373466005673),(1717,8301998692010912563216),(1718,1117015860944183375),(1719,123709823328401),(1720,15100797073),(1721,7895909072372920229905),(1722,11142189240628413808657),(1723,1441218405574565920),(1724,9150404801458388541468),(1725,36572404372303933834838048),(1726,215425445518922518159746662431),(1727,96718529974000387191210001),(1728,102816284008587),(1729,1099011912292032595),(1730,7158178965549248299142),(1731,8412683683695116361863),(1732,14508844000472858901004305),(1733,188030850195478),(1734,123314123386402265906036753),(1735,292759816382890001),(1736,8194885791725961309470857263071264),(1737,1090003058870198351),(1738,7416383835288028430476),(1739,131948509667407),(1740,108202661326189092844003375),(1741,16926990787607296603275286),(1742,26296534905579584641818650),(1743,960671696029278924051612762146),(1744,12987052816778924843040),(1745,1089984369185931361),(1746,871584749912597875665628561425),(1747,3210026233041166532633),(1748,75264635291046463315312792),(1749,711652309847171095),(1750,10551893420373096783894),(1751,86441406191725022686732313),(1752,75263602025642968384438417),(1753,34155733486843122430631968),(1754,123157853044832),(1755,1950094375933706257),(1756,289712426013869455805281026054),(1757,15369650290),(1758,26599578134316075467399182),(1759,16242032718),(1760,133054732312673),(1761,133057014005867),(1762,16242311280),(1763,1441214007528063023),(1764,16241918016),(1765,16376553667),(1766,2914878323463230324753),(1767,9150404794861318774800),(1768,96723215973965195295186976),(1769,8153897778126350909472),(1770,133050705985670),(1771,1080966727188504688),(1772,7158165463545855164550),(1773,1008909133150576736),(1774,1982693),(1775,11275575354),(1776,963873136675455062),(1777,123314123386407213708361757),(1778,14362239062),(1779,16242098262),(1780,96723215973969593341706272),(1781,113262181089377),(1782,12483739702),(1783,36573585126071831024295968),(1784,12886425664),(1785,15033172027),(1786,15033909344),(1787,824246703410520199),(1788,9664159760),(1789,10469466140),(1790,16644522104),(1791,206716307021912),(1792,8966158054153451397289),(1793,226503757791264),(1794,240186664156269352916145717279),(1795,125356876300427),(1796,927844337978490958),(1797,16241524752),(1798,73449401720558119835222150),(1799,13087752374),(1800,55617266144289887205113992),(1801,48060594291948071934803992),(1802,102264380407942),(1803,1597626),(1804,1932165742687092768),(1805,2914887322415409610766),(1806,86441110935733452277014553),(1807,1090003065044353121),(1808,1080966171660509242),(1809,7158178969948368552070),(1810,1022417731935420554),(1811,8154420235271450837128),(1812,9150512902143969075257),(1813,74960116241692341310070841),(1814,1080949678986092572),(1815,36573585126071831024304160),(1816,1094492917622554763),(1817,1080977172749623354),(1818,3579082729848245256221),(1819,1121530463137374361),(1820,106113543676046),(1821,1080962878159519856),(1822,1089984367172657249),(1823,7600716159789227188321),(1824,1121529914052772009),(1825,113813011087375),(1826,1396214294466838550),(1827,8855473083357954695207),(1828,6309079233575879180302),(1829,6862891410292029530143),(1830,788217356233130129),(1831,106115355844761),(1832,100616052662419),(1833,16443326618),(1834,73147908135406415270502539),(1835,8855148809893817745441),(1836,16309305525),(1837,123157785436256),(1838,8966153550553756680331),(1839,15033966688),(1840,8855473094358843375758),(1841,8855301930079440609313),(1842,864774697848676383),(1843,711652310518341665),(1844,711654513232846881),(1845,113257281831009),(1846,8855473044873370263623),(1847,12953526455),(1848,16107651184),(1849,9150512885652569923662),(1850,463043377573595008880301309966),(1851,133055940870240),(1852,279798327561762279809043578897),(1853,1089973376754573478),(1854,6789212565475876470904),(1855,8929093420972781052018),(1856,9187573048773214306472),(1857,9187573048775898833064),(1858,616567590146598210915469172888),(1859,8264843959342521901081),(1860,8965959893569615552647),(1861,1859791),(1862,1581224),(1863,15436562534),(1864,1094477526070583435),(1865,9150593986187239162008),(1866,1859751),(1867,16242229350),(1868,7158160953350030549130),(1869,8929188015255713890442),(1870,2292130182306663800595177550299156),(1871,1116998823010697336),(1872,963853891262038105),(1873,12483559520),(1874,7933050325029493072014),(1875,8265006138965477228688),(1876,1876193),(1877,7158178974346951868550),(1878,8486466127797655748697),(1879,133605428486346),(1880,8929093428670369226921),(1881,255039526444008785631066185753),(1882,554655172938990305935914877067),(1883,6899906537966827364490),(1884,842273747310370954),(1885,102816619544723),(1886,8264961087019841667105),(1887,1292595219824762912),(1888,34154552692529633180205078),(1889,75264561580640158369775730),(1890,9187573055922724569288),(1891,73449032767664997121982584),(1892,1292580927314640918),(1893,12618036865013211848726),(1894,4665484102188652763256395961466894),(1895,10551893412126692392977),(1896,1089994262777307215),(1897,34155069282428490340286481),(1898,1950094376470568985),(1899,16711950551),(1900,1090003058870050833),(1901,1121515067961442441),(1902,8929192506210756149362),(1903,8928872712701510950961),(1904,963857191877664907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31401080530c69 0x36b40d682ad0556 0x86047864d117e 0x6aa029c1831d69) (w 0x30607a813f0182 0x2fcc0dc816d0d21 0x24c34840c5836a 0x67c05b40f5812e)) (q (w 0x7a40628722833f 0x79c3a381e10eca 0x6d60e081d50f0e 0x44408b8d210d21) (w 0x1d1c3b28723036a 0x79c0f081e90f0e 0x44434841b583aa 0xe9441142ab822e))) (q (q (w 0xe7c5e64eb5836a 0x16c05d82d905ba 0x1c8c15580930376 0x1d940ed81df0e8e) (w 0x6d441181c11d6a 0xda41b18bcc80b7 0x3ad616e8e7e85b3 0xe8475a82d90775)) (q (w 0x7243a387230eca 0x16c3c381cf03a6 0x16e0da88230382 0xe840768d011799) (w 0x5540228e7e81db 0xe8416c80ed1a03 0x3b40d08d0081db 0x1c8c3b283a105b2)))) (q (q (q (w 0x6e43c381d30392 0x16c0da88230382 0x66416c8d0081db 0x72439187650742) (w 0x6d441181c103a6 0x368a0dac0ed00b6 0x5b406286910152 0x3d2062c1bd00c2)) (q (w 0x1d940ef87230302 0x6d43c381bd018a 0x31602d81c101da 0x6e40b680f50379) (w 0x76c3c387230eca 0x3143a381cf03ca 0x81202dc1c100b6 0x18c443940c5989e))) (q (q (w 0x244429b405b80b6 0x14d40cd815681db 0x6d663b85368337 0x53e0d2814f017d) (w 0x22320d2c34f1151 0x7cc3a383d70b66 0x79604f805b037a 0x120c18584591521)) (q (w 0x1814301852f0af2 0x1a0c34388b50d82 0xb661a788dd1d3a 0x1d1c0f98b750555) (w 0x22040f280f305b2 0x38f43ea805b1082 0x27c52741e59136 0x219c3a3845310ae))))) (q (q (q (q (w 0x226c0f284bd098e 0x114c299887283cb 0x19c417742ab890e 0x16ec53d42ef8bd2) (w 0xc2e247848d07be 0x121c1ef85af18a9 0xc2e246830b112e 0x6e222cc5131da1)) (q (w 0xe545e6457983ea 0x1d960f88bba8ce3 0x127a5ddc1870a05 0x1bb42328c4f9266) (w 0xa8615080be98ef 0x340617b80d90711 0x62471ec0dd1821 0x97c17b82229cff))) (q (q (w 0x27fa74ec3370666 0x1bec3ca4eb5926a 0x17846c146fb8a26 0xcca771c49f1b07) (w 0x25c4f64ee586be 0x3ba627c844a9dcf 0x253a775c9611821 0xa741504eed966a)) (q (w 0x3bbe5c281aa8543 0x3bc614b806b0e99 0x3bce39981010fb5 0x2c52614c7d31851) (w 0x14845a34ef58a26 0x3be60ca83aa9def 0x28b277dc1cd1b5d 0x2ccc281846502c2)))) (q (q (q (w 0x16d42964efd8872 0x3c0646c882c9dff 0x3c0e54d8c610c1d 0x3092782c5a518a9) (w 0x183a612c00d00d6 0x3bc414a4f078c46 0x128c5728444852b 0x193c32886af0d46)) (q (w 0x1ed2572cb3f021a 0x13f45ac842302c2 0xec440b4ef1923e 0x338c07c88169e13) (w 0x183c62286269e17 0x333c2d3884f1052 0x2a2a2a0cd570a82 0x17ac6df46098c12))) (q (q (w 0x189a2a0c5af0a82 0xe6417f4c459e0a 0x17641b38d0501c6 0x253c2f58a010bae) (w 0x1b6c6df85af0a82 0x249a1b3c5ad0b5e 0x6aa2a0c0fb039a 0x28060e380871a5e)) (q (w 0x204a682c1cd1a9d 0x3f424f4d2f9c52 0x73451c4d4f8982 0x2ee62898bb89e1b) (w 0xe2c1c98d731029 0x2fcc60089068727 0x288642d87791442 0x2fa600c38b1a61)))))) (q (q (q (q (q (w 0x284413f8a1d00f6 0x216c61681c30ef2 0x1cec1c7875b03b6 0x251c16e83bb06d2) (w 0x704698838d1802 0x241c04b80b49ae7 0x35cc0c1817f00f6 0x70c42d87791422)) (q (w 0x9fc3ad873b03b6 0x30b41dd838f06d2 0xe34600894705ba 0x1cea05ac1c11a62) (w 0x7640f081c71442 0x2d605a88151a62 0x1d6c508c39b1a61 0xe3c69840b5816a))) (q (q (w 0x7a440a81df0eb6 0x288605a885b0e2e 0x28840e089db0a6d 0x28840e08539031e) (w 0x251c1b4870693b7 0x1de46988393071a 0x1d6c0ee81c5102a 0x2d438b81c113b6)) (q (w 0x5c467c8b008e0f 0x28840e587791a62 0x1cec0eb875b0382 0x1c1e05a87170e0e) (w 0x21940dd80a31a59 0x32f448382df0306 0x75c3bc873b129a 0xe343ad8947038a)))) (q (q (q (w 0x704698838f0726 0x1c1c51080b50e2e 0x1cec0da875a8727 0xe4c40a81e303ba) (w 0x70405a87171442 0x242205ac85f105a 0x2f21c9c041023a 0x22cc0d64707805a)) (q (w 0x242601a84209167 0x193433f8d9111f5 0x114c41849db835e 0xa5c55e8bd89443) (w 0x1c5c0fd868c9603 0x219442f882d08ae 0xe2c1c689469803 0x30b61ca8d308717))) (q (q (w 0x25a2696c2371bc1 0x843bc4d738b06 0x10442be8c010db2 0x1e8422985bd10b6) (w 0x17ec2dd80b51056 0x254c42d457d8586 0x168c54f85070a26 0x18ec2d988490afa)) (q (w 0xb0c67d867f0d0a 0x35cc25b8391102a 0x1f1c696894704d2 0x154c69880b50b6a) (w 0xe44698457d985a 0x237404789d68b47 0xfbc22246d98586 0x36b42d0869b0212))))) (q (q (q (q (w 0xb0c04786d90042 0x19fc77f869f0c9a 0x1e842d988490762 0x154c3f180b51056) (w 0x168c49d881510c6 0x39d21f7c7790afa 0x3cc03e89c105da 0x35aa4ebc1b90376)) (q (w 0x275c229885b08ae 0xb0c2d981871092 0x24ec1f785b50f8e 0x1f8c05a85a3102a) (w 0x15021f7c57d1a62 0x114c04845418586 0x2cc048c62f0c82 0xaa40b8821900a2))) (q (q (w 0x3dc45f81bf037a 0x249c33f80f301fe 0x20ac3d0873b1576 0x69c295807d016a) (w 0x6ea07bc2c3075a 0x2f9c0f98bf30f46 0x93407b89b901ff 0x34c403e87c70fc6)) (q (w 0x18fc33d82ea81ef 0xe2e16e838a85d7 0x20542318717169e 0x253a07bcd3101ee) (w 0x11741f5457d9622 0x218c2cf83eb8aba 0xc9c081862d0d32 0x22fc33986cb0552)))) (q (q (q (w 0x20ac3d088dd0cfe 0x22c043824d016a 0xfaa317c2c3011e 0x19fc14486cb0442) (w 0x8bc34c8cfb0cca 0x23c6a5862d0d8e 0xfae161808b010e 0xfac0b181031d81)) (q (w 0x18bc1a0833d1bca 0x217440a8a110eb6 0x93405a882b0f42 0x1f1c07b87790fc6) (w 0xd061c583ba81ef 0x3de698839101ed 0x343a1a0c2110681 0x1f1c1a08d11030e))) (q (q (w 0x249c39d434180fa 0x6fc0dd80f303ee 0x1f46888187016a 0x249a1c5c8150586) (w 0x3fc0de873b01e6 0x22da07fc0b503f6 0x12dc27288691276 0x150439d820d0a72)) (q (w 0xb0c1c580ff0ef2 0x3dc42d8341102a 0x93405a8d3100fa 0x259207bc7c70fc6) (w 0x93405a88150586 0xe441a0c7c70fc6 0x205207bc0f71a62 0xfbc6f343eb8722))))))) (q (q (q (q (q (q (w 0x3de07b864190c2 0x24ec1a1857d0e75 0x205442f87e3105a 0xf7c1ed8ade8d8f) (w 0x144c5db473b8a2e 0x9341c582ac8eb7 0x1f8c6f383ef10c2 0x19fc45f82c3075a)) (q (w 0x1f1c07b833b11ba 0x1c5c6948d31016a 0x6c06380908717 0xaa4193832300a2) (w 0x1e84320824d0682 0xb0c1d687e31056 0x237433f8673117e 0x2d43e380f70676))) (q (q (w 0x6e0d3838b0166 0x241c126809701fd 0xfbc0c1817f10c2 0x216c0fd8de713ae) (w 0xb0c69887e30036 0x2d407b833b0f8e 0x8343fc401b8716 0x9341938b8500a3)) (q (w 0x19cc42f87e3105a 0x3dc19d88dd0cfe 0x6c1c580b50f8e 0x18bc1a040918c82) (w 0x3dc19d83ad0fc6 0xfbc43340b38f8e 0x24442d80b310c2 0xfac6f2801b0ef2)))) (q (q (q (w 0x2d41d8401b9a62 0x2eda048c5a3102a 0x1d6c3138a7b151e 0x178425b8d430b76) (w 0x1a0c45a86010c0a 0xfbc43085730122 0x2de2048c01b1bce 0x2a7c53d80b38706)) (q (w 0x21243ad80c78bd6 0x24443489630b6e 0x379c1f786db0b76 0x31a00dcd310036) (w 0x24ec36389630a32 0xfbc36d801b0676 0x168c69885bb1bce 0x24613686568037))) (q (q (w 0x1de207bc2030369 0x2d45dd8503167a 0x6bc0848ca481ff 0x16c4432417f835a) (w 0x390449d41b58036 0x379c00d88650676 0x23c07f426d8b46 0x3fe0c384fb0ef2)) (q (w 0x3fc1c48b5b0f35 0xbb42ec85df0c46 0x19fc32686730646 0x9344a3826d0762) (w 0x308c430884914ce 0x6d43e385ad0b5e 0x6c43287e3016a 0x168c40a8d311bce))))) (q (q (q (q (w 0x2bea00dcd310732 0x286207fc2f51846 0x10e457341b593ca 0x304428184690862) (w 0x26bc3f5426d8a26 0x11c418043418fe6 0x7c463a438b88e6 0xfbe3e481b887d7)) (q (w 0x2522239cc510371 0x140222dc45b08be 0x1a4a22fc4fd1886 0xe6471d45a38316) (w 0x37122ddc255072a 0x38ea2ddc5bb141e 0x1bca300c35306ba 0x48c094869317de))) (q (q (w 0x3ad46a7462f8b76 0x2dac23285e110ca 0x186444b85df0bb2 0x224444c833b0dd6) (w 0x16ec195862f0f0a 0x38ea300c6010e8a 0x1806300835506be 0x1802317c8ab0761)) (q (w 0x190619886018732 0xe24320825f0b45 0x168e6eb85bb1a02 0x98439686db1475) (w 0x18046e18293162e 0x168e2d188910b76 0x16ee40683450fe9 0x1806119823105c9)))) (q (q (q (w 0x190641281c70ecd 0x1fc43c3805b167d 0x226c1a288dc8caf 0x205a363c7f11046) (w 0xb0c15446f39cca 0x164e20d85928553 0x1ea38bc0511da1 0xb0c69a405980b2)) (q (w 0x2ae438b87228eb7 0x341433f87470c9a 0x16c42188830766 0x210c44189fc8e2f) (w 0x3bdc76c47a18a26 0x28f439189d509a2 0x3b443d0851310ae 0x6243d38c108f43))) (q (q (w 0x146c65347a3801a 0x1f8e021815a8f8f 0x56a42bc1a51e19 0x23dc23c80dd01ae) (w 0xf640258b1106de 0x2f0206bc58d07b6 0xd144d4485d8686 0x7960f2878690bf)) (q (w 0x6b2430c1871a3d 0xb0c73a81611d7e 0x220e07d8d0890cb 0x109a0cbc197033d) (w 0x113c36c869d00ae 0xc9a010c02119e2 0x67e07d80578686 0xb04040891906ed)))))) (q (q (q (q (q (w 0x19fc34f8020884f 0x2fa010c2c3076a 0x3b2459f444f8416 0x744769469d821a) (w 0x134469281328db3 0xb4616881349157 0x241e17b82f91ba9 0x24661f481cf12dd)) (q (w 0x1d1c43387d518ca 0x1f56446878710e6 0x1bca433ccab0775 0x1bd439e877b039a) (w 0x70461c88670de7 0x229437c8dbe8deb 0x5843b58e971bce 0x1be62d785ad1d36))) (q (q (w 0x1aec51185071581 0x36a2433c1ab0c9a 0x219c0b085010c46 0x1cec23c8de7114a) (w 0x1bd437c876b12fa 0x3cc17b82f912fa 0x4bc08e832b0016 0x1bd66ed89070252)) (q (w 0x27e237cc43b18e1 0x16e428985331206 0xe64004473b92fa 0x22366a9858310cf) (w 0xf7c23c83831821 0x27e45308ef49207 0x223439d85b71206 0xcb417882f705f2)))) (q (q (q (w 0x25f401a812f0016 0x1cee483832b0dea 0x3a6a446c9f913a9 0xb84109490382c2) (w 0x181c09a839b0b86 0x169456b83990d1a 0x1bfc27089f91222 0x1bd41c8873b12fa)) (q (w 0x241c0058129023a 0x381a109c32b05e2 0x84c3848607846e 0x181a37ac32b12fa) (w 0x380c6e4460792fa 0x239a37fc1af0c9a 0x1a361b281c10d1a 0x1a3437f80811c15))) (q (q (w 0xd9400882bb05c2 0x27c42d285c28d1b 0x1a34296473b850a 0x355c308873b05ae) (w 0xbe430381350b12 0x4419680f305e2 0x1bd4195897d0426 0x132c58881328c0f)) (q (w 0x1bd616d80b88d1b 0x273439dc623133d 0x4b470385890c22 0xbdc17c897d0c0e) (w 0x21c2303c2130656 0xb54753490799b6 0x2f942008e06924f 0x14196832b12fa))))) (q (q (q (q (w 0x2c8c3a685430c0e 0x24ee10982f9025a 0xa7409a86fb124d 0xe444be893b16ba) (w 0x1d340dd8b23085a 0x4b408c81831caa 0xcac17882f705f2 0x286a37dc6070426)) (q (w 0x381c49e8623094a 0x440328503154e 0x2a0a493c2130316 0x1854308868d0c46) (w 0x2d7414e813504fa 0x1417882f7124e 0x25f437d82130022 0x84c00281330656))) (q (q (w 0x249e29682f70df6 0x1a344e683831469 0xbe413e86150c22 0x484008800505ee) (w 0xcac4be8e07124e 0xae249dc6fb0426 0xbe41c1893b1caa 0x249c090832d05ee)) (q (w 0x249e29682130526 0x17d430a828301a1 0x7046338d2509ca 0x1d342528aa69277) (w 0x188c309868d086e 0x10de4be8011000a 0x16e43468b271c0d 0x25f400880051506)))) (q (q (q (w 0x1bec49382a5086e 0xbe417b82130c0e 0x33f440b44378656 0x249e6d684530c9a) (w 0x1dc2455c8ab0c25 0x1a2432a83b31b5a 0x36b44b58cf092df 0x13b6276886a92d7)) (q (w 0xe6c703893b0225 0x25f437d821305e2 0x30f249dc3910656 0x10124d4c0050316) (w 0xf64215844b094e 0x10ae00880050d1a 0x184c346c6231351 0x10dc4be85b30856))) (q (q (w 0xbdc19582130df6 0x228437f876a8657 0x1f404a80a50a5a 0x84c07982f90656) (w 0xe4449d84370c0e 0x2cb418140a58df6 0xd7c700421384e2 0x23740d587848657)) (q (w 0x346a215c6890caa 0xc5466646078c9a 0x40425046fb84e6 0x307a49dc4bf0dff) (w 0x233465a49af8b6e 0x9dc0628df503fa 0x16cc5328a8b0776 0x14b4038820506b6)))))))) (q (q (q (q (q (q (q (w 0x1dea062c32d0066 0xcb6438889f12f6 0xeec73d829d1d8d 0x1ee41ad85fb18ae) (w 0x227c1088df4913f 0x140a44fc20500e2 0x22ac298858b132e 0x8240fe85eb129e)) (q (w 0x36c102835b12fa 0x1ee41ad8e7b0566 0xace29680c5040a 0xb9c73d827d19bd) (w 0x31444f82b30776 0x316296820506b6 0x1c343b78ce51b11 0x14ec2d9898c8567))) (q (q (w 0xd6c062833706b6 0xb1415940c5840a 0x26bc0628c1e8567 0x3141b28204818b) (w 0x29419b40c58722 0xb9e1ad87b9058b 0x176413c828119b9 0x278c13b8cdc8a63)) (q (w 0xe646678531162e 0x17642d885ad01fe 0x14c62d782f91846 0xde01b8035141d) (w 0x3402017c02f1d11 0x1304522489f8536 0x26be0338ee092fb 0x1bec4a2cc9b1289)))) (q (q (q (w 0x9cc17c8a150536 0xf2c51d46fb862a 0x1cca4dcc2250452 0x19fc1d8882513fe) (w 0x275e327864d116a 0x37444f8d0d1475 0xce244fc00d1a02 0x1bee17c83330df6)) (q (w 0x38437585691409 0x1c44f83390df6 0x3a5419c489f85f2 0x198451d49f185f2) (w 0x16e401780370cc3 0xbe419c86fb04c6 0x1bec44f85311b0a 0x27c451d83cb0672))) (q (q (w 0x16dc70449f185f2 0xce437d89f104be 0x322c13349f185f2 0xc746b18dcb1806) (w 0x144c42542678472 0x130403582d90a06 0x60c0ec8859142a 0x1e7c42487390656)) (q (w 0x21544098ccf0eb2 0x16cc296884d104e 0x227c2e280c50b6a 0x4b4298839901e6) (w 0x27c409482670232 0x26e218ec39b05f2 0xc740c38a151cba 0xc764f8889f0252))))) (q (q (q (q (w 0x23ec00b807d0179 0x363c0a28149038e 0x18046ec86970586 0x16dc1e5817d0a5a) (w 0x19f4114879f1476 0x3cc06287990d26 0x27c40c5889f0266 0x3982195c31d0a62)) (q (w 0x1b6c51d84a91d22 0xcac298806900c2 0x3b04296475993e2 0x1e7c39585b7039a) (w 0x1d643cc86930cfa 0x3140b0832b0242 0x27c4079889f0a62 0x3a94099432b863a))) (q (q (w 0x4cc1ae868c8267 0x28ec2ec8551199a 0x1ac14986db0b72 0xcac50a89b900c6) (w 0x14c44f88399113e 0x4ce17c8267063a 0x6ac0b089af1429 0x1ce433f81cd0c9a)) (q (w 0x2c5c19d835d075e 0x1ddc3cf82c304b6 0x14b442a8813199e 0x99c09985b50b66) (w 0x3cc44f82f9018a 0xc7429889f10732 0x99e6c18d4e8267 0x19fc2608933148a)))) (q (q (q (w 0xd7c0e683af10b2 0x1ddc39c88490586 0x31442a8813199e 0x19843b4432b8676) (w 0x14b419585b30db6 0x32b40178037000a 0x7344be8858805f 0x1ce442485e106be)) (q (w 0x300c48d8ccf0eee 0xc5401782a50b6e 0x32b408e812f0676 0xe6418e81330016) (w 0x27c429882f9018a 0xde0d58770805f 0x1d0a099c6550856 0x71c0ec87831912))) (q (q (w 0x31bc4a9431d8382 0x16bc44b82c30706 0x73c0388dbf1b92 0x379c4398c650faa) (w 0x14b429d82f708f2 0x56a195c8a50ed6 0xe6c19b83110052 0xa605283611622)) (q (w 0x14c2188447037d 0xa41958a6f030e 0x2234439852d00e2 0xbdc23c80a51bba) (w 0x39545fd40298a76 0x188c74d8c9d1902 0x2f5c1c183810732 0x2946ee85b10b6e)))))) (q (q (q (q (q (w 0x14e29d82f708f2 0x2c5444b85071b65 0x379c63285b30b5a 0xa46af88a503ce) (w 0x14b40388dc907c6 0x3774446887300a6 0x36fc2d68d928053 0x377444688730b66)) (q (w 0x188c1af861080a7 0x14ec58f8399179a 0xbdc2c38e1e85ef 0x223443983e3162a) (w 0x163430442f79bba 0x8544f180bc8657 0xcac2108b110c16 0x1c8c01f8ee914f6))) (q (q (w 0xfcc432808100fa 0x6240c386910ed6 0x14b43cd88971b92 0x16dc59185af018a) (w 0xe6c02d82f70882 0x14ec6ee888d07c6 0x208a014c0530052 0x18e40cf80538722)) (q (w 0x67a17bc1af0c9e 0x202c6e483430cea 0x229402d87f1049a 0x2ce2195c52d0ed6) (w 0x16bc56f43af8a32 0x377401483db0a2e 0x32ca215c3af1086 0x22dc3a387230676)))) (q (q (q (w 0x21cc25e83d708c6 0x16c2db852d0a66 0x182645c88dc8a63 0x123c4e285310d21) (w 0x225c53d84970916 0x3146e483af1646 0x1264215889b0882 0x10ae29d85b31d2e)) (q (w 0x2d1c62a848b1629 0x125e0c38ba28917 0x10436689d10509 0x1d1c2ce864f06ba) (w 0x23c5d687b5035a 0xfa40b081870ed6 0x224c29d8dbf1d36 0x29fa298c007000a))) (q (q (w 0x1efc3cd46618a26 0x1f2c3acc06b0d1b 0x267c0c38bbb0f4e 0x140c3d387588ed3) (w 0x1e7e1c287598a02 0xeba3eac30b0a65 0x36fc1b38b1109b2 0x335a1b3c3651bba)) (q (w 0x195c25e864d0d76 0x21ca32bc87300b6 0x141c2898cd7097a 0x10c403587ca9047) (w 0x132c78348498f46 0x3d452748b98b0e 0x335c2638da30e8e 0xc9a07ac87300b6))))) (q (q (q (q (w 0x293c0fc80f313be 0x1f41db81bf0376 0x1b1431f867b055e 0x2c3c45c889b01ea) (w 0x144c143884914de 0x141c28c893d0a2e 0x1fc43b487cb049a 0x14b444988431bba)) (q (w 0x16bc3d185ad1d2e 0x3d629d81870b62 0x21262898ef713f9 0x3074391845510e6) (w 0x3bd248dc84311da 0x10b443985130faa 0x3a6c002874d0092 0x16b46ee889b1236))) (q (q (w 0x16c42d787a31b7e 0x1f5629d818701ea 0x2c3c4768bd1142d 0xc2c3088623133e) (w 0x1f542c48d5706be 0x3d41ca8399179a 0x16b42d8853b030e 0x32bc34840f58b5e)) (q (w 0x132c2528a83066e 0xe645e68d5706be 0x16bc3d188431bba 0x140429d83950b62) (w 0x1f543ac87ca8fab 0x14ec2d885af0f46 0xe646d88bcc8fab 0xb0426c811f0e46)))) (q (q (q (w 0x9340cf82ad0e8e 0xe645e644d98fe2 0x246e1ca8d5711db 0xe641c18caf065d) (w 0x246c2658ad70c16 0x18e433484d91dba 0x3c4348864f0ca2 0x5840be818b035a)) (q (w 0x210c6ee83950faa 0x1e8c2d68e9700b6 0x3d43b5808f0a76 0x16c429685af1b7e) (w 0x1a42197c3651b92 0x22e449e44d98316 0x210c6ee832f0a32 0xf6c18588c6865f))) (q (q (w 0x16bc2d68843065e 0x3b0c6b38ef0865f 0x182e02d8843127a 0xcec126810d1255) (w 0x161c01486150fe2 0x377430583d907b6 0x14ec3d1805b1086 0x14b407a876b011e)) (q (w 0xcbc6f383e90b62 0x16b474b85af1b7e 0x139c28c8ef08c17 0x2eb458787471622) (w 0xfa430584b70616 0x14ec6ee832f1bce 0x16b474b805b1086 0x36fc07a876b011e))))))) (q (q (q (q (q (q (w 0xcbe2d8852d0b5e 0x24f45a382751de1 0x1448181ac84eb 0x195c36280490caa) (w 0x2c5443985071046 0xf641ed84e30c17 0x12dc5d6874704ea 0x16c44988431bba)) (q (w 0x1dac047853b0f46 0x226c2d8852d01ea 0x36fc6f383e9065e 0x9d62d68e970b5e) (w 0xf641ed8ef50c15 0x1e8c02d85ad1126 0x3d43b5808f0a76 0x16c429685af1b7e))) (q (q (w 0x182e6f3832f1136 0x12f402482590a61 0x17045e6853310e6 0x189c3f883950732) (w 0x182c49e848b15ca 0x37746f383e904ea 0x3a5c02d88430a76 0x3d43b5808f0b5a)) (q (w 0x16c429685af1b7e 0x315213ac32f1136 0x122e49e8b471316 0xe40578215017d) (w 0xcdc1cd827f00f6 0x1411b853f04b2 0x170c2d386708a63 0x335a298c5af0a62)))) (q (q (q (w 0x272c3628507096e 0x14c415d85c10f52 0xfdc52189f30836 0x16c449853b025e) (w 0xf6c1ec85b101ea 0x210c2d782750916 0xcbc1028dc91bba 0x170628989fc8a63)) (q (w 0x226c2d685310091 0x122c1ec85c110e6 0x210c13a85af065e 0x361c3a345319bba) (w 0x5840c58d050d22 0x1e7c1c887cb1b92 0x1dac29d85b10f46 0x9d424583d901ea))) (q (q (w 0x377442185af065e 0x34ca305c5310fe2 0x42408186c10c6a 0xa1c15788df0cd6) (w 0x1ecc026818b0f96 0x1fc404788811082 0x229407d82f68caf 0x195c34883f711ca)) (q (w 0x1fc4126860b0a0e 0x10242e088730a62 0x226c13a848b07b2 0x3d43b5808f065e) (w 0x16c74b8dbf0f46 0x16c429685ad0b5e 0x3d6421853b1bba 0x9d64bd82c300a5))))) (q (q (q (q (w 0x4343a38d870035 0xbde19083d901f6 0x1604197c3910d8d 0x225c29d85430ade) (w 0xfe4190805b01ea 0x914126867f1d2e 0x225c0d782750c9a 0x14ec07a82f700b6)) (q (w 0x12f446242759bba 0x37242cf82a887f3 0x57c2b8820b0ab2 0xfe444d84e70c2a) (w 0x19442f0831f0cd2 0x19bc27c8a8d14f6 0xcec17683050f36 0x18e436683270652))) (q (q (w 0x224c420853b06f6 0x6400280f5112e 0x93401f82a507b2 0x14346853a863f) (w 0x22d418f448b800e 0x2a340b0848a863f 0x144439831f0c9e 0x69c02d832b0736)) (q (w 0x14ec15282f70642 0x16cc74b844b010e 0x210c6ee80810e46 0x1f40478dbf07e6) (w 0x1504029408784ea 0x21c00d8d87114a 0x36fc2d98e97049a 0x14ec6ee8275011e)))) (q (q (q (w 0xc841ec80f5112e 0xa3c1588b20810f 0x30cc1cc867084eb 0x1f1c1ec827485ef) (w 0x20c391803f05ee 0x142db8dbf0862 0x14ec043852d07b2 0x33fc6e4403f80fa)) (q (w 0x3ec0d7864d0cfe 0x16dc6df87a1114a 0x225c6ee8d87007e 0x14b41ec805b01ea) (w 0xe642d5403f810e 0xc8401f801a84eb 0x36fc77a8ed0807f 0xf6407a88970b6e))) (q (q (w 0xfc24c80870a5a 0x3d470f403f87b6 0x14b2043c51310e6 0x1a2404385b719f6) (w 0x225c44988230d8a 0x226c6f3805b01ea 0xf6401482051b92 0xfc3f883db1086)) (q (w 0x3a5c2cd8c3a810f 0x224c12282630552 0x19a431d80f5112e 0xd3c689874685ef) (w 0xe218fc89b0676 0x1d1c079807d0086 0x193451c81ab035a 0x225c18f88dd0cfe)))))) (q (q (q (q (q (w 0x1a1467d431f81ea 0x3d444b831f05ee 0x16dc29642f79136 0xfcc0b082f7063f) (w 0x37240438b150a02 0x379c23c8029040a 0xf64003805b1086 0xa601f87f107b6)) (q (w 0x97c01c80991841 0x21e09780f5112e 0xf5c74b82630add 0x21cc6e480870a5a) (w 0x27cc20e889b040a 0x2dec45284b70996 0xfdc0978d871486 0x150c01f87f10052))) (q (q (w 0x3d444b88431bba 0x16e2014c3d900b6 0x2a40538e9b0e9e 0x1c0028129037e) (w 0x8f4180403f830e 0x1c002879b052e 0x27bc2db8e9a810f 0x61c01f87cb010e)) (q (w 0x37741ed80290f0e 0x1c00280f50a76 0x1c6b38b588053 0x210c6ee8029127a) (w 0x61c6ce876a807f 0x37241a2803f02c2 0x2b7c13a889b0722 0xa449e805b01ea)))) (q (q (q (w 0x379c3f888431bba 0x30cc5e6403f8a76 0xe5413ac399070a 0x36fc74d84570e46) (w 0x225c29d803f1672 0x24f4003800501ea 0xfe4218ddd0052 0xb0c086808f11f5)) (q (w 0x267c6e4876b05ef 0x2ce423c8dbf0722 0x3d444b853b07be 0xa449e800700b6) (w 0xcae6f388431bba 0x61c043c0870f95 0x1c043448b800e 0x193433f832e810f))) (q (q (w 0x1dac0438161151a 0x14b41958adf0916 0x225c29d8de7007e 0xa449e805b01ea) (w 0xfe3f888431bba 0xc2c33f86070959 0xe4462a86c707fa 0x225c1f18adf08d2)) (q (w 0xa449e805b01ea 0x14b401f88431bba 0x21e29d848b0ed6 0x36fc1fe84290895) (w 0x2192185c07d011e 0x14ec1c88dc90f7e 0x225c043832b8616 0xfc003805b01ea))))) (q (q (q (q (w 0x14ec245876b0a5a 0x2cac768408782c2 0xcac1f1432f8bf2 0x1dac0438b5908d2) (w 0x225c29d852d0916 0xa4003805b01ea 0x21e01f88431bba 0x189c1ef8395065d)) (q (w 0x140c48a84391b7e 0xa449e80f5112e 0x14ec01f88431bba 0xcbe1ca853a8657) (w 0x58413a8edf0e2d 0x21c3f880f5112e 0x372429d81870ed6 0x1e84195832f1b7e))) (q (q (w 0x3d444b85b71b7e 0x2f5a195c087007e 0x21c19583e308d2 0x3774014893d007e) (w 0x4bc5b8403f9086 0x21c2158de6810f 0x24f40598ae6810f 0x2ce60b884307be)) (q (w 0xbc4059835f11d9 0x140978c171d3a 0xfc4218ddd0052 0x272413a40b38a76) (w 0x3a6c4bc84570e46 0x1407a88970166 0x3774014893d000e 0x16dc6df853b1086)))) (q (q (q (w 0xf8c1558c548167 0xa449e80f5112e 0x16dc6df88431bba 0x165c19b40b38166) (w 0x16e426a826307fe 0x23c4324275825e 0x61c3b583830557 0x150c6df82751d36)) (q (w 0x1402d80f5112e 0x14b429d803f000e 0x9d64058dc90166 0x1dac185838310c9) (w 0x9d459c8915030e 0x24f402d80f5112e 0x14ec4218ddd0052 0x202c6e480b30a5a))) (q (q (w 0xf8c04382748167 0xa449e80b3007e 0xa607a8ddd1086 0xe2201fceb90d21) (w 0x2a0c0358a7b0de2 0x62c28985010a06 0x2842d98dc0810f 0x3d444b808710e6)) (q (w 0x14ec01482a5007e 0x32e42538d528167 0x16cc2c1825b0802 0x9d61af8237164e) (w 0x26a426586231449 0x9d42dc8b23122a 0x62c70380b306be 0x37742a1803f001a))))))))) (q (q (q (q (q (q (q (q (w 0xa407a88430a76 0x188c50d403f854a 0x24f42658395179a 0xa4414a87590a32) (w 0x2ce421800d0f96 0xcec2738edb02b5 0x1dac4418e050e8e 0x9344398de7037e)) (q (w 0x3a5c28989e9088e 0x16cc4e28b590a0a 0x36c3d382ed122a 0x1a443cd87a301aa) (w 0x210c29d8ddd0166 0xb0c152802900b6 0xfc3f880f5112e 0x3560c484d88167))) (q (q (w 0x2ca13acb7d11b9 0x2ce014853b01aa 0xa4649e8a8315bd 0xb0c61d859b11b5) (w 0xedc0f2887285e3 0x35473a8087011e 0x343df82a50052 0x3a5c2d98dbf0586)) (q (w 0x22fc342863b05e2 0xeb402d86c70cfe 0x225c01f87f11136 0x14ec07a80b31126) (w 0xc2e2d987a283cb 0xbc474b81e50d22 0x19fc34288bf0c76 0x1fc4059889b0d8e)))) (q (q (q (w 0x225c44983ad007e 0x14ec014805b01ea 0xfe29d8053054a 0x29ea029c459112d) (w 0x2fec19b84370de2 0x1e54541850300ca 0x9542db8dbf00a6 0x4e41498e070712)) (q (w 0xa406a80f51bba 0x14e29d803f0a5a 0x1b6435a8ed51145 0x2e043b5810d0946) (w 0x3a5c15b82b107d2 0x119407a88970b6a 0x1fc41c48ad31bce 0xe545e680dd1dca))) (q (q (w 0x38c01f852d0732 0x10ec6df86910a02 0x35428180530862 0x11bc2fc853b0052) (w 0x14c3488501072a 0x16e29d802901aa 0x229456586ad19fd 0x22343b580d710e6)) (q (w 0x16c48a896107c6 0x37742fc8ee50fe2 0x37423784651086 0xe545e68ad31bce) (w 0x1a4428080e30732 0x35401f852d00a6 0x189a02dc53b0052 0x3d402d8a7b12f2))))) (q (q (q (q (w 0x14c348853b15a6 0xfa474b40298052 0x3d41e9889680a7 0x144c439803f0a5a) (w 0x3042014cdc90052 0xe44014403f8b6e 0xb1419840298a76 0x2a0c26589cc80b7)) (q (w 0x3aec6ec89a90f2a 0x9dc30a86110c46 0xd7c02d8255195e 0xe64665883b1bba) (w 0x14ec1ca80290c32 0x3bd44ee85008167 0x1d34216818b0a26 0x1242d68d9681ab))) (q (q (w 0x225406a886f01eb 0x18646df80050166 0x225206ac53b0052 0x186400280b301ea) (w 0x212404340f58052 0x36fc06a80f510de 0xa430c883b1bba 0x28207ac53b0166)) (q (w 0x144c2d7886f0b66 0x186400280f51352 0x14ec75d80b30052 0x29144998b028143) (w 0xec46f38ea10cfe 0xd3c0ec80f3025e 0x14fc12c88a5066e 0x372441d80a10462)))) (q (q (q (w 0xe541cc8ccb0722 0x2cc44a839b0ec2 0x14ec75d80290c32 0x3d605481be8143) (w 0xc740e381870ed5 0xe6c3b083911b92 0x4e629d80290c32 0x35629d8b2301a9)) (q (w 0x7961ed846916b1 0x141c289878b10dd 0x27cc024886e856f 0x33c41f284210ade) (w 0x10bc6358dbf0ed6 0x140c1f1842300ca 0x150c06a81e51506 0xa04296883b1bba))) (q (q (w 0x19fc34f827304fe 0xe6c3b081d90762 0xd7445282b70676 0xe541cc8ccb0142) (w 0xe446e480b3112a 0x62c00280290c32 0x3d474d42818a76 0x127c3b580f3030e)) (q (w 0x3a844ff85c91a9e 0xa430c853b1bce 0x2d1c6cb42c5914a 0x36fc136843110de) (w 0x261a136c0290c32 0xe0c281826d088e 0x8c4162812f0672 0x24cc45a82b70502)))))) (q (q (q (q (q (w 0x7641d8867f0d06 0xd7413f8273114a 0x20ec75d80a10676 0xe6466583911b92) (w 0x14ec1cd8761072a 0xa430c80b3112a 0x30cc5518dbe8143 0x28460b83810b6e)) (q (w 0xa430c83991996 0x272a136c53b072a 0x62c54181e50b56 0x377415b826d0d86) (w 0x22541c88dc91076 0x332c12a85990166 0x224429d83950732 0xa430c80a10b62))) (q (q (w 0x1d0c0908a6c84db 0x332c050825504da 0xe5401486190732 0x25fc11841218a76) (w 0x48441d80d50a7e 0x18641cc8ccb06ba 0x35629d83950052 0x25842da80531b7d)) (q (w 0x353c079876b030e 0x19fc499849d093e 0xd3c52283b10b92 0x379c06a88a51d42) (w 0xe446e481390242 0x186405988950a76 0x318a029c0a10052 0x173424f84b713aa)))) (q (q (q (w 0x4f46f38da70202 0xd0c1d8867f1266 0x1d840ec80530fda 0x372401486190736) (w 0x21ba050c53b0722 0x22446df84531dae 0xa430c85b10b6e 0x14cc43740b38142)) (q (w 0x29144ca84b701ab 0x1dac07d89c10b96 0xadc5698301092e 0xe5405080b3112a) (w 0xd0c1d88683116a 0x1d840ec80530fda 0x372401486190736 0x352050c53b0722))) (q (q (w 0xe446e482b7098e 0x12dc01486190a76 0x3a5c2d988528167 0x67c07d824d1b5a) (w 0x289431187690ed6 0x332c25b80b3112a 0x14b433983950732 0xec433f864d0142)) (q (w 0x76402987ed0686 0xe6c3b083911b92 0x2ce01486190a76 0x341407d8191027d) (w 0x191428387690ed6 0xd0c1d880a10d06 0x37240ec80530fda 0x14ec1cd87610722))))) (q (q (q (q (w 0x35605980290c32 0x10a46f38daf1b7d 0x27e426884db0ed6 0x21bc28989d50ed2) (w 0x20ec6ee80d50a5e 0x28429686870d82 0xd0c1d8867f0c9a 0x37240ec80530fda)) (q (w 0x14ec1cd87610722 0x35605980290c32 0x270407d87690ed5 0x225415b8a450b96) (w 0x76405080b301aa 0x1d841c88dc90686 0x14c3f6853b0736 0x235a050c0290c32))) (q (q (w 0x267c5dd87a7184a 0x82059c1870916 0x354c6df889107ca 0x15c474b85b30b5a) (w 0x23bc3028245049a 0x19fc3418673116a 0x71c52283b10b96 0xe6c3b088390f56)) (q (w 0x186402987ed068a 0x14ec1c88dc90052 0x144c71a886e8043 0x1d841c88dc90a0e) (w 0xa430c853b0736 0x84059876a81ab 0x3541ca883b0a5a 0x186402987ed068a)))) (q (q (q (w 0x14ec1c88dc90052 0x7dc5fa8dbe8043 0x39340dc89610e3e 0x29142e589c101e6) (w 0x61c01080a10e86 0x186402987ed068a 0x14ec1c88dc90052 0x78448b886e8043)) (q (w 0x134c29941218382 0x3a403681928273 0x190c31b8ca50c6a 0x21bc29784111bc6) (w 0x434302801b0272 0x22d436081090206 0x1a1c3b589c10c96 0x17942f186810d06))) (q (q (w 0x29141d880210b96 0x22541a280d50242 0x372441c87ab10f2 0x9a41cd87610722) (w 0x14ec1ca83991996 0x2843a180530fda 0x2242010c0290c32 0xa430c85b107a6)) (q (w 0x23c15d88fa80db 0x2cc3b585c3021a 0x372430886230c42 0x14b402987ed0722) (w 0x23dc6f3883b06ce 0xe64665836f0b12 0x2843a1853b072a 0x8406ac0290c32))))))) (q (q (q (q (q (q (w 0x37241cd876103c2 0x1864036853b0722 0x17dc50040e98052 0x11746f1894902fe) (w 0x142c32680b30ed6 0x254c33f85070a12 0x3a444882c319f6 0x21e40f0806d0a5a)) (q (w 0xe5441d88390f56 0xe6c3b083911b92 0x186402987ed0a76 0x139429940e98052) (w 0x3a443785130207 0x186405087430042 0x3a633080218052 0x19fc326817f1b19))) (q (q (w 0xd1426284c30762 0x5fe2db88528213 0x186403689d510dd 0x1b601084b70052) (w 0x422090c1210ec1 0x93474b41098102 0x1f44488cc50b5a 0x61c08d81bf08c6)) (q (w 0x21e416081090ed6 0x14b43b088390f56 0x21bc25e801b00da 0x14c3f6834501d2) (w 0x2843a180210242 0x372401486190736 0x6e2084c53b0722 0x6460c3811b03e6)))) (q (q (q (w 0x3c4188800d0f35 0x24541f889c28327 0x67e0f287a30f4e 0x9f40ad84a90841) (w 0x24f455380b904f2 0x2af43ac805d184a 0x67c18087cb0f36 0x1b441d81e50326)) (q (w 0x3a443784bd0036 0xe6c01084b700a6 0x42438f80451bba 0x14ec1ca83991996) (w 0xa430c80a10e86 0x10cc4d98b2080bb 0x23c079894910a6 0x6ac50086c300fa))) (q (q (w 0x5840c4818b035a 0x1d8441c87ab10f2 0x1b429680530fda 0xe6c1c88dc90242) (w 0xe541cc8ccb008a 0x186405087430a76 0x6443b5805d0052 0x19fc32681090e3e)) (q (w 0x131426183b10036 0x14c3f68345097a 0x8409080e910de 0xe446e480a10e86) (w 0xa430c853b0736 0x3c408f8db080bb 0x2cc56986c3042e 0xa0c31180d10522))))) (q (q (q (q (w 0x194c06a8a610b1a 0x3a4029883b11ee 0xe446e4812100da 0x2d241b78ddd0736) (w 0xe64665805d112a 0x2843a1853b072a 0x8425b80290c32 0x3c41888cb081a3)) (q (w 0x17d469d8ade81ab 0x4261ed83df0a2e 0x85c025893d0ed1 0xdbc6d8815902b6) (w 0x36fc04789da82b3 0x10cc1d7876b0d16 0x21e449e83e30166 0x14b43f688390f56))) (q (q (w 0x21bc6f384b90976 0x42406a815901e6 0x17444a80d1052a 0x3724090806d01d2) (w 0x2843a18021096e 0xe541cc8ccb00a6 0x186441d83910736 0x2ce6ee853b0052)) (q (w 0x271421789091ba9 0x185c3118aeb162a 0xf642c680d70096 0x42406a81590166) (w 0x22541b780d1052a 0x14c41d80e900ba 0x1d0c01084b700da 0xe541cc8ccb0142)))) (q (q (q (w 0x186429d839b0722 0x6fa010cddd0052 0xa60c380a70252 0x14e32788b513fd) (w 0x2ec05c803b0429 0x1b672985d880bb 0x98475b40a18db6 0x1cb451d86db0452)) (q (w 0x154466640b38042 0x96c2b485d91986 0x284010829b162e 0xccc059838500d6) (w 0x2860108cad162e 0x2cc050818b1429 0x846568b170666 0x1e640e3862e8143))) (q (q (w 0x62c33e86970722 0x5841bd8187121e 0x275c13388248167 0x2f8c399881506be) (w 0x1934357867f0762 0x2ee19d81ab0c9e 0x24cc45a8ee30c05 0x1e2433f86830982)) (q (w 0x1de43b8835f0762 0x319c05d872917be 0x8419d83910732 0x474094817d0142) (w 0x34040b080b3025e 0xcec0108a15062a 0xe14059c0f30142 0x205c52288748177)))))) (q (q (q (q (q (w 0x13bc2998c5d08a6 0x140c2d1843107b2 0xbc63385e10c46 0x1eb44b185b70b62) (w 0x1bac1c8839b0bb2 0x47409480bb0f36 0xcec0108005025e 0x227c4dc40bb8142)) (q (w 0x2cc01080bb0526 0x3444d7879a81a3 0x34601080b3070a 0x1cea06ac9451999) (w 0x2ee206bc0210b9e 0x3a633f8933093e 0xec440a8a97102d 0x144c0e08c5d01d2))) (q (q (w 0x140c01781bb0b5a 0x1b6c06b8d0708ca 0x26e4031806b00da 0xe44068812d0246) (w 0xd7c1c280f30676 0xc5414d80d506ba 0x28401080b30176 0x1544433822280db)) (q (w 0x28ec2ec8a670796 0x1bec0c581891c4a 0x840368a0f04e6 0x15942c9406d8142) (w 0x253c66f836504ee 0x286102835b0f72 0x2ce0108e9512c5 0x17842ef8c7713fd)))) (q (q (q (w 0x34664585690177 0x20243ff81e705b1 0x34206ac7f71002 0x4b45748d3101e6) (w 0x1bf40508df1069e 0x2cc6fe83330232 0x34603680210662 0x1b6c05dc0bb0bb1)) (q (w 0x37f4574834f01a2 0x46469886fd0166 0xcc419980f3025a 0x1b401080a11be2) (w 0xde474a8afa81a3 0x34401080a104e6 0x1d8206bc13d0bf6 0xec418e8ce707d6))) (q (q (w 0x1c32084c13d1be2 0xec40e081e31416 0x1ad434481090c3a 0x37ca084c1851be2) (w 0x14b40e080d517d6 0x1942d685b50376 0x14142f085070a26 0x127c23285db0a02)) (q (w 0x171411481850212 0x4a4068833b1be2 0xce40968d310246 0x1b401080a101ae) (w 0x4b469880bb0db6 0x8403680d70672 0xde205dc0d10676 0x28419c8273062a))))) (q (q (q (q (w 0x2ea06ac0d10042 0x354079812d15d2 0x2ee2fd806d027a 0x14d206acdf30ff9) (w 0x35206bc1f70a26 0x3562fd8d31097a 0x11c44ce8a7912b5 0x12dc06b80d51c62)) (q (w 0x1b6a084c1190042 0x4865b584710ad6 0x48e0108e950bbd 0x180c2f08e950bb1) (w 0x34419d89330dda 0x1bf408c83390212 0x4f6010806d0176 0x21c20acc5610841))) (q (q (w 0x17642f08beb0b5a 0x140c562850702b2 0x7040fb815102a6 0x6e43d8807d00ca) (w 0x14b462d8a2f037e 0xcec050826104c6 0x46419c82450bf6 0xed42d789d882a3)) (q (w 0x7040f9868904be 0x1afc5f686f70446 0xfa42f08c1f0c06 0x54436d8e8f0bb2) (w 0x11dc09e849d07ca 0x34c409183cb08ca 0x335411f81090242 0xd7408c83530672)))) (q (q (q (w 0x2846f880bb0dfa 0x34419d806d0042 0x4265118f088177 0x4240e08a0b1791) (w 0x3a424f89330d76 0x25a41148d31096e 0x146c0798129183e 0x11c428384f70a26)) (q (w 0x16b42af846508ee 0x176c5fb83390b66 0x2cc66a86fd0db6 0xd541b089630bd6) (w 0xcec05d8dfd06be 0x840508df101a2 0x2b4424f40a180da 0x2ee07e81cd0167))) (q (q (w 0x17842f58a451bf9 0x2ec23280d18bb6 0x28462381cd0042 0x11c406840bb80da) (w 0x37c40e680bb1a62 0x1bf40508c470042 0x1e52068c33b00da 0x8a41fd83f5127a)) (q (w 0x227446c854b0db6 0x2dac238899d1946 0x160449e40e98042 0x1ba41e686db17ee) (w 0x258c2f58cc112d2 0x34425b80e915d2 0x34603680211cde 0x337c4b18ac70db5)))))))) (q (q (q (q (w 0x48e06880210213 0x2ba405dc34f0175 0x37c46fe86fd1a62 0x4f60368123040a) (w 0x16d429688dd1ce1 0x178430186f70d12 0x3a436d85db096e 0xd3c09e8b6b08e2)) (q (w 0x37f41028df1039a 0x28462380210246 0x2daa091c06d0dfa 0x8405d8d311846) (w 0x2ee03686fd0246 0x1b425b80e915d1 0x4f405d8b88827b 0x258a05dc06d1bfa))) (q (q (w 0x48c05d8cdf0afe 0x42205dc02101a2 0x34605d802106c2 0x4262f8846d0bb5) (w 0xcc2091c4e30a65 0x396a09ec6db0ad2 0x5466f88c4b03aa 0x48a0accdf90e19)) (q (w 0x1c0c69c41238a26 0x16a455983a90bc2 0x144c2a583cd07c6 0x152c1e680510246) (w 0x291406c868e8247 0x173c1d48b5908be 0xf8c2d486270bc2 0x6462a583cd127a)))) (q (w 0x48c25b80e901a9 0x37c41ae835319aa 0x42409e833b06b2 0x2ec0688dfd0042) (w 0x3a603680a1188e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1522279351851835399),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,14362787926),(16,242),(17,846849518089030855946956030024),(20,842273747377578119),(23,133603213631566),(27,86445280363774218103635990),(31,115460466229386),(36,9150620989088540336225),(40,1026944423118971025),(41,10588976097641707798553),(43,11437274089914821189654),(44,918828892453724301),(45,1121499123901980838),(46,4543735173391625697801987450568839),(51,133605092581515),(54,12550856882),(56,106115153797167),(58,6383294111765278867592),(67,1117024664084242571),(72,2271889873848535090615370587144226),(80,12282380447),(82,1121499123834839191),(87,927837191354318991),(88,963870386419859607),(89,26599578134321574636158998),(90,14362001441),(93,12282380440),(96,708186330525489717430808944659),(98,12953509966),(99,9187573055372968550579),(100,103375628089503363965288518),(104,16711606450),(106,1008923976758403161),(107,123709554942105),(112,133605830647955),(116,124806852132953),(117,55616380669045303061651592),(118,1026944423521960096),(122,932332544376094855),(123,1026944423119003801),(124,1008889889078911009),(127,133606837543093),(129,136904298954905),(132,16309199026),(137,1008911880251736097),(144,1094492918897762454),(145,4604664117126059309501848215814175),(146,968361341193633816),(153,8782877627634299040958023794376726),(154,1026919683100868776),(156,123709823836313),(158,124806919282866),(167,4462667431979057076604786407776396),(168,1008911882129776671),(172,12483428368),(186,58035339135439730027274273),(187,824246153520562329),(188,47153494035810483368894497),(191,11744919630),(200,2709849553239233754608401965881911668285833248),(203,8154168030943002083464),(205,557138306314228841378277933192),(210,1292599617871151129),(218,614091408205525448630606684354),(242,1026938926836236442),(258,16644579511),(265,5050914272048220563494363479810217),(272,194621209395299),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(289,107214464712872),(295,2089335797133173826439968242941962),(296,10846928735012546469894),(297,10847144907794660253702),(306,1035927981531660455),(314,279794095989347741577211330592),(325,11142315338119512449038),(326,2170465435547780508135207559380998),(331,95669055742090),(332,102266125508746),(336,95118494408840),(339,7158174469095842463878),(340,11142342363015744405542),(341,463043376061025054576750100511),(345,39881180769764110437079925278097326112),(351,122105197422654854925770786),(356,123616834470152191827386402),(358,58035339139943329654644769),(360,72846193157825370428661928),(361,869290946692645017),(365,8892357563211104788625),(371,1121502422638190758),(372,1080969475564880016),(373,1072112596985051201050039861270),(375,35365286459710967164330002),(379,279800745929950888173364314143),(383,837769598330101906),(385,8929061902373466046630),(388,7626485626920758319577906935300162),(389,127006143791251),(392,116560246309013),(393,133605831139509),(397,14832279698),(399,1695790),(406,326708294157513406181957256344753058005006),(416,931005871429744064899861381174),(424,74961665921321318558793817),(427,9150666047630171045977),(434,16712081601),(442,1116998273120780440),(443,11806208971939372072977),(453,968389930576674995),(457,6752269527285920596103),(488,14794739153262386675778),(491,299615645461891771488432029721),(501,15100797085),(502,12027736546106405347334),(503,55012028466727876987764790),(508,113643491678320666228826199),(513,1035941177416278150),(514,1035945575462789254),(515,1035945575865442438),(531,19647110815764054913835025),(536,113263389532298),(550,569517102945257196904988704902),(551,7121235930108675588232),(557,14315123814493300736017),(559,8117513250619136376978),(563,1522279351851835410),(569,5903674260600472551478),(572,1089988771796639890),(573,968374535870177414),(576,113652751966364216383176756),(585,864776900026572833),(601,133605092925618),(613,9187505488733838868674),(622,8412728726838417309849),(630,1031447472856350753),(632,819754099772031030),(639,1013425378637856907),(646,30226576963107594317611036),(648,8412728714191080464529),(654,1094506665947603148),(655,8412728729037172129949),(659,1026942224498704541),(662,1425454),(671,100616656593031),(672,34154552728566677006180377),(674,9003002005453882687644),(689,326709291443578763060133405436107263696928),(694,131956832059439),(698,932356183674699911),(699,7896026202252887867535),(700,869282149592932502),(701,13282160193960348811304),(702,75264598415563367214678169),(709,9187505493132019622091),(711,1117024664621465800),(712,1117024664621465768),(714,74962293209710013011329184),(725,131957301805228),(733,9150449853946866901047),(739,1080963975791517750),(744,113262180835425),(746,124808127209626),(756,1675403390463148084),(758,1121529913046376658),(759,1121529913046163637),(768,594269858843580798572375916678),(772,299616552525263421529146122272),(774,4464634531228745654297),(788,14351864145614343323654),(789,1008893738108371040),(790,14499438098204019736582),(792,1843233),(793,14942159955973048975366),(794,15089733908562725388294),(796,3449143),(797,3481969),(798,3514655),(799,3547439),(800,9150449837458353037343),(802,3449113),(803,3514649),(804,3547417),(806,3383583),(810,3547423),(812,14794739135668052885538),(813,3187015),(814,1026926829188128907),(815,788217906391629963),(816,1843289),(818,2398292928205697630240),(820,3481903),(822,2810191),(823,282270278373146871828672757766),(825,3383607),(826,170978420654112),(829,3547447),(830,711649014735487006),(836,3547457),(837,14942313105852063088706),(841,1080944184179867760),(842,15052993570294320398402),(843,702641815480746012),(846,26297162157928485549760526),(849,3481935),(850,3514703),(852,3187027),(855,3449175),(857,3514711),(859,1040449725516685447),(860,1116972981198831736),(863,113810125013131),(864,3514721),(865,80273610948714),(869,3383655),(870,3449191),(871,3481959),(874,968361891486376071),(877,1884387),(879,68916704736828746720600217),(880,1121520015226888345),(884,16711983320),(885,1859759),(887,1896081971361808440),(888,136355885244595),(889,1008911880251703329),(890,596756014348905416957197648008),(892,111611974221965),(893,1094477526070411414),(894,12483493912),(895,12617969311017995788313),(899,6493974572909001244807),(900,1121528809910419486),(906,8265069192107898028065),(909,810742502202146832),(917,684627416971264024),(918,116009685147786),(933,711654512695713825),(941,34155069282443334821085215),(946,1013412731167154326),(965,544988887400325145),(966,968361341394993287),(968,819735405792378934),(970,120960373604491),(972,864771402066083904),(973,842270998531358858),(978,1008886590141939808),(980,238048629882912),(984,1094500067199631499),(986,23879015370781403396653070),(988,1121502422369714342),(990,972895730905047175),(994,1080977172481187894),(996,6715331001493094449206),(998,1080977172481572918),(999,1080987068085690422),(1000,1080963972637253686),(1001,1116992773347090489),(1009,65289410679054060817121415),(1020,1026944423119028377),(1025,837768498281513018),(1049,927841586380193809),(1067,36573216069562928042557465),(1070,19647073926776208520060942),(1071,36572404367797585294180384),(1072,842269348324434065),(1074,463043376060961994285355622414),(1083,1035926881885814886),(1102,133605160050886),(1104,1080969473349263407),(1107,9150233644884560453681),(1108,157784281120800),(1109,616567892340979451651708567686),(1110,9150621011627119288416),(1111,9150593972441799458873),(1112,67705712670180088998838368),(1113,19647110820264355939172366),(1114,3449209),(1115,299615645461891771489036132384),(1117,1292599621294161976),(1118,8412692696941886718105),(1119,3383599),(1120,3088671),(1121,1697978562063826976),(1122,13872496542763753201752),(1124,4464580488031405129753),(1125,36573843430029008950460454),(1126,126456320942227),(1127,1080950781651984414),(1128,614086269569752754112901161119),(1129,1597594),(1130,100617260548153),(1131,58639802117304089702383750),(1132,14497276099),(1133,11142297321521979711530),(1134,11806425149669892284448),(1136,101167352135703),(1137,58034379909250395837046848),(1138,8412683683694915035271),(1139,1008911880251637793),(1140,8965991420966902775942),(1141,1013406134097330321),(1143,11437526296992653131814),(1144,14508844018487257410519054),(1145,837771247731761298),(1146,121508920557632),(1148,136905506832562),(1149,2398292919958622093326),(1150,123708548309145),(1151,968361891486441614),(1152,968361891486449817),(1154,932341340871843994),(1155,8855446079355061403737),(1157,39881383643388025501506792008601681967),(1158,1085473625417785504),(1160,1026944424931295426),(1161,837753101695328313),(1162,13893214362),(1163,1843360),(1164,255044967790932804961032200217),(1166,107214867251356),(1167,1802435),(1168,36574286156372784414244886),(1169,1445722008624758840),(1170,11843201539279130247199),(1171,554655170208511836224785473558),(1172,1544765462205054998),(1173,195611453197918226425913270294),(1174,1876188),(1175,2810143),(1176,26599578080260235488083990),(1177,3383639),(1178,3088727),(1179,2547999),(1180,1292563332980850710),(1181,12618009843414642122777),(1182,125359158264002),(1183,9150593984536427307062),(1184,68915413320603656676008073),(1185,932347937941610635),(1187,963869287847886934),(1188,14315123807345938333762),(1189,720663362091032723),(1190,842261101920067731),(1191,136905506881720),(1192,16309330098),(1193,3579082729848245190688),(1194,102815008735374),(1195,1008911879848984609),(1196,7084265876919165763648),(1198,842269348257251467),(1199,14430003350),(1200,932341340804694166),(1201,136905506963634),(1202,2398292928205429145614),(1203,118208238706835),(1204,136905507012824),(1205,23879015370789649801011222),(1206,2941271),(1207,1072114108290007758317241499670),(1208,120960373612683),(1209,14094147738),(1210,19647110820264355939139598),(1211,133605092352135),(1213,14508844000472858901004302),(1216,716158662750707862),(1217,968376734893449369),(1218,1035929631336022183),(1220,118761685803158),(1222,9187573055373639614631),(1223,226503757856800),(1224,102266796662930),(1225,15369437304),(1227,837756402579759239),(1228,2398292928205697581070),(1229,1116976274834137143),(1231,120960373448863),(1232,13872496542762075086873),(1233,13208332681418425950255),(1234,932333094467477639),(1235,74961665682618988334882871),(1237,11806461178466844147744),(1238,131955220938849),(1240,1080966725309087856),(1242,7084261359569871495198),(1243,1116999922856960055),(1245,1026936177319018690),(1246,113260436381843),(1247,19647110851799448935407638),(1248,2398328961401299927062),(1251,1117015867454570701),(1252,15839494325),(1255,282280555201983913344918634514),(1257,1013416029702013078),(1258,1843416),(1259,710652543034858720026270564384),(1261,67128042189047446319950871067619409934),(1264,133605092835482),(1266,8412728729038313152706),(1267,118211594215559),(1268,8412710711340798935190),(1269,113813010833543),(1270,864770300876283968),(1273,8412728726839155589314),(1274,968389382498336903),(1275,123709823377565),(1276,9187505493132019597506),(1277,1116998273120706712),(1281,9187577558973267247304),(1283,4564074531561704300151951996756001),(1284,1094477525197996179),(1285,720663361889640587),(1286,1042418959786412277015595376678),(1289,136905573081145),(1290,1094477526070542490),(1294,1013397337668722827),(1295,133605160050838),(1296,123158389465167),(1297,12986944727638752886809),(1298,136905573990569),(1299,118211594494102),(1300,19647110851799450076315670),(1301,6715263390866586460175),(1302,26599578134303431016529942),(1303,614076899472173896322188918918),(1304,74961665925842512922214550),(1305,120960373383315),(1306,14094540954),(1307,806231205188165770),(1310,123709823656081),(1311,990907380568522946),(1312,16926990841650492131688462),(1314,4464634531777360625696),(1315,10551803340134145040406),(1316,123615100291544634567647238),(1317,711654513233231905),(1318,1040449725517127830),(1319,968361341327909006),(1320,1099011914909311159),(1321,87971601817742),(1322,932332544577454225),(1323,26296202859679909463449626),(1324,16926990841650492131721238),(1325,26599578134303431016497166),(1326,6715326495144419672203),(1327,26599578080272879938953242),(1329,5903665248452677296264),(1332,1040449725516931207),(1333,6825840306605026451488),(1335,115462278439071),(1336,8486470661088258187398),(1337,238048629948448),(1338,194068164837408),(1339,87421510336545),(1341,134156526518476),(1342,8486322008206566809616),(1344,1950088878576943126),(1345,120960037904523),(1346,569517707961641409315949715604),(1347,1585386372356341792),(1348,136904298954967),(1350,10551929453568162258970),(1352,289712427268365160154757873716),(1353,13208413754460270772294),(1354,824256049930616982),(1355,61056435924611024069853206),(1356,69521167673662056447795350),(1357,1121530463808970968),(1358,123709823361169),(1359,136905507045596),(1360,102816485294234),(1362,869291496448450713),(1364,11437373169657520209951),(1365,16309387477),(1366,3579082729848245256224),(1367,4464580488581832179744),(1368,806232304901111955),(1369,9003074082841747325122),(1370,123708816728209),(1371,4464634531777360429081),(1374,95669055742095),(1375,37887561959358563428460754992710779024),(1377,1288108110657085466),(1380,9039449580055466278944),(1381,12618009843415447429145),(1382,26599578134303431016529945),(1383,36573216146123571549315086),(1384,188570606698528),(1385,120960708993171),(1386,133605831155925),(1387,134156593627341),(1388,1013428124329910414),(1389,87971601694743),(1390,58034269170230913495998497),(1391,75264487735107721721610434),(1392,14764564507),(1393,9187541523577433555138),(1396,1117010367815549017),(1398,133605831123154),(1399,3579082729848245190685),(1400,64987511270063823201181838),(1401,8412728726839155613899),(1402,1441205211435040793),(1403,14765605011),(1404,133605831139541),(1406,810742502202245148),(1407,7564079388915934544008),(1408,529893349359176874090021732504),(1410,1950141653927059482),(1411,12618036865563303231567),(1412,8486466157489234174016),(1413,8929264569304701395113),(1414,133605495554226),(1416,9187505488733100589209),(1417,990905181410640010),(1420,9187573055923261432008),(1421,932345738918355079),(1422,133605428011155),(1424,505132735110880798464608911496),(1426,1121523865061089449),(1428,65288746528717261354746001),(1430,9187573055373639557289),(1431,133605830877331),(1432,9187573053174482272450),(1433,15906521293),(1434,9187573048775697686722),(1435,106114214731921),(1437,1026931779137937547),(1439,10551929453568162258958),(1440,134156727894231),(1441,133605831123131),(1442,15532703509397612847192),(1445,7637771781922016583734),(1446,73450582312183234219262006),(1447,869295894964723857),(1448,869296444452053046),(1449,222109201236019),(1450,1008893188419747873),(1451,968387732895309959),(1452,1026936177184751770),(1455,873796744135131270),(1456,8966135548799832473746),(1457,8486470663288824971407),(1458,8486470663288824971398),(1459,8412728728488423055563),(1460,131956429406352),(1461,133605831139506),(1462,8966135551548611543186),(1463,108202698242195238399959087),(1465,968376734960574611),(1466,87971601719435),(1467,73450766964290252902662348),(1471,9187573042176278667416),(1473,13557293213),(1474,963870386419859479),(1475,8302012232500166361208),(1477,963870386017198219),(1478,13873054991866326212696),(1479,995411530018766990),(1480,134156727926962),(1481,133606099624114),(1482,7896138811486837784735),(1483,8486511180284925698087),(1484,8966144552701491953818),(1485,702645114417717281),(1486,1049465171377447046),(1487,1035947225669755014),(1488,927843787484307514),(1490,1080987069697228864),(1491,1080943082923106383),(1492,34230825868731988208249214549339930655),(1493,1008919575893254240),(1494,255042247670909137507758366745),(1495,12617969311018801094687),(1496,1008923974476701785),(1497,1008893185533534238),(1498,1080987069696950302),(1501,120959836577951),(1502,1080987069697146934),(1503,7600896314770914394139),(1505,26296202859679909463449614),(1506,133605428469966),(1507,1080977170870575134),(1509,7600923336362504347663),(1511,8412584591307564245127),(1512,101167351849095),(1513,102816283967647),(1514,87971601784979),(1516,64684246680382504472526987),(1517,44131105699797613446176793),(1518,1080977170870026257),(1519,810742502202261534),(1520,711647913545687070),(1521,864790096045736000),(1524,1008919579114733632),(1525,36574286124867380446691360),(1527,8855279415932480438384),(1528,133603750527158),(1529,87421443252359),(1531,16376365229),(1532,6752224489640446550161),(1534,8264857502583775559738),(1535,837748703112208442),(1537,1099011912761753775),(1538,968361891486474387),(1539,8412728725738905682080),(1540,842260551761551505),(1541,1080977173152276544),(1542,113256811995153),(1543,534854175943384603354314457224),(1544,115462546604170),(1545,788217356300238983),(1546,131953878761569),(1548,963870386016215063),(1549,71637267540893617756922050),(1551,13825949774),(1553,1974499),(1555,7600878270131204579382),(1556,1116998272919207993),(1557,55617118610871343442477204),(1559,65289927304997658451706002),(1560,6494042137350181625991),(1561,788223404620783751),(1562,15101263905),(1563,1013431425616298014),(1564,1008893188151312417),(1565,111225640025577860217970735),(1567,123709555220625),(1568,1121528814205739184),(1570,1099010814995218638),(1571,12483543070),(1572,120960373448861),(1574,9150404799260976144438),(1575,1860035030454779926),(1576,716156463526002742),(1577,1117015863091470423),(1578,120960373604556),(1580,1008885488482263073),(1582,1117015867252736089),(1583,1008911880251326497),(1584,70428415467721786926940354),(1587,864778000343957537),(1588,8412728719690920362137),(1590,1121522216330772632),(1593,7121262966551994310710),(1594,15100805277),(1596,7600878300365559554063),(1597,824246703410618515),(1598,123709823377553),(1599,1008925627905581208),(1601,68009161628214154310049856),(1602,7084252339176946802713),(1603,1116971880479072335),(1606,1117019159009247337),(1607,1116991675178483832),(1608,990910678162997312),(1609,10551974491763392094230),(1610,132506990280809),(1611,68917073748281861346967709),(1612,1090003065044598898),(1613,124806650757288),(1615,1026919682631073959),(1616,9150548930945954291766),(1617,133605160050823),(1618,123615100178952994481725446),(1619,120959836577949),(1620,1400667318371532822),(1627,10335526995),(1629,8486430102296889712670),(1630,1013416030842986649),(1631,75264635322574957832405161),(1635,810742502202212376),(1636,1099011912291958931),(1637,98967590600810),(1638,1026919682631098536),(1640,8486430115490425069607),(1641,123709487841433),(1642,102266662387880),(1644,837768498281513075),(1647,136905507012792),(1648,1008905284121591904),(1649,702645114417979425),(1651,1008911879848673313),(1652,8855301930078433828897),(1653,9150620988537844391975),(1654,1094500068206264470),(1655,133606300901577),(1656,12322780866295170981919),(1657,100949106358957323512569887),(1658,11437373169657520111647),(1659,10588822941716789379103),(1660,720663361889624199),(1661,1441214007527989280),(1662,1855545173246074912),(1663,1441187618577702937),(1665,7932973748439779303562),(1666,292764214429433881),(1668,279794095952431733781381193750),(1669,65289927304997659861041304),(1670,124806113878154),(1671,1013416029702013070),(1674,123617129618052973334986786),(1675,932347937874485393),(1676,878307482668359705),(1678,133605428256915),(1679,788217906391629969),(1680,87421711687819),(1681,1121530463808970936),(1682,1121530462734844057),(1683,15101075613),(1685,792729753094307879),(1687,9150512907648506642489),(1688,14362820694),(1690,23878683279857277890461727),(1691,15100780697),(1694,136904835883177),(1695,2398324455051685470230),(1696,75264598415572713063514265),(1698,13872964974300141256760),(1699,9187505493130475733149),(1700,1801504180029521972),(1701,122406174417886809864421391),(1702,950361788171845811),(1704,73753441132027985081565363),(1706,14508844018487257410486286),(1708,75264487744095128357609640),(1709,133605830877365),(1710,7969822186296535220247),(1712,12987606835949485096992),(1714,16616688747293212372292601788047179791),(1716,8929061902373466005673),(1718,1117015860944183375),(1719,123709823328401),(1720,15100797073),(1722,11142189240628413808657),(1723,1441218405574565920),(1724,9150404801458388541468),(1725,36572404372303933834838048),(1726,215425445518922518159746662431),(1727,96718529974000387191210001),(1728,102816284008587),(1731,8412683683695116361863),(1732,14508844000472858901004305),(1733,188030850195478),(1735,292759816382890001),(1738,7416383835288028430476),(1740,108202661326189092844003375),(1741,16926990787607296603275286),(1742,26296534905579584641818650),(1743,960671696029278924051612762146),(1744,12987052816778924843040),(1746,871584749912597875665628561425),(1747,3210026233041166532633),(1748,75264635291046463315312792),(1749,711652309847171095),(1750,10551893420373096783894),(1753,34155733486843122430631968),(1754,123157853044832),(1755,1950094375933706257),(1756,289712426013869455805281026054),(1757,15369650290),(1758,26599578134316075467399182),(1763,1441214007528063023),(1765,16376553667),(1766,2914878323463230324753),(1767,9150404794861318774800),(1768,96723215973965195295186976),(1769,8153897778126350909472),(1772,7158165463545855164550),(1775,11275575354),(1780,96723215973969593341706272),(1781,113262181089377),(1782,12483739702),(1783,36573585126071831024295968),(1784,12886425664),(1786,15033909344),(1787,824246703410520199),(1789,10469466140),(1790,16644522104),(1791,206716307021912),(1794,240186664156269352916145717279),(1798,73449401720558119835222150),(1799,13087752374),(1800,55617266144289887205113992),(1801,48060594291948071934803992),(1802,102264380407942),(1803,1597626),(1804,1932165742687092768),(1805,2914887322415409610766),(1806,86441110935733452277014553),(1808,1080966171660509242),(1809,7158178969948368552070),(1811,8154420235271450837128),(1812,9150512902143969075257),(1813,74960116241692341310070841),(1814,1080949678986092572),(1815,36573585126071831024304160),(1816,1094492917622554763),(1817,1080977172749623354),(1819,1121530463137374361),(1820,106113543676046),(1821,1080962878159519856),(1822,927826195768303754),(1823,7600716159789227188321),(1825,113813011087375),(1826,1396214294466838550),(1827,8855473083357954695207),(1828,6309079233575879180302),(1829,6862891410292029530143),(1831,106115355844761),(1832,100616052662419),(1835,8855148809893817745441),(1836,16309305525),(1839,15033966688),(1841,8855301930079440609313),(1843,711652310518341665),(1844,711654513232846881),(1845,113257281831009),(1846,8855473044873370263623),(1848,16107651184),(1849,9150512885652569923662),(1851,133055940870240),(1852,279798327561762279809043578897),(1854,6789212565475876470904),(1855,927844337710162058),(1856,9187573048773214306472),(1857,9187573048775898833064),(1858,616567590146598210915469172888),(1859,8264843959342521901081),(1861,1859791),(1862,1581224),(1863,15436562534),(1865,9150593986187239162008),(1868,7158160953350030549130),(1871,1116998823010697336),(1872,963853891262038105),(1873,12483559520),(1874,7933050325029493072014),(1876,1876193),(1877,7158178974346951868550),(1878,8486466127797655748697),(1879,133605428486346),(1880,8929093428670369226921),(1881,255039526444008785631066185753),(1886,8264961087019841667105),(1890,9187573055922724569288),(1893,12618036865013211848726),(1894,4665484102188652763256395961466894),(1895,10551893412126692392977),(1907,58034306050206611356115008),(1909,7748420728314311917706),(1910,9187573048775563296952),(1911,708166386717913395039578611738),(1912,4624934146725851007201300017569806),(1913,7084369463005371957271),(1916,7084387492802749276315),(1917,86441406191734919298015257),(1918,586850077104910489725822033942),(1919,1892398),(1920,14497112150),(1921,616567892931419408538531381442),(1922,1085497817089851598),(1924,11806925119050203201568),(1925,8265006121922442952737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a42f08dd314f5 0x6441ec86db0b5a 0x311c09181511bea 0x37c41ae835319aa) (w 0x4f419d80bb06b2 0x2840688dfd0212 0x31520c9c02100da 0x29ec2e7819f8b66)) (q (w 0xf640c98beb0a0e 0x48c6fa81510322 0x37f419d83591be2 0x3a40508c4701a2) (w 0xd741a98cd50b5a 0x42436d813d0176 0x1112074c02100da 0x195435181ad15c2))) (q (q (w 0x48e24e86b50d62 0x114c09ec5ad1ce1 0x64e46a86028323 0x1fe429981530665) (w 0x29ac47042238a26 0x88c06a8df10bc2 0x15442ef83cb01e6 0x2dac6fe80bb0bb2)) (q (w 0x344102802101d2 0x1bb40c9425b80da 0x88c06a849f1266 0x15442f08dfd0176) (w 0x177c23283cb0bb2 0x840748b6b1a62 0x64e12d80d100da 0x37f46fa85b30091)))) (q (q (q (w 0x1fe40a385328447 0x88e08e82230a26 0x144c2998147122d 0x37d40c8804884b7) (w 0x37f41118c1f04b6 0x34405d8193023a 0xf2c2ec855100da 0x2ee01080e90bbe)) (q (w 0x70448b820502a1 0x28462380d10176 0x424010406d80da 0x2ee5ba8e148143) (w 0x37ec3a940d197e6 0x3465ea80d081d3 0x77c0ac81db0dfa 0x4260e081c9188e))) (q (q (w 0x1dc0378a550861 0x25c049860080ef 0x2fc05b82d505c2 0xe9c66a804500ee) (w 0x311c0b98b830752 0x14ac0e083a502a2 0x146c48f8021163a 0x37c203bc10901d2)) (q (w 0x5640f480bf874a 0x1de08480e900ee 0x1dc37e81e7017d 0x704751810901d2) (w 0x24c04e829680ef 0x7740dd83890e32 0xe640898817030e 0xe6c3ae81c10722))))) (q (q (q (q (w 0x26f204ec1c1122e 0xb455e8225120a 0x234c0dc81bb00c6 0xe6408981870712) (w 0x14ac1cd81c10722 0x1c3a03bc077013a 0x1d2c3aa8771038a 0x2fe5ba86c2813b)) (q (w 0x2e1a084cbd517e6 0x17ac2eb41518992 0x64e1ef851c8323 0x29c20b6c16d17f1) (w 0x7ac4a54223800e 0x99e4b8879484c7 0x39fa134c3d91b0d 0x7cc430426d801a))) (q (q (w 0x9e60e6885c84e7 0x79213ec1d1084d 0x236463041e587c2 0xa0e0e08a068503) (w 0x3bf2048c5470121 0x17ec0244291887a 0x9a61ee82688093 0x356214ac1d11cf1)) (q (w 0x134c651429786aa 0xade1ff86da8537 0x11c45b582c5896a 0x2a340d5801b01e6) (w 0xb6603b806d0042 0x15542bd845307d9 0x196c23380cf0652 0xf444a486d70d56)))) (q (q (q (w 0x14bc285847d0d16 0xd8c00440cf881a 0x746dc42e186d2 0x13c67a8aa90c06) (w 0xbc61f983e2803b 0x82180c1171825 0xf642c7431d9806 0x16dc1588431050a)) (q (w 0x33342da85b11776 0xa4c1cc85510c46 0xe540368375063a 0xcc00583910712) (w 0x258a013c1bf004e 0xe6401080271a1a 0x126409b83890526 0x1402013c1bf00da))) (q (q (w 0x9c06e85db0c46 0x892013c021037e 0x29c4698c1108ee 0xa4c01080270156) (w 0x30c17740278712 0x4fc1928307090a 0x130408083491342 0x1bb435a867b0c92)) (q (w 0x61c01340ab9266 0xe241cc8b00804f 0x12640368027030e 0x33ac2d68da4804f) (w 0x212a158c4bd0e4a 0x1c644368dcd0b66 0xc9c24f824d0562 0x1a1c33989330d82)))))) (q (q (q (q (q (w 0x2a5a177c3b10cfe 0x209447a831d897a 0xb0415886648657 0xbbc4d38dcf152e) (w 0xac66e886870d82 0x24cc158893f093d 0x253c1958dd10cfe 0x51c0a284650a0e)) (q (w 0x140c07981f703e6 0x1ac0df81bb14de 0x84296879b157a 0x9c24c807700da) (w 0xe2414383910732 0x11dc775406b830e 0xa4c18082250222 0x61c469838900d6))) (q (q (w 0x2602013c0270042 0x37ac6fa406b82e6 0x6dc29b80a9012e 0xeac0b9851b03d6) (w 0x7ae11b8117075a 0xa1e05382570571 0x180c6fa85e11ac1 0x22d436081f7096e)) (q (w 0x1a0c343815502b6 0xea415183b101e2 0x1dc0f5837319aa 0x28408b8007075a) (w 0x9c6f68dfd068a 0x118c73841eb80da 0x2acc56b8df50563 0x22d449e86030bc2)))) (q (q (q (w 0x35c06a42ef8d06 0x16c4738432f896e 0x35fc1da852d0596 0x8fc1f185a905de) (w 0xec020815919aa 0x28403b81eb0086 0x1b46f683450016 0x12640138dfd065e)) (q (w 0xb2e0fb891683d7 0x3a3c177c5b3183d 0x14b2199c8b708a6 0xb2c6fa83331806) (w 0x24f41f18ad71ce2 0x37b41a2800b00ee 0x842f9824100da 0xfa42d68e8e8667))) (q (q (w 0x12641978ad1093a 0x8f42d585af183e 0x2ab46fa435987b2 0x17cc31385070a26) (w 0x1a2c5a9435d8042 0xccc1ac835c86cf 0x7ac2f985db08ca 0x37f40508345065e)) (q (w 0x37b424c80770042 0x307a050c02700da 0x2a6a0f5c4531d16 0xcbe2f58b1909ce) (w 0x1b6c19781eb1ce1 0x25442f585db12c6 0x139406b432f8042 0xccc1978df48667))))) (q (q (q (q (w 0x4f2050c0270142 0x313a09ec6db03d6 0xec4299867f096e 0x4f40f5cdf50a26) (w 0x258c2f585db08ca 0xd0c08080770042 0x9c6f680a10dfa 0x2b242ed413d80da)) (q (w 0x2b4424f8465065f 0x404199c0770042 0x1b46f686fd0686 0x9c09e8ae91bfa) (w 0x2002050c4990142 0x2ca09ec8790c3a 0x1fda1acc4bd068a 0xdd641c835d8c3a))) (q (q (w 0x102c21a84831521 0x1b0424e86030a5e 0x1a0c3438933116a 0x17141d884bd0cfe) (w 0xe161ba813d0042 0x15bc31a804d0451 0x15c421a8e8f0d2a 0x9142aa83e50816)) (q (w 0xc8c24e86050a5e 0x19cc49988b50d82 0x1a0c34385e7060e 0x8ac1d88a450cfe) (w 0xd64083810f070a 0x4f4010846508ee 0xcbc25e834506ea 0x28403b8021097a)))) (q (q (q (w 0x9c6f68dfd068a 0x604153404d80da 0x176c28082670be6 0x41e289891f0042) (w 0x1bf457481010165 0x37d408384650596 0x1dc6fe8345009a 0x9c0368ded0932)) (q (w 0x2b44565404d8142 0x2c4419d8df50dfa 0x16044b48cdf09c2 0x8a40c287b107b2) (w 0x176c36d846508ee 0x258c2f58bf112a2 0x1dc01080a1009a 0x136013806d1bda))) (q (q (w 0x3a0c36d8bf7197d 0x24b401089630bd6 0x120c20883668143 0xd243068605064a) (w 0x141c21a80a11bfa 0x19ec35d86ed0a5e 0x1dc56586b51266 0x1346f88375027a)) (q (w 0x1b40138ded0202 0x30c4e74107897e 0x4fc192893b081e 0x192433d89330282) (w 0x10d423e86f70dda 0xd242f08beb0c06 0x842e28dfd0bb6 0x4041ba813d00ee))))))) (q (q (q (q (q (q (w 0x119425f806d1bda 0x41c23288f90187 0x3502083c0270042 0xdb40508bf112a2) (w 0xac2087c06d0042 0x393c1dd8e8d05be 0x1bf40fa80d102b2 0x9c0268df1020e)) (q (w 0x37d40fe891681a3 0x9c0268df101a2 0xb7416f8c14804f 0x2322026c3bb1d1a) (w 0x2aa2068c24d0ae6 0x1ad4055837d0cf6 0x17140618baf159a 0x1b46f680770042))) (q (q (w 0x41e2fd8027188e 0x41c37e83691d19 0x8ae19d89171bea 0x8aa153c36b1d19) (w 0x37d41538dfd097a 0x43c6d4422b922e 0x43e01085eb0142 0x132083c349020d)) (q (w 0xe4448b8df50456 0x8ae25e8bea809b 0x94a153c3b90099 0x17fc0ac85550102) (w 0x178410586630652 0x176c37e86330cde 0x30c00f833f068e 0x58c00e879308ca)))) (q (q (q (w 0x291c5d784a102ca 0x24cc45a8a8d167e 0x1aec35e86550cf6 0x37f425e852f0d8a) (w 0x37d407482a7021e 0x171428385130a36 0x13424c80770042 0x9c623810d06ea)) (q (w 0x30e03683911bda 0x43e54681610a01 0x180c1378001019d 0x14bc284845b0d52) (w 0x1aec2ff8baf0942 0x193445a86390d5e 0x564074810f0c9e 0x842e2820b0402))) (q (q (w 0x12f40868375027a 0x1b40838dec8003 0x30c0508dfd097a 0x18a422d41078722) (w 0x2cfc297807f0a12 0x24cc3c986550d76 0x59c0b281630d6a 0x1fe0868a2d093e)) (q (w 0x11942ed85e10001 0x8040ac80e900fe 0x12f408386fd0416 0x37b402680770042) (w 0x311c1ba813d00da 0x30c0508dfd004e 0x178402940018722 0x1dc01085db021e))))) (q (q (q (q (w 0x1bf41a48027188e 0x1340008df5041e 0x37b406180a11bfa 0x2aa029c06d0722) (w 0x1194516849f02ce 0x1bf457480e900a6 0x46fa820f0412 0x43406180a11bfa)) (q (w 0x1341c88ded188e 0x1dc01085c500da 0x7aa000c0270932 0x43403b846506b2) (w 0x37b41a28027188e 0x1360008df100da 0x126425b89d501a9 0x1342ed85e1148a))) (q (q (w 0x37c403b8021068a 0x1360368ded0002 0x37d473889150ba1 0x1bf46928d230afa) (w 0x1a241d88cff0676 0x28b424f81610d6a 0x14e01085eb021a 0x2cc418a82a319a9)) (q (w 0x253c4b48a250b02 0x1b6c2328053096e 0x17ac5f889510bb6 0x37c40268dfd12c6) (w 0x1b40108ded188e 0x136000802700ee 0x14e1cc83951935 0x844b185eb144a)))) (q (q (q (w 0x308c53d407f809a 0x110c48a88588143 0x24cc54684a302c2 0xecc47d867f0c9a) (w 0x1bac29640c3821a 0x226406182c3020f 0x119431280a115ae 0x16cc42c40a18fe6)) (q (w 0x16b41ab40c388a6 0x189c28988750186 0x842ec86db0142 0x4412849900ee) (w 0x12dc03f80270f12 0xb1c6cf40a180da 0x18a41d983b104d6 0x1a2432a8a8d02c6))) (q (q (w 0x128c34e86b50112 0x16d444c888f07d2 0x1edc42284650b62 0xe6c3b3810d110a) (w 0x11dc6c086b90032 0x2242db88588113 0x56c27d85748113 0x30e002803b0f36)) (q (w 0x1ae4226842f0895 0x381419d80c30276 0x1d24392805110ea 0x21942a0807d0102) (w 0x33ac2d788990586 0x221c1e584990b66 0x441280890a5a 0x9c3c4806d0fe6)))))) (q (q (q (q (q (w 0x1341cd80f100ee 0x12dc03f846d08ee 0x28601080a10be6 0x223c2d688651131) (w 0x1194047869d07d2 0x30e29687f3104a 0x22406180a110b1 0x1fc3c487f3104a)) (q (w 0x1dc0368021096e 0x2860268001004e 0xcf40448d650a59 0x1d9c0b183b30762) (w 0x1a2432a8b3f0736 0x4345d78a2d0d6a 0x209442287b7110a 0x1b401087890fe6))) (q (q (w 0x134000802700ee 0x2eba044c0a108ca 0xaac3f040c395a2 0x36f2087c0c30fde) (w 0x43e08787db1796 0x114c6d584e50ef5 0x237433f8933093e 0x1db43b887770f0a)) (q (w 0x14b466f833b021e 0x1bac611855f0b66 0x2e14059416592c6 0x1fc0b286da83d7) (w 0x1194050808912c6 0x9c03b806d0042 0xa1203fc04d0002 0xaec19d855f0082)))) (q (q (q (w 0xecc1d8825d0e92 0x193433f80531a0a 0x34740b08229151a 0x13403b850104ce) (w 0x1b43f980270f12 0x177c36d8001104a 0x23e44438847127a 0x35b2044c02100fe)) (q (w 0x23e444c8c550a26 0x2241ec802100fe 0x177c36d85ad0882 0x177a044c02100fe) (w 0x216401080a19d16 0x8403f88f90112 0x104057803880ff 0x14cc2778d6f04b6))) (q (q (w 0x326c114825d0ace 0x16d40c5818907b2 0xf342808a3f0732 0x2eac1ab40898db6) (w 0x4cc37b8603135a 0xa140ab833b01e6 0x2be22085fb0082 0x30a44b786f70c05)) (q (w 0x22840578b8518a6 0x17ec24c821705d2 0x291401b40af8a5a 0x2e146298c2913ae) (w 0x249a01bc5fb0932 0x1dc43ed8821021a 0xaac3bd4133948a 0x126425e8357102e))))) (q (q (q (q (w 0x1a2c4ed41658bf6 0x2f1c3f788210f5e 0x114c6ff847d0886 0x362c250849f0a5e) (w 0x114435a86c50dee 0x56c15d80f312de 0x4cc19d88af050a 0x2bc01e803702ca)) (q (w 0x3c4114816100a6 0x28d462482670a5a 0x308c2b4855f0616 0x403b806d0dd6) (w 0x22427486db0bc2 0x9c02684410be6 0x15442f883e30866 0x1fc2fd84990bb6))) (q (q (w 0xde01085df079a 0x315201ec9b50ed9 0x2c34220803707b2 0x35f43f240378042) (w 0x16b43f740898456 0x1f94099c453015f 0x244372848082b7 0xaf416188b50cb2)) (q (w 0x193c10f8307048e 0x2cfc5e1892b12ea 0x2242a4815b021a 0x22604785530812) (w 0x2463ed810d0655 0x144c28385fb0112 0x1dc4717877a8113 0x144c283808902b7)))) (q (q (q (w 0x3b2a044c5c51dfe 0x1f944368165821a 0x1a1c49986c11b42 0xec404841898cfe) (w 0x141c2fd815b0312 0x1dc03680210112 0x119403f8001004e 0xdc27a851309ee)) (q (w 0x12c2b482848113 0x188c27885d90b0a 0xecc15d83950732 0x1f6c24e83e90fd6) (w 0x1aec08686891266 0x12f46d08a970d8a 0xcec61488af007a 0x1dc03680210112))) (q (q (w 0x17ec0268001004e 0x13dc283846500fe 0x22601b84f50a26 0x206c71583510185) (w 0x8ec11f877f0fd2 0x144c04483e30482 0x126403b806d0a32 0x1fc2fd8001004e)) (q (w 0xdc23684650796 0x12f464840898042 0x7459f4091896e 0x24cc32a867b0dda) (w 0x24424f8a2d0d6a 0xdec01085c5101e 0xfa4129401d821a 0x8b467a84a30cc6)))))))) (q (q (q (q (q (q (q (w 0x19bc33989330c66 0x270433f821f0196 0x2a34027808d0762 0x4341bd8dad167e) (w 0x35bc388408d9152 0x1cd4417869d0106 0x130425e808d077e 0x1dc2e2801d0186)) (q (w 0x119403f804d0002 0x760448021006e 0x126425b8533127d 0x234568849c811b) (w 0x43c29640cb8bf6 0x43e22085ad0b6a 0x16b438582950fdd 0x24fc626849b00a2))) (q (q (w 0x1fa42fd8499021e 0x32c1f487eb0fb6 0x1dc036801d0fb6 0x1fc0268001004e) (w 0x22401b84650796 0x1dec0288be0803b 0x16b43bf878508a6 0x263c499849d1976)) (q (w 0xf2c22080b31b56 0x1dea059c77108ca 0x2cc25b84bd0a66 0x1dc036801d0eda) (w 0xdc03f8001004e 0xd14046401d8112 0x115c057408d8bf6 0x20c09183e90fd6)))) (q (q (q (w 0xd142fd8dcf011a 0x2be2d8852c811b 0x1fac1f48123011e 0x1f943e884650b5a) (w 0x9c01e808d00a2 0x1fa403b84650112 0xf2c00085fb1852 0x1fc00e8345006e)) (q (w 0x234028893f00da 0x126403b83450fd2 0x22401b84650796 0x7401e85fb1852) (w 0x1b4013800100fe 0x14b42d88820811b 0x1ad432a8dad08a6 0x14440b84bd175e))) (q (q (w 0x22ba059c10d1036 0x2ebc25b84bd0a66 0x1c3c767864f0d5e 0x2343ed810d0166) (w 0x22400e8c29007a 0x1b401b83cb08ca 0x17ec000802700ee 0x245426e401d80fe)) (q (w 0x28b405581610e66 0x434408881b175e 0x2afc48b4037896e 0xdc23284fd0852) (w 0x1714289839b0a66 0xdec01380770042 0x1b43ed807f009a 0x7440988111036))))) (q (q (q (q (w 0xd1c06740378002 0x18e435d86030bfe 0x64327864d116a 0x5843cc8a8d14be) (w 0x140413385e10eaa 0x171423285db1892 0x43440c880f00ee 0x1fc25e806d0fb6)) (q (w 0x84000804d1a3a 0x118c2d788208113 0x205c387801d1026 0x28201bc001006e) (w 0x1aec4998baf08ca 0x141c47a8da1097a 0x1f6c03f80770042 0x400e881300da))) (q (q (w 0x30a425b88ba811b 0x5840288533151a 0x176c28088170bc2 0x1dc01084650112) (w 0x1b43ed807f0bf6 0xdc00088111036 0x16dc3cd4037811a 0x584281842f0113)) (q (w 0x1f6c0868077145a 0x204c026808d00da 0x24401b8001003a 0xde03f8001011a) (w 0x140c21780890099 0x2240b08d9c8113 0x1b4299893f115e 0x17ec000849900ee)))) (q (q (q (w 0x1fc25e84b7006e 0x224299884a8113 0x7403f84b7097a 0x434199807e8113) (w 0x17ec03687e11c52 0x22401b801d00fe 0x180c4608a8c811b 0x176c28085e102c2)) (q (w 0x1dc01080c308ca 0x246044803700fe 0x1bda050cb8d0bb1 0x1a5418482c90f52) (w 0x368421a850908ba 0x1af445a80a08167 0x1b6c3f585730166 0xd2c03b80210b8a))) (q (q (w 0x17ec026839b1af2 0x1fbc3f3878f0fba 0x16cc03f834500da 0x2ce01b808d0112) (w 0x30e01085b31721 0x22403b80b31489 0x1fc01b80c30bc2 0x2ce04685af011a)) (q (w 0xdc03f83450121 0x58426e8eee8123 0x247c27e85010852 0x112c0b08ac28197) (w 0x306426e8429122a 0x119424e849f07ca 0x126456888a90196 0x188421f40cb923e)))))) (q (q (q (q (q (w 0x2a0c1cc80790186 0x30a402884dd0852 0x1f94299839b0196 0x247c059892d0122) (w 0x1dc0368089011a 0x17ec0268001004e 0x1fba026c03700fe 0x16bc36d87eb0142)) (q (w 0x22d403680210b66 0x24fc3f28da10d7a 0x126403b806d0fc2 0x141c00e807f0bf6) (w 0x2e4a03cc04d0a26 0x22602680210b66 0xd140448e2f1095 0x134283851300f2))) (q (q (w 0x7403f8077006e 0xc1c2aa8d7a806f 0x119406485e90046 0x176c32d86a90dce) (w 0x10442f089490d16 0x181430184350906 0x1ad436286f71b42 0x7403b80210b8a)) (q (w 0x1df43b987710eda 0x9c0008037007a 0x29cc03f84bd00da 0x1fc01b803d0ee2) (w 0x1dc03680270002 0x14b445b87848047 0x16cc3c085b70b5e 0x1dec2898533096e)))) (q (q (q (w 0x1dc401e87770046 0x1dc036801d006e 0x603f8001004e 0x180c2f084710bb5) (w 0x8e03b83b0803b 0x8c34188b50039 0x8403680010036 0x10b406c8228803b)) (q (w 0xfd45bb8b591376 0x227446c84af0db6 0x12cc2388b6b1946 0x1b4000801b12a2) (w 0x7425b80238042 0x2b4c35b8228803b 0x135c45e893d1506 0x11c45b580230db6))) (q (q (w 0x30a41a28ded0fbe 0x1b4000801b12a2 0x741d685fb0042 0x193c61486ee803b) (w 0x1e6425a82d9023e 0x99c56985670ee2 0x2dac36d8623133e 0x176c2f08023096e)) (q (w 0x84000801b08e2 0x1b42fd83910fb6 0x4ac1144027803a 0x99c28080d9031a) (w 0x159c25a83a50c46 0x176c36d80271be2 0x6c00e847116d6 0x76010806d0002))))) (q (q (q (q (w 0x1e2442c82ab1131 0x267c2d985ad0a5a 0xe4441286230b6a 0x23e42ed86db1bfa) (w 0x6c03b847116d6 0x9e010806d0002 0xe44784401d803a 0x2fac37b8df50d12)) (q (w 0x12dc01380770c06 0x58428085130a0e 0x176c2f08023003a 0x1b4000801b08e2) (w 0xd2437e40378042 0xdc61483911bda 0x28d446988f9117a 0x5842388023004e))) (q (q (w 0x400d8951003a 0x140a00ec02100da 0x8e28981b51836 0x8e4102835b0425) (w 0x160c66f8b0a804f 0xcc201bc20506b6 0x17ec4c98e7d193e 0x9a026c20506b6)) (q (w 0xe8c0264027806e 0xa6415c85b880db 0x17ac455800517a2 0x1ee419b830301b6) (w 0x7f41ad80c50882 0xe8c1cf804d006e 0x3bb42754077840a 0x2b5419b81470836)))) (q (q (q (w 0x95436d894f19be 0xe8c02680371d62 0x8141ad85fb1326 0x31422085b880f3) (w 0xb9c1d1804d006e 0x17ac6e5407f840a 0x186c64c407980f2 0x7f410886e10566)) (q (w 0x13440e082450a5a 0x95413b8b25131a 0x1dc1cf83a3009a 0x8141ad83910776) (w 0x1b203bc0c50882 0xe441028027052e 0xdc026407780ee 0x1dc1cf83910746))) (q (q (w 0x1c44c68e7680ef 0xdc03b852d00fe 0xe441cf83a3009a 0x35a201bc20506b6) (w 0xe8c026803700f2 0xd6c1dd839f0722 0x1b201bc077040a 0xe4401b8027073e)) (q (w 0x1cf2013c20506ca 0x203201bce691d0e 0xba2026c731069e 0x24e46d6406d816e) (w 0x11d417e85de80e3 0x1e61388a9480ef 0x258c54f82a30269 0xf601e878880ff))))))) (q (q (q (q (q (q (w 0x2262044c5bb0fb1 0x2363f78821068a 0x2a7a048cd2f08a6 0x9e439e40a18546) (w 0x30e08a80ea8167 0xf5a059c0b30fc9 0x215439c88591ce6 0x23c42a40c590a2)) (q (w 0xb5c16840c98f0a 0x33e1a289c08197 0x3ae47783450ce9 0x2cea087c1ed1bed) (w 0x6043cc4123885e 0x32a41944189830a 0x6d67368854831b 0x7f63f5810d0f01))) (q (q (w 0x81649e854b1681 0x31b44c9836d0755 0x24f41028241047e 0x372c2fd85130a36) (w 0x14ba102c0210bd6 0x4043a0421199d2 0x84e583849f0fd6 0xdac10fc51b0755)) (q (w 0x8b618a80211d02 0x1a1c360852f1be9 0x37c211cc4e1096e 0x8e619d82390762) (w 0x94e0e082a11e15 0x8b41d483a30472 0x141c27384e1083a 0x37d2116c20507ba)))) (q (q (q (w 0xec434386c11446 0x141c12986fd1be2 0xe8c1d4841f0676 0xc542f58a251d02) (w 0x33bc698851307ba 0x841168969040a 0x7436d8d508473 0x77438c42538042)) (q (w 0x976249875d102e 0x160411c836104a5 0xc542f5822d12d2 0x253a116c021040a) (w 0x8141168cdf0836 0xc3c00e42058042 0x6641c98dd8845b 0x307c1d58123032a))) (q (q (w 0x2bdc17f8453004e 0x37d421c8e710a06 0x1394588836f1d8a 0x289454f84e709be) (w 0x28400e830f026a 0x17ac6e58205125a 0x3be448b41238042 0x10e474280270a06)) (q (w 0x160c56f86db04a6 0x2a7c66f841b0b12 0xc3c09a8a25166a 0x81449680a1003a) (w 0x48c01085eb1b96 0x23cc58e83aa8247 0x4d4091836b06be 0x84050801d061e))))) (q (q (q (q (w 0x7f2091c205125a 0x127c24e8baf184e 0x34c20cac49d1976 0x7f625b84bd1946) (w 0xd02102cab5180d 0x26ac44a42399942 0x55a129c81f0fda 0x90a137c15d062e)) (q (w 0x16405e4243966e 0x9de2c0891080b3 0x72142c5eb1449 0x71c408429585da) (w 0xa1474042978eae 0x1b614f806c8533 0xa7e01082f50039 0xa1437483151d01))) (q (q (w 0x133425742a1929e 0x78439942a388d6 0x1d72153c7270e7a 0x47c3cc42ab83b2) (w 0x147c4fb42b1822a 0xb2656b8b128567 0x36a2150c0a10541 0x17ac2be894f13f2)) (q (w 0x25c08b81b68597 0x5cc67c8a5285a3 0x70458d86f285af 0x81c63a42d9804e) (w 0xbe017802085bf 0x27ac19b42e78882 0xbd6225803505d3 0x9c0e08b1b11cd)))) (q (q (q (w 0xbd401682e88607 0x1b411d82e485d3 0xbd610680bd00a2 0xe44e3849105e1) (w 0x8ec13883931652 0x47405e806d05ca 0x2c04d803b05ea 0xb9c091406d804e)) (q (w 0x239457f8b5685cb 0x13b401d809b07fa 0xbc60e080271bee 0x13a217ac3531c21) (w 0x2ca401c80ef07e6 0x1d400482590726 0x2c6c08984ed05ea 0xc0c04d803b05e2))) (q (q (w 0x47417280270382 0x35445b8e8e80eb 0x3352077ce711bfa 0x2bb212cc23b047e) (w 0xbc65cc83e309f6 0xb9425b87bd15d1 0xbd6010801d05f2 0x22dc0e0891705b1)) (q (w 0x37c437e834f05ea 0x39c41728dfd004e 0x16bc010801d05f2 0x3a3c29f831f05b3) (w 0xbe41798cd50b66 0x3a3a17ac021003a 0x16dc29682d90b66 0xb66010801d05f2)))))) (q (q (q (q (q (w 0x1082181c4631be9 0x3ba183c3f30086 0xc1c49e853300ea 0x9c6f8800b0f7a) (w 0xbe42db852d047e 0x164416c8021003a 0x16bc17a82370b66 0x1fe403a40ef85ca)) (q (w 0x12dc0a988b700eb 0xcec077833b0016 0x16dc29682f5047e 0x3a3c16c80271be2) (w 0x39c41728dfd0b66 0x16bc010801d05f2 0x2c0e0807481df 0xba421482f080eb))) (q (q (w 0x164436d800b060e 0x16bc17285b3046e 0xbd411f82d901de 0x13d45fb42f18042) (w 0x230c28043078bae 0xc1c2f086f107f2 0x1b40f981ff132e 0x37d4698846302b2)) (q (w 0xba421484dd117a 0x37f474785b70016 0x3bc2d78e7105ca 0xbd411f82d900ea) (w 0xbc425b801d05f2 0x1b62d986db0042 0x7203acbb1156d 0x1b41738e1505f6)))) (q (q (q (w 0x1bc42a240ef8042 0x140c0bd801d05e6 0xb9c091802709fa 0x16cc02442d9885e) (w 0x1b46fe85131bea 0x8416c82e70246 0x71c3af406d81de 0xb662698c3481df)) (q (w 0x3be40d80ef0efd 0x2eba172cb750d2d 0x279429b42e7896e 0x188c5a042e98a72) (w 0x6da178c4710a02 0x15e20b7c16f0126 0x7b40b742f58236 0x7b60fd8d1e82df))) (q (q (w 0x1f9439e88c910e9 0x816103820485f7 0x53a103c27b0775 0x12f4250414f83fe) (w 0xd24193427b87d2 0xc2626086fe860f 0x97e12f82610091 0x140a107c20f18d1)) (q (w 0x11c45ac42618a26 0xe0c26784d10046 0x1cdc00e86fd0047 0x82185c9d50e7e) (w 0x9dc4b4406780ce 0x149429a42778542 0xc5e3758b40862b 0x348436a8c050e55))))) (q (q (q (q (w 0x5be5c5816e8657 0xcbe6fb8c7b1c25 0xeb4153817314a9 0xcc607c873d1cce) (w 0xb5c1988e3d0e55 0x6e407c832f02de 0x1cf473381730382 0xa9c19583ad054e)) (q (w 0x7041d680f91cce 0x2dac01040f98e7a 0x3e41d2873282df 0x1b544b3872a854f) (w 0xa9c7348ce316ea 0x1f82153c73d0382 0x21d2195c70b0106 0xbea197c7251b4a))) (q (q (w 0x2e5c43688710ae6 0x4043f742fb90ea 0x20419643318e8a 0x1f945cb8719021a) (w 0x391c2318a7c865b 0x39c418181588667 0x37c07185008607 0x74289830f05fe)) (q (w 0x33d413582ac81c7 0x19a43278639048e 0x3ec18542478ca2 0x144c280426b970a) (w 0xcf62ef8020861f 0xcf21a0c513123d 0x2a021a3c4650a7a 0xb8c5a7435385da)))) (q (q (q (w 0xd660c2865e86af 0x35b21adca090041 0x22642db8859010e 0x30a44df40878b62) (w 0x1d2407d8391104a 0x22621b0c7f30f12 0xae42d88099114e 0xe6464740998576)) (q (w 0x33b4434425784ae 0x1f401688fb021a 0x221c12b82b90132 0x26650a87f31542) (w 0x22646478c33190d 0x221c04c80cb053a 0xe243c485b710b2 0x30cc64740999542))) (q (q (w 0x19040e883970e4a 0x1e2455088250132 0x16c46198b688133 0x2645e78e9f197a) (w 0x2a842db888706c2 0x2661c482ed142a 0x221c5e782871d3d 0x3cc61489c08197)) (q (w 0x209405381bf0602 0x29c0658a770fe6 0xbb404388e90132 0x211c50a83891542) (w 0x33dc59f40998042 0x95e47480208197 0xa1e0068007003a 0x3bc0e087750a21))))))))) (q (q (q (q (q (q (q (q (w 0xae66338113013a 0x70415c82970a21 0x44c633809d01de 0x3be07c8732813b) (w 0x1c0207cc4b7093d 0x1ca214bc705039a 0xa5e14b81e303a2 0x20a215ccc8d1121)) (q (w 0x821b0c775011e 0xbcc010436788e2 0xdae2eb802085e7 0x821b7c5db0041) (w 0x17ac01043858bba 0xe5623680208727 0x821cbc5c508f1 0x11d401043ad88ee))) (q (q (w 0xede2e98020875f 0x8217cc2f90041 0x278401042fd85fa 0xf4e54f80208773) (w 0x820c9c1930041 0x2aac01043d795f2 0xf8644e802087bb 0x821f8cb350041)) (q (w 0x2b5401043fb9632 0x10265a180208803 0x82205cb1d0041 0xc4c010440d96da) (w 0x103e2f780208627 0x82208cb990041 0x258c010441d969a 0x10ae6518020884f)))) (q (q (q (w 0x82216cb410041 0x294401044338f62 0x10f666f8020886f 0x8221fcb610041) (w 0x3324010444399da 0x1166677802088a3 0x8222dc94f0041 0x3964010445d9ab6)) (q (w 0x11ae742802088d3 0x82236ce310041 0x384010446f965e 0x11c65e2802081c3) (w 0x8223aceaf0041 0x2834010447796ee 0x12065bf802088f3 0x82241ce0d0041))) (q (q (w 0x28540104485965a 0x6460c880208917 0x82248cdcb0041 0x31c010449392d2) (w 0x3fe07f8020818f 0x8224bc6fb0041 0x171401041218242 0x129e4a880208937)) (q (w 0x82256c5ed0041 0xa6401040a18142 0x1fe03f80208533 0x82142c2850041) (w 0x1dc01041fd83fa 0xb2e165802080ef 0x8214dc29b0041 0x287c01042a18542))))) (q (q (q (q (w 0xa8e1518020895f 0x82178c2f10041 0x9dc01044b392ee 0x8618b802084ef) (w 0xa1a18bc3671821 0x188c01044b9802a 0x12ee1b3899f0043 0x1e0a260c6d51161)) (q (w 0xfba261c7610392 0x16b43e243ef98a2 0x13261ec8e92898b 0xaca266c0510e15) (w 0x13563ef87e909c6 0x13660ed851b0ea1 0x1cbc26c85130fc9 0x2d3c1cf8c7289b3))) (q (q (w 0x83a26dc3a316a2 0x1c2c0ef87e50a42 0x13643ef87e909b6 0x133626687e4841f) (w 0x1f7c3f481e103ba 0x7240e284cc83bb 0x1db2266c7df0fd2 0x7743ed84cd041e)) (q (w 0xe943ed420f89b2 0x14943f281e909bf 0x65a275c20f0ea2 0x31420cbc2d1012e) (w 0x1be0db80b700de 0x1f24037809308e5 0x1f7c2938047032e 0x3af426f41978fd2)))) (q (q (q (w 0x13ac3858197036f 0x136410787510a4a 0x1440db41978382 0x1ba0dbc7df0fd2) (w 0xfba037c0b7033a 0x1be0378093012e 0x1141d483a709e1 0x1be0e081b700de)) (q (w 0x13343ed84db0ed9 0x1be037875103ba 0x76c05bc5370fc9 0x1cbc0cb81c10ea2) (w 0x31f43f2419d80de 0x65c1d287db03ce 0x6760ce806f0e5e 0x6743b681cf016d))) (q (q (w 0x65c0e0806f0e5e 0x1f6c0f480b680df 0x1c2c0cb81c1074a 0x77c05b419d80de) (w 0x1bc385819d0ea2 0x14da037c1c1032e 0xdaa05bc5150382 0x30a41d8419788ca)) (q (w 0x7c40f5419d8fb6 0x11943ed8c2918ea 0x14540718c491a4e 0x6de037801b1942) (w 0x38c28a8b67194d 0x37b20dbc1b70fd2 0x77628a83671892 0x2b3c1ec8465147d)))))) (q (q (q (q (q (w 0x11c40ee801b09de 0x14543f9872f0fbe 0xb7c38583eb0eda 0xfac3b641dd836e) (w 0xb7c38581dd0106 0x14e20eec1b70fc2 0x13540ee41eb83e2 0x1fa40f88d4703d6)) (q (w 0x16b43f541eb8fbe 0x14ca0f8c01b07d2 0x6da107c4d10a2a 0x6de3ef87e901ee) (w 0x31d410181dd0a65 0xb4609181dd8a4a 0x11142118515194d 0x3b3c32886a305a2))) (q (q (w 0xcac10781f1170a 0x7ac3b6806f0fc2 0x31d410182df0e16 0x363a0eec5af03ba) (w 0x1eec28a8a89170a 0x7ac3b681b70b6e 0x8243ed82df0e16 0x1fbc4198c750406)) (q (w 0x6de16f870b03ba 0xbb41888d5d0651 0x1acc49d80010e92 0x2dbc36986d10cf6) (w 0x170c2b8841b083e 0x21641f4832106e6 0x7741c88dfc83bb 0x21d43eb888f19d6)))) (q (q (q (w 0xc8400d8237047a 0x169c2d685b10b5e 0x1b3c64a855a83bb 0x417683230cee) (w 0x212c5cb886d07d2 0x232a0f5c321115e 0x37c20f8c345192a 0x93425e81f10732)) (q (w 0xfa42d385b10a5a 0x8261cc8c1e83e3 0x8240f883991d1d 0x7741d1852d03d6) (w 0xa742d785b10b5a 0x169c1ee83210036 0x8fc49e85130a36 0x774311842c83bb))) (q (q (w 0x26dc6cd41dd9846 0x1f0c3ba809d049a 0x29bc0b088370746 0xee407985ad0b62) (w 0x8fc19089e9081a 0xf2c1e685190a36 0x7ae0ee83c9002a 0xf341c283991321)) (q (w 0x8aa0f8c0150796 0xe4453789b7013a 0x6c0f885e11c1e 0xf24423883103d6) (w 0x146c28981dd0796 0x14020eec3210a0e 0x6a0f5c43f01c2 0x1bc41b383210002))))) (q (q (q (q (w 0xe645fb8c2303d6 0x2b8a0eec1dd0642 0x1464248829d1882 0x8fc0ee80a10726) (w 0x7843ff41dd8b4e 0x1cda0f5c7f50ea6 0x7c6408875703b2 0x20c2050c5130141)) (q (w 0x826005801115ba 0x21ac3bf81c90ebd 0xf8c023844e841f 0x8f628b822b85c6) (w 0xa76006801500f6 0xd941ec85a50b29 0xa7401b42d185c6 0x7045aa82d1041e))) (q (q (w 0x44c013806f03ba 0x8f4734429d8a36 0xb4403d829d0ef6 0x9c03781dd041e) (w 0x3428d811316aa 0x57a11ec1c1002a 0x3a14ec2e10076 0x2502195c36306d2)) (q (w 0x19f4195815f073e 0xa762468495053a 0xf8c115804700b1 0x1dd43bd8e69053a) (w 0xb44171820f047a 0x1bc0ee81c116aa 0xeea02cc113004e 0x72434b429d8656)))) (q (q (q (w 0x1c1c71343638f4a 0xd8c005803b0456 0x16401b829d00f6 0xb8c168806f03ba) (w 0x44c5aa820f004e 0x16628d823d0382 0x301469086d50f31 0x83e0f382aa80f7)) (q (w 0x3bc1078c85102d 0x8ae734877a841f 0x1b545ba89670f49 0x1c6c0ef8afc847b) (w 0x1d840ef871e853b 0xb4677389588557 0xb443cc809313d9 0x36c22142d192b2))) (q (q (w 0x36e206816f01c2 0x11543f786f50e15 0x5ba171c7e908a6 0x2d143f740238046) (w 0x31540d585af0c9e 0x13cc22c856f0fd6 0x1bc0c887f30992 0x100425b80f30bc2)) (q (w 0x10b43ef83e10046 0xcc4cf876d02c2 0x14040c5841d023e 0xd9c25a87e901b6) (w 0x1b1458289e88067 0x8c3f2852f0a32 0x10743b6842b096e 0x1f7c037818b030e))))))) (q (q (q (q (q (q (w 0x141c3f480db06ce 0xb8a178c2f102c2 0xf8c3f087e50876 0xff401584010046) (w 0x1074259842b07ee 0x11d428080330316 0x5bc18980db05e2 0xce1b387e90fbe)) (q (w 0x193433f83910339 0x1f94268806f0356 0x12d4079811f0266 0x10a43f086db07fe) (w 0x14040b084750066 0xd9c4cf876d0856 0xcc0cf86da8267 0xb12099c13306ce))) (q (q (w 0x13120cec03306ce 0x6dc3f286db0b66 0x4cc0ce812b08be 0x4ce1b38033000e) (w 0xf8c21485670805 0x12bc1b78415091e 0x1e4406c80df096a 0x11d428080690266)) (q (w 0xcc1b387e90fbe 0x3644f287ce81b3 0x308c3f087df0fd2 0x4ce0198e8b0066) (w 0xcc36d83f51279 0x3643f4813307c2 0x5e43cc40338fbe 0x1e940f4879881b3)))) (q (q (q (w 0x1040aa4133802e 0x5e60f98b688083 0x31220cec4bb0a59 0x61c4b0419f8a2a) (w 0x9343bf884f0a5a 0xc8c5548b0701e6 0x1bb433d8933064a 0xd442b986050dee)) (q (w 0x3aa45f188871c56 0x8ec120823f128e 0x43454b41b78fd2 0x1d7c0dc81e117be) (w 0xe0c25b84f502a6 0xf4c1b8814d1bbe 0x21dc0db843d0926 0x21ac5f1854f0a9a))) (q (q (w 0xbb430e887f1d52 0x10b44a3887b003a 0x36ec232823b047e 0x154424d84370fd2) (w 0x6de12082590a96 0x1d7c29682c315dd 0x377c25b85b50a0e 0x153c2a6849307a6)) (q (w 0x21ac11f823b17c6 0x1874120887f1d52 0x24b20dbc1b710f6 0x1d7c0f08def0a0e) (w 0x21ec30e886b1bbe 0x2f8c44387e9128e 0x9040db8259086e 0x8fc2a58551085a))))) (q (q (q (q (w 0x1dfa0dbcea90476 0x5340a9810d0372 0x264c39f818d0926 0x37bc6d383e9110e) (w 0x10b42d78947109e 0x14b43af824d03c2 0x16c41cd83830fd2 0x21ac5f1854d086e)) (q (w 0x8fc2d688771d52 0x129c17682410476 0x24b42838dbb08ca 0x15440db849b0a96) (w 0x8fc120892d043e 0x129c6a68dba829b 0x9c1c88cd90482 0x8ec120823f029a))) (q (q (w 0x5341a08050829b 0x8941c48e1482a7 0xf2c01680a316be 0x2b743d241b781ba) (w 0x8ee49a8604843f 0x14ca11fc0950895 0xe945aa4241971e 0x741db8a7a84b3)) (q (w 0x112c27a8429058b 0xb401a82e38b5e 0xd9c03680dd0276 0x7dc47e80ec85e3) (w 0x53406e83cb026e 0x14e40d8824081db 0x6c617884a50952 0x1ccc3ed80ab1049)))) (q (q (q (w 0x22841298de90c3a 0x1ad468781c10d12 0x13ec63e83970a6e 0x121c2c5849f09ea) (w 0x14b42d78241096e 0xd408b85b70896 0x6c400d80ed0152 0xbc406e846501e6)) (q (w 0xb12054c06d029a 0x3b621485af09ea 0x38520d8c3910245 0x906076857501ba) (w 0x16dc12085750905 0x1b12120c3cb01da 0x12f4675832f05d6 0x140c2838a97127e))) (q (q (w 0x9d440b42538036 0x1f945cb88af10e2 0xedc450861304a6 0x7cc0a3814505da) (w 0x3cc09b8b9503ea 0xbc40dd80a901ba 0x16cc2db852d0b5e 0x904002806d01da)) (q (w 0x3a9209bc0ed1d4a 0xc746fe424181da 0x90400d8df50246 0x1b405480f3026e) (w 0x2a617881b701da 0xf9425484a30035 0x72076c46501e6 0x6cc17141379322)))))) (q (q (q (q (q (w 0x3852120c0a905e2 0x61c0c28241006a 0xd617880dd0152 0x2a617881b3036d) (w 0x2a40dd8187026d 0xd40e082f101ba 0x5ec282403580da 0x2da2054c035085e)) (q (w 0xb7422740dd89a6 0xe8400780dd02f7 0x52c45e8073073a 0x14098813b0022) (w 0x3e0a680a9004e 0x4c40a48201040d 0x1972039c027000a 0x1ce03980dd829a))) (q (q (w 0x1cc0af83a10655 0x9c00281310402 0x2da2039c14d001e 0x2a400782010a6a) (w 0x1cc0d180050262 0x3740d0817b004e 0x1409880730286 0x534102400f804e)) (q (w 0x2a61b4890c80e7 0x4c400780dd0402 0x30ba007c027000a 0xf8a06ec14d0996) (w 0x534488413b829a 0x5260a688bc8287 0x27ca0a5c14d1279 0x5344fc415f829a)))) (q (q (q (w 0x68e0a684dc82f7 0x22009c14d0025 0x53456f4009829a 0x6de0a683f08367) (w 0x149a100c14d07f5 0x5345884205829a 0x9060a686de840f 0x104209ac14d0269)) (q (w 0x5344dd4253829a 0xb8e0a68b58858b 0x27a2175c14d0865 0x53422142f1829a) (w 0xcae0a68ccc863b 0xb6a1a8c14d15e5 0x53423b42db829a 0xdce0a68c9686c7))) (q (q (w 0x3da1c2c14d1de1 0x53460340f7829a 0x1460a68050872f 0xa62170c14d05c1) (w 0x53403f4299829a 0xb2e0a682ca80ff 0x1fe2159c14d0565 0x53417443a7829a)) (q (w 0x9de0a6827685d3 0x8a06dc14d01b5 0x5344f24023829a 0xc1e0808306829b) (w 0x2aa21d4c5e106d5 0x1a7441543bb915e 0x209c03687dd063a 0x6b467880f302c2))))) (q (q (q (q (w 0x19ac31e86a5035e 0xf761e183c1077e 0x1f7412685b31069 0x58470d882700da) (w 0xd8a1f1c3dd055a 0xe2c0f28a350292 0x9e441588350e6a 0xbe43ee869d049a)) (q (w 0xe44407801d053e 0xf0c1de83bf07c6 0xf7414587f7055a 0x20ac0868d8a83cb) (w 0x7cc56d8d8a84f3 0xd5c407428b949e 0x1c4414587350686 0x33c403e80850ee6))) (q (q (w 0x1a9419d83c1088a 0x9342ae86d10d66 0x20d41df83c50f82 0x16bc41340858b5a) (w 0x741768323010a 0x9342ae86d30cf6 0x16b441a85b10f82 0x268a042c3c5077e)) (q (w 0x1cd2145c3c5077e 0x734388882f00a2 0x7361de81d103aa 0x2a4c36986891b8d) (w 0x21441e83c5077e 0x284c19141d1868a 0x166c17685bd0726 0x19ec36e88db003a)))) (q (q (q (w 0x1b4c36588450c7e 0xb0c126828b03a2 0x74641c8085107a 0x114c3888d71105d) (w 0xa2e042883d08ae 0x1dcc04781cd03c9 0x21441e82c30516 0x20d42d988271072)) (q (w 0x7363e0880f03a2 0x144c0e8c453105d 0xdd41c881cc83cb 0x1cd406b882e839b) (w 0xc2425b84bd0ee6 0xf0c1df849d04f2 0x16dc0e640d79056 0x2a4c4b680d684f3))) (q (q (w 0x96c25740d7908a 0x7401183671a16 0x12ec19083bd0db6 0x21441e81d1039a) (w 0x7461ba8279104e 0x79406b80c70039 0x21441e83c5077e 0x74413c8827106a)) (q (w 0x16d40e6408586ea 0xbe400e4085810a 0x20e404287dd06ba 0x31e28b81b2810b) (w 0x5b40878d210f31 0x43e1ea807281af 0x1e320b6c2cf1861 0x4ac07a41cd830e)))))))) (q (q (q (q (q (q (w 0x1c3c0e5877083a3 0x1cda0f2c2970e66 0x82212dc7751a32 0x34f421e4209802a) (w 0xa54192427988d6 0x1a4162428b8c72 0x12d406f83ff044e 0x741b3831d144e)) (q (w 0xeb419e406992be 0x144c6d08870852f 0xbe4738429f8a0e 0x14439042ad803a) (w 0x395c0e481c510e2 0x39c20e2c7630f0a 0x241c10843238972 0x67c438421190e2))) (q (q (w 0x7163c281c503aa 0xc1a178c11505e1 0xdcc29b4307849a 0x21414643578a72) (w 0xe0428002851b 0x14321aec0850c65 0x2141e84363810a 0xef6042869486eb)) (q (w 0x29221dfc0850c59 0x21412743c1810a 0xf0e0428ca4849f 0x19ba1e2c0851a95) (w 0x26c418e4085810a 0xf7609589d287a3 0x1fbc297899b14e9 0x4bc08f850701ba)))) (q (q (q (w 0x20fc18e8501146a 0x10ac25b832306ce 0xce206ec1d5034e 0x38ea19cc2f9025e) (w 0x14b416782d50626 0x10ec064805d0db6 0x14641628721070a 0x21541f283ff08aa)) (q (w 0x47c0a489f5096a 0x5f4682874504d2 0x69c0ea80dd02c2 0x21c41c88821107e) (w 0xce43f7842b0966 0x1e1202ec36713ce 0x176259805d039a 0x1d1473182ed1a7d))) (q (q (w 0xe44410811b17a6 0x1fbc1e880f310e2 0xc8c34980670916 0x14b2064c05d1362) (w 0x12ac1f2896b0042 0x1e140e281310292 0x10bc24588550192 0x28d407980670846)) (q (w 0xf4434985050a02 0x208441f805d1362 0x8619183670722 0xa2a02ec367061e) (w 0x193c26887ef1336 0x6ac215829b025e 0x71c02e81611362 0x67c3b183911042))))) (q (q (q (q (w 0x17607983670042 0x1e140958bef061d 0x176010836700ba 0x12bc25a82b70045) (w 0xd9c010805d07a2 0x69c01b4021907e 0x3e006800e8047 0x2642011c0230455)) (q (w 0xb340ba4037804e 0x19e01380d680bb 0x28ba064c1a704d5 0x12fc48c40d7804e) (w 0xf40ad878881bb 0x56e2178260807b 0x2e1417d8c53152d 0x10642498c0f02eb))) (q (q (w 0x14142448b9f173a 0x67e00d85030a36 0x1dea0e2cb9f0895 0x183a0e3c52d065a) (w 0xcbc2258a03082e 0x4343c441cd9b42 0x128c307893f097a 0x6c1f28b9d093a)) (q (w 0x73435d89330896 0x7140e38001076e 0x16dc00283670036 0x140c28384650b5e) (w 0xd435f806d0b66 0x2d520e6c42f0a0a 0x140c0e6822b8a36 0x10bc28280350d7e)))) (q (q (q (w 0x73621785030a26 0x19ec1d883250fb5 0x9a625186b50d12 0x1f9449f8db30fdd) (w 0xf4134810d0fb6 0xbb4188844d0676 0x41f2801b08ca 0x5d201ec01b042a)) (q (w 0xe540cf803d0416 0x101400d85070a0a 0x140c28d85130772 0x7046078022807b) (w 0x144c28d8493007a 0x8fc2028b9d0832 0xd41ca81c50d7e 0xee428285030b66))) (q (q (w 0x3400281cd0b5e 0x16dc296806d085e 0x140c289822a807b 0xf404a80a3085e) (w 0x67e21783b882eb 0xf404a85af0605 0xccc4bd41c582b6 0x171c450807d021a)) (q (w 0x16bc2d981c7119e 0x2542db852d0722 0x56c0ba803d0146 0x7140cf806d0036) (w 0x1b40068136807b 0x140201ec03d0316 0xec57f409586ce 0x56e0fb83a68147)))))) (q (q (q (w 0x1fec3b78efb0e61 0x3540288ea082eb 0x2c1c2f08196833f 0x32dc2974197918a) (w 0x1a1c49986c1093e 0x7543b741c58cfe 0xe1c46941cd8fea 0x8941e58229067a)) (q (w 0x146c48e41f79c2a 0x248c1da4215923e 0x8fe725876e8457 0x8a2134c3a51cd1) (w 0xe3c28280db00ca 0x9c0b98e3905ae 0xb92135c96706ce 0x259c1358ce30daa))) (w 0x9a613481db0382 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1458263),(1,1805962143481282566),(4,98967590600839),(7,869281600038428811),(9,98967590600851),(11,657604719695413264),(13,14362787926),(14,178),(16,131955825270896),(17,1008893188419813409),(19,1581239),(20,842273747377578119),(23,12550856782),(25,14429896758),(26,14161666199),(27,106115355795602),(30,1695883),(31,115460466229386),(32,55616823422429918951276679),(36,1035928528602734689),(38,9150422813657874776121),(40,123708078497937),(41,15235244200),(43,11437274089914821189654),(44,1085490670330953761),(45,1121499123901980838),(46,7084391982655930638369),(51,824246153520488512),(52,15503909014),(53,87421711753366),(54,1695927),(55,12214255649),(56,195611150781995882031524077590),(57,1013428126678753425),(58,554661820739554943554306703385),(59,124259243876499),(60,100617193595030),(61,64986847074673984699244608),(63,1121520566794617000),(66,34456525915544701768908806),(67,1116995523670270072),(68,9150449853955188408377),(70,9150666030035837517881),(72,74962256181109477985755193),(74,14765711514),(76,9150427329908933083256),(78,105563720744993),(80,16711950509),(81,61964938354003734032400519),(82,1121499123834839191),(84,1085473624411078809),(85,849263441162063704976221536281),(87,1974318),(88,963870386419859607),(89,554652149332885408491537424398),(90,14362001441),(91,15100780577),(93,6862909458781305970822),(95,5903674256201889136746),(96,708186330525489717430808944659),(97,64986551913254707258335368),(98,41210936217151951820151936521968410656),(99,9187559529729605828802),(100,8301854571868054609943),(101,26296165943667166837727246),(103,4464404830053416042518),(104,36574175471421784959868953),(106,1008923976758403161),(107,74960558977053760920043654),(108,58034195383254618657792033),(109,124259243868342),(110,31133418915283602346598425),(112,15167873171),(113,15101018294),(116,12483526684),(117,4464404830053416091680),(118,1540347084393595031),(119,1008911879848075288),(122,932332544376094855),(123,123708078530713),(124,1540350375411466262),(127,16174768309),(129,136904298954905),(131,1859630),(132,720663361822531690),(135,1013428127416950929),(137,1008911880251736097),(144,118209446731926),(145,2039994),(146,968361341193633816),(153,67706930105748257946779681),(154,98968060395688),(155,12483739794),(156,123709823836313),(157,116561924391106),(158,1523813),(161,123709890822338),(164,977399330331181209),(165,14832697538),(166,1013431426757615810),(167,544759208005242478348265988236),(168,1013429227600052344),(169,15100747921),(172,12483428368),(173,123708078547097),(175,1013429227600052418),(178,103366957998188231465033759),(182,6457139642003507781767),(183,15168364722),(186,5801279234161443785724697627803695),(187,824246153520562329),(188,8855446074957619257497),(189,1121520016837673154),(191,11744919630),(196,864778550032515136),(198,26297162157928486757777430),(200,16711958738),(201,16107970773),(202,846820507706706249576388157522),(203,7627032830268672708767972214890575),(205,557138306314228841378277933192),(206,118210050646062),(207,64684689523832513557774425),(209,1013429226861772953),(210,1292599617871151129),(216,2040001),(217,9187559533577896526018),(218,8855473096552094556231),(219,136903762043074),(226,97021979058146242017361942),(227,39881505382408466216133134021791768608),(230,7084387480703087362081),(232,968387730009702535),(238,16174653495),(242,864778000075456545),(245,8265006138415385100321),(246,1013406134097363089),(248,878307490923741217),(251,94018043199622),(254,837743755846754393),(256,136905372623048),(258,121509458231453),(259,1121515617918664857),(260,1008913531800895521),(263,1008911880117485601),(264,7140002459411986941418864359735375),(265,846820506821127387566534443087),(266,13087752350),(271,67706930159792552986853409),(272,194621209395299),(273,1035946125621125267),(274,873792345753075846),(275,873796743799586950),(276,124804368777350),(277,36574286084320138245832736),(278,181),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(284,7626800098753644282063944331755574),(285,1544801199621603384),(286,8265109706913365500000),(287,6862900449929494741025),(288,7933018794883762348185),(289,7195099482442398113937),(291,86743637538542289527496718),(295,255045873156951779398740230154),(296,10846928735012546469894),(297,112163609395354),(299,873801144060690566),(300,1008912430007451681),(301,878307491057958945),(302,1008911880117420065),(303,824254950284402785),(304,15101149338),(305,87421711753363),(306,1035927981531660455),(307,14765670539),(308,7932969229992583241753),(310,113262248255635),(311,7969808679346279465096),(313,842269348257276049),(314,279794095989347741577211330592),(315,1121523315909525698),(316,9187487472683981283480),(317,103367622153040725921095702),(318,2398328957002448101393),(320,8597218685024632193230),(321,557138004341023851702978617377),(322,16711876777),(323,13020651667),(325,231450956193814),(326,264949393471234821048244518918),(328,71636418373601597629653014),(330,51),(331,15168061587),(332,136903694647468),(334,54408008319310177917214753),(335,106394327558604793578184736),(336,16711909592),(337,118211795427478),(339,1008924524231794712),(340,11142342363015744405542),(341,702640713821331489),(342,16107626608),(344,7932964726946336424000),(345,1013419880341561501),(348,1117024664419123305),(351,122105197422654854925770786),(354,115462278545602),(356,9003096596440562221194),(357,9187473961886441554104),(360,7084265876919166050368),(361,869290946692645017),(363,87971601817735),(364,123709487783969),(365,1085466478256726161),(367,15100780689),(368,869296444452053127),(369,115462144278682),(371,12618550275370731888671),(372,123709488119968),(373,13423034507),(375,15503671374),(376,8154429269961918849171),(377,12282405043),(378,968380033428308121),(379,279800745929950888173364314143),(380,12550856883),(381,5030631862445970836595770831593519),(382,12550824083),(383,837769598330101906),(384,788217356300263559),(387,93696215596118192817561625),(388,12618117929805699014681),(389,123709487775768),(391,15101214874),(392,116560246309013),(393,15168364725),(394,123709554950301),(395,118211325673610),(397,14832279698),(398,14429667478),(399,1695790),(401,16107331696),(405,98967590625448),(408,8855256894083166822423),(414,15168323762),(416,1843395),(419,11946188883),(424,1013429227600077003),(425,1950157048633409558),(427,1013428126678778013),(428,96218006151307),(429,102815746965651),(430,1823976541990764550),(432,927848736225615887),(433,3689767695691845009436),(434,16712081601),(435,1761491),(437,16376414418),(439,16376283314),(441,8302030247998388715677),(442,1805998431794724936),(443,11806208971939372072977),(450,544757093270150541326724358158),(453,968389930576674995),(457,2040053),(458,1745107),(459,1013428127350145184),(468,15168323701),(470,1728659),(471,14430134419),(475,16443400371),(476,14430060698),(477,51512615428902368443526764086327394335),(478,1837523629186318408),(479,1769933346462318598),(480,15089702383366206349318),(481,15089589791726120427526),(482,14942074387581001416719),(489,16712040668),(491,15168364757),(494,8302003213202726535303),(496,14497276102),(501,15100797085),(502,12027736546106405347334),(508,113643491678320666228826199),(515,1035945575865442438),(516,15168348347),(517,14765236371),(519,136904365793461),(526,8338770594511855861814),(531,16711958706),(533,14497276039),(534,16376414423),(536,113263389532298),(543,1017928976990388370),(552,134152969371795),(557,16711876792),(558,15168102581),(559,8117513250619136376978),(563,1522279351851835410),(564,1851573),(566,118208171524235),(567,15168102547),(570,14765711562),(572,127243907094936548807204902),(573,968374535870177414),(576,1121515066686185624),(577,7158178969397471821958),(578,1121528264047075497),(585,16712007896),(587,102816619380886),(589,115),(598,136904366006482),(599,14497276054),(601,14429577351),(605,118210050777247),(608,554662123266328911722218397792),(609,711654510145839137),(612,1117015867454496920),(639,1013425378637856907),(662,1425454),(671,100616656593031),(674,9003002005453882687644),(689,326709291443578763060133405436107263696928),(694,131956832059439),(699,7896026202252887867535),(744,113262180835425),(746,124808127209626),(772,299616552525263421529146122272),(789,1008893738108371040),(792,1843233),(796,3449143),(797,3481969),(798,3514655),(802,3449113),(803,3514649),(806,3383583),(810,3547423),(816,1843289),(820,3481903),(822,2810191),(825,3383607),(826,170978420654112),(829,3547447),(830,711649014735487006),(836,3547457),(841,1080944184179867760),(843,702641815480746012),(849,3481935),(850,3514703),(855,3449175),(857,3514711),(860,1116972981198831736),(864,3514721),(865,80273610948714),(870,3449191),(871,3481959),(874,968361891486376071),(877,1884387),(885,1859759),(888,136355885244595),(889,1008911880251703329),(892,111611974221965),(894,12483493912),(900,1121528809910419486),(906,8265069192107898028065),(918,116009685147786),(941,34155069282443334821085215),(946,1013412731167154326),(965,544988887400325145),(972,864771402066083904),(973,842270998531358858),(978,1008886590141939808),(980,238048629882912),(986,23879015370781403396653070),(994,1080977172481187894),(998,1080977172481572918),(1001,1116992773347090489),(1009,65289410679054060817121415),(1025,837768498281513018),(1067,36573216069562928042557465),(1071,36572404367797585294180384),(1104,1080969473349263407),(1108,157784281120800),(1110,9150621011627119288416),(1111,9150593972441799458873),(1113,19647110820264355939172366),(1114,3449209),(1115,299615645461891771489036132384),(1119,3383599),(1122,13872496542763753201752),(1125,36573843430029008950460454),(1126,126456320942227),(1128,614086269569752754112901161119),(1129,1597594),(1131,58639802117304089702383750),(1134,11806425149669892284448),(1137,58034379909250395837046848),(1139,1008911880251637793),(1141,1013406134097330321),(1144,14508844018487257410519054),(1151,968361891486441614),(1152,968361891486449817),(1157,39881383643388025501506792008601681967),(1161,837753101695328313),(1162,13893214362),(1163,1843360),(1167,1802435),(1168,36574286156372784414244886),(1170,11843201539279130247199),(1172,1544765462205054998),(1175,2810143),(1176,26599578080260235488083990),(1177,3383639),(1179,2547999),(1181,12618009843414642122777),(1183,9150593984536427307062),(1185,932347937941610635),(1190,842261101920067731),(1193,3579082729848245190688),(1194,102815008735374),(1195,1008911879848984609),(1198,842269348257251467),(1199,14430003350),(1202,2398292928205429145614),(1203,118208238706835),(1209,14094147738),(1210,19647110820264355939139598),(1217,968376734893449369),(1218,1035929631336022183),(1220,118761685803158),(1228,2398292928205697581070),(1231,120960373448863),(1232,13872496542762075086873),(1234,932333094467477639),(1243,1116999922856960055),(1248,2398328961401299927062),(1252,15839494325),(1257,1013416029702013078),(1269,113813010833543),(1270,864770300876283968),(1274,968389382498336903),(1277,1116998273120706712),(1285,720663361889640587),(1294,1013397337668722827),(1296,123158389465167),(1299,118211594494102),(1300,19647110851799450076315670),(1301,6715263390866586460175),(1302,26599578134303431016529942),(1304,74961665925842512922214550),(1305,120960373383315),(1306,14094540954),(1307,806231205188165770),(1310,123709823656081),(1311,990907380568522946),(1312,16926990841650492131688462),(1314,4464634531777360625696),(1317,711654513233231905),(1318,1040449725517127830),(1319,968361341327909006),(1323,26296202859679909463449626),(1324,16926990841650492131721238),(1325,26599578134303431016497166),(1326,6715326495144419672203),(1327,26599578080272879938953242),(1329,5903665248452677296264),(1332,1040449725516931207),(1335,115462278439071),(1341,134156526518476),(1342,8486322008206566809616),(1345,120960037904523),(1346,569517707961641409315949715604),(1347,1585386372356341792),(1350,10551929453568162258970),(1355,61056435924611024069853206),(1356,69521167673662056447795350),(1358,123709823361169),(1362,869291496448450713),(1364,11437373169657520209951),(1367,4464580488581832179744),(1368,806232304901111955),(1381,12618009843415447429145),(1384,188570606698528),(1387,134156593627341),(1388,1013428124329910414),(1400,64987511270063823201181838),(1402,1441205211435040793),(1406,810742502202245148),(1411,12618036865563303231567),(1412,8486466157489234174016),(1424,505132735110880798464608911496),(1433,15906521293),(1435,106114214731921),(1439,10551929453568162258958),(1445,7637771781922016583734),(1449,222109201236019),(1455,873796744135131270),(1457,8486470663288824971407),(1458,8486470663288824971398),(1460,131956429406352),(1465,968376734960574611),(1466,87971601719435),(1474,963870386419859479),(1477,963870386017198219),(1483,8486511180284925698087),(1485,702645114417717281),(1488,927843787484307514),(1490,1080987069697228864),(1491,1080943082923106383),(1492,34230825868731988208249214549339930655),(1494,255042247670909137507758366745),(1495,12617969311018801094687),(1497,1008893185533534238),(1498,1080987069696950302),(1501,120959836577951),(1502,1080987069697146934),(1503,7600896314770914394139),(1505,26296202859679909463449614),(1507,1080977170870575134),(1509,7600923336362504347663),(1513,102816283967647),(1514,87971601784979),(1516,64684246680382504472526987),(1517,44131105699797613446176793),(1518,1080977170870026257),(1519,810742502202261534),(1524,1008919579114733632),(1527,8855279415932480438384),(1529,87421443252359),(1534,8264857502583775559738),(1535,837748703112208442),(1538,968361891486474387),(1540,842260551761551505),(1541,1080977173152276544),(1542,113256811995153),(1544,115462546604170),(1551,13825949774),(1553,1974499),(1556,1116998272919207993),(1557,55617118610871343442477204),(1559,65289927304997658451706002),(1561,788223404620783751),(1562,15101263905),(1563,1013431425616298014),(1564,1008893188151312417),(1565,111225640025577860217970735),(1567,123709555220625),(1570,1099010814995218638),(1571,12483543070),(1578,120960373604556),(1580,1008885488482263073),(1582,1117015867252736089),(1583,1008911880251326497),(1587,864778000343957537),(1596,7600878300365559554063),(1598,123709823377553),(1599,1008925627905581208),(1601,68009161628214154310049856),(1609,10551974491763392094230),(1613,124806650757288),(1616,9150548930945954291766),(1629,8486430102296889712670),(1635,810742502202212376),(1637,98967590600810),(1640,8486430115490425069607),(1641,123709487841433),(1648,1008905284121591904),(1651,1008911879848673313),(1653,9150620988537844391975),(1656,12322780866295170981919),(1657,100949106358957323512569887),(1661,1441214007527989280),(1662,1855545173246074912),(1665,7932973748439779303562),(1668,279794095952431733781381193750),(1669,65289927304997659861041304),(1674,123617129618052973334986786),(1675,932347937874485393),(1680,87421711687819),(1685,792729753094307879),(1687,9150512907648506642489),(1688,14362820694),(1690,23878683279857277890461727),(1691,15100780697),(1698,13872964974300141256760),(1700,1801504180029521972),(1706,14508844018487257410486286),(1722,11142189240628413808657),(1723,1441218405574565920),(1724,9150404801458388541468),(1732,14508844000472858901004305),(1738,7416383835288028430476),(1740,108202661326189092844003375),(1741,16926990787607296603275286),(1744,12987052816778924843040),(1747,3210026233041166532633),(1748,75264635291046463315312792),(1750,10551893420373096783894),(1754,123157853044832),(1755,1950094375933706257),(1766,2914878323463230324753),(1768,96723215973965195295186976),(1782,12483739702),(1784,12886425664),(1786,15033909344),(1787,824246703410520199),(1790,16644522104),(1803,1597626),(1804,1932165742687092768),(1806,86441110935733452277014553),(1808,1080966171660509242),(1809,7158178969948368552070),(1814,1080949678986092572),(1817,1080977172749623354),(1819,1121530463137374361),(1823,7600716159789227188321),(1825,113813011087375),(1826,1396214294466838550),(1827,8855473083357954695207),(1828,6309079233575879180302),(1832,100616052662419),(1839,15033966688),(1845,113257281831009),(1848,16107651184),(1863,15436562534),(1868,7158160953350030549130),(1877,7158178974346951868550),(1878,8486466127797655748697),(1881,255039526444008785631066185753),(1894,4665484102188652763256395961466894),(1913,7084369463005371957271),(1919,1892398),(1920,14497112150),(1921,616567892931419408538531381442),(1922,1085497817089851598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ae18c830d06dd 0x9a62958269054d 0x130214dc30b0e79 0x282c3d242a7980a) (w 0x1b541bd8b7317fa 0x75c11e8718856f 0xa6c0e083a50eba 0x8a406d42cd84d2)) (q (w 0x9c0e08967059f 0x340a16ac1c10daa 0x61c5e989d311a6 0x1b545b981f783ee) (w 0x2dd416681c105aa 0x70417442d58382 0x75c3ab42e5859a 0x9a414d82e50e26))) (q (q (w 0xf2c21f42d585aa 0x7046028027079a 0x14e426782b285cb 0xb340e082d505ca) (w 0x61c1ee81f68567 0x7dc03283b883ef 0xacc5b981870376 0x3c020fbc1c1059a)) (q (w 0x5461ea849902a2 0x72e3ba81cb0e25 0x30fc2678c371479 0x70c3ab81428567) (w 0xa6c0fb80230566 0x30fa0e1c3a504d2 0x70c51e42b3899e 0x7dc1d280230566)))) (q (q (q (w 0x70429183968047 0x292c134829b0396 0x14dc0fb80231872 0x7040fb80231872) (w 0x70e0e08cd30047 0x72e1ce83a10485 0x3e08f800f0461 0x57418d81a1029d)) (q (w 0x30c00781550332 0x72c16e804506d2 0x36a007c1c10046 0x9c1ce83a11936) (w 0x3382007c38f001e 0x11657e8bdf0392 0x112061c4c310dd 0x70c01183a3166e))) (q (q (w 0x22007c39f001e 0x2608f82e10082 0x10645a84b70c05 0x3e0e1800f04b1) (w 0x112400b83af0969 0x11608d88ff134a 0x1a5a0a7c4b30159 0xebc3d281df0a52)) (q (w 0x112402284b50482 0xbd447f8061134a 0x3c08d895f19a6 0x36a022c1c10046) (w 0x1140a781870dd6 0x70447f8061004e 0x116007802305ea 0xb4c72f83a50539))))) (q (q (q (q (w 0xe94078414f8382 0x11d2004c0070012 0x53c00480ad088e 0x334c02283a3073e) (w 0x23fc030811b0546 0x8c00782f50382 0x2a941b48c2a8013 0x5ba009c0d30026)) (q (w 0xe8c009822905fe 0xe7c00486d50722 0x23fc030811b004e 0x8c00782f50382) (w 0x8a4113816e8013 0x4e269819a801f 0x25c12e812b00d5 0x9400980238012))) (q (q (w 0x4e0e0812b0372 0x4c13784d30045 0x4e012812b0382 0x207438e81e910d9) (w 0x70400981bc8047 0x13dc0dc40138256 0x9609584b10a6a 0x70429b800b0299)) (q (w 0x255c012800912ae 0x240e080970062 0x75c3aa40138026 0x6f2012cb9b0e1e) (w 0x4e09581c10026 0x134c0af810f03c9 0x2404e842b0016 0x28c0a440318026)))) (q (q (q (w 0x11d401886f311ce 0x4c00580090382 0x1bca018c4b30856 0xc41b9820509ae) (w 0x2c004809d0856 0x7343ff40138026 0x319c03981e48063 0x13fc5cd8798808b)) (q (w 0x30d40af814d18fa 0xfac0f889670026 0x240e081b90236 0x61423d82ce80c3) (w 0x7044b3801300c2 0x70427b853680c3 0x4940dc406180c2 0x259c009869703b2))) (q (q (w 0x2dd45cd406b8382 0x1ae0e0806b1202 0xc2c0eb8b750e1d 0x1ac3aa87991202) (w 0x7044b380130012 0x18aa030c06107d6 0xc2a035c17301b2 0x262204bc009004a)) (q (w 0x78c185812509a6 0x2400888110e26 0x11612d80448147 0x184069c0090de6) (w 0x5cc28d809481b3 0x2406980d9041e 0xc74236806a81a7 0x4c00481c112ce)))))) (q (q (q (q (q (w 0x18603080d30236 0x240e083150139 0x1ae06984d300c2 0xc6018861d18bd) (w 0x186004806100d6 0x87c023806514c5 0xee451a82f1040a 0x7040be8367012a)) (q (w 0x239c08986f30026 0x11e03080090412 0x11c004804505b2 0x11e1688820808b) (w 0x8cc0f18ad9198d 0x5c05682350462 0x2dcc3cc84bb0146 0x240e08061008a))) (q (q (w 0x145414140178026 0x1e6400b82d918fa 0x7045b980130012 0x25a00bc061008a) (w 0x28740dc811b06ae 0x11400b80110306 0x49200bc1c100c2 0x1e643b28d1717b6)) (q (w 0x1145b980171286 0x4c00481c100c2 0x1ac16c828280d7 0x2400b89430f32) (w 0x1840228b730026 0x1740dc40178382 0x83c12e811b056e 0x11400980090382)))) (q (q (q (w 0x1ea009c01700c2 0x3bc4ab82a703ce 0x11400b80131306 0x260e0800900c2) (w 0x7041c78b750555 0x6e408b87428027 0x4c0c381db0d86 0x70417e838f0ec2)) (q (w 0x6045584013803a 0x7040098017806e 0x2cdc6654013803a 0x1c7c3a183a1073a) (w 0x1e0c06181d3039e 0x4da009c52b0026 0xb5c05d40458816 0xb5c05f406197aa))) (q (q (w 0x7843b0806105fa 0x207c62f8ce718b2 0x704295801d0026 0x1860fa81088027) (w 0x7d400e8bd5006d 0x2694606403786f6 0x1ae030871f03ea 0x253436189431819)) (q (w 0x7d401b880700d6 0x332a01bc0610e3e 0x1c7c105838d0152 0x36c2d7885308aa) (w 0x18636d80270626 0x95c035c11f13e9 0x747358367007a 0x36c03088911076))))) (q (q (q (q (w 0x39aa030c0270db6 0x47c08a86c3007a 0x1ee03085ad1122 0xd9c03d8a4d1cd5) (w 0x18603085ad1122 0x141c1c880270089 0x74519813680f7 0x1abc283849f08ca)) (q (w 0x1ec3b08c930c9e 0x218c0868391100e 0x1e0c01387ed00c2 0xa8444a407b806e) (w 0x141c03d84b7097a 0x5fa03dc06110c6 0x16d4444409787d2 0x1aec49984a1012e))) (q (q (w 0x43403d80130a5e 0xdc3c180270fda 0x7204bc06110c6 0x36b41f6824d1c8a) (w 0x119c1e780970a5a 0xefc00186990d56 0x1284027801f019a 0x24cc59f8a8d093e)) (q (w 0x1b1435d86550cf6 0x43400987ab0a5e 0x9c3f6806110c6 0x1ec24d80370f06) (w 0x22541b6845a8007 0x12dc0308863097a 0x3cc03440038006 0xde1d28760803f)))) (q (q (q (w 0x1b6c0708187087d 0x1e0c034831d06ce 0x3cc08080fb10c6 0xc3a180270fda) (w 0x10d41ba8d4880c3 0x181407380e50826 0x4fc0a0852f1342 0x19cc32386c10dda)) (q (w 0x126c17683250cf2 0x1ee2638349003a 0x6c444a803700c2 0x9c3f680030e86) (w 0x14b2001c01310f2 0x16040a54037851e 0xd1a030c2a10926 0x9346cc832905da))) (q (q (w 0x28e28d875c812f 0x12b2054c2ed1381 0x21c35c40bb872a 0x2fe1ae82be810f) (w 0x1a0a061c3090e65 0xd14066cd770516 0x20346d087fe81a7 0x1ffc2d68e2081b3)) (q (w 0x99c00740e18ff6 0x3e1b3851b0816 0x14b460f875b0559 0xc42d680e10b6a) (w 0x43406940e5834e 0x39e18e8d3081a7 0xd1403480f30199 0x34c5de40cd8066))))))) (q (q (q (q (q (q (w 0x3946fe80cd1a62 0x16cc0d380310b5a 0x86c15487ae8063 0xc60188df0819b) (w 0x49c09089fb0669 0x134c22f8a370756 0x2ccc299800f1392 0x25451f8a6904ce)) (q (w 0x3e289821506ce 0x1360ba804d1151 0x134028845702b1 0x16b460f82ad0eb6) (w 0x3c2da8d310a5a 0x37c40d382150062 0x3c05b809c801f 0x3e03681a70062))) (q (q (w 0x3e00780e30061 0x14b2018c35108e9 0x22d46a240b79a56 0x34e2b983b10d06) (w 0xcda051c5130145 0x4bc02440e584be 0x42436d80da8213 0xd9c18e830f0ffe)) (q (w 0x1aec6d0410f82c2 0x2c1c2a289330a0e 0x304422e8465076e 0x20140b086db003a) (w 0x34c425e806d0ff6 0x44e0248005021e 0x108c583866d19e1 0x146c4b9850308ca)))) (q (q (q (w 0xfa40b084bd0226 0x43c698806d0ff6 0x44e2d8852d100a 0x1c346788db70d4d) (w 0x140c026820d0846 0x44c3ff8513122e 0x5840d385b10a5a 0x34c403687fb07d2)) (q (w 0x3c402880d021e 0x45621c8a7a8227 0x140c00e83b70c4e 0x114c3ff830f0a26) (w 0x1b43fd81131012 0x7146bb411382c2 0x1ffa08dc10d097a 0x34c4406811b01c6))) (q (q (w 0x203408781130fb2 0xc72087c161001e 0x6a40e241138212 0x46e0b083b31332) (w 0x304428d83b70591 0x1240028761003a 0x1b40b3861d02c2 0x2a746e681588243)) (q (w 0x28c6fa876110a6 0x16c42968dfd0242 0x1b41bf81670c3a 0x69c7168bbe8243) (w 0x15741a68250824b 0x1a8c36783b119e6 0x1ad435882210d12 0xd7458386c90cc6))))) (q (q (q (q (w 0x1ebc44581b50782 0x49e0b4816b08a6 0xd3c072811d0e71 0xb1c08d40e58676) (w 0xd34072822f0a5a 0x15cc1ae8aaf0696 0x2154428884d0f3a 0x140c2328423024e)) (q (w 0x34c4092851b12e6 0x12408981fd0032 0x5a40b5816702c2 0x80c48940e58642) (w 0x39c46fa853701a6 0x39405180e91d1e 0xdfc0b3861d1bfa 0x126c007812100da))) (q (q (w 0x43407340a3821e 0x35e43a889c101e6 0x11628d804481a7 0x59c1be80a301a6) (w 0x89a051c161021e 0x1ffa069c33d04ce 0x4bc08480d30a26 0xe12069c6db06ce)) (q (w 0x12d40a580e587ca 0x14b404780d3144e 0x20340d382150b62 0x1cc22f40d386ce) (w 0x114c3ff80738a26 0x20240d384570e1a 0x8541b3822301a6 0x34e03687fb034e)))) (q (q (q (w 0x12406e853f0e61 0x39e03687fb100a 0x39c3ff81530099 0x15c42e185a71006) (w 0x35d42ab82bb0e1a 0x11742d0859d11e2 0x1b3433486db100e 0x6b43da864f0ca2)) (q (w 0x69c2d8852d011e 0x34c69883e9101a 0x136402806d0ff6 0x1ffc0a988570df9) (w 0x1344048ba108a6 0x20343fd80d31a62 0x141c072404d80da 0x4242978a27096a))) (q (q (w 0x34e1b3804903fa 0x37d42898a9d08bd 0x34d4160871f01a6 0x193435d8dfd183e) (w 0x14b430e81a7035a 0x1b411183670b62 0x39e0478c1e81cb 0x16c4296806d01ca)) (q (w 0x141c6d08df481cb 0x1bf423284fd02a6 0x33cc5d68b070846 0x37f47478c1f033e) (w 0x1aec1d982c10e3e 0x193435786a30cfe 0x3c0d6864f0ca2 0x18740d3821500da)))))) (q (q (q (q (q (w 0x39c69885b10a5a 0x1b42d8852d01ca 0x39600780a3009a 0x17846fa86611189) (w 0x3a3c36d842d01a6 0x65a069c06d183e 0x1c7c0698d31033e 0x22d435786bb08ae)) (q (w 0x1b6c0d6864f0c9a 0x34e0368c1f1d1e 0xd9c22980731be9 0x307c15688cd042a) (w 0x114c6fa407380da 0x24c407e86fd02a6 0x1cc698819f07d2 0x307c06980830e3e))) (q (q (w 0x3946fe8e8f055a 0x28c007804d0c3a 0x1360d3821500da 0xbb41a28a571a61) (w 0x37f400e8ded01b6 0x3c051804d0db6 0x34c425e8b06801f 0x146c4b9809508ca)) (q (w 0x3e0078df0809b 0x18c400781d51be9 0x2662007cdf1001e 0x6dc03040738586) (w 0xe4c0db8f028107 0xa0430740a386ce 0x34e1b38393036e 0x37d2072c02701c5)))) (q (q (q (w 0x384001c61d0006 0x21ba070c5b301ca 0xc1404240138026 0x9340458329064e) (w 0x37c01f404f809e 0xe7c17f800d075a 0x6ba006c027003a 0x195433d81ab009e)) (q (w 0x141c36280d8807f 0x37c0868501007e 0x36c17f8d31075a 0x1b6c24d801d073e) (w 0x384402800d0a5a 0x48c01380030fb2 0x146c20582fe801b 0x3411f801d073e))) (q (q (w 0xc3ff81a7004e 0x13e11d8308801b 0x3601380e30019 0x5c00e4085988e) (w 0xc1a045c085002f 0x2ffa06cc6b50cf6 0x22c04281f90006 0x1ce206fcdf51ce2)) (q (w 0x34c2070cacb0426 0x1bf403d80db0202 0xd9409e8dfd01d2 0x7d436d80df004e) (w 0x16b4045808503de 0x84a042cdf501be 0x954296408b88ca 0x39e152826481bf))))) (q (q (q (q (w 0x2b2053c0a70a59 0xa4c29640ad854a 0x3f615a852c81d3 0x14b2084c2a51309) (w 0x23ac296410f9866 0x46e15284508227 0x14b208ec2a511ad 0xa943cd412192ba)) (q (w 0x49e1528482824b 0x14b2095c2730a59 0xc0429640298052 0x4de0f6852c825f) (w 0x14b204cc0990a59 0x5b4296413d9c46 0x50615281c6827f 0x14b2043c0870a59))) (q (q (w 0x2405a414986b2 0x34001876e816b 0x2140e08016801b 0x15dc0dd400d801a) (w 0x5e00481c10372 0x9c00680030fb1 0x11e4341400381ca 0xc8404487f511ba)) (q (w 0x93440685730006 0x1cf462e804e801b 0x3dc04e404f90b6 0x22658480c2810b) (w 0x1402061c1f31715 0xf6c06340e588ca 0x52c48a81b2818f 0x1ffc18f8e3281ef)))) (q (q (q (w 0x53619080e28297 0x16cc719414b8296 0x20240a5800d100a 0x360a681230ffe) (w 0x7ac022c3210089 0x360a68003001a 0x4c06d80d5155d 0x37f430e83450572)) (q (w 0x3419086db1be2 0x114c177400d8006 0x48c0068df51ce2 0x3560018df0801b) (w 0x2bc006c14d0019 0x52e12680ea81b7 0xbb406d80d51d1e 0x16b400640d5803a))) (q (q (w 0x7aa006cdfd01aa 0x4c00180450c3a 0x48c19080e3001a 0x4e1ef80c6801b) (w 0x1b4022c00d1bd9 0x1e94690875c818f 0x31c2e840d592ae 0x31622980c481b7)) (q (w 0xd9c18e8a6908f5 0x24c0df414d825a 0x36e06d8e70829f 0x37d20a7c185029d) (w 0x3c62340db81b6 0x54e0018123001f 0x35a071c0e301b5 0x44c09b8129030a)))))))) (q (q (q (q (q (q (q (w 0x56422b8c1e8227 0x1b6c2378113018e 0xd0406d815301c6 0x38e0918e7101b6) (w 0x35a089c2ed084d 0x7ec7288b751bee 0x31c2b680e28253 0x3e001800e81c7)) (q (w 0xf6429b88d10a65 0xfac2a283b718aa 0x64c289814d05e6 0x36c001800f003a) (w 0x48c0718045018e 0x35e72880d6801f 0x1cca06ac1e701a9 0x1c22012cb9b004a))) (q (q (w 0x12435c40a18142 0x7cc5f9814f17aa 0x53c06b40498232 0x54a06bc11903e6) (w 0x5dc4ab40db87d6 0xc16b818901b6 0x3403780670382 0x354077406782a6)) (q (w 0x70416b817302ee 0x56c01240d5831e 0xd3c568804c804b 0x307c6fe8df51d1e) (w 0x31c0018df10dfa 0x54c022817302ee 0x27ec03c8b20809b 0x2bc41bc82190992)))) (q (q (q (w 0x2d8c135802b037a 0x11b454c8b65096a 0xc09684af06ce 0x1340638153008a) (w 0x1e65f980d68057 0x1d428385e10a89 0x12437e80030f16 0x37d422e845502b2)) (q (w 0x308c6f88c1f1bfa 0x54c022800f0006 0xae015804d018e 0x1a0c29985e10081) (w 0x144c22e83770a8a 0x1bf46f88dfd069e 0x56c0578c2302b2 0x11400183eb0252))) (q (q (w 0x16b4007802b02a6 0x354033400f801e 0x54c0e08e510006 0xae007800d00de) (w 0xac12e8079041d 0x3c03781530006 0x4a4012402b801a 0x54c001802b07d6)) (q (w 0x48c006800f00de 0x361bd80039c2e 0xa007c3910005 0x95c00140258736) (w 0x1060c580028057 0xa022c17d0005 0xe0c0014049830e 0x19e0b88002809b))))) (q (q (q (q (w 0xa03ac3890005 0xdc001407985f2 0x31e0748002806f 0xa06ac2fd0005) (w 0xe6400140d78702 0x38e204800281b7 0xa074c35b0005 0x107400140ef881e)) (q (w 0x46e08d80028247 0xa094cdb50005 0x3024001411d823a 0x4de5418002825b) (w 0xa090c1210005 0x494001414d97de 0x49e0938002824b 0xa0a7c99f0005))) (q (q (w 0x2eec001415384da 0x4ae095800282ab 0xa07fc0ff0005 0xbc001415994de) (w 0xa60148002805f 0xa02dc05b0005 0x125c00140a5814a 0x2ae00680aa82bb)) (q (w 0xa029c0530005 0xa1c001407780ee 0x26604c800282bf 0xa0b3cbd30005) (w 0x4f4001405d80ba 0x5a60ce8002827b 0xa0b5c9430005 0x2554001416d9d56)))) (q (q (q (w 0x86010800282e3 0xfa001c0870005 0xac14b400d801a 0x35c00e403f827a) (w 0x35e06b8426810f 0x99a09ec04d062d 0xd9c216813d0c46 0x4f600e831f0db6)) (q (w 0x302a048c09114ad 0x4340b08099019e 0xbb43e28bc70122 0x33a048c01b003a) (w 0x1dec43a8817021a 0x7417680910fca 0x45428140918036 0x14bc28383d30133))) (q (q (w 0x12dc0ca89330d76 0x11941c980db0532 0x2da067c6db0322 0x12dc52d818d00fa) (w 0xa64242810d07d2 0x1f943bd886d1096 0x13406780db0252 0x3c048819108ca)) (q (w 0x74176813d0036 0xc7c04386db045a 0x2de012809c8123 0x72048c091001e) (w 0x246048807980f2 0x33e1af80df00b5 0x1e24447816510b1 0x6c0ca893f097a)))))) (q (q (q (q (q (w 0x246057809081bf 0x16a08ac04d0039 0xdc07e832b06aa 0x4bc0014037819e) (w 0x1240b484bd18ba 0x38407989288007 0x29c09781711852 0x6c608802b08ca)) (q (w 0x16e176804902d2 0x4845c5812b16d1 0x3c05787c500b6 0x57c001801d063e) (w 0xe04881690036 0x22b45b4812b009d 0x212c1f480af10e2 0x21b472f8875115e))) (q (q (w 0x6c18f80030fca 0xc22001c09102d2 0x174315404f8156 0xe03c800280b7) (w 0x2e2c0a3814508b5 0x7401581210292 0x33e048800302d2 0x35c09f810f0269)) (q (w 0x4bc00780250432 0x5c4608872d0376 0x12400280ef014e 0xc7c36d80cf003a) (w 0x5c2053c0910006 0xde06380371d32 0x59c052812102d9 0xc0538029006e)))) (q (q (q (w 0xe5428040038122 0xd9c18740298a1e 0xfe063803e806f 0x4dc37880af14f5) (w 0x1d41138513061e 0x1b6c001803f01d2 0x24604c8626807f 0x1bc404cc513015e)) (q (w 0x14608808700ea 0x454001831f007e 0x1040228a36807f 0x11616f81e48083) (w 0x264043c04d084d 0xfc00181070726 0xfe11c87ee8007 0xa044c0891049))) (q (q (w 0xeec3f240039dfe 0x2960a185008133 0x262053c9250761 0x6c31c86af01be) (w 0x25e04b84a28133 0x31e10e80cd0f2d 0x9ea066c34b0761 0x2b2067cdad125e)) (q (w 0x2b60dd81b9005a 0xc0dd80930239 0x7cc0498bd881af 0x35e00180d7023a) (w 0x24c0df80c30375 0x3863448cfa8187 0x15e66880570e71 0xc01e8b5f0249))))) (q (q (q (q (w 0x25e1f4809681d3 0x9744ab82630265 0x6e40dd802d013e 0x1cba016c1c102d6) (w 0x290476687e501ba 0x1e24055893a813f 0x1ca43bd876d1976 0x204c759881c8157)) (q (w 0x3f639987710fb6 0x1f82022c0450139 0x1fba04ec7390686 0x25d432782c30516) (w 0x41e001808f1b5a 0xc1a180970e81 0x25e36686af0c72 0x1f9439780dd0fd5))) (q (q (w 0xc6d6864f012e 0x207406c8088812f 0x6dc61440898e66 0xbb41c58325185e) (w 0x36600e822d02be 0xca206ec5ad1749 0x3f41268c290226 0x18e406e86db103a)) (q (w 0x1ccc70e80fb0c9e 0xc3b887db1026 0x114c05940dd8de6 0x23c05180210586) (w 0x7c08340b38006 0x3f60598c290b5a 0x2152087c2951a11 0x3ec089c10f0b5a)))) (q (q (q (w 0xc07e87390fc2 0x2aa446e87ee81fb 0x14e029807e822b 0x1fe1c982791b52) (w 0x1fc19d85ad0229 0x41a08ac01b0006 0x19fc08a8c290b5a 0x193c32682ed0c72)) (q (w 0xc6d68001045a 0x44c3f041158036 0x3f45c281150e72 0x3f606e86f30006) (w 0xc7418b815314b9 0x36b449b80d88227 0xd9c51840d98006 0x1b6c1eb80d901e6))) (q (q (w 0x1bcc06e80b301fa 0x58408940b38066 0x27407d81159b36 0x2cc39c87e119a2) (w 0x3f406e86f30006 0x4176809e8167 0x6c001808f012e 0x19d402b4097970a)) (q (w 0x2e1404b87e1013a 0x1bcc00180fd0166 0x2ecc010409781ba 0x27e04b87770b5a) (w 0x1ca41a18675064d 0xe2c0698a308167 0x1b6c23483d7003a 0x93405980f301a7))))))) (q (q (q (q (q (q (w 0x1bcc001809f0f02 0x27e04b80dd0eda 0x77438485ad0155 0x6c5c2810f0f0a) (w 0x25c394876d013e 0xc24d86f301ba 0x27e06480d8812f 0x2ae04b87db1026)) (q (w 0x45204fc09f0065 0x43c01085ad19a2 0x27c3f0809d0192 0x2ac04b830b0006) (w 0x11941738480813f 0x290428085371852 0xbb428980410d5e 0x2f2c70e80010c9e))) (q (q (w 0xc3ed88130e66 0x27c5c2801b012e 0x12dc148817a8157 0x1f4c289845b07a6) (w 0xbb40478a410676 0x1202059c0030002 0x14dc3f9846501f2 0x144c02081a50a02)) (q (w 0x193c35780b30e5e 0x2ce0018dad0002 0x1f8404e80a90001 0x6c04b80ab0166) (w 0x25c022809f170a 0x740208112813f 0x16b465d804e8153 0x43c3c280a10f12)))) (q (q (q (w 0x126c054801b170a 0x1143b687290006 0x1e404b809f0ee2 0x25e0518c0a809f) (w 0x94079807b0ea9 0x20945d285ad01a6 0x1ccc40c8009012e 0x49a04bc8170fb6)) (q (w 0x19c0618017000e 0x1e001820f12ae 0x24ec00083530d69 0x16b440e8b09049a) (w 0x3bcc3ed80031816 0x1ccc40b80970036 0x50c63e89ec812f 0x2084409827709c2))) (q (q (w 0xa8204fc0030ada 0xe4c2898ad702f6 0x25c027809f0143 0x11c0c481ba813f) (w 0x226044801a8153 0x245a01bc049006d 0x13c41088131906 0xdc04440ab812e)) (q (w 0x27c41280ab0b5a 0x13c00187db012e 0x1f4724408980f2 0x25e00181bf00ea) (w 0x21b443a88ad08f1 0x31400187e5172e 0xc041856c813f 0x2ae080810e8107))))) (q (q (q (q (w 0x114c059c73d0fca 0x1a1c48586c10422 0x31fc53d83b10a0e 0xcec1b88285096e) (w 0xc1c9822d00fe 0x20c003801b0112 0x7c0874083809e 0x2439e87e5003f)) (q (w 0x7c3f040c58006 0x22406284530e72 0x27c01080090006 0x2401088dd0d06) (w 0x20c61480030112 0x1ce405587e0803f 0x1d8a04fc0b308a6 0x226443e802500f6))) (q (q (w 0x1fbc43887450662 0x7c00d8007013e 0x22402780030106 0x12dc5688212803f) (w 0xcec1b88465050a 0x308c00d807f0322 0x224051800701fe 0x1ee027801f0b5a)) (q (w 0x15c339867f15e9 0x1ce43f0809d0202 0x28c00d800300f6 0x15e00f85ad0112) (w 0x1acc25184650321 0xd0c1f483270cf2 0x1f945cb886d0202 0x6c02b873d1096)))) (q (q (q (w 0xc2d68c230146 0x7a02bc01f0112 0x188c0a7407b8b5a 0x74116838b085a) (w 0x13c03d807f8db6 0x41768da680f7 0x1d240a587408107 0x417680030106)) (q (w 0x1ec00385ad0036 0x13c044801f00ae 0x24cc0458c448003 0x1e2c33f85e10a0e) (w 0x1fcc2d683b1148a 0x43f0872f0fca 0x6c614801f0112 0x1ec003805718ba))) (q (q (w 0x144c0484001809e 0x402780490726 0x5c2003c0010142 0xf642188b8b00ca) (w 0x144c130853309de 0x1c0248029006e 0x603c8001009e 0x208440e80d11049)) (q (w 0x2d4a003c7330fb6 0x11fc4ba80c1078a 0x8ac3c08741093e 0xc9c675824d1d5a) (w 0x1914063803f064a 0x22fc3398933116a 0x237433f86830c9a 0x30a40038b850586)))))) (q (q (q (q (q (w 0x16cc000401f8036 0x1b6c1c9842c8053 0x1bdc30240378052 0x3ec0068573098e) (w 0x1f6c40b881d104a 0x30a400187710e66 0x126c0008441005e 0x28c40798324807f)) (q (w 0xbb401983670ce6 0xfc46e801d0cfe 0x11040178c290006 0xc4685403f8002) (w 0xfc00e83670a26 0xa436d83d7006e 0x4220802f0042 0x502018c0010b5e))) (q (q (w 0xe425b809b152e 0x4241b8827f050a 0x29ec28982cb09ea 0xac48a80f707e6) (w 0x109c0c8803d010e 0x6c001822d0726 0xa436d80b1170a 0xc40008441005e)) (q (w 0x1fbc72380a6806f 0x30a4003801f0f0a 0x6c0018029006e 0x4220802f0062) (w 0xc62d78000803f 0x114379401f803e 0x3d408e401f803e 0xde0018049007a)))) (q (q (q (w 0xe4c0c8811b006a 0x7c01486db0006 0x744015403f8002 0x11600e8049007a) (w 0xbc00f80070036 0xa401f80010882 0x1e00085af0006 0x19e462e8e1905f5)) (q (w 0xd4192830f029e 0xbb4024803701e6 0x11400d801d02be 0xfc614801f0006) (w 0x4220802f0052 0x328445b40318062 0x7c00187ef008a 0xa43f580071852))) (q (q (w 0xbc01f80310fe6 0x42d780010882 0x57c0248016800f 0x7c0008441005e) (w 0x2902000c00f000e 0x184c225833b00fa 0x1e17683b709ea 0x204c41280cf1039)) (q (w 0x7e1a28cea802f 0x81c71b851900a5 0x411680610726 0xa6427382008053) (w 0x3bc00081dd0322 0x43418e801a805f 0x15b4001403181e6 0x29ec1f98006807f))))) (q (q (q (q (w 0x3dc48a802b09ce 0xfc1c98001007a 0x109c0c880870062 0x1b6c01780290db6) (w 0x2d2c10b40078052 0x10c08481570072 0x48c27387e307e6 0x1f8401e80f7006a)) (q (w 0x21c22980d50622 0x400184270322 0x1fbc36d80bb0fca 0x161c249402f804a) (w 0x40c8820109ce 0xa436d802f007f 0x16cc5da4007800e 0x9d2017c5ad000e))) (q (q (w 0x3dc27387e30676 0x35401a867d01e2 0x4c012808705da 0x2ed42138191007a) (w 0x1b6c07787710002 0x1e140018781049a 0x4c0ee87088027 0x1e003876d005e)) (q (w 0x208422985b31025 0xf46974013902e 0x47c2298a290056 0x8403482c301e6) (w 0xbe17680010006 0xb0c51482f71a5d 0x10e086801d05da 0x10c42a808d020d)))) (q (q (q (w 0x16cc021c10d0006 0xbe00e802f0036 0x3cc08680690035 0x21c445782c31452) (w 0xc00e82ed005e 0x1f12009c0070026 0x16b400987e50b66 0xbe6978ba88027)) (q (w 0x1c4018c04d0061 0x1e62022c2ed0006 0x204c01e82b113ea 0xc40e824d008a) (w 0x9d2022c3670002 0xc2298d2f19a2 0x1c400f8a40809f 0x187c2e1401f811e))) (q (q (w 0x58415d8571012a 0x216452c8a291242 0xc00f8d2f19a2 0x5bc176842d0bc2) (w 0x1b6c0b780310db6 0x21d445786088063 0xc4010804f115a 0x114176842d0bc2)) (q (w 0x1c36d807702de 0xaa018c0130006 0x5bc018803d00d6 0x4c36d800106ce) (w 0x18f41e18a8c8063 0x10d433c8363077a 0xca400c847d07ce 0x1e645d784a11b42))))))))) (q (q (q (q (q (q (w 0xf435a86c505da 0x934006801d02be 0x209440e8017097a 0xc3cb8819102e) (w 0x2162006c10d0936 0xbb400f8cd101d6 0x5e0868003003a 0x33ac194867319f9)) (q (w 0xbb408680031132 0xa7c0724019803a 0xb0c35986c1175e 0x295c514867902c2) (w 0x641a284bd1552 0x74176810d0006 0x16bc43840198b5e 0x22bc00e82ed04ea))) (q (q (w 0x3400b8019172e 0x4c00180310036 0x2b4406f400d800e 0x19fc066824e802f) (w 0x1ed432682bd084a 0x1f9c0b081ad1166 0x19402f8d948033 0xc660882e30a0a)) (q (w 0x1154385801905b6 0x1f6c000801708ca 0x2ef41f48c790fda 0x1f943f080cf020a) (w 0x4c3f580070fe6 0x34019801b0006 0x93a00cc01d045a 0x6b422282bd00aa)))) (q (q (q (w 0x1ad432786a10f52 0x6c1f480df0132 0x23c421280be808b 0x584018404f8f6a) (w 0x115438582db009e 0xd2c146804508ca 0x1e3c00082490032 0x31e43f687db0fce)) (q (w 0x41408583e9177a 0x1fcc3f287e1019e 0xc00987eb000e 0x8b400680330036) (w 0xdaa00cc01d05da 0xb6c2e18f050c3e 0x232c38584650ae2 0x1f943ed827d002e))) (q (q (w 0x1f841f4893f0fe6 0x6c0038bbd0fd6 0x1b6c001800d0066 0x6400e822d0026) (w 0x15742ce8444802f 0x199c33586cd0d4a 0xd341a5828d055e 0x1f6c3f38019002e)) (q (w 0x42c1f48c790fda 0x1f943f080cf020a 0x4c3f580070fe6 0x34019801b0006) (w 0xfcc48a8252802f 0xd4516803902c2 0x71467d401988ca 0xea41fc40318006))))) (q (q (q (q (w 0x5840d5864f116a 0x7fc37c40318062 0x9c411b80b9017a 0xec00180e713d6) (w 0x6401840358002 0x2a1401280f08033 0xc6000839509d2 0xb1421480e30275)) (q (w 0x3cc01c83f30062 0x2d2c01d80350032 0x22dc231833b0e16 0x1f9436d80010006) (w 0x24fc00d87eb0fe6 0xac0af822d0066 0x1fba00cc03d003a 0x1f6c00980190b5e))) (q (q (w 0x3600b800d000e 0x1ddc22985ad0f09 0x52c3c040138b66 0xc00e82ed0026) (w 0x1dec3c487710eda 0x2dc03c8007001a 0x42728276800f 0x4e09c8000801b)) (q (w 0xfb452f40178a26 0x34540b185fd0d36 0x118422b828d0b7a 0x92c2cd82890c76) (w 0x35543288247067e 0x43459f8bc31b12 0x208445080170036 0x1d5441285ad0102)))) (q (q (q (w 0x20643ed881f0e1e 0x7417680030f2e 0x342a9800100a2 0x10c3e64019800e) (w 0x5c00d85b30b5a 0x1c006800100a2 0x34dc000400d8032 0x4c065801a802f)) (q (w 0x1c3c289824d0102 0xbb400187db103a 0x340008051003a 0x200cc007002e) (w 0x13448a40318206 0x7c01785330346 0x741768003021a 0x6c00c800100a2))) (q (q (w 0xc400b800d0026 0x1ca009c0070a26 0x7e0018c3b0b36 0x2b5c1db80410149) (w 0x1fbc29981a309c6 0x1fac6db86e3003e 0x1fb43858a2b0fe6 0xc28980310026)) (q (w 0x340008051003a 0x3600c8007002e 0x1e042d985ad17b9 0xb043c4885f049a) (w 0x14428987050062 0xbb400687710eda 0x1c0008003003a 0x1e40038001010a)))))) (q (q (q (q (q (w 0x3608b80f4800f 0x11c02488e30375 0x1c00088171042 0x3b42b7401382be) (w 0x1ad40ac85d50b0a 0x384122806505d6 0x1f44b281350056 0x6e40dd80db022e)) (q (w 0xc16180490002 0x8b400e800102f2 0x2e9a00bc0070026 0x270407981b903e6) (w 0x1fbc046887110aa 0x741768001002e 0x1c02480290026 0xdc08b80e88027))) (q (q (w 0x1c00080490026 0x49a009c5ad02be 0x1a4a006c03d001a 0xc8c5f9814d0186) (w 0xc024800c802f 0x269402d400d8002 0x35a00cc1c1005a 0x9412e8bf300b6)) (q (w 0x4c0e08bd50012 0x38fa004c0070002 0x8411e8a4f0126 0x1c0968bf303e6) (w 0x30c71f40138002 0x1e94000812d17e6 0x4c00b80490186 0x1c0008bf3025a)))) (q (q (q (w 0x444112401396d2 0xac000809700ea 0x40108016803f 0x1245ba801e802f) (w 0xb0c0008bf303e6 0x2fcc09680170152 0xc003800103e6 0x5e003800d16d2)) (q (w 0x400b80190025 0x2dd40934013800e 0x2fcc0f980030092 0xfa00bc0070002) (w 0x7e00480130db6 0x86003800900fd 0x1c2c3928a7d01d5 0x2400b801f17d2))) (q (q (w 0x9600e82ed0006 0x6ec0df81470841 0x12c0028065080e 0x2b5c2df82530862) (w 0x36c1db81350c4e 0x74000814f02aa 0xca2002c049045a 0x24fc25e867319d6)) (q (w 0x6c6e889530cfe 0x74176800301e6 0x33aa014c0050a0e 0x1f44a98965097a) (w 0x6c001802902e2 0x217a002c0050a0e 0x143f28875172e 0x4c00380250582))))) (q (q (q (q (w 0x5c00f802117d2 0x7417680030012 0x562002c007001a 0x1d4176818d08ca) (w 0xfa4079806500c6 0x1c540dc80ad0376 0x1bc00c8067049a 0x8c12e81c1016a)) (q (w 0xc0048017000a 0x2001c0070002 0xe003800302b6 0xc08c804902b9) (w 0x60078001000e 0x2c0004003879a 0x1e1e58000800b 0x2004c3c70001))) (q (q (w 0x54000400b8022 0x461e48000801b 0x20a41a08a210001 0x2c002800d0d26) (w 0xd0400040138002 0x1aec54383e0802b 0x58428381ad0c9a 0x2d44188505123e)) (q (w 0x440008009105a 0x3c4db4017800e 0x5c02c810d14b2 0x1e43ef8191123e) (w 0x14140b0801d05da 0x1c00087750026 0x2ba00cc0030022 0x4c1a0801906c2)))) (q (q (q (w 0x4428280490002 0x662d78013800e 0x5e00080170ee9 0x134c09880270ac5) (w 0x16cc780895f096e 0x2d4416801702a2 0x14005800d0032 0x295a005c0130002)) (q (w 0xbb40b0805d136e 0x74282800f0322 0x14000806d0fbe 0x4c00880070006) (w 0x400587751062 0x240098e43002a 0x1c00881590022 0x418f80128003))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4057,(R u1 Z9 1),(R u1 Z9 1)⟩,Z815,Z1794,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z308,Z4147,Z308,Z308⟩,(R u82 Z1011 82),(R u34 Z2131 34),Z3615⟩,⟨Z522,Z1285,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3895⟩,⟨(R u109 Z657 109),(R u94 Z1478 94),Z2681,Z3975⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4075,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),(R Z1850 u104 104),(R u126 (R u94 Z3221 94) 126)⟩,⟨Z340,(R u94 (R u82 Z1119 82) 94),(R (R Z2195 u47 47) u59 59),Z3683⟩,⟨Z548,Z1341,(R u126 Z2369 126),Z3914⟩,⟨(R u94 Z714 94),(R u94 Z1540 94),(R u61 Z2720 61),Z3995⟩⟩,⟨⟨⟨Z175,Z4097,Z175,Z175⟩,(R u82 Z914 82),Z1958,Z3385⟩,⟨(R u1 Z411 1),Z1190,Z2233,Z3762⟩,⟨Z590,Z1399,(R Z2537 u117 117),Z3934⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u119 Z2889 119),Z4020⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,Z961,(R u40 Z2030 40),Z3500⟩,⟨(R u65 Z450 65),Z1227,Z2266,Z3830⟩,⟨Z618,Z1430,Z2624,(R Z3956 u117 117)⟩,⟨Z793,(R u98 Z1742 98),Z2965,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,Z819,Z1799,Z3112⟩,⟨⟨Z315,(R Z4153 u117 117),Z315,Z315⟩,Z1027,(R u98 Z2148 98),Z3619⟩,⟨Z529,(R u18 Z1303 18),Z2342,Z3900⟩,⟨(R u109 Z663 109),(R (R Z1499 u95 95) u125 125),Z2691,Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z866 65) 82),(R u109 Z1880 109),Z3317⟩,⟨Z344,(R (R Z1151 u31 31) u55 55),Z2211,Z3697⟩,⟨Z555,(R (R Z1367 u31 31) u59 59),(R u126 Z2375 126),Z3919⟩,⟨Z735,(R u126 (R u94 Z1546 94) 126),(R u126 Z2799 126),Z4006⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,Z924,(R u119 Z2003 119),Z3439⟩,⟨(R u1 Z421 1),Z1200,Z2250,Z3774⟩,⟨Z599,Z1404,(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨Z781,(R u98 (R u65 Z1692 65) 98),(R u61 Z2918 61),Z4025⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,Z970,(R u109 Z2091 109),Z3540⟩,⟨(R Z483 u2 2),Z1232,Z2270,Z3849⟩,⟨Z630,Z1437,(R u119 Z2633 119),Z3962⟩,⟨Z797,Z1763,(R Z2990 u62 62),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4066,(R u65 Z30 65),(R u65 Z30 65)⟩,Z823,(R u40 (R u34 Z1811 34) 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z322,(R Z4158 u117 117),Z322,Z322⟩,Z1057,(R u98 Z2158 98),Z3637⟩,⟨Z539,(R u82 Z1322 82),(R u109 Z2357 109),Z3904⟩,⟨Z678,(R u126 (R u94 Z1530 94) 126),Z2695,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z901 82),(R Z1901 u117 117),Z3323⟩,⟨Z351,(R u119 Z1159 119),(R Z2220 u123 123),Z3721⟩,⟨Z559,(R (R Z1389 u95 95) u123 123),Z2474,Z3924⟩,⟨Z755,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u127 (R u119 Z2841 119) 127),Z4010⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,Z938,(R u40 Z2016 40),Z3464⟩,⟨(R u65 Z434 65),Z1212,Z2255,Z3791⟩,⟨Z608,Z1421,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),Z2947,(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z276,Z4137,Z276,Z276⟩,(R u82 Z997 82),(R u109 Z2102 109),Z3561⟩,⟨(R Z510 u66 66),Z1262,Z2274,Z3861⟩,⟨Z647,Z1441,Z2647,Z3966⟩,⟨Z807,Z1777,(R u126 Z2997 126),Z4047⟩⟩⟩,⟨⟨⟨⟨Z88,Z4071,Z88,Z88⟩,Z829,(R u98 Z1829 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,(R Z1074 u117 117),Z2170,Z3644⟩,⟨Z544,(R u82 Z1329 82),(R u126 (R u109 Z2363 109) 126),Z3909⟩,⟨(R u94 Z703 94),(R u126 (R u94 Z1535 94) 126),(R u61 Z2705 61),Z3988⟩⟩,⟨⟨⟨Z139,(R Z4093 u117 117),Z139,Z139⟩,(R u82 Z907 82),(R u98 Z1937 98),Z3333⟩,⟨(R Z402 u104 104),(R Z1176 u95 95),Z2224,Z3756⟩,⟨Z563,(R (R Z1393 u95 95) u123 123),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3928⟩,⟨(R (R Z773 u95 95) u111 111),(R u94 Z1644 94),(R u119 (R Z2855 u117 117) 119),Z4014⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,Z951,(R u40 Z2025 40),Z3489⟩,⟨(R u65 Z443 65),Z1222,Z2259,Z3800⟩,⟨Z614,Z1426,(R (R Z2616 u55 55) u59 59),Z3949⟩,⟨Z789,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4143 u117 117),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1007 82),Z2114,Z3578⟩,⟨Z517,Z1274,(R u109 Z2311 109),Z3866⟩,⟨Z652,Z1446,Z2664,Z3970⟩,⟨Z811,Z1782,Z3015,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4058,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z816,Z1795,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z309,Z4148,Z309,Z309⟩,(R u82 Z1012 82),(R u34 Z2134 34),Z3616⟩,⟨Z524,Z1286,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3896⟩,⟨Z658,(R u94 Z1479 94),Z2682,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),Z1852,(R u126 (R u94 Z3222 94) 126)⟩,⟨Z341,(R u94 (R u82 Z1120 82) 94),(R (R Z2196 u47 47) u59 59),Z3684⟩,⟨Z550,(R (R Z1363 u31 31) u59 59),Z2370,Z3915⟩,⟨(R u94 Z716 94),(R u126 (R u94 Z1541 94) 126),Z2753,Z3996⟩⟩,⟨⟨⟨Z176,Z4098,Z176,Z176⟩,(R u82 (R Z916 u66 66) 82),(R u40 Z1965 40),Z3420⟩,⟨(R u1 Z414 1),Z1191,Z2235,Z3763⟩,⟨Z593,Z1400,(R Z2539 u117 117),(R Z3935 u117 117)⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R (R Z2911 u104 104) u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4119 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z963,(R u40 Z2031 40),Z3505⟩,⟨(R u65 Z452 65),Z1228,Z2267,Z3832⟩,⟨Z619,Z1432,(R u119 Z2626 119),Z3957⟩,⟨Z794,(R u98 (R Z1745 u66 66) 98),Z2968,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,Z820,(R u40 (R u34 Z1800 34) 40),Z3113⟩,⟨⟨Z317,Z4154,Z317,Z317⟩,Z1038,(R u98 Z2151 98),Z3620⟩,⟨Z530,(R u18 Z1308 18),Z2344,Z3901⟩,⟨(R u109 Z664 109),(R u94 Z1527 94),Z2692,Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z887 18),Z1882,Z3318⟩,⟨Z346,(R (R Z1153 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3703⟩,⟨Z556,Z1370,Z2435,Z3921⟩,⟨(R (R Z747 u31 31) u47 47),(R u94 Z1547 94),(R Z2802 u117 117),(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,Z934,(R (R Z2006 u104 104) u111 111),Z3452⟩,⟨(R u1 Z423 1),Z1202,Z2252,Z3784⟩,⟨Z600,Z1407,(R u98 (R u82 Z2577 82) 98),Z3940⟩,⟨Z782,(R u98 (R u65 Z1694 65) 98),(R u61 Z2919 61),Z4026⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z981 18),Z2093,Z3542⟩,⟨Z486,Z1233,Z2271,Z3854⟩,⟨Z632,Z1438,Z2636,Z3963⟩,⟨Z804,Z1768,(R u126 Z2992 126),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,Z824,(R u34 Z1815 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z328,(R Z4159 u117 117),Z328,Z328⟩,Z1063,(R u98 Z2160 98),Z3639⟩,⟨Z541,(R u82 Z1323 82),(R u126 (R u109 Z2358 109) 126),Z3905⟩,⟨(R Z692 u30 30),(R u94 Z1532 94),Z2696,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z902 82),Z1905,Z3325⟩,⟨Z353,(R u119 Z1165 119),(R (R Z2221 u111 111) u123 123),Z3722⟩,⟨Z560,(R (R Z1390 u95 95) u123 123),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3925⟩,⟨Z761,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u127 (R u119 Z2849 119) 127),Z4011⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4109 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z940,(R u40 Z2019 40),Z3465⟩,⟨(R u65 Z437 65),Z1213,Z2256,Z3792⟩,⟨Z610,Z1423,Z2594,Z3945⟩,⟨Z786,(R u98 Z1730 98),Z2948,Z4030⟩⟩,⟨⟨⟨Z282,Z4138,Z282,Z282⟩,(R u82 Z998 82),(R u109 Z2103 109),Z3572⟩,⟨Z512,Z1265,Z2275,Z3862⟩,⟨(R u109 Z648 109),Z1442,Z2652,Z3967⟩,⟨Z808,Z1779,(R u126 Z2998 126),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4072,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z333,Z4165,Z333,Z333⟩,(R u94 (R u82 Z1107 82) 94),Z2179,Z3651⟩,⟨Z545,(R u94 (R u82 Z1331 82) 94),(R u126 (R u109 Z2365 109) 126),Z3911⟩,⟨Z704,(R u126 (R u94 Z1536 94) 126),(R u61 Z2709 61),Z3992⟩⟩,⟨⟨⟨Z172,(R Z4094 u117 117),Z172,Z172⟩,(R u82 Z909 82),(R u98 Z1938 98),Z3335⟩,⟨(R Z403 u104 104),Z1182,Z2228,Z3758⟩,⟨Z564,Z1394,(R (R Z2487 u104 104) u128 128),Z3929⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),Z2859,Z4017⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4115,(R u65 Z225 65),(R u65 Z225 65)⟩,Z952,(R u40 Z2026 40),Z3493⟩,⟨(R u65 Z446 65),Z1224,Z2261,Z3823⟩,⟨Z615,Z1427,(R (R Z2619 u55 55) u59 59),Z3950⟩,⟨Z790,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4035⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4144 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1008 82),Z2117,Z3579⟩,⟨Z518,Z1277,(R u109 Z2320 109),Z3868⟩,⟨(R u109 Z653 109),Z1447,Z2670,Z3972⟩,⟨Z812,Z1789,Z3071,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,Z817,Z1796,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z310,Z4149,Z310,Z310⟩,Z1021,(R u34 Z2137 34),Z3617⟩,⟨Z525,(R u18 Z1290 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3897⟩,⟨(R u109 Z659 109),(R u94 Z1481 94),Z2683,Z3977⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z862 65) 82),Z1868,(R u126 (R u94 Z3223 94) 126)⟩,⟨Z342,Z1129,Z2200,Z3686⟩,⟨Z551,(R (R Z1364 u31 31) u59 59),(R u126 Z2371 126),Z3916⟩,⟨Z719,(R u126 (R u94 Z1542 94) 126),(R u126 Z2793 126),Z4000⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,Z917,(R (R Z1984 u47 47) u55 55),Z3434⟩,⟨(R u1 Z417 1),Z1192,Z2240,Z3764⟩,⟨Z597,Z1401,(R u34 (R u18 Z2551 18) 34),Z3936⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2912,Z4022⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,Z965,Z2064,Z3536⟩,⟨Z471,Z1230,Z2268,Z3847⟩,⟨Z620,Z1433,(R u119 Z2627 119),Z3958⟩,⟨Z795,Z1746,Z2969,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,Z821,(R u34 Z1802 34),Z3117⟩,⟨⟨Z318,Z4155,Z318,Z318⟩,Z1039,(R u98 Z2154 98),Z3632⟩,⟨Z531,(R u82 Z1316 82),(R (R Z2354 u45 45) u62 62),Z3902⟩,⟨Z665,(R u94 Z1528 94),Z2693,Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z891 18),(R u109 Z1887 109),Z3319⟩,⟨Z349,(R (R Z1154 u31 31) u55 55),(R Z2218 u111 111),Z3716⟩,⟨Z557,Z1381,(R u40 Z2450 40),Z3922⟩,⟨(R (R Z748 u31 31) u47 47),Z1606,(R u127 (R u119 Z2837 119) 127),(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z194,Z4106,Z194,Z194⟩,Z935,(R u40 Z2013 40),Z3460⟩,⟨(R u1 Z424 1),Z1210,Z2253,Z3787⟩,⟨Z601,Z1412,(R u98 (R u82 Z2583 82) 98),Z3942⟩,⟨Z783,(R u98 (R u65 Z1695 65) 98),(R u61 Z2931 61),Z4027⟩⟩,⟨⟨⟨Z255,Z4135,Z255,Z255⟩,(R u18 Z983 18),(R u109 Z2096 109),Z3543⟩,⟨Z497,Z1235,Z2272,Z3858⟩,⟨Z645,Z1439,(R u119 Z2639 119),Z3964⟩,⟨Z805,Z1769,Z2994,(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,Z826,(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z330,(R Z4160 u117 117),Z330,Z330⟩,(R Z1071 u117 117),(R u98 Z2161 98),Z3641⟩,⟨Z542,(R u94 (R u82 Z1325 82) 94),(R u109 Z2359 109),Z3906⟩,⟨(R u94 Z700 94),(R u126 (R u94 Z1533 94) 126),Z2697,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z903 82),(R u40 (R u34 Z1916 34) 40),Z3327⟩,⟨Z400,Z1167,(R (R Z2222 u111 111) u123 123),Z3724⟩,⟨Z561,(R Z1391 u123 123),(R (R Z2484 u111 111) u128 128),Z3926⟩,⟨(R Z771 u95 95),(R (R Z1631 u31 31) u64 64),(R u127 (R u119 Z2850 119) 127),Z4012⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,Z948,(R u40 Z2020 40),Z3467⟩,⟨(R u65 Z440 65),Z1214,Z2257,Z3794⟩,⟨Z612,Z1424,Z2604,Z3946⟩,⟨Z787,(R u98 Z1731 98),Z2958,Z4031⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R u82 Z999 82),Z2106,Z3575⟩,⟨Z513,Z1268,(R u109 Z2307 109),Z3863⟩,⟨Z650,Z1443,Z2655,Z3968⟩,⟨Z809,Z1780,(R u126 Z3003 126),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4073,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨Z334,(R u94 (R u82 Z1113 82) 94),(R (R Z2191 u47 47) u59 59),Z3670⟩,⟨Z546,(R u94 (R u82 Z1332 82) 94),(R u126 Z2367 126),Z3912⟩,⟨(R u94 Z705 94),(R u94 Z1538 94),(R u61 Z2717 61),Z3993⟩⟩,⟨⟨⟨Z173,Z4095,Z173,Z173⟩,(R u82 Z910 82),(R u98 Z1948 98),Z3337⟩,⟨(R Z404 u104 104),Z1184,Z2229,Z3760⟩,⟨Z565,Z1395,Z2488,Z3931⟩,⟨(R (R Z775 u95 95) u111 111),Z1659,(R (R Z2881 u55 55) u64 64),Z4018⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,Z953,(R u40 Z2028 40),Z3495⟩,⟨(R u65 Z447 65),Z1225,Z2262,Z3826⟩,⟨Z616,Z1428,(R (R Z2620 u55 55) u59 59),Z3952⟩,⟨Z791,(R u98 Z1737 98),(R Z2963 u125 125),Z4036⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,(R u82 Z1009 82),(R u34 Z2122 34),Z3613⟩,⟨Z519,Z1280,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3875⟩,⟨(R u109 Z654 109),(R u61 Z1466 61),Z2671,Z3973⟩,⟨Z813,Z1790,Z3091,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z818,Z1798,Z3111⟩,⟨⟨Z314,Z4150,Z314,Z314⟩,Z1023,(R u98 Z2145 98),Z3618⟩,⟨Z528,(R u18 Z1297 18),Z2329,Z3899⟩,⟨(R u109 Z660 109),Z1490,Z2690,Z3978⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z864 65) 82),(R Z1877 u45 45),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z343,Z1135,Z2205,Z3688⟩,⟨Z554,(R (R Z1366 u31 31) u59 59),(R u126 Z2374 126),Z3918⟩,⟨Z724,(R u126 (R u94 Z1545 94) 126),(R u126 Z2794 126),Z4004⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,Z922,(R u119 Z2000 119),Z3437⟩,⟨(R u1 Z420 1),Z1197,Z2242,Z3773⟩,⟨Z598,Z1403,(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨Z780,(R u98 (R u65 Z1689 65) 98),(R u61 Z2917 61),Z4023⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,Z966,(R Z2089 u45 45),Z3539⟩,⟨Z472,Z1231,Z2269,Z3848⟩,⟨Z621,Z1436,(R u119 Z2632 119),Z3959⟩,⟨Z796,Z1754,Z2981,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4065,(R u65 Z29 65),(R u65 Z29 65)⟩,Z822,(R u34 Z1803 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z320,Z4156,Z320,Z320⟩,Z1051,(R u98 Z2157 98),Z3635⟩,⟨Z532,(R u94 (R u82 Z1319 82) 94),(R u109 Z2356 109),Z3903⟩,⟨Z671,(R u94 Z1529 94),Z2694,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R Z900 u2 2) 18),(R u109 Z1893 109),Z3321⟩,⟨Z350,(R (R Z1155 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3719⟩,⟨Z558,(R Z1388 u95 95),(R (R Z2458 u47 47) u64 64),Z3923⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1628 u30 30) u31 31) u64 64),(R u127 (R u119 Z2840 119) 127),Z4009⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4107,(R u1 Z205 1),(R u1 Z205 1)⟩,Z936,(R u40 Z2014 40),Z3463⟩,⟨(R u1 Z426 1),Z1211,Z2254,Z3789⟩,⟨Z606,Z1413,(R u98 (R u82 Z2586 82) 98),Z3943⟩,⟨Z784,(R u34 Z1720 34),Z2946,Z4028⟩⟩,⟨⟨⟨Z275,(R Z4136 u117 117),Z275,Z275⟩,(R u18 Z985 18),(R u109 Z2097 109),Z3560⟩,⟨Z498,Z1260,Z2273,Z3860⟩,⟨Z646,Z1440,(R Z2644 u123 123),Z3965⟩,⟨Z806,Z1770,Z2995,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4070,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z827,(R u98 Z1828 98),(R Z3123 u128 128)⟩,⟨⟨Z331,Z4162,Z331,Z331⟩,(R Z1072 u117 117),(R u98 Z2163 98),Z3642⟩,⟨Z543,(R u82 Z1328 82),(R u126 (R u109 Z2361 109) 126),Z3907⟩,⟨Z701,(R u94 Z1534 94),Z2699,Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z906 82),(R u98 Z1936 98),Z3328⟩,⟨(R Z401 u104 104),(R u119 Z1171 119),Z2223,Z3745⟩,⟨Z562,(R (R Z1392 u95 95) u123 123),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3927⟩,⟨(R Z772 u111 111),(R u94 Z1643 94),(R u127 (R u119 Z2852 119) 127),Z4013⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4111,(R u1 Z213 1),(R u1 Z213 1)⟩,Z949,(R u40 Z2021 40),Z3488⟩,⟨(R u65 Z441 65),Z1215,Z2258,Z3799⟩,⟨Z613,Z1425,(R (R Z2615 u55 55) u59 59),Z3948⟩,⟨Z788,(R u98 Z1732 98),(R (R Z2959 u123 123) u125 125),Z4032⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,(R u82 Z1000 82),(R u109 Z2109 109),Z3577⟩,⟨Z515,Z1273,(R u109 Z2309 109),Z3864⟩,⟨(R u109 Z651 109),Z1445,Z2656,Z3969⟩,⟨Z810,Z1781,(R u126 Z3004 126),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4074 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),(R u126 Z3220 126)⟩,⟨Z335,(R u82 Z1114 82),(R (R Z2193 u47 47) u59 59),Z3680⟩,⟨Z547,(R u82 Z1334 82),Z2368,(R Z3913 u117 117)⟩,⟨Z706,(R u126 (R u94 Z1539 94) 126),(R u61 Z2718 61),Z3994⟩⟩,⟨⟨⟨Z174,Z4096,Z174,Z174⟩,(R u82 Z912 82),(R Z1955 u104 104),Z3339⟩,⟨(R Z405 u104 104),Z1187,Z2230,Z3761⟩,⟨Z588,Z1398,Z2513,Z3933⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u119 Z2886 119),Z4019⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,Z960,(R u40 Z2029 40),Z3496⟩,⟨(R u65 Z449 65),Z1226,Z2265,Z3829⟩,⟨Z617,Z1429,(R u119 Z2621 119),Z3954⟩,⟨Z792,(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z4037⟩⟩,⟨⟨⟨Z305,Z4146,Z305,Z305⟩,(R u82 Z1010 82),(R u34 Z2125 34),Z3614⟩,⟨Z520,Z1282,(R (R u109 Z2324 109) u111 111),Z3881⟩,⟨Z656,(R u61 Z1467 61),Z2678,Z3974⟩,⟨Z814,Z1792,(R (R Z3092 u59 59) u64 64),Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
